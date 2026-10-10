"""Bounded rational interval diagnostic for the untransported family.

An endpoint sign that cannot be certified is reported as inconclusive.
The compiled uniform theorem, rather than these calculations, proves the criterion.
Input JSON: modules=[[a,b,e],...], u,v,d (rational strings recommended).
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import argparse
import json


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        assert self.lo <= self.hi

    @staticmethod
    def point(x):
        return Interval(Q(x), Q(x))

    @staticmethod
    def cast(x):
        return x if isinstance(x, Interval) else Interval.point(x)

    def __add__(self, other):
        other = self.cast(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -self.cast(other)

    def __rsub__(self, other):
        return self.cast(other) + -self

    def __mul__(self, other):
        other = self.cast(other)
        corners = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(corners), max(corners))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.cast(other)
        assert other.lo > 0 or other.hi < 0, 'Denominator interval contains zero'
        return self * Interval(1/other.hi, 1/other.lo)

    def positive_part(self):
        return Interval(max(Q(0), self.lo), max(Q(0), self.hi))

    def nonnegative(self):
        assert self.hi >= 0
        return Interval(max(Q(0), self.lo), self.hi)

    def json(self):
        return [str(self.lo), str(self.hi)]


def sqrt_bounds(x, bits):
    assert x >= 0
    num, den = isqrt(x.numerator), isqrt(x.denominator)
    if num*num == x.numerator and den*den == x.denominator:
        return Interval.point(Q(num, den))
    scale = 2**bits
    floor = isqrt(x.numerator*scale*scale // x.denominator)
    return Interval(Q(floor, scale), Q(floor+1, scale))


def sqrt_interval(x, bits):
    return Interval(sqrt_bounds(x.lo, bits).lo, sqrt_bounds(x.hi, bits).hi)


def diagnose(data, bits=96, root_steps=48):
    pars = [tuple(Q(x) for x in row) for row in data['modules']]
    u, v, d = (Q(data[k]) for k in ('u', 'v', 'd'))
    assert pars and all(len(row) == 3 and min(row) > 0 for row in pars)
    assert min(u, v, d) > 0
    lower = max(Q(0), u*(1-d)/(v*(1+2*d)))
    cuts = []
    for a, b, e in pars:
        c, s = a+2*b, a+b
        p, q, t = b+e*c*c, (3-e)*c-4*s, -2*a-2*e*c
        cuts.append((-q+sqrt_bounds(q*q-4*p*t, bits))/(2*p))
        if e > 1:
            lower = max(lower, c*(e-1)/(e*s*s)-2)
    upper = Interval(min(r.lo for r in cuts), min(r.hi for r in cuts))

    def state(z):
        z = Interval.cast(z)
        private = []
        for a, b, e in pars:
            B = Interval.point(a+2*b)/(z+2)
            T = a+b+(e-1)*B
            A = 2*T/(1+sqrt_interval(1+4*e*T, bits))
            private.append((A, B, A-z*B, e*(B-A*A)))
        H = (u*z+v*z*z)/(2+d)
        return private, H

    def residual(z):
        z = Interval.cast(z)
        private, _ = state(z)
        return (v*(1+2*d)*z*z-u*(1-d)*z)/(2+d)-sum(row[2] for row in private)

    rl, ru = residual(lower), residual(upper)
    result = dict(parameters=data, arithmetic='Exact Fraction bounds; square roots enclosed by integer isqrt',
                  precision_bits=bits, root_steps=root_steps, lower=str(lower), upper=upper.json(),
                  residual_lower=rl.json(), residual_upper=ru.json(),
                  scope='Positive rational base parameters; no directed transport')
    if lower > upper.hi:
        return dict(result, status='infeasible', obstruction='incompatible cuts L>U')
    if rl.lo > 0:
        return dict(result, status='infeasible', obstruction='R(L)>0')
    if ru.hi < 0:
        return dict(result, status='infeasible', obstruction='R(U)<0')
    if lower > upper.lo or rl.hi > 0 or ru.lo < 0:
        return dict(result, status='inconclusive', obstruction='Endpoint interval contains an undecided sign')
    lo, hi = lower, upper.hi
    if rl.lo == rl.hi == 0:
        hi = lo
    else:
        assert residual(hi).lo >= 0
        for _ in range(root_steps):
            mid = (lo+hi)/2
            rm = residual(mid)
            if rm.lo == rm.hi == 0:
                lo = hi = mid
                break
            if rm.hi < 0:
                lo = mid
            elif rm.lo > 0:
                hi = mid
            else:
                break
    z = Interval(lo, hi)
    private, H = state(z)
    U, V = u*z, v*z*z
    tau = (V-Q(3, 2)*H).positive_part()
    rates = []
    activities = {'0': Interval.point(1), 'z': z, 'H': H, '2z': z*z}
    for i, (A, B, K, J) in enumerate(private):
        activities.update({f'A{i}': A, f'B{i}': B, f'BZ{i}': B*z, f'AA{i}': A*A})

    def edge(source, target, flux):
        flux = Interval.cast(flux).nonnegative()
        if flux.hi > 0:
            rate = flux/activities[source]
            rates.append(dict(source=source, target=target, rate=rate.json()))

    for i, ((a, b, e), (A, B, K, J)) in enumerate(zip(pars, private)):
        ai, bi, bz, aa = f'A{i}', f'B{i}', f'BZ{i}', f'AA{i}'
        jp, jm, w = J.positive_part(), (-J).positive_part(), B*z
        for source, target, flux in [('0', ai, a), ('0', bi, b), (ai, bz, w), (bz, ai, w),
            (ai, bi, K), (ai, 'z', K), (ai, '0', w+jm), (ai, aa, jm),
            (bi, aa, e*B-jp), (bi, ai, 2*jp), (bi, '0', B-jp), (aa, bi, e*A*A)]:
            edge(source, target, flux)
    for source, target, flux in [('z', 'H', U), ('z', '2z', tau), ('z', '0', tau),
        ('2z', 'H', V), ('H', 'z', 3*H-2*V+2*tau), ('H', '2z', V-tau),
        ('H', '0', sum(row[2] for row in private)-tau)]:
        edge(source, target, flux)
    current = Interval(min(row[2].lo for row in private), min(row[2].hi for row in private)).nonnegative()
    margins = [B-J for _, B, _, J in private]
    reservoir = Interval(min(m.lo for m in margins), min(m.hi for m in margins)).nonnegative()
    rate_intervals = [Interval(*(Q(x) for x in row['rate'])) for row in rates]
    result.update(status='feasible', z=z.json(), H=H.json(),
                  private=[dict(A=A.json(), B=B.json()) for A, B, _, _ in private],
                  minimum_current=current.json(), minimum_reservoir_margin=reservoir.json(),
                  rates=rates, positive_rate_range_enclosure=[str(min(r.lo for r in rate_intervals)),
                                                             str(max(r.hi for r in rate_intervals))],
                  support_note='A rate interval containing zero leaves its edge support undecided; unspecified edges are zero.')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    workspace = Path(__file__).resolve().parents[1]
    if args.input:
        result = diagnose(json.loads(args.input.read_text(encoding='utf-8')))
    else:
        examples = []
        for n in (1, 2, 3):
            result = diagnose(dict(modules=[['1/8', '1/8', '2']]*n, u='1', v='1/4', d='1'))
            assert result['status'] == ('infeasible' if n == 1 else 'feasible')
            if n == 2:
                assert result['z'] == ['1', '1']
                assert result['positive_rate_range_enclosure'] == ['1/8', '2']
            examples.append(result)
        # Unequal modules at the same exact z=1 fixture test the heterogeneous route.
        mixed = diagnose(dict(modules=[['1/8', '1/8', '2'], ['3/8', '3/8', '1']],
                              u='1', v='1/4', d='1'))
        assert mixed['status'] == 'feasible' and mixed['z'] == ['1', '1']
        result = dict(status='PASS', cases=examples, heterogeneous_fixture=mixed,
                      note='Exact interval pilots, independently of the compiled uniform proof.')
    output = args.output or workspace/'receipts/realization_diagnostic.json'
    output.write_text(json.dumps(result, indent=2), encoding='utf-8')
    print(json.dumps(dict(status=result['status'], output=str(output))))


if __name__ == '__main__':
    main()
