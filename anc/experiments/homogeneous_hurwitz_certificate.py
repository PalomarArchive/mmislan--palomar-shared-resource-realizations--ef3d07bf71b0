"""Exact algebra certificate for the homogeneous untransported family.

Standard-library only; integer polynomial arithmetic; no floating point, no
symbolic-simplification oracle, no trajectory simulation.

Variables (all strictly positive at a positive equilibrium):
    w = 2 e A,  z,  e,  D = n B,  u,  t = v z,  d.
The average-block matrix of the Jacobian in scaled coordinates is

    M = [[-2 beta, z+2e,       1,        0     ],
         [ beta,  -(1+z+e),   -1,        0     ],
         [ D,     -D z,       -D-u-4t,   3     ],
         [ 0,      0,          u+2t,    -(2+d) ]],   beta = 1 + w.

(The entry d(z-dot)/dH equals 3 for every d; only d(H-dot)/dH depends on d.)

This script
  1. derives det(lambda I - M) by its permutation expansion,
  2. checks it equals lambda^4 + c1 lambda^3 + c2 lambda^2 + c3 lambda + c4
     for explicit c1..c4, and checks the grouped forms printed in the paper,
  3. checks the transverse block characteristic polynomial,
  4. substitutes d = 1 + delta and expands the quartic Hurwitz determinants
     Delta2 = c1 c2 - c3 and Delta3 = c1 c2 c3 - c3^2 - c1^2 c4; it verifies
     that every coefficient of c1..c4, Delta2, Delta3 is a positive integer in
     the variables (w, z, e, D, u, t, delta), so all are positive whenever the
     six kinetic variables are positive and d >= 1,
  5. optionally emits a Lean 4 file containing the same identities so that the
     kernel re-checks them (--emit-lean PATH).

The d = 1 specialisation reproduces the counts 65 / 368 of the review
supplement; the delta-form polynomials have 100 / 926 monomials.  For d < 1
the coefficient c3 contains the monomials -(1+e)u, so the monomial-positivity
argument does not extend below d = 1 (this says nothing about actual
equilibria there).
"""
from __future__ import annotations

import argparse
import json
import sys
from collections import defaultdict
from itertools import permutations
from pathlib import Path

NAMES = ['w', 'z', 'e', 'D', 'u', 't', 'd', 'lam']
DELTA_NAMES = ['w', 'z', 'e', 'D', 'u', 't', 'δ', 'lam']
N = len(NAMES)
ZERO = (0,) * N
D_INDEX = NAMES.index('d')


class Poly:
    def __init__(self, value=0):
        raw = value if isinstance(value, dict) else {ZERO: value}
        self.c = {k: v for k, v in raw.items() if v != 0}

    def __add__(self, other):
        other = other if isinstance(other, Poly) else Poly(other)
        out = defaultdict(int, self.c)
        for k, v in other.c.items():
            out[k] += v
        return Poly(dict(out))

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.c.items()})

    def __sub__(self, other):
        return self + (-1) * other

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = other if isinstance(other, Poly) else Poly(other)
        out = defaultdict(int)
        for a, x in self.c.items():
            for b, y in other.c.items():
                out[tuple(i + j for i, j in zip(a, b))] += x * y
        return Poly(dict(out))

    __rmul__ = __mul__

    def __pow__(self, power):
        out = Poly(1)
        for _ in range(power):
            out = out * self
        return out

    def coeff_in(self, index, k):
        """Coefficient of variable[index]^k, as a polynomial in the others."""
        return Poly({key[:index] + (0,) + key[index + 1:]: v
                     for key, v in self.c.items() if key[index] == k})

    def substitute_const(self, index, value):
        out = defaultdict(int)
        for key, v in self.c.items():
            k = list(key)
            p = k[index]
            k[index] = 0
            out[tuple(k)] += v * value ** p
        return Poly(dict(out))

    def shift(self, index, offset=1):
        """Substitute variable[index] -> offset + variable[index]."""
        unit = Poly({tuple(int(i == index) for i in range(N)): 1})
        out = Poly()
        for key, v in self.c.items():
            k = list(key)
            p = k[index]
            k[index] = 0
            out = out + Poly({tuple(k): v}) * (offset + unit) ** p
        return out

    def lean(self, names=None):
        names = names or NAMES
        terms = []
        for key, v in sorted(self.c.items(), reverse=True):
            mon = ' * '.join(f'{n}^{p}' if p > 1 else n
                             for n, p in zip(names, key) if p)
            if mon:
                terms.append(f'{v} * {mon}' if v != 1 else mon)
            else:
                terms.append(str(v))
        return ' + '.join(terms) if terms else '0'


def determinant(M):
    out = Poly()
    n = len(M)
    for p in permutations(range(n)):
        inversions = sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n))
        term = Poly((-1) ** inversions)
        for i, j in enumerate(p):
            term = term * M[i][j]
        out = out + term
    return out


def build():
    w, z, e, D, u, t, d, lam = [
        Poly({tuple(int(i == j) for i in range(N)): 1}) for j in range(N)]
    beta = 1 + w
    M = [[-2 * beta, z + 2 * e, 1, 0],
         [beta, -(1 + z + e), -1, 0],
         [D, -D * z, -D - u - 4 * t, 3],
         [0, 0, u + 2 * t, -(2 + d)]]
    char = determinant([[int(i == j) * lam - M[i][j] for j in range(4)]
                        for i in range(4)])
    c = [char.coeff_in(7, k) for k in range(5)]
    assert c[4].c == {ZERO: 1}
    c1, c2, c3, c4 = c[3], c[2], c[1], c[0]
    rebuilt = lam ** 4 + c1 * lam ** 3 + c2 * lam ** 2 + c3 * lam + c4
    assert not (char - rebuilt).c
    alpha = 2 * beta + 1 + z + e
    b0 = beta * (z + 2)
    transverse = [[-2 * beta, z + 2 * e], [beta, -(1 + z + e)]]
    char2 = determinant([[int(i == j) * lam - transverse[i][j]
                          for j in range(2)] for i in range(2)])
    assert not (char2 - (lam ** 2 + alpha * lam + b0)).c
    D2 = c1 * c2 - c3
    D3 = c1 * c2 * c3 - c3 * c3 - c1 * c1 * c4
    return dict(c1=c1, c2=c2, c3=c3, c4=c4, D2=D2, D3=D3, alpha=alpha, b0=b0,
                beta=beta, z=z, e=e, D=D, u=u, t=t, d=d)


def structured_checks(parts):
    """Verify the grouped formulas printed in the paper:
    chi(lam) = chi_1(lam) + (d - 1) chi_3(lam), where chi_1 is the d = 1 polynomial and
    chi_3 = lam^3 + p1 lam^2 + p2 lam + p3 is the characteristic polynomial of the
    upper-left 3 x 3 block."""
    c1, c2, c3, c4 = (parts[k] for k in ('c1', 'c2', 'c3', 'c4'))
    alpha, b0, beta = parts['alpha'], parts['b0'], parts['beta']
    z, e, D, u, t, d = (parts[k] for k in ('z', 'e', 'D', 'u', 't', 'd'))
    f1 = [alpha + D + u + 4 * t + 3,
          b0 + alpha * (u + 4 * t + 3) + 6 * t + D * (2 * beta + e + 3),
          b0 * (u + 4 * t + 3) + 6 * alpha * t + D * (8 * beta + 4 * e - 1),
          3 * D * (2 * beta + e - 1) + 6 * b0 * t]
    p = [Poly(1),
         alpha + D + u + 4 * t,
         b0 + alpha * (u + 4 * t) + D * (2 * beta + e),
         D * (2 * beta + e - 1) + b0 * (u + 4 * t)]
    for k, ck in enumerate((c1, c2, c3, c4)):
        assert not (ck - (f1[k] + (d - 1) * p[k])).c, f'c{k + 1} grouped form mismatch'
    lam = Poly({tuple(int(i == 7) for i in range(N)): 1})
    M3 = [[-2 * beta, z + 2 * e, 1], [beta, -(1 + z + e), -1], [D, -D * z, -D - u - 4 * t]]
    chi3 = determinant([[int(i == j) * lam - M3[i][j] for j in range(3)] for i in range(3)])
    assert not (chi3 - (lam ** 3 + p[1] * lam ** 2 + p[2] * lam + p[3])).c, 'chi_3 mismatch'


def check_positive(name, P):
    assert P.c, f'{name} is zero'
    neg = {k: v for k, v in P.c.items() if v < 0}
    assert not neg, f'{name} has negative coefficients: {list(neg.items())[:5]}'
    return len(P.c), P.c.get(ZERO, 0)


LEAN_HEADER = '''import Mathlib

/-!
# Hurwitz certificate for the homogeneous shared-resource family

Generated by `problem_workspaces/RAF_broader_realization_criteria/experiments/
homogeneous_hurwitz_certificate.py`.  Do not edit by hand.

Variables: `w = 2eA`, `z`, `e`, `D = nB`, `u`, `t = vz`, all positive at a
positive equilibrium of the homogeneous untransported family, and the removal
rate `d`.  The kernel checks (i) the characteristic polynomial of the scaled
average block and of the transverse block, (ii) strict positivity of the four
coefficients and of the two remaining quartic Hurwitz determinants on the open
orthant whenever `1 ≤ d`, and (iii) that every root of a quadratic with
positive coefficients has negative real part.

The Jacobian computation, the symmetry block decomposition, the quartic
Routh--Hurwitz criterion and the nonlinear linearization theorem are
conventional steps recorded in the paper; they are not formalized here.
-/

namespace SharedResourceRealizations

/-- Scaled average block of the Jacobian of the homogeneous family. -/
noncomputable def averageBlock (w z e D u t d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-2 * (1 + w), z + 2 * e, 1, 0;
     1 + w, -(1 + z + e), -1, 0;
     D, -D * z, -D - u - 4 * t, 3;
     0, 0, u + 2 * t, -(2 + d)]

/-- Transverse (zero-sum) block of the Jacobian of the homogeneous family. -/
noncomputable def transverseBlock (w z e : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-2 * (1 + w), z + 2 * e; 1 + w, -(1 + z + e)]

'''

POSITIVITY_TEMPLATE = '''set_option maxHeartbeats 4000000 in
/-- {doc} -/
theorem {name} (w z e D u t d : ℝ) (hw : 0 < w) (hz : 0 < z)
    (he : 0 < e) (hD : 0 < D) (hu : 0 < u) (ht : 0 < t) (hd : 1 ≤ d) :
    0 < {expr} := by
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ d = 1 + δ := ⟨d - 1, by linarith, by ring⟩
  have h : {expr_delta} =
      {poly} := by
    unfold {unfold}
    ring
  rw [h]
  positivity
'''

DET_EXPLICIT = '''set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- Laplace expansion of the explicit resolvent along its first row. -/
theorem averageBlock_resolvent_det (w z e D u t d lam : ℝ) :
    (!![lam + 2 * (1 + w), -(z + 2 * e), -1, 0;
         -(1 + w), lam + (1 + z + e), 1, 0;
         -D, D * z, lam + D + u + 4 * t, -3;
         0, 0, -(u + 2 * t), lam + (2 + d)] : Matrix (Fin 4) (Fin 4) ℝ).det =
      (lam + 2 * (1 + w)) * ((lam + (1 + z + e)) * ((lam + D + u + 4 * t) * (lam + (2 + d)) - 3 * (u + 2 * t))
          - 1 * (D * z * (lam + (2 + d)))) + (z + 2 * e) * ((-(1 + w)) * ((lam + D + u + 4 * t) * (lam + (2 + d)) - 3 * (u + 2 * t)) - 1 * (-D * (lam + (2 + d))))
          - ((-(1 + w)) * (D * z * (lam + (2 + d))) - (lam + (1 + z + e)) * (-D * (lam + (2 + d)))) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.det_fin_three]
  ring

'''

DET_TACTIC = '''  rw [averageBlock_resolvent, averageBlock_resolvent_det]
  unfold hurwitzC1 hurwitzC2 hurwitzC3 hurwitzC4
  ring'''


def emit_lean(parts, path, det_tactic=DET_TACTIC):
    c1, c2, c3, c4, D2, D3 = (parts[k] for k in ('c1', 'c2', 'c3', 'c4', 'D2', 'D3'))
    vars7 = 'w z e D u t d'
    args = 'w z e D u t d'
    args_delta = 'w z e D u t (1 + δ)'
    lines = [LEAN_HEADER]
    for name, P in (('hurwitzC1', c1), ('hurwitzC2', c2), ('hurwitzC3', c3)):
        lines.append('/-- Coefficient of the characteristic polynomial (explicit form). -/')
        lines.append(f'noncomputable def {name} ({vars7} : ℝ) : ℝ :=\n  {P.lean()}\n')
    lines.append('set_option linter.unusedVariables false in')
    lines.append('/-- Constant coefficient of the characteristic polynomial; it does not involve `u`. -/')
    lines.append(f'noncomputable def hurwitzC4 ({vars7} : ℝ) : ℝ :=\n  {c4.lean()}\n')
    lines.append('''/-- Characteristic polynomial of the transverse block: `λ² + αλ + β(z+2)`. -/
theorem transverseBlock_charpoly (w z e lam : ℝ) :
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - transverseBlock w z e).det =
      lam ^ 2 + (2 * (1 + w) + 1 + z + e) * lam + (1 + w) * (z + 2) := by
  simp [transverseBlock, Matrix.det_fin_two]
  ring

/-- The resolvent `λI − M` written out explicitly. -/
theorem averageBlock_resolvent (w z e D u t d lam : ℝ) :
    lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - averageBlock w z e D u t d =
      !![lam + 2 * (1 + w), -(z + 2 * e), -1, 0;
         -(1 + w), lam + (1 + z + e), 1, 0;
         -D, D * z, lam + D + u + 4 * t, -3;
         0, 0, -(u + 2 * t), lam + (2 + d)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [averageBlock] <;> ring

''' + DET_EXPLICIT + '''set_option maxHeartbeats 2000000 in
/-- Characteristic polynomial of the scaled average block. -/
theorem averageBlock_charpoly (w z e D u t d lam : ℝ) :
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - averageBlock w z e D u t d).det =
      lam ^ 4 + hurwitzC1 w z e D u t d * lam ^ 3 + hurwitzC2 w z e D u t d * lam ^ 2 +
        hurwitzC3 w z e D u t d * lam + hurwitzC4 w z e D u t d := by
''' + det_tactic + '\n')
    c_exprs = [f'hurwitzC{k} {args}' for k in (1, 2, 3, 4)]
    c_delta = [f'hurwitzC{k} {args_delta}' for k in (1, 2, 3, 4)]
    for k, P in enumerate((c1, c2, c3, c4), start=1):
        Pd = P.shift(D_INDEX, 1)
        lines.append(POSITIVITY_TEMPLATE.format(
            doc=f'Coefficient `c{k}` is positive on the open orthant for `1 ≤ d` '
                f'({len(Pd.c)} monomials in `δ = d − 1`, all positive).',
            name=f'hurwitzC{k}_pos', expr=c_exprs[k - 1], expr_delta=c_delta[k - 1],
            poly=Pd.lean(DELTA_NAMES), unfold=f'hurwitzC{k}'))
    D2d = D2.shift(D_INDEX, 1)
    lines.append(POSITIVITY_TEMPLATE.format(
        doc=f'Second Hurwitz determinant `c₁c₂ − c₃`: {len(D2d.c)} monomials in `δ = d − 1`, all positive.',
        name='hurwitz_delta2_pos',
        expr=f'{c_exprs[0]} * {c_exprs[1]} - {c_exprs[2]}',
        expr_delta=f'{c_delta[0]} * {c_delta[1]} - {c_delta[2]}',
        poly=D2d.lean(DELTA_NAMES), unfold='hurwitzC1 hurwitzC2 hurwitzC3'))
    # Delta3 is split into chunks of at most 100 monomials so that no single
    # expression is deep enough to exhaust the elaborator's recursion depth.
    D3d = D3.shift(D_INDEX, 1)
    items = sorted(D3d.c.items(), reverse=True)
    chunks = [dict(items[i:i + 50]) for i in range(0, len(items), 50)]
    for k, ch in enumerate(chunks, start=1):
        lines.append('set_option linter.unusedVariables false in')
        lines.append('set_option maxHeartbeats 2000000 in')
        lines.append(f'/-- Part {k} of the expanded third Hurwitz determinant ({len(ch)} monomials, all positive). -/')
        lines.append(f'noncomputable def hurwitzDelta3Part{k} (w z e D u t δ : ℝ) : ℝ :=\n'
                     f'  {Poly(ch).lean(DELTA_NAMES)}\n')
    part_names = ' '.join(f'hurwitzDelta3Part{k}' for k in range(1, len(chunks) + 1))
    part_sum = ' + '.join(f'hurwitzDelta3Part{k} w z e D u t δ' for k in range(1, len(chunks) + 1))
    lines.append(f'''set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
/-- Third Hurwitz determinant `c₁c₂c₃ − c₃² − c₁²c₄`: {len(D3d.c)} monomials in `δ = d − 1`
(split into {len(chunks)} parts), all positive. -/
theorem hurwitz_delta3_pos (w z e D u t d : ℝ) (hw : 0 < w) (hz : 0 < z)
    (he : 0 < e) (hD : 0 < D) (hu : 0 < u) (ht : 0 < t) (hd : 1 ≤ d) :
    0 < {c_exprs[0]} * {c_exprs[1]} * {c_exprs[2]} - ({c_exprs[2]}) ^ 2 - ({c_exprs[0]}) ^ 2 * {c_exprs[3]} := by
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ d = 1 + δ := ⟨d - 1, by linarith, by ring⟩
  have h : {c_delta[0]} * {c_delta[1]} * {c_delta[2]} - ({c_delta[2]}) ^ 2 - ({c_delta[0]}) ^ 2 * {c_delta[3]} =
      {part_sum} := by
    unfold hurwitzC1 hurwitzC2 hurwitzC3 hurwitzC4 {part_names}
    ring
  rw [h]
  unfold {part_names}
  positivity
''')
    lines.append('''/-- Every complex root of `λ² + αλ + b` with `α, b > 0` has negative real part. -/
theorem quadratic_roots_negative_real (α b : ℝ) (hα : 0 < α) (hb : 0 < b) (lam : ℂ)
    (h : lam ^ 2 + (α : ℂ) * lam + (b : ℂ) = 0) : lam.re < 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [sq, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im] at hre him
  by_contra hx
  push Not at hx
  have him' : lam.im * (2 * lam.re + α) = 0 := by linarith
  rcases mul_eq_zero.mp him' with h0 | h0
  · rw [h0] at hre
    nlinarith
  · linarith

/-- The transverse block is Hurwitz for every positive `w, z, e`: each eigenvalue, as a
root of its characteristic polynomial, has negative real part. -/
theorem transverseBlock_hurwitz (w z e : ℝ) (hw : 0 < w) (hz : 0 < z) (he : 0 < e)
    (lam : ℂ) (h : lam ^ 2 + ((2 * (1 + w) + 1 + z + e : ℝ) : ℂ) * lam +
      (((1 + w) * (z + 2) : ℝ) : ℂ) = 0) : lam.re < 0 :=
  quadratic_roots_negative_real _ _ (by positivity) (by positivity) lam h

/-- Aggregate: for `1 ≤ d` the quartic Routh--Hurwitz inequalities for the average block
hold on the open orthant, together with the characteristic polynomial identity. -/
theorem homogeneous_hurwitz_certificate (w z e D u t d : ℝ) (hw : 0 < w) (hz : 0 < z)
    (he : 0 < e) (hD : 0 < D) (hu : 0 < u) (ht : 0 < t) (hd : 1 ≤ d) :
    (∀ lam : ℝ, (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - averageBlock w z e D u t d).det =
      lam ^ 4 + hurwitzC1 w z e D u t d * lam ^ 3 + hurwitzC2 w z e D u t d * lam ^ 2 +
        hurwitzC3 w z e D u t d * lam + hurwitzC4 w z e D u t d) ∧
    0 < hurwitzC1 w z e D u t d ∧ 0 < hurwitzC2 w z e D u t d ∧
    0 < hurwitzC3 w z e D u t d ∧ 0 < hurwitzC4 w z e D u t d ∧
    0 < hurwitzC1 w z e D u t d * hurwitzC2 w z e D u t d - hurwitzC3 w z e D u t d ∧
    0 < hurwitzC1 w z e D u t d * hurwitzC2 w z e D u t d * hurwitzC3 w z e D u t d -
      (hurwitzC3 w z e D u t d) ^ 2 - (hurwitzC1 w z e D u t d) ^ 2 * hurwitzC4 w z e D u t d :=
  ⟨fun lam => averageBlock_charpoly w z e D u t d lam,
    hurwitzC1_pos w z e D u t d hw hz he hD hu ht hd,
    hurwitzC2_pos w z e D u t d hw hz he hD hu ht hd,
    hurwitzC3_pos w z e D u t d hw hz he hD hu ht hd,
    hurwitzC4_pos w z e D u t d hw hz he hD hu ht hd,
    hurwitz_delta2_pos w z e D u t d hw hz he hD hu ht hd,
    hurwitz_delta3_pos w z e D u t d hw hz he hD hu ht hd⟩

end SharedResourceRealizations
''')
    Path(path).write_text('\n'.join(lines), encoding='utf-8')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--emit-lean', default=None)
    ap.add_argument('--receipt', default=None)
    args = ap.parse_args()
    parts = build()
    structured_checks(parts)
    report = {'matrix': 'rows: [-2b, z+2e, 1, 0], [b, -(1+z+e), -1, 0], '
                        '[D, -Dz, -D-u-4t, 3], [0, 0, u+2t, -(2+d)], b = 1+w',
              'positivity_domain': 'w,z,e,D,u,t > 0 and d = 1 + delta, delta >= 0'}
    for name in ('c1', 'c2', 'c3', 'c4', 'D2', 'D3'):
        P = parts[name].shift(D_INDEX, 1)
        count, const = check_positive(name, P)
        report[name] = dict(monomials_in_delta_form=count, constant=const)
        print(f'{name}: {count} monomials in (w,z,e,D,u,t,delta), constant {const}, '
              'all coefficients positive')
    D2_1 = parts['D2'].substitute_const(D_INDEX, 1)
    D3_1 = parts['D3'].substitute_const(D_INDEX, 1)
    n2, k2 = check_positive('Delta2(d=1)', D2_1)
    n3, k3 = check_positive('Delta3(d=1)', D3_1)
    assert (n2, k2) == (65, 60), (n2, k2)
    assert (n3, k3) == (368, 360), (n3, k3)
    report['d_equals_1'] = dict(Delta2=dict(monomials=n2, constant=k2),
                                Delta3=dict(monomials=n3, constant=k3))
    print(f'd=1 specialisation: Delta2 {n2}/{k2}, Delta3 {n3}/{k3} (matches supplement)')
    neg_c3 = {k: v for k, v in parts['c3'].c.items() if v < 0}
    report['c3_negative_monomials_in_d_form'] = [
        (' * '.join(f'{n}^{p}' if p > 1 else n for n, p in zip(NAMES, k) if p), v)
        for k, v in neg_c3.items()]
    print('c3 negative monomials in d-form (why d >= 1 is required):',
          report['c3_negative_monomials_in_d_form'])
    print('Characteristic identities and quartic Hurwitz inequalities verified exactly for d >= 1.')
    if args.emit_lean:
        emit_lean(parts, args.emit_lean)
        print('Lean file written to', args.emit_lean)
    if args.receipt:
        Path(args.receipt).write_text(json.dumps(report, indent=1), encoding='utf-8')
    return 0


if __name__ == '__main__':
    sys.exit(main())
