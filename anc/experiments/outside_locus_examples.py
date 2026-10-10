"""Exact rational witnesses for the homogeneous family with d < 1.

Standard-library only (fractions).  Two certificates are produced:

(a) INSTABILITY.  A rational positive equilibrium (A, B, z, H) of a one-module
    system with rational parameters at which the constant coefficient
    c4 = det(M) of the Jacobian characteristic polynomial is negative.  Since
    non-real eigenvalues of a real matrix come in conjugate pairs with positive
    product, det(M) < 0 forces a positive real eigenvalue, hence the equilibrium
    is unstable (no Routh--Hurwitz theorem is needed for this direction).

(b) MULTISTATIONARITY.  For the same rational parameters, the scalar residual
    R(z) = G(z) - n K(z) is shown to change sign three times on rational test
    points, using the exact sign-equivalent quadratic comparison (no square
    roots are evaluated), so the system has at least three positive
    equilibria.  Together with strict monotonicity of the resource branch
    this is an exact counterpart of the uniqueness proved for d >= 1.

Construction: choose rational z, A, B, e, u, d; private stationarity fixes
a, b; the z- and H-equations fix v rationally.  Search small rationals for a
witness with a, b, v > 0 and c4 < 0, then certify (b) by exact sign checks.
"""
from fractions import Fraction as Q
from itertools import product
import json
import sys
from pathlib import Path


def params_from_state(A, B, z, e, u, d, n=1):
    """Rational parameters making (A, B, z, H) a stationary state."""
    c = B * (z + 2)                       # (z+2)B = a + 2b
    s = e * A * A + A - (e - 1) * B       # eA^2 + A = s + (e-1)B
    a = 2 * s - c
    b = c - s
    K = A - B * z
    # z-equation with H = (uz + vz^2)/(2+d):
    #   nK - uz + 3(uz+vz^2)/(2+d) - 2vz^2 = 0
    coeff_v = z * z * (Q(3) / (2 + d) - 2)
    rhs = u * z - 3 * u * z / (2 + d) - n * K
    v = rhs / coeff_v
    H = (u * z + v * z * z) / (2 + d)
    return a, b, v, H


def jacobian_c4(A, B, z, e, u, v, d, n=1):
    """Constant coefficient c4 = det(M) of the average block (equals det J for n=1)."""
    w = 2 * e * A
    beta = 1 + w
    D = n * B
    t = v * z
    M = [[-2 * beta, z + 2 * e, 1, 0],
         [beta, -(1 + z + e), -1, 0],
         [D, -D * z, -D - u - 4 * t, 3],
         [0, 0, u + 2 * t, -(2 + d)]]
    return det(M)


def det(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    total = Q(0)
    for j in range(n):
        minor = [row[:j] + row[j + 1:] for row in M[1:]]
        total += (-1) ** j * M[0][j] * det(minor)
    return total


def residual_sign(z, a, b, e, u, v, d, n):
    """Exact sign of R(z) = G(z) - n K(z) at rational z > 0 (no square roots)."""
    c = a + 2 * b
    s = a + b
    B = c / (z + 2)
    T = s + (e - 1) * B
    G = (v * (1 + 2 * d) * z * z - u * (1 - d) * z) / (2 + d)
    # R <= 0  <=>  G <= nK  <=>  A_target := zB + G/n <= A(z).
    At = z * B + G / n
    if At < 0:
        return -1          # A(z) > 0 > A_target
    val = e * At * At + At - T   # increasing in At on [0, inf); zero at A(z)
    return -1 if val < 0 else (1 if val > 0 else 0)


def search():
    e_vals = [Q(1), Q(2), Q(1, 2)]
    d_vals = [Q(1, 10), Q(1, 4), Q(1, 2)]
    for e, d in product(e_vals, d_vals):
        for z in [Q(k, 2) for k in range(1, 25)]:
            for A in [Q(k, 2) for k in range(1, 25)]:
                for B in [Q(k, 2) for k in range(1, 25)]:
                    for u in [Q(1), Q(2), Q(4), Q(8), Q(16)]:
                        a, b, v, H = params_from_state(A, B, z, e, u, d)
                        if a <= 0 or b <= 0 or v <= 0:
                            continue
                        c4 = jacobian_c4(A, B, z, e, u, v, d)
                        if c4 < 0:
                            yield dict(A=A, B=B, z=z, H=H, e=e, u=u, d=d, a=a, b=b, v=v, c4=c4)


def sign_changes(w):
    a, b, e, u, v, d = (w[k] for k in ('a', 'b', 'e', 'u', 'v', 'd'))
    grid = [Q(2 * k + 1, 16) for k in range(0, 800)]   # odd sixteenths: no witness root on the grid
    signs = [(z, residual_sign(z, a, b, e, u, v, d, 1)) for z in grid]
    changes = []
    for (z1, s1), (z2, s2) in zip(signs, signs[1:]):
        if s1 != s2 and s1 != 0 and s2 != 0:
            changes.append((z1, s1, z2, s2))
    return changes


def main():
    out = Path(__file__).resolve().parents[1] / 'receipts' / 'outside_locus_examples.json'
    best = None
    found = 0
    for w in search():
        found += 1
        changes = sign_changes(w)
        if len(changes) < 3:
            continue
        size = sum(len(str(w[k])) for k in ('a', 'b', 'v', 'c4', 'H', 'A', 'B', 'z'))
        if best is None or size < best[0]:
            best = (size, w, changes)
        if found >= 400:
            break
    assert best is not None, 'no witness found'
    _, w, changes = best
    a, b, e, u, v, d = (w[k] for k in ('a', 'b', 'e', 'u', 'v', 'd'))
    print('witnesses scanned:', found, file=sys.stderr)
    # The witness state is itself a root (stationary), the middle one of the three brackets.
    assert residual_sign(w['z'], a, b, e, u, v, d, 1) == 0
    assert changes[0][2] < w['z'] < changes[2][0]
    # Re-derive stationarity of the witness state exactly from the four field equations.
    A, B, z, H = (w[k] for k in ('A', 'B', 'z', 'H'))
    fA = a - 2 * A + B * z + 2 * e * (B - A * A)
    fB = b + A - (1 + z) * B - e * (B - A * A)
    fz = (A - B * z) - u * z + 3 * H - 2 * v * z * z
    fH = u * z + v * z * z - (2 + d) * H
    assert fA == 0 and fB == 0 and fz == 0 and fH == 0
    # Local realization margins at the witness (for the record).
    K = A - B * z
    J = e * (B - A * A)
    report = dict(
        parameters={k: str(w[k]) for k in ('a', 'b', 'e', 'u', 'v', 'd')},
        module_count=1,
        unstable_state={k: str(w[k]) for k in ('A', 'B', 'z', 'H')},
        c4_det_jacobian=str(w['c4']),
        current_margin_K=str(K),
        reservoir_margin_B_minus_J=str(B - J),
        residual_sign_brackets=[[str(z1), s1, str(z2), s2] for (z1, s1, z2, s2) in changes],
        method='exact Fraction arithmetic; c4 = det(J) by cofactor expansion; '
               'R signs via the increasing-quadratic comparison (no square roots)',
    )
    out.write_text(json.dumps(report, indent=1), encoding='utf-8')
    print(json.dumps(report, indent=1))
    return 0


if __name__ == '__main__':
    sys.exit(main())
