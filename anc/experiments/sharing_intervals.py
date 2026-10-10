"""Small exact interval study. No floating computation certifies any bound."""
from fractions import Fraction as Q
from pathlib import Path
import json, math

root = Path(__file__).resolve().parents[1]

def B(z): return Q(3,8)/(z+2)
def G(z,v,d,u): return (v*(1+2*d)*z*z-u*(1-d)*z)/(2+d)
def polynomial(z,n,v=Q(1,4),d=Q(1),u=Q(1)):
    a = z*B(z)+G(z,v,d,u)/n
    return 2*a*a+a-Q(1,4)-B(z)

def bracket(f,lo,hi,bits=72):
    assert f(lo)<=0<=f(hi)
    for _ in range(bits):
        mid=(lo+hi)/2
        if f(mid)==0: return mid,mid
        if f(mid)<0: lo=mid
        else: hi=mid
    return lo,hi

def a_root(z):
    return bracket(lambda a:2*a*a+a-Q(1,4)-B(z),Q(0),Q(1),72)

rlo,rhi=bracket(lambda z:13*z*z-20*z-56,Q(2),Q(4))
cases=[]
for n in [1,2,3,4,8,16,64,256]:
    lo,hi=bracket(lambda z:polynomial(z,n),Q(0),Q(4))
    alo,_=a_root(hi)
    _,ahi=a_root(lo)
    k=(Q(1,4)*lo*lo/n,Q(1,4)*hi*hi/n)
    m=(Q(1,4)-ahi,Q(1,4)-alo)
    gap=(n*(rlo-hi),n*(rhi-lo))
    display_lo=Q(lo.numerator*10**12//lo.denominator,10**12)
    display_hi=Q(-(-hi.numerator*10**12//hi.denominator),10**12)
    assert polynomial(display_lo,n)<=0<=polynomial(display_hi,n)
    assert polynomial(lo,n)<=0<=polynomial(hi,n)
    if n>=3: assert lo>1 and k[0]>0 and m[0]>0
    if n==1: assert hi<1 and m[1]<0
    cases.append(dict(n=n,z=[str(lo),str(hi)],z_decimal=[float(lo),float(hi)],
                      certified_display_interval=[str(display_lo),str(display_hi)],
                      K=[str(x) for x in k],reservoir_margin=[str(x) for x in m],
                      scaled_gap=[str(x) for x in gap],scaled_gap_decimal=[float(x) for x in gap]))

perturb=[]
for d in [Q(9,10),Q(1),Q(11,10)]:
    lo,hi=bracket(lambda z:polynomial(z,3,d=d),Q(1),Q(4))
    alo,_=a_root(hi); _,ahi=a_root(lo)
    assert lo>=1 and Q(1,4)-ahi>0 and G(lo,Q(1,4),d,Q(1))>0
    perturb.append(dict(d=str(d),z=[str(lo),str(hi)],z_decimal=[float(lo),float(hi)],
                        reservoir_margin=[str(Q(1,4)-ahi),str(Q(1,4)-alo)]))

rates=[('0 -> Ai',Q(1,8)),('0 -> Bi',Q(1,8)),('Ai -> Bi+z',Q(1,2)),
       ('Bi+z -> Ai',Q(1)),('Ai -> Bi',Q(1,2)),('Ai -> z',Q(1,2)),
       ('Ai -> 0',Q(1,2)),('Bi -> 2Ai',Q(1)),('Bi -> Ai',Q(2)),('2Ai -> Bi',Q(2)),
       ('z -> H',Q(1)),('2z -> H',Q(1,4)),('H -> z',Q(9,5)),
       ('H -> 2z',Q(3,5)),('H -> 0',Q(3,5))]
assert min(k for _,k in rates)==Q(1,8) and max(k for _,k in rates)==2
# Rational verification of the exact boundary witness is also exported by Lean.
A=Q(1,4); b=Q(1,8); z=Q(1); h=Q(5,12)
assert Q(1,8)-2*A+b*z+4*(b-A*A)==0
assert Q(1,8)+A-(1+z)*b-2*(b-A*A)==0
assert 2*(A-b*z)-z+3*h-Q(1,2)*z*z==0
assert z+Q(1,4)*z*z-3*h==0

# Illustrative derivative-based constant, explicitly not a certified number.
r=float((rlo+rhi)/2)
br=float(B((rlo+rhi)/2)); ar=(-1+math.sqrt(3+8*br))/4
bp=-3/(8*(r+2)**2); ap=bp/(1+4*ar); kp=ap-br-r*bp
constant=(r*r/4)/(-kp)
result=dict(method='72 exact rational bisections; sign-equivalent quadratic relation for A; scalar monotonicity supplies root uniqueness',
            assumptions='a=b=1/8,e=2,u=1,v=1/4; d=1 except named perturbations; no transfer',
            current_cut=[str(rlo),str(rhi)],cases=cases,perturbations=perturb,
            boundary_state=dict(A='1/4',B='1/8',z='1',H='5/12'),
            boundary_rates=[dict(edge=e,rate=str(k)) for e,k in rates],
            asymptotic_constant_illustrative=constant)
(root/'receipts/sharing_intervals.json').write_text(json.dumps(result,indent=2))
print(json.dumps({k:result[k] for k in ['method','asymptotic_constant_illustrative']}))
for c in cases: print(c['n'],c['z_decimal'],c['scaled_gap_decimal'])
print('Exact rates range [1/8,2]; all certified checks PASS.')
