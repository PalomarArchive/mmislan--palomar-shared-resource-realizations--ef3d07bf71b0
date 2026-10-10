"""Small exact Fraction calculation; no search, Lean emission, or producer writes."""
from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path
import datetime,json
HERE=Path(__file__).resolve().parents[1]/'receipts'
def add(a,b):
    r=[Q(0)]*max(len(a),len(b))
    for i,x in enumerate(a):r[i]+=x
    for i,x in enumerate(b):r[i]+=x
    return r
def mul(a,b):
    r=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return r
def charpoly(M):
    n=len(M);out=[Q(0)]
    for perm in permutations(range(n)):
        term=[Q((-1)**sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n)))]
        for i,j in enumerate(perm):term=mul(term,[-M[i][j],Q(i==j)])
        out=add(out,term)
    return out
a,b,e,u,v,d=map(Q,('2','4','1','4','2/9','1/10'))
states=[]
for z in map(Q,('3/2','3','7')):
    A=Q(2);B=Q(10)/(z+2);H=(u*z+v*z*z)/(2+d)
    field=[a-2*A+B*z+2*e*(B-A*A),b+A-(1+z)*B-e*(B-A*A),
        A-B*z-u*z+3*H-2*v*z*z,u*z+v*z*z-(2+d)*H]
    assert all(x==0 for x in field)
    J=[[-2-4*e*A,z+2*e,B,Q(0)],[1+2*e*A,-(1+z+e),-B,Q(0)],
       [Q(1),-z,-B-u-4*v*z,Q(3)],[Q(0),Q(0),u+2*v*z,-(2+d)]]
    c4,c3,c2,c1,leading=charpoly(J);assert leading==1
    delta2=c1*c2-c3;delta3=c1*c2*c3-c3*c3-c1*c1*c4
    states.append({'A':str(A),'B':str(B),'z':str(z),'H':str(H),
        'stationary_exact':True,'coefficients':[str(c1),str(c2),str(c3),str(c4)],
        'delta2':str(delta2),'delta3':str(delta3),
        'strict_hurwitz_arithmetic':all(x>0 for x in (c1,c2,c3,c4,delta2,delta3)),
        'characteristic_at_zero':str(c4),'characteristic_at_one':str(1+c1+c2+c3+c4)})
report={'created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'parameters':dict(zip(('a','b','e','u','v','d'),map(str,(a,b,e,u,v,d)))),
    'method':'Exact Fraction arithmetic and the 24-term determinant of the actual unscaled Jacobian',
    'states':states,'residual_factorization':'63*(z+2)*R(z)=4*(z-3)*(2*z-3)*(z-7)',
    'kernel_verified':False,'nonlinear_stability_verified':False,'source_producer_modified':False}
(HERE/'EXACT_COUNTEREXAMPLE_AUDIT.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
print(json.dumps(report))
