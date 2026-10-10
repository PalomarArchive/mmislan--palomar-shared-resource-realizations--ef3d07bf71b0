"""Reproduce the middle-state certificate using only exact Fractions.

This checks finite matrix algebra. It does not execute Lean or establish a
machine-checked nonlinear instability theorem.
"""
import argparse
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path

def transpose(matrix):
    return list(map(list,zip(*matrix)))

def multiply(left,right):
    return [[sum((left[i][k]*right[k][j] for k in range(len(right))),F(0))
             for j in range(len(right[0]))] for i in range(len(left))]

def serial(matrix):
    return [[str(value) for value in row] for row in matrix]

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    a,b,e,u,v,d=F(2),F(4),F(1),F(4),F(2,9),F(1,10)
    A,B,z,H=F(2),F(2),F(3),F(20,3)
    field=[a-2*A+B*z+2*e*(B-A*A),b+A-(1+z)*B-e*(B-A*A),
           A-B*z-u*z+3*H-2*v*z*z,u*z+v*z*z-(2+d)*H]
    assert field==[0,0,0,0]
    J=[[-2-4*e*A,z+2*e,B,F(0)],
       [1+2*e*A,-(1+z+e),-B,F(0)],
       [F(1),-z,-B-u-4*v*z,F(3)],
       [F(0),F(0),u+2*v*z,-(2+d)]]
    Q=[[694005875236,1884029157738,-1992317651642,-2807871292060],
       [1884029157738,4750798870089,-4940539315481,-6978974003830],
       [-1992317651642,-4940539315481,4868127202745,6896580340150],
       [-2807871292060,-6978974003830,6896580340150,9619986493220]]
    D=487769384688
    assert Q==transpose(Q)
    first=multiply(transpose(J),Q)
    second=multiply(Q,J)
    identity=[[first[i][j]+second[i][j] for j in range(4)] for i in range(4)]
    assert identity==[[F(2*D if i==j else 0) for j in range(4)] for i in range(4)]
    assert D>0 and Q[0][0]>0
    report={'evidence_kind':'exact finite algebra, standard-library Fraction arithmetic',
        'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'coordinate_order':['A_0','B_0','z','H'],
        'rates':dict(zip(['a','b','e','u','v','d'],map(str,[a,b,e,u,v,d]))),
        'stationary_state':dict(zip(['A','B','z','H'],map(str,[A,B,z,H]))),
        'jacobian':serial(J),'integer_form':serial(Q),'scale':D,
        'identity':'J^T Q+Q J=2 D I; hence h^T Q J h=D sum h_i^2',
        'positive_direction':[1,0,0,0],'direction_energy':str(F(Q[0][0],2)),
        'stationary_equations_pass':True,'matrix_identity_pass':True,
        'lean_executed':False,'nonlinear_instability_formally_verified':False}
    output=args.output or Path(__file__).resolve().parents[1]/'receipts/MIDDLE_CHETAEV_AUDIT.json'
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
    print(json.dumps({key:report[key] for key in ['stationary_equations_pass',
        'matrix_identity_pass','lean_executed','nonlinear_instability_formally_verified']}))

if __name__=='__main__':main()
