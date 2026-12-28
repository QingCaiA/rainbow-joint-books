"""Integer cross-checks for the finite thresholds. Not a proof of the theorem."""
import json
def parameters(d):
    F=(d+2)**2*(12*(d+1)+8)
    E=F+2*d+3
    G=64*(d+1)
    p=G*d+2*d+1
    j=20*d+16+G
    N=8*(20*d+13)
    C=F+1
    s=2*N*d
    levy=64*N*s
    layer=levy+N*C*C
    first=10000*(E+G+1)
    total=2*(j*C+2*p+2*layer)+3*(8*s+2*p)
    M=first+2*total+1
    R=4000*M
    L=(16*R)**2
    k0=R*(32*R)**4
    raw=40*F+(44*E+2)*4+1+2*(1000+4*(G+1)+4)
    assert raw<first and 2*total<M
    return dict(d=d,F=F,E=E,G=G,p=p,j=j,N=N,C=C,short=s,levy=levy,
                layer=layer,raw=raw,first=first,totalCost=total,threshold=M,R=R,L=L,k0=k0)
def integer_test(vals):
    R=vals['R'];M=vals['threshold'];L=vals['L']
    tests=0
    for t in [32*R,32*R+1,64*R+123,1000*R]:
        for k in [R*t**4,R*t**4+1,R*(t+1)**4-1]:
            n=t**5;a=t**3;b=t**4;A=t**6
            j=k//4;l=k//2-j
            left=n*(n-1)//2-j*a-l*b
            y,r=divmod(left,k-l-j)
            assert left>=0 and y+int(r>0)<=A and n>=2*k
            assert 2*j*a>M*t**7 and 2*l*b>M*t**8
            assert k**5<=(L*n)**4
            tests+=1
    return tests
if __name__=='__main__':
    p=parameters(9**2+3)
    print(json.dumps(dict(constants=p,rounding_examples=integer_test(p)),indent=2))
