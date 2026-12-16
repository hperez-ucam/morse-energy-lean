# Exact integer certificate. g=sum c_j/DEN u^j (j=m..m+D), u=e^{-alpha r/m}
import sys,json,itertools,numpy as np
from math import comb
from fractions import Fraction as F
import lp as lp2, mpmath as mp  # run inside this folder
DEN=10**6
def pmul(a,b):
    o=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): o[i+j]+=x*y
    return o
def padd(a,b): n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def shift(p,a):                 # p(x+a) by Horner
    o=[]
    for c in reversed(p): o=padd([c],padd([0]+o,[a*x for x in o]))
    return o
def ok_int(p,a,w):              # p>=0 on [a,a+w]
    q=shift(p,a); q=[c*w**i for i,c in enumerate(q)]; return q[0]>=0 and all(c>=0 for c in shift(q[::-1],1))
def cover(p,D,top=None):        # integer intervals of z=D*x ; top=None => [0,inf)
    n=len(p)-1; P=[c*D**(n-k) for k,c in enumerate(p)]; a=0; out=[]
    while True:
        if top is None and all(c>=0 for c in shift(P,a)): return P,out,a
        if top is not None and a>=top: return P,out,a
        w=max(1,(top-a) if top else max(4*a,64*D))
        while not ok_int(P,a,w):
            if w==1: return None,out,a/D
            w=max(1,w//2)
        out.append(w); a+=w
        if len(out)>400: return None,out,a/D
def make(alpha,m,D,marg,mf=None):
    v=lp2.lp(alpha,m,D,marg=marg,mf=mf); 
    if v[0] is None: return v
    x=[F(float(t)) for t in v[1]]; c=[F(0)]*(D+1)
    for n,t in enumerate(x):
        for k,z in enumerate(lp2.leg(n)): c[k]+=t*z
    C=[int(round(t*DEN)) for t in c]; J=[m+k for k in range(D+1)]
    mp.mp.dps=40; ea=mp.e**(mp.mpf(F(str(alpha)).numerator)/F(str(alpha)).denominator)   # exact rational alpha
    lo=F(int(mp.floor(ea*10**6))-30,10**6); hi=F(int(mp.ceil(ea*10**6))+30,10**6)
    P=[F(0)]*(D+1); P[m]+=lo*lo*DEN; P[0]-=2*hi*DEN
    P=[a-b for a,b in zip(P,C)]; L=10**12; P=[int(a*L) for a in P]
    num,den=[0],[1]
    for cj,j in zip(C,J):
        s=pmul([j*j,1],[j*j,1]); num=padd(pmul(num,s),[cj*j*t for t in den]); den=pmul(den,s)
    DU=10**5; DQ=1000
    ev=lambda p,x:sum(c*x**i for i,c in enumerate(p))
    neg=[float(F(i,20000)) for i in range(20001) if sum(c*i**k*20000**(len(P)-1-k) for k,c in enumerate(P))<0]
    if neg: print('   P<0 at',neg[0],neg[-1],len(neg))
    A=cover(P,DU,DU+1); B=cover(num,DQ)
    return dict(alpha=alpha,m=m,B=F(sum(C),2*DEN),C=C,lo=lo,hi=hi,iu=A[1] if A[0] else ('FAIL',A[2]),iq=B[1] if B[0] else ('FAIL',B[2]),aq=B[2],lpB=v[0])
if __name__=='__main__':
    def lat(basis,a):
        K=np.array(list(itertools.product(range(-9,10),repeat=3))).astype(float); P=(K[:,None]+np.array(basis)).reshape(-1,3); n=np.linalg.norm(P,axis=1); n=np.sort(n[n>1e-9]); n=n/n[0]
        return min((np.exp(2*a*(1-s*n))-2*np.exp(a*(1-s*n))).sum()/2 for s in np.linspace(.5,1.02,521))
    for a in (3.148,4.264,13.62): print('alpha',a,'fcc %.4f'%lat([[0,0,0],[.5,.5,0],[.5,0,.5],[0,.5,.5]],a),'bcc %.4f'%lat([[0,0,0],[.5,.5,.5]],a))
    CASES=((3,3,15,3e-4,3e-3),(3.148,3,15,3e-4,3e-3),(4.264,5,17,3e-4,3e-3),(6,6,18,3e-4,1e-3),(10,8,20,1e-3,1e-2),(13.62,10,20,1e-3,1e-2),(14,10,20,1e-3,1e-2))
    for a,m,D,mg,mf in CASES:
        r=make(a,m,D,mg,mf)
        if isinstance(r,tuple): print(a,m,D,r); continue
        print(a,m,m+D,'B=%.4f (lp %.4f)'%(float(r['B']),r['lpB']),'u:',len(r['iu']) if r['iu'][0]!='FAIL' else r['iu'],'q:',len(r['iq']) if not r['iq'] or r['iq'][0]!='FAIL' else r['iq'],'max|c|=%.1e'%max(map(abs,r['C'])),flush=True)
        json.dump({k:(str(v) if isinstance(v,F) else v) for k,v in r.items()},open(f'c_{a}_{m}_{D}.json','w'))
