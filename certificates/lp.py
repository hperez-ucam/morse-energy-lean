import numpy as np, mpmath as mp, sys
from scipy.optimize import linprog
from scipy.special import eval_sh_legendre
from fractions import Fraction as Fr
from math import comb
mp.mp.dps=60
def leg(n): return [(-1)**(n+k)*comb(n,k)*comb(n+k,k) for k in range(n+1)]     # P_n(2u-1)
def lp(a,m,D,nr=8000,nq=4000,full=False,marg=0,mf=None):
    # g=u^m sum x_n P_n(2u-1), u=e^{-a r/m}
    h=a/m; u=np.unique(np.r_[np.linspace(0,1,nr),np.geomspace(1e-5,1,300)]); V=(np.exp(2*a)*u**m-2*np.exp(a))      # V/u^m
    A=np.array([eval_sh_legendre(n,u) for n in range(D+1)]).T; 
    C=[leg(n) for n in range(D+1)]
    q=[mp.mpf(0)]+[mp.mpf(10)**(mp.mpf(-2)+mp.mpf(9)*i/nq) for i in range(nq)]; F=[]
    for x in q:
        w=[mp.mpf(m+k)/((m+k)**2+x)**2 for k in range(D+1)]; row=[mp.fsum(c*w[k] for k,c in enumerate(cn)) for cn in C]; s=max(abs(v) for v in row); F.append([float(v/s) for v in row])
    F=np.array(F); sr=1/np.maximum(1,np.abs(V)/30)
    M=np.vstack([A*sr[:,None],-F]); b=np.r_[V*sr-marg,-(marg if mf is None else mf)*np.ones(len(F))]
    x=linprog(A[-1],A_ub=M,b_ub=b,bounds=(None,None),method='highs')
    if x.status: return (None,x.message[:50])
    return (x.fun/2,x.x)
if __name__=='__main__':
    for a,cfg in ((3,[(1,4),(1,6),(1,8),(2,10)]),(4,[(1,8),(2,10),(3,14)]),(6,[(2,10),(3,12),(4,14),(5,16),(6,18)]),(10,[(5,16),(8,20),(10,24)]),(14,[(8,20),(12,24),(14,28)])):
        print('alpha',a)
        for m,D in cfg: v=lp(a,m,D); print('  m=%d grado=%d  B<= %s'%(m,m+D,v[0] if v[0] else v[1]),flush=True)
