"""Certified phase-space covering of a fixed tuple of integer velocities.

The first phase is moved to zero. Split the remaining unit cube by integral
affine inequalities. Each leaf supplies one compatible set of integer strips
for the common time, together with nonnegative exact linear certificates.
Vertices and candidate time searches guide the generator only.
"""
from fractions import Fraction
from functools import reduce,lru_cache
from itertools import combinations,product
from math import gcd
from pathlib import Path
import argparse,json,sys


def normalize(v):
    g=reduce(gcd,v,0)
    return tuple(i//g for i in v) if g else tuple(v)


def dot(a,b):return sum(x*y for x,y in zip(a,b))

def cuts(v,n,q,numerator=1):
    out=[];d=len(v)
    for i,j in product(range(d),repeat=2):
        if i==j:continue
        r=[v[i]*(q*n[j]+q-numerator)-v[j]*(q*n[i]+numerator)]+[0]*(d-1)
        if i:r[i]+=q*v[j]
        if j:r[j]-=q*v[i]
        out.append(tuple(r))
    return out

def boxes(d):
    out=[]
    for i in range(1,d+1):
        a=[0]*(d+1);a[i]=1;out.append(tuple(a))
        a[0]=1;a[i]=-1;out.append(tuple(a))
    return out

def candidates(v,point,q,numerator=1):
    den=point[0];ph=(0,*point[1:]);out=set()
    for i in range(len(v)):
        for m in range(v[i]+1):
            num=(q*m+numerator)*den-q*ph[i];timeDen=q*den*v[i]
            if not 0<=num<=timeDen:continue
            n=[]
            for w,s in zip(v,ph):
                coord=s*(timeDen//den)+w*num
                z=(q*coord-numerator*timeDen)//(q*timeDen)
                if q*coord>(q*z+q-numerator)*timeDen:break
                n.append(z)
            else:out.add(tuple(n))
    return sorted(out)

@lru_cache(maxsize=100000)
def det(matrix):
    if not matrix:return 1
    if len(matrix)==1:return matrix[0][0]
    if len(matrix)==2:return matrix[0][0]*matrix[1][1]-matrix[0][1]*matrix[1][0]
    return sum((-1)**i*x*det(tuple(r[:i]+r[i+1:] for r in matrix[1:])) for i,x in enumerate(matrix[0]) if x)

def evidence(target,domain,vertices):
    d=len(target)-1
    opts=sorted(vertices,key=lambda z:Fraction(dot(target,z),z[0]))
    best=Fraction(dot(target,opts[0]),opts[0][0]);seen=set()
    for v in opts:
        if Fraction(dot(target,v),v[0])>best:break
        active=[i for i,h in enumerate(domain) if not dot(h,v)]
        for ind in combinations(active,d):
            if ind in seen:continue
            seen.add(ind)
            mat=tuple(tuple(domain[i][k] for i in ind) for k in range(1,d+1));D=det(mat)
            if not D:continue
            nums=[det(tuple(r[:i]+(target[k+1],)+r[i+1:] for k,r in enumerate(mat))) for i in range(d)]
            if D<0:D=-D;nums=[-x for x in nums]
            if min(nums)<0:continue
            residual=D*target[0]-sum(c*domain[i][0] for c,i in zip(nums,ind))
            assert residual>=0
            return [D,[[i,c] for i,c in zip(ind,nums) if c],residual]
    raise ValueError(('dual evidence',target,domain))

def cover(v,numerator=1,denominator=None):
    q=denominator or len(v)+1;d=len(v)-1;root=boxes(d);stats=[0,0,0];records=[]
    all_i=list(range(d+1))
    def visit(V,H,depth):
        stats[0]+=1;stats[2]=max(stats[2],depth)
        cen=normalize(tuple(map(sum,zip(*V))));opts=candidates(v,cen,q,numerator)
        if not opts:raise ValueError(('uncovered',v,cen))
        score=None;cut=None
        for n in opts:
            guards=cuts(v,n,q,numerator);dists=[[dot(a,z) for z in V] for a in guards]
            failing=[i for i,r in enumerate(dists) if min(r)<0]
            if not failing:
                cert=[evidence(g,H,V) for g in guards]
                idx=len(records);records.append(['leaf',n,cert]);stats[1]+=1;return idx
            for i in failing:
                pos=sum(x>0 for x in dists[i]);neg=sum(x<0 for x in dists[i]);zero=len(V)-pos-neg
                assert neg and pos
                ins=sum(all(row[k]>=0 for row in dists) for k in range(len(V)))
                key=(ins,-len(failing),zero,min(pos,neg),-max(pos,neg))
                if score is None or key>score:score=key;cut=normalize(guards[i])
        heights=[dot(cut,z) for z in V];plus=[i for i,a in enumerate(heights) if a>0];minus=[i for i,a in enumerate(heights) if a<0]
        flat={V[i] for i,a in enumerate(heights) if not a}
        faces=[{i for i,h in enumerate(H) if not dot(h,z)} for z in V]
        for i in plus:
            for j in minus:
                shared=faces[i]&faces[j]
                if len(shared)<d-1:continue
                independent=any(det(tuple(tuple(H[m][k] for k in dims) for m in chosen))
                                for chosen in combinations(shared,d-1)
                                for dims in combinations(range(1,d+1),d-1))
                if not independent:continue
                z=normalize(tuple(heights[i]*b-heights[j]*a for a,b in zip(V[i],V[j])))
                flat.add(z)
        p=visit(tuple(sorted(flat|{V[i] for i in plus})),H+[cut],depth+1)
        neg=tuple(-x for x in cut)
        m=visit(tuple(sorted(flat|{V[i] for i in minus})),H+[neg],depth+1)
        idx=len(records);records.append(['split',cut,p,m]);return idx
    base=tuple((1,*x) for x in product((0,1),repeat=d));root_id=visit(base,root,0)
    print(v,'nodes/leaves/depth',stats,flush=True)
    return records

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('outdir',type=Path);parser.add_argument('tuples',nargs='+');args=parser.parse_args();args.outdir.mkdir(exist_ok=True,parents=True)
    for s in args.tuples:
        v=tuple(map(int,s.split(',')));(args.outdir/('-'.join(map(str,v))+'.json')).write_text(json.dumps(cover(v),separators=(',',':')))
