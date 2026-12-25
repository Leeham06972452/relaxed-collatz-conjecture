"""Exact verification of the interval induction. Python 3.10+, standard library."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
from time import perf_counter
import gzip

if not __debug__:
    raise RuntimeError("Run without -O. The verification uses assertions.")
root = Path(__file__).resolve().parent
M, N = 3**15, 2**24
R0 = Q(133*M, N)
D = 200*M

# W[x] is the union of [l/200,h/200] on this row.
W = []
for line in (root / 'windows.txt').read_text().splitlines():
    x, *v = map(int, line.split())
    assert x == len(W) and len(v) >= 2 and len(v)%2 == 0
    assert 0 < min(v) < max(v) < 400 and sorted(set(v)) == v
    W.append(list(zip(v[::2], v[1::2])))
assert len(W) == 128

@cache
def common(s, x):
    if s == 7:
        return W[x]
    return [(max(a,c), min(b,d)) for a,b in common(s+1,x)
            for c,d in common(s+1,x+(1<<s)) if max(a,c)<min(b,d)]

@cache
def word(a, b, c):
    if a == 0:
        return c == 0
    h = (3**a-1)//2
    if c < h or c > h << b or c%3 == 0:
        return False
    return (word(a-1,b,c-3**(a-1)) or
            (b>0 and c%2 == 0 and word(a,b-1,c//2)))

# A node specifies x modulo 2^s and y modulo 3^t. A digit is
# revealed only if some of the required rectangle is still uncovered.
def children(s,x,t,y):
    if s < 10 and (2*s <= 3*t+1 or t == 7):
        return [(s+1,x+(i<<s),t,y) for i in (0,1)]
    if t < 7:
        return [(s,x,t+1,y+i*3**t) for i in range(int(t==0),3)]
    return []

cuts = defaultdict(list)
records = 0
with gzip.open(root / 'cuts.txt.gz','rt') as f:
    for line in f:
        s,x,t,y,i,k,c,j,w,e = map(int,line.split())
        assert 3<=s<=10 and 0<=x<2**s and 0<=t<=7 and 0<=y<3**t
        assert min(i,k,j,w,c,e)>=0 and 1<=i+j<=15 and k+w<=24
        assert k<=s and (j==0 or j<t)
        assert word(i,k,c) and word(j,w,e)
        X, rem = divmod(3**i*x+c, 2**k)
        assert rem == 0
        Y, rem = divmod(2**w*y-e, 3**j)
        assert rem == 0 and (j==0 or Y%3 != 0)
        # Write R=D*r/N and Z=D*d, d = r*y - x - 1/2.
        # Each cut covers R >= threshold, lo + z*R <= Z <= hi + z*R.
        h = i+j
        threshold = Q(133*3**(15-h), 2**(24-k-w))
        u = min(7,s-k)
        z = e * 2**(24-w)
        start = 3**(15-i)*(200*c+100*2**k)-100*M
        step = 3**(15-i)*2**k
        for a,b in common(u, X % (2**u)):
            cuts[s,x,t,y].append((h,threshold,start+step*a,start+step*b,z))
        records += 1

# Positive-area trapezoids only. After a finite union of closed strips
# has been removed, any uncovered point of a closed rectangle would
# have a relative neighbourhood of positive area.
def keep(A, a,b, l,u,h,v):
    if b<=a:
        return
    # l+u*R < h+v*R
    if u>v:
        b = min(b,Q(h-l,u-v))
    elif u<v:
        a = max(a,Q(l-h,v-u))
    elif l>=h:
        return
    if a<b:
        A.append((a,b,l,u,h,v))

def subtract(A,m,L,H,z):
    B=[]
    for a,b,l,u,h,v in A:
        # Skip pieces disjoint from the strip before computing intersections.
        r = a if z>=v else b
        q = a if u>=z else b
        if ((L-h)*r.denominator+(z-v)*r.numerator >= 0 or
            (l-H)*q.denominator+(u-z)*q.numerator >= 0 or m>=b):
            B.append((a,b,l,u,h,v))
            continue
        left, right = max(a,m), b
        # Intersect L+z*R < h+v*R and l+u*R < H+z*R.
        for k,d in ((z-v,h-L),(u-z,H-l)):
            if k>0:
                right = min(right,Q(d,k))
            elif k<0:
                left = max(left,Q(d,k))
            elif d<=0:
                left = right
        if right<=left:
            B.append((a,b,l,u,h,v))
        else:
            if a<left:
                B.append((a,left,l,u,h,v))
            if right<b:
                B.append((right,b,l,u,h,v))
            keep(B,left,right,l,u,L,z)
            keep(B,left,right,H,z,h,v)
    return B

def compact(A):
    # Merge consecutive pieces with identical bounding lines.
    groups = defaultdict(list)
    for a,b,*sides in A:
        groups[tuple(sides)].append((a,b))
    B=[]
    for sides,ranges in groups.items():
        ranges.sort()
        a,b = ranges[0]
        for l,h in ranges[1:]:
            if l==b:
                b = h
            else:
                B.append((a,b,*sides))
                a,b=l,h
        B.append((a,b,*sides))
    return B

nodes = leaves = 0
branch = set()
def check(node, A):
    global nodes, leaves
    nodes += 1
    s,x,t,y = node
    if s==7:
        # Ignore pieces outside this row's windows.
        for (_,h),(l,_) in zip([(0,0)]+W[x], W[x]+[(400,400)]):
            A = subtract(A,R0,M*h,M*l,0)
    for _,m,l,h,z in cuts.get(node,()):
        A = subtract(A,m,l,h,z)
        if not A:
            break
    if not A:
        leaves += 1
        return
    kids = children(*node)
    assert kids, (node,len(A),A[:1])
    branch.add(node)
    B = compact(A)
    for child in kids:
        check(child,B)

def hull(x):
    return min(w[0][0] for w in W[x::8]), max(w[-1][1] for w in W[x::8])

# For small a only, discard unusable pairs and check the remaining
# offsets directly. All intervals in this part contain integer c.
def trim(A,l,h):
    if l>h:
        return A
    out=[]
    for a,b in A:
        if a<l:
            out.append((a,min(b,l-1)))
        if b>h:
            out.append((max(a,h+1),b))
    return out

def ceil_div(a,b):
    return -((-a)//b)

# Restrict to a single value of r, namely the smallest 2^b/3^a >= 133/200.
def small(a):
    p = 3**a
    b = (ceil_div(133*p,200)-1).bit_length()
    q = 2**b
    R = Q(D*q, N*p)
    assert R0<=R<2*R0
    checked = set()
    def visit(node,A):
        s,x,t,y = node
        # c = q*y - p*x, hence two simultaneous congruences.
        m,n = 2**min(b,s),3**min(a,t)
        period = m*n
        residue = (-p*x + m*((q*y+p*x)*pow(m,-1,n)%n))%period
        if not any(l+(residue-l)%period<=h for l,h in A):
            return
        for k,r,l,h,z in cuts.get(node,()):
            if k<=a-2 and R>=r:
                # Z=D*(c/p-1/2), so c=p*(Z+D/2)/D.
                A=trim(A,ceil_div((l+D//2)*p*N+z*D*q,D*N),
                       ((h+D//2)*p*N+z*D*q)//(D*N))
                if not A:
                    return
        kids=children(*node)
        if kids and node in branch:
            for child in kids:
                visit(child,A)
            return
        for l,h in A:
            for c in range(l+(residue-l)%period,h+1,period):
                if c%3==0 or c in checked:
                    continue
                # Some compatible lift of the x residue must be in its window.
                if any(u*p<=200*c-100*p<=v*p for row in W[x % 128 :: (1 << s)] for u,v in row):
                    assert word(a,b,c), (a,b,c,node)
                    checked.add(c)
    for x in range(8):
        l,h=hull(x)
        visit((3,x,0,0),[(ceil_div((100+l)*p,200),(100+h)*p//200)])
    return sorted(checked)


def main():
    start=perf_counter()
    print(f"Checked {records:,} pairs of blocks at {len(cuts):,} nodes.",flush=True)
    for x in range(8):
        L,H = hull(x)
        check((3,x,0,0),[(R0,2*R0,M*L,0,M*H,0)])
    print(f"Exact covering passed at {nodes:,} nodes with {leaves:,} leaves.",flush=True)
    total=0
    for a in range(2,17):
        offsets=small(a)
        if offsets:
            print(f"a = {a:2d}    offsets {' '.join(map(str, offsets))}")
        total += len(offsets)
    print(f"Small cases passed with {total} direct offset checks.")
    print(f"PASS in {perf_counter()-start:.2f} seconds after loading the certificate.")

if __name__=='__main__':
    main()
