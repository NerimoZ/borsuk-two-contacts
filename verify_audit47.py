"""Independent exact audit of the 47-part proof. Standard library only.

This re-derives the cone generators without the row reduction in
verify_contacts.py. All 44 labels are tested without group reduction. The
algebraic identities are polynomial identities, not tests on sample points.
This is a supplementary check. Borsuk47.lean gives the full proof.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


class Poly:
    """A sparse polynomial over Q. Each monomial is a sorted tuple of names."""
    def __init__(self, value):
        if isinstance(value, str):
            self.terms = {(value,): F(1)}
        elif isinstance(value, dict):
            self.terms = {k:v for k,v in value.items() if v}
        else:
            self.terms = {(): F(value)} if value else {}

    def __add__(self, other):
        out = Counter(self.terms)
        out.update(as_poly(other).terms)
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k:-v for k,v in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        out = defaultdict(F)
        for k,v in self.terms.items():
            for l,w in as_poly(other).terms.items():
                out[tuple(sorted(k+l))] += v*w
        return Poly(dict(out))

    __rmul__ = __mul__

    def __pow__(self, n):
        require(type(n) is int and n >= 0, "exponent")
        return prod([self]*n, start=Poly(1))


def as_poly(p):
    return p if isinstance(p, Poly) else Poly(p)


def variables(names):
    return [Poly(s) for s in names.split()]


def identity(lhs, rhs, name):
    d = as_poly(lhs) - rhs
    require(not d.terms, (name, d.terms))
    identity.tests += 1


identity.tests = 0


def scalars():
    a, c, r, s, T, u, v, z, w, t, b, dx, dy, X, Y, H, h = variables(
        "a alpha r s T u v z w t b dx dy X2 Y2 horiz height")
    half = F(1,2)
    # Contact barycenter. If 2..9 points suffice the largest weight is
    # at least 1/k, hence its ratio to all others is at least 1/(k-1).
    for k in range(2,10):
        require(F(1,k)/(1-F(1,k)) >= F(1,8), ("barycentric",k))
    r2, s2, T2 = (1-a)*half, (1+a)*half, (1-c)*half
    identity(r2+s2, 1, "unit contacts")
    identity(r2-s2, -a, "inner product")
    identity(4*s2, 2+2*a, "distance of the contacts")
    identity(r2-T2, (c-a)*half, "strict cut")
    identity(c-T2, (3*c-1)*half, "high alpha")
    identity(s2-T2, (a+c)*half, "s exceeds T")
    D2 = 2+2*c
    norm_def = (1-z*z-t*t-X)*half
    norm_def_y = (1-w*w-b*b-Y)*half
    identity((D2-((z-r)**2+(t+s)**2+X))*half,
             c+r*z+norm_def-s*t+(1-r*r-s*s)*half, "farther contact")
    G = c+dx+dy+z*w-t*b
    identity((D2-((z-w)**2+(t+b)**2+X+Y-2*H))*half,
             c+norm_def+norm_def_y+z*w-t*b+H, "opposite signs")
    identity((t+b)**2-(t-b)**2, 4*t*b, "same signs")
    identity(c+r*z+dx-s*t+(s-b)*t+z*(w-r)+dy, G, "master lower bound")
    norm2, scalar = variables("norm2 scalar")
    identity(norm2-2*h*scalar+h*h, norm2-h*h-2*h*(scalar-h), "cap ball")
    identity(D2-4*(1-h*h), 4*(h*h-T2), "strict cap slack")
    # Independent proof of sv-ru > alpha. Freeze a at 1/8, increase
    # alpha only on the right side of 3 sqrt(1+alpha) > 8 alpha +
    # sqrt(7(1-3 alpha)). Both radical terms on their original sides
    # are least favorable at the left endpoint B.
    require(F(1,8) < F(1,3), "range")
    u2, v2 = (1-3*c)*F(1,4), (1+c)*F(1,4)
    identity(u2+v2, T2, "side normal length")
    identity(v2-u2, c, "critical latitude")
    identity(64*F(9,16)*v2, 9*(1+c), "left radical")
    identity(64*F(7,16)*u2, 7*(1-3*c), "right radical")
    N = 256
    grid = [F(1,8)+F(5*i,24*N) for i in range(N+1)]
    require(grid[-1] == F(1,3), "range end")
    margins = []
    for B,C in zip(grid,grid[1:]):
        rad = 7*(1-3*B)
        d = 9*(1+B)-rad-(8*C)**2
        margin = d*d-4*(8*C)**2*rad
        require(C>B and rad>=0 and d>0 and margin>0, ("radical",B,C))
        margins.append(margin)
    print(N,"rational radical intervals, smallest final squared slack",min(margins))
    identity(2*(c+r*z+norm_def-s*t),
             2*r*z-(3*s*s-1-2*c+z*z)-(t-s)*(t+3*s)-X, "exclude t>=s")
    min_s2,max_r2 = F(9,16),F(7,16)
    require(3*min_s2-1-F(2,3) == F(1,48), "positive z")
    require(min_s2*F(6,5)/4 > F(2,5)**2, "vs above 2/5")
    low = 3*min_s2-1-F(2,5)
    require(low==F(23,80) and low**2>4*max_r2*F(21,100)**2, "small alpha z")
    require((1-F(3,5))/4>F(31,100)**2 and min_s2*F(9,8)/4>F(397,1000)**2,
            "small alpha u and vs")
    require(F(21,100)*F(31,100)+F(397,1000)>F(7,16), "small side")
    require(F(1,3)<min_s2, "v^2 < s^2")
    # Intersection E and interpolation. T^2 = u^2+v^2 and c=1-2T^2.
    identity(1-2*T*T+r*T-(1-r*r), (r-T)*(r+2*T), "first line at T")
    identity(u*u+v*v-u*T, v*v-u*(T-u), "second line at T")
    E,f,g,t0,b0 = variables("E f g t0 b0")
    identity(v*v-u*u+E*E-f*f, (E-u)*(E+u)+(v-f)*(v+f), "meeting gap")
    identity(c*r-c*T, c*(r-T), "vertex at L")
    identity(t*b-t0*b0, (t-t0)*b+t0*(b-b0), "successive clipping")
    identity(dx+dy-t*b+f*g, dx-(t-t0)*b+dy-t0*(b-b0)+(f-t0)*g+t0*(g-b0),
             "clipping with nonnegative residuals")
    # Verify separate affine interpolation in both coordinates at once.
    p,q,x0,x1,y0,y1,F0,F1,B0,B1 = variables("p q x0 x1 y0 y1 F0 F1 B0 B1")
    A,B = [1-p,p],[1-q,q]
    def mix(P,X):
        return sum(u*v for u,v in zip(P,X,strict=True))
    identity(c+mix(A,[x0,x1])*mix(B,[y0,y1])-mix(A,[F0,F1])*mix(B,[B0,B1]),
             sum(A[i]*B[j]*(c+x*y-l*k) for i,(x,l) in enumerate([(x0,F0),(x1,F1)])
                 for j,(y,k) in enumerate([(y0,B0),(y1,B1)])), "rectangles")
    # Equality case c=a, r=T, s^2=c+r^2, D=2s.
    identity(c+T2,(1+c)*half,"diameter contact")
    identity((c+r*r)*(c+z*w)-(c+r*z)*(c+r*w), c*(r-z)*(r-w), "square core")
    identity(4*s*s-(s+t)**2, (s-t)*(3*s+t), "endpoint bound")
    l = Poly("sqrt3_s")
    z0 = r-l
    identity(3*s*s-(z-r)**2, (z-z0)*(r+l-z)+(3*s*s-l*l), "low axis")
    identity(2*(c+r*z0)+(1-z0*z0),
             3*s*s-l*l+2*(c+r*r-s*s)+(1-r*r-s*s), "axial equality")
    identity(c+(-c-r*z)+z*r+H, H, "low-high exact gap")
    identity(c+(-c-r*z0)+dy+z0*w, dy+z0*(w-r), "axial comparison")
    identity(G,(c+r*z+dx-s*t)+(s-b)*t+(z-z0)*(w-r)+(dy+z0*(w-r)), "axial split")
    e = Poly("eps")
    for k in (1,2):
        identity((1+2*e*e)**2-(1+k*e*e),(4-k)*e*e+4*e**4,"tilted normal")
    identity(r+e*s-r*(1+2*e*e), e*(s-2*r*e), "strictly covered endpoints")
    identity(1-r*r,s*s+(1-r*r-s*s), "no limit on the axis")
    require(min(margins) == F(6121277521,21743271936), "minimum slack")
    require(margins[109] == min(margins), "location of minimum")
    require(3*F(5,9)-1-F(2,3) == 0, "dimension nine endpoint")
    print(identity.tests,"symbolic rational identities passed.")

I = range(6)
axis = [tuple(int(i==j) for j in I) for i in I]
ones = (1,)*6


def plus(u,v):
    return tuple(a+b for a,b in zip(u,v,strict=True))


def signed(v,sign):
    return tuple(a*b for a,b in zip(v,sign,strict=True))


def dot(x,y):
    return sum(signed(x,y))


def horizontal():
    # Every word generator with no dominant entry is a pair e_i+e_j.
    # For odd words subtract a copy of 1 at the minimum. An excess
    # at position i can be absorbed by at most a copies of 1+e_i.
    # For axes use e_i, e_i+e_j, and for odd signs also 1+e_i.
    rays = defaultdict(set)
    chambers = 0
    for sign in product([-1,1],repeat=6):
        odd = prod(sign) == -1
        for j in (I if odd else [None]):
            # If the minimum is at the odd axis position there is only zero.
            # j=None represents every possible even minimum.
            for i in I:
                if j == i:
                    continue
                gens = [axis[i]]+[plus(axis[i],axis[k]) for k in I if k not in (i,j)]
                if odd:
                    gens.append(plus(ones,axis[i]))
                for x in gens:
                    require(j is None or x[j]==min(x), "axis minimum")
                    require(2*x[i] >= sum(x)-(3*min(x) if odd else 0),"axis chamber")
                    rays[("axis",i,sign[i])].add(signed(x,sign))
                chambers += 1
            gens = [plus(axis[l],axis[k]) for l,k in combinations(I,2) if j not in (l,k)]
            if odd:
                gens += [ones]+[plus(ones,axis[k]) for k in I if k!=j]
            target = tuple(-s if i==j else s for i,s in enumerate(sign))
            require(prod(target)==1, "word parity")
            for x in gens:
                require(j is None or x[j]==min(x), "word minimum")
                require(2*max(x) <= sum(x)-(3*min(x) if odd else 0), "word chamber")
                rays[("word",target)].add(signed(x,sign))
            chambers += 1
    require(chambers==32*7+32*6*6,"all nontrivial chambers")
    require(len(rays)==44,"all labels")
    total = 0
    zeros = 0
    for kind,labels,n in [("axis",12,27),("word",32,51)]:
        blocks = [r for key,r in rays.items() if key[0]==kind]
        require(len(blocks)==labels and all(len(r)==n for r in blocks),"ray lists "+kind)
        counts = Counter(dot(x,y) for r in blocks for x,y in product(r,repeat=2))
        require(min(counts)==0 and sum(counts.values())==labels*n*n,"all dots "+kind)
        zeros += counts[0]
        total += sum(counts.values())
        print(labels,kind,"labels with",n,"generators each. Dot-product histogram",sorted(counts.items()))
    require(total==91980 and zeros==13560,("pair count",total))
    require(44+3==47 and 44+2==46, "label totals")
    print(chambers,"nonzero sign/minimum chambers,",total,"ordered pairs,",zeros,"zero dots.")


if __name__=="__main__":
    scalars()
    horizontal()
    print("Passed the supplementary checks for 47.")
