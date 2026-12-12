# A 47-part strict cover in eight dimensions

**Theorem.** Every bounded subset of $\mathbb R^8$ of positive diameter $D_0$ can be partitioned into at most 47 sets of diameter strictly below $D_0$. If the closure has two contacts of its smallest enclosing ball at distance $D_0$, 46 suffice.

This five-section account specializes the argument to dimension eight. The [Lean proof](Borsuk47.lean) formalizes the conclusions, including the uniform statement in Section 5. The [review guide](REVIEW.md) explains the variations in the formal derivation. The [revised paper](two-contacts.pdf) also treats dimensions four through seven and arbitrary closed nonobtuse spherical covers. No nine-part conclusion is asserted.

### 1. Closure, contacts and the basic inequality

Take the closure. It is compact and its diameter is unchanged by continuity. Translate and scale so that its minimum enclosing ball is the unit ball centered at zero. Such a ball exists by minimizing the continuous maximum-distance function, which tends to infinity at infinity. Write $K$ for the normalized compact set, $D$ for its normalized diameter and
$$
 D^2=2+2\alpha,\qquad T^2=(1-\alpha)/2,\qquad d_x=(1-\|x\|^2)/2\ge0.
$$
The origin is in the convex hull of the unit-norm points of $K$. Otherwise strict separation gives a unit vector $v$ with a uniformly positive inner product on these contacts, hence on a relative neighborhood. Moving the center to $\epsilon v$ decreases the maximum squared distance there for small $\epsilon>0$. The compact complement already had slack. This contradicts minimality.

Choose at most nine contacts averaging to zero with positive weights by Carathéodory's theorem. If the largest weight is $\lambda$, then $\lambda\ge1/9$ and the corresponding contact has weighted mean inner product $-\lambda/(1-\lambda)\le-1/8$ with the others. Hence there are contacts $p,q$ with $p\cdot q=-a$, $1/8\le a\le\alpha\le1$. If any contact pair realizes $D$, select that one, for which $a=\alpha$.

If $\alpha=1$ the only diameter pairs in the unit ball are antipodal unit vectors. Give a point all maximizing vertices of a regular eight-simplex centered at zero, using the vertex inner products as scores. If antipodes shared a maximizing vertex all scores would be equal, hence zero since the vertices sum to zero. They span eight-space, so this is impossible. Nine compact classes suffice. In what follows $\alpha<1$.

Put $r^2=(1-a)/2$ and $s^2=(1+a)/2$, with positive roots. The vectors $p+q,p-q$ are orthogonal and nonzero. Choose coordinates so
$$
 p=(r,s,0),\quad q=(r,-s,0),\quad
 x=(z,t,X),\quad y=(w,b,Y),\qquad X,Y\in\mathbb R^6.
$$
Using the farther of $p,q$ gives
$$
 s|t|\le\alpha+rz+d_x. \tag{1}
$$
The exact half-gap is $\alpha+d_x+d_y+zw+tb+X\cdot Y$. Thus
$$
 \frac{D^2-\|x-y\|^2}{2}\ \ge\ G+X\cdot Y,\qquad
 G=\alpha+d_x+d_y+zw-|t||b|.                                  \tag{2}
$$
From (1) we have
$$
 G\ge(s-|b|)|t|+z(w-r)+d_y .                                  \tag{3}
$$
A cap $n\cdot x\ge h$ for a unit normal and $h>T$ has diameter strictly below $D$, since $\|x-hn\|^2\le1-h^2$ and $4(1-T^2)=D^2$. Empty caps cost nothing.

### 2. Forty-four horizontal cones

For a horizontal vector $X$ write $x_i=|X_i|$, $m=\min_i x_i$ and $B_i=\sum_{j\ne i}x_j$. Choose signs consistent with $X$ in every possible way at zeros. Use 12 signed-axis labels and 32 six-letter sign words with an even number of minuses. Use all allowed labels under the following weak tests.

* For even signs allow axis $i$ with the actual sign if $x_i\ge B_i$. Allow the actual word if $x_i\le B_i$ for every $i$.
* For odd signs allow axis $i$ with the actual sign if $x_i\ge B_i-3m$. If $x_i\le B_i-3m$ for every $i$, allow the even word obtained by flipping any coordinate of minimum absolute value.

These tests cover, since failure of all axis inequalities implies the word inequalities. Each label is a finite union of closed cones, including zero. We use the term cone for sets closed under nonnegative scaling without requiring convexity. A rotation will be applied to the entire family when necessary.

Let $Y$ have magnitudes $y_i$, minimum $n$, and corresponding sums $C_i$. For a shared axis $i$, both magnitudes at $i$ are maximal, since $B_i-x_j\ge4m$ for $j\ne i$. If $X$ uses the even rule the possible loss off that axis is at most $B_i y_i\le x_i y_i$. Likewise when $Y$ uses the even rule. For two odd rules the five other signs agree somewhere because the number of changes is even. Set $L=\sum_{j\ne i}(x_j-m)$, $M=\sum_{j\ne i}(y_j-n)$. The loss is at most
$$
 \sum_{j\ne i}x_j y_j-2mn\le3mn+nL+mM+LM
 \le(2m+L)(2n+M)\le x_i y_i .
$$

For a shared word, no flip or the same two flips give coordinatewise nonnegative products. If only $Y$ flipped at $k$, the dot product is at least $n(B_k-x_k)\ge0$. If $X$ flipped at $j$ and $Y$ at $k\ne j$, on the remaining four coordinates use $x_\ell y_\ell\ge n x_\ell+m y_\ell-mn$. This gives
$$
 X\cdot Y\ge n(B_k-x_k-3m)+m(C_j-y_j-3n)\ge0 .
$$
This proves nonobtuseness on every label. Notice that the conclusion is weak.

#### Independent finite description

Every vector in a label is a nonnegative combination of a finite list of vectors belonging to that label. Here are the lists in absolute coordinates before the applicable signs are restored. The vectors $e_i$ are coordinate units and $\mathbf1$ has six unit entries.

* An even axis uses $e_i$ and $e_i+e_k$ for $k\ne i$. An odd axis also uses $\mathbf1+e_i$. Subtract $m(\mathbf1+e_i)$ first in the odd case. The remaining nonnegative coordinates obey the even dominance inequality. The odd minimum cannot occur at the axis itself unless the vector vanishes.
* A balanced nonnegative vector with $2\max x_i\le\sum x_i$ is generated by $e_i+e_k$ for $i\ne k$. Normalize the sum to two. Each coordinate then lies in $[0,1]$. Every vertex of this sliced cube is binary, since two fractional coordinates can be perturbed oppositely and exactly one fractional coordinate cannot sum with integers to two. Thus every vertex is a pair. This proves the even word description.
* In the odd word case let $j$ be the minimum flipped coordinate and $Z=x-m\mathbf1$. Then $Z_j=0$ and $2Z_i-\sum Z_\ell\le m$. At most one index $i$ can have a strictly positive excess $d=2Z_i-\sum Z_\ell$. If there is one, remove $d e_i$ from $Z$. The remainder is balanced since coordinate $i$ now equals the sum of all the others. Use $d(\mathbf1+e_i)+(m-d)\mathbf1$ for the removed terms together with the original minimum. With no excess use $m\mathbf1$. The other generators are pairs avoiding $j$.

All generators satisfy the corresponding tests, including at zero coordinates. This description gives 27 signed generators per axis label and 51 per even-word label after merging repetitions.

### 3. Shorter contact pair, $a<\alpha$

Here $r>T$. First impose $z\le T$ and two side restrictions. We will prove $G>0$ for every pair in this compact core, then relax the cuts slightly by compactness.

If $\alpha>1/3$, choose $T<h<\min(s,\sqrt\alpha)$ and impose $|t|\le h$. If $zw\ge0$, $G\ge\alpha-h^2>0$. If $z<0<w$ after exchanging the points, (3) is positive because $w\le T<r$.

For $1/8\le\alpha\le1/3$, take
$$
 u=\sqrt{1-3\alpha}/2,\qquad v=\sqrt{1+\alpha}/2.
$$
Then $u^2+v^2=T^2$, $v^2-u^2=\alpha$, and
$$
                       sv-ru>\alpha.                            \tag{4}
$$
At fixed $\alpha$, $s$ increases strictly and $r$ decreases with $a$. Since $v>0$ and $u\ge0$, the left side increases strictly. The least permitted value is $a=1/8$. There it is $3\sqrt{1+\alpha}-\sqrt{7(1-3\alpha)}>8\alpha$. The difference $3\sqrt{1+\alpha}-8\alpha$ is positive on this interval by $9(9/8)>64/9$. Squaring against the remaining radical and dividing by two reduces to
$$
       1+15\alpha+32\alpha^2>24\alpha\sqrt{1+\alpha}.
$$
Both sides are nonnegative. The difference of their squares is
$$
       P(\alpha)=1+30\alpha-287\alpha^2+384\alpha^3+1024\alpha^4 .
$$
For $(B,C)=(1/8,1/5)$ and $(1/5,1/3)$ respectively, the coefficients of $(1+x)^4P((B+Cx)/(1+x))$, in ascending order, are
$$
 \begin{array}{ccccc}
 81/64&621/160&6057/1600&171/125&144/625\\
 144/625&16/125&532/225&1096/135&484/81 .
 \end{array}
$$
They are positive, including the leading coefficient which covers the right endpoint. This proves (4).

Impose $uz+v|t|\le T^2$. Then $|t|<s$. Indeed if $|t|\ge s$, (1) gives
$$
 2rz\ge3s^2-1-2\alpha+z^2\ge1/48+z^2
$$
since $s\ge3/4$. Thus $z>0$. If $\alpha\ge1/5$ then $vs\ge3\sqrt{6/5}/8>2/5\ge T^2$. For $\alpha<1/5$ we have $2rz>23/80$, $r^2\le7/16$, hence $z>.21$, $u>.31$, $vs>.397$ and $uz+vs>7/16\ge T^2$. Both violate the side condition.

Put $L=-\alpha/r$. If $z\le L$ then (3) is strictly positive since $z<0$, $w\le T<r$ and $|b|<s$. The same holds on exchanging the two points. On $[L,T]$ put
$$
 f(z)=\min\lbrace (\alpha+rz)/s,\ (T^2-uz)/v\rbrace.
$$
The increasing first and nonincreasing second lines intersect at $E\in(u,T)$. At $u$ the second equals $v$ and the first is smaller by (4). At $T$ the first is at least $s$ since $\alpha+rT-s^2=(r-T)(r+2T)$, and the second is at most $v<s$. Thus $0\le f(z)\le f(E)\le v<s$, and $\alpha+E^2-f(E)^2>0$.

Write $t_0=\min(|t|,f(z))$, $b_0=\min(|b|,f(w))$. By (1) and the side condition, $|t|-t_0\le d_x/s$ and $|b|-b_0\le d_y/s$. Hence
$$
 |t||b|-t_0 b_0=(|t|-t_0)|b|+t_0(|b|-b_0)\le d_x+d_y .
$$
So $G\ge\alpha+zw-f(z)f(w)$. The latter is separately affine on each rectangle with grid $\lbrace L,E,T\rbrace^2$. It is a convex combination of its corner values. At a corner involving $L$ it is at least $\alpha+LT=\alpha(1-T/r)>0$ since $f(L)=0$. Every remaining corner gives at least $\alpha+E^2-f(E)^2>0$.

Thus in both regimes there is no pair with $G\le0$ in the closed core. Relax $z\le T$ to $z\le T+\delta$. In the second regime also relax $uz+v|t|\le T^2$ to $uz+v|t|\le T^2+\delta$. For some $\delta>0$ strictness persists, since otherwise bad pairs for a sequence of relaxations tending to zero would limit to a bad pair in the original closed core. All cut boundaries are retained.

Use the top cap $z\ge T+\delta$. The other two caps are $\pm t\ge h$ in the first regime, and $uz\pm vt\ge T^2+\delta$ in the second. In the second regime the normal has length $T>0$, so the normalized height exceeds $T$. All three caps are strict. Use the 44 horizontal cones in the relaxed core. Equation (2) gives strictness there even when $X=0$, $Y=0$ or $X\cdot Y=0$. This costs $3+44=47$.

### 4. Diameter pair of contacts, $a=\alpha$

Now $r=T$, $s^2=\alpha+r^2$ and $D=2s$. From the two contact constraints,
$$
 (z-r)^2+(s+|t|)^2+\|X\|^2\le4s^2.                            \tag{5}
$$
This gives $|t|\le s$ with equality only at $p,q$. Also $z\ge z_0=r-\sqrt3s$, with equality only at $x_0=(z_0,0,0)$, which may be absent.

For $x,y\ne p,q$ with $z,w\le r$, one has $G\ge0$ and the only possibility for equality, after interchanging the points if necessary, is
$$
 t=0,\quad z\le-\alpha/r,\quad d_x=-\alpha-rz
 \quad\text{and}\quad w=r,\quad d_y=0.                         \tag{6}
$$
Call these the low and high conditions. To prove the assertion, if $z\le-\alpha/r$ use (3). Its terms are nonnegative and equality forces $w=r$, $t=0$, $d_y=0$ since $z<0$ and $|b|<s$. Substitution gives $d_x=-\alpha-rz$. Interchange as needed. In the other region clip with $f(z)=(\alpha+rz)/s\in[0,s]$ as in Section 3. Then
$$
 G\ge\alpha+zw-f(z)f(w)=\alpha(r-z)(r-w)/s^2.
$$
At equality take $w=r$ by symmetry and apply (3) again. It forces $t=0,d_y=0$, then $d_x=-\alpha-rz$ as claimed.

For **every** low-high pair the exact half-gap is $X\cdot Y$. Therefore all cross products between their nonzero horizontal directions are nonnegative, also after taking the closures $U,V$ of those directions on $S^5$. It is essential to take the closed direction sets after excluding zero. Low points have distance $2s$ to both $p,q$. A low point on the horizontal zero axis must be $x_0$ by (5) and the negative sign of $z$. A high point with zero horizontal component must be $p$ or $q$.

#### An elementary rotation argument for the 44 cones

We need a common rotation of the 44 cones under which no orthogonal pair in $U\times V$ shares a cone. If either set is empty there is nothing to do.

For a label use its finite signed generator list from Section 2. For each subset of the list let $W$ be its span. There are finitely many subspaces over all labels. If two orthogonal unit directions share a label, express the first as a nonnegative combination of the generators and let $W$ be the span of the generators used with positive coefficients. The second direction has nonnegative inner product with each generator. Orthogonality forces it to be perpendicular to $W$.

It suffices, for each of these finitely many $W$, to avoid rotations $R$ for which both $U\cap RW$ and $V\cap(RW)^\perp$ are nonempty. The bad rotations form a closed set by compactness. We show they have empty interior.

Let $L$ be the linear span of $U$. If $\dim L+\dim W\le6$, an arbitrarily small change of $R$ makes $L\cap RW=\lbrace 0\rbrace$. If the sum exceeds six, an arbitrarily small change makes $L+RW=\mathbb R^6$, an open condition. For both statements, whenever the intersection dimension exceeds the minimum, rotate a shared unit direction slightly toward a unit vector perpendicular to the sum, fixing the rest of $RW$ perpendicular to the shared direction. This reduces the intersection by one. Repetition achieves the stated position.

In the latter position either $U\cap RW$ is empty or choose $u$ there. Take a basis $u_1,\ldots,u_k$ of $L$ from $U$. Change $R$ slightly so that $RW$ now contains the direction of $u+\epsilon\sum u_i$ for small positive $\epsilon$, keeping $L+RW=\mathbb R^6$. Any $v\in V\cap(RW)^\perp$ would have to be perpendicular to every $u_i$, since all summands have nonnegative inner product with $v$. It would annihilate both $L$ and $RW$ and hence be zero, impossible. Thus the good rotations for each $W$ are open dense. Their finite intersection is nonempty. Fix such a rotation and call the resulting cones $C_i$.

This proof uses only the finite generators and elementary linear algebra. The revised paper uses the same elementary perturbation with a minimal intersection dimension. Its Appendix A treats arbitrary closed nonobtuse cells.

#### If $x_0$ is absent

Use the caps $z\pm\epsilon t\ge r(1+2\epsilon^2)$ for small $\epsilon>0$. Both normalized heights exceed $r$, and each contact lies strictly inside one cap since $\epsilon s>2r\epsilon^2$. In the closed remainder use $X\in C_i$ including zero. If $z,w\le r$, a diameter pair in one cone must satisfy (6) with $X\cdot Y=0$. Both projections are nonzero, contradicting the chosen rotation.

If arbitrarily small $\epsilon$ allowed a diameter pair in one cone with $w>r$, take a convergent subsequence in a fixed cone. The remainder inequality $w+\epsilon|b|\le r(1+2\epsilon^2)$ gives $w\to r$ and $|b|\le2r\epsilon\to0$. The other height has limit at most $r$. The second limit cannot be $p,q$, and if the first were one of those then the limiting $G=\alpha+r^2+d_y$ would be positive. So the limiting pair contradicts the result just proved for $z,w\le r$. Fix a sufficiently small $\epsilon$.

#### If $x_0$ is present

For a nonempty first cell choose a unit $k$ with $k\cdot X\ge c\|X\|$ on $C_1$ for some $c>0$. For instance, normalize the sum of its nonzero generators. For every nonzero combination the inner product with the sum is positive by nonobtuseness and the positive squared length of any generator used. Compactness on the unit sphere gives $c$.

Use the two caps
$$
 z+\epsilon(\pm t+k\cdot X)\ge r(1+2\epsilon^2).
$$
Their normals have length $\sqrt{1+2\epsilon^2}$, and both primary contacts are strictly covered, one by each cap, for sufficiently small $\epsilon$. In the closed remainder and below $z,w\le r$ the rotation excludes all possible diameter pairs in a cone except those involving $x_0$. If $w\ge r$, the distance inequality with $x_0$ reads $d_y+z_0(w-r)\ge0$ because $x_0$ is low. Now (3) gives
$$
 G\ge(s-|b|)|t|+(z-z_0)(w-r)+d_y+z_0(w-r)\ge0.
$$
If $w>r$, equality forces $z=z_0$ and $d_y+z_0(w-r)=0$. Thus in all cases a remaining diameter pair in a cone must have $x=x_0$, $w\ge r$ and $d_y+z_0(w-r)=0$, up to order.

In $C_1$ this is impossible for sufficiently small $\epsilon$. Otherwise along a sequence $\epsilon\downarrow0$ the inequality on the remainder implies $w\to r$ and
$$
 |b|+c\|Y\|\le |b|+k\cdot Y\le2r\epsilon .
$$
Hence $b,Y\to0$. The equality gives $d_y\to0$, whereas the norm tends to $r<1$. Fix a sufficiently small $\epsilon$. Enlarge the first compact class inside the remainder by all points with $\|X\|\le\delta$ for sufficiently small $\delta>0$. Its diameter stays below $D$ by compactness, since it already included every point of the remainder with zero horizontal component. Otherwise bad pairs along $\delta\downarrow0$ would limit to a diameter pair of the first class. In all other cones retain only $\|X\|\ge\delta$, thereby excluding $x_0$. These closed classes cover the remainder.

The contact case therefore uses $2+44=46$ classes. The cone labels on the remainder are shared between all heights. They are not copied for each cap.

### 5. Strictness and a uniform gap

Each final class above is compact, so if it has no pair at distance $D$ its diameter is strictly below $D$. There are finitely many classes. Discard empty ones, take half the minimum of the positive diameter deficits as $\eta$, and assign every point to the first applicable label. The resulting parts have diameter $<D-\eta$. Restriction to the original set and rescaling preserve strictness. This also covers sets that never attain their diameter.

There is even a dimension-only $\eta_8>0$ such that the 47 diameters can be made $<(1-\eta_8)D_0$ for every input. Normalize the original diameter to one and translate a point to zero. The nonempty compact subsets of the closed unit ball are compact for the Hausdorff metric. For an elementary proof extract a subsequence on which the lists of occupied balls in fixed finite $1/n$-covers stabilize for every $n$, by diagonal extraction. This is Hausdorff Cauchy since equal lists give distance at most $2/n$. Its limit is the compact set of all subsequential point limits, by compactness of the unit ball. The diameter-one condition is closed since the diameter changes by at most twice the Hausdorff distance. For any such set with a strict cover of maximum diameter $1-\gamma$, the closed $\gamma/4$ neighborhoods of those classes cover every sufficiently close set with maximum diameter at most $1-\gamma/2$. A finite subcover gives a positive common margin, which can be halved for strictness. This argument supplies no explicit numerical value.


## Verification

[Audit.lean](Audit.lean) restates the propositions and prints their axiom dependencies. [Replay.lean](Replay.lean) rechecks the compiled module. See the [reproduction instructions](README.md) and [run log](verification.txt).

The horizontal label configuration is related to [A. Tolmachev, Proposition 5.2](https://arxiv.org/pdf/2611.16775). The assignment here uses the parity of the input. For context see [T. Tanaka's 86-part result](https://hexagonmath.org/2612.00805v1). Neither comparison is a premise, and no priority claim is made.
