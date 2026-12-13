# Plane sections of a four-dimensional cap

**Research draft, 13 December 2026.** This is an informal argument for Green 68. It links large planar arcs to the four-dimensional problem. The geometric estimate in Sections 1–4 is independent of the earlier cubic estimate. Section 5 explains what they give together. The polynomial bound asked for in dimension four remains open.

## 1. An average bound with no assumption on the cap

Write $k=\mathbb F_p$. Let $A\subset k^4$ have $n$ points and at most two on each line. Fix an integer $d\ge1$. Write
$$
 M_d=\max_{G\ne0,\ \deg G\le d}|A\cap V(G)|.
$$
For each affine plane $\pi$ write $m_d(\pi)$ for the analogous maximum on $A\cap\pi$, with the polynomials now in affine coordinates on $\pi$. These definitions use total degree. Take the average over all affine planes, with equal weights.

**Plane section estimate.** One has
$$
 \mathbb E_\pi m_d(\pi)\ll_d n^{1/4}+M_d/p^2 . \tag{1}
$$

The second term is necessary by taking sections of a single global equation. The first term comes from interpolating a polynomial on $A$. An important feature is that the degree $d$ in the second term is the same as in the plane tests.

The key is a local observation about a smooth point of a hypersurface. If many planes through the point cut out a small-degree curve there, a single polynomial of bounded degree, independent of the degree of the hypersurface, contains all those curves except for a small exceptional family. Bertini irreducibility then brings the relevant degrees back down to $d$.

We may assume $n>0$ and $p$ sufficiently large in terms of $d$, enlarging the constant in (1) to cover the remaining primes. Counting the lines through one cap point gives $n\ll p^3$.

## 2. From plane sections to a bounded-degree equation

Let $F$ be an arbitrary polynomial over $k$ in four variables with a smooth zero $a$. Consider a family of distinct affine planes through $a$, each containing a geometrically irreducible curve of degree at most $d$ through $a$ on $V(F)$. No bound on $\deg F$ is needed for this section. We show that either there are $O_d(p^3)$ such planes or there is one nonzero polynomial $G$ of degree $O_d(1)$ over $k$ containing their curves in all but $O_d(p^3)$ planes.

Translate $a$ to zero and choose coordinates $(x,z)\in k^3\times k$ in which the tangent hyperplane is $z=0$. The formal implicit function theorem gives a unique series
$$
 z=h(x)=\sum_{j\ge2} h_j(x),\qquad F(x,h(x))=0,
$$
with the $h_j$ homogeneous of degree $j$. Only truncated series are used, with no division by factorials.

There are just $O(p^2)$ planes through the point contained in the tangent hyperplane. Every other plane is parametrized by
$$
 x=t v+z w,\qquad v\in k^3\setminus\{0\},\quad w\in k^3 .
$$
The parameters are redundant by exactly $(p-1)p$, since $v$ can be scaled and $w$ changed by a multiple of $v$. In the plane the formal branch through the origin has equation $z=H(t)$ with
$$
 H(t)=h(tv+H(t)w).
$$
Its coefficients to any fixed order are polynomials of bounded degree in $v,w$, by successive substitution since $h$ starts in degree two. The plane restriction of $F$ is smooth at the origin, with nonzero linear term proportional to $z$. Any indicated curve through the origin has an equation dividing that restriction over the algebraic closure, and the complementary factor is a unit at the origin. Thus its equation vanishes identically on the formal branch.

Put $b=\binom{d+2}{2}$. For a positive truncation order $L$, consider the matrix having as its $b$ columns the coefficients of
$$
 t^i H(t)^j \pmod {t^L},\qquad i,j\ge0,\quad i+j\le d .
$$
On every indicated transverse plane this matrix has rank less than $b$. Consequently, for any **fixed** $L=L(d)$, if the number of indicated planes exceeds a sufficiently large multiple of $p^3$, every $b$-rowed minor vanishes identically in $v,w$. Indeed a nonzero minor has at most $O_{d,L}(p^5)$ zeros in six variables by the polynomial zero bound, whereas the planes supply $(p-1)p$ parameter pairs each. In particular the rank condition holds at $w=0$ over the rational function field $k(v)$, where $H(t)=h(tv)$.

Here is the choice of truncation order and construction of $G$. Let $L_0=b+1$, $L_{s+1}=(2db+2d^2+2)L_s$ and take $L=L_b$. In the vertical matrices ($w=0$) the ranks at the $b+1$ orders $L_s$ are nondecreasing integers less than $b$. For some two consecutive orders $l=L_s$ and $l'=L_{s+1}$ they are equal. Their kernels over $k(v)$ are then equal as well.

Let $r$ be this common rank. Select $r$ independent rows of the shorter matrix and $r+1$ columns with an $r$-rowed minor nonzero on those rows. The signed maximal minors, extended by zeros on the other columns, give a nonzero kernel vector $c_{ij}(v)$ valid also at the longer order. A row numbered $q$ (starting at zero) has entry homogeneous of degree $q-i$ at column $(i,j)$ if nonzero. Hence every nonzero $c_{ij}$ is homogeneous of degree $B+i$, where $B$ is the sum of the chosen row numbers minus the sum of the first indices of the $r+1$ columns. In particular $-d\le B\le b l$.

Define
$$
 G(x,z)=\sum_{i+j\le d} c_{ij}(x) z^j .
$$
This polynomial is nonzero, since for fixed $j$ the different $i$ give different homogeneous degrees. Its degree is at most $B+d$. Furthermore
$$
 G(tv,h(tv))=t^B\sum_{i,j} c_{ij}(v)t^i h(tv)^j
       \equiv0\pmod {t^{B+l'}} .
$$
The identity can first be read in Laurent series. It says the formal series $G(x,h(x))$ vanishes to order at least $B+l'$ by separating homogeneous parts. The choice of successive orders ensures
$$
 B+l' > d(B+d)\ \ge\ d\deg G . \tag{2}
$$

On returning to **any** indicated transverse plane, substitute $x=tv+H(t)w$. The order cannot decrease. If the restriction of $G$ to the plane is nonzero, (2) and plane Bézout force the indicated curve to divide the restriction. Indeed the curve is smooth at the origin and its local intersection multiplicity is the order of the substitution into its formal branch. If $G$ vanishes on the entire plane, containment already holds. This proves the local observation.

## 3. Keeping only low-degree components

Factor $G$ over the algebraic closure and consider one irreducible component $X$ of degree $e>d$. For all but $O_d(p^3)$ planes through $a$, the section of $X$ contains no irreducible **nonlinear** curve of degree at most $d$.

To see this, take the projective closure. If $X$ is a cone with vertex $a$, the equation in coordinates centered at $a$ is homogeneous. Its restriction to a plane through $a$ is a binary form, a product of linear forms unless the whole plane is contained. The latter planes form a proper closed subset of the family of planes.

Otherwise projection from $a$ on $X$ has three-dimensional image. In fact the only positive-dimensional fibres off the center come from lines through $a$ contained in $X$, and a general point is on no such line. By Bertini irreducibility a general hyperplane through $a$ cuts an integral surface away from the base point, and the projection on that surface has two-dimensional image. A second general hyperplane through $a$ therefore gives an irreducible plane curve of degree $e$. Here we use the usual Bertini theorem for a linear system whose image has dimension at least two, off its base locus. There can be no additional curve supported at the base point. Reducedness also follows by generic separability of the projections for $p>e$, or by working first in characteristic zero and spreading out the assertion for bounded degrees.

For precision about the exceptional count, in the noncone case the bad condition that the homogeneous restriction is zero or reducible over the algebraic closure is closed, of bounded complexity in the four-dimensional Grassmannian of planes through $a$. The reducible forms are the union of the projective images of multiplication maps in the possible degrees. The zero restriction alone is used in the cone case. These proper subsets have $O_d(p^3)$ rational points by the bounded-degree point bound, also when the components require an extension. Equivalently one may use finitely many affine charts of the Grassmannian and the polynomial zero bound. For the characteristic-zero option, existence of a nonzero irreducible restriction in the noncone case is constructible in the equation and center by these same tests. The exceptional characteristics of this universal bounded-degree assertion form a constructible subset of $\operatorname{Spec}\mathbb Z$ missing the generic point and hence are finite.

The union of the remaining components of $G$, of degrees at most $d$, contains at most $O_d(M_d)$ cap points. Even a component defined only over an extension has all its rational points on a nonzero polynomial over $k$ of degree at most $d$, by extracting a nonzero coordinate of its equation in a field basis.

Thus except for $O_d(p^3)$ planes, every indicated nonlinear curve in Section 2 has all its cap points in a single set $S\subseteq A$ of size $O_d(M_d)$, fixed for the point $a$ and the chosen $F$. This follows since an irreducible curve contained in a finite union is contained in one member.

## 4. Deleting points and counting curves

For each affine plane choose a geometrically irreducible nonlinear curve of degree at most $d$ with maximal cap intersection, allowing the zero count if there is no such curve. Write $m(\pi)$ for the resulting count. Curves can be chosen over $k$ here. We have
$$
 m_d(\pi)\le O_d(1)+d\,m(\pi).
$$
Indeed factor a maximizing polynomial geometrically. Each line contributes at most two points. Any factor not defined over $k$ up to scale shares its rational zeros with a distinct Frobenius conjugate and so contributes at most $d^2$ points by Bézout.

Fix a threshold $s>C_d(n^{1/4}+M_d/p^2)$ with $C_d$ sufficiently large. Keep the chosen curves with at least $s$ cap points. We claim
$$
 \#\{\pi:m(\pi)\ge s\}\ll_d
 \frac{np^3}{s}+\frac{n M_d p^2}{s^3}. \tag{3}
$$

Repeatedly take a nonzero polynomial $F$ of least degree vanishing on the remaining cap points, while there are any. Its degree is at most $C n^{1/4}$ by counting monomials, less than $p$ for large $p$ since $n\ll p^3$. At least one remaining point $a$ is smooth on $V(F)$, since some partial derivative is nonzero and cannot vanish on all remaining points by minimality. Delete $a$, charging one incidence on every kept curve through it with at least $s/2$ remaining points just before deletion. Every such curve lies on $V(F)$ by Bézout, since $s/2>d\deg F$.

Apply Sections 2–3 at $a$. Apart from $O_d(p^3)$ charges, all the charged planes have at least $s/2$ points from a fixed $S$ with $|S|\ll_d M_d$. The direction map from $a$ on $S\setminus\{a\}$ is injective by the cap property. The planes through $a$ correspond to projective lines in the direction space $\mathbb P^3(k)$. A random such line contains on average
$$
 \mu=\frac{|S\setminus\{a\}|}{p^2+1}
$$
of the indicated directions, with variance at most $\mu$. This uses double transitivity on points and the fixed size of the line, giving nonpositive covariance between different point indicators. By increasing $C_d$ we have $\mu\le s/8$ and $s/2-1\ge s/4$. Chebyshev's inequality over the $O(p^4)$ lines bounds these further charges by $O_d(M_d p^2/s^2)$. In total there are $n$ deletions and each kept curve receives at least $s/2$ charges. This proves (3).

Divide (3) by the number of affine planes, of order $p^6$. Using the trivial probability bound of one as well, integrate the tail up to the cap bound $p+2$ in each plane. The result for $n>0$ is
$$
 \mathbb E_\pi m(\pi)
 \ll_d n^{1/4}+M_d/p^2+
 \frac{n\log(2p)}{p^3}
 +\left(\frac{nM_d}{p^4}\right)^{1/3}.
$$
The last two terms are $O(n^{1/4})$ because $M_d\le n\ll p^3$. This proves (1). $\square$

## 5. Consequences for Green's questions

For quadrics one has $M_2\ll p^2$ by the elementary ruling argument in Section 7 of [Secant walks](CubicHypersurfaces.md). In particular the average in (1) for $d=2$ is $O(n^{1/4})$ when $n>0$.

For cubics, using the informal estimate $M_3\ll p^{3-1/20}$ from that draft gives
$$
 \mathbb E_\pi m_3(\pi)\ll p^{19/20}. \tag{4}
$$
Let $b(p)$ be the maximum, over planar arcs, of the minimum number of their points outside a nonzero equation of degree at most three. Every plane section is an arc, and the average size of a plane section is $n/p^2$. Therefore
$$
 f_4(p)\le p^2 b(p)+O(p^{3-1/20}). \tag{5}
$$

In particular Green's planar conjecture $b(p)=o(p)$ would imply $f_4(p)=o(p^3)$. Conversely, if $f_4(p)\ge c p^3$ for arbitrarily large primes with a fixed $c>0$, then at those primes almost all plane sections of a maximizing cap would have size at least $cp/2$ and have $o(p)$ points on **every** cubic. Indeed the section size has variance at most its mean by double transitivity on affine points, and one can use Markov's inequality with (4).

The planar conjecture is still open. Even an affirmative answer to it, combined with (5), would leave a gap to the question $f_4(p)\ll_\varepsilon p^{2+\varepsilon}$. This argument has not been formalized in Lean.
