# Counting large conic sections of a four-dimensional cap

**Research draft, 13 December 2026.** This is an informal bound on arbitrary caps, using the planar theorem of Voloch. The argument does not use the earlier estimate for cubic threefolds. It leaves the exponent in Green's question open.

## 1. Statement

Let $k=\mathbb F_p$ for a prime $p$. A cap is a set with at most two points on any line. For any cap $A\subset k^4$ write $n=|A|$. Let $c>0$ be fixed.

**Conic count.** At most $O_c(p^4)$ affine planes contain a nonsingular conic containing at least $cp$ points of $A$.

There are about $p^6$ planes. The proportion bound $O_c(p^{-2})$ matters because the variance of a random plane count is of order $p$ when $n$ is of order $p^3$. A proportion of order $p^{-1}$ of unusually large sections could still account for this variance.

**Consequence.** Write $L_p=\lfloor 44p/45+8/9\rfloor$. Then
$$
 f_4(p)\le p^2\left(L_p-\frac{45}{44}\right)+O(p)
 \le \frac{44}{45}p^3-\frac{353}{1980}p^2+O(p). \tag{1}
$$
Even without the rounding in $L_p$, the coefficient of $p^2$ is at most $8/9-45/44=-53/396$. For primes $p>5$, the remainder of $40-p$ modulo $45$ is at least two, since neither $40$ nor $39$ is a unit modulo $45$. Thus $L_p\le(44p+38)/45$, giving the last inequality in (1).

The same proof works with another planar threshold bounded below by a fixed positive multiple of $p$, replacing $45/44$ by $p/L_p$ with the new threshold. This is still a cubic upper bound.

We first prove the consequence, then give the geometric and combinatorial arguments for the count. The only planar arc theorem used is Voloch's bound quoted by Ball and Lavrauw in [*Planar arcs*, p. 4](https://arxiv.org/abs/1705.10940). It says that, for odd primes, every planar arc of size greater than $L_p$ lies on a nonsingular conic. One may complete the arc in the projective plane to apply the bound on the second largest complete arc.

## 2. Using the first three moments

Take a uniform affine plane $\pi$ and let $X=|A\cap\pi|$. Write $(u)_j=u(u-1)\cdots(u-j+1)$. Set $\mu=n/p^2$, $\alpha=n/p^3$, $Y=X-\mu$. By counting lines through a cap point, $n=O(p^3)$ and $X\le p+2$. Double transitivity on points, transitivity on ordered noncollinear triples, and the cap condition give
$$
 \mathbb E X=\mu,\quad
 \mathbb E (X)_2=\frac{(n)_2}{p^2(p^2+1)},\quad
 \mathbb E (X)_3=
 \frac{(n)_3}{p^2(p^2+1)}\frac{p^2-p}{p^4-p}.
$$
For the last factor the third point must avoid the line of the first two. In particular
$$
 \mathbb E Y^2=\alpha p+O(1),\qquad
 \mathbb E Y^3=-\alpha^3p^2+O(p). \tag{2}
$$
The negative term of order $p^2$ is essential. Indeed the third factorial moment is $\mu^3(1-1/p)+O(p)$, whereas the second is $\mu^2+O(1)$.

By Voloch and the conic count, $\Pr(X>L_p)=O(p^{-2})$, and hence $\mu\le L_p+O(1/p)$. We can assume $\alpha>1/2$ for (1). The nonnegative square $(Y+\alpha^2 p)^2$ is $O(p^2)$. Thus
$$
 \mathbb E[(L_p-X)(Y+\alpha^2 p)^2]\ge-O(p)
$$
by discarding the exceptional planes. On expansion,
$$
 (L_p-\mu)(\alpha^4p^2+\mathbb E Y^2)
 \ge\mathbb E Y^3+2\alpha^2p\,\mathbb E Y^2-O(p)
 =\alpha^3p^2+O(p).
$$
Consequently $\mu\le L_p-1/\alpha+O(1/p)\le L_p-45/44+O(1/p)$, as asserted. For a different threshold use a fixed lower bound for $\alpha$ smaller than the threshold divided by $p$, and the inequality $1/\alpha\ge p/L_p-O(1/p)$.

## 3. A geometric fact about conic families

We need the following fact over an algebraically closed field of characteristic zero.

**Lemma.** Let $X\subset\mathbb P^4$ be an integral hypersurface of degree $d\ge3$ whose Gauss map has image of dimension three. Any algebraic family of irreducible plane conics contained in $X$, with distinct spanning planes, has dimension at most four.

It suffices to treat the constructible parameter space where the spanning plane is not contained in $X$, since there are at most $d/2$ conic components per such plane. Planes contained in $X$ themselves form a family of dimension at most two. Indeed the planes through a smooth point must lie in the tangent hyperplane section and are components of that section. Only finitely many planes can lie entirely in the singular locus, of dimension at most two. We can select at most one conic per contained plane when counting planes.

Suppose there is an irreducible family of dimension $m\ge5$ not in the contained-plane case. The conics sweep a dense subset of $X$. Otherwise they lie in a fixed surface, on which nonplanar components carry at most a three-dimensional family of conics. To check the last assertion, adjoin a hyperplane through each conic's plane, adding one dimension. A general such hyperplane does not contain the nonplanar surface and has only finitely many curve components in its intersection with it. Even if the surface spans $\mathbb P^4$ this gives dimension at most three for the family of conics, which suffices here. If it spans a three-space, use plane sections in that space to get at most three as well. A fixed plane carries only one spanning plane.

At a general point $a$ of a general conic of the family, the plane of the conic is not contained in $T_aX$. Otherwise at a general point of $X$ there would be at least $m-2\ge3$ dimensions of such planes through it inside the tangent three-space, where the dimension is only two. Thus the intersection with the plane is transverse somewhere on the conic.

The general hyperplane through this plane cuts an integral surface out of $X$. Here is a justification since this particular linear system is a pencil. At the transverse point the two linear equations of the plane restrict to part of a regular system of parameters on $X$. Blowing up the pencil's base ideal produces an exceptional projective line there mapping isomorphically to the pencil, in the smooth locus near that line. After normalization there is still such a section. The Stein factorization to $\mathbb P^1$ therefore has finite part of degree one, since a finite map from an integral curve with a section has degree one. Equivalently the base function field is algebraically closed in that of the total space. Characteristic zero gives geometric integrality of the generic fibre. Passing back to $X$ introduces no surface component in the base, and the hyperplane section is a hypersurface with no embedded components.

We record the surface argument used next. For an integral surface $S\subset\mathbb P^3$ of degree $d\ge3$, take a smooth projective resolution and let $H$ be the hyperplane pullback. A family of distinct conics of dimension $r\ge2$ sweeps $S$. On the resolution their general strict transforms $C$ are smooth rational curves, since they map birationally to smooth conics, and are numerically equivalent after restricting to a dense open part of the family. We have $H^2=d$, $H\cdot C=2$. Two distinct general members through a general point meet, so the Hodge index theorem gives
$$
 1\le C^2\le 4/d.
$$
Thus $d=3$ or $4$ and $C^2=1$. Two distinct members of that open family cannot contain the same pair of distinct smooth points of $S$. Marking two points now shows $r+2\le4$. Hence $r=2$.

Moreover the sectional genus of $S$ is zero. Write $K_S$ for the canonical class on the resolution, so that $K_S\cdot C=-3$ by adjunction. For $d=4$ equality in the index theorem gives $H\equiv 2C$ numerically, hence $H^2+K_S\cdot H=-2$. For $d=3$ the residual plane section of the conic is a line. These lines move because a fixed line allows only a one-dimensional family of planes and each plane only finitely many conics. Thus a general residual line is not in the singular locus. Its strict transform $R$ is a smooth rational curve with $H\cdot R=1$ and $R^2\ge0$ by movement. We have $H\sim C+R+E$ with $E$ effective exceptional. The index theorem gives $C\cdot R>0$, since $C^2>0$ and $R$ is not numerically trivial. Intersecting the displayed decomposition with $R$ gives $C\cdot R=1$, $R^2=0$, $E\cdot R=0$. Intersecting with $C$ gives $E\cdot C=0$, so $E^2=E\cdot H=0$ and $E$ is numerically trivial by the index theorem. Adjunction gives $K_S\cdot R=-2$, and again $H^2+K_S\cdot H=-2$. This computes the genus of a general section on the resolution, equivalently the geometric genus of a general plane section.

Return to $X$. Adjoining a hyperplane through each conic gives dimension $m+1\ge6$. The general resulting surface is integral by the pencil argument, so the dimension bound of two on its conics forces the map to the four-dimensional space of hyperplanes to be dominant. Thus $d=3$ or $4$ and a general curve section of $X$ has geometric genus zero.

Here are details of the final implication of this genus calculation. Resolve $X$ by a smooth projective threefold $Y$ and let $H$ now be its hyperplane pullback, nef and big. A general member $S'$ and then a general curve section $B$ on it are smooth and integral by Bertini, with $B$ rational by the calculation above. The restriction maps on $H^1(\mathcal O)$ from $Y$ to $S'$ and from $S'$ to $B$ are injective by the exact divisor sequences, Serre duality and Kawamata–Viehweg vanishing for $K+H$ on the respective smooth varieties. Hence both $H^1(Y,\mathcal O_Y)$ and $H^1(S',\mathcal O_{S'})$ vanish. The sequences for $\mathcal O(H)$ now give
$$
 h^0(Y,\mathcal O(H))=2+h^0(B,\mathcal O(H))=d+3 .
$$
The complete linear system is base-point-free and maps birationally since its original subsystem already did. Its image in $\mathbb P^{d+2}$ has degree $d$, so is a variety of minimal degree. By the classical classification of varieties of minimal degree (for example Eisenbud and Harris, *On varieties of minimal degree*), a threefold of this kind with $d\ge3$ is a rational normal scroll or a cone. A scroll is covered by a one-parameter family of planes. The linear projection back to $X$ has center disjoint from the image, since the subsystem is base-point-free. A projected cone is a cone and a projected scroll is still covered by a one-parameter family of planes. In the latter case the tangent hyperplanes along each plane contain it, so have at most one dimension of variation there. Both possibilities give Gauss image of dimension at most two. This contradiction proves the lemma.

## 4. Using bounded-degree hypersurfaces over finite fields

The following two bounds will be used with absolute bounded degrees. Throughout, counts of conics use at most one geometrically irreducible conic per plane.

1. On an integral hypersurface $X$ of degree at least three with full-dimensional Gauss image, the number of selected conics containing at least $c p$ points of a set $E\subseteq X(k)$ is
$$
 O_{c,\deg X}(|E|p+p^3)
 \tag{3}
$$
provided $E$ is a cap.
2. On a geometrically integral hypersurface defined over $k$ of bounded degree with Gauss image of dimension less than three, or on any quadric or hyperplane, every cap has size $O_{\deg X}(p^2)$.

We give the justifications. All hypersurfaces in this application are taken projectively, using the projective closure for affine equations. For (3) use geometric integrality. The dimension bound in Section 3 holds uniformly for bounded degrees and all sufficiently large primes, by constructibility. Indeed, one can parametrize a plane and its smooth conic, require divisibility of the plane restriction by the conic equation and exclude identically zero restrictions. Geometric integrality, the dimension of the image of the Gauss map, and fibre dimensions of these parameter spaces are constructible conditions. A constructible family of exceptions over the integers missing characteristic zero occurs in only finitely many characteristics, by Chevalley's theorem applied over $\operatorname{Spec}\mathbb Z$. The contained-plane case can be counted directly as in Section 3.

Mark one point on the conic. This incidence space has dimension at most five. Outside a closed subset $Z$ of $X$ of dimension at most two, the fibres over points of $X$ have dimension at most two. Indeed the locus of fibres of dimension at least three has dimension at most two, and we can take its closure. All degrees and complexities are uniformly bounded by elimination in these fixed families. In particular a rational point outside $Z$ is on at most $O_{\deg X}(p^2)$ rational conics in the family. Any conic not contained in $Z$ has just $O_{\deg X}(1)$ points on $Z$ by Bézout. Charging at least $cp/2$ points of $E$ on each such conic gives the first term in (3).

For conics contained in $Z$, split it into its boundedly many irreducible components. A plane costs just one selected conic. For a nonplanar surface component, count pairs of selected conics and rational hyperplanes containing their planes. Each conic allows $p+1$ hyperplanes, at most one of which can contain the surface. Every other hyperplane has only boundedly many conic components in its intersection with the surface. There are $O(p^4)$ hyperplanes, giving the second term in (3). Components of lower dimension cost only a bounded number. This argument also works for components defined over an extension.

For the second bound, a hyperplane costs $O(p^2)$ by the pencil of lines through a point. A singular quadric is a cone, dealt with by projecting from a rational vertex point onto a quadric surface. A smooth quadric in projective four-space contains a rational line by the finite-field classification of quadratic forms. It contains no plane. Each of the $p^2+p+1$ planes through the line meets it in the line and a residual line counted with multiplicity, giving the required bound.

In characteristic zero a hypersurface with Gauss image of dimension $s<3$ has general Gauss fibre with closure a linear space of dimension $3-s$ by projective biduality. This assertion about general fibres persists for sufficiently large primes of bounded degree. Explicitly, for a value $h$ ask whether there exists a $(3-s)$-plane containing the smooth fibre and with the fibre of dimension $3-s$. This determines the plane uniquely, since a constructible set of full dimension in an irreducible plane is dense there. Require the points of the hypersurface outside the union of such good fibres to form a set of dimension at most two, including the singular locus. These are again constructible conditions true in characteristic zero. For a rational good value the unique plane is rational by Frobenius invariance. There are $O(p^s)$ rational values, and a cap in a projective $(3-s)$-plane costs $O(p^{2-s})$ by counting lines. The remaining points cost $O(p^2)$. This proves the second bound.

The point bounds used here are the elementary $O(p^r)$ bounds for sets of dimension at most $r$ and bounded complexity, applied on a bounded number of affine charts. All constants may depend on the fixed degree bound, and on $c$ in the incidence estimates.

## 5. A local incidence bound from the first five terms

Let $F$ be any polynomial with a smooth zero $a$ over $k$. The following observation involves an absolute degree bound $D_0$, independent of $\deg F$. Suppose $E\subset k^4$ is a cap such that each hypersurface of degree at most $D_0$ contains at most $B p^2$ of its points. The number of distinct planes through $a$ in which $V(F)$ contains a nonsingular conic through $a$ with at least $cp$ points of $E$ is
$$
 O_{B,c}(p^2),\qquad a\in E . \tag{4}
$$

Translate $a$ to zero, write the tangent hyperplane as $z=0$, and use $x\in k^3$ for the other coordinates. There are only $O(p^2)$ planes through $a$ in the tangent hyperplane. Each transverse plane has parametrization $x=tv+zw$, with $v\ne0$ and $w$ taken modulo $kv$, and $v$ up to scale. On the formal branch write
$$
 z=h(x)=Q(x)+C(x)+D(x)+J(x)+\cdots
$$
in homogeneous terms of degrees $2,3,4,5,\ldots$. A smooth conic as in (4) has equation in this plane
$$
 z=A t^2+B_1 t z+C_1 z^2,\qquad A=Q(v)\ne0 .
$$
Indeed it is tangent to $z=0$ and is the unique branch of $F$ in that plane through the point. If $A=0$ the conic would be reducible.

Set $r=z/t$, $T=A+B_1 r+C_1r^2$, so $t=r/T$ along the conic. With $u=v+rw$, substitution gives
$$
 T=Q(u)+r C(u)/T+r^2 D(u)/T^2+r^3 J(u)/T^3+O(r^4).
$$
For $Q(v)\ne0$ this uniquely determines the coefficients recursively. In particular
$$
 T=Q(u)+r L(u)+r^2 M(u)+r^3 N(u)+O(r^4),
$$
where the homogeneous rational functions are
$$
 L=C/Q,\quad M=(D-C L)/Q^2,\quad
 N=-CM/Q^2+(C L^2-2D L+J)/Q^3 .
$$
Thus a necessary condition is
$$
 [r^2]L(v+rw)+[r]M(v+rw)+N(v)=0. \tag{5}
$$
The three coefficients of $T$ are already determined by $v,w$. If $Q$ vanishes identically, there are no transverse conics to count.

If (5) is an identity, separate degrees in $w$. The second derivatives of $L$ and the first derivatives of $M$ vanish. Consequently $L$ is linear and $M$ constant by homogeneity and bounded degrees in large characteristic. In detail, a rational function of bounded degree with zero first derivatives is constant for $p$ larger than those degrees, by writing it in lowest terms and differentiating. Apply this also to the first derivatives of $L$. Every indicated transverse conic then lies on
$$
 z=Q(x)+z L(x)+M z^2,
$$
by comparing the first three coefficients of $T$.

If (5) is not an identity, its solutions in the plane parameters have dimension at most three. Indeed the nonzero equation after clearing denominators cuts dimension at most five in $(v,w)$, and the existence of a matching conic is unchanged by the two redundant parameters of rescaling $v$ and changing $w$ by a multiple of $v$. More explicitly, take the family of planes carrying a conic matching through order five, so that $T$ as determined above is quadratic modulo $r^4$. This is precisely agreement of the formal plane graphs through order five, an intrinsic condition. Each plane has at most one matching conic, as is also clear from the three coefficients. This family and its point incidence space have bounded complexity, using only the coefficients through degree five, irrespective of $F$. The incidence space has dimension at most four after marking a point on the conic. Hence outside a bounded-degree proper algebraic subset of ambient four-space every point is on at most a bounded number of these conics. This follows by taking the closure of the locus of fibres of dimension at least one as in Section 4. Put that subset inside the zero set of one nonzero polynomial of absolutely bounded degree, using a coordinate over $k$ of an equation if necessary for the rational points.

In both cases we now have a single hypersurface of bounded degree, with at most $O(1)$ indicated conics through any rational point outside it. In the identity case the number outside is zero. Take $D_0$ at least these absolute degree bounds. Planes whose indicated conic has at least $cp/2$ points of $E$ outside the hypersurface cost $O_c(|E|/p)=O_c(p^2)$ by incidence counting. For the remaining planes project the points of $E$ on the hypersurface, except $a$, from $a$ into the direction space $\mathbb P^3(k)$. The projection is injective by the cap condition. A random projective line there contains on average at most $B p^2/(p^2+1)$ projected points with variance at most the mean, by double transitivity. The lines correspond to planes through $a$, and the remaining planes require at least $cp/2-1$ projected points. By Chebyshev only $O_{B,c}(p^2)$ of the $O(p^4)$ lines qualify. This proves (4).


## 6. Finishing the count

Choose one qualifying conic for each indicated affine plane. We may take it over $k$, since five rational points of a nonsingular conic determine it. Take projective closures when using projective results.

Fix $D_0$ from Section 5. Repeatedly remove from the remaining points all those lying on one irreducible hypersurface over $k$ of degree at most $D_0$ that contains more than $B_0p^2$ remaining points. Here $B_0$ is a sufficiently large constant depending only on $D_0,c$. There are $O(p/B_0)$ removals since $n\ll p^3$. Each chosen hypersurface is geometrically integral. Otherwise rational zeros lie on the intersection of distinct Frobenius conjugates and cost $O_{D_0}(p^2)$. By Section 4, for $B_0$ large the chosen hypersurfaces have degree at least three and full-dimensional Gauss image.

At each removal count and set aside all still uncounted conics contained in the chosen hypersurface. An uncounted conic loses at most $2D_0$ points at any earlier removal, by restricting the equation to the conic. Thus every conic has at least $cp/2$ remaining points at the time it is counted or when the removals end, by the choice of $B_0$. For a removal of $m$ points, (3) bounds the count at that step by $O_c(mp+p^3)=O_c(mp)$. The groups removed are disjoint. Summing costs $O_c(np)=O_c(p^4)$.

The remaining set $E$ has at most $D_0 B_0p^2$ points on any nonzero polynomial of degree at most $D_0$ by factorization. Until no points remain, choose a polynomial $F$ of least degree through the current set and delete a smooth point $a$ of that set on $V(F)$. Such a point exists because interpolation gives $\deg F=O(n^{1/4})=O(p^{3/4})<p$ and some nonzero partial derivative cannot vanish everywhere on the set. At deletion charge every remaining conic through $a$ still carrying at least $cp/4$ current points just before deletion. It lies on $V(F)$ by Bézout, since $cp/4>2\deg F$ for large $p$. Section 5 shows that at most $O_c(p^2)$ charges occur per deletion. Every remaining conic receives at least $cp/4$ charges, so there are $O_c(np)=O_c(p^4)$ of them. This proves the conic count and completes the argument. $\square$

## 7. Comparison and scope

The planar bound alone cannot be applied to all sections because a whole conic is allowed in a cap. The exceptional-plane count controls their contribution in Section 2. For comparison, substituting a planar bound with leading coefficient $44/45$ in the term $u+\tfrac34(1-u)^2$ in the older bound discussed in [Hirschfeld and Thas, Theorem 5.23](https://arxiv.org/abs/2503.06243) leaves a positive correction to that leading coefficient. Formula (1) avoids that correction. This comparison alone does not establish priority.

The arguments use geometric theorems in characteristic zero, notably resolution of singularities, the Hodge index theorem, adjunction, Bertini, Kawamata–Viehweg vanishing, projective biduality and the classification of varieties of minimal degree. They have not been verified in Lean. Finite calculations can check the moment and local series formulas but cannot certify these geometric steps.

