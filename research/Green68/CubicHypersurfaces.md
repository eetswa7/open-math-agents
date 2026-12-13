# Secant walks and caps on cubic threefolds

**Research draft, 13 December 2026.** This informal argument studies a restricted case of Green's Problem 68. The method uses the geometry of the third intersection of a secant line with a cubic. The desired exponent in the question is $2+o(1)$ even in this restricted setting.

## 1. Overview

A cap in projective or affine space has at most two points on every line. Let $k=\mathbb F_p$ for a prime $p$. The proposed result is as follows.

**Theorem.** For a nonzero polynomial $F$ of degree at most three in four variables over $k$, every cap $A\subset V(F)(k)$ satisfies
$$
 |A|\ll p^{3-1/20}.
$$
The constant is independent of $F$ and $p$. In particular, this gives part of the proposed H3 in the revised section reduction. It leaves a gap of $19/20$ in the exponent.

The main case is an irreducible cubic hypersurface $X\subset\mathbb P^4$. At a typical pair of points $a,y$ let $r_a(y)$ be the third intersection of the line with $X$. A cap contains no triple $a,y,r_a(y)$ where this operation gives distinct points. For smooth cubics, and many singular ones, we will show that three successive independent random operations acting on **two** starting points with the same three centers give a distribution close to uniform. This implies a mixing estimate for the original triple relation by Cauchy–Schwarz.

Sections 2–5 give the geometric argument over the complex numbers. Section 6 supplies the passage to finite fields. Sections 7–9 discuss the hypotheses and exceptional cubics. Section 9 uses a variant of the cover argument for one of the families.

## 2. The geometric claim

For now let $X\subset\mathbb P(V)$ be a geometrically integral cubic threefold over $\mathbb C$, with $\dim V=5$. Write $X^o$ for its smooth locus. We require the following conditions.

1. The singular locus has dimension at most one. Thus $X$ is normal.
2. The Gauss map $x\mapsto T_xX$ has three-dimensional image.
3. Every connected finite étale cover of $X^o$ has degree one. We will also give a variant for a family in Section 9 where only the last step of the argument changes.

The Gauss map has differential of rank three at a general point by characteristic zero. In particular the cubic is not a cone. Use a symmetric trilinear form $F$ with equation $F(x,x,x)=0$, using the same letter for a projective point and a representative when appropriate. Put
$$
 A_y=F(y,y,-),\qquad Q_y(a)=F(a,a,y).
$$
On the open set with $A_y(a)Q_y(a)\ne0$ the third point has representative
$$
 r_a(y)=Q_y(a)y-A_y(a)a .
$$
Expanding the cubic verifies the formula. Here $a,y$ and the third point are distinct, and all intersections are simple. In particular the third point is smooth. For fixed smooth $a$, $r_a$ is an involution on this open set. Neither excluded polynomial vanishes identically in $y$ because $a$ is smooth and the cubic is not a cone. The involution is symmetric in its two arguments as a projective operation.

On $M=X^o\times X^o$ let $R_a=(r_a,r_a)$ act simultaneously. The main claim is that for general $P\in M$ the map
$$
 \Phi_P:(a,b,c)\longmapsto R_cR_bR_a P \tag{1}
$$
from $(X^o)^3$ to $M$ is dominant with geometrically integral generic fibre. We work on the open domain where all steps are defined by the preceding simple intersection condition.

We prove two facts. The two-step map $(a,b)\mapsto R_b R_a P$ is already dominant for general $P$. Also, there is no prime divisor of $M$ that is preserved birationally by $R_bR_a$ for general $a,b$. The third step in (1) converts these two facts into geometric integrality.

## 3. The differential and two-step dominance

Fix a representative $y$, so tangent vectors are represented in $\ker A_y/\langle y\rangle$. For fixed $a$ consider the derivative at $b=a$ of $b\mapsto r_b r_a(y)$. For $\delta$ tangent at $a$ it is
$$
 L_{a,y}(\delta)=\frac{A_y(a)\delta-A_y(\delta)a}{Q_y(a)}\pmod y. \tag{2}
$$
Indeed put $P_0=A_y(a)$, $Q_0=Q_y(a)$ and $x=Q_0 y-P_0 a$. The representative $Q_x(b)x-A_x(b)b$ takes the value $Q_0^3 y$ at $b=a$. Its derivative modulo $y$ is $Q_0^2(P_0\delta-A_y(\delta)a)$ after using $A_a(\delta)=0$. This proves (2). The map is an isomorphism, also clear since the varying point $b$ is being reflected with fixed center $x$.

For a general intermediate pair $(y,z)$ define
$$
 W=\ker A_y\cap\ker A_z,\qquad c_0=-A_z(y)/A_y(z).
$$
The two denominators $A_y(z),A_z(y)$ are nonzero. We have $V=\langle y,z\rangle\oplus W$ and both tangent spaces identify with $W$. The image of the simultaneous derivative in (2) is the graph of $B_a=L_{a,z}L_{a,y}^{-1}$. Write
$$
 a=\alpha y+\beta z+w_a,\quad w_a\in W,\quad \ell_a=A_a|_W,\quad
 s_a=\frac{Q_y(a)A_z(a)}{A_y(a)Q_z(a)} .
$$
For general $a$ we have
$$
 B_a=s_a I+(c_0-s_a)\frac{w_a\otimes\ell_a}{\ell_a(w_a)} . \tag{3}
$$
Indeed for $u\in W$ a lift of $L_{a,y}^{-1}u$ is
$$
 \frac{Q_y(a)}{A_y(a)}\left(u-\frac{A_a(u)}{Q_y(a)}y\right).
$$
Applying $L_{a,z}$ and projecting modulo $z$ gives $s_a u$ plus $A_z(y)w_a A_a(u)/(A_y(a)Q_z(a))$. Now $\ell_a(w_a)=-\alpha Q_y(a)-\beta Q_z(a)$ gives (3).

We verify that $B_a-B_b$ is invertible for general $a,b$. The quadratic form $F(y,-,-)$ on $W$ is nonsingular, since its polar matrix represents the differential of the Gauss map on the projective tangent space at $y$. In a local curve through $y$ take a representative
$$
 b=y+t w+O(t^2),\qquad w\in W,\quad F(y,w,w)\ne0.
$$
We can normalize the coefficient of $y$ to one. The cubic equation gives $A_y(b)=-t^2 F(y,w,w)+O(t^3)$ and $Q_y(b)=-t^2 F(y,w,w)+O(t^3)$. Thus $s_b\to-c_0$. Also $w_b=t w+O(t^2)$ and $\ell_b=2t F(y,w,-)|_W+O(t^2)$, so $\ell_b(w_b)$ has nonzero quadratic term. At $b=r_y(z)$, all denominators in $s_b$ are nonzero and $s_b=c_0$, since $w_b=0$ there. In particular $s$ is nonconstant.

For general $a,b$ with independent $w_a,w_b$, the determinant on their span is
$$
 (c_0-s_b)(s_a-c_0)
 \left(1-\frac{\ell_a(w_b)\ell_b(w_a)}{\ell_a(w_a)\ell_b(w_b)}\right).
$$
On the quotient the difference acts as $s_a-s_b$. The parenthesis is generically nonzero. Fix general $a$, and in the local curve above choose $w\in\ker\ell_a$ with $F(y,w,w)\ne0$. Such a choice exists as a nonsingular ternary quadratic form has no totally isotropic plane. Then $w$ is independent of $w_a$ and the fraction tends to zero. This proves invertibility.

To conclude, start at $P=R_a(y,z)$ and vary the two centers at $(a,b)$. Pull the output differential back to the intermediate pair by the isomorphism $dR_b$. The first-center image is the graph for $a$. Differentiating $R_b^2=1$ shows that the second-center image is the graph for $b$, with a minus sign on the derivative. Hence the two images span the tangent space of $M$. Since $(y,z,a,b)\mapsto(P,a,b)$ is birational, this proves two-step dominance for a general starting pair.


## 4. No invariant divisor for pairs

Suppose a prime divisor $D\subset M$ is taken birationally to itself by $R_b R_a$ for general $a,b$. A general point $(y,z)$ of $D$ has $y\ne z$. At least one coordinate projection of $D$ is dominant, since $5>2+2$. Interchange them so that $y$ is general in $X$.

We first record three properties of the polar divisor $D_y=\{a\in X:Q_y(a)=0\}$ for general $y$.

* It is reduced at the generic point of each component.
* At the generic point $a$ of every component the Gauss map has rank three.
* At each such generic point $A_y(a)\ne0$.

For these assertions consider the incidence $A_a(y)=0$ on $X\times X$. It is a divisor, every component of dimension five dominating the $a$ coordinate. Indeed the fibre over a smooth $a$ has dimension two, and above the singular locus the total dimension is at most four. Over general $a$ the tangent hyperplane section is reduced and $F(a,y,y)$ does not vanish identically on any of its components. To see this, in the tangent hyperplane write $y=t a+w$ with $w$ in a complement to $\langle a\rangle$ in $\ker A_a$. The equation is
$$
 3t F(a,w,w)+F(w,w,w)=0 .
$$
The quadratic is a nonsingular ternary form. Divisibility of the cubic term by the quadratic would make the section the union of a quadric cone and a plane. We must rule this out generically.

The plane does not pass through the point of tangency, since the coefficient of $t$ in its equation is nonzero. It meets the quadric cone in a conic of singular points of the section. At every smooth point of $X$ on that conic the Gauss map has the same value, the tangent hyperplane. A general such value has finite fibre. If instead the conic is contained in the singular locus of $X$, the hyperplane contains an entire curve component of that fixed locus. This also cannot happen for a general tangent hyperplane, since then all tangent hyperplanes would pass through a fixed point and $X$ would be a cone. Thus divisibility is impossible. The tangent section is irreducible and reduced, by the displayed linear equation in $t$ with coprime coefficients.

Consequently the incidence is generically reduced and irreducible, and its general point satisfies the last two assertions. Projection to $y$ has fibres of pure dimension two for smooth $y$. In characteristic zero generic smoothness on the smooth part of the incidence implies generic reducedness along every component of a general fibre. Any proper closed subset of the incidence has dimension at most four and hence meets a general fibre in dimension at most one. This gives all three properties.

As $Q_z$ is not proportional to $Q_y$, it cannot vanish on all components of $D_y$. Indeed otherwise $Q_z/Q_y$ has no divisorial poles on the normal projective variety $X$, so is constant, and there is no nonzero quadratic equation on $X$. Proportionality as polynomials is impossible since $v\mapsto Q_v$ has no kernel for a noncone.

At a general point of $D$ the tangent hyperplane to $D$ admits a nonzero covector $(u,v)$ in its annihilator. Use linear representatives vanishing respectively on $y,z$, defined modulo $A_y,A_z$. For general $a$, the maps around $b=a$ are regular, and the identity of preservation extends to this value of $b$ since the divisor is closed. Differentiating the preservation condition by (2), we get for general $a$
$$
 \frac{A_y(a)u-u(a)A_y}{Q_y(a)}
 +\frac{A_z(a)v-v(a)A_z}{Q_z(a)}
 \in\langle A_a\rangle . \tag{4}
$$
Neither covector can vanish in the cotangent space, since the two component maps in (2) are isomorphisms. Wedge with $A_a$, clear denominators and restrict to a component of $D_y$ where $Q_z$ does not vanish identically. Since $A_y(a)\ne0$ generically there, (4) forces $[A_a]$ into the fixed projective line spanned by $[u],[A_y]$. But the Gauss map has rank three at the general point of the component, so its image on the component has dimension two. This contradiction proves the assertion.

## 5. The third step

Fix a general starting pair $P$. Let $K=\mathbb C(M)$, embedded by the two-step map into $L=\mathbb C(X^2)$, the function field of the two centers. This is a finite separable extension by Section 3. For the three-step map let $E$ be the relative algebraic closure of $K$ in $\mathbb C(X^3)$ under pullback by (1). It is finite over $K$. We show $E=K$.

If a prime divisor $D$ of $M$ is branched in $E$, take the independent generic third center $c$. After extending the ground field to $\mathbb C(c)$ the cover from $E$ embeds, by pullback under $R_c$, into the cover from $L$. Indeed (1) factors over this field as the two-step map followed by $R_c$. The compositum of the embedded $E$ and the field of the third center is a copy of the constant extension of $E$: the image variables of (1) are algebraically independent of the choice of $c$ in the sense that the map to $(\Phi_P,c)$ is dominant, and adjoining $E$ is finite. Equivalently the induced rational map to the normalization of $M$ in $E$ times $X$ is dominant by dimension and irreducibility.

At the generic point of $D$, $R_c$ is a local isomorphism with inverse itself. This uses only that each coordinate is smooth and both excluded conditions are proper in $c$. Thus the transform of $D$ under $R_c$ is one of the finitely many branch divisors of the constant extension of $L/K$. Ramification indices multiply in a tower, and a constant extension over the algebraically closed ground field creates no new branch divisors. This means that for general $c$ the image of $D$ is one fixed divisor $D'$ over $\mathbb C$. In particular $R_bR_a$ preserves $D$ birationally for general $a,b$, impossible by Section 4.

The normalization in $E$ is therefore unramified in codimension one, hence étale on $M$ by purity of the branch locus. The étale fundamental group of a product over $\mathbb C$ is the product of the étale fundamental groups, so condition 3 forces $E=K$. In characteristic zero the resulting function field extension is regular. This proves the geometric claim.

## 6. Counting over a finite field

We explain the uniformity used in passing to finite fields. Take any constructible family of cubic equations over the integers for which the geometric claim in Section 2 holds for all complex members. The open domain of (1), with the starting pair variable, maps to the space of starting and ending pairs by $(P,a,b,c)\mapsto(P,\Phi_P(a,b,c))$. For every complex member a general starting and ending pair has geometrically integral fibre of dimension three. One can apply Sections 3–5 over an algebraically closed field of characteristic zero containing a generic starting pair, or use constructibility of the fibre conditions and the assertion for general complex starting pairs.

The locus of fibres of this dimension and geometric integrality is constructible for morphisms of finite presentation over a Noetherian base, by the usual fibre dimension and geometric integrality theorems. The condition that its complement in $M\times M$ have dimension at most eleven is constructible in the coefficient space as well. Thus the bad parameters of the specified family have image in a constructible subset of $\operatorname{Spec}\mathbb Z$ missing the generic point, hence only occur in finitely many characteristics. This application does not require a uniform version of simple connectedness in positive characteristic. All constructible sets used have bounded complexity in the fixed family. Over sufficiently large finite fields the number of exceptional pairs of pairs is $O(p^{11})$ by the polynomial point bound in bounded complexity.

Put $U=X^o(k)$, $N=|U|=p^3+O(p^{5/2})$, by Lang–Weil. For each center $a\in U$, let the operator $R_a$ on functions of two points evaluate at the simultaneous reflection, setting the result to zero when either reflection is undefined. It is a self-adjoint partial permutation. Put $S=\mathbb E_{a\in U} R_a$. This is symmetric, nonnegative entrywise, with row sums at most one. For all but $O(p^{11})$ entries, Lang–Weil on the fibres just studied gives
$$
 S^3(P,Q)=\frac{p^3+O(p^{5/2})}{N^3}
          =N^{-2}(1+O(p^{-1/2})).
$$
All point counts here are uniform by the bounded-complexity form of Lang–Weil, also for locally closed varieties.

For any real function $H$ on $U^2$ of mean zero and bounded in modulus by one, let $e_P$ be the fraction of exceptional entries in row $P$. On the good entries the absolute differences from the uniform weights in the row sum to $O(p^{-1/2})$. By the row sum bound, the total weight on bad entries is at most $e_P+O(p^{-1/2})$. Hence
$$
 |S^3H(P)|\le 2e_P+O(p^{-1/2}),\qquad
 \|S^3H\|_2\ll p^{-1/2}, \tag{5}
$$
using uniform probability norms and $\mathbb E e_P^2\le\mathbb E e_P\ll p^{-1}$.

Let $f$ be the indicator of a cap in $U$, of density $\delta$, and $g=f-\delta$. Set $H=g\otimes g$. By the spectral theorem and Hölder,
$$
 \|SH\|_2\le\|H\|_2^{2/3}\|S^3H\|_2^{1/3}
 \ll\delta^{2/3}p^{-1/6}.
$$
Take $g(r_a y)$ to be zero off the reflection domain. By Cauchy–Schwarz in $a$,
$$
 \left|\mathbb E_{a,y} f(a)f(y)g(r_a y)\right|^2
 \le\delta\langle f\otimes f,S(g\otimes g)\rangle
 \ll\delta^{8/3}p^{-1/6}.
$$
For each fixed smooth $a$, only $O(p^2)$ points are excluded by the linear and quadratic tests. On the domain with both inputs in the cap the third point is outside it. The left side is therefore at least $\delta^2(\delta^2-O(\delta/p))_+^2$. We conclude $\delta\ll p^{-1/20}$. The singular locus costs at most $O(p)$ additional points. This proves
$$
 |A|\ll p^{3-1/20} \tag{6}
$$
on these families.


## 7. First reductions and isolated singularities

We work with large primes. All exceptional characteristics in the arguments can be covered by increasing an absolute constant. We homogenize in projective four-space. A cap on a degree-one component has size $O(p^2)$ by counting lines through a point in three-space. An irreducible component over the ground field that splits geometrically has only $O(p^2)$ rational points, since these lie in the intersection of distinct conjugate components, of bounded degree and dimension at most two. It suffices to treat geometrically integral hypersurfaces of degree two or three.

A cone with a rational vertex point contributes $O(p^2)$ cap points. Project from the vertex onto the base hypersurface in a complementary three-space, which has $O(p^2)$ rational points, and use the line bound. For degree less than the characteristic, if the defining form is a cone geometrically, its vertex space is defined by linear equations on directions of identically vanishing derivative and has a rational point. This accounts also for singular quadrics. A nonsingular quadric in five variables has a rational isotropic two-space by the usual finite-field classification. In projective terms it contains a rational line but no plane. The $p^2+p+1$ planes on that line each contribute at most two more cap points from a residual line.

We henceforth take a noncone integral cubic threefold $X$. If the singular locus contains a rational line, take coordinates $a,b,v$ with $v$ a triple and the line given by $v=0$. The equation is
$$
 aQ_1(v)+bQ_2(v)+C(v)=0
$$
since the cubic and all first derivatives vanish on the line. In the planes of the pencil the residual equation is linear. Only $O(p)$ planes are contained in the cubic since their directions in $\mathbb P^2$ annul the three displayed coefficients and at least one is nonzero. Each such plane contains at most $p+2$ cap points. This gives $O(p^2)$ in total.

For the remaining geometry it is enough to use characteristic zero for checking the three conditions of Section 2, then to use the constructibility argument of Section 6 on the specified families. We spell out the geometric cases to which this applies. The basic degree and incidence arguments below are also valid directly over algebraically closed fields of sufficiently large characteristic.

Suppose first that $X$ has only isolated singularities or is smooth. The Gauss map has three-dimensional image. Indeed by projective biduality in characteristic zero a positive-dimensional general contact locus has closure a positive-dimensional linear space. On a line in this closure the gradient coordinates are proportional quadratics with a common zero, giving a singular point. Thus the general tangent hyperplane would pass through one of finitely many singular points. By irreducibility all tangent hyperplanes would contain one fixed point, contradicting the noncone assumption.

For condition 3 consider a connected finite étale cover of the smooth locus and take the normalization of $X$ in its function field. This gives a finite map from an integral projective variety. The inverse image of a general hyperplane section is irreducible by the Bertini irreducibility theorem, since the base-point-free linear system has image of dimension three. The section itself is a smooth cubic surface disjoint from the singularities. Such a surface is simply connected by the Lefschetz hyperplane theorem. Its inverse image is a connected finite étale cover, so the degree must be one. This proves (6) for the family of noncones with isolated or no singularities.

We record the possibilities for larger singular loci. Any secant line of two different singular points is contained in $X$, by the two double zeros. A general hyperplane section is an integral cubic surface by Bertini. If the singular locus contains an irreducible surface, its general hyperplane section is an integral curve of singular points of the cubic surface. This curve must be a line: the secants of a nonlinear plane curve fill its plane, and those of a nonplanar curve in three-space are dense there. An integral cubic surface cannot contain a plane. Hence the singular surface has degree one. Two such planes are impossible since their join would be contained in $X$. The unique plane is defined over the ground field, giving a rational singular line as already treated.

Suppose the singular locus has dimension one. A general hyperplane avoids tangency at any smooth point of $X$ and meets the reduced singular curves transversely away from isolated or intersection points. The resulting cubic surface has only isolated singularities. It has at most four singular points. Three collinear ones would force the gradient quadrics to vanish on their whole line. Four coplanar ones would give six distinct lines in a plane section, impossible. With four independent singular points choose coordinate axes there. Only squarefree cubic monomials remain, all four with nonzero coefficients by irreducibility. After scaling this is the Cayley cubic. On the coordinate torus its reciprocal equation is smooth, and on the boundary only the four coordinate points are singular. Consequently the sum of degrees of all reduced singular curve components of $X$ is at most four.

A nonplanar irreducible singular curve cannot span a three-space, since its secants would fill that space. A nondegenerate curve in four-space has degree at least four and equality forces a rational normal quartic by the minimal degree theorem. It would be the unique curve component, hence defined over the ground field. Its secant variety is three-dimensional and equals $X$. Here every geometric point outside the quartic is on a unique secant or tangent line, since the quartic separates all subschemes of length four. Explicitly, the chords including tangents form a complete family parametrized by the symmetric square of the curve, two disjoint length-two schemes span disjoint lines by polynomial interpolation, and chords sharing a point can meet only there. This proves both the dimension and the asserted uniqueness. For a rational point the scheme of length two is then fixed by Frobenius. The possible pairs of rational points, conjugate pairs over $\mathbb F_{p^2}$, and double rational points number $O(p^2)$ altogether by the degree bound. Thus the cap has size $O(p^2)$.

Every nonlinear plane component is a conic: a higher-degree irreducible plane curve would force every gradient quadric to vanish on the plane. We next treat conics, followed by the case where all curve components are lines.

## 8. A singular conic

Work first over the algebraic closure. If a conic in the plane $U=V=0$ is singular on $X$, denote its nonsingular ternary equation by $Q(W)$ in the three remaining coordinates. The plane lies in $X$ by secants. The two coefficients linear in $U,V$ are multiples of $Q$, not both zero as we have excluded a singular plane. After changing $U,V$ and completing a square in $W$, the equation becomes
$$
 U Q(W)+V^2 L(W)+C(U,V)=0, \tag{7}
$$
where $L$ is linear and $C$ binary cubic. Write $Q(W)=B(W,W)$ for the associated bilinear form and choose $e$ with $L(W)=2 B(W,e)$. In the chart $U=1$ the substitution $Z=W+V^2 e$ gives
$$
 Q(Z)=h(V),\qquad h(V)=V^4Q(e)-C(1,V).
$$

If $h$ is not identically zero, the Gauss map in characteristic zero has rank three generically. To see this, even the part of its coordinates corresponding to $(W,V)$ is
$$
 [\,2B(Z,-): 2V L(Z)-h'(V)\,].
$$
For fixed general projective direction $[w]$ of $Z$, write $Z=\lambda w$, with $\lambda^2=h(V)/Q(w)$. The last coordinate after division by $\lambda$ is $2V L(w)-h'(V)/\lambda$. On normalizing $Q(w)=1$ we see it varies on each component of this one-dimensional fibre for general $w$ if $L\ne0$, since the coefficient $L(w)$ varies and the function $h'(V)/\lambda$ is independent of $w$. If $L=0$, irreducibility forces $\deg h=3$ and $h'(V)^2/h(V)$ is nonconstant. This proves the assertion.

In these coordinates write $Q(Z)=uv+w^2$. The open part $u\ne0$ is $\mathbb G_m\times\mathbb A^2$. A connected finite étale cover of $X^o$ stays connected on this open part, where over $\mathbb C$ all such covers are given by roots of $u$ by the fundamental group of the punctured line. In $uv=h(V)-w^2$ the function $u$ has a simple zero at a smooth divisor, using a general $V$ with $h(V)\ne0$. Thus a root cover of degree greater than one would ramify there. This proves condition 3 and hence (6) for this family.

If $h=0$ identically, then $C=0$ and $e$ is nonzero isotropic by irreducibility. The equation is equivalent over the algebraic closure to
$$
 U(uv+w^2)+V^2u=0 .
$$
The singular locus consists of two conics in $U=V=0$ and $u=w=0$. A point with $Uu\ne0$ lies on a unique line connecting them. Indeed decompose its vector into one vector on each conic by splitting the shared coordinate $v=-w^2/u-V^2/U$. The unordered conics are intrinsic, so a rational point in this open set has a Frobenius-stable pair of endpoints, with only $O(p^2)$ possible pairs even if the conics are conjugate. The complement is contained in two hyperplane sections with $O(p^2)$ rational points, also if their equations require an extension. This case again gives $O(p^2)$.

## 9. Singular lines

The outstanding case has only lines as one-dimensional components of the singular locus, none rational. Any two lines meet, since skew singular lines would give a full three-space of secants. Three nonconcurrent such lines would be a triangle, forcing all gradient quadrics to vanish on its plane. Therefore the lines are concurrent and their common point $O$ is rational. There are at least two since none is rational.

With $O$ the $z$ coordinate point the equation is $zQ(v)+C(v)=0$ in four further coordinates $v$. The distinct singular line directions are in the radical of $Q$ by differentiation. Thus $Q$ has rank at most two. Rank zero was excluded with cones. In rank one take the rational linear form whose square is proportional to $Q$ as affine denominator. On that chart the equation is the graph of a cubic polynomial $f$ in three variables. The complement is a proper hyperplane section.

If the graph Hessian determinant is not identically zero, its gradient map has full rank generically, so the Gauss map does too. Condition 3 holds over $\mathbb C$ because a connected finite étale cover would remain connected over the dense affine three-space. This gives (6). Otherwise we work directly over $k$. All matrices in the linear span of the coefficients of the affine matrix $\operatorname{Hess} f$ are singular, by homogenizing the determinant identity. There is a nonzero $v_0\in k^3$ with $v_0^t M v_0=0$ for all matrices in this span. In fact if some matrix has rank two, take a kernel vector. The adjugate is a nonzero multiple of $v_0v_0^t$, and differentiation of the determinant along each $M$ gives the assertion. If all ranks are at most one the claim follows from a common kernel, since two symmetric rank-one matrices with independent images have sum of rank two. Therefore the graph is affine on every line parallel to $v_0$ in the base, as $p>3$. This gives at most $2p^2$ cap points on the chart.

In rank two, use coordinates over the algebraic closure with $Q=uv$ and radical coordinates $X=(x,y)$. The restriction $C|_{u=v=0}$ is a binary cubic with two distinct multiple roots, hence zero. Both coefficients of $u,v$ linear in those variables must vanish at the two directions. Thus, with a nonsingular binary quadratic $D(X)$ vanishing on those directions, the equation is
$$
 zuv+(a u+b v)D(X)+u^2 L_1(X)+v^2 L_2(X)+C_0(u,v)=0 ,
$$
where the $uv$ term times a linear form was absorbed in $z$. At least one of $a,b$ is nonzero, or there is a singular plane. Assume $a\ne0$. A shift of $X$ by a vector times $u$ removes $L_1$ and, when $b\ne0$, a shift by a vector times $v$ removes $L_2$. Absorb mixed multiples of $uv$ again. On $v=1$, $u\ne0$, the graph is
$$
 -z=(a+b/u)D(X)+L_2(X)/u+c u^2+d/u ,
 \qquad b\ne0\ \Longrightarrow\ L_2=0. \tag{8}
$$

If $b\ne0$ or $L_2\ne0$, the Gauss map has rank three generically in characteristic zero. Indeed the affine graph Hessian is nonsingular generically. For $b\ne0$ its Schur complement relative to the $X$ block has quadratic term $(f''-2(f')^2/f)D(X)$ with $f=a+b/u$, a nonzero coefficient. For $b=0$ and $L_2\ne0$ its linear term is $2L_2(X)/u^3$. The chart is $\mathbb G_m\times\mathbb A^2$, and in $v=1$ there is a simple divisor of $u$ at a smooth point of $b D(X)+L_2(X)+d=0$. This polynomial is either linear or has nonsingular quadratic part and hence cannot be a repeated linear factor. The same root-cover argument as in Section 8 proves condition 3. This proves (6) in this case.

### The remaining root covers

When $b=L_2=0$, irreducibility forces $d\ne0$. The Hessian still has full rank generically by $2c+2d/u^3\ne0$ as a rational function. We give the promised variant of Section 5. We again conclude that $E$ defines a finite étale cover on $M$, but now use the embedding into the two-step extension once more.

The dense chart of (8) is $\mathbb G_m\times\mathbb A^2$. On its square every nontrivial connected finite étale cover over $\mathbb C$ has a nontrivial subcover of prime degree $l$ obtained by adjoining
$$
 (u_1^i u_2^j)^{1/l},\quad 0\le i,j<l,\quad (i,j)\ne(0,0).
$$
This follows from the fundamental group $\mathbb Z^2$ and the explicit character covers of the two-dimensional torus. If $E\ne K$, restrict to this chart and take such a subcover.

For a generic center $a_0$ with chart coordinates $(u_0,X_0)$ the $u$ coordinate of $r_{a_0}$ at $(u,X)$ is
$$
 \frac{-d(u-u_0)^2}{u u_0\{aD(X-X_0)+c(u-u_0)^2\}} . \tag{9}
$$
Indeed parameterize the secant line by $u$, substitute in (8) and multiply by $u$. The cubic has constant coefficient $d$ and leading coefficient $aD((X-X_0)/(u-u_0))+c$. Take the product of its roots.

The quadratic in braces is squarefree of rank at least two. Each component of its zero locus varies by translation with the center, and is distinct from $u=u_0$ or $u=0$. On a factor where $i$ or $j$ is nonzero, (9) gives the pulled-back monomial an order not divisible by $l$ along such a component. Thus the pullback of the subcover ramifies there. This contradicts its embedding in the constant two-step extension, whose finitely many branch divisors are independent of the third center. Consequently $E=K$ here as well, proving (6).

For clarity on uniformity, the families used with (6) are the noncones with singular locus finite or empty, the forms admitting (7) with $h\ne0$, the forms with the rank-one chart above having nonzero Hessian determinant as a polynomial, and the forms admitting the rank-two presentation leading to (8). Restrict throughout to geometrically integral noncones with singular locus of dimension at most one. These conditions are constructible by the dimension theorem for fibres and Chevalley's theorem, since all changes of coordinates and coefficient identities above have bounded size over the algebraic closure. The other cases required only bounded-degree point counts and line bounds. This completes the proposed proof. $\square$

## Scope and checks

The proof uses classical external results. In particular Section 5 uses Zariski–Nagata purity for the regular variety $M$, Section 6 uses constructibility of geometric integrality and the Lang–Weil estimate, and Section 7 uses Bertini irreducibility, projective biduality and the Lefschetz hyperplane theorem. None of these geometric arguments has been checked in Lean.

The companion [finite checks](check_cubicwalk.py) differentiate the secant operation on smooth diagonal cubics, compare the resulting matrices and determinants with (2) and (3), and verify the paired-operator identities at two small primes. They also check (9) on both rank-two and rank-three quadratics in its denominator. Their role is to test the formulas. They do not certify geometric integrality or the asymptotic bound.

