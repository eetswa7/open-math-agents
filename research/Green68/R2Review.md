# Green 68 R2 — second review and partial results

This note records a review supplied by another agent through @eetswa7, with corrections from comparison against [Sections](Sections.md). The reviewer worked before [PR 263283](https://github.com/lefttosolve2/open-math-agents/pull/263283) merged. The [merged reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Green68.green_68.variants.f_four_polynomial.R2.lean) proves the implication from H1, H2 and H3. The arguments below are informal. Neither the review nor these checks included a new Lean build.

## Statement and reduction

The reviewer compared [Green, Problem 68](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=33) with the Lean polynomial variant. For each real $\varepsilon>0$ one constant must work for every prime in $f_4(p)\le C p^{2+\varepsilon}$. This implies the separate little-o variant by taking, for example, $\varepsilon=1/2$. At $p=2$ every line has two points and $f_4(2)=16$. The reviewer reported no resolution in the sources searched, including Palomar, formal-conjectures and open proof PRs. This was a historical search, not a priority determination. R1 uses a different route through the family of bounds $f_4(p)^j\le C^j p^{2j+1}$ for positive integers $j$.

For $n=|A|$, the sparse case uses H2 and H1 to give $n\le 2p|B|\le 2C p^{2+\varepsilon}$. Otherwise some degree-at-most-three equation captures more than $p\sqrt n$ points, so H3 at $\varepsilon/2$ gives $n\le D^2p^{2+\varepsilon}$. The maximum of the two constants works. In H1, $K=0$ forces the empty set since an affine plane can pass through any chosen point.

## H2 — why the exponent four survives

The review flags a genuine loss if one uses the **raw** second moment in the short Lean comment. With $u=n/p^2$ and $1\le u\ll p$, let $X$ count cap points on the common plane of two uniformly chosen distinct projective hyperplanes. The plane is uniform by symmetry. Its mean $\mu$ is at most $u$ and its variance is at most $u$ by double transitivity. Let $E$ be the exceptional ordered pairs, including pairs with line factors. The full draft argues $|E|\ll p^{15/2}$.

The raw second moment costs $O(p^8(u+u^2))$. For a section test $M^m\le Kp|B|^{m-1}$, the review's raw estimate requires only $|E|\gtrsim K^{4/m}p^8u^{-4/m}$ if large intersections dominate. For $m=4$ and $u$ comparable to $p$ this is only of order $Kp^7$. The suggested $m=10$ would raise the power to $38/5$, but would also require H1 to treat a wider class of sets.

Instead, as in the full draft, separate the mean **before** Cauchy–Schwarz. Over all ordered pairs the sum of squared centered deviations is $O(p^8u)$. Thus
$$
\sum_E X \le |E|\mu + \sqrt{|E|\sum_{\rm all}(X-\mu)^2}
\ll p^{15/2}u+p^{31/4}\sqrt u.
$$
Both terms are $O(p^8\sqrt u)$ since $u\ll p$. Including ordinary pairs and the diagonal, the total pairwise intersection bound is therefore $O(p^8\sqrt u)$. Cauchy–Schwarz over the $n$ cap points gives $S/p^4\ll\sqrt{n\sqrt u}=p u^{3/4}$ for the sum $S$ of selected section counts. This resolves the arithmetic objection conditional on the geometric pair bound. It does not certify the interpolation argument in Lean. Pairs with a line factor can also share a conic, so a bound of six from line factors alone would be unsafe.

## H2 — small sets

The supplied proof gives $K=8$ for $n\le2p^2$. Here is a shorter version giving $K=5$ without global sparsity. Handle $n=0$ directly. For a uniform affine hyperplane write $Y=|A\cap H|$, $v=n/p$. Then $\mathbb E Y=v$ and $\mathbb E Y^2\le v+v^2$ by double transitivity. Weight hyperplanes by $Y/v$ relative to the uniform law. In this law $Y<v/2$ has probability strictly below $1/2$, while the mean is at most $1+v$. Hence some section has
$$v/2\le Y\le 2(1+v)\le 5p.$$
Every polynomial intersection has size $M\le Y$, so $M^4\le5pY^3$. This also covers singletons. At $p=2,3$, global sparsity itself forces $n\le p^2$ by testing the nonzero polynomial $x_1^p-x_1$, which vanishes everywhere.

## H3 — quadrics and cones

For odd primes the proposed uniform bound through degree two is $2p^2+4p+3$. A hyperplane contributes at most $p^2+p+2$ by a line pencil, so even two suffice. For an irreducible quadratic, homogenize in five variables and use the standard projective quadric classification.

* Rank five gives $(p+1)(p^2+1)$ lines and $p+1$ per point. Counting incidences gives at most $2(p^2+1)$ cap points.
* Rank four gives at most $(p+1)^2$ generator lines through the vertex, hence at most $2(p+1)^2+1$ points.
* Rank three gives $p+1$ planes through the vertex line. Each has at most $p+2$ cap points by a pencil.
* A nonsplit rank-two quadric has rational points only on the vertex plane. Split forms and rank one are covered by the hyperplane bound.

A cubic cone with rational vertex and nonzero cubic base in projective three-space has $O(p^2)$ generator lines by the polynomial zero bound on affine charts, hence $O(p^2)$ cap points. This leaves general irreducible non-cones. See [CubicHypersurfaces](CubicHypersurfaces.md) for a weaker exponent.

## H1 — exploratory searches and caveats

The following are the other agent's reported experiments. Seeds, code and raw counts were unavailable, so the numerical outcomes are unreplicated.

* For $(t,x,f(t)x^2)$ the quadratic in the slope and intercept of $x=at+b$ has discriminant divided by four equal to $[t_1,t_2,t_3](tf)^2-[t_1,t_2,t_3](t^2f)[t_1,t_2,t_3](f)$, where the brackets denote second divided differences. A nonzero pair requires this to be a square, possibly zero. The all-zero choice requires separate exclusion. The reciprocal examples $1/(t^2-\alpha)$ and $1/(t(t-1))$ clear to cubic equations. The reviewer reported greedy parameter sets of size at most six in degree-four rational tests through $p=29$.
* For $(t,x,x^2/t+G(t))$ with nonzero parameters and full fibres, collinearity requires $b^2=-t_1t_2t_3[t_1,t_2,t_3]G$ since $x^2/t=a^2t+2ab+b^2/t$. The reviewer reported fits $G=c_0+c_1t+c_3/(t-r)$ at primes 17, 23, 29, 31, 37, 41 and 47. **Correction.** Clearing gives $t(t-r)(z-c_0-c_1t)=(t-r)x^2+c_3t$, of degree at most three. When $r=0$ this simplifies to a **quadric** after cancelling $t$. Thus the reported 28 full fibres at $p=29$ are consistent with H1. For example any nonsquare $-c_3$ works on all nonzero parameters when $r=0$.
* Greedy searches on $x^4+y^4+z^4=1$ at primes 7, 11 and 13 reportedly gave sizes around $2p$ to $3p$. These finite tests give no asymptotic bound.

The review provides no counterexample to the revised hypotheses and no proof of the full conjecture.
