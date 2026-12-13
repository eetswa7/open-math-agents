# What near equality at one half would require

This informal consequence of [the weighted secant inequality](SecantSpectrum.md) gives a further planar obstruction. It uses no classification of planar arcs.

Suppose along a sequence of primes $p\to\infty$ there are projective caps $A$ in dimension four with $|A|=(1/2+o(1))p^3$. Then there are disjoint sets $A,B$ of sizes $(1/2+o(1))p^3$ each, with the following properties.

* Almost every secant of $A$ contains exactly one point of $B$.
* Almost every pair in $A\times B$ lies on a line with exactly two points of $A$ and one of $B$.
* The number of ordered collinear triples of distinct points of $B$ is at least $(1/4+o(1))p^6$.

The first two conclusions also hold on typical projective plane sections with sizes $(1/2+o(1))p$ and with the first two exceptional pair counts $o(p^2)$. For the third conclusion on sections we assert only an average lower bound of $(1/4+o(1))p^2$.

## 1. Equality in the spectral estimate

Use $Q,N,C,F,T,d$ as in SecantSpectrum, and write $D_3=\sum d^3$. In Section 2 of that note every inequality giving the leading coefficient is asymptotically tight at $n\sim p^3/2$. Explicitly $D_3\ge N^3-QN(p-2)\sim p^{12}/8$, while (3) with $w=d^2$, after division by $D_3$, gives
$$
 \frac{n-p+2}{N}D_3\le (Qn-N^2)n+O(p^{10}).
$$
Thus $D_3\sim p^{12}/8$ and $\sum d^4\sim nD_3\sim p^{15}/16$, since any fixed fractional loss in $\sum d^4\le nD_3$ contradicts the same inequality. The nonzero positive Fourier coefficients have cubes summing to $o(p^{12})$ by the exact cubic identity. They are $O(p^3)$, since a projective hyperplane contains $O(p^2)$ cap points by its line pencil. Their fourth powers therefore sum to $o(p^{15})$.

Put $t(x)=T(x)/p^3$, $a=n/p^3$ and $b=N^2/(Qp^3)\to1/4$. Parseval gives
$$
 \sum_x(t(x)-b)^2=\frac{\sum_{h\ne0}F(h)^4}{Qp^6}\sim p^4/16.
$$
On $C$ the contribution is asymptotic to $p^4/32$ and at zero it is $O(p^2)$. Moreover $g=\widehat{d^2}$ satisfies
$$
 \sum_x|g(x)/(Qp^3)-(t(x)-b)|^2=o(p^4)
$$
by the positive fourth power estimate. The gap in (1) of SecantSpectrum is $o(p^{23})$ since its upper bound and the lower bound (2) both have leading term $p^{23}/64$. In particular
$$
 \sum_{x\notin C\cup\{0\}}(a-t(x))(t(x)-b)^2=o(p^4).
$$
Indeed this follows first with $g/(Qp^3)$ in place of $t-b$, from the discarded nonnegative off-cap terms, then by the squared norm approximation and $0\le t\le a$ there.

Let $B$ consist of the projective points outside $A$ with $t>3/8$, and $C_B$ of their nonzero representatives. The last display shows that off both cones and zero the squared deviations sum to $o(p^4)$. On $C_B$ the factor $(t-b)^2$ is bounded below, so $\sum_{C_B}(a-t)=o(p^4)$. Since $|C_B|=O(p^4)$ by the variance bound, the remaining variance $\sim p^4/32$ implies $|C_B|\sim p^4/2$. In particular
$$
 \sum_x|1_{C_B}(x)-1_C(x)-4(t(x)-b)|^2=o(p^4). \tag{1}
$$

## 2. Counting the mixed triples

For $h\ne0$ put $z=F(h)/p^3$, $y=\widehat{1_{C_B}}(h)/p^3$. By (1),
$$
 \sum_{h\ne0}|y-z-4z^2|^2=o(p^3),\qquad
 \sum_{h\ne0}(y^2+z^2)=O(p^3).
$$
Here $z=O(1)$ and $y\ge-|B|/p^3$, but no upper bound of order one on $y$ is presumed. Write $q(z)=z+4z^2$. Cauchy–Schwarz gives
$$
 \sum z y^2=\sum z q(z)^2+o(p^3),\qquad
 \sum y^3\ge\sum q(z)^3-o(p^3)
$$
over the nonzero frequencies. For the inequality it suffices to bound the loss where $y<q(z)$, on which both are bounded and the difference of cubes is at most a constant times $|y-q(z)|(|y|+|q(z)|)$.

In sums of any fixed polynomial divisible by $z^3$, one may replace the factor multiplying $z^3$ by its value at $-1/2$, with error $o(p^3)$. Indeed the positive cubes are negligible and $\sum d^3(n-d)=o(p^{15})$. As $q(-1/2)=1/2$ and $\sum_{h\ne0} z^3\sim-p^3/8$, we obtain
$$
 \sum_{h\ne0}z y^2=-p^3/8+o(p^3),\qquad
 \sum_{h\ne0} y^3\ge p^3/8-o(p^3).
$$
At zero the analogous terms are each $p^3/8+o(p^3)$. Orthogonality converts the first full sum to an ordered vector triple count by multiplying by $p^9/Q$. Each ordered collinear triple on distinct rays corresponds to exactly $p-1$ triples of nonzero vectors summing to zero. The repeated-ray terms for three points of $B$ cost $O(|B|p^2)$ vector triples. Thus the number of ordered $ABB$ triples is $o(p^6)$, and the number of ordered distinct $BBB$ triples is at least $(1/4-o(1))p^6$.

For $P\in B$, $T(x)$ on a representative equals twice the number of secants through $P$. Therefore almost every $AB$ pair extends to a second $A$ by the estimate on $\sum_{C_B}(a-t)$. The $ABB$ bound excludes all but $o(p^6)$ pairs from lines containing a second $B$. The resulting good lines account for $(1/8+o(1))p^6$ secants, asymptotically all of them.

Finally a uniform projective plane contains any fixed line with probability $(1+o(1))p^{-4}$ by counting ordered pairs. This transfers the triple estimates in expectation and the exceptional pair bounds in probability by Markov. Section sizes have variance at most their mean by double transitivity.

This planar configuration asks for an arc with about half as many points as the field size and an almost equally large set meeting almost every secant exactly once. The required statements are approximate. An obstruction only to perfect incidence would not suffice.

## 3. Why the uncoupled planar problem has examples

In fact take $P(t)=[t:t^2:t^3-1]$ for $t\in\mathbb F_p^*$. Distinct parameters yield distinct points. A line through three such points gives a cubic with leading and constant coefficients opposite, so the product of the three parameters is one. Conversely a monic cubic with those roots and constant $-1$ gives a line. Take $A$ from nonsquares and $B$ from squares. Every secant of $A$ has exactly one point of $B$, no $ABB$ triple exists, and all but $O(p)$ mixed pairs have a second $A$ on their line. The exceptions satisfy $t^2s=1$ for the nonsquare $t$ and square $s$. Likewise the number of ordered distinct $BBB$ triples is $p^2/4+O(p)$.

Thus one needs more than the incidence conclusions by themselves. A concrete possible next step is a planar inverse theorem forcing a positive fraction of such an arc onto a cubic. Combined with the informal [plane section estimate](PlaneSections.md) and [cubic estimate](CubicHypersurfaces.md), this would contradict near equality, since typical sections there have $o(p)$ points on every cubic. It would still leave the exponent question.
