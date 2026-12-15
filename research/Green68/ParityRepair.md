# A parity obstruction at the second term

Informal research draft, 14 December 2026. Conditional only on the arguments spelled out in the companion notes, this gives a further saving for the projective cap problem. The numerical exponents are chosen for slack.

**Claim.** For all sufficiently large primes,
$$
 f_4(p) < p^3/2+p^2-p^{1.001}.
$$
We work in projective four-space throughout. Suppose instead there is a sequence of caps $A$ at least this large. We use the notation and estimates of [SpectralRecovery](SpectralRecovery.md). The proof first constructs many points through which almost every line has even intersection with $A$. It then reconstructs a small set of points whose toggling would force too many planes to have even intersection.

## 1. Points on many secants

In Section 5 of SpectralRecovery we have $x\ge 1-p^{-0.999}$. Thus (7) and the final absorption give $K+P=O(p^{-0.999})$. In particular
$$
 \sum_V(u'-v)^2+\sum_E((u')^2-u'/4-1_C/8)^2=O(p^{2.001}).
$$
Define $B$ to be the projective points outside $A$ with $T/p^3>3/8$, and let $C_B$ be their nonzero representatives. Then
$$
 |B|\sim p^3/2,\qquad
 \sum_V(1_{C_B}-1_C-4v)^2=O(p^{2.001}),\qquad
 \sum_{b\in B} d_b=O(p^{4.001}), \tag{1}
$$
where $d_b$ counts lines through $b$ meeting $A$ in exactly one point.

Indeed $\sum_V v^2\sim p^4/16$ by (1) of SpectralRecovery and Parseval. Thus $|C_B|=O(p^4)$. On $E\setminus C$ the polynomial $v(v-1/4)$ has squared sum $O(p^{2.001})$ by boundedness and the preceding display. As $b$ in the notation of SpectralRecovery (the centering constant) equals $1/4+O(1/p)$, the threshold picks the root $1/4$ above it and zero below it, with distance to that root at most a constant times $|v(v-1/4)|$. On $C$, $v=-1/4+O(1/p)$. The origin contributes $O(p^2)$. This gives the squared error and, comparing second moments, the cardinality. On $C_B$ we have $v\gg1$. Use $v^2\le 2(u')^2+2(v-u')^2$ in the off-cap term of $K$ to get $\sum_{C_B}(a-T/p^3)=O(p^{2.001})$. Since $d_b=n-T$ on representatives, this proves (1).

For nonzero frequencies put $z_0=F/p^3$, $y=\widehat{1_{C_B}}/p^3$ and $q(t)=t+4t^2$. Parseval in (1) gives, **on projective frequencies**,
$$
 \sum |y-q(z_0)|^2=O(p^{0.001}). \tag{2}
$$
Indeed the scaling is $Q/(p^6(p-1))$. Also $\sum z_0^2=O(p^2)$, $z_0=O(1)$. On the heavy set $H$, $q(z_0)>0$ for large $p$ since $n\ge p^3/2$. On its complement $\sum |z_0|^3=O(p)$ by SpectralRecovery (1). It follows that

* $\sum |y|^3=O(p^2)$, since the error has cubed sum at most its squared sum to power $3/2$.
* For any fixed $c>0$, at most $O_c(p)$ hyperplanes have $y<-c$.
* Every hyperplane has $O(p^{2.001})$ points of $B$, by the individual error bound and $y=(p|B\cap H_y|-|B|)/p^3$ where $H_y$ denotes the corresponding hyperplane.

By Fourier orthogonality the number of ordered distinct collinear triples of $B$ is $O(p^6)$. Indeed the zero frequency contributes $O(p^{12})$ to the unnormalized cubic sum, as do all remaining vector frequencies together. Divide by $Q$ and by $p-1$ for the scalings of each triple.

## 2. Few lines with many points of B

Let $\Sigma$ be the projective frequencies represented by $H$. We have $|\Sigma|=O(p^2)$, and every dual hyperplane contains $O(p)$ of them. For the latter, the ray formula gives
$$
 p\sum_{[h]\in\Sigma,\ h\cdot x=0} d(h)^2=p^8u(x)+G/(p-1)
$$
at $x\ne0$, and $u=O(1)$, $d>n/2$ on $H$. Also $\Sigma$ has only $O(p^3)$ ordered distinct collinear triples. The independent-pair sum (6) in SpectralRecovery is $O(p^{22})$ by subtracting $N^2W'$ from the upper bound (1) in SecantSpectrum with $w'$ and using the expansions of Section 5 in SpectralRecovery. Each such triple contributes $\gg p^{19}$, from $p-1$ vector scalings and three squared factors of order $p^6$.

We claim there are $O_c(p^{2.4})$ dual planes containing at least $c p^{0.94}$ points of $\Sigma$. Lines with at least $c p^{0.94}/2$ points lie in at most $O_c(p^{3-2.82}p^2)$ planes in total by the triple bound. Each remaining qualifying plane gives $\gg_c p^{2.82}$ ordered noncollinear triples. Those triples with the first and second or first and third point on a line of occupancy greater than $p^{0.1}$ number $O(p^{3-0.1}p^2)$ globally.

Fix a first point and project the others into projective three-space from it. For the remaining triples retain only directions of multiplicity at most $p^{0.1}$. To use a rich-line estimate, we must check that sufficiently many directions of the whole plane survive. If more than half the other points in that plane are discarded, charge all triples with that first point to the previously counted bad triples there, at bounded cost. Indeed each discarded second point still permits at least a constant times the plane occupancy many noncollinear third points. Otherwise the projected line contains $\gg_c p^{0.84}$ retained directions.

In the projected set of $O(p^2)$ directions each plane has $O(p)$ points. Only $O_c(p^3)$ ordered pairs lie on lines containing $\gg_c p^{0.84}$ directions. To see this, repeatedly interpolate a nonzero homogeneous polynomial of least degree on the remaining directions, of degree $O(p^{2/3})<p$. Some partial derivative is nonzero and does not vanish everywhere on the set. Delete a smooth point and charge its pairs on lines still containing at least half the threshold. These lines are contained in the hypersurface by degree and hence in the tangent plane, costing $O(p)$ per deletion. Every qualifying line has a fixed fraction of its pairs charged. Restoring multiplicities costs at most $p^{0.2}$ and summing over first points gives $O_c(p^{5.2})$ triples. Dividing by $p^{2.82}$ proves the claim.

We now transfer the claim to lines of $B$. On projective points,
$$
 \sum |4u-(1_B-1_A)|^2=O(p^2)
$$
by (1) and the first approximation in Section 2 of SpectralRecovery. For a line with at least $p^{0.94}$ points of $B$, unless its sum of $u$ is $\gg p^{0.94}$ it must contain $\gg p^{0.94}$ points with absolute error at least $p^{-0.06}/10$, since the error is uniformly bounded and there are at most two points of $A$. There are $O(p^{2.12})$ such error points, so by counting pairs only $O(p^{4.24-1.88})$ such lines. On every other qualifying line $\ell$,
$$
 p^8\sum_{x\in\ell}u(x)=p^2\sum_{[h]\in\Sigma\cap\ell^\perp} d(h)^2-G/(p-1).
$$
Thus its dual plane contains $\gg p^{0.94}$ points of $\Sigma$. We conclude that
$$
 \#\{\ell:|B\cap\ell|\ge p^{0.94}\}=O(p^{2.4}). \tag{3}
$$
Consequently every collection of $O(p^{1.003})$ planes covers at most $O(p^{2.983})$ points of $B$. Indeed each plane containing more than $p^{1.98}$ points of $B$ contains $\gg p^{1.98}$ lines counted in (3), by summing line occupancies in the plane. There are only $O(p^{0.42})$ such planes, since two share at most one line (apply the union bound with pair subtractions first to any $\lfloor p\rfloor$ of them). All the others in the collection cost $O(p^{2.983})$ in total.

## 3. Planes with few points of B

We show that only $o(p^5)$ projective planes have fewer than $p/4$ points of $B$. In the exact fourth moment identity of [TorusOrbits, Section 2](TorusOrbits.md) take the set to be $B$, without assuming bounded line intersections. We have $T_3=O(p^6)$ as above and $T_4=O(p^{6.94})$ by (3), splitting at $p^{0.94}$ and using $T_3$ on the lighter lines. For clarity, the identity uses a uniform pair of independent random covectors (allowing linear dependence), the $p+1$ linear combinations indexed by projective scalar pairs, and $Y_s$ the unnormalized transform of $1_{C_B}$ at the corresponding combination divided by $p^2$. With $D=\sum Y_s$ it gives
$$
 \mathbb E D^4-\sum_s\mathbb E Y_s^4=O(p^{2.94}).
$$
Here the factor multiplying $3|B|^2+6((p-2)|B|+T_3)+(p-2)(p-3)|B|+T_4$ is $p(p+1)(p-1)^2/p^8$.

Put $Z=(\sum_s Y_s^3)^{1/3}$ with real cube root. The variables are pairwise independent and centered with bounded second moments. Thus $\mathbb E DZ^3=\sum\mathbb E Y_s^4$, and $\mathbb E Z^4\le\mathbb E(\sum Y_s^2)^2\le\sum\mathbb E Y_s^4+O(p^2)$. By $|D-Z|^4\le3(D^4+3Z^4-4DZ^3)$ we get $\mathbb E|D-Z|^4=O(p^{2.94})$. Removing the largest negative magnitude from the negative terms gives
$$
 ((-Z)_+-\max_s(-Y_s)_+)_{+}^4\le 2\sum_{s\ne t}Y_s^2Y_t^2.
$$
This follows by bounding the remaining cube norm by the square norm and pairing each remaining fourth power with the largest squared magnitude among the negative terms. The expectation is $O(p^2)$. Conditional on linear independence we get a uniform projective plane, $D=|B\cap\pi|-|B|/p^2$, and $Y_s=p y_s$ for the corresponding projective frequencies. A union bound and (2) with its consequences show the chance of any $Y_s<-p/20$ is $O(p^{-2})$. Markov's inequality for the two residuals now proves the assertion.

Let $B_*$ consist of $b\in B$ with $d_b\le p^{1.003}$. By (1) only $O(p^{2.998})$ points were removed. A random plane meets the removed set in mean $O(p^{0.998})$ and variance at most the mean by double transitivity. Thus only $o(p^5)$ planes contain fewer than $p/8$ points of $B_*$.

## 4. Reconstructing a small correction

Call a line through $b\in B_*$ active if it has one point of $A$. Denote its family by $D_b$, with $|D_b|\le p^{1.003}$. Count incidences $(b,L)$ for $L\in D_b$ with total $M=O(p^{4.001})$. A plane through $b$ contains an odd number of points of $A$ exactly when it contains an odd number of members of $D_b$, since $b\notin A$.

For each incidence $(b,L)$, all but $p^{1.003}$ planes on $L$ are odd, since every other member of $D_b$ spans just one such plane together with $L$. Thus for a uniform center $b_i\in B_*$ outside an exceptional set of probability $O(p^{-0.017})$, $b_i\notin L$ and the span of $b_i,L$ is odd, by the plane covering estimate after (3). In this case at least one line $L_i\in D_{b_i}$ meets $L$. Choose one deterministically from $b_i,L$ alone.

Choose three independent uniform centers. We may discard $o(p^4)$ incidences in expectation to ensure all three choices succeed. We may further require, for each ordered pair $i\ne j$, that $b_j$ is off $L_i$ and that the plane spanned by $b_j,L_i$ contains no other member of $D_{b_i}$. Indeed condition on $b_i$ for the fixed incidence and apply the same plane covering estimate to the planes spanned by $L_i$ and other lines of that family. In both discards the expected cost is $O(p^{4.001-0.017})$.

For each pair of centers record the intersection points of those meeting lines from their two families which satisfy the last requirements in both directions. This gives at most $p^{1.003}$ points per pair. In fact each allowed $L_i$ has at most one partner, since a partner lies in the plane spanned by $b_j,L_i$. Write $S$ for the union of the three lists.

If two chosen lines meet, then either $L$ contains their intersection or $L$ is in their plane. The latter case costs $o(p^4)$ incidences even counting all lines in all these planes. Indeed any collection of $O(p^{3.01})$ lines carries at most $O(p^{3.4}+p^{3.95})$ incidences, by (3), and each plane gives $O(p^2)$ lines.

If the chosen lines are pairwise skew, the first two span a hyperplane. Unless the third lies in that hyperplane, its intersection point there determines at most one transversal to all three. This follows by writing the underlying four-space as the direct sum of the two vector two-spaces. Neither component of the intersection point vanishes by skewness. There are at most $p^{3.009}$ triples. For the exceptional case the number of pairs from the first two families whose span contains the third center has expectation $O(p^{2.006}p^{-0.999})$ by the hyperplane bound on $B$. With positive probability there are at most $O(p^{1.007})$ such pairs, simultaneously with the two earlier discards costing $o(p^4)$ by Markov. Each pair allows $p^{1.003}$ third lines and at most $p+1$ transversals per triple, by the same direct-sum argument at every point of the third line. This gives $O(p^{3.01})$ lines, costing $o(p^4)$ incidences. We have therefore found a fixed $S$ of size $O(p^{1.003})$ meeting all but $o(p^4)$ incidences.

Keep only points $z\in S$ on lines carrying altogether at least $p^{2.99}$ incidences through $z$, and call the result $S'$. The extra loss is $O(p^{3.993})$. For each retained $z$ we claim that for all but $O(p^{2.983})$ centers $y\in B_*$, $zy$ is active. To see this, consider the list of incidences $(b,L)$ with $z\in L$. Apart from $b=z$, costing at most $p^{1.003}$, there is at most one per $b$. Each incidence fails to give an odd plane spanned by $L,y$ for at most $O(p^{2.983})$ centers, including those on $L$. Thus for all but $O(p^{2.983})$ centers at least half the list succeeds. If $zy$ were inactive for such a $y\ne z$, every successful plane would contain some other active line through $y$, hence equal the span of that line and $z$. These $O(p^{1.003})$ planes cannot cover the required number of distinct $b$ by Section 2. This proves the claim.

Toggle $S'$ in $A$, writing $U=A\triangle S'$. For centers $y\in B_*\setminus S'$ count lines through them meeting $U$ oddly. The total over those centers is $o(p^4)$. Indeed the missed active incidences cost $o(p^4)$, spurious incidences cost $O(p^{1.003+2.983})$ by the claim, and lines with multiple toggles cost $O(p|S'|^2)$ by pairing their toggles and choosing a center on the line. Every odd plane through such a center must contain such an odd line. Each line lies in $p^2+p+1$ planes. Section 3 still holds with $p/9$ in place of $p/8$ after removing $S'$ by the same variance argument. It follows that **only $o(p^5)$ planes meet $U$ oddly**.

## 5. Contradiction

Almost every hyperplane contains $(1/2+o(1))p^2$ cap points by the variance bound. Inside such a hyperplane the number of lines meeting $A$ once is $m(p^2+p+1)-m(m-1)$ with $m$ its cap count. The number meeting twice is $\binom m2$. Both counts are $\gg p^4$. Toggling $S'$ affects at most $O(p^{3.003})$ lines there, so each parity still occurs on $\gg p^4$ lines.

For each line in that hyperplane, sum the $U$ counts over the $p+1$ planes in the hyperplane through the line. This gives the hyperplane count plus $p$ times the line count. Since $p$ is odd, every line of parity opposite to the hyperplane lies in at least one odd plane. A plane has $p^2+p+1$ lines, so each such hyperplane has $\gg p^2$ odd planes. Summing over hyperplanes and dividing by $p+1$ yields $\gg p^5$ odd planes, a contradiction. $\square$

The argument uses near equality at the second term. At a fixed density below one half the sparse families of active lines required in Section 4 do not follow from the present estimates.
