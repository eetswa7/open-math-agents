# A hyperplane section estimate for four-dimensional caps

Research note for Green 68, 12 December 2026. This is a proposed **informal proof of H2** in reduction R2. The Lean theorem proves the implication from H1 and H2. H1 remains conjectural.

Let $k=\mathbb F_p$. Work projectively in $\mathbb P^4$, with a cap $A$ of $n$ points in the affine chart. Write $u=n/p^2$. In each affine hyperplane $H$ use arbitrary affine coordinates and let $M_H$ be the most points of $A\cap H$ on any one of the following surfaces.

* A nonzero polynomial of degree at most two.
* A projective transform over $k$ of $szw-sx^2-bw^3=0$, with $b\ne0$, restricted to the affine chart.

The claim is that some $H$ has $m=|A\cap H|\ge n/(2p)$ and $M_H^4\ll p m^3$. All constants are absolute. We can take $p>3$ and sufficiently large, since for bounded primes the largest of $p$ parallel sections suffices after increasing the constant.

## Why cubics occur

In dimension three take $(s,x,x^2+b/s)$ with $s$ a nonzero square, $x$ arbitrary and $-b$ a nonsquare. Each fixed-$s$ layer is a parabola. If $s$ varies on a line write $x=as+c$. Three intersections would give $a^2+b/(s_1s_2s_3)=0$ by taking second divided differences. This is impossible. The cap has $p(p-1)/2$ points. Every nonzero quadric contains at most $6p$ of them. Indeed substituting and multiplying by $s^2$ gives a polynomial of degree at most six. It is nonzero since the irreducible equation $sz-sx^2-b$ generates the ideal of the graph over the algebraic closure. Thus the analogue of H1 using only quadrics fails.

## Preliminary counts

A projective plane contains at most $p+2$ cap points by counting lines through one of them. Counting lines through one point in four dimensions gives $u\ll p$. For a uniform projective hyperplane or plane $L$ and a fixed set $D$, the variance of $|D\cap L|$ is at most its mean. Indeed the projective group is doubly transitive on points and $|L|$ is constant, so distinct point indicators have nonpositive covariance. The inclusion probabilities in the two cases are $(p^4-1)/(p^5-1)$ and $(p^3-1)/(p^5-1)$.

We will use the following two bounds on global homogeneous forms $G$ over $k$.

1. If $G$ is quadratic with some hyperplane section containing more than $10p$ cap points, and that section is geometrically irreducible, then $|A\cap V(G)|\ll p^2$. Such a section contains no rational line. Indeed the $p+1$ planes through such a line would each cut out the line plus a residual line. Thus $V(G)$ contains no rational plane, since it would meet the section in at least a line. A quadratic form in five variables over $k$ has a totally isotropic two-dimensional subspace by the finite-field classification of quadratic forms (including the radical). Each of the $p^2+p+1$ planes through its projective line contributes at most two further cap points.

2. For an absolutely irreducible cubic $G$, either $|A\cap V(G)|\ll p^2$ or only $O(p^3)$ rational hyperplanes have a section projectively equivalent to one of the stated cubics.

Here are details for the second bound. If the singular locus contains a rational line, take coordinates with this line given by $v=0$, where $v$ has three coordinates and the other coordinates are $a,c$. Then
$$G=aQ_1(v)+cQ_2(v)+R(v)$$
with homogeneous degrees $2,2,3$. In planes through the line the residual equation is linear. Only $O(p)$ planes lie entirely on the cubic, since their directions in $\mathbb P^2$ annul all three coefficients and at least one coefficient is nonzero. This gives the desired point bound.

Otherwise, the model section has precisely two geometric singular points, the $s$ and $z$ coordinate points, both rational. Its quadratic terms there have ranks three and two respectively. This follows by differentiation. If such a section exists, the reduced geometric singular locus $Y$ of $G$ has dimension at most one, by the dimension theorem for hyperplane intersections. There are $O(p^3)$ rational hyperplanes tangent at a rational smooth point of $V(G)$, since the point determines the hyperplane. Discard them. Both distinguished points now belong to $Y$.

For precision, $Y$ is cut out set-theoretically by five quadrics, so its number of components and sum of degrees are absolutely bounded by Bézout. Discard hyperplanes through any isolated point, intersection of different curve components, or exceptional point where the Hessian rank on a component drops from its generic value. There are only boundedly many such points, using a nonvanishing generic minor and Bézout for the rank assertion. Each costs $O(p^3)$ hyperplanes even if nonrational. Each curve has $O(p)$ rational points by slicing by a pencil of hyperplanes not containing the curve (choose an axis of the pencil not containing the curve and account separately for the possible single member containing it). At each remaining rational point of $Y$ choose a rational tangent direction to $Y$ and discard the $O(p^2)$ hyperplanes containing its tangent line. This costs another $O(p^3)$ hyperplanes. The tangent direction exists over $k$ by linear algebra on the reduced locus and is in the radical of the quadratic term of $G$ by differentiation of the gradient. Consequently restriction to a remaining hyperplane through this point preserves its rank. Also the intersection with the curve is simple there if the curve is smooth. We can discard the singular points of the reduced curves as well, since their number is bounded by the plane genus bound after a generic birational plane projection over the algebraic closure (a singular point remains singular under a finite birational projection onto a plane curve).

The rank-three point now lies on a unique curve component, defined over $k$ by Frobenius invariance. This component cannot be a line. Its intersection with the hyperplane has degree at least two, with a simple point at the rank-three point. Any further geometric intersection must be the other singular point of the section. But both points then have the same generic rank, a contradiction. This proves bound 2.

It follows from these bounds and the variance estimate that for either degree a fixed global form with such a section can induce the chosen type of section with more than $Dp$ cap points on at most $O(p^3)$ hyperplanes, for a sufficiently large fixed $D$. Indeed when the global cap count is $O(p^2)$ the mean is $O(p)$ and Chebyshev gives probability $O(1/p)$.

## Counting compatible pairs

Choose a maximizing form on each hyperplane where $M_H>Dp$. The chosen form is geometrically irreducible. Reducible quadrics over the algebraic closure cover at most two planes' worth of rational cap points, and the cubic is primitive and linear in $z$. Work separately with the hyperplanes chosen for each degree $d=2,3$.

Join two different hyperplanes when the restrictions of their forms to the common plane are proportional and have no rational line factor. They are nonzero by irreducibility. For each vertex only $O(p^3)$ partners can give a rational line factor on its side. Indeed a chosen quadric contains no rational line. The cubic has only two lines even geometrically. In the chart $w=1$ a line either lies in a parabola at constant $s$ or would make $b/s$ polynomial in the varying parameter $s$, both impossible. At $w=0$ there are two lines. Each line lies in $p+1$ planes of the section, and each such plane in $p+1$ ambient hyperplanes.

If two restrictions are nonproportional, there are $O(p^3)$ common neighbors. Apart from the $p+1$ hyperplanes containing their common plane, a common neighbor cuts it in a line where the two restrictions become proportional. This line divides a nonzero member of their pencil, giving at most $d(p+1)$ choices. Each line lies in $p^2+p+1$ hyperplanes. Hence summing over ordered nonadjacent pairs, including repeated vertices, the total number of common neighbors is $O(p^{11})$. Here the exceptional $O(p^7)$ pairs with line factors cost at most $O(p^4)$ each.

We claim there are $O(p^{15/2})$ edges. Otherwise take a sequence with the ratio to this bound tending to infinity. With $O(p^4)$ vertices, the sum of squared degrees is then $\gg p^{11}$ with the ratio tending to infinity. Vertices of degree at most $p^{7/2}$ contribute only $O(p^{11})$. Thus some vertex has a neighborhood of size $r>p^{7/2}$ with $o(r^2)$ ordered nonedges, by the common-neighbor count. In this neighborhood all but $o(r)$ vertices miss $o(r)$ others by Markov's inequality. Greedily select $d+1$ such vertices pairwise joined, avoiding triples containing a common plane. Each previously selected pair excludes only $p+1$ choices for this last reason. There remain $r-o(r)$ common neighbors also avoiding common planes with any selected pair.

Rescale the selected forms to agree on every overlap. Matching the first one suffices, since on triple intersections their restrictions to the common line are nonzero. They extend to one homogeneous ambient form $G$ of degree $d$. Indeed extend the first arbitrarily. At each next hyperplane the discrepancy is divisible by the product of the distinct preceding hyperplane equations restricted there. Extend the quotient and correct by its product with those ambient equations. The resulting $G$ is geometrically irreducible since its restriction is. Each remaining common neighbor likewise agrees after scaling with $G$ on $d+1$ distinct planes, hence identically by degree. This contradicts the $O(p^3)$ bound for a fixed global form and proves the claim.

## Counting incidences

Assume $u\ge1$. For each degree let $S$ be the sum of the chosen intersection sizes over the corresponding vertices. Cauchy–Schwarz over points bounds $S^2$ by $n$ times the sum of the pairwise intersection sizes. The diagonal contributes $O(p^4 n)$ to that sum. Outside edges and pairs with a rational line factor, the two plane curves have no common geometric component. Indeed any common factor gives a common factor over $k$ by taking its Frobenius orbit, and a proper factor of a quadratic or cubic forces a rational linear factor on one side. Bézout therefore bounds ordinary intersections by nine.

For the $O(p^{15/2})$ exceptional ordered pairs use the cap count on the common plane. As all distinct ordered projective hyperplane pairs vary, that plane is uniform. By the variance bound and Cauchy–Schwarz the exceptional contribution is
$$O(p^{15/2}u + p^{31/4}\sqrt u).$$
Thus $S/p^4\ll\sqrt n(1+\sqrt u\,p^{-1/4})\ll p u^{3/4}$ since $u\ll p$. Summing both degrees and restoring discarded hyperplanes yields the same bound for the average of $M_H$.

For a random affine hyperplane the section size has mean $n/p$ and variance at most its mean, by affine double transitivity. If $n/p\ge16$, Chebyshev and Markov give a simultaneous choice of size at least $n/(2p)$ and $M_H\ll p u^{3/4}$ when $u\ge1$. Raising to the fourth power gives the claim. For $u<1$ use the same argument with the size itself in place of $M_H$, obtaining size at most $4p$. If $n/p<16$, the same upper bound up to an absolute factor follows for any section since $n<16p$, and a largest parallel section works. Identifying the chosen section with affine three-space gives the required affine embedding and preserves the cap condition.

The unresolved issue is H1. The section estimate does not show that every three-dimensional cap larger than $p^{1+\varepsilon}$ must concentrate on one of these surfaces.
