# What remains to prove in R2.H2

[Green68Section.lean](Green68Section.lean) is a standalone partial formalization of [Sections](Sections.md). It copies the cap definition and spells out the H2 conclusion. The local Lean check used the versions in the README. See [the audit](SectionAudit.txt). No full upstream check or proof submission is claimed.

## Checked results

Write $n=|A|$. Use only the $p^4$ graph hyperplanes $H_i$ with equations $x_0=b+a\cdot(x_1,x_2,x_3)$.

* `small_section` proves the required conclusion with $K=8$ if $n\le 2p^2$ or $n\le8p$, even without the global polynomial sparsity assumption.
* `cap_size` gives $n\le2p^3$ by counting parallel lines.
* `sparse_rich` shows that when $n\ge p^2$, for each fixed nonzero global polynomial of degree at most three, at most $p^3$ graph hyperplanes have at least $2\sqrt n$ cap points on that polynomial, assuming global sparsity.
* `variance` gives, for every set $E$ of ordered pairs and $X_{ij}=|A\cap H_i\cap H_j|$,
  $$\sum_{(i,j)\in E}(p^2X_{ij}-n)_+^2\le p^{10}n.$$
  This includes the diagonal. For distinct points at most $p^2$ slopes give equal levels. Count the four incidences between two points and two hyperplanes in either order to obtain $\sum X_{ij}^2\le np^6+n^2p^4$. The exact first moment cancels the second term when centering.
* `h2_of_pairs` gives all of H2 from the following single **unproved** input for some integer $c\ge1$. Its resulting constant is $2048c^2(6c^2+8c)$. It retains the fourth power in the merged statement.

## The missing estimate

For each globally sparse cap in the remaining range, let $M_i$ majorize the maximum number of section points on a nonzero polynomial of degree at most three in the section coordinates. Find such majorants and an ordered pair set $E$ with
$$|E|^2\le cp^{15},\qquad (1+\sum_i M_i)^2\le cn(cp^8+\sum_E X_{ij}).$$
The outer constant absorbs factors from splitting into degrees and choosing irreducible factors. The Lean proof uses the centered bound on this set, so there is no need to force more than $p^{15/2}$ pairs by uncentered Cauchy–Schwarz.

Here is how the informal argument would supply the input. Discard maxima at most $6\sqrt n$. For each remaining section take a factor carrying at least one third of its maximum. Work separately in degrees two and three. If at most $O(p^{15/2})$ ordered pairs per degree are exceptional and all ordinary intersections have at most nine selected points, Cauchy–Schwarz over cap points bounds each degree's squared incidence total by $n(9p^8+\sum_E X_{ij})$. Include the diagonal and take the union of both exceptional sets. The discarded contribution is at most $6p^4\sqrt n$. Squaring the sum with constant factors gives the stated estimate.

## Further geometric work, informal only

The main gap is bounding compatible pairs. The argument in Sections needs restrictions in projective coordinates, a bound on rational lines, a dense neighborhood selection argument and gluing proportional restrictions on three or four hyperplanes. The checked fixed-polynomial estimate applies only after constructing one nonzero ambient polynomial. It cannot be applied separately to a different extension for every section.

Two simplifications may help a future formalization.

1. For an irreducible degree two or three surface in projective three-space, two distinct rational lines on which all partial derivatives vanish identically cannot meet. In their span each line equation would divide the restricted form twice, by expanding in a coordinate normal to that line. The product has degree four, forcing the whole plane into the surface. Thus these lines are disjoint, and the elementary $O(p^2)$ surface point bound already gives $O(p)$ of them. This avoids a singular-locus degree theorem.
2. For coprime homogeneous ternary forms of the same degree $d=2,3$, ten distinct common rational projective points would give a surjective evaluation map on degree-nine forms. To isolate a point multiply nine linear forms, each vanishing at one other point but missing the chosen point. Fix representatives for evaluation. Multiples of the two equations lie in the kernel and their intersection consists of multiples of the product by coprimality. With $N_j=\binom{j+2}{2}$, the evaluation rank is at most $N_9-2N_{9-d}+N_{9-2d}=d^2\le9$, a contradiction. This only requires a bound for distinct rational points.
