# Caps with a common family of conics

**Research note, 12 December 2026.** This informal argument addresses a restricted case of Green's Problem 68. It uses standard estimates for character sums, including Katz's independence theorem for Kloosterman sheaves.

Let $k=\mathbb F_p$ for an odd prime $p$. Fix a nonsingular binary quadratic form $Q$ over $k$, split or nonsplit. Suppose a cap $A\subset k^2\times k^2$ is supported above a set $B\subset k^2$, and that above every $x\in B$ it consists of more than two thirds of the conic
$$
 Q(w-b(x))=R_x
$$
for a fixed affine map $b:k^2\to k^2$ and arbitrary nonzero $R_x$. Then
$$
 |B|\ll p^{19/10},\qquad |A|\ll p^{29/10}.
$$
The constants are absolute. Additional points outside these fibres can always be discarded, in which case the bound applies to the retained part.

## Normalization and an exact third moment

Subtract $b(x)$ and split $B$ into at most two parts according to the square class of $R_x$. Work in one such part of size $n>0$. Write $R_x=s_x^2 R$ with $s_x\ne0$ and $R$ fixed. Use projective homogeneous coordinates with representatives
$$
 (Z_x,w),\qquad Z_x=(x_1,x_2,1)/s_x,\qquad w\in D=\{w:Q(w)=R\}.
$$
Write $M=|D|=p\pm1$. The retained points above $x$ now correspond to more than $2M/3$ members of $D$.

The completed projective set with all of $D$ in each fibre is a cap. A line cannot contain three points of one nonsingular conic, and a line with two points above one base point projects to just that point where defined. For three distinct base points, a collinearity of completed points would give one for the retained points. Indeed the isometry group of $Q$ acts transitively on $D$, so a uniform isometry sends all three to retained points with positive probability. For transitivity, reflection in the difference sends one vector to the other when the difference has nonzero norm. Otherwise use the sum and a sign change since the sum has norm $4R$. In particular $Z=\{Z_x\}$ is an affine cap in $k^3$, by fixing $w$ constant in $D$. Its vectors are nonzero and pairwise nonproportional.

For $\beta\in k^2$, define
$$
 K_\beta(u)=|\{w\in D:\beta\cdot w=u\}|-M/p,\qquad
 S_\beta(L)=\sum_{X\in Z}K_\beta(L\cdot X),\quad L\in k^3.
$$
For nonzero $\beta$, $|K_\beta|\le2$. Except for at most $2(p-1)$ nonzero isotropic directions of the dual form, $K_\beta$ is up to sign
$$
 K(u)=\chi(r-u^2)-\mathbb E_t\chi(r-t^2),\qquad r\ne0, \tag{1}
$$
where $\chi$ denotes the quadratic character, extended by zero. This follows by completing the square in $Q$ on a fibre of the linear functional. In the exceptional split case one has $K_\beta(u)=1/p-{\bf1}_{u=0}$, as seen by using $Q(w)=w_1w_2$.

Let $T$ count the ordered collinear triples of distinct base points. For such a triple the vectors $X_i=Z_{x_i}$ have a linear relation $\sum_i c_i X_i=0$ with each $c_i\ne0$. The cap property implies $\sum_i c_i w_i\ne0$ for every choice of $w_i\in D$. For fixed $w_i$, the probability over independent $L,\beta$ of $L\cdot X_i=\beta\cdot w_i$ for all $i$ is $p^{-3}$. Indeed $\beta$ must annihilate the nonzero vector $\sum_i c_i w_i$ and the two independent equations in $L$ then cost $p^{-2}$. Since the three linear forms in $L$ are pairwise independent, it follows that
$$
 \mathbb E_{\beta,L}\prod_{i=1}^3 K_\beta(L\cdot X_i)=0.
$$
At $\beta=0$ the average in $L$ equals $M^3(p-1)/p^3$. Thus the average over $\beta\ne0$ and $L$ equals $-M^3/(p^3(p+1))$. Independent triples and those with exactly two distinct indices give zero. The $n$ triples with all indices equal cost $O(n)$ since $\beta\ne0$. Consequently
$$
 \mathbb E_{\beta\ne0,L} S_\beta(L)^3
 =-\frac{M^3 T}{p^3(p+1)}+O(n). \tag{2}
$$
The exceptional nonzero $\beta$ together contribute $O(n)$ to this average. In fact, even for a fixed exceptional $\beta$, pairwise independence and $\mathbb E K_\beta^2\le1/p$ give $|\mathbb E_L S_\beta^3|\le n^2/p\ll np$.

## The required fourth moment

Fix a nonexceptional $\beta\ne0$, suppress it and take $K$ as in (1). Assume $p$ sufficiently large. Pairwise independence gives $W=\sum_L S(L)^2=p^3n\mathbb E K^2\asymp p^3n$. Give $L$ weight $\mu(L)=S(L)^2/W$. Then
$$
 \max_L\mu(L)\ll 1/p,\qquad
 \max_{\Pi}\mu(\Pi)\ll p^{-1/2}, \tag{3}
$$
where $\Pi$ runs over linear planes in $k^3$. The first bound follows from $|S|\le2n$ and $n\le p^2$. For the second, restrict the forms $L\mapsto L\cdot X$ to $\Pi$. A zero form comes from the line $\Pi^\perp$, containing at most one $X$. Pairs of independent restrictions have zero correlation. For each $X$ with nonzero restriction there are at most $p+2$ vectors $Y$ with proportional restrictions, since they lie in a plane and $Z$ is a cap. At most four yield the same restriction up to sign, by the cap bound on the two corresponding lines. For all other nonzero proportional restrictions, the correlation is $O(p^{-1/2})$ by the Weil bound for the quadratic character of $(r-u^2)(r-c^2 u^2)$, $c\notin\{0,1,-1\}$. The two quadratic factors have disjoint simple roots. The constant term removed in (1) is $O(1/p)$. These estimates give $\mathbb E_{L\in\Pi} S(L)^2\ll n\sqrt p$ and prove (3).

We claim that
$$
 H(U)=\sum_L\mu(L)K(L\cdot U)
 \quad\text{satisfies}\quad
 \mathbb E_{U\in k^3} H(U)^4\ll p^{-3/2}. \tag{4}
$$
For this we need a correlation bound. Suppose $L_1,L_2,L_3$ are independent, $L_4=\sum b_iL_i$. If some $b_i=0$, the correlation of the four $K(L_i\cdot U)$ is zero. Otherwise it is $O(1/p)$, improving to $O(p^{-3/2})$ when $1,b_1^2,b_2^2,b_3^2$ are pairwise distinct.

Here are details of the input for this bound. With normalized Fourier coefficients $\widehat K(t)=\mathbb E_u K(u)e_p(-tu)$, one has $\widehat K(0)=0$ and, for $t\ne0$,
$$
 \widehat K(t)=\frac{\chi(-1)}p
   \sum_{h\ne0} e_p(rh+t^2/(4h)).
$$
This follows by expanding $\chi$ by its Gauss sum and completing a square. Orthogonality expresses the correlation as $\sum_{t\ne0}\widehat K(t)\prod_i\widehat K(-b_i t)$. The ordinary Weil bound gives $O(1/p)$. For pairwise distinct nonzero $d_j$ we use
$$
 \sum_{t\ne0}\prod_{j=1}^4 \mathrm{Kl}_2(d_j t^2;p)\ll\sqrt p, \tag{5}
$$
where the Kloosterman sum is normalized by $\sqrt p$. To specify the square pullback in (5), the four distinct multiplicative translates of the rank-two Kloosterman sheaf on $\mathbb G_m$ have joint geometric monodromy $\mathrm{SL}_2^4$ by Katz's theorem, as formulated in Fouvry, Kowalski and Michel, [*A study in sums of products*](https://arxiv.org/abs/1405.2293), Example 2.3(1) and Lemma 2.4. The pullback $t\mapsto t^2$ is finite étale there. Its geometric fundamental group has finite-index image, hence the connected joint monodromy remains unchanged. The tensor product of the four standard representations has no invariants or coinvariants. The trace formula and Deligne's weight bound give (5), since the rank and conductor remain bounded under this tame pullback of degree two. Apply this with $d_j$ equal to $r/4$ times the four listed squares to obtain the improved bound.

Sample the four $L_i$ independently from $\mu$. For rank three, the probability of any equality between two squared coefficients in the unique dependence with all coefficients nonzero is $O(p^{-1/2})$. Such an equality puts $L_i\pm L_j$ in the span of the remaining pair. The sum or difference vanishes with probability $O(1/p)$ by the atom bound. Given its nonzero value, the first of the two remaining vectors is on its line with probability $O(p^{-1/2})$, and otherwise the other vector must be in a prescribed linear plane. This proves the desired contribution from rank three.

Rank at most two costs $O(1/p)$ by (3). For rank two first choose indices of an independent pair and put both remaining vectors in their span. For rank one choose a nonzero vector and put all three others on its line. Rank zero costs $O(p^{-4})$. If any nonzero vector among the four occurs exactly once up to sign, the correlation is $O(p^{-1/2})$. In fact, in the product of the nonconstant character factors, the two linear factors of $r-(L_i\cdot U)^2$ over the algebraic closure belonging to this vector each have odd multiplicity. Choose a rational direction nonorthogonal to every nonzero $L_j$ and sum along parallel lines. Apart from $O(p)$ of the $p^2$ lines, distinct geometric factors have distinct roots on the line, by excluding the projections of pairwise intersections. The univariate Weil bound applies, and centering costs $O(1/p)$. If there is no such vector, the four indices are paired up to sign, or one vector occurs three times up to sign and the fourth is zero, or zero occurs at least twice. Each such case costs $O(p^{-2})$ by the atom bound. This proves (4).

## Conclusion

Hölder's inequality and (4) give
$$
 |\mathbb E_L S(L)^3|
 =\frac{W}{p^3}\left|\sum_{X\in Z}H(X)\right|
 \ll n^{7/4}p^{3/8}.
$$
For $n\ge4p$ we have $T\ge n^3/(4p)$ by convexity on each of the $p+1$ parallel classes of lines in $k^2$. Equation (2) now implies
$$
 n^3/p^2\ll n^{7/4}p^{3/8}+n,
$$
hence $n\ll p^{19/10}$. This holds for both square classes separately and proves the claimed bound. $\square$
