# Mixed secants of two translated parabolas

Informal research note, December 2026. This handles simultaneous nonsquare offsets under a near-completeness assumption. It does not assume the rest of the cap is a union of full fibres.

Let $k=\mathbb F_p$, $K=\mathbb F_{p^2}$, $p$ odd, and $C_a=\{(x,x^2+a):x\in K\}$. Write $A\subset K^2$ for a cap over $k$. For different $a,b\in K$ put
$$
 m=|C_a\setminus A|+|C_b\setminus A|,\qquad L=a+k(b-a).
$$
For $p>5$ and $32m<(p-5)^2$, the number $r$ of points $(x,x^2+c)\in A$ with $c\notin L$ satisfies
$$
 r\le \frac{m(p-5)}{(p-5)^2-32m},\qquad |A|\le 2p^2+r. \tag{1}
$$
In particular, for $m\le p^2/100$ and large $p$ this is $2p^2+O(m/p)$. Every point with offset on $L$ is included in that estimate. For each $x$ those offsets lie on a single affine $k$-line, so they cost at most two. In fact there are at most $m$ points with offsets on $L$ other than $a,b$.

For nonsquare $b-a$ the union $C_a\cup C_b$ is a cap, by the single-layer secant formula in [ConicExtension](ConicExtension.md). In that case (1) proves completeness of this cap, and even if fewer than $p-5$ points are deleted, every extension still has offsets on $L$. In contrast, any subset of all layers indexed by $L$ with at most two points per $x$ is a cap when $b-a$ is nonsquare. For distinct first coordinates a collinear triple would require a nonzero square $t(1-t)(u-v)^2$ in $k(b-a)$, impossible. Thus the freedom along $L$ is real.

## 1. Chords through an outside point

Fix $P=(x,x^2+c)$ with $c\notin L$ and put $\beta=b-a$, $\gamma=c-a$. A chord between the two layers through $P$ has parameters
$$
 u=x-td,\quad v=x+(1-t)d,\quad
 d^2=\frac{\gamma-t\beta}{t(1-t)},\qquad t\in k\setminus\{0,1\}.
$$
These equations follow by affine interpolation and are sufficient. Every denominator is a square in $K^*$. With $\chi$ the quadratic character on $k$ and $N$ the norm, the number of solutions is
$$
 p-2-\chi(N\beta)-\chi(N\gamma)-\chi(N(\gamma-\beta))\ge p-5.
$$
Indeed the character of $K$ is $\chi\circ N$, and $N(\gamma-t\beta)$ is a quadratic with distinct conjugate roots. Its complete character sum is minus the character of its leading coefficient, by completing the square and counting differences of squares.

All first endpoints are different. In fact
$$
 (u-x)^2=\frac{t}{1-t}(\gamma-t\beta),
$$
whose coefficient of $\gamma$ in the basis $(\gamma,\beta)$ recovers $t$, then $u$ recovers $d$. The same holds for second endpoints by interchanging the two layers. Each chord therefore requires a distinct missing endpoint. This already excludes $P$ for $m<p-5$.

## 2. A quartic with a recoverable center and offset

For $z\in K$ let $R(z),S(z)$ denote its coordinates in the basis $(\gamma,\beta)$. With $z=(u-x)^2$, every first endpoint satisfies
$$
 S(z)(1+R(z))+R(z)^2=0. \tag{2}
$$
This is a plane quartic in the two coordinates of $u$. It is geometrically irreducible. To see this, the underlying curve in $z$ is parametrized by $R=t/(1-t)$, $S=-t^2/(1-t)$, with $1+R$ never zero. Over the algebraic closure the square map of the quadratic algebra becomes independent squaring in its two split coordinates. The pullbacks adjoin square roots of
$$
 \frac{t}{1-t}(\gamma-t\beta),\qquad
 \frac{t}{1-t}(\gamma^p-t\beta^p)
$$
to the geometric rational function field. The two classes are independent by their distinct simple zeros at $\gamma/\beta$ and its conjugate, neither zero nor one. The generic algebra is therefore a field. The whole affine coordinate ring embeds in it since adjoining the two square roots gives a free module with basis $1,X,Y,XY$ over the original curve ring. This proves the assertion.

Distinct $P$ give distinct quartics for a fixed ordered pair of layers. Each is invariant under reflection about $x$. Two different centers would give invariance by a nonzero translation. On a line in this direction through a curve point, the orbit supplies $p>4$ zeros of a quartic, forcing a line component. Thus the center is unique. Once it is known, the lowest homogeneous term $S((u-x)^2)$ determines $k\gamma$, since squaring is surjective geometrically in split coordinates. More explicitly two defining polynomials for the same curve are proportional, and the coordinate functional $S$ is normalized by $S(\beta)=1$. Hence the proportionality constant is one. Replacing $\gamma$ by $s\gamma$ replaces $R$ by $R/s$ and leaves $S$ fixed. Comparing the $RS$ coefficient gives $s=1$, so $c$ is also determined. The same proof works for second endpoints.

## 3. Counting simultaneous exclusions

For each of the $r$ outside points choose one missing endpoint for each of exactly $p-5$ chords. This gives an $(p-5)$-element subset of the same $m$ holes. Two such subsets intersect in at most $32$ holes by plane Bézout applied to (2) in each layer. For $r>0$, Cauchy–Schwarz on the multiplicities gives
$$
 r^2(p-5)^2\le m\big(r(p-5)+32r(r-1)\big).
$$
Dropping the negative term yields (1). This bounds all off-line offsets together, including the points with both $c-a$ and $c-b$ nonsquare. $\square$

## 4. Scale and limitations

The scale $m/p$ for off-line points is necessary in general. For $\beta$ nonsquare, choose $c$ off $L$ with both differences nonsquare. Such $c$ exist for large $p$ by expanding $(1-\chi_K(c-a))(1-\chi_K(c-b))$ and using the two-root quadratic sum over $K$ (there are $p^2/4+O(p)$ choices after discarding $L$). Take any $r$ points on $C_c$, and delete from $C_a$ all first endpoints of mixed chords through these points. This costs at most $(p+1)r$ deletions. Any forbidden triple using at most two layers is ruled out by the nonsquare differences, and every triple using three layers was broken by deletion. One can take $r$ a sufficiently small constant times $p$.

The proof needs a small fraction of missing points in the two layers. It does not apply just from $p^{2-\eta}$ points in each. At that density the missing endpoint sets can have order $p^2$ and the pairwise Bézout estimate in Section 3 no longer forces a size bound.
