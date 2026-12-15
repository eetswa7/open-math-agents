# A power saving across arbitrary translated parabolas

Research draft, 14 December 2026. This is an informal partial result on Green 68. It uses weighted moments of incidences in four-space. No restriction on the quadratic characters of the differences of the offsets is needed.

## 1. Statement

Let $k=\mathbb F_p$ for an odd prime $p$, let $K=\mathbb F_{p^2}$, and take any cap $A\subset K^2$ over $k$. The layers are
$$
 C_b=\{(x,x^2+b):x\in K\},\qquad b\in K .
$$
Let $r$ be the number of layers meeting $A$. The bound proposed here is
$$
 \boxed{\quad |A|\ll p^3 (r/p^{7/6})^{6/19}.\quad} \tag{1}
$$
For example, every cap supported on at most $p$ layers has size $O(p^{3-1/19})$, with arbitrary subsets on the layers. More generally this applies to the contribution from **any** $r$ layers of an arbitrary cap. In particular it applies to a collection of offsets nonsquare relative to one or several given offsets.

For the contribution $m$ of all layers containing at least $p^2/L$ cap points, substitute $r\le mL/p^2$ in (1) for the cap consisting of those layers. This gives
$$
 m\ll p^{3-1/13}L^{6/13}. \tag{2}
$$
This saves a power when $L\le p^{1/6-\epsilon}$ for fixed $\epsilon>0$. For two almost full layers the sharper [mixed secant bound](MixedSecants.md) also controls all remaining layers. Here we make no assumption of near completeness. The argument does not yet save a power when the cap is spread over all $p^2$ layers.

## 2. Smoothing along the layers

Write $n=|A|=\delta p^3$. A line pencil gives $\delta=O(1)$. Assume $n\ge C p^2$ for a sufficiently large absolute constant $C$, since otherwise (1) is immediate for nonempty $A$. Define
$$
 U(x,y)=u(y-x^2), \qquad u(b)=|A\cap C_b|/p^2 .
$$
The function $U$ is the average of $1_A$ under the affine transformations
$$
 (x,y)\longmapsto(x+a,y+2ax+a^2),\qquad a\in K .
$$
It has total mass $n$, values in $[0,1]$, and mass at most two on every line. Extend it by zero to projective four-space. We write $U(S)$ for the sum over any set $S$. The function $u$ has mass $\delta p$ and mass at most two on each affine line of $K$, by considering $x=0$.

Write $\bar z=z^p$ and $\operatorname{Tr}(z)=z+\bar z$. An affine hyperplane has equation
$$
 H:\quad \operatorname{Tr}(\eta y+\xi x)=c,
 \quad (\eta,\xi)\ne(0,0),\ c\in k .
$$
For $\eta=0$ its mass is $n/p$. For $\eta\ne0$, after completing the square in $x$ on each layer, we count values of the nonsingular binary form $\operatorname{Tr}(\eta x^2)$. Nonsingularity follows from the trace pairing. The count at $t$ is $p+\sigma_\eta(p1_{t=0}-1)$ with $\sigma_\eta\in\{1,-1\}$, by the split form $XY$ or the anisotropic norm form. The zero levels correspond to $b$ on one affine line. Thus uniformly
$$
 U(H)=n/p+O(p). \tag{3}
$$
The hyperplane at infinity has mass zero and is excluded in (3).

For $B,C\in K$ define
$$
 D(B,C)=\sum_{x\in K}u(-x^2+B\bar x+C)-n/p^2 .
$$
This is the centered mass of the plane $y=B\bar x+C$. Its translates by the transformations above give all planes
$$
 \pi(a,B,C):\quad x=v+a,\qquad y=B\bar v+C+2av+a^2,\quad v\in K . \tag{4}
$$
They have the same centered mass. Every plane projecting bijectively to the $x$-space has this form uniquely, since any $k$-linear map on $K$ is uniquely $x\mapsto A_1 x+B\bar x$, and $A_1=2a$. We will use
$$
 \sum_{B,C}|D(B,C)|^4\ll p^6\delta^2 . \tag{5}
$$

### Proof of (5)

Here are details of the weighted fourth moment, adapting [TorusOrbits, Section 2](TorusOrbits.md). For $h\in (k^5)^*$ put
$$
 Y(h)=p^{-2}\sum_{v\ne0} U([v])\psi(hv)
$$
with $\psi$ a nontrivial additive character. Sample two independent uniform covectors $h_1,h_2$ with no rank condition. For one representative $s=(s_1,s_2)$ of each point in the projective line let $Y_s=Y(s_1h_1+s_2h_2)$ and $D_0=\sum_s Y_s$. The $Y_s$ are real, centered and pairwise independent, with variance at most $(p-1)n/p^4\le\delta$.

Expanding the fourth moment gives
$$
 \mathbb E D_0^4-\sum_s\mathbb E Y_s^4
 \ll p^2\delta^2+n/p^2+n^2/p^4\ll p^2\delta^2 .
$$
Indeed the $3+1$ terms vanish and the $2+2$ terms cost $O(p^2\delta^2)$. With at least three different labels the two vector equations from orthogonality leave the four vectors in a space of dimension at most two. In dimension one the weighted count per label tuple is at most $np^2$ by choosing one ray and solving two linear equations. With $O(p^4)$ tuples the cost after multiplying by $p^{-8}$ is $O(n/p^2)$.

In dimension two with three labels the two vectors with repeated label must be independent. The other two are proportional to their sum. Choosing two independent rays costs at most $n^2$ in weight, the ray of the sum costs at most two by the line bound, and there are at most $p-1$ simultaneous scalings. There are $O(p^3)$ label choices. For four distinct labels all four rays are distinct, and the total weight of ordered collinear quadruples is at most $4n^2$. For fixed rays and three labels there is at most one fourth label and at most $p-1$ simultaneous scalings. Indeed a basis matrix of the two-dimensional kernel of the four ray representatives has projectively distinct columns, since each complementary pair is independent. The projectivity from these columns to the labels is determined by the first three images. Both cases cost $O(n^2/p^4)$.

Take $Z$ to be the real cube root of $\sum_sY_s^3$. Pairwise independence gives $\mathbb E D_0Z^3=\sum_s\mathbb E Y_s^4$ and $\mathbb E Z^4\le\mathbb E(\sum_s Y_s^2)^2\le\sum_s\mathbb E Y_s^4+O(p^2\delta^2)$. Apply
$$
 |x-z|^4\le3(x^4+3z^4-4xz^3),\qquad
 (|Z|-\max_s |Y_s|)_+^4\le 2\sum_{s\ne t}Y_s^2Y_t^2 .
$$
For the second inequality remove the largest term, bound the remaining cube norm by the square norm, and pair each remaining fourth power with the square of the largest term. Thus the fourth moment of $(|D_0|-\max |Y_s|)_+$ is $O(p^2\delta^2)$.

Condition on linear independence, which costs a bounded factor. We now have a uniform projective plane, $D_0$ is its mass minus $n/p^2$, and the $Y_s$ are $(U(H)-n/p)/p$ on the hyperplanes through it. The $p^6$ planes (4) form a positive proportion of all planes. None is contained in the hyperplane at infinity, so the maximum is $O(1)$ there by (3). As $p\delta\ge C$, we get (5) by averaging over these planes and removing their $p^2$-fold multiplicity. $\square$

## 3. A weighted family of deficient hyperplanes

Use the cone $C_A$ of nonzero representatives of $A$, with $N=(p-1)n$, $Q=p^5$, $F=\widehat{1_{C_A}}$ in the unnormalized convention of [SecantSpectrum](SecantSpectrum.md). For each projective hyperplane $H_i$ with normal $h$ put
$$
 d_i=(-F(h))_+/p^3=(n-p|H_i\cap A|)_+/p^3,\qquad w_i=d_i^2 .
$$
In particular $d_i\le\delta$. The following estimates are for sums over projective indices:
$$
 \sum w_i\ll p^2\delta,\qquad
 \sum d_i^3\gg p^2\delta^3,\qquad
 \sum_{i\in H^*} w_i\ll p\delta \quad\text{for every dual hyperplane } H^*. \tag{6}
$$
The first follows from Parseval and the second from $(p-1)p^9\sum d_i^3\ge N^3-QN(p-2)$ as $n\ge Cp^2$. For the third, sample a uniform covector vanishing on the ray dual to $H^*$. After projection modulo that ray, every nonzero projected projective point occurs at most twice by the cap condition. Incidence indicators for distinct such points have covariance zero and variance at most $1/p$. The point on the projection ray itself contributes at most one. Hence the second moment of the incidence count minus $n/p$ is $O(1+n/p)$, including the zero covector. Restricting to nonzero covectors and dividing by $p^4$ bounds the mean of $w_i$ on $H^*$ by $O(\delta/p^2)$, as claimed.

Remove the indices with $\eta=0$, including the hyperplane at infinity. Their contribution to $\sum d_i^3$ is $O(p\delta^2)$ by the third estimate since they lie in a dual hyperplane. With $C$ large the lower bound in (6) persists. Keep the same symbols on retained indices and set weights to zero on deleted ones. For any prescribed projective direction $[\eta]$, all its indices also lie in one dual hyperplane.

For a projective dual line $\ell$ put
$$
 R_\ell=\sum_{i\in\ell}w_i,\qquad
 m_\ell=\sum_{i,j\in\ell,\ i\ne j}w_i w_j.
$$
A useful further bound is
$$
 \sum_\ell m_\ell R_\ell\ll p^4\delta^4 . \tag{7}
$$
Terms with repeated indices are at most $2\delta^2(\sum w_i)^2$. For distinct triples extend $w$ to a ray-invariant function on vectors, zero at zero, and write $g=\widehat w$. The cone convolution $T=1_{C_A}*1_{C_A}$ is at most $n$ off zero by the cap property and equals $N$ at zero. Thus
$$
 \sum_{h,k}w(h)w(k)F(h+k)^2
 =\sum_x T(x)g(x)^2
 \le nQ\sum_h w(h)^2+N\Big(\sum_h w(h)\Big)^2
 \ll p^{11}\delta^4 .
$$
Here $\sum_h w(h)^2\ll p^3\delta^3$, $\sum_h w(h)\ll p^3\delta$, and $p\delta\ge C$. Each ordered collinear triple of distinct retained indices $i,j,k'$ contributes at least $(p-1)p^6w_iw_jw_{k'}$ to the left by taking $h,k$ on the first two rays and $h+k$ on the third. This proves (7).

## 4. Multiplicities and binary cubics

For $B,C\in K$ let $N_{B,C}$ be the total weight of the retained hyperplanes containing at least one plane (4) with these $B,C$. We claim
$$
 \sum_{B,C} N_{B,C}^4\ll p^8\delta^4 . \tag{8}
$$
The containment equations for $H_i$ of parameters $\eta,\xi,c$ follow by setting the linear and constant terms in $v$ to zero:
$$
 2a\eta=-\xi-\overline{\eta B},\qquad
 c+\operatorname{Tr}\!\left(\frac{\xi^2}{4\eta}\right)
 =\operatorname{Tr}\!\left(\eta C+\frac{\bar\eta^2\bar B^2}{4\eta}\right).
$$
In particular $a$ is unique once $B,C$ are fixed. Multiply the second equation by $\eta\bar\eta$. Its right side becomes the binary cubic in $\eta$
$$
 C\eta^2\bar\eta+\bar C\eta\bar\eta^2+
 (B^2\eta^3+\bar B^2\bar\eta^3)/4 . \tag{9}
$$
Allowing $B^2$ to be an arbitrary element of $K$ gives every binary cubic over $k$ exactly once as $C$ and that element vary. Indeed $\eta,\bar\eta$ are independent linear forms after extending scalars, and the displayed map is an injective linear map between four-dimensional spaces. Returning to $B$ costs multiplicity at most two.

Choose one representative of each direction $[\eta]$ and rescale $\xi,c$ accordingly. A uniform cubic takes independent uniform values at any at most four distinct chosen representatives, by homogeneous interpolation. In the fourth moment expansion of $N_{B,C}$ a tuple with $j$ distinct directions therefore passes the value tests with probability at most $p^{-j}$. There are $O(p^j)$ choices of the directions, and at most $(O(p\delta))^4$ in weight for the four indices by (6). Multiplication by the number $p^4$ of cubics and the bounded multiplicity proves (8).

Consider lines $\ell$ joining indices with distinct $[\eta]$. Their common primal planes are of the form (4) because the equations determine $y$ for every $x$. Group the lines by $B,C$ and let $M_{B,C}$ be the sum of $m_\ell$ for the group. Each retained hyperplane occurs on at most one such line in a group, by uniqueness of $a$. Thus $\sum_{\ell\text{ in group}}R_\ell\le N_{B,C}$. As $m_\ell\le R_\ell^2$, Cauchy–Schwarz and (7) give
$$
 \sum_{B,C}\frac{M_{B,C}^2}{N_{B,C}}
 \le \sum_\ell m_\ell R_\ell\ll p^4\delta^4,\qquad
 \sum_{B,C} M_{B,C}\ll p^4\delta^2 . \tag{10}
$$
Zero denominators contribute zero. For the second inequality use (6) and uniqueness of the joining line.

## 5. Comparison on the cap

Set $J=\sum_i w_i(p1_{H_i}-1)$ on affine space. By (6),
$$
 -\sum_{P\in A} J(P)=p^3\sum_i d_i^3\gg p^5\delta^3 .
$$
Each occupied layer contributes exactly $p^2$ to $\sum_{P\in A}1/U(P)$. Hence
$$
 p^{-3}\sum_P U(P)J(P)^2\gg p^5\delta^6/r . \tag{11}
$$

Expand the left side. Diagonal terms cost $O(p^3\delta^4)$ by (3) and $\sum_i w_i^2\ll p^2\delta^3$. Distinct indices with equal $[\eta]$ cost $O(p^3\delta^2)$ in total by (6), since their intersection is empty or a plane of mass $O(p)$ by the line bound. For other pairs the corresponding normalized covariance is
$$
 p^{-3}\sum_P U(P)(p1_{H_i}(P)-1)(p1_{H_j}(P)-1)
 =D(B,C)/p+O(1/p)
$$
by (3). The total error is $O(p^3\delta^2)$. By Hölder, (5), (8) and (10),
$$
\begin{aligned}
 \frac1p\sum M_{B,C}|D(B,C)|
 &\le \frac1p
 \left(\sum |D|^4\right)^{1/4}
 \left(\sum M^2/N_{B,C}\right)^{1/3}
 \left(\sum N_{B,C}^4\right)^{1/12}
 \left(\sum M\right)^{1/3}\\
 &\ll p^{23/6}\delta^{17/6}.
\end{aligned}
$$
Here $M=M_{B,C}$ inside the sums. This also absorbs $O(p^3\delta^2)$ since $p\delta\ge C$. Comparison with (11) gives $p^{7/6}\delta^{19/6}\ll r$, proving (1). $\square$

The main limitation is the cost $rp^2$ in (11). For a cap of size comparable to $p^3$ the bound forces it to use at least a constant times $p^{7/6}$ layers in every such system of coordinates. There is room for $p^2$. The estimate alone does not force a contradiction.
