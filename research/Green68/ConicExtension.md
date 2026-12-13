# Secant involutions and a partial extension bound in dimension four

**Research note, 13 December 2026.** The estimates are informal. They apply to prime fields and give the exponent $2+\varepsilon$ for a specified portion of a cap. An additional collection of points can avoid all the secants used in the argument.

## 1. Planar statement

Let $k=\mathbb F_p$ for an odd prime, let $C$ be a nonsingular conic in $\mathbb P^2(k)$ and let $A$ be an arc, meaning a set with at most two points on every line.

**Proposition.** For each $\varepsilon>0$ there is $\gamma>0$ such that
$$
 |A\cap C|\ge p^{1-\gamma}\quad\Longrightarrow\quad
 |A\setminus C|\ll_\varepsilon p^\varepsilon .
$$

Here is the group estimate needed for the argument. Given fixed $\alpha>0$, let $\mu$ be a probability measure on $G=\mathrm{SL}_2(k)$ assigning mass at most $p^{-\alpha}$ to every left coset of every proper subgroup. For some $\sigma=\sigma(\alpha)>0$ the average of the permutation operators $\rho(g)$ on $\mathbb P^1(k)$ satisfies
$$
 \|\rho(\mu)\|_{\ell^2_0\to\ell^2_0}\ll_\alpha p^{-\sigma}, \tag{1}
$$
where the subscript denotes mean zero and we use counting measure.

For completeness, apply [Bourgain, *A modular Szemerédi–Trotter theorem for hyperbolas*, Lemma 3](https://arxiv.org/abs/1208.4008) to $\nu=\check\mu*\mu$ and its successive convolution squares. The reflected probability is $\check\mu(g)=\mu(g^{-1})$. The coset bound persists by averaging left translates of $\mu$. With $K=p^{\min(\alpha/2,1/20)}$ the lemma decreases the $\ell^2$ norm by a factor $K^{-c}$ for absolute $c>0$ until the norm is at most $Kp^{-3/2}$. It cannot increase thereafter. Hence for some bounded power of two $m=m(\alpha)$,
$$
 \|\nu^{*m}\|_2\le Kp^{-3/2}.
$$
The mean-zero permutation representation is irreducible of dimension $p$ over $\mathbb C$ by double transitivity. Matrix coefficient orthogonality and Cauchy–Schwarz give
$$
 \|\rho(\mu)\|^{2m}=\|\rho(\nu^{*m})\|
 \le (|G|/p)^{1/2}\|\nu^{*m}\|_2\le Kp^{-1/2}.
$$
All operator norms here are on mean zero. This gives (1). In particular, the needed two-sided mixing estimate comes from the flattening lemma, without any small-set condition on the subset of the projective line being tested.

Use coordinates $C=[1:t:t^2]$, including $[0:0:1]$ at infinity. For a point $P=[X:Y:Z]$ outside $C$, the other intersection with $C$ along the line through $P$ and a given conic point is given on the parameter line by
$$
 g_P=\begin{pmatrix}Y&-Z\\ X&-Y\end{pmatrix}.
$$
Indeed the chord of parameters $s,t$ has equation $stX-(s+t)Y+Z=0$, with the formula extending to tangent and infinite parameters. This is an invertible trace-zero matrix, and the projective involution has at most two fixed points.

Suppose $|A\setminus C|\ge p^\varepsilon$ with $0<\varepsilon<1$. Keep at least half the exterior points in one determinant square class. Here and below exterior just means outside the conic. Left multiply their projective transformations by a fixed $h\in\mathrm{PGL}_2(k)$ of the same determinant class and choose one determinant-one lift of each $h g_P$. Let $\mu$ be uniform on the lifts. The map from exterior points to projective transformations is injective.

Every coset of a proper subgroup contains $O(1)$ lifts. Indeed, by the classical Dickson subgroup classification for prime fields, a proper projective image is of bounded size, fixes a geometric point of $\mathbb P^1$, or preserves an unordered pair of geometric points. There is no proper subgroup of $\mathrm{SL}_2(k)$ mapping onto $\mathrm{PSL}_2(k)$ for $p>3$, since such a subgroup would have index two and $\mathrm{SL}_2(k)$ is perfect. In the two geometric cases a left coset imposes at most two alternative conditions of the form $g_P(u)=v$ with $u,v$ fixed over the algebraic closure. Each is a nonzero linear equation on $[X:Y:Z]$ by the formula for $g_P$. Even a geometric line contains at most two rational arc points, since two rational points determine a rational line. This proves the coset bound. We may use (1) with $\alpha=\varepsilon/2$ for all sufficiently large $p$.

Let $S$ be the parameter set for $A\cap C$. The cap property gives $|S\cap g_P S|\le2$ for each retained $P$, since only the fixed points can contribute. On the other hand, applying (1) to $S$ and $hS$ gives
$$
 2\ \ge\ \mathbb E_P |S\cap g_P S|
 \ \ge\ \frac{|S|^2}{p+1}-O_\varepsilon(p^{-\sigma}|S|).
$$
This contradicts $|S|\ge p^{1-\gamma}$ for $0<\gamma<\min(\sigma,1/2)$ and $p$ sufficiently large. This proves the proposition.

## 2. A quadratic extension of the ground field

Put $K=\mathbb F_{p^2}$ and regard $K^2$ as affine four-space over $k$. For $b\in K$ define
$$
 C_b=\{(u,u^2+b):u\in K\}.
$$
These are two-dimensional sets in the underlying four-space.

**Partial extension bound.** For every $\varepsilon>0$ there is $\eta>0$ such that if a cap $A$ satisfies $|A\cap C_b|\ge p^{2-\eta}$, then
$$
 \#\{(x,y)\in A:y-x^2-b\in (K^*)^2\}\ll_\varepsilon p^{2+\varepsilon}. \tag{2}
$$
The constant is uniform in $b$, and the cap is arbitrary away from $C_b$.

Translate to $b=0$ and take $S=\{u:(u,u^2)\in A\}$. To each affine $k$-line $\ell=a+kv$ of $K$, $v\ne0$, associate the affine plane
$$
 \Pi_\ell=\{(a+tv,a^2+2atv+sv^2):t,s\in k\}.
$$
This is independent of the parametrization of $\ell$. Its intersection with $C_0$ is the parabola $s=t^2$. The points off that parabola have $y-x^2=(s-t^2)v^2$, a nonzero square in $K$ since $k^*\subset(K^*)^2$. Conversely every point with $y-x^2$ a nonzero square belongs to exactly two such planes. Indeed squaring $v$ induces the squaring map on the cyclic group $K^*/k^*$ of even order $p+1$, whose kernel has size two. Each of the two directions gives exactly one line through $x$.

Write $\gamma$ for the exponent in the planar proposition and choose $0<\eta<\min(\gamma,\varepsilon)$. For a uniform line in $K$ the size of $S\cap\ell$ has mean $|S|/p\ge p^{1-\eta}$ and variance at most this mean by double transitivity. By Chebyshev at most $O(p^{1+\eta})$ lines have $|S\cap\ell|<p^{1-\gamma}$ for large $p$. Each corresponding plane contributes at most $p+2$ cap points. On all other planes the proposition gives $O_\varepsilon(p^\varepsilon)$ points off the parabola. Summing over $p(p+1)$ lines proves (2). $\square$

## 3. What this leaves

For a cap with several rich translates, applying (2) to each gives a useful restriction. If $D$ consists of all $b$ satisfying the hypothesis, then each $b\in D$ has at most $O_\varepsilon(p^{\varepsilon+\eta})$ other $c\in D$ with $c-b$ a square. This follows by adding their disjoint contributions to (2).

The exclusion of nonsquares in (2) is essential to this method. Even the full $C_b$ has no secant through a point whose offset $y-x^2-b$ is nonsquare, by the identity
$$
 (1-t)u^2+tv^2-((1-t)u+tv)^2=t(1-t)(u-v)^2,\qquad t\in k.
$$
Indeed two full translates with nonsquare difference form a cap together. The proof does not control all nonsquare offsets simultaneously and does not require or prove that an arbitrary large cap contains a rich translate.
