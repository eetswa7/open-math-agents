# Recovering the small Fourier coefficients from the large ones

Research draft, 14 December 2026. This is an informal refinement of [the Fourier secant argument](SecantSpectrum.md). It also gives a constraint on the dual geometry. No classification of arcs is used.

**Proposed bound.** Every projective cap in dimension four over the prime field has
$$
 n\le p^3/2+(1+o(1))p^2.
$$
The affine bound follows by projective completion of the ambient space. The exponent question remains open.

## 1. Conventions and input

Consider any sequence of such caps with $n\ge p^3/2$ and $p\to\infty$. Write $C$ for the cone of nonzero representatives, $N=(p-1)n$, $Q=p^5$, $F=\widehat{1_C}$, $d=(-F)_+$ and $T=1_C*1_C$. Fourier transforms and convolutions on $V=\mathbb F_p^5$ are unnormalized and all functions used are invariant under nonzero scalar multiplication. Thus double transformation multiplies by $Q$. We use sums on vectors, including when considering a set of frequencies defined by a projective condition.

From Sections 1–2 and (5) of the earlier argument, with $B_0=N^3-QN(p-2)$,
$$
 n=p^3/2+O(p^2),\quad \sum d^3=B_0+O(p^{11}),\quad
 \sum d^3(n-d)=O(p^{14}),\quad
 \sum_{h\ne0,F(h)>0} F(h)^3=O(p^{11}).
$$
Here $0\le d\le n$ since $F(h)=p|A\cap h^\perp|-n$ at nonzero $h$ for the cap $A$. We have $F(h)=O(p^3)$ there by the line pencil bound in a hyperplane. Call $H=\{h:d(h)>n/2\}$ heavy and $L=V\setminus(H\cup\{0\})$ light. Then
$$
 \sum_L |F|^3=O(p^{11}),\quad
 \sum_L F^4=O(p^{14}),\quad
 \sum_H d^4\sim p^{15}/16,\quad
 \sum_H d^2\sim p^9/4,\quad
 \sum_L F^2\sim p^9/4. \tag{1}
$$
Indeed on $H$, $\sum d^2(n-d)\le (2/n)\sum d^3(n-d)=O(p^{11})$, and $\sum_H d^3\sim p^{12}/8$. The last assertion follows by Parseval after excluding zero.

## 2. Recovery by squaring

Let $w=d^2 1_H$, $G=\sum w$, $u=\widehat w/p^8$, $a=n/p^3$, $b=N^2/(Qp^3)$ and $v=T/p^3-b$. The exact transform of $v$ is $1_{h\ne0}F(h)^2/p^3$. By (1)
$$
 \sum (u-v)^2=O(p^3),\qquad \sum u^2\sim p^4/16.
$$
Both $u$ and $v$ are uniformly bounded on $V\setminus\{0\}$. Indeed $T\le n$ there. Each nonzero frequency ray contributes at least minus its weight per vector to the Fourier sum of a nonnegative ray-invariant function vanishing at zero. Hence
$$
 u\ge-G/((p-1)p^8),\qquad v-u\ge-\sum_L F^2/((p-1)p^8).
$$
Together these bounds give the assertion.

As in [HalfDensity](HalfDensity.md), the upper and lower bounds (1) and (2) of SecantSpectrum with weight $w$ have the same leading term $p^{23}/64$. Explicitly $\sum wd\sim p^{12}/8$, $\sum w^2\sim p^{15}/16$, and the origin correction is $O(p^{22})$. The discarded off-cap sum thus gives
$$
 \sum_{x\notin C\cup\{0\}}(a-T(x)/p^3)u(x)^2=o(p^4).
$$
Write $E=V\setminus\{0\}$. It follows that
$$
 \sum_{x\in E}\left(u^2-u/4-1_C/8\right)^2=o(p^4). \tag{2}
$$
In detail, off the cap in $E$ replace $u-1/4$ in $u(u-1/4)$ by $T/p^3-a$. The squared error sums to $o(p^4)$ by boundedness of $u$, the squared distance to $v$, $a-b\to1/4$ and the second moment of $u$. Now use $0\le a-T/p^3\le a$. On $C$, $v=(p-2)/p^3-b\to-1/4$, a root of $z^2-z/4-1/8$, and the same approximation works.

Put $R=w*w/p^{13}$, a nonnegative function. Fourier transform (2) **after setting its residual at the origin to zero**. Since $u(0)=G/p^8\sim p/4$, the omitted residual divided by $p^2$ tends to $1/16$. Using $\widehat{u^2}=Q(w*w)/p^{16}$ and Parseval yields
$$
 \frac1Q\sum_{h\in V}\left|R(h)-\frac{w(h)}{4p^5}-\frac{F(h)}{8p^2}-\frac1{16}\right|^2=o(1). \tag{3}
$$
In particular for $z=F/p^2$ on $L$,
$$
 Q^{-1}\sum_L (z+1/2)_-^2=o(1), \tag{4}
$$
where the negative part is taken in absolute value. Thus the light coefficients lie asymptotically above a floor in mean square. This is not a pointwise claim.

## 3. Cutoff and cubic moment

Take $I=\{h:d(h)>p^2\}$, $J'=E\setminus I$. On $I\cap L$, $|z|\le2(z+1/2)_-$, so $\sum_{I\cap L}d^2=o(p^9)$. Therefore
$$
 \sum_I d^2\sim p^9/4,\qquad Q^{-1}\sum_{J'} z^2\to1/4,\qquad
 Q^{-1}\sum_{J'} z\to0,\qquad |J'|/Q\to1 .
$$
For the last two assertions use $\sum F=0$, $F(0)=N$, $|H|=O(p^3)$ and Cauchy–Schwarz on $I\cap L$.

On $J'$ one has $z\ge-1$. The identity
$$
 z^3-z^2/2-z/4+1/8=(z+1/2)(z-1/2)^2
$$
and (4) imply $\sum_{J'} z^3\ge-o(Q)$, since on the negative part of the right side the square is bounded by $9/4$. Using the exact cubic identity gives
$$
 D=\sum_I d^3=B_0+\sum_{J'} F^3\ge B_0-o(p^{11}). \tag{5}
$$
The cutoff leaves large negative outliers on the weighted side of this inequality.

## 4. The contribution of independent pairs

Use $w'=d^2 1_I$, $G'=\sum w'$, $W'=\sum (w')^2$. Thus $G'\sim p^9/4$, $W'\sim p^{15}/16$. We claim
$$
 \sum_{h,k\ \mathrm{independent}} w'(h)w'(k)F(h+k)^2
 \ge (1/64-o(1))p^{22}. \tag{6}
$$
It suffices to retain $h,k\in H$. On each pair of different projective rays average over the two scalar multiples independently. The sum ray is uniform over the other $p-1$ rays of their pencil. The sum of $F$ over the whole pencil (one value per ray) is $p^2|A\cap h^\perp\cap k^\perp|-n$, by direct counting. Hence the conditional mean of $F(h+k)$ is at least $(d(h)+d(k)-n)/(p-1)$. Under the weights $w/G$, the mean of $n-d$ is $O(p^2)$ by Section 1. Proportional pairs have probability $(p-1)\sum w^2/G^2=O(p^{-2})$. The conditional mean on independent pairs is consequently at least $(1/2-o(1))p^2$. Jensen gives (6).

For proportional pairs retain the full expression in (2) of SecantSpectrum. Write $A_0=(n-p+2)/N$ and $J=Qn-N^2-(p-2)n^2$. The upper bound there and (6) give
$$
 A_0D^2\le J W'+(N-n)(G')^2-(1/64-o(1))p^{22}+O(p^{21}).
$$
Here replacing $d^2$ by $n^2$ in the proportional term costs at most $2p n^2\sum d^3(n-d)=O(p^{21})$. Using $W'\le nD$, $J>0$, and dividing by $D\sim p^{12}/8$ gives by (5)
$$
 A_0 B_0-J n\le (1/8+o(1))p^{10}.
$$
For $n=p^3/2+x p^2$, $x=O(1)$, the left side is $(x/2-3/8)p^{10}+O(p^9)$ by direct expansion. This proves $x\le1+o(1)$. $\square$

## 5. Quantitative refinement

In fact
$$
 n\le p^3/2+p^2+O(p).
$$
Here are details retaining the error that pays for the recovery step. Constants below are absolute, and the same assumption $n\ge p^3/2$ is in force.

First (1) holds with relative error $O(1/p)$ in each asymptotic formula, from the estimates immediately preceding it. The deficit in the two estimates for the weighted secant sum in Section 2 is $O(p^{22})$ by those expansions. Thus (2) has right side $O(p^3)$, and (3) and (4) have right side $O(1/p)$. In particular
$$
 G'=p^9/4+O(p^8),\quad W'=p^{15}/16+O(p^{14}),\quad
 D=p^{12}/8+O(p^{11}).
$$
For $G'$ use the tail estimate $\sum_{I\cap L} d^2=O(p^8)$ from (4), and for $D$ use (1). The same proof of (6) gives error $O(p^{21})$ in its unnormalized sum.

Define $u'=\widehat{w'}/p^8$ and $\overline u'_C=-D/(Np^8)=-1/4+O(1/p)$. Retain the nonnegative terms
$$
 K=\frac1{p^3}\left[
 \sum_{E\setminus C}(a-T/p^3)(u')^2+
 \frac{n-p+2}{p^3}\sum_C(u'-\overline u'_C)^2
 \right],\qquad
 P=\frac{1}{Q}\sum_{h\in J',\ z>1} z^3.
$$
Both are $O(1)$. Indeed $Kp^{22}$ is precisely the loss in (1) of SecantSpectrum for $w'$, of order at most $p^{22}$ by the moment estimates, and $P$ is bounded by (1) here. From Section 4, keeping this loss and writing $m=Q^{-1}\sum_{J'}z^3=(D-B_0)/p^{11}$, we get
$$
 x/2-3/8+m\le 1/8-8K+O(1/p). \tag{7}
$$
To see the constants, the origin contributes $p^{22}/32+O(p^{21})$, the independent pairs cost at least $p^{22}/64-O(p^{21})$, and $Dp^{10}=p^{22}/8+O(p^{21})$. The extra term on the left is $A_0(D-B_0)/p^{10}=(1+O(1/p))m$.

Now repeat the recovery estimate for $u'$. From $|F|\ll p^3$ on $E$, and $z\ge-1$ on $J'$,
$$
 \sum_V (u'-v)^2=p^{-11}\sum_{J'} F^4\ll p^2+p^3P.
$$
The ray bound for $u'$ remains uniform on $E$. This time on $C$ use the variance term in $K$ and the displayed mean on $C$. Off $C$ use the first term in $K$ and the last squared-distance estimate. As $a-b-1/4=O(1/p)$, this gives
$$
 \sum_E ((u')^2-u'/4-1_C/8)^2\ll p^2+p^3(K+P).
$$
The origin correction divided by $p^2$ equals $1/16+O(1/p)$ by the estimate for $G'$. Thus the argument of (3)–(4) with $w'$ implies
$$
 Q^{-1}\sum_{J'}(z+1/2)_-^2\ll p^{-2}+(K+P)/p.
$$
Here $Q^{-1}\sum_{J'} z^2=1/4+O(1/p)$, $|J'|/Q=1+O(1/p)$ and $Q^{-1}\sum_{J'} z=O(1/p)$. For the last estimate, $\sum_I d\le G'/p^2=O(p^7)$ alone is too weak. Use $\sum_H d\le 2G/n=O(p^6)$ and $\sum_{I\cap L}d\le p^{-2}\sum_{I\cap L}d^2=O(p^6)$.

For $z>1$, $(z+1/2)(z-1/2)^2\ge z^3/4$. The identity of Section 3 therefore gives
$$
 m\ge P/4-O\left(1/p+\sqrt{(K+P)/p}\right).
$$
Insert this in (7) and absorb the square root into $8K+P/4$ with an $O(1/p)$ remainder by completing the square. This proves the refinement. $\square$
