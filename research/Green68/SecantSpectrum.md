# A Fourier bound for caps in projective four-space

Research draft, December 2026. This is an informal argument, independent of the algebraic geometry in the other drafts. It makes no priority claim.

**Claim.** If a set of $n$ points in $\mathrm{PG}(4,p)$ has at most two on every line, then
$$
 n\le \tfrac12p^3+\tfrac{169}{100}p^2+O(p).
$$
The same holds in affine four-space by embedding it in the projective chart. This leaves the exponent in Green 68 open. Section 2 alone gives $\tfrac12p^3+O(p^2)$.

## 1. A weighted secant inequality

Put $V=\mathbb F_p^5$, $Q=p^5$. Let $C$ be the union of the nonzero vectors on the selected rays, $N=(p-1)n$, $f=1_C$, and
$$
 F(h)=\sum_x f(x)e^{2\pi i h\cdot x/p},\qquad
 T(x)=(f*f)(x)=\sum_y f(y)f(x-y).
$$
The transform is unnormalized. All transforms below are real, by invariance under negation. Then
$$
 T(0)=N,\qquad T|_C=p-2,\qquad T(x)\le n\quad(x\notin C\cup\{0\}).
$$
Indeed on a selected ray both summands must lie on it. Off the selected rays, choosing the first ray determines at most one second ray, by intersecting their projective line through $[x]$ with the cap. For each ordered pair of distinct rays the two summands are uniquely determined.

For $h\ne0$ one has $F(h)=p|A\cap h^\perp|-n$ where $A$ is the projective cap. In particular $d(h)=\max(-F(h),0)\le n$, and $d(0)=0$. Write
$$
 S=QN-N^2,\quad B=\sum_h d(h)^3,\quad B_0=N^3-QN(p-2).
$$
Parseval gives $\sum d^2\le S$. Also $B\ge B_0$, since $\sum F^3=Q\sum_{x\in C}T(x)=QN(p-2)$ and $F(0)=N$.

Take any nonnegative ray-invariant weight $w$ supported on $F<0$, and let $g=\widehat w$. Set $W=\sum w^2$, $D=\sum wd$ and $G=\sum w$. Then $g(0)=G$, $\sum g^2=QW$ and $\sum_C g=-D$. For $n>p$,
$$
 \sum_x T(x)g(x)^2\le nQW+(N-n)G^2-(n-p+2)D^2/N. \tag{1}
$$
Here the last term uses Cauchy–Schwarz on $C$.

On the other hand orthogonality gives
$$
 \sum_x T(x)g(x)^2=\sum_{h,k} w(h)w(k)F(h+k)^2
 \ge N^2 W+(p-2)\sum_h w(h)^2d(h)^2. \tag{2}
$$
All summands are nonnegative. Keep $k=-h$, then the other $p-2$ nonzero multiples of $h$. There is no contribution from $h=0$. Combining the inequalities gives
$$
 \frac{n-p+2}{N}D^2\le
 \sum_h [Qn-N^2-(p-2)d(h)^2]w(h)^2+(N-n)G^2. \tag{3}
$$

## 2. Short proof of the leading coefficient

Assume $n\ge p^3/2$ and $p$ large. A pencil of lines through a point of the cap gives $n\le p^3+p^2+p+2$. Write $a=n/p^3$. We have $B_0>0$ and $Qn-N^2\ge0$ by this pencil bound. Indeed $(p-1)^2(p^3+p^2+p+2)<p^5$.

Take $w=d^2$. Then $D=B$, $W\le nB$, $G\le S$. Drop the last term of (2), and divide by $B\ge B_0$ to get
$$
 \frac{n-p+2}{N}B_0\le (Qn-N^2)n+(N-n)S^2/B_0. \tag{4}
$$
Dividing by $p^{11}$ gives $a^3\le (a-a^2)a+O(1/p)$ uniformly for $a\ge1/2$. This proves the leading bound. In particular the term from the origin in (1) is lower order, whereas the term from opposite frequencies in (2) contributes at leading order.

## 3. A second-order refinement

We now know $n=p^3/2+x p^2$ with $0\le x=O(1)$ in the range under consideration. The rest of the proof improves the second coefficient. Put
$$
 A_0=(n-p+2)/N,\qquad J=Qn-N^2-(p-2)n^2.
$$
First note
$$
 B=B_0+O(p^{11}),\qquad \sum d^4=nB+O(p^{14}). \tag{5}
$$
Indeed (4) also holds with $B$ on the left. Its right side is $p^{11}/8+O(p^{10})$, while $A_0 B_0=p^{11}/8+O(p^{10})$ and $A_0\asymp p^{-1}$. Moreover the loss on replacing $\sum d^4$ by $nB$ in that argument is $(Qn-N^2)(nB-\sum d^4)/B$ and is at most $O(p^{10})$. This proves (5).

### 3.1. Shifting the Fourier square

Let $\lambda=c p^2$ for a fixed $c>0$. In (2) keep the square $(F(h+k)-\lambda)^2$ on proportional pairs, and drop it elsewhere. Since $\sum w(h)w(k)F(h+k)=\sum_C g^2$, combining with (1) gives
$$
 (A_0+2\lambda/N)D^2\le
 [Qn-(N-\lambda)^2]W-(p-2)\sum(d+\lambda)^2 w^2
 +(N-n+\lambda^2)G^2. \tag{6}
$$
The extra $2\lambda$ multiplies the same Cauchy–Schwarz lower bound on $\sum_C g^2$ as in (1).

### 3.2. Shifting the weight

Fix $b>0$ and put $s=bp^2$. Use the weight
$$
 w=\tfrac12\big((d+s)^2+d^3/n\big)\quad\text{on } F<0,
 \qquad w=0\quad\text{otherwise}.
$$
Then
$$
 G\le \tfrac12(S+2sN+Qs^2+B/n)
  =(3/8+b^2/2)p^9+O(p^8). \tag{7}
$$
Here we enlarged the sum of $(F-s)^2$ to all nonzero frequencies and used $\sum_{h\ne0} F(h)=-N$.

Write $w_0=d^2(1+d/n)/2$, $v=w-w_0$. We have $D=B_0+O(p^{11})$, since $\sum d w_0=(B+\sum d^4/n)/2$ and $\sum d v\le sS+s^2\sqrt{QS}/2$. Also $\sum v^2=O(p^{13})$, $\sum w_0 v=O(p^{14})$ by Cauchy–Schwarz, so $W=O(p^{15})$. In (6) we may thus bound the first two terms on the right by $JW+O(p^{21})$. Indeed $2\lambda N W=O(p^{21})$ and
$$
 \sum (1-d^2/n^2)w^2
 \le 2\sum (1-d/n)d^4+O(p^{14})
 \le 2(nB-\sum d^4)+O(p^{14})=O(p^{14}).
$$

The useful lower bound for this choice of weight is
$$
 2D-W/n\ge B_0+2s(S-B/n)-O(p^{10})
 = B_0+(b/2)p^{11}-O(p^{10}). \tag{8}
$$
For its proof, $2d w_0-w_0^2/n\ge d^3$ follows from $w_0\le d^2$. The cross term $2(d-w_0/n)v$ on $F<0$ is at least
$$
 (2s d^2+s^2d)(1-d/n).
$$
The cost of $\sum v^2/n$ and $s^2\sum d^2/n$ is $O(p^{10})$. Finally
$$
 B-B_0=\sum_{h\ne0,\ F>0} F^3\ge
 \sum_{h\ne0,\ F>0}(2sF^2-s^2 F)
$$
by $F(F-s)^2\ge0$. Adding the estimates gives (8), since the linear terms add to $s^2N$.

### 3.3. Collecting the coefficients

Apply (8) to $JW$ on the right of (6). On the left use $D^2\ge 2B_0 D-B_0^2$. After cancellation, replacing $D$ by $B_0$ in the term with coefficient $2[(A_0+2\lambda/N)B_0-Jn]=O(p^{10})$ costs $O(p^{21})$. Divide by $B_0$ to obtain
$$
 (A_0+2\lambda/N) B_0-Jn
 +\frac{Jn}{B_0}(b/2)p^{11}
 \le (N-n+\lambda^2)G^2/B_0+O(p^9).
$$
Direct expansion gives
$$
 A_0 B_0=p^{11}/8+(3x/4-1/4)p^{10}+O(p^9),\qquad
 Jn=p^{11}/8+(x/4+1/8)p^{10}+O(p^9).
$$
With $B_0\sim p^{12}/8$ and (7), comparison of the $p^{10}$ terms gives
$$
 x\le 3/4-b-c+8(1+2c^2)(3/8+b^2/2)^2+O(1/p).
$$
Taking $b=3/20$ and $c=1/5$ gives the constant $3377987/2000000<169/100$. This proves the stated estimate. $\square$

## 4. Remaining gap

For $n=o(p^3)$ the bound $W\le nB$ in Section 2 is too costly. In the range $n\gg p^{2+\epsilon}$ the cubic moment already forces some negative $F$ of size at least a constant times $N^2/Q$, but the largest possible negative magnitude $n$ is bigger by a factor of order $p^3/n$. In fact a projective completion of an affine cap always has a hyperplane at infinity with $F=-n$. Removing a single hyperplane does not address concentration on many others. A proof at the desired scale needs additional information.

The calculation in [check_spectrum.py](check_spectrum.py) checks the Fourier identities with integer arithmetic and checks the second coefficient symbolically. It is not a formal proof.
