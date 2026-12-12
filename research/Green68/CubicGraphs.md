# Caps on cubic graphs over prime fields

**Research note, 12 December 2026.** This is an informal argument for a restricted case of Green's Problem 68. It gives a power saving without a hypothesis on any individual layer. It does not resolve the unrestricted problem.

## 1. Statement

Let $p>3$ be prime, $k=\mathbb F_p$, and $V=k^3$. A cap is a set containing no three distinct points on one affine line.

**Theorem.** For any polynomial $P:V\to k$ of total degree at most three, a cap on the graph of $P$ has cardinality
$$
 O(p^{35/12}).
$$
The implied constant is absolute. The result applies, for example, to the graph $z=Q(x,y)+s^3$ for every binary quadratic form $Q$, with no lower bound on the number of points at any fixed value of $s$.

The main input is an estimate on one-dimensional Fourier coefficients along random lines. On average, most of their fourth moment is accounted for by the largest ambient Fourier coefficient projecting to each frequency.

## 2. A restriction estimate

In this section $V=k^d$ for arbitrary $d\ge 1$. Write $\psi(t)=\exp(2\pi i t/p)$ and use normalized averages on the physical space and counting measure on frequencies. Write
$$
 F(\xi)=\mathbb E_x f(x)\psi(-\xi\cdot x),\qquad
 R(x,v,h)=\mathbb E_s f(x+sv)\psi(-hs).
$$
Here $f$ is the indicator of a subset $B\subset V$ of density $\delta$. Directions $v$ are uniform on $V$, including zero. All unqualified field variables are uniform on $k$. Thus
$$
 R(x,v,h)=\sum_{\xi\cdot v=h} F(\xi)\psi(\xi\cdot x),
 \qquad \sum_\xi |F(\xi)|^2=\delta.
$$

**Lemma 1.** If $\delta\ge p^{-1/2}$, then
$$
 \mathbb E_{x,v}\sum_h |R(x,v,h)|^4
 \le \sum_\xi |F(\xi)|^4+O(\delta^2p^{-1/4}).
 \tag{1}
$$

**Proof.** Expand the left side and apply orthogonality in $h$. Translating $x$ gives
$$
 \mathbb E_{x,v,a,b}
 f(x)\overline{f(x+av)f(x+bv)}f(x+(a+b)v).
$$
Exclude $a=0$ and $b/a\in\{0,1,-1\}$ at cost at most $4\delta/p$. Put $J=k\setminus\{0,1,-1\}$. For the remaining terms change variables $y=x+av$, $r=b/a$. Define
$$
 K_r(x)=\mathbb E_y\overline{f(y) f((1-r)x+ry)}
                 f(-rx+(1+r)y),\qquad K=\mathbb E_{r\in J} K_r.
$$
The conditional contribution is $\mathbb E_x f(x)K(x)$, which is nonnegative. The diagonal Fourier terms of $K_r$ are
$$
 L(x)=\sum_\xi \overline{F(\xi)}^2 F(\xi)\psi(-\xi\cdot x).
$$
In particular $\mathbb E fL=\sum_\xi|F(\xi)|^4$ and $\|L\|_2^2=\sum_\xi|F(\xi)|^6$.

We first estimate the cross term with $L$. Orthogonality in $y$ gives
$$
 \widehat K_r(-\xi)=\sum_{b\in V}
  \overline{F(\xi-b) F(\xi+rb)} F(\xi+(r-1)b).
$$
The term $b=0$ is $\widehat L(-\xi)$. Split nonzero $b$ by their one-dimensional span $\ell$ and set
$B_\ell=\sum_{z\in\ell\setminus\{0\}} |F(\xi+z)|^2$.
For fixed $b\ne0$ the sum over $r\in J$ of the absolute product of the last two factors is at most $B_\ell$ by Cauchy–Schwarz. Summing the first factor over $b\in\ell\setminus\{0\}$ costs at most $\sqrt{p B_\ell}$. Thus
$$
 |\widehat K(-\xi)-\widehat L(-\xi)|
 \le \frac{\sqrt p}{p-3}\sum_\ell B_\ell^{3/2}
 \ll p^{-1/2}\delta^{3/2}.
$$
Since $\sum|F|^3\le\delta^{3/2}$, it follows that
$$
 |\langle K-L,L\rangle|\ll p^{-1/2}\delta^3.
 \tag{2}
$$

For the second moment write $D_u(\eta)$ for the Fourier transform at $\eta$ of $y\mapsto f(y+u)\overline{f(y)}$. After squaring $K_r$ and setting $u$ equal to the difference of the two $y$ variables, use coordinates $y,z=(1-r)x+ry$. The third argument is $(y-rz)/(1-r)$. For $r\in J$ this gives
$$
 \|K_r\|_2^2=\mathbb E_u\sum_\eta
 \overline{D_u(\eta)D_{ru}(-r\eta)}
 D_{(1+r)u}((1-r)\eta).
 \tag{3}
$$
For $\eta=0$, expand $D_u(0)=\sum_\xi |F(\xi)|^2\psi(\xi\cdot u)$. The average over $u$ forces $a+rb=(1+r)c$ among three frequencies. The diagonal contributes $\|L\|_2^2$. Off the diagonal each triple determines at most one $r$, so averaging over $J$ gives an additional term at most $\delta^3/(p-3)$.

For $\eta\ne0$ insert an independent uniform $\lambda\in k^\times$ and replace $u$ by $\lambda u$ and $\eta$ by $\lambda\zeta$. Set $\mu=r\lambda$. The pair $(\lambda,\mu)$ is uniform among nonzero pairs with $\mu\ne\pm\lambda$. For fixed $u$ define
$$
 m(\zeta)=\mathbb E_{\lambda\ne0}|D_{\lambda u}(\lambda\zeta)|^2,\qquad
 M_u=\sum_\zeta m(\zeta).
$$
For each fixed $\zeta\ne0$, apply Cauchy–Schwarz over independent $\lambda,\mu\ne0$, retaining the exclusion in the last factor. The conditional average of the absolute product in (3) is bounded by
$$
 \frac{p-1}{p-3}\sqrt{m(\zeta)m(-\zeta)}
 \left(\mathbb E_{\lambda,\mu\ne0}
 {\bf1}_{\mu\ne\pm\lambda}
 |D_{(\lambda+\mu)u}((\lambda-\mu)\zeta)|^2\right)^{1/2}.
$$
The last expectation is at most $M_u/(p-1)$. Indeed for fixed $\theta=\lambda+\mu\ne0$, the frequencies $(2\lambda-\theta)\zeta$ are all distinct, so the corresponding sum is bounded by the full Fourier mass of $D_{\theta u}$. Summing over $\zeta\ne0$ therefore costs $O(p^{-1/2}M_u^{3/2})$ in total.

By Parseval and $f^2=f$,
$$
 M_u=\mathbb E_{\lambda\ne0}D_{\lambda u}(0)
 \le \frac{p}{p-1}\sum_{\xi\cdot u=0}|F(\xi)|^2.
$$
On squaring this last sum the zero frequency contributes $\delta^4$, terms with just one zero contribute at most $2\delta^3/p$, and the two nonzero frequencies contribute at most $\delta^2/p$, since even one nonzero orthogonality constraint costs $1/p$. Thus $\mathbb E M_u^2\ll\delta^4$ for $\delta\ge p^{-1/2}$, and $\mathbb E M_u^{3/2}\ll\delta^3$.

We have obtained $\mathbb E_{r\in J}\|K_r\|_2^2\le\|L\|_2^2+O(p^{-1/2}\delta^3)$. By (2) and Jensen's inequality this gives $\|K-L\|_2^2\ll p^{-1/2}\delta^3$. Pair with $f$, of norm $\sqrt\delta$, and include the excluded terms to prove (1). $\square$

## 3. Cubes of line coefficients

For any complex weights $w(x,v,h)$ of modulus at most one, (1) implies
$$
 \begin{split}
 \mathbb E_{x,v}\sum_h w(x,v,h)R(x,v,h)^3
 ={}&\sum_{\xi}F(\xi)^3\mathbb E_{x,v}
          w(x,v,\xi\cdot v)\psi(3\xi\cdot x)\\
 &+O(\delta^{3/2}p^{-1/8}).
 \end{split}\tag{4}
$$
To see this, for each $v,h$ take an index $\xi$ maximizing $|F(\xi)|$ subject to $\xi\cdot v=h$, breaking ties independently of $x$. Write $Z(x,v,h)=F(\xi)\psi(\xi\cdot x)$ for this term (zero if the fiber is empty), and $W=R-Z$. Write $\int$ for $\mathbb E_{x,v}\sum_h$.

Two distinct frequencies collide in the same fiber with probability $1/p$. For each omitted term its fourth power in modulus is at most its squared modulus times the maximal squared modulus. Thus
$$
 \sum_\xi |F(\xi)|^4-\int |Z|^4
 \le \int |Z|^2 |W|^2
 \le \frac1p\sum_{\xi\ne\eta}|F(\xi)|^2|F(\eta)|^2
 \le \frac{\delta^2}p,
$$
using orthogonality in $x$. The same orthogonality gives $\int |Z|^2\overline Z W=0$ and $\int |Z|^2+\int |W|^2=\delta$. For complex numbers $z,w$,
$$
 |z+w|^4\ge |z|^4+4|z|^2\Re(\overline z w)+\tfrac13 |w|^4.
$$
Indeed the remainder after the first two terms on the right is $2|z|^2|w|^2+(2\Re(\overline z w)+|w|^2)^2$. Apply (1) to deduce $\int |W|^4\ll\delta^2 p^{-1/4}$. Cauchy–Schwarz applied to each term of $(Z+W)^3-Z^3$ now yields
$$
 \int |R^3-Z^3|\ll\delta^{3/2}p^{-1/8}.
$$
Finally the total expected sum of $|F|^3$ over omitted terms is at most $\sqrt{\delta\cdot\delta^2/p}$ by Cauchy–Schwarz. This proves (4).

## 4. Applying the estimate to a cubic

Take $V=k^3$ and write $P=P_3+P_2+P_1+P_0$ in homogeneous parts. Let $B$ be the projection of the cap to $V$ and $f={\bf1}_B$. We can assume $\delta\ge p^{-1/2}$ since the claimed bound is immediate at smaller densities.

If $P_3=0$, there is a nonzero vector $v$ with $P_2(v)=0$ by Chevalley–Warning. The graph is affine on every line of direction $v$, so $|B|\le 2p^2$. Suppose henceforth that $P_3\ne0$. Call $v$ good if $P_3(v)\ne0$. The proportion of good vectors is at least $1-3/p$ by the polynomial zero bound. For such $v$ set
$$
 \tau(x,v)=-\frac{\nabla P_3(v)\cdot x+P_2(v)}{P_3(v)}.
$$
For distinct $a,b,c$ the three graph points above $x+av,x+bv,x+cv$ are collinear if and only if $a+b+c=\tau(x,v)$. In fact subtracting the affine interpolant through the first two values from $P(x+tv)$ leaves a cubic with unchanged top two coefficients. Vieta's formula gives the third root.

Choose $c=\tau(x,v)-a-b$. For each good $v$ at most $3p$ pairs $(a,b)$ have a repeated label. The cap condition and Fourier inversion give
$$
 \begin{split}
 \frac3p&\ge \mathbb E_{x,v}{\bf1}_{v\ \mathrm{good}}\,
   \mathbb E_{a,b}f(x+av)f(x+bv)f(x+cv)\\
 &=\mathbb E_{x,v}{\bf1}_{v\ \mathrm{good}}
      \sum_h R(x,v,h)^3\psi(h\tau(x,v)).
 \end{split}
$$
Only good vectors are used, so one may set $\tau=0$ elsewhere. By (4) the zero frequency contributes $\delta^3\Pr(v\ \mathrm{good})$. For $\xi\ne0$ the average in $x$ vanishes unless
$$
 3P_3(v)\xi=(\xi\cdot v)\nabla P_3(v). \tag{5}
$$
If (5) is not a polynomial identity, its probability is at most $3/p$. If it is an identity, choose linear coordinates in which $\xi\cdot v=v_1$. Then the other two partial derivatives of $P_3$ vanish identically, hence $P_3(v)=a v_1^3$ for $a\ne0$ since $p>3$.

In these coordinates, if $P_2$ vanishes on $v_1=0$, it is divisible by $v_1$. The graph is affine on each layer of fixed first coordinate and we again have $|B|\le 2p^2$ by partitioning into lines. Otherwise, conditional on a good vector, the remaining phase has average
$$
 \mathbb E_{u,w\in k}\psi(-P_2(1,u,w)/a).
$$
Its modulus is at most $p^{-1/2}$ by the one-variable quadratic Gauss sum after choosing a direction in the $(u,w)$-plane where the quadratic part is nonzero. The Gauss sum bound follows by squaring its modulus and averaging first over the original variable for each fixed difference.

Thus outside the cases already settled, the total contribution in modulus from all nonzero frequencies is at most $(3/p+p^{-1/2})\delta^{3/2}$, since $\sum|F|^3\le\delta^{3/2}$. We get
$$
 (1-3/p)\delta^3\le 3/p+O(\delta^{3/2}p^{-1/8}).
$$
Consequently $\delta\ll p^{-1/12}$, or $|B|\ll p^{35/12}$, as claimed. $\square$

The argument needs both an affine projection for which the entire cap lies on a single cubic graph and a sufficiently large density in that projection. The target in Green 68 would bound all caps by $O_\varepsilon(p^{2+\varepsilon})$ for every fixed $\varepsilon>0$.
