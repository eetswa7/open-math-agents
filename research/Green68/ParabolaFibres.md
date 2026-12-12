# Parallel parabola fibres in four-dimensional caps

**Research note, 12 December 2026.** This is an informal partial result on Green's Problem 68. Let $k=\mathbb F_p$ for an odd prime $p$ and let $\chi$ be its quadratic character, with $\chi(0)=0$. A cap meets every affine line in at most two points.

## 1. The bound

Fix $d\in k^\times$, a set $B\subset k^2$, any function $g:B\to k$, and sets $T_x\subset k$ with $|T_x|>2p/3$. If
$$
 A=\{(x,s,g(x)+d s^2): x\in B,\ s\in T_x\}
$$
is a cap, then
$$
 |B|\ll p^{9/5},\qquad |A|\ll p^{14/5}.
$$
The constants are absolute. No degree hypothesis on $g$ is needed. In a cap with fibres of varying sizes this bounds the contribution from all fibres above the specified threshold.

The key estimate concerns **any** graph cap $C=\{(x,g(x)):x\in B\}$ in $k^3$, with $n=|B|$. Let $\mathcal T$ consist of all ordered triples of distinct points $x,y,z$ of $B$ with $z=(1-t)x+ty$, where $t\in k\setminus\{0,1\}$ is determined by the triple. Put
$$
 \Delta(x,y,z)=(1-t)g(x)+t g(y)-g(z).
$$
We will prove the signed bound
$$
 \left|\sum_{(x,y,z)\in\mathcal T}\chi(t(1-t)\Delta(x,y,z))\right|
 \ll p^{5/4} n^{7/4}. \tag{1}
$$

Indeed, in the setting of the first assertion, a triple lifts to a collinear triple if and only if there exist $u\in T_x$, $v\in T_y$, $(1-t)u+tv\in T_z$ satisfying
$$
 \Delta+d\,t(1-t)(u-v)^2=0.
$$
For every prescribed difference $r=u-v$, there are $p$ choices before imposing the three membership conditions. Each condition excludes fewer than $p/3$. Consequently $\Delta\ne0$ (so $C$ is a cap), and each term in (1) equals $-\chi(-d)$. If $n\ge4p$, the number of triples is at least $n^3/(4p)$. To see this, each of the $p+1$ directions partitions $B$ among $p$ lines. A line of size $m$ contributes at least $(m-2)_+^3$, and Jensen's inequality applies. Thus $n^3/p\ll p^{5/4} n^{7/4}$, which proves the assertion. Smaller $n$ already satisfies the bound.

## 2. Dual character sums

Assume $n>0$. For an affine function $L(x)=a\cdot x+c$ on $k^2$, identified with $(a,c)\in k^3$, put
$$
 S_L=\sum_{x\in B}\chi(g(x)-L(x)).
$$
We use the elementary identity
$$
 \sum_{b\in k}\chi((b-r)(b-s))=p{\bf1}_{r=s}-1.
$$
For distinct $r,s$ this follows by summing $\chi((b-r)/(b-s))$ away from $b=s$. Distinct points impose independent conditions on $L$. Hence
$$
 W=\sum_L S_L^2=p^2(p-1)n.
$$
In the cubic moment, repeated points and noncollinear triples give zero by independence and centering. For a triple in $\mathcal T$ write $u=g(x)-L(x)$ and $v=g(y)-L(y)$. Its contribution is
$$
 \begin{split}
 p\sum_{u,v}\chi\big(uv((1-t)u+tv-\Delta)\big)
 &=p\,\chi(t(1-t))\sum_{w}\chi(w-\Delta)
                   \sum_{b}\chi(b(w-b))\\
 &=p^2\chi(t(1-t)\Delta).
 \end{split}
$$
Thus the sum in (1) is $p^{-2}\sum_L S_L^3$.

Give the affine functions probability weights $\mu_L=S_L^2/W$. For every affine plane $\Pi$ in this parameter space we have
$$
 \mu(\Pi)\le 4/(p-1). \tag{2}
$$
First consider a plane given by $L(x_0)=h_0$. Write $L(x)=h_0+a\cdot(x-x_0)$, and expand the second moment in $a$. Pairs with independent vectors $x-x_0,y-x_0$ give zero. If exactly one of the vectors vanishes the contribution is zero as well. Among nonzero proportional vectors the contribution has modulus at most $p$ unless $(x,g(x)),(y,g(y))$ are on the same line through $(x_0,h_0)$, in which case it is at most $p^2$. There are at most $pn$ ordered proportional pairs and at most $2n$ on such three-dimensional lines by the cap condition. The possible pair $x=y=x_0$ costs at most $p^2$. This proves $\sum_{L\in\Pi} S_L^2\le4p^2 n$.

Every remaining plane has $a=a_0+b v$ for a fixed $v\ne0$, with $b,c$ free. Only pairs with $v\cdot x=v\cdot y$ contribute. For each $x$ there are at most two $y$ satisfying also $g(x)-a_0\cdot x=g(y)-a_0\cdot y$, by the cap property on the intersection line of the two corresponding planes. Their contribution is at most $p^2$ per pair. Other pairs with equal $v$-projection have contribution $-p$. This proves (2) in the other case.

## 3. A fourth moment using the plane bound

Define
$$
 H(x,s)=\sum_L \mu_L\chi(s-L(x)).
$$
We claim
$$
 \mathbb E_{x\in k^2,s\in k}|H(x,s)|^4\ll p^{-2}. \tag{3}
$$
Sample $L_1,\ldots,L_4$ independently with law $\mu$, and write $a_i$ for their slopes. If the four slopes lie on an affine line, bound the absolute correlation by one. This event has probability $O(p^{-2})$. In fact, if there are two different slopes we may first specify their two indices in at most six ways. The other two parameters must lie in the plane over their line, so use (2) twice. If all coincide, three parameters must lie over a single slope, which costs $O(p^{-3})$.

Otherwise permute the indices so $a_1,a_2,a_3$ are noncollinear. The variables $u_i=s-L_i(x)$ for $i=1,2,3$ are independent uniform field elements. Write $u_4=\sum_{i=1}^3 b_i u_i+c'$, with $\sum b_i=1$. If one $b_i$ is zero the correlation vanishes. If all are nonzero it has modulus at most $p^{-2}$ for $c'\ne0$ and at most $p^{-1}$ for $c'=0$. For completeness, the unnormalized sum, after replacing $b_i u_i$ by $v_i$, has absolute value
$$
 \left|\sum_{v_1,v_2,v_3}\chi(v_1v_2v_3(v_1+v_2+v_3+c'))\right|
 =p\left|p{\bf1}_{c'=0}-1\right|.
$$
This follows by first summing over $v_1,v_2$ with their sum fixed and applying the elementary identity twice. The exceptional value $c'=0$ requires $L_4$ to lie in the affine plane spanned by $L_1,L_2,L_3$ in parameter space. Its probability is $O(1/p)$ by (2), summing over the four possible choices of the first triple. This proves (3).

Finally, Hölder's inequality gives
$$
 \left|\sum_L S_L^3\right|
 =W\left|\sum_{x\in B}H(x,g(x))\right|
 \le W n^{3/4}\left(\sum_{x,s}|H(x,s)|^4\right)^{1/4}
 \ll p^{13/4} n^{7/4}.
$$
Dividing by $p^2$ proves (1). $\square$
