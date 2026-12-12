# A power saving for arbitrary subsets of parallel parabolas

**Research draft, 12 December 2026.** This is an informal partial result for Green's Problem 68. The unrestricted problem is open. The proof uses the finite-field Szemerédi–Trotter theorem of Lewko and the classical Weil bound for Kloosterman sums. All constants below are absolute.

## 1. The statement and the main idea

Write $k=\mathbb F_p$ for a prime field. Call a subset of an affine space a *cap* if every affine line contains at most two of its points.

**Theorem.** Let $g:k^2\to k$ be any function. If
$$
 A\subseteq \{(x,t,g(x)+t^2):x\in k^2,\ t\in k\}
$$
is a cap, then
$$
 |A|\ll p^{3-1/1000}.
$$
In particular no lower bound is required on the number of retained points on any one parabola. Scaling the last coordinate permits any common nonzero quadratic coefficient.

The proof uses a collection of hyperplanes meeting the cap in substantially fewer points than expected. We show that their incidence function on the graph has small variance about the ambient mean. Its average on the cap makes this impossible.

The main issue is that two hyperplanes determine a quadratic test on the base $k^2$ and many pairs can determine the same test. A fourth-moment comparison isolates single large character sums on individual pencils. This gives enough precision to count pairs, provided we first handle hyperplanes that differ by translation along the parabolas.

We may assume $p$ is sufficiently large. Set $K=p^{1/1000}$ and suppose that $|A|\ge p^3/K$. Discard all fibres of size less than $p/(2K)$. Write $A$ for the remainder, $m=|A|$, $B$ for its base and $n=|B|$. Thus $p^3/(2K)\le m\le p^3$. Let $C=\{(x,g(x)):x\in B\}$.

We will need two simple restrictions. Every line in $k^3$ meets $C$ in at most $4K$ points, by fixing $t$ and counting on each of $p$ lifted lines. More generally on any affine base line $x=x_0+r v$, $v\ne0$, one has
$$
 \#\{r:x\in B,\ g(x)=q_0+q_1r-d^2 r^2\}\le 4K \qquad(d\in k). \tag{1}
$$
In fact, at $t=dr+s$ the last coordinate on these points is affine in $r$ for each fixed $s$. The $p$ choices of $s$ therefore account for at most $2p$ cap points.

## 2. Many deficient hyperplanes

Use parameters $i=(a,b,c)\in k^2\times k\times k$ and hyperplanes
$$
 H_i:\ z=a\cdot x+2bt+c,\qquad
 L_i(x)=a\cdot x+c+b^2.
$$
On the full graph the condition for membership in $H_i$ is $(t-b)^2=L_i(x)-g(x)$. Put $S_i=|H_i\cap A|-m/p$. Throughout, $\mathbb E$ uses uniform probability on the indicated finite set, and subscript-free sums use counting measure.

The projected points $(x,t)$ of $A$ are distinct. For uniform $i$, the events of incidence at two different points are pairwise independent, so $\mathbb E_i S_i^2\le m/p$. For a triple of distinct projected points, the centered third moment of its three incidence indicators is zero unless they are collinear. When they are, simultaneous incidence is impossible by the cap property, so the moment is $-1/p^3$. Terms with exactly two identical indices vanish and those with all three equal cost $O(m/p)$ in total.

There are $\gg m^3/p^2$ ordered triples of distinct collinear projected points. Indeed for each of $p^2+p+1$ directions, sum the convex lower bound $(r-2)_+^3$ for the triple count on a line of occupancy $r$, over the $p^2$ parallel lines. It follows that
$$
 \mathbb E_i S_i^3\le -c_0 m^3/p^5
$$
for some $c_0>0$ and sufficiently large $p$. The contribution in absolute value from negative $S_i$ of magnitude at most $c_0 m^2/(2p^4)$ is at most $c_0 m^3/(2p^5)$ by the second moment. Since $-S_i\le m/p$, we obtain a set $\mathcal S$ of $\asymp p^2$ different parameters with
$$
 S_i\le -c_1 p^2/K^2 \quad(i\in\mathcal S). \tag{2}
$$
We may keep just a fixed small multiple of $p^2$ such parameters.

### Two concentration estimates

Every affine hyperplane of parameter space contains $O(pK^4)$ members of $\mathcal S$. Indeed, condition $i$ to lie in such a hyperplane, given by a nonzero normal vector $q$ and a constant $h$. The equation for an individual cap point is $i\cdot(x_1,x_2,2t,1)=z$. There is at most one projected point whose normal is proportional to $q$. Its centered event is constant and all others have mean zero. Two nonconstant events are independent unless their normals are dependent modulo $q$. In the dependent case the covariance is nonpositive unless the two equations together with $i\cdot q=h$ are consistent. Consistency means their augmented vectors $(x_1,x_2,2t,1,z)$ are collinear projectively with $(q,h)$. For each first point of nonconstant event there is at most one different second point of this kind since $A$ is a cap, including for a pole at infinity. Each covariance is at most $1/p$. Thus the conditional second moment is $O(m/p+1)$. Applying (2) gives the bound.

For every affine plane $\Pi$ in the three-dimensional space of functions $L$ we also have
$$
 |\{i\in\mathcal S:L_i\in\Pi\}|\ll p^{3/2}K^4. \tag{3}
$$
When $\Pi$ restricts just the slope $a$ we have the better $O(pK^4)$ bound above. Otherwise write $\Pi$ as $L(x_0)=h_0$. Average $S_i^2$ over the $p^3$ choices of $a,b$ with $L_i\in\Pi$. The contribution to $S_i$ from the fibre at $x_0$ is bounded by two, by the squared equation. For other fibres, condition first on $b$. Pairs with independent vectors $x-x_0,y-x_0$ have zero covariance. When $y=x$, different $t$ give simultaneous incidence for just one $b$, hence zero covariance after averaging. Equal points cost at most $m/p$ in total.

For $y-x_0=r(x-x_0)$ with $r\ne0,1$, a pair of parameters $t,u$ has averaged covariance
$$
 p^{-2}\chi\big(r(t-u)^2-(1-r)\{g(y)-h_0-r(g(x)-h_0)\}\big),
$$
where $\chi$ is the quadratic character extended by zero. This follows by counting $b$ in
$(u-b)^2+g(y)-h_0=r((t-b)^2+g(x)-h_0)$.
If the term in braces vanishes, the sum over the two fibres costs at most one in absolute value. There are at most $4Kn$ such ordered pairs of base points by the line bound for $C$. For each of the other $O(p^3)$ pairs the cost after summing over the two fibres is $O(p^{-1/2})$. Indeed the convolution matrix with entries $\chi(r(t-u)^2+D)$, $rD\ne0$, has operator norm at most $2\sqrt p$ by the Kloosterman sum bound, and the two indicators have Euclidean norms at most $\sqrt p$. To see the operator estimate, diagonalize by the additive characters, expand $\chi$ using a quadratic Gauss sum and complete the square. The resulting eigenvalue at frequency $j$ is
$\chi(r)\sum_{v\ne0} e_p(Dv-j^2/(4rv))$, where $e_p(u)=\exp(2\pi i u/p)$.
This proves a conditional second moment $O(p^{5/2}+Kp^2)$ and hence (3).

## 3. Fourier coefficients along a parabola

For any subset $\Sigma\subset\mathcal S$ with $|\Sigma|\asymp p^2$, define
$$
 J(x,t)=\mathbb E_{i\in\Sigma}\big(p{\bf1}_{(t-b_i)^2=L_i(x)-g(x)}-1\big).
$$
By (2), pairing with the indicator of the projected $A$ in $k^3$ and applying Cauchy–Schwarz yields
$$
 \mathbb E_{x,t}{\bf1}_B(x)|J(x,t)|^2\gg K^{-4}. \tag{4}
$$

We give a Fourier bound valid for all such $\Sigma$. Let $\nu$ be the probability law of $L_i$ under uniform $i\in\Sigma$. Put
$$
 K_j(u)=\sum_{r^2=u}e_p(-jr)-{\bf1}_{j=0},\qquad
 w_L(j)=\mathbb E_{i\in\Sigma:L_i=L} e_p(-jb_i).
$$
For zero $j$ the kernel is $\chi$, and all kernels are real, centered and bounded by two. The normalized Fourier coefficient of $J(x,\cdot)$ at $j$ is
$$
 H_j(x,g(x)),\qquad H_j(x,s)=\sum_L \nu(L)w_L(j) K_j(L(x)-s).
$$
Write $q_j=\sum_L\nu(L)|w_L(j)|^2$. We claim
$$
 \mathbb E_{x,s}|H_j(x,s)|^4\ll K^8 p^{-3/2}q_j^2. \tag{5}
$$

To prove this sample four parameters independently with law $\nu$. A line of slopes has mass at most $B_0\ll K^4/p$, by the first concentration estimate. An affine plane of functions has mass at most $B_1\ll K^4/\sqrt p$ by (3). In expanding the fourth moment we may bound the coefficients on a quadruple by the product of the four $|w_L(j)|$.

If the slopes are collinear, tuples with three equal slopes and one different have zero correlation by independence and centering. For all other collinear tuples we can split the indices into two pairs each with distinct slopes, or all slopes coincide. Given either pair, the probability that the other pair lies on the prescribed line of slopes is at most $B_0^2$ (for four equal take the single prescribed slope). Using $|w_1w_2w_3w_4|\le(|w_1w_2|^2+|w_3w_4|^2)/2$ after the split, the total cost is $O(B_0^2 q_j^2)$, including all possible splits.

Otherwise any three noncollinear slopes give three independent uniform evaluations $L_i(x)-s$. A dependence among the four linear parts with a coefficient zero gives zero correlation by centering. For a relation with all four coefficients $d_i$ nonzero, any three slopes are noncollinear. The correlation is bounded by $O(1/p)$, improving to $O(p^{-3/2})$ unless the four parameters $L_i$ are coplanar. Indeed the normalized transform of $K_j$ at nonzero frequency $v$ is
$$
 p^{-1}\sum_r e_p(-vr^2-jr)
 =p^{-1}G\,\chi(-v)e_p(j^2/(4v)),\qquad G=\sum_r e_p(r^2).
$$
At zero frequency it vanishes. Fourier inversion forces the frequencies to be $v d_i$ for a common $v\ne0$. Thus the absolute correlation is
$$
 p^{-2}\left|\sum_{v\ne0} e_p\left(v\sum_i d_i L_i(0)+
             \frac{j^2}{4v}\sum_i d_i^{-1}\right)\right|.
$$
Apply the ordinary Kloosterman bound unless $\sum_i d_i L_i(0)=0$, exactly coplanarity. Given either of two disjoint pairs of parameters, the remaining pair produces this exception with probability at most $B_1$ by exposing one more parameter and using the required noncollinearity. The same product inequality bounds the exceptional cost by $O(B_1 q_j^2/p)$. Other terms cost $O(p^{-3/2}q_j^2)$ by Cauchy–Schwarz. This proves (5). The bound for $j=0$ remains true with arbitrary weights of modulus at most one in place of $w_L(0)$, taking $q_0=1$ on the right.

Two consequences will be useful. First, write
$$
 S(L)=\sum_{x\in B}\chi(g(x)-L(x)).
$$
Choosing signs as weights at $j=0$ and using Hölder on the graph of $g$ gives
$$
 \mathbb E_{i\in\Sigma}|S(L_i)|/p^2\ll K^2 p^{-1/8}. \tag{6}
$$
Second, split $\mathcal S$ into two sets by whether the multiplicity of $L_i$ in $\mathcal S$ is greater than $p^{0.84}$, keeping a whole class of equal functions together. If the high-multiplicity set is at least half of $\mathcal S$, use it as $\Sigma$. For fixed $L$, the values of $b_i$ in its class are distinct. Parseval gives $\sum_j q_j\le p^{0.16}$. Parseval in $t$, Cauchy–Schwarz on the graph of $g$ and (5) yield
$$
 \mathbb E_{x,t}{\bf1}_B(x)|J(x,t)|^2
 \le\sum_j\big(p\mathbb E_{x,s}|H_j(x,s)|^4\big)^{1/2}
 \ll K^4 p^{-1/4+0.16}=o(K^{-4}).
$$
This contradicts (4). Henceforth use the other half as $\Sigma$, of size $M\asymp p^2$, with all multiplicities at most $p^{0.84}$.

## 4. Removing the largest individual character sum

For a polynomial $P$ on $k^2$ put
$$
 D(P)=\#\{x\in B:g(x)=P(x)\}-n/p.
$$
Take two independent uniform affine functions $U,V$ on $k^2$ and $P=U-V^2$. The individual tests in this section use uniform $U,V$, independently of $\Sigma$. Define
$$
 L_b=U+2b V+b^2,\qquad Y_b=\chi(-1) S(L_b)/p .
$$
The random functions $L_b$ are pairwise independent and uniform. Summing the character of $g(x)-P(x)-(V(x)+b)^2$ over $b$ gives the exact identity
$$
 D(P)=\sum_b Y_b .
$$
Each $Y_b$ is centered with $\mathbb E Y_b^2\le n/p^2\le1$ by independence of the values of an affine function at two different points. We will prove
$$
 \mathbb E D(P)^4\le\sum_b\mathbb E Y_b^4+O(Kp^2). \tag{7}
$$

Write $Z_x={\bf1}_{g(x)=P(x)}-1/p$. Consider four distinct base points $x_i$ with no three collinear and let $d_i$ be the coefficients of their unique affine dependence up to scale. Put $\Delta=\sum_i d_i g(x_i)$. Write $V(x)=v\cdot x+c$ and absorb the affine terms of $-V^2$ into the uniform $U$. Conditional on $v$ any three incidences are independent. Writing $M_0=\sum_i d_i x_i x_i^t$, we find
$$
 \mathbb E \prod_i Z_{x_i}=p^{-3}\left(\Pr_v[v^t M_0 v=-\Delta]-1/p\right).
$$
The binary matrix $M_0$ is nonsingular with $\chi(-\det M_0)=\chi(\prod_i d_i)$. In coordinates $0,(1,0),(0,1),(u,w)$ take $d=(u+w-1,-u,-w,1)$, giving determinant $uw(1-u-w)$. A change of coordinates or scaling does not affect the character identity. A nonsingular binary quadratic form takes a value $h$ exactly $p+\chi(-\det M_0)(p{\bf1}_{h=0}-1)$ times, by completing squares. Thus
$$
 \mathbb E\prod_i Z_{x_i}
 =p^{-5}\chi\left(\prod_i d_i\right)(p{\bf1}_{\Delta=0}-1)
 =p^{-3}\mathbb E_L\prod_i\chi(g(x_i)-L(x_i)). \tag{8}
$$
For the last equality scale the four arguments by $d_i$. They become uniform subject to their sum being $\Delta$. Convolving twice in pairs uses $\sum_t\chi(t(u-t))=\chi(-1)(p{\bf1}_{u=0}-1)$.

For exactly three collinear among four distinct points, both sides vanish by independence of the fourth evaluation. For four distinct collinear base points the simultaneous event has probability at most $2/p^3$, since any three matches fix the square of the slope of $V$ on their line and the two coefficients of the restriction of $U$ conditional on $V$. By (1) at most $O(Kp^5)$ ordered quadruples can match, since the first three determine the quadratic and there are $O(p^5)$ choices of those three. Terms in the expansion with fewer than four indicators cost $O(p^{-4})$ per quadruple, by the same three-point bound. This contributes $O(Kp^2)$ in total on the left. On the character side of (8) we only need a lower bound on the sum over distinct collinear points. Adding repeated indices on each line gives a nonnegative fourth moment, and deleting them costs $O(p^3)$ per line before the factor $p^{-3}$. Thus the total is bounded below by $-O(p^2)$.

Globally, terms with repeated indices on the character side cost $O(p^2)$ after scaling. There are $O(p^5)$ possibly nonzero terms since those with three noncollinear points and one repeated vanish. On the left, the terms with at most two distinct points cost $O(n/p+n^2/p^2)$ by pairwise independence. For exactly three distinct points only collinear ones can contribute and the three-point bound gives $O(p^{-3})$ each. Summing proves (7), since $\sum_b\mathbb E Y_b^4=p^{-3}\mathbb E_L S(L)^4$.

Set $W=\sum_b Y_b^3$ and let $Z$ be its real cube root. Then $\mathbb E D(P)W=\sum_b\mathbb E Y_b^4$ by pairwise independence. Also
$$
 \mathbb E Z^4\le\mathbb E\left(\sum_b Y_b^2\right)^2
 \le\sum_b\mathbb E Y_b^4+p^2.
$$
The elementary inequality $x^4+3z^4-4xz^3\ge(x-z)^4/3$ and (7) now give $\mathbb E|D(P)-Z|^4\ll Kp^2$. If $b_*$ maximizes $|Y_b|$, then
$$
 (|Z|-|Y_{b_*}|)_+^4
 \le\left(\sum_{b\ne b_*}Y_b^2\right)^2
 \le 2\sum_{b\ne c}Y_b^2Y_c^2,
$$
where the last sum is ordered. Thus
$$
 \mathbb E\left(|D(P)|-\max_b |S(L_b)|/p\right)_+^4\ll Kp^2. \tag{9}
$$

For nonconstant $V$, write $P=L_0-(v\cdot x)^2$ with $v\ne0$. It determines $v$ up to sign and $L_0$ uniquely. The set of $L_b$ is the parabola in the parameter space of affine functions
$$
 \Gamma_P=\{ L_0+2r\,v\cdot x+r^2:r\in k\}.
$$
Each such $P$ has exactly $2p$ representations $(U,V)$. Define
$$
 R(P)=\left(|D(P)|-\max_{L\in\Gamma_P}|S(L)|/p\right)_+ .
$$
Summing (9) over all $p^6$ pairs and using the multiplicity gives
$$
 \sum_{P:\,v\ne0}R(P)^4\ll Kp^7 . \tag{10}
$$

## 5. Counting pairs of hyperplanes

Take two independent uniform parameters $i,j\in\Sigma$. We estimate
$$
 \mathbb E_{x,t}{\bf1}_B(x)(1+J(x,t))^2
 =\mathbb E_{i,j}\frac{1}{p}
 \#\{(x,t):x\in B,\ (x,t,g(x)+t^2)\in H_i\cap H_j\}. \tag{11}
$$
The diagonal costs $O(p/M)$ since a single hyperplane gives at most two values of $t$ per base point. With $b_i=b_j$ but $i\ne j$, at most $p$ base points and two values of $t$ per point are possible. This costs $O(K^4/p)$ by hyperplane concentration.

If $b_i\ne b_j$, write the line joining the two parameters in the form $a\cdot x+c=U(x)+2b V(x)$ as $b$ varies, for fixed affine $U,V$. At simultaneous incidence $t=-V(x)$ and $g(x)=P(x)=U(x)-V(x)^2$. Thus the summand in (11) equals $n/p^2+D(P)/p$. Every such $P$ has $|D(P)|\ll Kp$ by (1) on parallel lines. Equal slopes $a_i=a_j$ occur with probability $O(K^4/p)$, so we can discard these as well at error $O(K^5/p)$. For the remaining pairs $V$ is nonconstant and both $L_i,L_j$ belong to $\Gamma_P$.

### 5.1. Lines carrying many parameters

Put $T=p^{0.02}$. We may discard with probability $O(p^{-0.02})$ all pairs whose joining line has more than $T$ points of $\Sigma$.

For details, write $B_0'=C_0 pK^4$ for the upper bound on the cardinality in any affine hyperplane, with $C_0$ an absolute constant. Slice by all affine hyperplanes $H$ of $k^4$ and write $m_H=|\Sigma\cap H|$. On each slice a generic linear projection into a plane over an infinite extension of $k$ preserves distinctness of the finitely many points and their joining lines. Indeed each unwanted equality is avoided by a nonzero polynomial condition on the coefficients. By M. Lewko, [*A Szemerédi–Trotter Theorem in Arbitrary Fields*](https://arxiv.org/abs/2609.27023), Theorem 1, the number of incidences of $m_H$ points and $l$ lines is at most
$$
 3(m_H l)^{2/3}+m_H+l+2m_H l/p .
$$
For $s\ge T$ we have $s\gg m_H/p$ with ratio tending to infinity. Therefore at most $O(m_H^2/s^3+m_H/s)$ lines on this slice contain at least $s$ points. A line belongs to $p^2+p+1$ hyperplanes, and $\sum_H m_H\ll p^5$, $\sum_H m_H^2\ll p^6$ by counting single points and pairs. It follows that lines containing between $s$ and $2s$ points account for $O(p^4/s+p^3s)$ ordered pairs. Sum dyadically from $T$ to $p^{0.7}$.

For still richer lines, repeatedly choose a nonzero polynomial of least degree vanishing on the current subset of $\Sigma$. Its degree is $O(\sqrt p)<p^{0.7}/2$ by counting monomials in four variables. At some current point its gradient is nonzero, since otherwise a nonzero partial derivative would contradict minimality. Every line through that point still containing at least $p^{0.7}/2$ points is in the zero set by the root bound, hence lies in the tangent hyperplane. Charge the pairs of that point with all its remaining partners on these lines and then delete the point. At most $B_0'$ charges occur at each deletion. Each line with initially at least $p^{0.7}$ points has at least a constant proportion of its pairs charged before it falls below the threshold. Hence these lines cost $O(M B_0')$ pairs. This proves the assertion.

Call the remaining pairs *eligible*, so they have distinct slopes, distinct $b$ and at most $T$ points on their joining line.

### 5.2. Multiplicity of a quadratic test

For one polynomial $P$ as in (10), the number of eligible ordered pairs determining it is at most $2T$ times the number of $i\in\Sigma$ with $L_i\in\Gamma_P$. Indeed for fixed $i$ the vector $v$ is determined up to sign. Once a sign is chosen, $L_i=P+(V+b_i)^2$ fixes the constant term of $V$ as well, hence fixes $U$ and the parameter line through $i$. That line has at most $T$ members for an eligible pair.

We may discard all polynomials of eligible multiplicity greater than $p^{0.96}$. To see this, group them by their line of slopes in $k^2$. In each group the total number of available $i$ is at most $B_0'$. Each discarded polynomial requires at least $D_0=p^{0.94}/2$ such indices. Two distinct parabolas in the group meet in at most two points, since in the common slope coordinate they are graphs of distinct univariate quadratics. They are distinct because the slope coordinate gives the leading coefficient, vertex and constant of the quadratic in parameter space, recovering $v$ up to sign and $L_0$. Hence at most $2p^{0.84}$ indices are shared.

If there are $r$ discarded polynomials in one group, with $I$ incidences to available indices, Cauchy–Schwarz gives
$$
 I\ge rD_0,\qquad I^2\le B_0'(I+2p^{0.84}r^2).
$$
As $B_0' p^{0.84}=o(D_0^2)$ this gives $I\le 2 B_0'$. Over $p(p+1)$ slope lines the discarded pairs thus have probability $O(p^2 T B_0'/M^2)=O(p^{-0.976})$.

For the remaining pairs the expected contribution of $R(P)/p$, with discarded pairs set to zero, is by (10) and Hölder at most
$$
 \frac1p\left(\frac{p^{0.96}}{M^2}\sum_P R(P)^4\right)^{1/4}
 \ll (K p^{-0.04})^{1/4}=o(K^{-4}). \tag{12}
$$

### 5.3. Large individual sums on a pencil

There are at most $O(p^{1.08})$ exceptional functions $L$ with $|S(L)|>p^{1.96}$, by $\sum_L S(L)^2\le p^3 n$. By (6) either endpoint $L_i,L_j$ is exceptional with probability $O(p^{0.04}K^2p^{-1/8})$. We show that the probability of any other exceptional function on $\Gamma_P$ for eligible pairs is $O(p^{-0.2})$.

Fix an exceptional $L(x)=a_0\cdot x+c_0$ and a slope line through $a_0$. Use a coordinate $u$ on the line with origin $a_0$. We can suppose $u_i,u_j\ne0$, since $\Gamma_P$ has a unique function at each of its slopes. In the three-dimensional coordinates $(u,b,c)$ the line joining the parameters must meet the curve $(0,b,c_0-b^2)$. For $u\ne0$ make the projective change of coordinates
$$
 X=(1/u,b/u,(c-c_0)/u).
$$
The meeting condition becomes
$$
 Q(X_i-X_j)=0,\qquad Q(X)=X_1 X_3+X_2^2,
$$
by linear interpolation to $u=0$.

On the at most $B_0'$ transformed points join just those eligible pairs satisfying this equation. Three different vertices have at most $T+2$ common neighbors. Indeed all such neighbors are in three translated null cones. For three noncollinear vertices, subtraction leaves two independent affine linear equations by nonsingularity, hence a line. A line contained in all three cones would have a null direction and every vertex would lie on this line. This follows since two orthogonal null vectors for a nonsingular ternary form are proportional, as a totally isotropic plane is impossible. Thus at most two points remain. For three collinear vertices a common neighbor would make the quadratic in the line parameter vanish at three distinct inputs, so the entire line is in its cone. The same null-vector property puts the neighbor on the line, and eligibility bounds the number by $T$, since the change of coordinates preserves collinearity.

Counting ordered triples of different neighbors and using convexity, the number of ordered edges is $O(T^{1/3}(B_0')^{5/3}+B_0')$. Summing over the exceptional functions and the $p+1$ lines through each slope, and dividing by $M^2$, gives
$$
 O\left(p^{1.08}p\, T^{1/3}(B_0')^{5/3}/M^2\right)
 = O(p^{-0.2}).
$$
This proves the asserted probability. All other pencils have $\max_{L\in\Gamma_P}|S(L)|/p^2\le p^{-0.04}$.

## 6. Conclusion

The discarded pairs with different $b$ cost $o(K^{-4})$ in (11), since the summand is $O(K)$ by (1). Equations (9)–(12) and the exceptional-function bound give
$$
 \mathbb E_{x,t}{\bf1}_B(x)(1+J(x,t))^2\le n/p^2+o(K^{-4}).
$$
The linear term is controlled by (6), since
$$
 |\mathbb E_{x,t}{\bf1}_B(x)J(x,t)|
 \le\mathbb E_{i\in\Sigma}|S(L_i)|/p^2\ll K^2 p^{-1/8}.
$$
Subtracting the constant and linear terms contradicts (4). This proves the theorem. $\square$

The argument requires a common parabola direction and common quadratic coefficient. It gives neither the exponent $2+o(1)$ nor a bound on a cap with entirely unrestricted two-dimensional fibres.
