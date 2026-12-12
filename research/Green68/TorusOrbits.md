# Caps over monomial curves and conics with varying radii

**Research draft, 12 December 2026.** This is an informal result for a family of caps in dimension four. The general question of Green remains open. The two external analytic estimates used here are Lewko's point-line incidence bound and Fu's theorem on twisted exponential sums, together with standard facts about weights and the trace formula.

## 1. Statement

Let $k=\mathbb F_p$ for a prime $p$. A cap in affine or projective space has at most two points on every line. Write an affine point as $(x,w)\in k^2\times k^2$. Fix an affine map $b_0:k^2\to k^2$.

**Theorem.** Suppose that $A$ is a cap and that, for each $x$, the allowed values of $w-b_0(x)$ lie in one of the following families, using the same type throughout.

1. A level $Q(w-b_0(x))=R_x$ of a fixed nonsingular binary quadratic form, with arbitrary $R_x\ne0$.
2. A curve parametrized by $(c_x t^a,d_x t^b)$, $t\in k^*$, with fixed distinct nonzero coprime integer exponents $a,b$ and arbitrary nonzero $c_x,d_x$.

Arbitrary subsets of the allowed values may be retained. Then
$$
 |A|\ll p^{3-1/1000}.
$$
The constant is absolute in the first case and may depend on the exponents in the second case. For example this covers circles with varying radii, as well as $w_2=g(x)w_1^d$ with variable nonzero $g$ and any fixed $d\ge2$. Allowing $w_1=0$ in this example adds at most $p^2$ points. Degenerate levels $R_x=0$ in the first case also add $O(p^2)$ points by the cap condition.

The proof uses an estimate for general sets of points in projective four-space with bounded line intersections. Sections 2 and 3 give this estimate and the other projective facts used below.

## 2. A fourth moment for arbitrary projective sets

Let $U\subset\mathbb P^4(k)$ have $n$ points and at most $B$ points on every projective line, $B\ge1$. In particular $n\ll Bp^3$ by the pencil of lines through one point. For a dual point $H$ and a dual line $\ell$, let $\Pi_\ell$ be the primal plane common to the hyperplanes on $\ell$. Set
$$
 Y_H=\frac{|U\cap H|-n/p}{p},\quad
 D_\ell=|U\cap\Pi_\ell|-n/p^2,\quad
 R_\ell=\left(|D_\ell|-\max_{H\in\ell}|Y_H|\right)_+.
$$
Then
$$
 D_\ell=\sum_{H\in\ell}Y_H,\qquad
 \sum_{\ell} R_\ell^4\ll B^4p^8 . \tag{1}
$$
Here and below summation over lines is over distinct projective lines. The first identity follows since any point off the plane lies in exactly one of the hyperplanes and each point of the plane lies in all $p+1$.

To prove the second assertion, write $C\subset k^5$ for the nonzero vectors representing $U$. Extend $Y$ to vectors $h\in(k^5)^*$, including zero, by
$$
 Y(h)=p^{-2}\sum_{z\in C}\psi(hz),\qquad
 \psi(t)=\exp(2\pi i t/p).
$$
These values are real, and agree with $Y_H$ on nonzero vectors by summing over scalar multiples. Sample independent uniform covectors $u,v$, with no rank condition. Fix a representative $s=(s_1,s_2)$ of each member of $\mathbb P^1(k)$. Write $Y_s=Y(s_1u+s_2v)$ and $D=\sum_s Y_s$. The $Y_s$ are pairwise independent and centered with second moment $(p-1)n/p^4\ll B$.

We claim
$$
 \mathbb E D^4\le \sum_s\mathbb E Y_s^4+O(B^4p^2). \tag{2}
$$
The terms of type $3+1$ vanish and those of type $2+2$ cost $O(B^2p^2)$. With at least three different labels $s_i$, orthogonality gives $p^{-8}$ times the number of $z_i\in C$ satisfying
$$
 \sum_i s_{i1}z_i=\sum_i s_{i2}z_i=0.
$$
All four vectors are then in a subspace of dimension at most two. In dimension one there are at most $np^2$ choices per label tuple, by choosing the ray and solving two independent scalar equations. These contribute $O(np^{-2})$ in total.

For type $2+1+1$ in dimension two, say the first label repeats. The last two vectors must be proportional, and both are fixed nonzero multiples of $z_1+z_2$. For fixed independent rays of $z_1,z_2$ there are at most $B$ choices for the ray of their sum and then at most $p-1$ scalar choices. This costs $O(p^3n^2 Bp/p^8)$ after summing over labels.

For four distinct labels in dimension two all four rays are distinct, since solving for two vectors in terms of the two others gives invertible linear combinations with no zero coefficient. There are at most $n^2B^2$ ordered ray tuples. Given the rays and the first three labels, there is at most one fourth label and there are at most $p-1$ simultaneous scalings. We spell this out.

Take projective representatives $r_i$ on the four rays. In the two-dimensional kernel of the matrix with columns $r_i$, choose a basis of row vectors and form the two-by-four matrix with those rows. Its columns $q_i$ are pairwise nonproportional, since every two complementary $r_i$ are independent. If $z_i=\lambda_i r_i$, then the matrix with columns $\lambda_i s_i$ is another basis matrix for this same kernel. The projective transformation sending $[q_i]$ to $[s_i]$ is determined by three labels; its linear representative is unique up to a scalar. This proves both bounds. Thus the contribution is $O(n^2 B^2 p^3p/p^8)$. This proves (2).

In fact, if $T_j$ denotes the number of ordered collinear $j$-tuples of distinct points of $U$, the exact identity is
$$
\begin{aligned}
 \frac{p^8}{p(p+1)(p-1)^2}\bigg(\mathbb E D^4-\sum_s\mathbb E Y_s^4\bigg)
 &=3n^2+6((p-2)n+T_3)\\
 &\quad +(p-2)(p-3)n+T_4 .
\end{aligned}
$$
For three labels the dependent-ray scalar count is $(p-1)(p-2)$ since the sum of the two vectors at the repeated label must be nonzero. For four distinct labels in dimension one it is $(p-1)(p-3)$ by removing the four coordinate lines in a two-dimensional kernel. In dimension two the choices counted above are attained for every collinear tuple and every assignment of the first three distinct labels in the four-label case. These counts together with the $2+2$ terms give the identity.

Let $Z$ be the real cube root of $\sum_s Y_s^3$. Pairwise independence gives
$$
 \mathbb E DZ^3=\sum_s\mathbb E Y_s^4,\qquad
 \mathbb E Z^4\le\mathbb E\left(\sum_sY_s^2\right)^2
 \le\sum_s\mathbb E Y_s^4+O(B^2p^2).
$$
Use $x^4+3z^4-4xz^3\ge(x-z)^4/3$ to obtain $\mathbb E|D-Z|^4\ll B^4p^2$. If $s_*$ maximizes $|Y_s|$, then
$$
 (|Z|-|Y_{s_*}|)_+^4
 \le \left(\sum_{s\ne s_*}Y_s^2\right)^2
 \le 2\sum_{s\ne t}Y_s^2Y_t^2 .
$$
The right side has expectation $O(B^2p^2)$. Conditioning now on independent $u,v$ in the linear algebra sense costs a bounded factor and gives a uniform dual line. There are $\asymp p^6$ lines, proving (1).


## 3. Deficient hyperplanes and their joining lines

Write $K=p^{1/1000}$. Suppose that $A$ is a projective cap of size $m\gg p^3/K$. It has size $O(p^3)$ by counting lines. There are $\gg p^2$ dual points $i$ such that
$$
 S_i=|H_i\cap A|-m/p\le -c p^2/K^2 \tag{3}
$$
for a fixed $c>0$. Moreover any dual hyperplane contains at most $O(pK^4)$ such points.

In fact, sample a uniform covector, including zero. For its kernel, the centered incidence indicators at any three different cap points are independent by the cap condition. Thus $\mathbb E S^2\le m/p$ and $\mathbb E S^3=O(m/p)$. Removing the zero covector subtracts $m^3(1-1/p)^3/p^5$ from the third moment before renormalizing. The resulting sum of the absolute cubes of negative deviations over projective dual points is $\gg m^3/p$. Those of magnitude below a sufficiently small multiple of $m^2/p^4$ contribute at most half by the second moment. Since $-S\le m/p$, (3) follows. Conditioning the random covector to kill one fixed ray, the corresponding point contributes at most one. On all other rays the centered indicators are pairwise uncorrelated unless their images in the quotient coincide projectively. There are at most two cap points per such image. This gives conditional second moment $O(1+m/p)$ and hence the hyperplane bound.

Let $\Sigma$ be any set of $M\asymp p^2$ such points. Put $T_0=p^{0.02}$. We will use
$$
 \Pr_{i,j\in\Sigma}\big[i\ne j,\ |\Sigma\cap ij|>T_0\big]\ll p^{-0.02}. \tag{4}
$$
Here $ij$ denotes their joining line, and ordered pairs are sampled independently. For the proof one can pass to an affine chart over an infinite field of characteristic $p$ containing $k$, preserving all these finitely many points and incidences. A generic projection to the plane over the same field preserves distinctness of the points and joining lines, by avoiding finitely many proper algebraic conditions.

First slice the original space by projective hyperplanes $H$ over $k$. For $m_H=|H\cap\Sigma|$, Lewko's [Theorem 1](https://arxiv.org/abs/2609.27023) bounds incidences on the projected slice with $l$ lines by $3(m_H l)^{2/3}+m_H+l+2m_H l/p$. Since $m_H\ll pK^4$, for $s\ge T_0$ the number of lines with at least $s$ points in this slice is $O(m_H^2/s^3+m_H/s)$. Count single points and pairs to get $\sum_H m_H\ll p^5$ and $\sum_H m_H^2\ll p^6$. Each line lies in $p^2+p+1$ hyperplanes. Lines of occupancy in $[s,2s)$ thus cost $O(p^4/s+p^3s)$ ordered pairs. Sum dyadically up to $p^{0.7}$.

For richer lines repeatedly choose a polynomial of least degree vanishing on the remaining points in an affine chart over the infinite extension. The degree is $O(\sqrt p)$ by counting monomials. At some remaining point the gradient is nonzero by minimality and the degree bound below the characteristic. Every line through this point with at least $p^{0.7}/2$ remaining points lies on the hypersurface and hence in its tangent hyperplane there. Delete the point, charging all its pairs on such lines. There are $O(pK^4)$ charges per deletion, as a hyperplane over the extension contains only rational points lying in a proper projective subspace over $k$ after returning to the original coordinates. Each initially rich line has a fixed proportion of its pairs charged. The bound $O(MpK^4)$ for these pairs completes (4).

## 4. Normalization and completion

Translate away the affine map. In the split case the acting group is $G=k^*$, of size $P=p-1$, with
$$
 \rho(t)=\operatorname{diag}(t^a,t^b).
$$
A split quadratic form is included by a linear change of coordinates and weights $(1,-1)$. The generic orbits have both coordinates nonzero. Up to common scalar multiplication there are $O_{a,b}(1)$ of them, since a ratio of coordinates changes by a power $t^{a-b}$. For a nonsplit quadratic form identify the plane with $k_2=\mathbb F_{p^2}$ so that the form is a multiple of the norm. Take $G$ to be the group of norm-one elements, $P=p+1$, acting by multiplication. It has two classes of nonzero orbits up to scalar multiplication. Over $k_2$ its action has weights $(1,-1)$. In both cases the action on each generic orbit is free, and the same facts apply on the dual plane, with the contragredient action.

Suppose $|A|\ge p^3/K$. Retain a largest class of equivalent orbits and discard all fibres of size less than $c_1 p/K$ for a sufficiently small fixed $c_1>0$. The remaining cap, still denoted by $A$, has $m\gg p^3/K$ points. In homogeneous coordinates absorb a scalar from each fibre into its base representative. Thus
$$
 A\subset U=\{[X:w]:X\in Z,\ w\in D\},\qquad D=\{\rho(t)w_0:t\in G\}
$$
with $Z\subset k^3$ consisting of $N\le p^2$ pairwise nonproportional nonzero vectors, and $w_0$ fixed and generic. We use $n=NP$ for the size of $U$.

Every projective line meets $U$ in $O(K)$ points. Indeed averaging the action on the last two coordinates sends each point of $U$ into $A$ with probability $\gg1/K$, and the transformed line contains at most two cap points. Consequently every affine line of $k^3$ meets $Z$ in $O(K)$ points by fixing $w=w_0$. In (1) we may use $B\ll K$. Every plane meets $U$ in $O(Kp)$ points. The deviations $|D_\ell|$ are therefore $O(Kp)$.

Use hyperplanes parametrized by projective pairs $[L:\beta]$ via $L(X)=\beta(w)$ with $L\in(k^3)^*$ and $\beta\in(k^2)^*$. Among the deficient points in (3) remove those with $L=0$ or nongeneric $\beta$, losing $O(pK^4)$ by the hyperplane bound. Fix a largest class of generic dual orbits up to scalars, and take $\asymp p^2$ of its deficient points as $\mathcal S$. Normalize each representative, making arbitrary choices if necessary, to have
$$
 \beta_i=\beta_0\rho(s_i)^{-1},\qquad s_i\in G
$$
for a fixed generic $\beta_0$. For any $\Sigma\subset\mathcal S$ of size $M\asymp p^2$ let
$$
 J(X,w)=\mathbb E_{i\in\Sigma}(p{\bf1}_{L_i(X)=\beta_i(w)}-1).
$$
It follows from (3) and Cauchy–Schwarz on the retained cap inside $U$ that
$$
 \mathbb E_{X\in Z,\,w\in D}|J(X,w)|^2\gg K^{-4}. \tag{5}
$$
Indeed the sum of $J$ on $A$ is at most $-cp^3/K^2$ and $mn\ll p^6$.


## 5. Two estimates on the orbit

Write $d(t)=\beta_0(\rho(t)w_0)$. After passing to a splitting field this is $A_0t^a+B_0t^b$ with $A_0B_0\ne0$. We take $p$ sufficiently large relative to the fixed exponents. Let $\mathcal C$ be the set of critical values of $d$ on the geometric multiplicative group, together with $0$. The nonzero elements of $\mathcal C$ are the values at the roots of $aA_0t^a+bB_0t^b=0$. In particular $|\mathcal C|=O(1)$ and every critical point has nonzero value.

Here is the precise exponential sum input. On a product of $r$ one-dimensional tori, let $F$ be a Laurent polynomial after splitting, defined as a function over $k$. Suppose the convex hull of zero and its exponent vectors has dimension $r$, and on each face not containing zero the sum of the terms on the face has no geometric critical point in the torus. For any product of group characters $\theta$, the sum of $\theta\psi(F)$ on rational points is $O(p^{r/2})$, with constant bounded in terms of the polytope. This follows from Lei Fu, [*Twisted Exponential Sums*, Theorem 0.1(i),(ii)](https://arxiv.org/abs/math/0607164), and the standard upper weight bound for compactly supported cohomology. In more detail, the character is realized by the rank-one summand of the Lang covering with the given trace. Over a splitting extension this is a Kummer sheaf, since the Lang map on our one-dimensional factors is geometrically a power map with exponent $p-1$ or $-p-1$. Over $\mathbb F_{p^2}$ these orders divide $p^2-1$. Fu's geometric assertions therefore give vanishing outside degree $r$ and dimension $r!$ times the polytope volume in that degree. The sheaf tensored with the additive Artin–Schreier sheaf has weight zero. The weight bound and the trace formula over $k$ give the stated estimate also for the nonsplit action.

### 5.1. Two evaluations

For $\lambda,c\in k^*$, unless $c=C'-\lambda C$ for some $C,C'\in\mathcal C$, one has, for every character $\theta$ of $G$,
$$
 \sum_{t,u\in G:\ d(u)-\lambda d(t)=c}\theta(u/t)
 ={\bf1}_{\theta=1}P^2/p+O(\sqrt p). \tag{6}
$$
Use additive orthogonality with variable $v$. The zero frequency gives the main term. For the others the phase $v(d(u)-\lambda d(t)-c)$ has three-dimensional polytope. Each face avoiding the origin is in the base at $v$-exponent one. An included singleton from either binomial makes the respective derivative nonzero. A face including both exponents of a binomial necessarily includes the constant term $-cv$, since a supporting linear functional then has zero component along that variable. At a critical point the $v$ derivative would now give the excluded relation, setting omitted values to zero. A face with only $-cv$ also has no critical point. Apply the input with $r=3$ and divide by $p$.

This gives the following concentration bound for our normalized parameters:
$$
 \#\{i\in\mathcal S:L_i\in\Lambda\}
 \ll\begin{cases}
 pK^4 &\text{for a linear plane }\Lambda,\\
 p^{3/2}K^4 &\text{for an affine plane }\Lambda .
 \end{cases} \tag{7}
$$
The first assertion is the dual hyperplane bound. For the second fix $L(X_0)=h\ne0$ and sample $L$ uniformly on this plane and $s$ uniformly in $G$, defining $\beta=\beta_0\rho(s)^{-1}$. Estimate the mean square of $S=|A\cap H|-m/p$. At most one $X\in Z$ is proportional to $X_0$, and its total centered contribution is $O(1)$ since all level sets of $d$ have bounded size. For the other fibres the centered sums have conditional mean zero over $L$ for fixed $s$. The diagonal fibre contributions to the second moment cost $O(N)$ for the same boundedness reason. Pairs of vectors independent modulo $X_0$ give zero. Otherwise, for different $X,Y$ we have $Y=\lambda X+\mu X_0$, $\lambda\mu\ne0$.

Write $t,u$ for the parameters of the retained points in these two fibres. Their covariance after averaging over $L,s$ equals
$$
 \frac1{pP}\#\{s\in G:d(u/s)-\lambda d(t/s)=\mu h\}-\frac1{p^2}.
$$
The matrix in $t,u$ is a convolution matrix on $G$. Its eigenvalues are $1/(pP)$ times the sums in (6) after subtracting the stated main term, possibly with inverted character. Hence its operator norm is $O(p^{-3/2})$ off the exceptional relations. Summing against the two indicators of norm at most $\sqrt P$ costs $O(p^{-1/2})$. There are $O(pN)$ ordered dependent pairs, as their projective rays are on a fixed line for each $X$. In the exceptional case $\mu h=C'-\lambda C$ puts $Y$ on an affine line over the algebraic closure for fixed $X,C,C'$, giving $O(K)$ choices, since two rational points would already determine a rational line. Such pairs cost $O(1)$ each by boundedness. Thus $\mathbb E S^2\ll p^{5/2}+Kp^2$. There are $p^2P$ parameters in the average, so (3) proves (7).

### 5.2. Four evaluations

For a character $\theta$ on $G$ let
$$
 F_\theta(y)=\frac pP\sum_{t:\ d(t)=y}\theta(t)-{\bf1}_{\theta=1}.
$$
These functions are centered and bounded. Their normalized additive transforms at $v\ne0$ are $P^{-1}\sum_t\theta(t)\psi(-v d(t))$, of size $O(p^{-1/2})$ by the input with $r=1$.

Consider $L_1,\ldots,L_4$ of rank three with dependence $\sum l_j L_j=0$. If one coefficient is zero the average over $X\in k^3$ of $\prod_j F_{\theta_j}(L_j X)$ vanishes. Otherwise Fourier inversion gives an $O(p^{-1})$ bound by summing over frequencies $v l_j$, $v\ne0$. This improves to $O(p^{-3/2})$ unless
$$
 \sum_j l_j C_j=0,\qquad C_j\in\mathcal C,\quad (C_j)_j\ne0. \tag{8}
$$
In fact the correlation is $P^{-4}$ times a twisted sum with phase $-v\sum_j l_j d(t_j)$. The polytope has dimension five, because the two exponents on each coordinate are distinct. A face excluding zero again uses the base with $v$-exponent one. A singleton term precludes criticality. Otherwise each appearing variable must be critical for $d$, so differentiation in $v$ gives (8) with zeros at omitted variables. The five-variable bound proves the improvement. These arguments allow conjugations since complex conjugation simply inverts the character.

For a probability law $\nu$ of $L=L_i$ from uniform $i\in\Sigma$ let
$$
 H_\theta(X)=\sum_L\nu(L)w_L F_\theta(LX),\qquad q=\sum_L\nu(L)|w_L|^2,\qquad |w_L|\le1.
$$
We claim
$$
 \mathbb E_{X\in k^3}|H_\theta(X)|^4\ll K^8p^{-3/2}q^2 . \tag{9}
$$
For four independent samples of $L$, first consider rank three with all $l_j\ne0$. On (8), fix the pattern $C_j$; at least two are nonzero. Split the indices into two pairs with a nonzero $C_j$ in each. Given either pair, expose the other sample whose partner has nonzero $C_j$. The three exposed vectors are independent. The last one must be in an affine plane, since the linear form on the space of $L$ taking the prescribed $C_j$ on the three vectors is nonzero and must take the remaining prescribed value. This costs $O(K^4/\sqrt p)$ by (7), also for planes over an extension by taking one nontrivial scalar equation over $k$. Use
$|w_1w_2w_3w_4|\le (|w_1w_2|^2+|w_3w_4|^2)/2$
for this split. Thus the exceptional cost is $O(K^4p^{-3/2}q^2)$, and the generic cost follows by Cauchy–Schwarz.

In rank at most two, three proportional and a fourth independent give zero by centering. Otherwise either the vectors can be split into two independent pairs or all are proportional. Given either pair, (7) twice for a linear plane bounds the conditional cost of the remaining two vectors by $O(K^8/p^2)$, using a prescribed plane through the given ray in the all-proportional case. The same product inequality and the boundedness of $F_\theta$ prove (9).


## 6. Applying the orbital estimates

First take $\theta=1$ and signs $w_L$ matching the sums over $Z$ in (9). Since $N\gg p^2/K$, Hölder gives
$$
 \mathbb E_{i\in\Sigma}|Y_{H_i}|/p\ll K^{9/4} p^{-1/8}. \tag{10}
$$
Indeed $Y_{H_i}=(P/p^2)\sum_{X\in Z}F_1(L_iX)$ and averaging $|H_1|$ over $Z$ costs at most $(p^3/N)^{1/4}$ times the fourth norm in (9). In particular $|\mathbb E_{Z,D} J|\ll K^{9/4}p^{-1/8}$ using the same estimate on the normalized sums.

Split $\mathcal S$ according to whether the multiplicity of $L_i$ is greater than $p^{0.84}$, keeping each whole class together. If the high part is at least half use it for $\Sigma$. In the Fourier expansion in the parameter $t$ of $w=\rho(t)w_0$, the coefficient of $J$ at a character, using the convention of multiplying by $\theta(t)$, is $H_\theta(X)$ with
$$
 w_L(\theta)=\mathbb E_{i\in\Sigma:L_i=L}\theta(s_i).
$$
The elements $s_i$ for fixed $L$ are distinct since the projective points are distinct. Parseval gives $\sum_\theta q_\theta\ll p^{0.16}$. By Parseval on $D$, Cauchy–Schwarz on $Z$, and (9),
$$
 \mathbb E_{Z,D}|J|^2
 \le \sum_\theta\left((p^3/N)\mathbb E_{k^3}|H_\theta|^4\right)^{1/2}
 \ll K^{9/2}p^{-1/4+0.16}=o(K^{-4}).
$$
This contradicts (5). We may therefore use the low part as $\Sigma$, with all multiplicities at most $p^{0.84}$.

## 7. Counting pairs up to the group action

For an ordered pair $i,j\in\Sigma$ consider the dual line they span. The desired estimate is
$$
 \mathbb E_{Z,D}(1+J)^2
 =\frac{p^2}{n}\mathbb E_{i,j}|U\cap H_i\cap H_j|
 \le 1+o(K^{-4}). \tag{11}
$$
The diagonal costs $O(K/p)$ since generic $\beta_i$ have bounded level sets on $D$. For different endpoints the summand, including $p^2/n$, is $O(K^2)$ by the plane bound. We discard pairs having proportional $\beta_i,\beta_j$ or proportional $L_i,L_j$, of probability $O(K^4/p)$ by the hyperplane bound, and pairs on lines with more than $T_0$ points, using (4). These costs are $o(K^{-4})$. Call the remaining pairs eligible.

Each eligible pair specifies an injective linear map $F:(k^2)^*\to (k^3)^*$ by $F\beta_i=L_i$, $F\beta_j=L_j$. Its graph is the two-space defining the dual line. Write $W=\operatorname{im}F$. Right composition with the group acting on the dual plane takes lines to lines with the same $D_\ell$ and $R_\ell$, since $U$ is invariant. Each orbit of lines has size $P$ by injectivity. Thus by (1),
$$
 \sum_{\text{orbits of injective maps}} R_\ell^4\ll K^4 p^7. \tag{12}
$$

### 7.1. Multiplicities

Each such orbit determines in $W$ the irreducible plane curve
$$
 \Gamma_F=\overline{\{F(\beta_0\rho(t)^{-1}):t\in\mathbb G_m\}},
$$
where the closure is geometric, using the split coordinates. This is a bounded-degree nonline. For fixed $W$, at most $O(1)$ orbits give any one curve. To justify this, a linear automorphism preserving the original orbit curve restricts on its function field to an automorphism of the rational parameter, since $a,b$ are coprime. The subspace spanned by $t^a,t^b$ is preserved, with signs of the exponents reversed if necessary. For exponents of opposite sign the two poles of this space must be permuted. For two positive exponents its unique pole and common zero must be preserved, and the same holds after inversion for two negative ones. Thus the parameter changes by $t\mapsto ct$ or $c/t$, giving at most two cosets of the torus. A rational matrix in the torus corresponds to a rational torus element by the coprimality and faithfulness. Taking quotients of two rational representatives in a coset proves the assertion.

For fixed $i$ and a given orbit there is at most one line in that orbit through $i$, since $F$ is injective and the action on $\beta_i$ is free. Such a line can contribute at most $T_0$ eligible ordered pairs with first endpoint $i$, and $L_i\in\Gamma_F$. For a fixed linear plane $W$ there are at most $B_0\ll pK^4$ indices with $L_i\in W$. Discard orbits with more than $p^{0.96}$ eligible pairs. Each corresponding curve contains at least $p^{0.94}$ available indices. Distinct curves share $O(p^{0.84})$ indices by Bézout and the multiplicity bound. If there are $r$ distinct such curves for this $W$ and $I$ incidences with available indices, then
$$
 I\ge r p^{0.94},\qquad I^2\le B_0(I+O(p^{0.84}r^2)).
$$
As $B_0p^{0.84}=o(p^{1.88})$, this gives $I\le 2B_0$ for large $p$. Summing over $p^2+p+1$ planes, the discarded probability is $O(p^2T_0 B_0/M^2)$. On the remaining pairs, by (12) the mean contribution from the residual is at most
$$
 \frac{p^2}n\left(\frac{p^{0.96}}{M^2}O(K^4p^7)\right)^{1/4}
 \ll K^2p^{-0.01}=o(K^{-4}). \tag{13}
$$

### 7.2. Individual large hyperplanes

For a fixed nonzero $\beta$ and variable $L$, the random values $L(X)$ on different $X\in Z$ are pairwise independent and uniform. Every level set of $\beta$ on $D$ has bounded cardinality, including when just one coefficient is nonzero. Consequently
$$
 \mathbb E_{L\in(k^3)^*}Y_{[L:\beta]}^2\ll N/p^2\ll1.
$$
There are at most $O(p^{1.08})$ exceptional $L$ with $|Y_{[L:\beta]}|>p^{0.96}$. Use each of the boundedly many representatives $\beta$ of generic orbits up to scalars. The endpoints themselves are exceptional with probability $O(K^{9/4}p^{0.04-1/8})$ by (10).

For a nongeneric nonzero $\beta$ in the split case, its orbit consists of scalar multiples in a subgroup of bounded index. Exceptionality is preserved on multiplying $L$ by that subgroup. Thus only $O(p^{0.08})$ projective directions of nonzero $L$ can occur. Each direction is in $p+1$ planes $W$, with at most $B_0^2$ pairs in each. Hence the probability of such an exception is $O(p^{0.08}(p+1)B_0^2/M^2)$.

It remains to count eligible pairs with an exceptional generic member on their line away from the endpoints. Fix its normalized $L_*\ne0$ and the orbit of its normalized $\beta_*$. There are $p+1$ possible $W$ containing $L_*$. Work in the projective three-space $\mathbb P(W\oplus(k^2)^*)$ and take the plane at infinity given by $L\in kL_*$. Both endpoints are affine because $F$ is injective and the intermediate point has a different projective $\beta$ from both. The line direction must be on the projective plane curve
$$
 \mathcal C_*=\overline{\{[L_*:\beta_*\rho(t)^{-1}]:t\in\mathbb G_m\}} .
$$
This is an irreducible nonline of bounded degree. The following elementary bound will give the required saving.

**Direction bound.** For $m'$ affine points in three-space, join pairs whose direction is on an irreducible plane curve of bounded degree greater than one, counting only pairs on lines with at most $T_0$ of the points. The number of ordered edges is
$$
 O\big((T_0+1)^{1/3}(m')^{5/3}+m'\big). \tag{14}
$$
We assume the characteristic larger than a constant depending only on the degree.

To see this, denote by $V$ the homogeneous cone on the curve. A common neighbor of two distinct points $a,b$ lies in $(a+V)\cap(b+V)$. These are distinct irreducible surfaces. Indeed translation invariance by a nonzero vector would give invariance under all multiples by the polynomial root bound, hence a cone consisting of parallel lines. Equivalently its homogeneous irreducible equation would then be binary over the algebraic closure and hence linear. Bézout bounds the number and degrees of the curve components of this intersection. Any line in a translate of the cone passes through its vertex, since otherwise its projection would place a whole line on the direction curve.

For each nonlinear irreducible curve component $C$, there are only boundedly many possible further vertices $c$ with $C\subset c+V$. The set of these vertices is cut out by equations of bounded degree, as one can take a basis of the space spanned by the equations $q(y-c)=0$ in $c$ for all geometric $y\in C$, with $q$ the equation of $V$. It has no positive-dimensional component. Otherwise take a smooth point $c$ of a curve of vertices and a nonzero tangent vector $v$ there. Differentiating in that direction yields $\partial_v q(y-c)=0$ for all $y\in C$. The directions $[y-c]$ are dense in the plane direction curve since $C$ is nonlinear. Thus $q$ divides $\partial_v q$. This forces the derivative to vanish identically, again impossible for an irreducible nonline in this characteristic. The asserted boundedness follows by Bézout.

It follows that apart from $O((m')^2)$ ordered triples of distinct vertices, each triple has $O(T_0+1)$ common neighbors. Indeed nonlinear components not wholly shared give bounded intersections by Bézout, and shared lines obey the stipulated occupancy cutoff. The exceptional triples have at most $m'$ common neighbors each. Counting triples of neighbors and using convexity proves (14).

Applying (14) with at most $B_0$ points and summing over the exceptional functions, their boundedly many classes and the planes through their directions gives probability
$$
 O\left(\frac{p^{1.08}(p+1)(T_0^{1/3}B_0^{5/3}+B_0)}{M^2}\right)
 =O(p^{-0.2}).
$$
All discarded probabilities in Sections 7.1 and 7.2 still give $o(K^{-4})$ when multiplied by $O(K^2)$. On the remaining lines the largest individual term contributes at most $p^2p^{0.96}/n\ll Kp^{-0.04}$.

## 8. Conclusion

Since $|D_\ell|\le R_\ell+\max_{H\in\ell}|Y_H|$, the preceding bounds prove (11). The linear term $\mathbb E_{Z,D}J$ is $o(K^{-4})$ by Section 6. Expanding (11) now contradicts (5), as required. $\square$

The argument uses the common action in two ways. Its orbits save a factor of order $p$ in (12), and the estimates in Section 5 deal with the high multiplicities that could otherwise lose that factor. For arbitrary caps (1) still holds, but directly applying it to a set of $p^4$ dual pairs only bounds the mean residual by $O(p)$ even for $B=2$. This is the same scale as the plane intersections one needs to control.

