# Blueprint N: a Banach space with the scalar-plus-nuclear property

Target: `NormAttainment.exists_scalar_plus_nuclear` (Theorem 2, stated in `ChallengeNuclear.lean`, any
`RCLike 𝕜`, `X : Type u`), proved in `NormAttainment/Nuclear/Main.lean` from the leaves listed in
§11. Source: the unrefereed draft *A proposed construction of a Banach space with the
scalar-plus-nuclear property* (12 December 2026, `ScalarPlusNuclear.tex`, not in the repository).
Section and lemma names (`lift`, `stable`, `mixed`, `dom`, `reg`, `split`, `sim`, `limit`,
`schur`, `distance`, `scalar`) refer to the draft.

## 0. Verdict and deviations

**Verdict.** Every step of the draft was checked with its constants. No gap was found in the
argument as used for the theorem, with one caveat about how Lemma `mixed` is stated (item 2
below). The draft's own wording is respected otherwise. What is formalized is the following
reconstruction.

1. **Projective tensor norms are replaced by bilinear forms.** (target) is
   `HasTarget b M`: if $b(\operatorname{ran}U,\operatorname{ran}V)=0$ then
   $|\sum_i\beta(Ue_i,Ve_i)|\le M\|\beta\|\|U\|\|V\|$ for every bounded bilinear $\beta$ on
   $X\times Y$. In the finite stages, (target) comes from *exact finite* tensor identities in
   $E'\otimes F'$, so it holds for all $\beta$. Only these forms are used (Lemma `distance`
   needs only $\beta=b(T\cdot,\cdot)$).
2. **Lemma `mixed` gives a series and a weak identity only.** The iteration in the draft need
   not terminate. Its residuals $\sum_D U'e_D\otimes V'e_D$ tend to $0$ against products
   $f\otimes h$ (Cauchy–Schwarz) but not in projective norm. In infinite dimensions the
   statement is therefore: a series $\sum_j z_j\otimes w_j$ with
   $\sum_j\|z_j\|\|w_j\|\le4K^{3/2}\|U\|\|V\|$ and
   $\sum_j f(z_j)h(w_j)=\sum_i f(Ue_i)h(Ve_i)$ for $f\in Z^*$, $h\in W^*$. This is the draft's
   (weakidentity). An earlier version of this skeleton asked for a finite family and all
   bilinear forms; that may fail when $Z$ lacks the approximation property, and $X$ does lack
   it. Both uses are covered. In Prop. `sim` the spaces $P^*,Q^*$ are finite-dimensional, where
   products of functionals separate tensors. In §7, $\beta(z,\varphi)=f(z)\varphi(x)$ has rank
   one.
3. **Concrete Pietsch factorization** through $\ell^2(\mathbb N)$ (§7.1): Gram–Schmidt
   replaces the abstract Hilbert completion.
4. **Failure of AP** is derived from `HasBadProjections` together with the uniform bound,
   over every `𝕜` (§1.4). It is not derived from the real case. This also gives Section 8's
   remark that no finite-rank projection has small norm.
5. **Complex case and the isometric $\ell_1(\mathbb C)$** (requested change of the
   statement). Complexify in $\ell^\infty(\mathbb N;\mathbb K)$ (§9). The real isometric
   copy $j:\ell_1(\mathbb R)\to X$ gives $J_{\mathbb K}:\ell_1(\mathbb K)\to X_{\mathbb K}$
   with $\|a\|/2\le\|J_{\mathbb K}a\|\le\|a\|$. Then renorm by the inf-convolution
   $|z|=\inf_a(\|a\|_1+2\|z-J_{\mathbb K}a\|)$, an equivalent norm making $J_{\mathbb K}$
   isometric. Every other property is in `IsGood`, which is invariant under isomorphisms.
   Over $\mathbb R$ ($I=0$) the same construction applies verbatim. The constant $2/\pi$ of
   the coordinator's plan is not needed; $1/2$ suffices.
6. **The finite stages are bundled types.** `RoundProperty` and `SimProperty` produce new
   finite-dimensional types with isometric embeddings. The limit is a direct limit followed
   by completion (§5.3). The pushout structure needed for Schur is abstracted as
   `IsEtaExt`, the composable form of the draft's $\eta$-extensions (§3.4).

## 1. General facts (`General.lean`, any `𝕜`)

**1.1** Finite rank implies compact. A norm limit of finite-rank operators is compact
(compact operators form a closed set in a complete space).

**1.2** If $\sum\|f_j\|\|y_j\|<\infty$ and $Sx=\sum f_j(x)y_j$, then the partial sums converge
to $S$ in operator norm, since the tail has norm at most $\sum_{j>N}\|f_j\|\|y_j\|$. Hence
nuclear implies approximable implies compact.

**1.3 Trace under AP (Grothendieck).** Assume the compact-set approximation property. Let
$\sum_{i<m}f^0_i(x)y^0_i=\sum_jf_j(x)y_j$ for all $x$, with $\sum\|f_j\|\|y_j\|<\infty$. Then
$\sum f^0_i(y^0_i)=\sum f_j(y_j)$.

*Proof.* Choose $a_j\uparrow\infty$ with $\sum a_j\|f_j\|\|y_j\|<\infty$ and set
$z_j=y_j/(a_j\|y_j\|)$ (or $0$). The set $K=\lbrace z_j\rbrace\cup\lbrace0\rbrace\cup\lbrace y^0_i\rbrace$
is compact. For $\varepsilon>0$ take a finite-rank $F$ with $\|Fz-z\|<\varepsilon$ on $K$, and
write $F=\sum_k g_k(\cdot)w_k$. Apply $g_k$ to the identity and evaluate at $w_k$:
$\sum_jf_j(w_k)g_k(y_j)=\sum_if^0_i(w_k)g_k(y^0_i)$. Summing over $k$ gives
$\sum_jf_j(Fy_j)=\sum_if^0_i(Fy^0_i)$. The errors are at most
$\varepsilon\sum a_j\|f_j\|\|y_j\|$ and $\varepsilon\sum\|f^0_i\|$.

**1.4 Assembly (`IsGood.challenge`).** Let $X$ be complete and infinite-dimensional, with
`UniformSPN C` and `HasBadProjections K`.

*Compact implies nuclear.* Write $T=cI+S$. Then $cI=T-S$ is compact, so $c=0$.

*Uniqueness.* Nuclear parts are compact; apply `scalarPlusCompact_unique`.

*Failure of AP.* Let $A=\max(C,0)\max(K,0)$ and $m=\lfloor A^2\rfloor+1$. The bad projection
$P$ has trace $m$ and $\|P\|\le K\sqrt m$. Its decomposition has $c=0$, and its nuclear cost is
at most $A\sqrt m$. By 1.3, $m\le A\sqrt m$, i.e. $m\le A^2$, a contradiction.
(Proved in Lean, modulo 1.1–1.3.)

## 2. The sign cube, $g$ and (rep) (draft §2)

Notation: $\mathbb E$ is the uniform average on $\lbrace\pm1\rbrace^n$ (`avg`, `rad`), and
$\mathrm{Rad}(x)=\mathbb E\|\sum\varepsilon_ix_i\|$ (`radNorm`). `HasG E G` means
$|\sum_i\langle Ax_i,e_i\rangle|\le G\|A\|\mathrm{Rad}(x)$ for all $A:E\to\ell_2^n$.

**2.1 Scalar Khintchine.** $\mathbb E|\sum r_i\varepsilon_i|\ge\|r\|_2/\sqrt3$, by Hölder
between the second and fourth moments, using $\mathbb E(\sum r_i\varepsilon_i)^4\le3\|r\|_2^4$.

**2.2 $g(L_1(\Omega))\le\sqrt3$** for finite $\Omega$ (and $g(\mathbb R)\le\sqrt3$). Write
$x_i=\sum_\omega x_i(\omega)\delta_\omega$. Then
$|\sum_i\langle Ax_i,e_i\rangle|\le\sum_\omega\|A\delta_\omega\|\,\|(x_i(\omega))_i\|_2$, and
2.1 applies pointwise in $\omega$.

**2.3** On an $\ell_1$-sum, $g$ is the supremum of the summands' $g$ (split $x_i$ by summand,
and use $\mathrm{Rad}$ of an $\ell_1$-sum, which is additive).

**2.4 `hasRep_dual` (Lemma `repdual`).** For $U:\ell_2^n\to X^*$ put
$Ax=((Ue_i)(x))_i$, so $\|A\|=\|U\|$. The functional
$\sum\varepsilon_ix_i\mapsto\sum(Ue_i)(x_i)$ on first-chaos functions in
$L_1(\lbrace\pm1\rbrace^n;X)$ has norm at most $G\|U\|$. Extend it by Hahn–Banach. Since
$L_1(\text{cube};X)^*=L_\infty(\text{cube};X^*)$, this gives
$p(\varepsilon)(x)=2^n\Phi(\delta_\varepsilon x)$ with $\|p\|_\infty\le G\|U\|$ and
$\mathbb E\varepsilon_ip=Ue_i$. Valid for every normed $X$.

## 3. Lifting, pushouts, stability (draft §2)

**3.1 Kahane with constant 3.** For a vector-valued sign sum $r$,
$\|r\|_{L_2}\le3\|r\|_{L_1}$. The operator $T_{1/\sqrt3}:L_2\to L_4$ is contractive on
scalars (induction on the number of signs, writing $f=a+\varepsilon_nb$). Positivity gives
$\|r\|_{L_4}\le\sqrt3\|r\|_{L_2}$, and Hölder finishes.

**3.2 Lemma `lift`.** Let $S\subseteq B$ carry a Euclidean norm with
$\|s\|\le|s|\le D\|s\|$, and set $K(D)=21D^{1/4}$. Then every list $(z_i)$ in $B/S$ lifts to
$(l_i)$ with $\mathrm{Rad}_B(l)\le K(D)\mathrm{Rad}_{B/S}(z)$, and hence
$g(B/S)\le K(D)g(B)$.

*Proof.* Take $f(\varepsilon)$ of minimal norm above $\sum\varepsilon_iz_i$, and let
$h=f-P_1f$, which is $S$-valued with no first-degree part. Let $T_t$ be the noise operators,
$O_s=(T_s-T_{-s})/(2s)$, $t=\frac12D^{-1/4}$ and $Q=(4O_t-O_{2t})/3$. Then
$\|Q\|_{L_2(B)}\le3D^{1/4}$. The operator $Q$ fixes degree $1$ and kills even degrees and
degree $3$. On odd degrees $j\ge5$ its multipliers are at most $(2t)^4/3=1/(3D)$. Hence
$\|Qh\|_{L_2(B)}\le\|h\|_{L_2(B)}/3$, using the Euclidean norm on $S$. From $h=(I-Q)f+Qh$ we
get $\|h\|\le\frac32(1+3D^{1/4})\|f\|$ and $\|P_1f\|_{L_2}\le7D^{1/4}\|f\|_{L_2}\le21D^{1/4}\mathrm{Rad}(z)$
by 3.1. The coefficients of $P_1f$ are the lifts.

**3.3 Pushout and Lemma `stable`.** Take $\|u:S\to E\|\le\eta\le1/(2(1+K(D)))$ and
$E'=(E\oplus_1B)/\lbrace(-us,s)\rbrace$. Then $E\to E'$ is isometric, $j:B\to E'$ is
contractive with $j|_S=u$, and $E'/E\cong B/S$. Moreover
$g(E')\le\max(g(E),2\sqrt3K(D))$.

*Proof of the bound.* Lift modulo $E$ by 3.2. At each sign vector choose $s(\varepsilon)$
attaining the quotient norm. Let $a=\mathbb E\|\sum\varepsilon_il_i+s\|$ and
$b_0=\mathbb E\|\sum\varepsilon_ie'_i-us\|$, so $a+b_0=\mathrm{Rad}_{E'}(z)$. Then
$\mathbb E\|s\|\le(1+K)a$ and $\mathrm{Rad}_E(e')\le b_0+a/2$. The trace sum is at most
$g(E)(b_0+a/2)+\sqrt3Ka$.

**3.4 $\eta$-extensions (`IsEtaExt`).** For $f\in B_{E^*}$ let $g$ be a Hahn–Banach extension
of $f\circ u$ from $S$ to $B$, with $\|g\|\le\eta$. Then $f'(x+jb)=f(x)+g(b)$ is well defined
of norm $\le1$, and $z=x+jb$ with $\|x\|+\|b\|\le\|z\|+\delta$ is a splitting with weight
$c=\|b\|$ and $|f'(jb)|\le\eta c$. For $\ell_1$-additions take $f'=0$ on the summand. The
class is closed under composition: concatenate the splittings, keeping the weights.

Consequence (*slack*). If $h\in B_{E'^*}$ vanishes on $E$, then
$|(f'\pm(1-\eta)h)(z)|\le\|x\|+\sum(\eta c_k+(1-\eta)c_k)\le\|z\|+\delta$. This requires
$\eta\le1$.

## 4. Proposition `sim` (`Simultaneous.lean`, draft §3–4)

**4.1 Lemma `mixed`** (`exists_mixed`, see §0.2). Take $p,q$ from (rep) and couple the cubes
with $\Pr(\varepsilon_i=a,\delta_i=b)=(1+tab)/4$. Then
$R_t=\mathbb E_tp\otimes q=\sum_Dt^{|D|}p_D\otimes q_D$, of cost at most $K\|U\|\|V\|$. The
difference $(R_t-R_{-t})/(2t)$ equals $\sum Ue_i\otimes Ve_i$ plus a residual
$\sum_{|D|\ge3\text{ odd}}U'e_D\otimes V'e_D$ with $\|U'\|\|V'\|\le t^2K\|U\|\|V\|$ (Parseval).
Take $t=1/(2\sqrt K)$ and iterate on the residual. The costs sum to at most
$\frac43K\|U\|\|V\|/t=\frac83K^{3/2}\|U\|\|V\|$. The residual against $f\otimes h$ is at most
$\|U^{(N)}\|\|V^{(N)}\|\|f\|\|h\|\to0$.

**4.2 Lemma `dom`.** Let $P$ be finite-dimensional with $g(P)\le G$, and let $Z$ be a random
element of $B_{P^*}$. Then there is $Z'$ on a finite uniform space with
$\|Z(x)\|_{L_2}\le32G^2\,\mathbb E|Z'(x)|$.

*Proof.* Let $M$ be the supremum of $\sum\|Ax_i\|$ over contractions $A:P\to H$ and lists with
$\sup_{p\in B_{P^*}}\sum|p(x_i)|\le1$. Apply 2.4 to $A^*$ and split at the level $L=4G$
(fourth moment $\le3$): $M\le GL+\frac{\sqrt3}{L}GM$, hence $M\le8G^2$. Next take a finite
$\frac12$-norming set $D_0$, a minimax/separation argument (with nonnegative normals absorbed
into the $x_i$, and compactness of the simplex), and rational probabilities at least half as
large, replicated.

**4.3 Lemma `reg`** ($C_1=2^{10}$). Set $Z_0=a_0/L$ and recursively $Z_j$ by 4.2, the first
one mixed with a uniform $\frac12$-norming law. Put $w=L\sum_{j\le m}2^{-j}\sigma_jZ_j$ with
fresh signs. Then $\mathbb E|r|\ge\mathbb E|w(x)|$ (symmetry), and
$\|a(x)\|_2^2\le3(4\cdot64^2G^4+1)(\mathbb E|r|)^2$ and
$\|\xi\cdot v\|_2\le\sqrt3(\mathbb E|r|+\mathbb E|a(x)|)$.

**4.4 Lemma `split`** ($C_2=2^{19}$). Split $W^\perp$ ($W=H+P_0+Q_0$, $\dim W=k$, $N\gg k$)
into two Haar-random orthogonal halves. Gaussian comparison gives
$\Pr(\mathrm{dist}_{L_1}(u,W)\le s)\le\frac43\Pr(\|Z\|_2\le2,\ \mathrm{dist}_{L_1}(Z,W)\le2s)$.
Use $s$-nets of $W\cap4B_{L_1}$ of size $(1+8/s)^k$. The Gaussian measure of
$3sB_{L_1}+v$ is at most $(18s)^N$. A union bound over $s/2$-nets of both spheres, with
$s=2^{-16}$, gives $c=2^{-17}$. Then $P_1=P_0+L$, $Q_1=Q_0+L'$. The existence is
probabilistic; no explicit construction is known, so this needs Haar or Gaussian measure on
$O(N)$ or a direct net-counting argument in Lean. It is the hardest sub-leaf.

**4.5 Proof of `sim`.** Set $P=F/V\ell_2^n$ and $Q=E/U\ell_2^n$. These have $g\le G_0=K(4)G$
by 3.2, since the lower bound $1/4$ gives distortion $4$. Let $A[y]=(b(Ue_i,y))_i$ and
$B[x]=(b(x,Ve_i))_i$; they are well defined by annihilation. By 2.4 we get $a_*,d_*$ with
$\mathbb E\xi_ia_*=A_i$ and $\mathbb E\xi_id_*=B_i$. By 4.1 in finite dimensions, the tensor
$R=\sum A_i\otimes B_i-\mathbb Ea_*\otimes d_*$ has projective norm at most $4G_0^3+G_0^2$;
realize it as $\mathbb Em\otimes l$. Set $a_0=a_*+\sigma m$ and $d_0=d_*+\sigma l$, then apply
4.3 on both sides, obtaining
$\mathbb E\xi_ia=A_i$, $\mathbb E\xi_id=B_i$ and $\mathbb Ea\otimes d=\sum A_i\otimes B_i$.

Let $H=\mathrm{span}(\xi_i)$, $P_0=(I-P_H)a(P)$ and $Q_0=(I-P_H)d(Q)$. These are mutually
orthogonal, and $H+P_0=\lbrace\xi\cdot v+a(z)\rbrace$. Lemma 4.4 applies with $D=C_1G_0^2$.
Push out along $S_E=H+Q_1$ and $S_F=H+P_1$ (reversed order) with $u(s)=\alpha Uc(s)$ and
$v(t)=\alpha Vc(t)$, where $c(s)=(\mathbb Es\xi_i)_i$, and $D_*=C_2C_1G_0^2$. Constants:
$G=2^{40}$ (so $2\sqrt3K(D_*)\le G$), $\eta=1/(2(1+K(D_*)))>2^{-37}$ and $\alpha=2^{-160}$.

The new form is
$\tilde b((x,s),(y,t))=b(x,y)+\alpha\mathbb Es\,a([y])+\alpha\mathbb Et\,d([x])$. It is
contractive and descends: for $s\in S_E$, $\alpha\mathbb Es\,a([y])=b(us,y)$, since $a$ is
orthogonal to $Q_1$ and $[us]=0$.

Tensor identity: $p(\omega)=j_E(N1_\omega)$ and $q(\omega)=j_F(N1_\omega)$, so
$\mathbb Ep\otimes q=\sum_kj_E(h_k)\otimes j_F(h_k)$ for any orthonormal basis $(h_k)$. With a
basis adapted to $H\oplus P_1\oplus Q_1$, this gives $\alpha^2\sum Ue_i\otimes Ve_i$.
Conditioning $p$ on $\xi$ gives the function on the cube in `SimProperty`. 3.3 gives $g\le G$,
and 3.4 the $\eta$-extensions.

## 5. The iteration and the limit (draft §5)

**5.1 `IsConstruction`** records the following for the limit pair $(X,Y,b)$ with stages
$E_m,F_m$:
- $|b|\le1$, and norming in both directions;
- density and monotonicity of the stages, $g(E_m)\le G$;
- the requests (centres $(U_0,V_0)$ of $2^{-m}$-nets with the bilinear certificate $M=4\alpha^{-2}$ and a coefficient function bounded by $L=2/\alpha$);
- slack between stages;
- the free maps $J_m$, with $\|h\|/\sqrt3\le\|J_mh\|\le\|h\|$ and $\|x+J_mh\|=\|x\|+\|J_mh\|$ on $E_m$.

**5.2 One round** (`roundProperty_of_simProperty`). Add the free $L_1(\lbrace\pm1\rbrace^m)$
summands and the norming $\ell_1$ summands; $g$ stays at most $G$ by 2.2 and 2.3. Take a
finite net of the compact set of annihilating contraction pairs. For each centre, apply `sim`
to $U_\pm=(U\pm J)/2$ and $V_\pm=(V\pm K)/2$. These are contractions and annihilating, with
lower bound $1/(2\sqrt3)\ge1/4$ by the $\ell_1$-sum. Then
$\sum Ue_i\otimes Ve_i=\sum_{\pm,\pm}\sum U_\pm e_i\otimes V_\pm e_i$ gives $M=4\alpha^{-2}$,
and $p=(p_++p_-)/\alpha$ gives $L=2/\alpha$.

**5.3 Limit** (`exists_construction_of_roundProperty`). The start is $\mathbb R\times\mathbb R$
with $b(s,t)=st$ ($g(\mathbb R)\le\sqrt3\le G$). Recursion on bundled stages, then direct
limit and completion. Transport: norming from round norming plus density; slack from composed
$\eta$-extensions plus Hahn–Banach.

**5.4 Lemma `limit`** (`IsConstruction.hasTarget`, `hasRep`, `hasG_of_stages`).

*(target).* Approximate an annihilating pair $(U,V)$ by annihilating pairs with columns in the
stages. Fix a basis $x_1,\dots,x_k$ of $\operatorname{ran}U$ and $y_1,\dots,y_k\in\bigcup F_m$
with $(b(x_i,y_j))$ invertible. Approximate the $x_i$, and correct the approximants of the
columns of $V$ by combinations of the $y_j$; the matrices converge to an invertible one, so the
corrections tend to $0$. Then pass through the centres of late rounds.

*(rep), constant $2L$.* Iterate on residuals of norm at most $\|U\|/2^j$; uses completeness.

*$g(X)\le G$.* Restrict $A$ to a stage, then approximate.

**5.5 Lemma `schur`** (`hasSchur_of_slack`). A normalized weakly null sequence eventually has
distance $>1/3$ from each stage: otherwise compactness gives a limit $z$ with
$2/3\le\|z\|\le1/3$. Choose late terms $x_{n_k}$ with approximations $\tilde x_k$ in later
stages (error $(1-\eta)/32$), and $h_k$ vanishing on $E_{m_k}$ with
$h_k(\tilde x_k)=\mathrm{dist}$. Put $f_{k+1}=f'_k\pm(1-\eta)h_k$. The compatible limit
functional has norm at most $1$ and satisfies
$|f(x_{n_k})|\ge(1-\eta)/4-(1-\eta)/32$. For general sequences, use boundedness of weakly
convergent sequences.

## 6. Extracting the scalar (draft §6)

**6.1 `hasDistBound` (Lemma `distance`).** In $L=\mathrm{span}(\operatorname{ran}W,\operatorname{ran}TW)$
the restrictions $b(\cdot,y)|_L$, $\|y\|\le1$, form a convex set. It is dense in $B_{L^*}$ by
norming and the bipolar theorem, so it contains the open ball. This gives $y_i$ annihilating
$\operatorname{ran}W$ with $b(TWe_i,y_i)\ge(1-\varepsilon)d_i$. Take $Ve_i=a_iy_i$ with
$a_i=d_i/\|d\|_2$, so $\|V\|\le1$, and apply (target) with $\beta=b(T\cdot,\cdot)$.

**6.2 `exists_scalar` (Prop. `scalar`).** Write $TJ_m=J_mA_m+D_m$ (closest points), so
$\ell(D_m)\le M$ and $\|A_m\|\le\sqrt3(1+M)$. Let $\lambda$ be a limit point of
$\mathrm{tr}A_m/m$.

For a contraction $U$ with columns in $E_{m_0}$ and $m\ge\max(n,m_0)$, set $W=U+J_mR$, where
$R$ is a signed permutation. Then $\mathrm{dist}(x,\operatorname{ran}W)\ge\|x\|/\sqrt3$ for
$x\in E_m$: by the $\ell_1$-identity, $\|x-Wh\|=\|x-Uh\|+\|J_mRh\|$, followed by a case split on
$\|h\|\le\|x\|$. Next, $TW-WA_R=TU-UA_R+D_mR$, and (dist) with $\|W\|\le2$ gives
$\ell(B_m-UA_R)\le\sqrt3(3M+o(1))$. The average $\mathbb E_RA_R=(\mathrm{tr}A_m/m)I$ and
convexity of $\ell$ give $\ell(TU-\lambda U)\le3\sqrt3M$. Finish by density and scaling.

## 7. Nuclearity (draft §7)

**7.1 `exists_factor`.** Take a positive semidefinite $a$ with $a(x,x)\le\|x\|^2$ and
$\|Sx\|^2\le L^2a(x,x)$. It comes from convex combinations of $f\otimes f$ on initial segments
of a dense sequence (Hahn–Banach separation), then a diagonal limit. Gram–Schmidt for $a$ on
the dense sequence gives $A:X\to\ell^2$. $B$ is defined on $\operatorname{ran}A$ by $BAx=Sx$,
extended by continuity, and set to $0$ on the orthogonal complement.

**7.2 `exists_nuclear_of_factor`.** By the Schur property, $\|B(I-P_n)\|\to0$ (unit vectors
in later tails are weakly null). Choose blocks $D_j$ with $\sum\|B|_{D_j}\|\le2\|B\|$. On each
block apply 4.1 with $U=B|_{D_j}$, $V=A^*|_{D_j}$, $f\in X^*$ and $h=\mathrm{ev}_x$, and
separate points. The cost is at most $8K^{3/2}\|A\|\|B\|$ with $K=L_XL_{X^*}$.

## 8. The real theorem (`Real.lean`, proved)

$L_X=2L=4/\alpha$ by 5.4, and $L_{X^*}=G$ by 2.4. For $T\ne0$ apply 6.2 to $T/\|T\|$, then
7.1 with $L_0=3\sqrt3M$, then 7.2, and rescale. This gives
$C=\sqrt3(1+M)+8K^{3/2}L_0$. Bad projections and $\ell_1$ come from §10.

## 9. Complexification and renorming (`Complexify.lean`, `Renorm.lean`)

Let $(\gamma_k)$ be a norming sequence in $B_{X^*}$ ($X$ separable), and set
$\Phi(x,y)=(\gamma_kx+I\gamma_ky)_k\in\ell^\infty(\mathbb N;\mathbb K)$ and
$Z=\Phi(X\times X)$. This is a $\mathbb K$-subspace: $(\alpha+\beta I)\Phi(x,y)$ equals
$\Phi(\alpha x-\beta y,\beta x+\alpha y)$ when $I^2=-1$, and $\Phi(\alpha x,0)$ when $I=0$.

We have $\|\Phi(x,y)\|=\sup_\theta\|x\cos\theta+y\sin\theta\|$, so it lies between
$\max(\|x\|,\|y\|)$ (respectively $\|x\|$) and $\|x\|+\|y\|$. Real functionals extend by
$f(x)+If(y)$ with the same norm. `IsComplexification.isGood` transfers each property in turn:
- completeness and separability;
- Schur, via real and imaginary parts;
- `UniformSPN` with $2C$: $T\iota=\iota T_1+I\iota T_2$, and real rank-one terms complexify at equal cost;
- bad projections with $2K$.

$\ell_1$: $J(a)=\iota j(\mathrm{Re}\,a)+I\iota j(\mathrm{Im}\,a)$ satisfies
$\|a\|/2\le\|Ja\|\le\|a\|$. Renorming: $Z'=(\ell_1\oplus_1Z)/\lbrace(a,-c^{-1}Ja)\rbrace$,
where $z\mapsto[(0,z)]$ is an isomorphism and $a\mapsto[(a,0)]$ an isometry; this uses
$c\|a-a'\|\le\|J(a-a')\|$. `IsGood.of_equiv` transfers everything with the constants
multiplied by $\|e\|\|e^{-1}\|$.

## 10. Free summands (`Free.lean`)

The coordinate functionals of $\operatorname{ran}J_m$ have norm at most $\sqrt3$. Extend them
by Hahn–Banach; then $\|\sum f_i(x)J_me_i\|\le\sqrt3\sqrt m\|x\|$. The vectors
$u_k=J_{k+1}e_0\in E_{k+2}$ satisfy $\|x+tu_k\|=\|x\|+|t|$ for $x\in E_{k+1}$, which gives
the isometry $\ell_1\to X$.

## 11. Leaves (26 in the skeleton: 7 proved, 19 open; all other declarations are proved)

| File | Leaves | Difficulty |
|---|---|---|
| `General.lean` | finite rank ⇒ compact; closure ⇒ compact; nuclear ⇒ closure; trace under AP; bad projections ⇒ ∞-dim | **proved** |
| `Free.lean` | bad projections; ℓ₁ isometry | **proved** |
| `Renorm.lean` | inf-convolution renorming; `IsGood.of_equiv` | medium |
| `Complexify.lean` | ℓ∞ model; transfer; ℓ₁(𝕜) copy | medium |
| `Mixed.lean` | `hasRep_dual`; `exists_mixed` | medium; medium–hard |
| `Pietsch.lean` | concrete Pietsch | medium–hard |
| `Nuclearity.lean` | blocks + Schur | medium |
| `Distance.lean` | Lemma `distance` | medium |
| `Scalar.lean` | Prop. `scalar` | hard |
| `Schur.lean` | Lemma `schur` | medium–hard |
| `Limit.lean` | (target); (rep); $g(X)$ | hard; medium; easy |
| `Iteration.lean` | limit of rounds (direct limit, transport, slack) | hard |
| `Round.lean` | one round from `sim` (ℓ₁ sums, nets, 4 sims) | hard |
| `Simultaneous.lean` | Prop. `sim`: decompose into 2.1–4.5 (Kahane, lift, stable, $\eta$-ext, dom, reg, split, descent, tensor identity) | very hard; `split` is the crux |
