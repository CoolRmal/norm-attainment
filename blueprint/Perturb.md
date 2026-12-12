# Blueprint: every bad set is nowhere dense (`exists_near_not_isBad`)

Target: `NormAttainment.exists_near_not_isBad` (`NormAttainment/Renorming/Perturb/Statement.lean`),
the content of the subsections "A local test", "Two partitions and the choice of scales", "The
finite families", "The new unit ball" and "Excluding large evaluations" of the draft (lines
933–1289 of `Ostrovskii-Norm-Attainment.tex`, 12 December 2026).

## 0. Verdict and deviations from the draft

**Verdict.** The draft's argument is correct in its architecture, and every step can be completed
rigorously; the statement of `exists_near_not_isBad` is true. No counterexample was found and no
step had to be abandoned. The draft is terse; the following points had to be reconstructed or
changed (none changes the strategy):

1. *Projective norms.* There is no projective tensor product in the development. "(gain)
   $\|W(p)\|_{\pi'} \le A(p)^{-2} + O(\eta + d)$" is replaced by the inequality
   $|W(p)(T)| \le A(p)^{-2}\|T\|_{N'} + (6\eta/\rho + 3d)(\|T\|_N + \|T\|_{N'})$ for every operator
   $T$ (§10), which is all that is used. The tensors are functionals on $\mathcal L(X)$; Mazur's
   lemma is applied in $\mathcal L(X)^*$, where weak-star null sequences are weakly null because
   $\mathcal L(X)$ is reflexive (`isReflexive_opSpace`, Part A).
2. *Local test (2), the bound $|a| \le 1 - \rho$.* The draft argues by contradiction with
   $s \downarrow 0$. We give a direct quantitative proof from the uniform form of (renorm:rot)
   (`EquivNorm.IsRotund`) at $J$-separation $a_0/2$ (§3.3). The factor 2 between $N$ and the
   given norm is used exactly as announced in the interface docstring: $N(Ky) \ge 2b$ gives
   $\|Ky\|_0 \ge b$, and $N(y) \le 1$ gives $\|y\|_0 \le 2 \le 4$.
3. *Selection of the functionals $g_i$.* Instead of the bipolar theorem
   ($(B')^\circ \subset \overline{\mathrm{aconv}}(B^* \cup V)$) we use the primal inequality
   $N'(w) \le \max(N(w), \sup_{v \in V} |v(w)|)$ (`EquivNorm.lt_or_exists_lt_of_lt_perturb`).
4. *Case analysis of "Excluding large evaluations".* The draft's case "(a) region numbers on both
   sides bounded" only uses the boundedness of the region of the *primal* side. We split:
   (a) primal region bounded; (b) distinct regions, primal region $\to \infty$ (two orders);
   (c) equal regions $\to \infty$, with sub-cases $k \ne k'$, $t \in \{\gamma, 2\gamma\}$, $t = 0$.
5. *Uniform weak nullity of the codes* is required along region numbers, uniformly over all cells
   of a region (the draft asks for it along a single enumeration of all cells; ours is what is
   used, and it is achievable because each code family only has to satisfy finitely many
   conditions).
6. *The set $\mathcal W$.* The draft calls it compact metrizable; what is used is (i) bounded
   sequences of parameters have convergent subsequences and (ii) $\mathcal W$, defined by defining
   sequences, is closed under limits of sequences (a diagonal argument over countable dense sets,
   §2.4).
7. *Constants.* All $O(\cdot)$ are made explicit. One predicate `Choice` (§5) collects every
   constraint; each later lemma only assumes `Choice`.

**Points that the draft leaves implicit and that need care** (all handled below): the deletion of
residual indices needs the absolute-value Mazur conditions (renorm:abs) (Markov's inequality,
§7.3); the codes must be almost biorthogonal to *all* other codes of the same region, including
those of other cells, and to the residuals and base heads of their region and the heads of their
own cell (§7.4); the residuals of a region must be almost orthogonal to the residuals and base heads
of all *earlier* regions in both directions (§7.2); the averaging over the sign $\sigma$ is what
kills the cross terms of order $\sqrt\gamma$ in (gain) (§10); the code–code term of a lift pair
needs $O(\eta)$ only inside a region (§11.6).

## 1. Setting and notation

* $X$: separable, reflexive, infinite-dimensional Banach space over $\mathbb K$ (`RCLike`), every
  operator is $\lambda I + K$ with $K$ compact. Its given norm is written $\|\cdot\|_0$ (the
  reference norm). $J : X \to H$ compact injective, $H$ an inner product space.
* $z \in \mathcal L(X)^*$ from `HasScalarTrace`: $z(I) = 1$, $z(K) = 0$ for compact $K$; so
  $z(\lambda I + K) = \lambda$.
* $N$: the preliminary norm, $d(N, \|\cdot\|_0) < \log 2$, hence $N \le 2\|\cdot\|_0$ and
  $\|\cdot\|_0 \le 2N$ (`EquivNorm.le_two_mul_of_dist_ref_lt_log_two`). We write
  $\|x\| = N(x)$, $\|f\| = N^*(f)$ (`N.dual`), $\|T\| = \|T\|_N$ (`N.opNorm`),
  $B = \{\|x\| \le 1\}$, $B^* = \{\|f\| \le 1\}$.
* Moduli. $N$ is uniformly Kadec–Klee (weak): for $\sigma > 0$ there is $\rho_N(\sigma) > 0$ with
  $u_i \rightharpoonup u$, $\|u_i\| \le 1$, $\|u_i - u\| \ge \sigma$ for all $i$ $\Rightarrow$
  $\|u\| \le 1 - \rho_N(\sigma)$. Same for $N^*$ and weak-star convergence: $\rho_{N^*}(\sigma)$.
  Rotundity (`IsRotund`, uniform form of (renorm:rot)): for $\sigma > 0$ there is
  $\rho_R(\sigma) > 0$ with $\|v\|, \|w\| \le 1$, $\|J(v - w)\| \ge \sigma$ $\Rightarrow$
  $\|v + w\| \le 2 - \rho_R(\sigma)$. All moduli may be decreased, so we assume them $\le 1$.
* Two facts used throughout: $|\lambda| \le \|\lambda I + K\|$ for compact $K$
  (`norm_le_opNorm`), hence $|z(T)| \le \|T\|$ for every $T$; and for $T = \lambda I + K$ with
  $\|T\| \le 2$, $\|K\| \le 3$.
* Bad norms: $M$ is bad at $(b, a_0)$ if some $T = \lambda I + K$, $K$ compact, has
  (renorm:class) $\|T\|_M = 1$, $|\lambda| \le 1 - 4b$; (renorm:sep) $\|J(Ty - ty)\| \ge a_0$
  whenever $|t| = 1$, $\|y\|_0 \le 4$, $\|Ky\|_0 \ge b$ (`SepCond` below); (renorm:bad) there are
  $f_i$ with $M^*(f_i) \le 1$, $f_i \to f_0$ weak-star, $M^*(f_0) \le 1 - b$,
  $M^*(f_i \circ T) \to 1$.
* Order of quantifiers in the target: given $X, J, N$ (preliminary), $0 < b < 1/10$, $a_0 > 0$,
  $\varepsilon > 0$, we construct $N'$ with $d(N', N) < \varepsilon$ and $\xi > 0$ such that no
  $M$ with $d(M, N') < \xi$ is bad at $(b, a_0)$.

## 2. Parameters

### 2.1 Definitions (`Param.lean`)

A *parameter* is $p = (x, f, a) \in X \times X^* \times \mathbb K$ (`Param`). Put
$$c_p = a - f(x), \qquad W(p) = x \otimes f + c_p z \in \mathcal L(X)^*,$$
i.e. $W(p)(T) = f(Tx) + c_p z(T)$ (`Param.W`), and the *norm metric*
$$D(p, p') = \|x - x'\| + \|f - f'\| + |a - a'| \quad (\texttt{Param.D}).$$
$\mathcal W$ (`Param.IsParam`) is the set of $p$ having a *defining sequence*: $y_i \in B$,
$g_i \in B^*$, $y_i \rightharpoonup x$, $g_i \to f$ weak-star, $g_i(y_i) \to a$. Convergence of
parameters (`Param.Conv`) is weak × weak-star × scalar convergence. For $\rho > 0$,
$$\mathcal P_\rho = \{p \in \mathcal W : \|x\|, \|f\|, |a| \le 1 - \rho,\ |c_p| \ge \rho\}
\quad (\texttt{Param.IsGood}).$$
Finally $H(p) = 1 - (\|x\| + \|f\|)/20$ and $A(p) = 1 + \delta H(p)$ (`Param.H`, `Param.A`).

### 2.2 Elementary facts (proved in `Param.lean`)

* $(0, 0, 0) \in \mathcal W$. For $p \in \mathcal W$: $\|x\|, \|f\|, |a| \le 1$ (lower
  semicontinuity), $|c_p| \le 2$, $9/10 \le H(p) \le 1$, $1 \le A(p) \le 1 + \delta$.
* (renorm:w) For $T = \lambda I + K$: $W(p)(T) = \lambda a + f(Kx)$.
* If $(y_i, g_i)$ defines $p$ then $g_i(Ty_i) \to W(p)(T)$ for every $T$ ($Ky_i \to Kx$ in norm).
* Lipschitz bounds, for $\|x\|, \|f\|, \|x'\|, \|f'\| \le 1$: $|c_p - c_{p'}| \le D(p, p')$,
  $|W(p)(T) - W(p')(T)| \le 2D(p, p')\|T\|$, $|H(p) - H(p')| \le D(p, p')/20$,
  $|A(p)^{-2} - A(p')^{-2}| \le 2|A(p) - A(p')| \le \delta D(p, p')/10$.
* $D$ is symmetric and satisfies the triangle inequality.

### 2.3 Compactness (leaf `Param.exists_conv_subseq`)

A sequence of parameters with $\|x_i\|, \|f_i\|, |a_i| \le C$ has a convergent subsequence:
`exists_weakTendsto_subseq` (separable reflexive), `exists_weakStarTendsto_subseq`, Bolzano–
Weierstrass in $\mathbb K$, applied successively.

### 2.4 Sequential closedness of $\mathcal W$ (leaf `Param.IsParam.of_conv`)

If $p_n \in \mathcal W$ and $p_n \to p$, then $p \in \mathcal W$. Proof: $X^*$ is separable
(`separableSpace_dual_of_isReflexive`); fix dense sequences $(\varphi_m)$ in $X^*$ and $(w_m)$ in
$X$. Let $(y_{n,i}, g_{n,i})_i$ define $p_n$. For each $n$ pick $i_n$ with
$|\varphi_m(y_{n,i_n}) - \varphi_m(x_n)| < 1/n$, $|g_{n,i_n}(w_m) - f_n(w_m)| < 1/n$ for
$m \le n$, and $|g_{n,i_n}(y_{n,i_n}) - a_n| < 1/n$. Then $\varphi_m(y_{n,i_n}) \to \varphi_m(x)$
for each $m$; since $\|y_{n,i_n}\| \le 1$ and $(\varphi_m)$ is dense, $y_{n,i_n} \rightharpoonup x$.
Likewise $g_{n,i_n} \to f$ weak-star, and $g_{n,i_n}(y_{n,i_n}) \to a$. So
$(y_{n,i_n}, g_{n,i_n})_n$ defines $p$.

## 3. The local test (`LocalTest.lean`)

Throughout, $T = \lambda I + K$ with $K$ compact. `SepCond J b a₀ λ K` is (renorm:sep).

### 3.1 Local test (1) (leaf `exists_localTest₁`)

**Statement.** Let $\theta = \min(\rho_N(b/4), 1)/4$ (so $0 < \theta \le 1/4$). For every
$0 \le s \le b/12$ (`LocalTest₁ N b θ s`): if $|\lambda| \le 1$, $\|T\| \le 1 + s$, $y_i \in B$,
$g_i \in B^*$, $y_i \rightharpoonup y$, $g_i \to g$ weak-star, $\|g\| \le 1 - b/2$ and
$|g_i(Ty_i)| \ge 1 - s$ for all $i$, then $\|y\| \le 1 - 4\theta$.

**Proof.** Pass to a subsequence with $g_i(y_i) \to \alpha$. Since $Ky_i \to Ky$ in norm and
$g_i \to g$ weak-star with $\|g_i\| \le 1$, $g_i(Ty_i) = \lambda g_i(y_i) + g_i(Ky_i) \to
\lambda\alpha + g(Ky)$, so $|\lambda\alpha + g(Ky)| \ge 1 - s$. Also
$|g(Ty)| \le \|g\|\,\|T\|\,\|y\| \le (1 - b/2)(1 + s)$ ($\|y\| \le 1$ by lower semicontinuity).
Hence $|\lambda||\alpha - g(y)| = |\lambda\alpha + g(Ky) - g(Ty)| \ge 1 - s - (1 - b/2)(1 + s)
\ge b/2 - 2s \ge b/3$, so $|\alpha - g(y)| \ge b/3$. As $g_i(y_i - y) \to \alpha - g(y)$ and
$|g_i(y_i - y)| \le \|y_i - y\|$, eventually $\|y_i - y\| \ge b/4$. The uniform Kadec–Klee
property of $N$ (applied to a tail) gives $\|y\| \le 1 - \rho_N(b/4) \le 1 - 4\theta$. ∎

### 3.2 Local test (2): $|c_p|$ and $\|f\|$ (leaves `localTest₂_c`, `localTest₂_f`)

Let $0 < s \le \theta/4$, $|\lambda| \le 1$, $\|T\| \le 1 + s$, $p = (x, f, a) \in \mathcal W$ with
$\|x\| \le 1 - \theta$ and $|W(p)(T)| \ge 1 - s$.

* $|c_p| \ge \theta/2$. Indeed $W(p)(T) - f(Tx) = \lambda c_p$ and
  $|f(Tx)| \le (1 + s)(1 - \theta)$, so $|c_p| \ge |\lambda||c_p| \ge 1 - s - (1 + s)(1 - \theta)
  \ge \theta - 2s \ge \theta/2$.
* $\|f\| \le 1 - \rho_{N^*}(\theta/4)$ whenever $p \in \mathcal W$ and $|c_p| \ge \theta/2$: for a
  defining sequence, $(g_i - f)(y_i) = g_i(y_i) - f(y_i) \to a - f(x) = c_p$, so eventually
  $\|g_i - f\| \ge |(g_i - f)(y_i)| \ge \theta/4$; apply the dual uniform Kadec–Klee property
  to a tail.

### 3.3 Local test (2): $|a|$ (leaf `localTest₂_a`)

Let $\rho_3 = \rho_R(a_0/2)$. Assume $0 < s \le \min(b, \rho_3/8, 1)$, $|\lambda| \le 1 - 4b$,
(renorm:sep), $\|T\| \le 1 + s$, $p \in \mathcal W$, $|W(p)(T)| \ge 1 - s$. Then
$|a| \le 1 - \rho_3/2$.

**Proof.** Let $(y_i, g_i)$ define $p$ and let $\epsilon > 0$ with $\epsilon \le b/2$. For large
$i$, $|g_i(y_i)| \ge |a| - \epsilon$ and $|g_i(Ty_i)| \ge 1 - s - \epsilon$ (§2.2). Choose
$|t| = 1$ with $t\,g_i(y_i)\,\overline{g_i(Ty_i)} \ge 0$; then
$|g_i(ty_i + Ty_i)| = |g_i(y_i)| + |g_i(Ty_i)|$. Put $v = Ty_i/(1 + s)$, $w = ty_i/(1 + s)$:
$\|v\|, \|w\| \le 1$ and $\|v + w\| \ge (|a| + 1 - s - 2\epsilon)/(1 + s)$. Now
$\|Ky_i\| = \|Ty_i - \lambda y_i\| \ge 1 - s - \epsilon - (1 - 4b) \ge 2b$, so
$\|Ky_i\|_0 \ge b$; and $\|y_i\|_0 \le 2$. By (renorm:sep), $\|J(Ty_i - ty_i)\| \ge a_0$, so
$\|J(v - w)\| \ge a_0/(1 + s) \ge a_0/2$. Rotundity gives $\|v + w\| \le 2 - \rho_3$, hence
$|a| \le (1 + s)(2 - \rho_3) - 1 + s + 2\epsilon \le 1 - \rho_3 + 3s + 2\epsilon$. Let
$\epsilon \to 0$ and use $s \le \rho_3/8$. ∎

### 3.4 Local test (2), assembled (`exists_localTest₂`, proved from the three leaves)

Given $\theta \in (0, 1/4]$ put $s = \min(b/12, \theta/4, \rho_3/8)$ and
$\rho = \min(\theta/2, \rho_{N^*}(\theta/4), \rho_3/2)$. Then (`LocalTest₂ N J z b a₀ θ s ρ`): for
$|\lambda| \le 1 - 4b$, (renorm:sep), $\|T\| \le 1 + s$, $p \in \mathcal W$ with
$\|x\| \le 1 - \theta$ and $|W(p)(T)| \ge 1 - s$, we have $p \in \mathcal P_\rho$:
$\|x\| \le 1 - \theta \le 1 - \rho$; $|c_p| \ge \theta/2 \ge \rho$ (§3.2); $\|f\| \le 1 - \rho$
(§3.2); $|a| \le 1 - \rho$ (§3.3). Both local tests persist for smaller $s$ (the hypotheses
become stronger).

## 4. The drop (renorm:drop) (`Drop.lean`, leaf `exists_drop`)

**Statement** (`Drop N r κ`). For $r > 0$ let
$\kappa(r) = \min\big(1/100,\ \tfrac{r}{480}\min(\rho_N(r/24), \rho_{N^*}(r/24))\big)$. If
$\|x_i\|, \|f_i\| \le 1$, $p_i \to p$ and $D(p_i, p) \ge r/4$ for all $i$, then for every
$\epsilon > 0$, eventually $H(p_i) \le H(p) - \kappa + \epsilon$.

**Proof.** Suppose not: along a subsequence $H(p_i) > H(p) - \kappa + \epsilon$. Since
$a_i \to a$, eventually $\|x_i - x\| + \|f_i - f\| \ge r/6$, so along a further subsequence
either $\|x_i - x\| \ge r/12$ for all $i$, or $\|f_i - f\| \ge r/12$ for all $i$; and the norms
converge: $\|x_i\| \to L$, $\|f_i\| \to L'$. Say the first. Weak lower semicontinuity gives
$\|x\| \le L$ and $\|f\| \le L'$; $r/12 \le \|x_i - x\| \le \|x_i\| + \|x\|$ gives
$L \ge r/24$. For $\epsilon' > 0$ small and $i$ large, $\|x_i\| \le L + \epsilon'$, and the
uniform Kadec–Klee property applied to $x_i/(L + \epsilon')$ (separation
$(r/12)/(L + \epsilon') \ge r/24$) gives $\|x\| \le (L + \epsilon')(1 - \rho_N(r/24))$; so
$\|x\| \le L - L\rho_N(r/24) \le L - \tfrac{r}{24}\rho_N(r/24)$. Hence
$\lim H(p_i) = 1 - (L + L')/20 \le H(p) - \tfrac{r}{480}\rho_N(r/24) \le H(p) - \kappa$,
contradicting $H(p_i) > H(p) - \kappa + \epsilon$. The second case is the same with the dual
uniform Kadec–Klee property. ∎

`Drop N r κ` is monotone in $\kappa$, so we may always assume $\kappa \le 1/100$.

## 5. The order of choices (`Choice`, in `Scheme.lean`)

Constants are chosen in the order $b$ (given); $\theta$ (§3.1); $s, \rho$ (§3.4); $\delta$;
$\gamma$; $r$; $\kappa = \kappa(r)$ (§4); $d, \eta$; $\xi$. The predicate
`Choice θ s ρ δ γ r κ d η ξ` is the conjunction of
$$0 < \theta \le \tfrac14,\quad 0 < s \le \tfrac\theta4,\quad 0 < \rho \le \tfrac\theta2,$$
$$0 < \delta \le \tfrac{\rho\theta s}{1000},\quad 0 < \gamma,\ \sqrt\gamma \le
\tfrac{\delta\rho}{1000},\quad 0 < r \le \tfrac{\gamma\rho^2}{1000},\quad 0 < \kappa \le
\tfrac1{100},$$
$$0 < d,\ \eta,\ \xi \le \tfrac{\delta\kappa\gamma\rho^2}{10^4}.$$
(The conditions $b > 0$ and $s \le b/12$ enter through the local tests, which are separate
hypotheses.) Consequences used below (each leaf derives the ones it needs; $C := 1 + 1.1\delta$):
$\delta \le \rho/40$, $\delta \le \theta/16$, $\delta \le s/1000$; $\gamma \le \sqrt\gamma \le 1$;
$3r/\rho + 8\sqrt\gamma \le \delta/20$; $10r + 6\eta + 62\sqrt\gamma \le \rho^2/4$;
$C^2 e^{2\xi} \le 1 + s$; $e^{-2\xi} > C^2(1 - s)$; $C(1 - 4\theta) \le 1 - 3\theta$;
$5\xi + (128\eta + 84r)/\rho + 40d < \gamma\rho$; $\xi \le \delta\kappa/40$;
$130\eta/\rho + 40d \le \delta\kappa/4$. Existence: take $\delta = \min(\rho\theta s/1000,
\varepsilon/2)$ (then $\log C \le 1.1\delta < \varepsilon$), $\gamma = (\delta\rho/1000)^2$,
$r = \gamma\rho^2/1000$, $\kappa$ from §4, $d = \eta = \xi = \delta\kappa\gamma\rho^2/10^4$.

## 6. Regions and cells (leaf `exists_partition`, `Families.lean`)

$X \times X^* \times \mathbb K$ is separable for $D$; let $(q_n)$ be $D$-dense (from dense
sequences in $X$, $X^*$, $\mathbb K$ via a pairing of $\mathbb N^3$ with $\mathbb N$). The *region*
of $p$ is the least $n$ with $D(p, q_n) < r/2$, its *cell index* the least $m$ with
$D(p, q_m) < d/2$; the *cell* of $p$ is the pair (region, cell index). A cell $(n, m)$ is
*active* if it contains a point of $\mathcal P_\rho$. For each active cell choose a
representative $\mathrm{rep}(n, m) \in \mathcal P_\rho$ in it, and for each region containing an
active cell a base point $\mathrm{base}(n) \in \mathcal P_\rho$ in it; elsewhere use $(0,0,0)$.
Properties (fields of the structure `Partition`):

* (P1) every $p \in \mathcal P_\rho$ lies in an active cell $(n, m)$ and
  $D(p, \mathrm{rep}(n, m)) < d$;
* (P2) for active $(n, m)$: $\mathrm{rep}(n, m), \mathrm{base}(n) \in \mathcal P_\rho$ and
  $D(\mathrm{rep}(n, m), \mathrm{base}(n)) < r$;
* (P3) *escape*: for every parameter $q$ there is $n_0$ with $D(\mathrm{rep}(n, m), q) \ge r/4$
  for all active $(n, m)$ with $n \ge n_0$ (take $q_{n_0 - 1}$ with $D(q, q_{n_0 - 1}) < r/4$: a
  point of region $n \ge n_0$ is not in the ball of radius $r/2$ about $q_{n_0 - 1}$);
* (P4) $\mathrm{base}(n) \in \mathcal W$ and $\|x_{\mathrm{rep}(n,m)}\|, \|f_{\mathrm{rep}(n,m)}\|
  \le 1$ for all $n, m$.

Notation: for a cell $(n, m)$ write $x_c, f_c, a_c, c_c$ for the data of $\mathrm{rep}(n,m)$,
$A_c = A(\mathrm{rep}(n,m))$, and $x_n, f_n, c_n$ for those of $\mathrm{base}(n)$. For active
cells: $|c_c - c_n| \le D < r$, $|c_n| \ge \rho$, $|c_c| \le 2$, and the coefficient
$\beta_c = (1 - \gamma)c_c/c_n$ has $|\beta_c| \le 2/\rho$ and $|\beta_c - 1| \le \gamma + r/\rho$.

## 7. The finite families (`Families.lean`)

### 7.1 Required properties (fields of the structure `Families`; $n, n'$ regions, $(n, m)$ cells)

*Residuals of region $n$*: a finite index set $R_n$, vectors $u_{n,k}$, functionals $v_{n,k}$.

* (R1) $\|x_n + u_{n,k}\| \le 1$, $\|f_n + v_{n,k}\| \le 1$ (so $\|u_{n,k}\|, \|v_{n,k}\| \le 2$);
* (R2) $|v_{n,k}(u_{n,k}) - c_n| \le \eta$; $|v_{n',k'}(u_{n,k})| \le \eta$ for
  $(n, k) \ne (n', k')$ (same or different regions);
* (R3) for $n' \le n$: $|f_{n'}(u_{n,k})| \le \eta$ and $|v_{n,k}(x_{n'})| \le \eta$ (own and
  earlier base heads);
* (R4) uniform weak nullity: for $\varphi \in X^*$, $w \in X$, $\epsilon > 0$ there is $n_0$ with
  $|\varphi(u_{n,k})|, |v_{n,k}(w)| \le \epsilon$ for $n \ge n_0$, $k \in R_n$.

*Allowed residual distribution of cell $(n, m)$*: $R_{n,m} \subset R_n$ with weights
$w_{n,m,k} \ge 0$, $\sum_k w_{n,m,k} = 1$, and

* (A1) $|f_c(u_{n,k})| \le \eta$, $|v_{n,k}(x_c)| \le \eta$ for $k \in R_{n,m}$;
* (A2) $\|\sum_k w_k u_{n,k}\| \le \eta$, $\|\sum_k w_k v_{n,k}\| \le \eta$, and
  $|\sum_k w_k v_{n,k}(Tu_{n,k}) - c_n z(T)| \le \eta\|T\|$ for every operator $T$.

*Codes of cell $(n, m)$*: a finite index set $Q_{n,m}$, weights $\omega_j \ge 0$ summing to 1,
vectors $e_{n,m,j}$, functionals $e^*_{n,m,j}$ with

* (C1) $\|e\| \le 3$, $\|e^*\| \le 3$, $e^*_{n,m,j}(e_{n,m,j}) = 1$;
* (C2) $|\sum_j \omega_j e^*_j(Te_j) - z(T)| \le \eta\|T\|$ for every $T$;
* (C3) $|e^*_{n',m',j'}(e_{n,m,j})| \le \eta$ for $(n, m, j) \ne (n', m', j')$;
* (C4) $|e^*(x_n)|, |f_n(e)| \le \eta$; $|e^*(u_{n,k})|, |v_{n,k}(e)| \le \eta$ for
  $k \in R_n$; $|e^*(x_c)|, |f_c(e)| \le \eta$ (base heads and residuals of the region, heads of
  the own representative);
* (C5) uniform weak nullity along regions: for $\varphi$, $w$, $\epsilon$ there is $n_0$ with
  $|\varphi(e_{n,m,j})|, |e^*_{n,m,j}(w)| \le \epsilon$ for $n \ge n_0$, all $m$, $j \in Q_{n,m}$.

From (R4), (C5) and compactness of $K$: if $n_i \to \infty$ then $\|Ku_{n_i,k_i}\| \to 0$,
$\|Ke_{n_i,m_i,j_i}\| \to 0$, $\|v_{n_i,k_i} \circ K\| \to 0$, $\|e^*_{n_i,m_i,j_i} \circ K\| \to 0$
(for the last two: a compact operator maps bounded weak-star null sequences of functionals,
composed on the right, to norm null ones, leaf `tendsto_dual_comp_of_isCompactOperator`).

### 7.2 Residuals of one region (leaves `exists_residual_seq`, `exists_mazur`)

Fix $p = (x_0, f_0, a_0) \in \mathcal W$ with defining sequence $(y_k, g_k)$, finite sets of test
vectors $\mathcal X \subset X$ and test functionals $\mathcal F \subset X^*$, and $\epsilon > 0$.
Put $u_k = y_k - x_0$, $v_k = g_k - f_0$: then $x_0 + u_k \in B$, $f_0 + v_k \in B^*$,
$u_k \rightharpoonup 0$, $v_k \to 0$ weak-star, $v_k(u_k) \to a_0 - f_0(x_0) = c_{p}$. Passing to
a tail and thinning inductively (choose $k_{l}$ so large that $|v_{k_l}(u_{k_{l'}})|$,
$|v_{k_{l'}}(u_{k_l})| \le \epsilon$ for $l' < l$) we get a sequence with: (R1); diagonal
$|v_k(u_k) - c_p| \le \epsilon$; off-diagonal $\le \epsilon$; $|f_0(u_k)|, |v_k(x_0)| \le \epsilon$;
$|\varphi(u_k)|, |v_k(w)| \le \epsilon$ for $\varphi \in \mathcal F$, $w \in \mathcal X$; and still
$u_k \rightharpoonup 0$, $v_k \to 0$ weak-star, $v_k(u_k) \to c_p$ (`exists_residual_seq`).

*Mazur step* (`exists_mazur`): for such sequences and $\epsilon' > 0$ there are a finite
set $S$ and convex weights $w$ on $S$ with $\|\sum w_k u_k\|, \|\sum w_k v_k\| \le \epsilon'$,
$|\sum w_k v_k(Tu_k) - c_p z(T)| \le \epsilon'\|T\|$ for all $T$, and
$$\textstyle\sup_{g \in B^*}\sum_k w_k|g(u_k)| \le \epsilon', \qquad
\sup_{y \in B}\sum_k w_k|v_k(y)| \le \epsilon' \qquad\text{(renorm:abs)}.$$
Proof: the following sequences are weakly null: $u_k$ in $X$; $v_k$ in $X^*$ (reflexive);
$\mathrm{ev}(u_k, v_k) - c_p z$ in $\mathcal L(X)^*$ (weak-star null since for $T = \lambda I + K$,
$v_k(Tu_k) = \lambda v_k(u_k) + v_k(Ku_k) \to \lambda c_p = c_p z(T)$, and weak-star = weak because
$\mathcal L(X)$ is reflexive); $g \mapsto |g(u_k)|$ in $C(K_1, \mathbb R)$ and
$y \mapsto |v_k(y)|$ in $C(K_2, \mathbb R)$, where $K_1 = \{\|g\|_0 \le 2\}$ with the weak-star
topology and $K_2 = \{\|y\|_0 \le 2\}$ with the weak topology are compact (Banach–Alaoglu,
reflexivity) and contain $B^*$, $B$ (bounded pointwise null sequences in $C(K)$ are weakly null,
`weakTendsto_zero_of_tendsto_pointwise`). Mazur's lemma in the product (over $\mathbb R$),
or iterated on convex blocks, gives one convex combination making all five norms small. The
operator-norm bound uses $\|T\|_0 \le 4\|T\|$.

### 7.3 Deletion (leaf `ResidualFamily.exists_allowed`)

Given a region family with (R1), Mazur bounds $\epsilon'$ and (renorm:abs) with $\epsilon'^2$,
$\epsilon' \le 1/4$, and a head $(x_c, f_c) \in B \times B^*$, let
$R' = \{k : |f_c(u_k)| \le \epsilon',\ |v_k(x_c)| \le \epsilon'\}$. By Markov's inequality the
discarded mass is $m \le 2\epsilon'$; renormalize $w'_k = w_k/(1 - m)$ on $R'$. Then
$\|\sum_{R'} w'_k u_k\| \le (\epsilon' + 2m)/(1 - m) \le 10\epsilon'$, the same for $v$, and
$|\sum_{R'} w'_k v_k(Tu_k) - c_p z(T)| \le 2(\epsilon' + 6m)\|T\| \le 26\epsilon'\|T\|$ (each term
$|v_k(Tu_k) - c_p z(T)| \le 6\|T\|$). With $\epsilon' = \eta/26$ we get (A1), (A2).

### 7.4 Codes of one cell (leaves `exists_code_seq`, `exists_mazur`)

Given finite test sets $\mathcal X, \mathcal F$ and $\epsilon > 0$: take $w_k$ with $\|w_k\| = 1$,
$w_k \rightharpoonup 0$ (`exists_unit_weakTendsto_zero`, renormalized for $N$), $\varphi_k$ with
$\|\varphi_k\| = 1$, $\varphi_k(w_k) = 1$; a subsequence $\varphi_k \to \varphi$ weak-star; then
$(\varphi_k - \varphi)(w_k) = 1 - \varphi(w_k) \to 1$; put $e_k = w_k$,
$e^*_k = (\varphi_k - \varphi)/(1 - \varphi(w_k))$ once $|1 - \varphi(w_k)| \ge 2/3$ (so
$\|e^*_k\| \le 3$). Thin as in §7.2 so that $|e^*_l(e_k)| \le \epsilon$ for $k \ne l$ and all test
pairings are $\le \epsilon$ (`exists_code_seq`). Then $\mathrm{ev}(e_k, e^*_k) - z$ is weakly null
in $\mathcal L(X)^*$ ($e^*_k(Te_k) = \lambda + e^*_k(Ke_k) \to \lambda$), and Mazur gives (C2) on
a finite tail (`exists_mazur`).

### 7.5 The recursion (leaf `exists_families`) and the scheme (`exists_partition`, `exists_families`)

Fix dense sequences $(\varphi_i) \subset X^*$, $(w_i) \subset X$. Choose the residual families
by recursion on $n$, applying §7.2 to $\mathrm{base}(n)$ with tolerance
$\min(\eta/26, 1/(n+1))^2$ and test sets: $x_{n'}, f_{n'}$ ($n' < n$), all residuals of the
regions $n' < n$ (both as vectors and as functionals), and $\varphi_i, w_i$ for $i \le n$; then
§7.3 for every cell. Then choose the code families by recursion along an enumeration of
$\mathbb N \times \mathbb N$, applying §7.4 to cell $(n, m)$ with tolerance
$\min(\eta, 1/(n+1))$ and test sets: $x_n, f_n, x_c, f_c$, the residuals of region $n$, all codes
of earlier cells (both ways), and $\varphi_i, w_i$ for $i \le n$. Every requirement of §7.1 only
involves finitely many earlier objects, so the recursion goes through (strong recursion with `Classical.choose`). (R4) follows from the tolerance $1/(n+1)$ against $\varphi_i$,
$i \le n$, density, and $\|u\| \le 2$; (C5) likewise.

## 8. The lifts (`Scheme.lean`)

A *lift* $\ell = (n, m, k, j, \sigma)$ is *valid* if $(n, m)$ is active, $k \in R_{n,m}$,
$j \in Q_{n,m}$; $\sigma \in \{\pm1\}$. With $s_\sigma = \sigma\sqrt\gamma$:
$$Y_\ell = A_c\,(x_c + u_{n,k} + s_\sigma e_{n,m,j}),\qquad
G_\ell = A_c\,(f_c + \beta_c v_{n,k} + s_\sigma c_c e^*_{n,m,j}).\qquad\text{(renorm:lift)}$$
$U = \{Y_\ell\}$, $V = \{G_\ell\}$ over valid $\ell$.

### 8.1 Size (leaf `Families.norm_Y_le`, `Families.dual_G_le`)

$\|Y_\ell\| \le (1 + \delta)(1 + r + 3\sqrt\gamma)$ and, using
$\|f_c + \beta_c v\| \le \|f_n + v\| + \|f_c - f_n\| + |\beta_c - 1|\|v\| \le 1 + r + 2r/\rho +
2\gamma$, $\|G_\ell\| \le (1 + \delta)(1 + 3r/\rho + 8\sqrt\gamma)$. With
$3r/\rho + 8\sqrt\gamma \le \delta/20$ and $\delta \le 1$: both are $\le C = 1 + 1.1\delta$
(renorm:size).

### 8.2 Pairing (leaf `Families.norm_G_Y_le_one`)

For valid $\ell = (n, m, k, j, \sigma)$, $\ell' = (n', m', k', j', \sigma')$: $|G_{\ell'}(Y_\ell)| \le
1$. Write $Y = A(x + u + se)$, $G' = A'(f' + \beta'v' + s'c'e'^*)$. The five *code terms*
$sf'(e)$, $s\beta'v'(e)$, $s'c'e'^*(x)$, $s'c'e'^*(u)$, $ss'c'e'^*(e)$ have total modulus
$\le 60\sqrt\gamma/\rho$. For the remaining four terms $f'(x) + f'(u) + \beta'v'(x) + \beta'v'(u)$:

* *same region* ($n = n'$): $|f'(u)| \le |f_n(u)| + 2r \le \eta + 2r$;
  $|\beta'v'(x)| \le (2/\rho)(\eta + 2r)$; $\beta'v'(u) = \mathbf 1_{k = k'}(1 - \gamma)c' +
  O(2\eta/\rho)$; and $|f'(x) + \mathbf 1_{k=k'}(1-\gamma)c'| \le \max(|f'(x)|,
  |a'| + 2r + 2\gamma) \le 1 - \rho + 2r + 2\gamma$ (as $f'(x') + c' = a'$, $\|x - x'\| < 2r$);
* *$Y$ later* ($n' < n$): $|f'(u)| \le \eta + 2r$ (R3), $|\beta'v'(u)| \le 2\eta/\rho$ (R2), and
  $|(f' + \beta'v')(x)| \le \|f' + \beta'v'\|\,\|x_n\| + (1 + 4/\rho)r
  \le (1 + 3r/\rho + 2\gamma)(1 - \rho) + 5r/\rho$;
* *$G$ later* ($n < n'$): $|f'(x + u)| \le (1 - \rho)(1 + r)$ ($x_n + u \in B$),
  $|\beta'v'(x)| \le (2/\rho)(\eta + 2r)$ (R3 for the later $v'$), $|\beta'v'(u)| \le 2\eta/\rho$.

In all cases $|G'(Y)| \le AA'(1 - \rho + (10r + 6\eta + 62\sqrt\gamma)/\rho) \le
(1 + \delta)^2(1 - \rho + \rho/4) \le 1$ using `Choice` ($\delta \le \rho/40$).

## 9. The new norm (gauge toolbox, `Renorming/Norms/Gauge.lean`)

$N' = N.\mathrm{perturb}\,V\,U$, the norm whose closed unit ball is
$B' = \overline{\mathrm{aconv}}((B \cap V^\circ) \cup U)$. With $C = 1 + 1.1\delta$, §8.1 and §8.2:

* (N1) $N'(u) \le 1$ for $u \in U$ (`perturb_le_one_of_mem_right`);
* (N2) if $t < N'(w)$ then $t < N(w)$ or $t < |v(w)|$ for some $v \in V$
  (`lt_or_exists_lt_of_lt_perturb`);
* (N3) if $t < N'^*(h)$ then $t < |h(y)|$ for some $y \in (B \cap V^\circ) \cup U$
  (`exists_lt_of_lt_dual_perturb`);
* (N4) $N'^*(v) \le 1$ for $v \in V$ (`dual_perturb_le_one_of_mem` and §8.2);
* (N5) $N' \le CN$, $N \le CN'$ (`perturb_le_mul`, `le_mul_perturb`), so
  $d(N', N) \le \log C < \varepsilon$ (`dist_perturb_le`).

Operator norms: $\|T\|_N \le C^2\|T\|_{N'}$; if $d(M, N') < \xi$ then
$\|T\|_{N'} \le e^{2\xi}\|T\|_M$ and $N'^* \le e^{\xi}M^*$, $M^* \le e^{\xi}N'^*$
(`Exclude.lean`, proved).

## 10. The gain (renorm:gain) (leaf `Families.gain`, `Gain.lean`)

**Statement.** Assume `Choice` and that $N'$ satisfies (N1), (N4) for the lifts (only that).
For every $p \in \mathcal P_\rho$ and every operator $T$:
$$|W(p)(T)| \le A(p)^{-2}\|T\|_{N'} + \Big(\frac{6\eta}{\rho} + 3d\Big)\big(\|T\|_N +
\|T\|_{N'}\big).$$

**Proof.** Let $(n, m)$ be the cell of $p$ (P1), with representative $\bar p$, $D(p, \bar p) < d$.
Average $G_\ell(TY_\ell)$ over $\ell = (n, m, k, j, \sigma)$ with weights
$w_{n,m,k}\,\omega_{n,m,j}/2$. Expanding (renorm:lift), the terms linear in $s_\sigma$ cancel
and $s_\sigma^2 = \gamma$, so with $\bar u = \sum_k w_k u_k$, $\bar v = \sum_k w_k v_k$:
$$\frac{\mathbb E\,G_\ell(TY_\ell)}{A_{\bar p}^2} = f(Tx) + f(T\bar u) + \beta\bar v(Tx) +
\beta\sum_k w_k v_k(Tu_k) + \gamma c\sum_j\omega_j e^*_j(Te_j)$$
($x, f, c, \beta$ those of $\bar p$). By (A2), (C2) and $\beta c_n = (1 - \gamma)c$, this is
$W(\bar p)(T) + \mathcal E$ with $|\mathcal E| \le (1 + 4/\rho + 2\gamma)\eta\|T\| \le
(6\eta/\rho)\|T\|$. Each $|G_\ell(TY_\ell)| \le N'^*(G_\ell)\|T\|_{N'}N'(Y_\ell) \le
\|T\|_{N'}$ by (N1), (N4). Hence
$|W(\bar p)(T)| \le A_{\bar p}^{-2}\|T\|_{N'} + (6\eta/\rho)\|T\|$. Finally
$|W(p)(T) - W(\bar p)(T)| \le 2d\|T\|$ and $|A_{\bar p}^{-2} - A(p)^{-2}| \le \delta d/10 \le d$
(§2.2). ∎

## 11. Excluding large evaluations (`Exclude.lean`)

Fix `Choice`, the scheme, $N'$ as in §9, and suppose $M$ with $d(M, N') < \xi$ is bad via
$T = \lambda I + K$, $f_i$, $f_0$. Then $\|T\|_{N'} \le e^{2\xi}$ and
$\|T\| \le C^2 e^{2\xi} \le 1 + s \le 2$ (§9); $\|K\| \le 3$.

### 11.1 Selection (leaf `Standing.exists_selection`)

There are $y_i \in (B \cap V^\circ) \cup U$, $g_i \in B^* \cup V$ and $y$ with
$y_i \rightharpoonup y$, $\|y\| \le 1 - 3\theta$, and (renorm:large): for every $\epsilon > 0$,
eventually $|g_i(Ty_i)| \ge e^{-2\xi} - \epsilon$.

*Proof.* $N'^*(f_i \circ T) \ge e^{-\xi}M^*(f_i \circ T) \to e^{-\xi}$; by (N3) choose
$y_i \in (B \cap V^\circ) \cup U$ with $|f_i(Ty_i)| > N'^*(f_i \circ T) - 1/(i + 1)$. As
$\|y_i\| \le C$, pass to $y_i \rightharpoonup y$. Since $\|f_i\| \le CN'^*(f_i) \le Ce^\xi$ and
$\|f_0\| \le Ce^\xi(1 - b)$, local test (1) applies to $y_i/C$, $f_i/(Ce^\xi)$ (on a tail where
$|f_i(Ty_i)| \ge C^2 e^\xi(1 - s)$, possible as $e^{-\xi} > C^2e^\xi(1 - s)$) and gives
$\|y/C\| \le 1 - 4\theta$, so $\|y\| \le C(1 - 4\theta) \le 1 - 3\theta$. For $g_i$: with
$t_i = e^{-\xi}|f_i(Ty_i)| - 1/(i+1)$ we have $t_i < N'(Ty_i)$ (as
$|f_i(Ty_i)| \le e^\xi N'(Ty_i)$), so by (N2) either $t_i < N(Ty_i)$, and we take a norming
functional $g_i \in B^*$ of $Ty_i$, or $t_i < |v(Ty_i)|$ for some $v \in V$, and we take $g_i = v$.
Then $|g_i(Ty_i)| > t_i$ and $\liminf t_i \ge e^{-2\xi}$. ∎

### 11.2 At most one lifted side (leaf `Standing.not_large_old`)

Assume $\|y_i\|, \|g_i\| \le C$, for each $i$ $\|y_i\| \le 1$ or $\|g_i\| \le 1$,
$y_i \rightharpoonup y$, $\|y\| \le 1 - 3\theta$, (renorm:large). Then contradiction.
*Proof.* Along a subsequence either all $\|y_i\| \le 1$ (put $y_i' = y_i$, $g_i' = g_i/C$) or all
$\|g_i\| \le 1$ ($y_i' = y_i/C$, $g_i' = g_i$). Pass to a subsequence along which
$(y_i', g_i', g_i'(y_i'))$ converges to $p \in \mathcal W$. Then $\|x\| \le 1 - 3\theta$ and
$|W(p)(T)| = \lim|g_i'(Ty_i')| \ge e^{-2\xi}/C \ge 1 - s$, so $p \in \mathcal P_\rho$ (local test
(2)), and by §10 and $A(p) \ge 1 + 0.9\delta$,
$e^{-2\xi}/C \le (1 + 0.9\delta)^{-2}e^{2\xi} + 3(6\eta/\rho + 3d)e^{2\xi}$, which `Choice`
excludes (both sides times $C$: left $\ge 1 - 2\xi$, right $\le 1 - \delta/2$). ∎

### 11.3 Both sides lifted: the case split (leaf `Standing.not_newCase`, combinator)

Now $y_i = Y_{\ell_i}$, $g_i = G_{\ell_i'}$ with valid lifts $\ell_i = (n_i, m_i, k_i, j_i, \sigma_i)$,
$\ell_i' = (n_i', \dots)$. Pass to subsequences: (a) if $n_i$ is bounded along a subsequence,
then (finitely many $(n, k)$, $k \in R_n$) $n_i = n$, $k_i = k$ constant; otherwise
$n_i \to \infty$ and (b) $n_i' < n_i$ for all $i$, or (b') $n_i' > n_i$ for all $i$, or (c)
$n_i' = n_i$ for all $i$, and then the pattern ($k_i = k_i'$?, $(m_i, j_i) = (m_i', j_i')$?,
$\sigma_i$, $\sigma_i'$) is constant.

### 11.4 Case (a) (leaf `Standing.not_newCase_bdd`)

With $\bar y = A(\mathrm{base}(n))(x_n + u_{n,k})$: $\|y_i - \bar y\| \le |A_c - A_n| + A_c r +
3A_c\sqrt\gamma \le 3r + 6\sqrt\gamma$; weak lower semicontinuity gives $\|y - \bar y\| \le
3r + 6\sqrt\gamma$, so $\|y_i - y\| \le 6r + 12\sqrt\gamma$ and
$|g_i(Ty_i)| \le C\|T\|(\|y\| + 6r + 12\sqrt\gamma) \le C^3e^{2\xi}(1 - 3\theta + 6r +
12\sqrt\gamma) < e^{-2\xi}$ (`Choice`), contradicting (renorm:large).

### 11.5 Case (b): distinct regions (leaves `Standing.not_newCase_lt`, `Standing.not_newCase_gt`)

*Primal side later* ($n_i' < n_i \to \infty$). Replace $y_i$ by $A_{c_i}x_{n_i}$:
$g_i(Ty_i) - A_c g_i(Tx_n) = A_c[g_i(T(x_c - x_n)) + g_i(Ts e) + \lambda g_i(u) + g_i(Ku)]$ with
$|g_i(u)| \le (1 + \delta)(\eta + 2r + 2\eta/\rho + 12\sqrt\gamma)$ by (R2), (R3) (the earlier
base head and residual against the later residual) and $\|Ku_{n_i,k_i}\| \to 0$ (R4). So
$|g_i(Ty_i)| \le (1 + \delta)C^3e^{2\xi}(1 - \rho) + 2C(4r + 3\eta/\rho + 18\sqrt\gamma) + o(1)
< e^{-2\xi}$.

*Dual side later* ($n_i < n_i' \to \infty$). Replace $g_i$ by $A_{c'}f_{n'}$:
$g_i - A'f_{n'} = A'[(f' - f_{n'}) + \beta'v' + s'c'e'^*]$ and
$|v'(y_i)| \le (1 + \delta)(2\eta + 2r + 6\sqrt\gamma)$ (R3 for the later $v'$ against the earlier
base head, R2), $\|v'_{n_i',k_i'} \circ K\| \to 0$. So
$|g_i(Ty_i)| \le (1 + \delta)C^3e^{2\xi}(1 - \rho) + 2C(6r + 4\eta + 20\sqrt\gamma)/\rho + o(1)
< e^{-2\xi}$.

### 11.6 Case (c): the comparison (leaf `Families.compare`)

For valid $\ell = (n, m, k, j, \sigma)$, $\ell' = (n, m', k', j', \sigma')$ in the same region,
$|\lambda| \le 1$, $\|T\| \le 2$, $\bar p \in \{\mathrm{rep}(n,m), \mathrm{rep}(n,m')\}$, and
$$1 - t = \mathbf 1_{k = k'}(1 - \gamma) + \mathbf 1_{(m,j) = (m',j')}\sigma\sigma'\gamma:$$
$$\Big|\frac{G_{\ell'}(TY_\ell)}{A_cA_{c'}} - (1 - t)W(\bar p)(T) - t f_{\bar p}(Tx_{\bar p})\Big|
\le \frac{14\eta}{\rho} + \mathbf 1_{m \ne m'}\frac{21r}{\rho} + \frac{10}{\rho}\big(\|Ku\| +
\|Ke\| + \|v' \circ K\| + \|e'^* \circ K\|\big)$$
($u = u_{n,k}$, $e = e_{n,m,j}$, $v' = v_{n,k'}$, $e'^* = e^*_{n,m',j'}$). *Proof.* Write
$G'(TY)/(AA') = \lambda\Pi + \Xi$ with $\Pi = G'(Y)/(AA')$ (nine terms) and
$\Xi = G'(KY)/(AA')$. In $\Pi$: $f'(u)$ is $\le \eta$ by (A1) if $m = m'$, else
$\le \eta + 2r$ by (R3); $s f'(e)$ by (C4); $\beta'v'(x)$ by (A1)/(R3); $\beta'v'(u) =
\mathbf 1_{k=k'}(1 - \gamma)c' + O(2\eta/\rho)$ by (R2); $s\beta'v'(e)$, $s'c'e'^*(u)$ by (C4);
$s'c'e'^*(x)$ by (C4) (own cell or base head $+ 3r$); $ss'c'e'^*(e) =
\mathbf 1_{(m,j)=(m',j')}\sigma\sigma'\gamma c'$ up to $2\gamma\eta$ by (C1), (C3). In $\Xi$ every
term but $f'(Kx)$ contains $Ku$, $Ke$, $v' \circ K$ or $e'^* \circ K$. Finally replacing
$(x_c, f_{c'}, c_{c'})$ by the data of $\bar p$ costs $\le 6r$ when $m \ne m'$. ∎

### 11.7 Case (c): the three sub-cases (leaves `Standing.not_newCase_ne`, `Standing.not_newCase_pos`,
`Standing.not_newCase_zero`)

All error terms with $Ku, Ke, v' \circ K, e'^* \circ K$ tend to zero since $n_i \to \infty$.

* $k \ne k'$: $|1 - t| \le \gamma$; with $\bar p = \mathrm{rep}(n, m)$, $|W(\bar p)(T)| \le
  3\|T\|$, $|f_{\bar p}(Tx_{\bar p})| \le (1 - \rho)^2\|T\|$:
  $|g_i(Ty_i)| \le (1 + \delta)^2[6\gamma + (1 + \gamma)(1 - \rho)^2C^2e^{2\xi} + (14\eta +
  21r)/\rho] + o(1) < e^{-2\xi}$.
* $k = k'$, $t \ne 0$: then $t = \gamma$ (if $(m, j) \ne (m', j')$) or $t = 2\gamma$. Choose
  $\bar p$ with the larger $A$, so $A_cA_{c'} \le A(\bar p)^2$; by §10 at $\bar p$,
  $A(\bar p)^2|W(\bar p)(T)| \le e^{2\xi} + 13(6\eta/\rho + 3d)$, and
  $(1 + \delta)^2C^2e^{2\xi}(1 - \rho)^2 \le 1 - \rho$. Hence
  $|g_i(Ty_i)| \le e^{2\xi} - t\rho + (100\eta + 42r)/\rho + 40d + o(1)
  \le e^{2\xi} - \gamma\rho + (100\eta + 42r)/\rho + 40d + o(1) < e^{-2\xi}$.
* $t = 0$ ($k = k'$, $m = m'$, $j = j'$, $\sigma = \sigma'$): $p_i := \mathrm{rep}(n_i, m_i)$,
  $g_i(Ty_i) = A(p_i)^2(W(p_i)(T) + O(14\eta/\rho) + o(1))$. Pass to $p_i \to p$ (§2.3, §2.4:
  $p \in \mathcal W$) and $A(p_i) \to \bar A \ge 1$. By (R4), (C5), $y_i \rightharpoonup \bar A x$,
  so $\|x\| \le \|y\| \le 1 - 3\theta$. $W(p_i)(T) \to W(p)(T)$, so
  $|W(p)(T)| \ge e^{-2\xi}/(1 + \delta)^2 - 14\eta/\rho \ge 1 - s$ and $p \in \mathcal P_\rho$
  (local test (2)). By (P3) eventually $D(p_i, p) \ge r/4$, and (renorm:drop) on a tail gives
  $\bar A \le A(p) - \delta\kappa$. With §10 at $p$:
  $e^{-2\xi} \le \bar A^2(|W(p)(T)| + 14\eta/\rho) \le (1 - \delta\kappa/2)e^{2\xi} +
  130\eta/\rho + 40d$, which `Choice` excludes.

## 12. Assembly (`exists_near_not_isBad`, proved in `Statement.lean`)

1. Obtain $z$; $\theta$ from §3.1; $s, \rho$ from §3.4.
2. $\delta, \gamma, r$ as in §5; $\kappa$ from §4 (shrunk to $\le 1/100$); $d, \eta, \xi$.
3. The scheme (§6, §7: `exists_partition`, `exists_families`), $U, V$ (§8), $N' = N.\mathrm{perturb}\,V\,U$ (§9).
4. $d(N', N) \le \log C < \varepsilon$; for $M$ with $d(M, N') < \xi$, $M$ bad leads to a
   contradiction by §11 (`Standing.not_isBadFor`, combining 11.1–11.7 with §10).

## 13. Leaves (Lean declarations with `sorry`)

Directory `NormAttainment/Renorming/Perturb/`. Difficulty: S (≤ 100 lines), M (100–300),
L (300–600). Status as of commit `2a12c06` on `wt/perturb`: every leaf in `Param.lean`,
`LocalTest.lean`, `Drop.lean`, `Scheme.lean` and `Gain.lean` is proved (marked "done"); the
leaves in `Families.lean` and `Exclude.lean` are open.

| Leaf | Blueprint | Difficulty |
|---|---|---|
| `Param.exists_conv_subseq` (`Param.lean`) | §2.3 | S, done |
| `Param.IsParam.of_conv` (`Param.lean`) | §2.4 | M, done |
| `Param.tendsto_apply_of_defining`, `Param.tendsto_W_of_conv` (`Param.lean`) | §2.2 | S, done |
| `Param.norm_c_sub_le`, `Param.norm_W_sub_le`, `Param.abs_H_sub_le` (`Param.lean`) | §2.2 | S, done |
| `exists_localTest₁` (`LocalTest.lean`) | §3.1 | M, done |
| `localTest₂_c`, `localTest₂_f` (`LocalTest.lean`) | §3.2 | M, done |
| `localTest₂_a` (`LocalTest.lean`) | §3.3 | M, done |
| `exists_drop` (`Drop.lean`) | §4 | M, done |
| `Families.norm_Y_le`, `Families.dual_G_le` (`Scheme.lean`) | §8.1 | M, done |
| `Families.norm_G_Y_le_one` (`Scheme.lean`) | §8.2 | L, done |
| `exists_partition` (`Families.lean`) | §6 | M |
| `exists_residual_seq` (`Families.lean`) | §7.2 | L |
| `exists_mazur` (`Families.lean`) | §7.2 | L |
| `exists_residualFamily`, `exists_codeFamily` (`Families.lean`) | §7.2, §7.4 | S |
| `ResidualFamily.exists_allowed` (`Families.lean`) | §7.3 | M |
| `exists_code_seq` (`Families.lean`) | §7.4 | M |
| `exists_families` (`Families.lean`) | §7.5 | L |
| `tendsto_dual_comp_of_isCompactOperator`, `Families.tendsto_K_terms` (`Gain.lean`) | §7.1 | S, done |
| `Families.gain` (`Gain.lean`) | §10 | L, done |
| `Families.compare` (`Gain.lean`) | §11.6 | L, done |
| `Standing.exists_selection` (`Exclude.lean`) | §11.1 | L |
| `Standing.not_large_old` (`Exclude.lean`) | §11.2 | M |
| `Standing.not_newCase_bdd` (`Exclude.lean`) | §11.4 | M |
| `Standing.not_newCase_lt`, `Standing.not_newCase_gt` (`Exclude.lean`) | §11.5 | M |
| `Standing.not_newCase_ne`, `Standing.not_newCase_pos` (`Exclude.lean`) | §11.7 | M |
| `Standing.not_newCase_zero` (`Exclude.lean`) | §11.7 | L |
| `Standing.not_newCase` (`Exclude.lean`) | §11.3 | M |

Implementation notes for the proved leaves. The size and pairing estimates use the sharper
bound $\|\beta_c\| \le 1 + \|\beta_c - 1\| \le 1 + 3\sqrt\gamma/1000 \le 2$
(`Partition.norm_β_le_two`, from $|\beta_c - 1| \le (r + 2\gamma)/\rho$ and `Choice`) instead of
$2/\rho$; the pairing is split as `Families.norm_main_le` (the four terms without codes, cases
$n = n'$, $n' < n$, $n < n'$) plus the code terms. The drop is proved through the quantitative
lemma `le_sub_of_ukk_drop` with $\kappa = (r/480)\min(\rho_N(r/24), \rho_{N^*}(r/24))$. The
comparison writes $G_{\ell'}(TY_\ell) - AA'\tau = AA'(c E_p + E_K + E_9)$ with the primal error
$E_p$ ($\le 14\eta + 15\varepsilon$), the compact part $E_K$ and the change of representative
$E_9$ ($\le 6\varepsilon$), where $\varepsilon = 0$ if $m = m'$ and $\varepsilon = r$
otherwise.

Proved from the leaves: `exists_localTest₂` (§3.4), the properties (N1)–(N5) of the new norm
(`Families.newNorm_Y_le_one`, `Families.dual_newNorm_G_le_one`, `Families.newNorm_le`,
`Families.le_newNorm`, `Families.dist_newNorm_le`, ...; §9), `BadOp.of_isBadFor`,
`Standing.not_isBadFor` (§11), and `exists_near_not_isBad` (§12).

## 14. Remarks on the hypotheses

* Compactness and injectivity of $J$ and the bound $b < 1/10$ are not used by this proof
  (they are used elsewhere in the development: injectivity of $J$ makes (renorm:sep) meaningful,
  and compactness of $J$ enters the construction of the preliminary norm).
* The trace functional $z$ is used through $z(I) = 1$, $z(K) = 0$ and $|z(T)| \le \|T\|_N$; the
  membership $z \in X \hat\otimes_\pi X^*$ is used only through the reflexivity of $\mathcal L(X)$
  (`isReflexive_opSpace`) in the Mazur steps.
