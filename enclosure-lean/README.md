# BrezisGallouetC16a: 50-Digit Unconditional Two-Sided Bounds on `C_16a`

This directory contains a self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving `BrezisGallouetC16a.c16a_bgw_two_sided_bound`: the sharp Brezis–Gallouet–Wainger remainder constant $C_{16a}$ on the two-dimensional flat torus $\mathbb{T}^2 = \mathbb{R}^2 / (2\pi\mathbb{Z})^2$ satisfies

$$\frac{215622552815421295612277864548108101727619762889530}{10^{50}} \le C_{16a} \le \frac{215622552815421295612277864548108101727619762889531}{10^{50}},$$

pinning $C_{16a}$ unconditionally to 50 decimal digits (width $10^{-50}$) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Mathematical Background & Prior Bounds

For every nonzero, zero-mean function $u \in H^2(\mathbb{T}^2)$ represented by its Fourier series $u(x) = \sum_{k \in \mathbb{Z}^2 \setminus \{0\}} c_k e^{i k \cdot x}$, let $\|\nabla u\|_{L^2(\mathbb{T}^2)}^2 = 4\pi^2 \sum_k |k|^2 |c_k|^2$, $\|\Delta u\|_{L^2(\mathbb{T}^2)}^2 = 4\pi^2 \sum_k |k|^4 |c_k|^2$, and $\delta(u) = \|\Delta u\|_2^2 / \|\nabla u\|_2^2 \ge 1$. Constant `16a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/16a.html) is the smallest constant $L$ such that

$$|u(x)|^2 \le \frac{1}{4\pi}\,\|\nabla u\|_{L^2(\mathbb{T}^2)}^2 \Bigl(\ln \delta(u) + \ln\bigl(1 + \ln \delta(u)\bigr) + L\Bigr)$$

holds for all zero-mean $u \in H^2(\mathbb{T}^2)$ and all $x \in \mathbb{T}^2$.

Selected bounds on `16a` (catalog as of 2026-12-18; `*` marks limited independent verification on `teorth/optimizationproblems`):

| Reference | Lower bound | Upper bound | Notes |
| :--- | :--- | :--- | :--- |
| Bartuccelli–Deane–Zelik (2013, `[BDZ2013]`) | $\frac{\beta+\pi}{\pi} \approx 1.82283$ | $\approx 2.15627$ | Variational formulation (`arXiv:1012.2061`); numerical max at $\delta^* \approx 3.92888$ |
| Patankar (2026, `[Pat2026]`) | $2.156224$ | — | Truncated extremal ($|k| \le 4000$) |
| Patankar (2026, `[Pat2026b]`) | $2.156225504^*$ | — | Truncated extremal ($|k| \le 40000$) |
| Julsgaard (2026, `[J2026]`) | $2.156225528^*$ | — | Untruncated conditional extremal |
| Patankar (2026, `[Pat2026c]`) | $2.15622552815421^*$ | $2.15622552815422^*$ | 14-digit two-sided Arb certificate (replayed in `[Can2026]`) |
| Patankar (2026, `[Pat2026d]`) | $2.156225528154212956^*$ | $2.15622552815421296^*$ | 18-digit two-sided Arb certificate |
| **G. Du (this formalization, unreviewed)** | **$2.1562255281\ldots89530$** | **$2.1562255281\ldots89531$** | 50-digit two-sided Lean 4.36.0 enclosure ($+32$ digits over `[Pat2026d]` on both sides; catalogued as `[Du2026-16a]` at `cde21f63aeb2`; this revision updates documentation, metadata, and internal `.lean` comments only, leaving all proof terms and statements unchanged) |
| Tiruviluamala (2026-12-16, `[Tir2026-16a]`) | $2.1562255281\ldots4987862^*$ | — | Subsequent 80-digit lower bound via pure-Python stdlib checker (lower bound only, outside Lean) |

This formalization is developed from scratch with zero shared code from the prior repositories above.

## Proof Architecture

The main theorem in `Solution.lean` imports `C16a.DataCover` (without importing `Challenge.lean`) and combines four self-contained components over Mathlib:

1. **Exact 1D Row-Sum & Derivative Identities (`C16a.RowSum`, `C16a.RowSumIdent`, `C16a.RowSumDeriv`)**:
   Proves the exact 1D Fourier identity $\sum_{n \in \mathbb{Z}} (n^2 + s^2)^{-1} = (\pi/s)(1 + 2/(e^{2\pi s}-1))$ via `AddCircle (2*pi)` Fourier convergence and reduces the 2D lattice sums $G(\mu) = \sum_{k \neq 0} |k|^{-2}(1 + \mu|k|^2)^{-1}$ and $G'(\mu)$ to exact 1D row sums (`bgwG_eq_rowSum`, `bgwGDeriv_eq_rowSum`). Writing $a = 1/\sqrt{\mu}$ and $s_n = \sqrt{n^2 + a^2}$, `bgwG_eq_rowSum` expresses
   $$G(\mu) = \frac{\pi^2}{3} + \mu - \frac{\pi}{a}\!\left(1 + \frac{2}{e^{2\pi a}-1}\right) + 2\pi\sum_{n=1}^{\infty}\!\left(\frac{1}{n} - \frac{1}{s_n}\right) + 4\pi\sum_{n=1}^{\infty}\!\left(\frac{1}{n\bigl(e^{2\pi n}-1\bigr)} - \frac{1}{s_n\bigl(e^{2\pi s_n}-1\bigr)}\right).$$
2. **Cauchy–Schwarz Dual Reduction, Peak Concavity & Untruncated Extremal (`C16a.AnalyticCore`, `C16a.TailBound`)**:
   Proves the Cauchy–Schwarz dual reduction to $\Phi_\mu(\delta) = \pi^{-1} G(\mu)(1 + \mu\delta) - \ln\delta - \ln(1 + \ln\delta)$ (`isValidBGWConstant_of_forall_delta`) and its convexity endpoint maximum on any $[\delta_L, \delta_R] \subseteq [1, \infty)$ (`bgwPhi_le_of_endpoints`), the completing-the-square global peak bound (`bgwPeak_le_of_concave`, certifying $H''(\delta) \le -1/500$ for the linear-multiplier slice $H(\delta) = \Phi_{\mu_0 + c_1(\delta - \delta_0)}(\delta)$ with $c_1 = -5357926/10^8$) on $[4909/1250, 9827/2500] = [3.9272, 3.9308]$, the unconditional lower bound from the untruncated conditional extremal (`lb_of_witness_mu`), and the analytic large-$\delta$ tail for all $\delta \ge 2^{22} = 4{,}194{,}304$ (`bgwPhi_tail_ge_2pow22`, proving $\Phi_\mu(\delta) \le 2.15 < c_{16a}^{\mathrm{UB}}$).
3. **Scaled Interval Arithmetic & Dual Lattice-Sum Evaluators (`C16a.ScaledIv`, `C16a.TransIv`, `C16a.HurwitzCore`, `C16a.CertEvalBase`, `C16a.CertEval`, `C16a.CertVerify`)**:
   Implements integer-scaled closed interval arithmetic (`ScaledIv`) for `Real.exp`, witness-checked `Real.log`, and `Real.pi` at two scales (`base58 = 10^58` for the 50-digit peak and lower bound; `base20 = 10^20` for peak concavity and the coarse cover), paired with two certified evaluators for $G(\mu)$:
   - **Hurwitz-zeta two-sided evaluator (`evalGGdHurwitz`, `evalGGdHurwitz_sound`)**: Uses finite-order alternating Taylor/binomial envelopes (`binomHalf_alt_envelope` in `C16a.HurwitzCore`, valid for all nonnegative arguments) combined with two-sided scaled enclosures of Hurwitz zeta tails $N^{p-1}\zeta(p, N)$ proved via nonnegative shifted Euler–Maclaurin telescoping polynomials (`checkHurwitzScaledIv_sound` in `C16a.CertEvalBase`, combining `checkHurwitzUpper_sound` and `checkHurwitzLower_sound` in `C16a.HurwitzCore`, and instantiated as `hz58List_sound` and `hz20List_sound` in `C16a.DataHurwitz`).
     - At `base58 = 10^58` with $N = 120$ ($19$ odd orders $p = 3, 5, \dots, 39$, `hz58List`), the individual interval widths are order-dependent rather than uniformly 55+ digits: they range monotonically from $\approx 3.93 \times 10^{-53}$ ($\approx 52.4$ absolute decimal digits) at $p = 3$ down to $\approx 1.28 \times 10^{-9}$ ($\approx 8.9$ absolute decimal digits) at $p = 39$. Because each term enters multiplied by $(a/120)^{p-1}$ (with $a = 1/\sqrt{\mu^*} \approx 2.8617$, so $a/120 \approx 0.02385$), `evalGGdHurwitz` ($N = 120$, $q = 9$, $N_{\mathrm{exp}} = 21$) produces combined peak enclosures `GStar58` of width $3.554 \times 10^{-55}$ ($\approx 54.45$ absolute digits) and `GdStar58` of width $5.9765 \times 10^{-54}$ ($\approx 53.22$ absolute digits), sufficient to certify both `c16aLB` and `c16aUB` to $50$ decimal digits.
     - At `base20 = 10^20` with $N = 20$ ($9$ odd orders $p = 3, 5, \dots, 19$, `hz20List`), individual interval widths range from $\approx 5.39 \times 10^{-18}$ ($\approx 17.3$ absolute digits) at $p = 3$ down to $\approx 1.05 \times 10^{-11}$ ($\approx 11.0$ absolute digits) at $p = 19$, used by `evalGGdHurwitz` ($N = 20$, $q = 4$, $N_{\mathrm{exp}} = 8$) for `checkPeakConcave20` and the first 78 coarse-cover intervals.
   - **Integral-comparison upper-bound evaluator (`evalGUpperIntegral`, `evalGUpperIntegral_sound`)**: On the final 33 coarse-cover intervals ($\delta \in [10143/1000, 2^{22}]$, starting at $\mu = 83/3125$, $a \approx 6.136$), the certificate sets `useIntegral = true` in `checkCoverStep` (`C16a.CertVerify`), switching to a separate upper-bound evaluator (`evalGUpperIntegral`) at `base20 = 10^20` with $N_{\mathrm{int}} = 16$, $N_{\mathrm{exp}} = 2$, and `tailGUlp = 2000000000000` ($2 \times 10^{-8}$):
     - On the $x = 0$ term of `bgwG_eq_rowSum`, it drops the nonpositive exponential subtraction $-(\pi/a)\cdot 2/(e^{2\pi a}-1) \le 0$ to bound that term above by $\pi^2/3 + \mu - \pi/a$.
     - On the algebraic sum $2\pi\sum_{n \ge 1}(1/n - 1/s_n)$, it sums $1 \le n \le 16$ directly in `ScaledIv` arithmetic (`evalAlgFinLoop`) and bounds the tail $n \ge 17$ via monotone integral comparison (`row_alg_tail_integral_le`):
       $$\sum_{n=17}^{\infty}\!\left(\frac{1}{n} - \frac{1}{\sqrt{n^2+a^2}}\right) \le \int_{16}^{\infty}\!\left(\frac{1}{x} - \frac{1}{\sqrt{x^2+a^2}}\right) dx = \ln\!\left(\frac{16 + \sqrt{16^2+a^2}}{32}\right),$$
       certified by `checkLogIv` using the verified square-root witness for $\sqrt{16^2+a^2}$.
     - On the exponential sum $4\pi\sum_{n \ge 1}\bigl(1/(n(e^{2\pi n}-1)) - 1/(s_n(e^{2\pi s_n}-1))\bigr)$, it bounds $1 \le n \le 2$ above via `evalExpUpperLoop` by dropping the nonpositive second term $-1/(s_n(e^{2\pi s_n}-1)) \le 0$ (retaining $1/(n(e^{2\pi n}-1))$) and bounds the tail $n \ge 3$ by $2/(534 \cdot 535^2)$ (`expRowTerm_tail_bounds`), checked via $2 \cdot 10^{20} \le \mathrm{tailGUlp} \cdot 534 \cdot 535^2$.
     - `checkCoverStep_sound` passes the resulting upper bound `G_hi` to `checkPhiUpper20` at both endpoints $\delta_L, \delta_R$ against `ubTarget20 / 10^20 = 2.15622552815421295612 < c16aUB`, extending to $[\delta_L, \delta_R]$ by convexity (`bgwPhi_le_of_endpoints`).
4. **Kernel-Verified Peak, 111-Interval Cover & Main Assembly (`C16a.DataHurwitz`, `C16a.DataPeak`, `C16a.DataCoverL1..R3`, `C16a.DataCover`, `Solution.lean`, `AxiomAudit.lean`)**:
   - **Peak & lower bound (`DataPeak`)**: Certifies `c16a_lower_bound` (`checkLB58`) and `bgwPhi_peak_region` (`checkPeakConcave20` + `checkPeakUB58`) on $[3.9272, 3.9308]$ at $\mu^* = 1221104705136475237537976763590383909358573224668680645 / 10^{55}$ and $\delta_0^* = 39288361657183553406088367175727394265299661073812052239 / 10^{55}$.
   - **Coarse 111-interval cover (`DataCoverL1..R3`, `DataCover`)**: Covers $[1, 3.9272] \cup [3.9308, 2^{22}]$ across five shards totaling **78 Hurwitz-evaluated intervals (`useIntegral = false`) + 33 integral-comparison intervals (`useIntegral = true`) = 111 intervals**:
     - `DataCoverL1`: 19 Hurwitz intervals on $[1, 38533/10000]$;
     - `DataCoverL2`: 19 Hurwitz intervals on $[38533/10000, 4909/1250]$;
     - `DataCoverR1`: 24 Hurwitz intervals on $[9827/2500, 8169/2000]$;
     - `DataCoverR2`: 24 intervals on $[8169/2000, 82839/1250]$ — the first 16 via `evalGGdHurwitz` on $[8169/2000, 10143/1000]$ ($\mu \ge 32781/10^6$) and the final 8 via `evalGUpperIntegral` starting at $\delta = 10143/1000$ ($\mu = 83/3125$);
     - `DataCoverR3`: 25 intervals on $[82839/1250, 4194304]$, all via `evalGUpperIntegral`.
   - `DataCover.c16a_upper_bound` joins the five cover shards, `bgwPhi_peak_region`, and `bgwPhi_tail_ge_2pow22`, and `Solution.lean` combines `c16a_upper_bound` and `c16a_lower_bound` into `c16a_bgw_two_sided_bound`.

## Scope & Limitations

- The Lean proof certifies both `c16aLB <= L` for every admissible constant `L` and `IsValidBGWConstant c16aUB` unconditionally over all zero-mean $u \in H^2(\mathbb{T}^2)$ under standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry` or `native_decide` (`Challenge.lean` retains one Comparator placeholder `sorry`).
- Offline scripts used to search the certificate parameters, Hurwitz polynomials, and 111-interval partition are not included in this repository; Lean verifies all resulting intervals and inequalities.
- The 50-decimal-digit bracket of width $10^{-50}$ does not provide a closed-form symbolic expression for $C_{16a}$.
- This formalization is not independently peer-reviewed.

## Building

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
```

Comparator configuration is provided in `comparator.json`, and `AxiomAudit.lean` prints the axioms of `BrezisGallouetC16a.c16a_bgw_two_sided_bound`.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du.

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
