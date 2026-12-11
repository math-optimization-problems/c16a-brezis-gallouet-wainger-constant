# BrezisGallouetC16a: 50-Digit Unconditional Two-Sided Bounds on `C_16a`

This directory contains a self-contained Lean 4.36.0 (+ Mathlib v4.36.0) formalization proving `BrezisGallouetC16a.c16a_bgw_two_sided_bound`: the sharp Brezis–Gallouet–Wainger remainder constant $C_{16a}$ on the two-dimensional flat torus $\mathbb{T}^2 = \mathbb{R}^2 / (2\pi\mathbb{Z})^2$ satisfies

$$\frac{215622552815421295612277864548108101727619762889530}{10^{50}} \le C_{16a} \le \frac{215622552815421295612277864548108101727619762889531}{10^{50}},$$

pinning $C_{16a}$ unconditionally to 50 decimal digits (width $10^{-50}$) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Mathematical Background & Result

For every nonzero, zero-mean function $u \in H^2(\mathbb{T}^2)$ represented by its Fourier series $u(x) = \sum_{k \in \mathbb{Z}^2 \setminus \{0\}} c_k e^{i k \cdot x}$, let $\|\nabla u\|_{L^2(\mathbb{T}^2)}^2 = 4\pi^2 \sum_k |k|^2 |c_k|^2$, $\|\Delta u\|_{L^2(\mathbb{T}^2)}^2 = 4\pi^2 \sum_k |k|^4 |c_k|^2$, and $\delta(u) = \|\Delta u\|_2^2 / \|\nabla u\|_2^2 \ge 1$. Constant `16a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/16a.html) is the smallest constant $L$ such that

$$|u(x)|^2 \le \frac{1}{4\pi}\,\|\nabla u\|_{L^2(\mathbb{T}^2)}^2 \Bigl(\ln \delta(u) + \ln\bigl(1 + \ln \delta(u)\bigr) + L\Bigr)$$

holds for all zero-mean $u \in H^2(\mathbb{T}^2)$ and all $x \in \mathbb{T}^2$. Prior bounds on `16a` include the numerical estimate $\approx 2.15627$ and variational formulation of Bartuccelli–Deane–Zelik (2013), the unstarred lower bound $2.156224$ (Patankar 2026), and the starred 18-digit interval $[2.156225528154212956^*, 2.15622552815421296^*]$ (Patankar 2026d). This formalization is developed independently from scratch (zero shared code) and improves both sides by 32 decimal digits inside the Lean 4.36.0 kernel.

## Proof Architecture

The main theorem in `Solution.lean` imports `C16a.DataCover` (with `Challenge.lean` unimported) and combines four self-contained components over Mathlib:

1. **Exact 1D Row-Sum & Derivative Identities (`C16a.RowSum`, `C16a.RowSumIdent`, `C16a.RowSumDeriv`)**:
   Proves the exact 1D Fourier identity $\sum_{n \in \mathbb{Z}} (n^2 + s^2)^{-1} = (\pi/s)(1 + 2/(e^{2\pi s}-1))$ via `AddCircle (2*pi)` Fourier convergence and reduces the 2D lattice sums $G(\mu) = \sum_{k \neq 0} |k|^{-2}(1 + \mu|k|^2)^{-1}$ and $G'(\mu)$ to exact 1D row sums (`bgwG_eq_rowSum`, `bgwGDeriv_eq_rowSum`).
2. **Cauchy–Schwarz Dual Reduction, Peak Concavity & Untruncated Extremal (`C16a.AnalyticCore`, `C16a.TailBound`)**:
   Proves the Cauchy–Schwarz dual reduction to $\Phi_\mu(\delta) = \pi^{-1} G(\mu)(1 + \mu\delta) - \ln\delta - \ln(1 + \ln\delta)$ (`isValidBGWConstant_of_forall_delta`) and its convexity endpoint maximum on any $[\delta_L, \delta_R] \subseteq [1, \infty)$ (`bgwPhi_le_of_endpoints`), the completing-the-square global peak bound (`bgwPeak_le_of_concave`) on $[3.9272, 3.9308]$, the unconditional lower bound from the untruncated conditional extremal (`lb_of_witness_mu`), and the analytic large-$\delta$ tail for all $\delta \ge 2^{22}$ (`bgwPhi_tail_ge_2pow22`).
3. **Shifted-Polynomial Hurwitz Zeta & Scaled Interval Arithmetic (`C16a.ScaledIv`, `C16a.TransIv`, `C16a.HurwitzCore`, `C16a.CertEvalBase`, `C16a.CertEval`, `C16a.CertVerify`)**:
   Implements integer-scaled closed interval arithmetic (`ScaledIv`) for `Real.exp`, witness-checked `Real.log`, and `Real.pi`, and certifies scaled Hurwitz zeta tails $N^{p-1}\zeta(p, N)$ ($p = 3, 5, \dots, 39$) to 55+ digits via nonnegative shifted Euler–Maclaurin telescoping polynomials and finite-order alternating binomial envelopes (`binomHalf_alt_envelope`).
4. **Kernel-Verified Peak, 111-Interval Cover & Main Assembly (`C16a.DataHurwitz`, `C16a.DataPeak`, `C16a.DataCoverL1..R3`, `C16a.DataCover`, `Solution.lean`, `AxiomAudit.lean`)**:
   Verifies both the 50-digit lower bound and the 50-digit global peak upper bound at scale $10^{58}$ (`DataPeak`), certifies a flat contiguous 111-interval cover of $[1, 3.9272] \cup [3.9308, 2^{22}]$ at scale $10^{20}$ across five parallel shards (`DataCoverL1..R3`), and joins them with `TailBound` in `Solution.lean`.

## Scope & Limitations

- The Lean proof certifies both `c16aLB <= L` for every valid constant `L` and `IsValidBGWConstant c16aUB` unconditionally over all zero-mean $u \in H^2(\mathbb{T}^2)$ under standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The 50-decimal-digit bracket of width $10^{-50}$ does not provide a closed-form symbolic expression for $C_{16a}$.
- Machine-checked by Lean 4.36.0 and independent kernels (`lake comparator`, `con-ron`, `nanoda_bin`).

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
