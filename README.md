# Brezis–Gallouet–Wainger Remainder Constant on the 2D Torus (`C_16a`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization of a 50-decimal-digit two-sided enclosure for the Brezis–Gallouet–Wainger remainder constant $C_{16a}$ on the two-dimensional flat torus $\mathbb{T}^2$ ([`teorth/optimizationproblems` constant `16a`](https://teorth.github.io/optimizationproblems/constants/16a.html)):

$$\frac{215622552815421295612277864548108101727619762889530}{10^{50}} \le C_{16a} \le \frac{215622552815421295612277864548108101727619762889531}{10^{50}}.$$

## Contents

| Directory | Bound | Main Theorem | Comparator Config |
| :--- | :--- | :--- | :--- |
| [`enclosure-lean/`](enclosure-lean/) | 50-digit two-sided enclosure ($\text{width} = 10^{-50}$) | `BrezisGallouetC16a.c16a_bgw_two_sided_bound` | `enclosure-lean/comparator.json` |

See [`enclosure-lean/README.md`](enclosure-lean/README.md) for mathematical background, prior bounds, proof architecture (including both the Hurwitz-zeta and integral-comparison lattice-sum bounds), scope, and verification instructions.

## Building

```bash
sha256sum -c SHA256SUMS.txt
cd enclosure-lean
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du.

This work is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
