# Brezis–Gallouet–Wainger Remainder Constant on the 2D Torus (`C_16a`)

Lean 4.36.0 (+ Mathlib v4.36.0) formalizations of bounds on the Brezis–Gallouet–Wainger remainder constant $C_{16a}$ on the two-dimensional flat torus $\mathbb{T}^2$ ([`teorth/optimizationproblems` constant `16a`](https://teorth.github.io/optimizationproblems/constants/16a.html)).

## Contents

| Directory | Bound | Main Theorem | Palomar Config |
| :--- | :--- | :--- | :--- |
| [`enclosure-lean/`](enclosure-lean/) | 50-digit two-sided enclosure ($\text{width} = 10^{-50}$) | `BrezisGallouetC16a.c16a_bgw_two_sided_bound` | `enclosure-lean/comparator.json` |

See [`enclosure-lean/README.md`](enclosure-lean/README.md) for mathematical background, proof architecture, scope, and build instructions.

## Building

```bash
cd enclosure-lean
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
