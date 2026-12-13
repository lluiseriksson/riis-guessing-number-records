# Riis Guessing Number Records (`R⁻` and `Rᴸ`) — Exact Certificates & Lean 4.36.0 Proofs

Machine-verified exact integer non-Shannon certificates, zero-float verifier, adversarial test suite, and standalone pure-`Init` **Lean 4.36.0** kernel proofs for:

1. **New World-Record Upper Bound on `R⁻` (`4`-block `{1a, 1b, 1c, orb12}`):**
   $$\mathrm{gn}(R^-) \le \frac{14836}{2217} \approx 6.6919260262 < \frac{1847}{276} \approx 6.6920289855$$
   Dual index coding broadcast rate (side-information graph `R⁻`):
   $$\beta_{\mathrm{IC}}(R^-) = 10 - \mathrm{gn}(R^-) \ge \frac{7334}{2217} \approx 3.3080739738 > \frac{913}{276}$$
   Exact improvement over Gürpınar (*Kybernetika*, 2024): $\frac{7}{67988} \approx 1.0296 \times 10^{-4}$.

2. **New `3`-Block Record (`{1a, 1c, orb12}` — same 3-block budget as Gürpınar 2024):**
   $$\mathrm{gn}(R^-) \le \frac{1586}{237} \approx 6.6919831224, \qquad \beta_{\mathrm{IC}}(R^-) \ge \frac{784}{237} \approx 3.3080168776.$$

3. **Exact Zero Primal-Dual Gap Witness:**
   An explicit `Aut(R⁻)`-invariant rational polymatroid $h^* \in \frac{1}{4434}\mathbb{Z}_{\ge 0}^{186}$ achieving $h^*(V) = \frac{29672}{4434} = \frac{14836}{2217}$ while satisfying all base Shannon, sight, symmetry, and all four non-Shannon inequalities with exact equality ($L_k(h^*) = 0$).

4. **Anti-Greedy Multi-Block Coupling & Complete `2⁴ = 16`-Subset Exact Ablation Lattice:**
   Our new 13-variable block `orb12` (`L4`, only 8 orbit terms) is the weakest of the four blocks individually (`248/37 ≈ 6.702703`), yet strictly beats Gürpınar in 3-block coupling and unlocks strict 4-way synergy.

5. **Compact Single-Block Luthor Certificate on `Rᴸ`:**
   Proves $\mathrm{gn}(R^L) \le \frac{359}{53}$ ($\beta_{\mathrm{IC}}(R^L) \ge \frac{171}{53}$) using **solely** Gürpınar's first block `RL 1a` (`RL 1b` is redundant; 109 total integer terms).

6. **Exact Single-Ingleton Linear Collapse Theorems:**
   A single singleton conditional Ingleton inequality collapses $\mathrm{gn}_{\mathrm{lin}}(R^-) = \frac{20}{3}$ (68 terms) and $\mathrm{gn}_{\mathrm{lin}}(R^L) = \frac{27}{4} = \mathrm{gn}(R^S)$ (67 terms).

## Reproducing All Four Verification Layers

```bash
# Layer 1: Pure-stdlib zero-float verifier + AST purity audit (0, 0, 0)
python3 src/verify_zero_float.py --check-ast

# Layer 2: 26-test adversarial & SymPy suite
pytest -q -W error

# Layer 3 & 4: Standalone pure-Init Lean 4.36.0 kernel build (-DwarningAsError=true, 0 Mathlib) + axiom audit
cd lean
lake build
lake env lean RiisGuessing/AuditAxioms.lean
```

All 11 audited theorems in `RiisGuessing/AuditAxioms.lean` depend strictly on subsets of `{propext, Quot.sound}` — **zero `sorryAx`, zero `Classical.choice`, zero `Lean.ofReduceBool`**.

## Repository Layout

- `paper/main.tex`, `paper/main.pdf` — 12-page manuscript (`CLEAN_LOG`).
- `certificates/` — Exact integer dual certificates (`R_minus_14836_2217_exact.json`, `R_minus_3block_1586_237_exact.json`, `RL_359_53_exact.json`, `Ingleton_R-_exact.json`, `Ingleton_RL_exact.json`), exact primal zero-gap witness (`R_minus_14836_2217_primal.json`), and complete 16-subset exact ablation (`R_minus_ablation_16.json`).
- `src/verify_zero_float.py` — Pure-stdlib exact integer/rational verifier with self-checking AST purity gate.
- `tests/test_certificates.py` — 26 automated tests including exhaustive automorphism maximality, SymPy cross-checks, and 15 adversarial negative controls.
- `lean/RiisGuessing/` — Standalone pure-`Init` Lean 4.36.0 formalization (`Bridge`, `Soundness`, `Graphs`, `Certificates`, `VerifyRMinus`, `VerifyRL`, `MainTheorems`, `AuditAxioms`).
- `scripts/` — Certificate extraction and Lean code generation scripts.

## License

MIT License (see `LICENSE`).
