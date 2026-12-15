# AI-Assisted Lean 4 Proof of Tao's Optimization Constant 6a (`c6a_upper_bound` & `c6a_lower_bound_first`)

This repository provides **machine-checked Lean 4 formal proofs** (using only the three standard Lean axioms) of two solved bounds for **Tao's Optimization Constant 6a / Frankl's Union-Closed Sets Conjecture**, matching Google DeepMind's [`FormalConjectures/OptimizationConstants/6a.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OptimizationConstants/6a.lean):

- **Upper Bound (`c6a_upper_bound`, Frankl 1995):** $C_{6a} \le \frac{1}{2}$ (proved directly from the two-set union-closed witness $\{\emptyset, \{0\}\}$)
- **Entropy Lower Bound (`c6a_lower_bound_first`, Alweiss–Huang–Sellke / Chase–Lovett / Sawin 2022):** $\frac{3 - \sqrt{5}}{2} \le C_{6a}$ (named `c6a_lower_bound_first` in the `6a.lean` benchmark as the first lower bound listed there, following Gilmer's earlier $0.01$ entropy bound; proved here via Boppana's binary entropy inequality and coordinate-wise Shannon entropy induction)

The `_neuro` suffix is solely an internal repository naming tag used to group Shannon-entropy topics in our queue; the mathematical content of this repository is purely extremal combinatorics and discrete binary entropy.

It is packaged for independent verification and Palomar Registry submission (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, axiom audit, and single-command checks).

---

## Target Theorem Statements

In [`Challenge.lean`](./Challenge.lean) (self-contained, importing only Mathlib, with inlined `Constant6a.C6a` matching [`OptConstants6a/Defs.lean`](./OptConstants6a/Defs.lean)) and proved in [`Solution.lean`](./Solution.lean) (via [`OptConstants6a/UnionClosed.lean`](./OptConstants6a/UnionClosed.lean)):

```lean
noncomputable def C6a : ℝ :=
  sSup {c : ℝ | ∀ (A : Finset (Finset ℕ)), A ≠ {∅} →
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) → ∃ i, c * #A ≤ #{x ∈ A | i ∈ x}}

theorem c6a_upper_bound : C6a ≤ 1 / 2

theorem c6a_lower_bound_first : (3 - Real.sqrt 5) / 2 ≤ C6a
```

`Challenge.lean` (`43` lines, zero `sorry` in definitions) is self-contained over Mathlib so Palomar can compile it in isolation, while [`OptConstants6a/Defs.lean`](./OptConstants6a/Defs.lean) (`26` lines) provides the matching `Constant6a.C6a` definition used by `Solution.lean`.

---

## Proof Architecture

The formal proof spans `1,716` lines across modular Lean 4 files:

1. **Boppana's Binary Entropy Inequality ([`OptConstants6a/EntropyInequality.lean`](./OptConstants6a/EntropyInequality.lean)):**
   Defines binary entropy `binEnt x = Real.negMulLog x + Real.negMulLog (1 - x)`, golden constants `phi = (√5 - 1)/2` and `Phi = (√5 + 1)/2`, proves concavity of $F(u) = u - (e^u - 1)\log(1 - e^{-u})$ on $(0, \infty)$, establishes the single-variable bound $\Phi x\,h(x) \le h(x^2)$ for $x \in (0, 1)$ by exact second-derivative convexity/MVT sign analysis, and deduces:
   $$\frac{\Phi}{2}\bigl(x\,h(y) + y\,h(x)\bigr) \le h(xy) \qquad \forall x, y \in [0, 1].$$
2. **Discrete Shannon Entropy & Union-Closed Bound ([`OptConstants6a/UnionClosed.lean`](./OptConstants6a/UnionClosed.lean)):**
   - Proves `shannonEnt_le_log_card` directly via `Real.negMulLog_le_one_sub_self` and `Real.negMulLog_mul`.
   - Defines pairwise union entropy `unionEnt A B` and proves `unionEnt A A ≤ Real.log A.card` for union-closed nonempty `A`.
   - Proves the one-element concavity splitting inequality `unionEnt_split_ge` using `Real.concaveOn_negMulLog.le_map_sum` over the three union buckets where `u ∈ X ∪ Y`.
   - Defines conditional bit-by-bit coordinate entropy `condEnt A L v`, proves `sum_condEnt_eq_log_card` using a set-separation invariant along `L`, and proves `unionEnt_ge_boppana_sum` by list induction combining `boppana_ineq` and bilinear expansion across the four coordinate sub-families.
   - Concludes `exists_frequent_mem_of_union_closed` (`#A ≥ 2` by contradiction since $\Phi \phi = 1$), `c6a_upper_bound_proof` via `{∅, {0}}`, and `c6a_lower_bound_first_proof` via `le_csSup`.

---

## One-Command Reviewer Verification

- **Toolchain:** `leanprover/lean4:v4.37.0-rc2`
- **Mathlib4 revision:** pinned in [`lake-manifest.json`](./lake-manifest.json) (`6ac5f8c0c080241a2bb1a2241cbb1d5a067e4cd7`)

From a fresh clone:

```bash
lake exe cache get
./scripts/verify_lean.sh
```

[`scripts/verify_lean.sh`](./scripts/verify_lean.sh) verifies:
1. Module headers and source file line-count limits (`scripts/check-lean-sources.py`).
2. Zero `sorry`, `admit`, custom `axiom`, or `native_decide` across `OptConstants6a/`, `OptConstants6aProof.lean`, and `Solution.lean`.
3. Clean compilation of `OptConstants6aProof` and `Solution`.
4. Kernel axiom audit via [`OptConstants6a/AxiomAudit.lean`](./OptConstants6a/AxiomAudit.lean), confirming both theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

### Palomar Comparator Verification

Requires `bwrap` (bubblewrap):

```bash
python3 scripts/check-lean-sources.py
./scripts/verify-comparator.sh
```

Verified locally to accept `Solution` with `"Your solution is okay!"` across Lean's default kernel, `nanoda`, and `con-ron` (`28,140` declarations accepted).

---

## Repository Map

| Path | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](./Challenge.lean) | 43 | Self-contained theorem statement surface for Palomar Comparator |
| [`Solution.lean`](./Solution.lean) | 28 | Unconditional proofs matching `Challenge.lean` |
| [`OptConstants6aProof.lean`](./OptConstants6aProof.lean) | 14 | Root module re-exporting all proof modules |
| [`OptConstants6a/Defs.lean`](./OptConstants6a/Defs.lean) | 26 | Exact `Constant6a.C6a` definition |
| [`OptConstants6a/EntropyInequality.lean`](./OptConstants6a/EntropyInequality.lean) | 752 | Concavity of $F$ and proof of Boppana's inequality `boppana_ineq` |
| [`OptConstants6a/UnionClosed.lean`](./OptConstants6a/UnionClosed.lean) | 861 | Shannon entropy bounds, coordinate induction, and main theorems |
| [`OptConstants6a/AxiomAudit.lean`](./OptConstants6a/AxiomAudit.lean) | 6 | Kernel `#print axioms` audit |
| [`comparator.json`](./comparator.json) | 15 | Palomar Comparator configuration |
| [`formalization.yaml`](./formalization.yaml) | 132 | Palomar v0.4 metadata manifest |
| [`paper/`](./paper) | — | Minimal summary PDF and build script |

---

## AI-Assisted Methodology & Limitations

This formalization was created with **Google Antigravity Orchestrator** using **Gemini 4 Neon Medium** (subscription-based usage; Lean builds run on a Dell Precision 7820 Tower workstation; roughly a couple of hours), with **GitHub Copilot Fusion (free tier, $0)** additionally used for a minor independent pre-submission verification pass on repository structure, benchmark correspondence, and Palomar metadata. Python was used solely as an untrusted finite-grid sanity check of Boppana's inequality prior to formalization; mathematical correctness rests exclusively on the Lean 4 kernel. Following a **black-box kernel-verification workflow**, the human author is a neuroimaging researcher rather than a specialist in combinatorics or convex analysis and relied on inspecting the theorem statements in `Challenge.lean`, `OptConstants6a/Defs.lean`, `AxiomAudit.lean`, and running `verify_lean.sh` and `verify-comparator.sh`, while AI drafted the formal proof modules and exposition. Note that later sharper numerical bounds (`0.38234`, `0.38271`) and open conjectures in upstream `6a.lean` are outside the scope of this repository.

## Citation

See [`CITATION.cff`](./CITATION.cff) and [`paper/OptConstants6a.pdf`](./paper/OptConstants6a.pdf).
