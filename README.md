# Pathwidth of Cubic Graphs — Linear Lower Bound $\mathrm{pw}(G) \ge 0.082 n$

Lean 4 formalization of the linear lower bound on the pathwidth of cubic graphs from `google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/CubicPathwidth.lean`):

- **`CubicPathwidth.cubic_pathwidth.variants.lower_bound`**:
  $$\exists^\infty n \in \mathbb{N},\;\exists G \text{ cubic on } \mathrm{Fin}\, n,\quad 0.082\, n \le \mathrm{pw}(G).$$

The proof is completely self-contained over Mathlib (`leanprover/lean4:v4.36.0`), with **0 `sorry`**, **0 warnings**, and strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 1. Target Theorem Statement

A path decomposition of width at most $k$ of a finite simple graph $G$ on vertex type $V$ is a sequence of bags $X_0, \dots, X_{m-1} \subseteq V$ of size at most $k + 1$ covering all vertices and edges with the running intersection property. The pathwidth $\mathrm{pw}(G)$ is the least such $k$:

```lean
namespace CubicPathwidth

def PathwidthLE (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (X : Fin m → Finset V), (∀ v, ∃ i, v ∈ X i) ∧
    (∀ v w, G.Adj v w → ∃ i, v ∈ X i ∧ w ∈ X i) ∧
    (∀ v (i j l : Fin m), i ≤ j → j ≤ l → v ∈ X i → v ∈ X l → v ∈ X j) ∧
    ∀ i, (X i).card ≤ k + 1

noncomputable def pathwidth (G : SimpleGraph V) : ℕ :=
  sInf {k | PathwidthLE G k}

theorem cubic_pathwidth.variants.lower_bound :
    ∃ᶠ n : ℕ in atTop, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧ (0.082 : ℝ) * n ≤ pathwidth G

end CubicPathwidth
```

## 2. Mathematical Background & Proof Strategy

Fomin and Høie [FH06] established that every $n$-vertex graph of maximum degree at most $3$ has pathwidth at most $n/6 + o(n)$ (later improved by Gaspers [Ga26]), while infinitely many $n$-vertex cubic graphs have pathwidth at least $0.082 n$.

Our formalization proves the stronger asymptotic lower bound $\mathrm{pw}(G) \ge \lfloor M / 6 \rfloor \ge 0.082 \cdot (2M)$ for all sufficiently large even $n = 2M$ using a self-contained first-moment argument on random $3$-regular bipartite graphs, avoiding Stirling's approximation altogether:

1. **Deterministic pathwidth-to-balanced-cut reduction (`exists_balanced_cut_of_pathwidthLE`)**:
   If a $3$-regular graph $G$ on $2M$ vertices has `PathwidthLE G k` with $k + 1 < M$, pick the first bag $X_{i_0}$ such that $S_{i_0} = \bigcup_{j \le i_0} X_j$ has size $\ge M$, and let $A = S_{i_0} \setminus X_{i_0}$ (so $|A| \le M - 1$). Minimizing `edgeCut G (A ∪ X₁)` over subsets $X_1 \subseteq X_{i_0}$ of size $M - |A|$ (or equivalently greedily splitting $X_{i_0}$ by majority neighbor side) yields a vertex subset $V_1 \subseteq V$ with $M - (k + 1) \le |V_1| \le M$ and `edgeCut G V₁ ≤ k + 1`.

2. **Bipartite $3$-regular permutation model (`bipGraph`, `card_pairwiseDisjoint_triples_ge`)**:
   For three pairwise disjoint permutations $\pi_1, \pi_2, \pi_3 \in S_M$ (meaning $\pi_i(x) \ne \pi_j(x)$ for all $x \in \mathrm{Fin}\, M$ and $i \ne j$), the bipartite graph `bipGraph π₁ π₂ π₃` on $\mathrm{Fin}\, M \oplus \mathrm{Fin}\, M$ is $3$-regular, and its edge cut across $A_L \oplus A_R$ equals $\sum_{r=1}^3 \mathrm{permCut}(\pi_r, A_L, A_R)$. Using Hall's marriage theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`) for the base case $M = 4$ and an inductive extension step for $M \ge 4$, the number of pairwise disjoint triples in $S_M^3$ is at least
   $$\frac{M!\,((M-2)!)^2}{4} \ge \frac{(M!)^3}{4 M^4}.$$

3. **Exact hypergeometric cut counts & elementary entropy bounds (`card_perm_with_inter`, `choose_le_exp_xlogx`, `exp_xlogx_le_mul_choose`)**:
   For fixed $A_L, A_R \subseteq \mathrm{Fin}\, M$, the number of permutations $\pi \in S_M$ with $\mathrm{permCut}(\pi, A_L, A_R) = s$ is expressed via the exact hypergeometric count $\binom{|A_R|}{m_{11}} \binom{M - |A_R|}{|A_L| - m_{11}} \frac{M!}{\binom{M}{|A_L|}}$ where $2 m_{11} + s = |A_L| + |A_R|$. Using the elementary binomial bounds
   $$\frac{1}{N+1} \exp(x\log x(N) - x\log x(j) - x\log x(N-j)) \le \binom{N}{j} \le \exp(x\log x(N) - x\log x(j) - x\log x(N-j)),$$
   every bad slice is bounded by $(M+1)^3 (M!)^3 \exp(M \cdot \mathrm{rateF}(p, q, s_{\mathrm{avg}}))$.

4. **Concavity, 1D calculus optimization, and union bound (`exp_rateF_le`, `exists_good_triple_large`)**:
   Concavity of $-x \log x$ (`Real.convexOn_mul_log`) averages the three cuts to $s_{\mathrm{avg}} \le 1/18$; symmetry and 1D derivative monotonicity reduce `rateF(p, q, s)` on $(p+q)/2 \in [5/12, 1/2]$, $s \in [0, 1/18]$ to the corner $(a_0, s_0) = (5/12, 1/18)$, where
   $$\exp(12 \cdot \mathrm{rateF}(5/12, 5/12, 1/18)) = \frac{(5/12)^{20} (7/12)^{28}}{(7/18)^{14} (5/9)^{20} (1/36)^2} \approx 0.633787 < \frac{2}{3}.$$
   Summing over all $(a_1, a_2, s_1, s_2, s_3)$ yields $|\mathrm{Bad}| \le (M+1)^8 (M!)^3 (2/3)^{M/12} < \frac{(M!)^3}{4 M^4} \le |\mathrm{Good}|$ for all sufficiently large $M$, guaranteeing a $3$-regular graph on $2M$ vertices with $\mathrm{pw}(G) \ge \lfloor M/6 \rfloor \ge 0.082 \cdot (2M)$.

## 3. Upstream Alignment & Statement Fidelity

| Upstream Theorem | Upstream File & Commit | Alignment Status | Notes |
| --- | --- | --- | --- |
| `CubicPathwidth.cubic_pathwidth.variants.lower_bound` | `FormalConjectures/Wikipedia/CubicPathwidth.lean` (`384a0d0e79b08027ae992a3feda8fa75c794806a`) | **EXACT** | Exact type, namespace, and definitions (`PathwidthLE`, `pathwidth`). |

## 4. Relation to Prior Palomar Formalizations

No prior Lean 4 formalization of `CubicPathwidth.cubic_pathwidth.variants.lower_bound` exists in `google-deepmind/formal-conjectures`, OpenMathArchive, or the Palomar Registry. This repository targets exclusively `CubicPathwidth.cubic_pathwidth.variants.lower_bound`.

## 5. Repository Structure

```text
.
├── Challenge.lean              # Exact upstream statement (pure Mathlib, 1 sorry placeholder)
├── Solution.lean               # Complete 0-sorry proof of CubicPathwidth.cubic_pathwidth.variants.lower_bound
├── comparator.json             # Theorem list for automated comparator verification
├── formalization.yaml          # Structured metadata (v0.4)
├── lakefile.toml               # Lean 4 Lake project configuration
├── lake-manifest.json          # Pinned Mathlib rev fc4f59e577feb1a4956671bc04ac18aaaf8cd842
├── lean-toolchain              # leanprover/lean4:v4.36.0
├── LICENSE                     # Apache-2.0
└── .github/workflows/palomar-preflight.yml
```

## 6. Key Lemmas & Proof Architecture

- `CubicPathwidth.exists_balanced_cut_of_pathwidthLE`: Extracts a balanced vertex cut $V_1$ with $M - (k+1) \le |V_1| \le M$ and `edgeCut G V₁ ≤ k + 1` from any width-$k$ path decomposition of a $3$-regular graph on $2M$ vertices.
- `CubicPathwidth.bipGraph` & `CubicPathwidth.bipGraph_isRegularOfDegree_three`: Bipartite $3$-regular graph induced by three pairwise disjoint permutations in $S_M$.
- `CubicPathwidth.card_pairwiseDisjoint_triples_ge`: Lower bound $\frac{(M!)^3}{4 M^4}$ on the number of pairwise disjoint permutation triples for $M \ge 4$.
- `CubicPathwidth.choose_le_exp_xlogx` & `CubicPathwidth.exp_xlogx_le_mul_choose`: Elementary Stirling-free entropy bounds on binomial coefficients.
- `CubicPathwidth.exp_rateF_le`: Analytic bound $\exp(\mathrm{rateF}(p, q, s)) \le (2/3)^{1/12}$ on the bad-cut parameter region.
- `CubicPathwidth.exists_good_triple_large` & `CubicPathwidth.cubic_pathwidth.variants.lower_bound`: Union bound and transfer via `Fin (2 * M) ≃ Fin M ⊕ Fin M` yielding the target theorem.

## 7. Build & Verification Instructions

```bash
lake build Challenge Solution
```

To check axioms for the target theorem:

```bash
lake env lean --stdin <<'EOF'
import Solution
#print axioms CubicPathwidth.cubic_pathwidth.variants.lower_bound
EOF
```

## 8. Axiom & Mechanical Verification Summary

- **Toolchain**: `leanprover/lean4:v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Build status**: `lake build Challenge Solution` passes with **0 errors**, **0 warnings**, and **0 `sorry`** in `Solution.lean`.
- **Axioms (`CubicPathwidth.cubic_pathwidth.variants.lower_bound`)**: `[propext, Classical.choice, Quot.sound]`
- **Comparator**: `comparator.json` lists `CubicPathwidth.cubic_pathwidth.variants.lower_bound` with `definition_names: []`; `Solution.lean` does not import `Challenge.lean`.

## 9. Limitations & Scope

- This repository proves `CubicPathwidth.cubic_pathwidth.variants.lower_bound` ($\mathrm{pw}(G) \ge 0.082 n$ for infinitely many cubic graphs); it does not formalize the upper bound `cubic_pathwidth.variants.upper_bound` or the open exact constant conjecture `cubic_pathwidth`.
- No independent human line-by-line review of the Lean proof is claimed beyond automated type-checking, axiom auditing, and upstream statement comparison.

## 10. AI Assistance & Authorship Disclosure

**Author & Maintainer**: 洪浩淼 (Hong Haomiao) (`dumbjack`)

**AI Assistance Disclosure**: Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction. Mechanically verified via Lean 4 / Lake compilation, axiom auditing, and upstream statement alignment checks; no independent human review of the mathematical proof is claimed.

## 11. References & License

- F. V. Fomin and K. Høie, *Pathwidth of cubic graphs and exact algorithms*, Information Processing Letters **97** (2006), 191–196.
- S. Gaspers, *Path decompositions of sparse graphs via Gaussian sweeps and faster exponential algorithms*, [arXiv:2611.05146](https://arxiv.org/abs/2611.05146) (2026).
- Upstream statement source: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/Wikipedia/CubicPathwidth.lean).

Licensed under the [Apache License, Version 2.0](LICENSE).
