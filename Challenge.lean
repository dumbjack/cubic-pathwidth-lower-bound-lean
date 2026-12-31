module

public import Mathlib

@[expose] public section

open Filter SimpleGraph

namespace CubicPathwidth

variable {V : Type*} [Fintype V]

/-- `G` has a path decomposition of width at most `k`: bags `X 0, ..., X (m - 1)` of size at most
`k + 1` such that every vertex and every edge lies in some bag, and the bags that contain a given
vertex are consecutive. -/
def PathwidthLE (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (X : Fin m → Finset V), (∀ v, ∃ i, v ∈ X i) ∧
    (∀ v w, G.Adj v w → ∃ i, v ∈ X i ∧ w ∈ X i) ∧
    (∀ v (i j l : Fin m), i ≤ j → j ≤ l → v ∈ X i → v ∈ X l → v ∈ X j) ∧
    ∀ i, (X i).card ≤ k + 1

/-- The pathwidth of `G`. -/
noncomputable def pathwidth (G : SimpleGraph V) : ℕ :=
  sInf {k | PathwidthLE G k}

/--
For infinitely many $n$ there is a cubic graph on $n$ vertices with pathwidth at least
$0.082n$ [FH06].
-/
theorem cubic_pathwidth.variants.lower_bound :
    ∃ᶠ n : ℕ in atTop, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧ (0.082 : ℝ) * n ≤ pathwidth G := by
  sorry

end CubicPathwidth
