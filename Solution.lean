module

public import Mathlib

@[expose] public section

open Filter SimpleGraph Finset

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

section Proof

/-! ### Section 1: Pathwidth implies a balanced small edge cut -/

private def edgeCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ u ∈ S, (G.neighborFinset u \ S).card

private lemma edgeCut_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    edgeCut G S = ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card := by
  unfold edgeCut
  have h1 : ∀ u ∈ S, (G.neighborFinset u \ S).card =
      (Sᶜ.filter (fun v => G.Adj u v)).card := by
    intro u _
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset]
    tauto
  rw [Finset.sum_congr rfl h1]
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_filter]

private lemma edgeCut_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    edgeCut G Sᶜ = edgeCut G S := by
  rw [edgeCut_eq_card_filter, edgeCut_eq_card_filter, compl_compl]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, G.adj_symm hp.2⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2, G.adj_symm hp.2], rfl⟩

private lemma edgeCut_erase_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {x : V} (hx : x ∈ S) :
    edgeCut G (S.erase x) + (G.neighborFinset x \ S).card =
      edgeCut G S + (G.neighborFinset x ∩ S).card := by
  unfold edgeCut
  have hS : S = insert x (S.erase x) := (Finset.insert_erase hx).symm
  have hx' : x ∉ S.erase x := Finset.notMem_erase x S
  conv_rhs => rw [hS, Finset.sum_insert hx']
  have hterm : ∀ u ∈ S.erase x,
      (G.neighborFinset u \ S.erase x).card =
        (G.neighborFinset u \ S).card + if G.Adj u x then 1 else 0 := by
    intro u hu
    have hux : u ≠ x := Finset.ne_of_mem_erase hu
    by_cases hadj : G.Adj u x
    · have hset : G.neighborFinset u \ S.erase x = insert x (G.neighborFinset u \ S) := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset]
        by_cases hvx : v = x
        · subst hvx; simp [hadj, hx]
        · simp [hvx]
      rw [hset, Finset.card_insert_of_notMem (by simp [hx])]
      simp [hadj]
    · have hset : G.neighborFinset u \ S.erase x = G.neighborFinset u \ S := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        by_cases hvx : v = x
        · subst hvx; simp [hadj]
        · simp [hvx]
      rw [hset]
      simp [hadj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hcnt : ∑ u ∈ S.erase x, (if G.Adj u x then 1 else 0) = (G.neighborFinset x ∩ S).card := by
    rw [← Finset.card_filter]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨_, huS⟩, hadj⟩
      exact ⟨G.adj_symm hadj, huS⟩
    · rintro ⟨hadj, huS⟩
      exact ⟨⟨(G.ne_of_adj hadj).symm, huS⟩, G.adj_symm hadj⟩
  rw [hcnt, ← hS]
  omega

private lemma edgeCut_insert_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {x : V} (hx : x ∉ S) :
    edgeCut G (insert x S) + (G.neighborFinset x ∩ S).card =
      edgeCut G S + (G.neighborFinset x \ S).card := by
  have h := edgeCut_erase_add G (insert x S) (Finset.mem_insert_self x S)
  rw [Finset.erase_insert hx] at h
  have h1 : G.neighborFinset x \ insert x S = G.neighborFinset x \ S := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hadj, hnot⟩
      exact ⟨hadj, fun hv => hnot (Or.inr hv)⟩
    · rintro ⟨hadj, hv⟩
      refine ⟨hadj, fun h => h.elim (fun h' => G.ne_of_adj hadj h'.symm) hv⟩
  have h2 : G.neighborFinset x ∩ insert x S = G.neighborFinset x ∩ S := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hadj, hv⟩
      exact ⟨hadj, hv.elim (fun h' => False.elim (G.ne_of_adj hadj h'.symm)) id⟩
    · rintro ⟨hadj, hv⟩
      exact ⟨hadj, Or.inr hv⟩
  rw [h1, h2] at h
  omega

private lemma exists_balanced_cut_of_pathwidthLE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {M k : ℕ} (hcard : Fintype.card V = 2 * M) (hpw : PathwidthLE G k) (hk : k + 1 < M) :
    ∃ V₁ : Finset V, M - (k + 1) ≤ V₁.card ∧ V₁.card ≤ M ∧ edgeCut G V₁ ≤ k + 1 := by
  rcases hpw with ⟨m, X, hcov, hedge, hcons, hbag⟩
  have hm : 0 < m := by
    by_contra hm0
    have hMpos : 0 < M := by omega
    have hVpos : 0 < Fintype.card V := by omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hVpos
    obtain ⟨i, _⟩ := hcov v
    exact hm0 (Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ i)))
  let S : Fin m → Finset V := fun i => (Finset.univ.filter (fun j : Fin m => j ≤ i)).biUnion X
  have hS_last : S ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = Finset.univ := by
    ext v
    simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨j, hj⟩ := hcov v
    exact ⟨j, Nat.le_sub_one_of_lt j.isLt, hj⟩
  have hex : ∃ i : Fin m, M ≤ (S i).card := by
    refine ⟨⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, ?_⟩
    rw [hS_last, Finset.card_univ, hcard]
    omega
  -- Choose the smallest index i₀ with M ≤ (S i₀).card
  let P : ℕ → Prop := fun t => ∃ ht : t < m, M ≤ (S ⟨t, ht⟩).card
  have hPex : ∃ t, P t := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i.val, i.isLt, hi⟩
  classical
  let t₀ := Nat.find hPex
  have ht₀_spec : P t₀ := Nat.find_spec hPex
  obtain ⟨ht₀_lt, hSt₀⟩ := ht₀_spec
  let i₀ : Fin m := ⟨t₀, ht₀_lt⟩
  have ht₀_pos : 0 < t₀ := by
    by_contra h0
    have ht0 : t₀ = 0 := by omega
    have hS0 : S i₀ = X i₀ := by
      ext v
      simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, hv⟩
        have hjeq : j = i₀ := Fin.ext (by simp only [Fin.le_def, i₀, ht0] at hj ⊢; omega)
        rwa [← hjeq]
      · intro hv; exact ⟨i₀, le_rfl, hv⟩
    have h1 := hbag i₀
    rw [← hS0] at h1
    change M ≤ (S i₀).card at hSt₀
    omega
  have hprev_lt : (S ⟨t₀ - 1, by omega⟩).card < M := by
    by_contra hge
    have hle : M ≤ (S ⟨t₀ - 1, by omega⟩).card := Nat.le_of_not_lt hge
    have hmin := Nat.find_min hPex (m := t₀ - 1) (by omega)
    exact hmin ⟨by omega, hle⟩
  let A : Finset V := S i₀ \ X i₀
  let B : Finset V := (S i₀)ᶜ
  have hS_split : S i₀ ⊆ S ⟨t₀ - 1, by omega⟩ ∪ X i₀ := by
    intro v hv
    simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨j, hj, hvj⟩ := hv
    by_cases hjeq : j = i₀
    · subst hjeq; exact Finset.mem_union_right _ hvj
    · apply Finset.mem_union_left
      simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨j, ?_, hvj⟩
      change j.val ≤ t₀ - 1
      have hne : j.val ≠ t₀ := fun h => hjeq (Fin.ext h)
      have hle : j.val ≤ t₀ := hj
      omega
  have hX_le : (X i₀).card ≤ k + 1 := hbag i₀
  have hA_card : M - (k + 1) ≤ A.card := by
    have h1 : (S i₀).card ≤ A.card + (X i₀).card := by
      have : S i₀ ⊆ A ∪ X i₀ := by
        intro v hv
        by_cases hvX : v ∈ X i₀
        · exact Finset.mem_union_right _ hvX
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvX⟩)
      exact (Finset.card_le_card this).trans (Finset.card_union_le A (X i₀))
    change M ≤ (S i₀).card at hSt₀
    omega
  have hB_card : M - (k + 1) ≤ B.card := by
    have hS_ub : (S i₀).card ≤ (S ⟨t₀ - 1, by omega⟩).card + (X i₀).card :=
      (Finset.card_le_card hS_split).trans (Finset.card_union_le _ _)
    have hcompl : B.card = Fintype.card V - (S i₀).card := Finset.card_compl (S i₀)
    omega
  -- No edges between A and B
  have hno_AB : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨r, hur, hvr⟩ := hedge u v hadj
    have huS : u ∈ S i₀ := (Finset.mem_sdiff.mp hu).1
    have huX : u ∉ X i₀ := (Finset.mem_sdiff.mp hu).2
    have hvS : v ∉ S i₀ := Finset.mem_compl.mp hv
    simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at huS hvS
    obtain ⟨j, hji, huj⟩ := huS
    have hr_gt : i₀ ≤ r := by
      by_contra hlt
      exact hvS ⟨r, le_of_not_ge hlt, hvr⟩
    exact huX (hcons u j i₀ r hji hr_gt huj hur)
  -- Choose X₁ ⊆ X i₀ minimizing edgeCut G (A ∪ X₁)
  have hne : (X i₀).powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  obtain ⟨X₁, hX₁_mem, hX₁_min⟩ :=
    Finset.exists_min_image (X i₀).powerset (fun T => edgeCut G (A ∪ T)) hne
  have hX₁_sub : X₁ ⊆ X i₀ := Finset.mem_powerset.mp hX₁_mem
  let U := A ∪ X₁
  have hdisj_AX : Disjoint A (X i₀) := Finset.sdiff_disjoint
  have hdisj_AX₁ : Disjoint A X₁ := Disjoint.mono_right hX₁_sub hdisj_AX
  have hdisj_UB : Disjoint U B := by
    rw [Finset.disjoint_left]
    intro v hvU hvB
    have hvS : v ∈ S i₀ := by
      rcases Finset.mem_union.mp hvU with hvA | hvX₁
      · exact (Finset.mem_sdiff.mp hvA).1
      · have hvX : v ∈ X i₀ := hX₁_sub hvX₁
        simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i₀, le_rfl, hvX⟩
    exact (Finset.mem_compl.mp hvB) hvS
  -- Every x ∈ X₁ has at most 1 neighbor outside U
  have hX₁_deg : ∀ x ∈ X₁, (G.neighborFinset x \ U).card ≤ 1 := by
    intro x hx
    have hxU : x ∈ U := Finset.mem_union_right A hx
    have hU_erase : U.erase x = A ∪ X₁.erase x := by
      ext v
      simp only [U, Finset.mem_erase, Finset.mem_union]
      by_cases hvA : v ∈ A
      · have hvx : v ≠ x := fun h => (Finset.disjoint_left.mp hdisj_AX₁) hvA (h ▸ hx)
        simp [hvA, hvx]
      · simp [hvA]
    have hmin_x : edgeCut G U ≤ edgeCut G (U.erase x) := by
      rw [hU_erase]
      exact hX₁_min (X₁.erase x) (Finset.mem_powerset.mpr ((Finset.erase_subset x X₁).trans hX₁_sub))
    have hadd := edgeCut_erase_add G U hxU
    have hdeg : (G.neighborFinset x \ U).card + (G.neighborFinset x ∩ U).card = 3 := by
      rw [Finset.card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree, hreg x]
    omega
  -- Every x ∈ X i₀ \ X₁ has at most 1 neighbor inside U
  have hX₂_deg : ∀ x ∈ X i₀ \ X₁, (G.neighborFinset x ∩ U).card ≤ 1 := by
    intro x hx
    have hxX : x ∈ X i₀ := (Finset.mem_sdiff.mp hx).1
    have hxX₁ : x ∉ X₁ := (Finset.mem_sdiff.mp hx).2
    have hxU : x ∉ U := by
      intro h
      rcases Finset.mem_union.mp h with hxA | hx1
      · exact (Finset.mem_sdiff.mp hxA).2 hxX
      · exact hxX₁ hx1
    have hU_ins : insert x U = A ∪ insert x X₁ := by
      ext v; simp [U]
    have hmin_x : edgeCut G U ≤ edgeCut G (insert x U) := by
      rw [hU_ins]
      exact hX₁_min (insert x X₁)
        (Finset.mem_powerset.mpr (Finset.insert_subset hxX hX₁_sub))
    have hadd := edgeCut_insert_add G U hxU
    have hdeg : (G.neighborFinset x \ U).card + (G.neighborFinset x ∩ U).card = 3 := by
      rw [Finset.card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree, hreg x]
    omega
  -- Bound edgeCut G U ≤ (X i₀).card ≤ k + 1
  have hcut_le : edgeCut G U ≤ k + 1 := by
    rw [edgeCut_eq_card_filter]
    let E := (U ×ˢ Uᶜ).filter (fun p => G.Adj p.1 p.2)
    let E₁ := E.filter (fun p => p.1 ∈ X₁)
    let E₂ := E.filter (fun p => p.2 ∈ X i₀ \ X₁)
    have hE_sub : E ⊆ E₁ ∪ E₂ := by
      intro p hp
      have hpU : p.1 ∈ U := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hpUc : p.2 ∈ Uᶜ := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
      by_cases h1 : p.1 ∈ X₁
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
      · have hpA : p.1 ∈ A := (Finset.mem_union.mp hpU).resolve_right h1
        have hp2X : p.2 ∈ X i₀ \ X₁ := by
          refine Finset.mem_sdiff.mpr ⟨?_, fun h => (Finset.mem_compl.mp hpUc) (Finset.mem_union_right A h)⟩
          by_contra hp2nX
          have hp2nS : p.2 ∉ S i₀ := by
            intro hp2S
            exact (Finset.mem_compl.mp hpUc) (Finset.mem_union_left X₁ (Finset.mem_sdiff.mpr ⟨hp2S, hp2nX⟩))
          exact hno_AB p.1 hpA p.2 (Finset.mem_compl.mpr hp2nS) hadj
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hp2X⟩)
    have hE₁_le : E₁.card ≤ X₁.card := by
      have h1 : E₁.card ≤ ∑ x ∈ X₁, (G.neighborFinset x \ U).card := by
        have hsub : E₁ ⊆ X₁.biUnion (fun x => (G.neighborFinset x \ U).image (fun y => (x, y))) := by
          intro p hp
          obtain ⟨hpE, hp1⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpProd, hadj⟩ := Finset.mem_filter.mp hpE
          obtain ⟨_, hp2⟩ := Finset.mem_product.mp hpProd
          refine Finset.mem_biUnion.mpr ⟨p.1, hp1, Finset.mem_image.mpr ⟨p.2, ?_, rfl⟩⟩
          exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G p.1 p.2).mpr hadj,
            Finset.mem_compl.mp hp2⟩
        calc E₁.card
            ≤ (X₁.biUnion (fun x => (G.neighborFinset x \ U).image (fun y => (x, y)))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ x ∈ X₁, ((G.neighborFinset x \ U).image (fun y => (x, y))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ x ∈ X₁, (G.neighborFinset x \ U).card :=
              Finset.sum_le_sum fun x _ => Finset.card_image_le
      calc E₁.card ≤ ∑ x ∈ X₁, (G.neighborFinset x \ U).card := h1
        _ ≤ ∑ _x ∈ X₁, 1 := Finset.sum_le_sum fun x hx => hX₁_deg x hx
        _ = X₁.card := by simp
    have hE₂_le : E₂.card ≤ (X i₀ \ X₁).card := by
      have h2 : E₂.card ≤ ∑ y ∈ X i₀ \ X₁, (G.neighborFinset y ∩ U).card := by
        have hsub : E₂ ⊆ (X i₀ \ X₁).biUnion (fun y => (G.neighborFinset y ∩ U).image (fun x => (x, y))) := by
          intro p hp
          obtain ⟨hpE, hp2⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpProd, hadj⟩ := Finset.mem_filter.mp hpE
          obtain ⟨hp1, _⟩ := Finset.mem_product.mp hpProd
          refine Finset.mem_biUnion.mpr ⟨p.2, hp2, Finset.mem_image.mpr ⟨p.1, ?_, rfl⟩⟩
          exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G p.2 p.1).mpr (G.adj_symm hadj), hp1⟩
        calc E₂.card
            ≤ ((X i₀ \ X₁).biUnion (fun y => (G.neighborFinset y ∩ U).image (fun x => (x, y)))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ y ∈ X i₀ \ X₁, ((G.neighborFinset y ∩ U).image (fun x => (x, y))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ y ∈ X i₀ \ X₁, (G.neighborFinset y ∩ U).card :=
              Finset.sum_le_sum fun y _ => Finset.card_image_le
      calc E₂.card ≤ ∑ y ∈ X i₀ \ X₁, (G.neighborFinset y ∩ U).card := h2
        _ ≤ ∑ _y ∈ X i₀ \ X₁, 1 := Finset.sum_le_sum fun y hy => hX₂_deg y hy
        _ = (X i₀ \ X₁).card := by simp
    have hpart : X₁.card + (X i₀ \ X₁).card = (X i₀).card := by
      rw [add_comm]
      exact Finset.card_sdiff_add_card_eq_card hX₁_sub
    calc E.card ≤ (E₁ ∪ E₂).card := Finset.card_le_card hE_sub
      _ ≤ E₁.card + E₂.card := Finset.card_union_le E₁ E₂
      _ ≤ X₁.card + (X i₀ \ X₁).card := Nat.add_le_add hE₁_le hE₂_le
      _ = (X i₀).card := hpart
      _ ≤ k + 1 := hX_le
  -- Finally pick U or Uᶜ so that card ≤ M
  have hU_ge : M - (k + 1) ≤ U.card := hA_card.trans (Finset.card_le_card Finset.subset_union_left)
  have hUc_ge : M - (k + 1) ≤ Uᶜ.card := by
    have hB_sub : B ⊆ Uᶜ := Finset.subset_compl_iff_disjoint_left.mpr hdisj_UB
    exact hB_card.trans (Finset.card_le_card hB_sub)
  have hsum : U.card + Uᶜ.card = 2 * M := by
    rw [Finset.card_add_card_compl, hcard]
  by_cases hUle : U.card ≤ M
  · exact ⟨U, hU_ge, hUle, hcut_le⟩
  · refine ⟨Uᶜ, hUc_ge, by omega, ?_⟩
    rwa [edgeCut_compl]

/-! ### Section 2: Bipartite 3-regular graphs from permutation triples -/

private def PairwiseDisjoint {M : ℕ} (π₁ π₂ π₃ : Equiv.Perm (Fin M)) : Prop :=
  ∀ x, π₁ x ≠ π₂ x ∧ π₂ x ≠ π₃ x ∧ π₁ x ≠ π₃ x

private instance {M : ℕ} (π₁ π₂ π₃ : Equiv.Perm (Fin M)) :
    Decidable (PairwiseDisjoint π₁ π₂ π₃) :=
  inferInstanceAs (Decidable (∀ x, π₁ x ≠ π₂ x ∧ π₂ x ≠ π₃ x ∧ π₁ x ≠ π₃ x))

private def bipGraph {M : ℕ} (π₁ π₂ π₃ : Equiv.Perm (Fin M)) :
    SimpleGraph (Fin M ⊕ Fin M) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inr y => π₁ x = y ∨ π₂ x = y ∨ π₃ x = y
    | Sum.inr y, Sum.inl x => π₁ x = y ∨ π₂ x = y ∨ π₃ x = y
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp at h ⊢; exact h; exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

private instance {M : ℕ} (π₁ π₂ π₃ : Equiv.Perm (Fin M)) :
    DecidableRel (bipGraph π₁ π₂ π₃).Adj := fun u v => by
  cases u <;> cases v <;> unfold bipGraph <;> dsimp only <;> infer_instance

private lemma bipGraph_isRegularOfDegree_three {M : ℕ} {π₁ π₂ π₃ : Equiv.Perm (Fin M)}
    (hpd : PairwiseDisjoint π₁ π₂ π₃) :
    (bipGraph π₁ π₂ π₃).IsRegularOfDegree 3 := by
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases u with
  | inl x =>
    have hset : (bipGraph π₁ π₂ π₃).neighborFinset (Sum.inl x) =
        {Sum.inr (π₁ x), Sum.inr (π₂ x), Sum.inr (π₃ x)} := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      cases v with
      | inl _ => simp [bipGraph]
      | inr y =>
        simp only [bipGraph, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq]
        tauto
    rw [hset]
    obtain ⟨h12, h23, h13⟩ := hpd x
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  | inr y =>
    have hset : (bipGraph π₁ π₂ π₃).neighborFinset (Sum.inr y) =
        {Sum.inl (π₁.symm y), Sum.inl (π₂.symm y), Sum.inl (π₃.symm y)} := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      cases v with
      | inr _ => simp [bipGraph]
      | inl x =>
        simp only [bipGraph, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq]
        constructor
        · rintro (h | h | h)
          · left; exact π₁.eq_symm_apply.mpr h
          · right; left; exact π₂.eq_symm_apply.mpr h
          · right; right; exact π₃.eq_symm_apply.mpr h
        · rintro (h | h | h)
          · left; rw [h, Equiv.apply_symm_apply]
          · right; left; rw [h, Equiv.apply_symm_apply]
          · right; right; rw [h, Equiv.apply_symm_apply]
    rw [hset]
    have h12 : π₁.symm y ≠ π₂.symm y := fun h => by
      have hne := (hpd (π₂.symm y)).1
      rw [← h, Equiv.apply_symm_apply] at hne
      rw [h, Equiv.apply_symm_apply] at hne
      exact hne rfl
    have h23 : π₂.symm y ≠ π₃.symm y := fun h => by
      have hne := (hpd (π₃.symm y)).2.1
      rw [← h, Equiv.apply_symm_apply] at hne
      rw [h, Equiv.apply_symm_apply] at hne
      exact hne rfl
    have h13 : π₁.symm y ≠ π₃.symm y := fun h => by
      have hne := (hpd (π₃.symm y)).2.2
      rw [← h, Equiv.apply_symm_apply] at hne
      rw [h, Equiv.apply_symm_apply] at hne
      exact hne rfl
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

private def permCut {M : ℕ} (π : Equiv.Perm (Fin M)) (A_L A_R : Finset (Fin M)) : ℕ :=
  (A_L.filter (fun x => π x ∉ A_R)).card + (A_Lᶜ.filter (fun x => π x ∈ A_R)).card

private lemma edgeCut_bipGraph_eq {M : ℕ} {π₁ π₂ π₃ : Equiv.Perm (Fin M)}
    (hpd : PairwiseDisjoint π₁ π₂ π₃) (V₁ : Finset (Fin M ⊕ Fin M)) :
    let A_L := Finset.univ.filter (fun x : Fin M => Sum.inl x ∈ V₁)
    let A_R := Finset.univ.filter (fun y : Fin M => Sum.inr y ∈ V₁)
    edgeCut (bipGraph π₁ π₂ π₃) V₁ =
      permCut π₁ A_L A_R + permCut π₂ A_L A_R + permCut π₃ A_L A_R := by
  intro A_L A_R
  rw [edgeCut_eq_card_filter]
  -- Split pairs (u, v) in V₁ × V₁ᶜ with Adj u v into (inl x, inr y) and (inr y, inl x)
  let E := (V₁ ×ˢ V₁ᶜ).filter (fun p => (bipGraph π₁ π₂ π₃).Adj p.1 p.2)
  let E_LR := E.filter (fun p => p.1.isLeft)
  let E_RL := E.filter (fun p => p.1.isRight)
  have hE_split : E.card = E_LR.card + E_RL.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [E_LR, E_RL, Finset.mem_union, Finset.mem_filter]
      cases p.1 <;> simp
    · rw [Finset.disjoint_left]
      intro p h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      cases hp1 : p.1 <;> simp [hp1] at h1' h2'
  have hLR : E_LR.card =
      (A_L.filter (fun x => π₁ x ∉ A_R)).card +
      (A_L.filter (fun x => π₂ x ∉ A_R)).card +
      (A_L.filter (fun x => π₃ x ∉ A_R)).card := by
    let S₁ : Finset ((Fin M ⊕ Fin M) × (Fin M ⊕ Fin M)) :=
      (A_L.filter (fun x => π₁ x ∉ A_R)).image (fun x => (Sum.inl x, Sum.inr (π₁ x)))
    let S₂ : Finset ((Fin M ⊕ Fin M) × (Fin M ⊕ Fin M)) :=
      (A_L.filter (fun x => π₂ x ∉ A_R)).image (fun x => (Sum.inl x, Sum.inr (π₂ x)))
    let S₃ : Finset ((Fin M ⊕ Fin M) × (Fin M ⊕ Fin M)) :=
      (A_L.filter (fun x => π₃ x ∉ A_R)).image (fun x => (Sum.inl x, Sum.inr (π₃ x)))
    have hEq : E_LR = S₁ ∪ S₂ ∪ S₃ := by
      ext ⟨u, v⟩
      cases u with
      | inr _ => simp [E_LR, S₁, S₂, S₃]
      | inl x =>
        cases v with
        | inl x' =>
          simp only [E_LR, E, S₁, S₂, S₃, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_self,
            iff_false, not_and]
          intro h; exact False.elim (by simpa [bipGraph] using h.2)
        | inr y =>
          simp only [E_LR, E, S₁, S₂, S₃, A_L, A_R, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_univ, true_and,
            Sum.isLeft_inl, and_true, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq]
          dsimp only [bipGraph]
          constructor
          · rintro ⟨⟨hx, hy⟩, h1 | h2 | h3⟩
            · left; left; exact ⟨x, ⟨hx, by simpa [h1] using hy⟩, rfl, h1⟩
            · left; right; exact ⟨x, ⟨hx, by simpa [h2] using hy⟩, rfl, h2⟩
            · right; exact ⟨x, ⟨hx, by simpa [h3] using hy⟩, rfl, h3⟩
          · rintro ((⟨x', ⟨hx, hy⟩, rfl, h1⟩ | ⟨x', ⟨hx, hy⟩, rfl, h2⟩) | ⟨x', ⟨hx, hy⟩, rfl, h3⟩)
            · exact ⟨⟨hx, by simpa [h1] using hy⟩, Or.inl h1⟩
            · exact ⟨⟨hx, by simpa [h2] using hy⟩, Or.inr (Or.inl h2)⟩
            · exact ⟨⟨hx, by simpa [h3] using hy⟩, Or.inr (Or.inr h3)⟩
    have hd12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨x', _, hx'⟩
      have hx : x' = x := Sum.inl.inj (Prod.mk.inj hx').1
      subst hx
      exact (hpd x').1 (Sum.inr.inj (Prod.mk.inj hx').2).symm
    have hd123 : Disjoint (S₁ ∪ S₂) S₃ := by
      rw [Finset.disjoint_left]
      intro p h12 h3
      rcases Finset.mem_image.mp h3 with ⟨x₃, _, rfl⟩
      rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨x₁, _, hx⟩
        have : x₁ = x₃ := Sum.inl.inj (Prod.mk.inj hx).1
        subst this
        exact (hpd x₁).2.2 (Sum.inr.inj (Prod.mk.inj hx).2)
      · rcases Finset.mem_image.mp h2 with ⟨x₂, _, hx⟩
        have : x₂ = x₃ := Sum.inl.inj (Prod.mk.inj hx).1
        subst this
        exact (hpd x₂).2.1 (Sum.inr.inj (Prod.mk.inj hx).2)
    rw [hEq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
    have hinj : ∀ π : Equiv.Perm (Fin M),
        Function.Injective (fun x => (Sum.inl x, Sum.inr (π x)) : Fin M → (Fin M ⊕ Fin M) × (Fin M ⊕ Fin M)) :=
      fun _ _ _ h => Sum.inl.inj (Prod.mk.inj h).1
    rw [Finset.card_image_of_injective _ (hinj π₁),
      Finset.card_image_of_injective _ (hinj π₂),
      Finset.card_image_of_injective _ (hinj π₃)]
  have hRL : E_RL.card =
      (A_Lᶜ.filter (fun x => π₁ x ∈ A_R)).card +
      (A_Lᶜ.filter (fun x => π₂ x ∈ A_R)).card +
      (A_Lᶜ.filter (fun x => π₃ x ∈ A_R)).card := by
    let T₁ : Finset ((Fin M ⊕ Fin M) × (Fin M ⊕ Fin M)) :=
      (A_Lᶜ.filter (fun x => π₁ x ∈ A_R)).image (fun x => (Sum.inr (π₁ x), Sum.inl x))
    let T₂ : Finset ((Fin M ⊕ Fin M) × (Fin M ⊕ Fin M)) :=
      (A_Lᶜ.filter (fun x => π₂ x ∈ A_R)).image (fun x => (Sum.inr (π₂ x), Sum.inl x))
    let T₃ : Finset ((Fin M ⊕ Fin M) × (Fin M ⊕ Fin M)) :=
      (A_Lᶜ.filter (fun x => π₃ x ∈ A_R)).image (fun x => (Sum.inr (π₃ x), Sum.inl x))
    have hEq : E_RL = T₁ ∪ T₂ ∪ T₃ := by
      ext ⟨u, v⟩
      cases u with
      | inl _ => simp [E_RL, T₁, T₂, T₃]
      | inr y =>
        cases v with
        | inr y' =>
          simp only [E_RL, E, T₁, T₂, T₃, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Prod.mk.injEq, Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_self,
            iff_false, not_and]
          intro h; exact False.elim (by simpa [bipGraph] using h.2)
        | inl x =>
          simp only [E_RL, E, T₁, T₂, T₃, A_L, A_R, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_univ, true_and,
            Sum.isRight_inr, and_true, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq]
          dsimp only [bipGraph]
          constructor
          · rintro ⟨⟨hy, hx⟩, h1 | h2 | h3⟩
            · left; left; exact ⟨x, ⟨hx, by simpa [h1] using hy⟩, h1, rfl⟩
            · left; right; exact ⟨x, ⟨hx, by simpa [h2] using hy⟩, h2, rfl⟩
            · right; exact ⟨x, ⟨hx, by simpa [h3] using hy⟩, h3, rfl⟩
          · rintro ((⟨x', ⟨hx, hy⟩, h1, rfl⟩ | ⟨x', ⟨hx, hy⟩, h2, rfl⟩) | ⟨x', ⟨hx, hy⟩, h3, rfl⟩)
            · exact ⟨⟨by simpa [h1] using hy, hx⟩, Or.inl h1⟩
            · exact ⟨⟨by simpa [h2] using hy, hx⟩, Or.inr (Or.inl h2)⟩
            · exact ⟨⟨by simpa [h3] using hy, hx⟩, Or.inr (Or.inr h3)⟩
    have hd12 : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨x', _, hx'⟩
      have hx : x' = x := Sum.inl.inj (Prod.mk.inj hx').2
      subst hx
      exact (hpd x').1 (Sum.inr.inj (Prod.mk.inj hx').1).symm
    have hd123 : Disjoint (T₁ ∪ T₂) T₃ := by
      rw [Finset.disjoint_left]
      intro p h12 h3
      rcases Finset.mem_image.mp h3 with ⟨x₃, _, rfl⟩
      rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨x₁, _, hx⟩
        have : x₁ = x₃ := Sum.inl.inj (Prod.mk.inj hx).2
        subst this
        exact (hpd x₁).2.2 (Sum.inr.inj (Prod.mk.inj hx).1)
      · rcases Finset.mem_image.mp h2 with ⟨x₂, _, hx⟩
        have : x₂ = x₃ := Sum.inl.inj (Prod.mk.inj hx).2
        subst this
        exact (hpd x₂).2.1 (Sum.inr.inj (Prod.mk.inj hx).1)
    rw [hEq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
    have hinj : ∀ π : Equiv.Perm (Fin M),
        Function.Injective (fun x => (Sum.inr (π x), Sum.inl x) : Fin M → (Fin M ⊕ Fin M) × (Fin M ⊕ Fin M)) :=
      fun _ _ _ h => Sum.inl.inj (Prod.mk.inj h).2
    rw [Finset.card_image_of_injective _ (hinj π₁),
      Finset.card_image_of_injective _ (hinj π₂),
      Finset.card_image_of_injective _ (hinj π₃)]
  unfold permCut
  change E.card = _
  omega

/-! ### Section 3: Lower bound on pairwise disjoint permutation triples -/

private lemma card_avoiding_forb_ge :
    ∀ M : ℕ, 4 ≤ M →
      ∀ (forb : Fin M → Finset (Fin M)),
        (∀ x, (forb x).card ≤ 2) →
        (∀ y, (Finset.univ.filter (fun x => y ∈ forb x)).card ≤ 2) →
        (M - 2).factorial ≤
          2 * (Finset.univ.filter (fun π : Equiv.Perm (Fin M) => ∀ x, π x ∉ forb x)).card := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
    intro forb hrow hcol
    -- Base case M = 4: apply Hall's marriage theorem to t x = (forb x)ᶜ
    let t : Fin 4 → Finset (Fin 4) := fun x => (forb x)ᶜ
    have hhall : ∀ s : Finset (Fin 4), s.card ≤ (s.biUnion t).card := by
      intro s
      by_cases hs0 : s.card = 0
      · omega
      by_cases hs2 : s.card ≤ 2
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hs0)
        have htx : 2 ≤ (t x).card := by
          have := hrow x
          have hc : (t x).card = 4 - (forb x).card := by
            simpa [t] using Finset.card_compl (forb x)
          omega
        exact hs2.trans (htx.trans (Finset.card_le_card (Finset.subset_biUnion_of_mem t hx)))
      · -- s.card ≥ 3: every y ∈ Fin 4 is in t x for some x ∈ s
        have huniv : s.biUnion t = Finset.univ := by
          ext y
          simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, t, Finset.mem_compl]
          by_contra hall
          push Not at hall
          have hsub : s ⊆ Finset.univ.filter (fun x => y ∈ forb x) := by
            intro x hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hall x hx⟩
          have h1 := Finset.card_le_card hsub
          have h2 := hcol y
          omega
        rw [huniv, Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_le_univ s).trans (by simp)
    obtain ⟨f, hfinj, hfmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
    let π : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hπ : π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => ∀ x, π x ∉ forb x) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x
      exact Finset.mem_compl.mp (hfmem x)
    have hpos : 1 ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => ∀ x, π x ∉ forb x)).card :=
      Finset.card_pos.mpr ⟨π, hπ⟩
    have hfac : (4 - 2).factorial = 2 := by decide
    omega
  | succ M hM ih =>
    intro forb hrow hcol
    let x₀ : Fin (M + 1) := Fin.last M
    let avail : Finset (Fin (M + 1)) := (forb x₀)ᶜ
    have havail : M - 1 ≤ avail.card := by
      have h1 := hrow x₀
      have h2 : avail.card = M + 1 - (forb x₀).card := by
        simpa [avail] using Finset.card_compl (forb x₀)
      omega
    let S := Finset.univ.filter (fun π : Equiv.Perm (Fin (M + 1)) => ∀ x, π x ∉ forb x)
    have hS_ge : ∑ y₀ ∈ avail, (S.filter (fun π => π x₀ = y₀)).card ≤ S.card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card ?_
        intro π hπ
        rcases Finset.mem_biUnion.mp hπ with ⟨y₀, _, h⟩
        exact (Finset.mem_filter.mp h).1
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro π h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hfiber : ∀ y₀ ∈ avail,
        (M - 2).factorial ≤ 2 * (S.filter (fun π => π x₀ = y₀)).card := by
      intro y₀ hy₀
      let forb' : Fin M → Finset (Fin M) := fun x =>
        Finset.univ.filter (fun y => y₀.succAbove y ∈ forb x.castSucc)
      have hrow' : ∀ x : Fin M, (forb' x).card ≤ 2 := by
        intro x
        have hsub : (forb' x).image y₀.succAbove ⊆ forb x.castSucc := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          exact (Finset.mem_filter.mp hy).2
        rw [← Finset.card_image_of_injective (forb' x) (Fin.succAbove_right_injective)]
        exact (Finset.card_le_card hsub).trans (hrow x.castSucc)
      have hcol' : ∀ y : Fin M, (Finset.univ.filter (fun x => y ∈ forb' x)).card ≤ 2 := by
        intro y
        have hsub : (Finset.univ.filter (fun x : Fin M => y ∈ forb' x)).image Fin.castSucc ⊆
            Finset.univ.filter (fun x : Fin (M + 1) => y₀.succAbove y ∈ forb x) := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2⟩
        rw [← Finset.card_image_of_injective _ (Fin.castSucc_injective M)]
        exact (Finset.card_le_card hsub).trans (hcol (y₀.succAbove y))
      have hih := ih forb' hrow' hcol'
      let S' := Finset.univ.filter (fun π' : Equiv.Perm (Fin M) => ∀ x, π' x ∉ forb' x)
      let f_ext (π' : Equiv.Perm (Fin M)) : Fin (M + 1) → Fin (M + 1) :=
        Fin.lastCases y₀ (fun x => y₀.succAbove (π' x))
      have hf_inj : ∀ π' : Equiv.Perm (Fin M), Function.Injective (f_ext π') := by
        intro π' a b
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · refine Fin.lastCases (fun _ => rfl) (fun b' hb => ?_) b
          simp only [f_ext, Fin.lastCases_last, Fin.lastCases_castSucc] at hb
          exact False.elim (Fin.succAbove_ne y₀ (π' b') hb.symm)
        · refine Fin.lastCases (fun hb => ?_) (fun b' hb => ?_) b
          · simp only [f_ext, Fin.lastCases_last, Fin.lastCases_castSucc] at hb
            exact False.elim (Fin.succAbove_ne y₀ (π' a') hb)
          · simp only [f_ext, Fin.lastCases_castSucc] at hb
            exact congrArg Fin.castSucc (π'.injective (Fin.succAbove_right_injective hb))
      let lift (π' : Equiv.Perm (Fin M)) : Equiv.Perm (Fin (M + 1)) :=
        Equiv.ofBijective (f_ext π') (Finite.injective_iff_bijective.mp (hf_inj π'))
      have hcard_le : S'.card ≤ (S.filter (fun π => π x₀ = y₀)).card := by
        refine Finset.card_le_card_of_injOn lift ?_ ?_
        · intro π' hπ'
          have hπ'avoid := (Finset.mem_filter.mp hπ').2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩, ?_⟩
          · refine Fin.lastCases ?_ (fun x' => ?_) x
            · simpa [lift, f_ext] using Finset.mem_compl.mp hy₀
            · simpa [lift, f_ext, forb'] using hπ'avoid x'
          · simp [lift, f_ext, x₀]
        · intro π₁ _ π₂ _ heq
          ext x
          have hx := Equiv.congr_fun heq x.castSucc
          simp only [lift, Equiv.ofBijective_apply, f_ext, Fin.lastCases_castSucc] at hx
          exact congrArg Fin.val (Fin.succAbove_right_injective hx)
      change (M - 2).factorial ≤ 2 * S'.card at hih
      omega
    have hsum_le : avail.card * (M - 2).factorial ≤ 2 * S.card := by
      calc avail.card * (M - 2).factorial
          = ∑ _y₀ ∈ avail, (M - 2).factorial := by simp
        _ ≤ ∑ y₀ ∈ avail, 2 * (S.filter (fun π => π x₀ = y₀)).card :=
            Finset.sum_le_sum hfiber
        _ = 2 * ∑ y₀ ∈ avail, (S.filter (fun π => π x₀ = y₀)).card := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * S.card := Nat.mul_le_mul_left 2 hS_ge
    have hfac : (M + 1 - 2).factorial = (M - 1) * (M - 2).factorial := by
      have h1 : M + 1 - 2 = (M - 2) + 1 := by omega
      rw [h1, Nat.factorial_succ]
      congr 1; omega
    rw [hfac]
    exact (Nat.mul_le_mul_right _ havail).trans hsum_le

private lemma card_pairwiseDisjoint_triples_ge {M : ℕ} (hM : 4 ≤ M) :
    M.factorial * (M - 2).factorial * (M - 2).factorial ≤
      4 * (Finset.univ.filter (fun t : Equiv.Perm (Fin M) × Equiv.Perm (Fin M) × Equiv.Perm (Fin M) =>
        PairwiseDisjoint t.1 t.2.1 t.2.2)).card := by
  let Good := Finset.univ.filter
    (fun t : Equiv.Perm (Fin M) × Equiv.Perm (Fin M) × Equiv.Perm (Fin M) =>
      PairwiseDisjoint t.1 t.2.1 t.2.2)
  have h1 : ∀ π₁ : Equiv.Perm (Fin M),
      (M - 2).factorial * (M - 2).factorial ≤
        4 * (Good.filter (fun t => t.1 = π₁)).card := by
    intro π₁
    let S₂ := Finset.univ.filter (fun π₂ : Equiv.Perm (Fin M) => ∀ x, π₂ x ≠ π₁ x)
    have hS₂ : (M - 2).factorial ≤ 2 * S₂.card := by
      have h := card_avoiding_forb_ge M hM (fun x => {π₁ x})
        (fun x => by simp)
        (fun y => by
          have : (Finset.univ.filter (fun x : Fin M => y ∈ ({π₁ x} : Finset (Fin M)))) = {π₁.symm y} := by
            ext x; simp [Equiv.eq_symm_apply, eq_comm]
          rw [this]; simp)
      simpa [S₂] using h
    have hS₃ : ∀ π₂ ∈ S₂,
        (M - 2).factorial ≤ 2 * (Good.filter (fun t => t.1 = π₁ ∧ t.2.1 = π₂)).card := by
      intro π₂ hπ₂
      have hdisj12 : ∀ x, π₂ x ≠ π₁ x := (Finset.mem_filter.mp hπ₂).2
      have h := card_avoiding_forb_ge M hM (fun x => {π₁ x, π₂ x})
        (fun x => (Finset.card_insert_le _ _).trans (by simp))
        (fun y => by
          have : Finset.univ.filter (fun x : Fin M => y ∈ ({π₁ x, π₂ x} : Finset (Fin M))) ⊆
              {π₁.symm y, π₂.symm y} := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton] at hx ⊢
            rcases hx with h | h
            · left; exact (π₁.eq_symm_apply.mpr h.symm)
            · right; exact (π₂.eq_symm_apply.mpr h.symm)
          exact (Finset.card_le_card this).trans ((Finset.card_insert_le _ _).trans (by simp)))
      have hcard_eq : (Finset.univ.filter (fun π₃ : Equiv.Perm (Fin M) =>
            ∀ x, π₃ x ∉ ({π₁ x, π₂ x} : Finset (Fin M)))).card =
          (Good.filter (fun t => t.1 = π₁ ∧ t.2.1 = π₂)).card := by
        refine Finset.card_bij (fun π₃ _ => (π₁, π₂, π₃)) ?_ ?_ ?_
        · intro π₃ hπ₃
          have h3 := (Finset.mem_filter.mp hπ₃).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩, rfl, rfl⟩
          have hx := h3 x
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          exact ⟨(hdisj12 x).symm, Ne.symm hx.2, Ne.symm hx.1⟩
        · intro a _ b _ hab
          exact congrArg (fun t => t.2.2) hab
        · intro t ht
          rcases t with ⟨t1, t2, t3⟩
          have hgood := (Finset.mem_filter.mp ht).1
          have hpd : PairwiseDisjoint t1 t2 t3 := (Finset.mem_filter.mp hgood).2
          have heq := (Finset.mem_filter.mp ht).2
          rcases heq with ⟨rfl, rfl⟩
          refine ⟨t3, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or]
          intro x
          exact ⟨(hpd x).2.2.symm, (hpd x).2.1.symm⟩
      rwa [← hcard_eq]
    have hsplit : ∑ π₂ ∈ S₂, (Good.filter (fun t => t.1 = π₁ ∧ t.2.1 = π₂)).card ≤
        (Good.filter (fun t => t.1 = π₁)).card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card ?_
        intro t ht
        rcases Finset.mem_biUnion.mp ht with ⟨π₂, _, h⟩
        simp only [Finset.mem_filter] at h ⊢
        exact ⟨h.1, h.2.1⟩
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro t h1 h2
        exact hab ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    calc (M - 2).factorial * (M - 2).factorial
        ≤ (2 * S₂.card) * (M - 2).factorial := Nat.mul_le_mul_right _ hS₂
      _ = 2 * (S₂.card * (M - 2).factorial) := by ring
      _ = 2 * ∑ _π₂ ∈ S₂, (M - 2).factorial := by simp
      _ ≤ 2 * ∑ π₂ ∈ S₂, 2 * (Good.filter (fun t => t.1 = π₁ ∧ t.2.1 = π₂)).card :=
          Nat.mul_le_mul_left 2 (Finset.sum_le_sum hS₃)
      _ = 4 * ∑ π₂ ∈ S₂, (Good.filter (fun t => t.1 = π₁ ∧ t.2.1 = π₂)).card := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * (Good.filter (fun t => t.1 = π₁)).card := Nat.mul_le_mul_left 4 hsplit
  have hsplit1 : ∑ π₁ : Equiv.Perm (Fin M), (Good.filter (fun t => t.1 = π₁)).card = Good.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext t; simp
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t h1 h2
      exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  calc M.factorial * (M - 2).factorial * (M - 2).factorial
      = Fintype.card (Equiv.Perm (Fin M)) * ((M - 2).factorial * (M - 2).factorial) := by
        rw [Fintype.card_perm, Fintype.card_fin]; ring
    _ = ∑ _π₁ : Equiv.Perm (Fin M), (M - 2).factorial * (M - 2).factorial := by simp
    _ ≤ ∑ π₁ : Equiv.Perm (Fin M), 4 * (Good.filter (fun t => t.1 = π₁)).card :=
        Finset.sum_le_sum fun π₁ _ => h1 π₁
    _ = 4 * ∑ π₁ : Equiv.Perm (Fin M), (Good.filter (fun t => t.1 = π₁)).card := by
        rw [← Finset.mul_sum]
    _ = 4 * Good.card := by rw [hsplit1]

/-! ### Section 4: Exact hypergeometric counting & elementary binomial entropy bounds -/

private lemma card_perm_image_eq {M : ℕ} (A S : Finset (Fin M)) (hcard : A.card = S.card) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin M) => A.image π = S)).card =
      A.card.factorial * (M - A.card).factorial := by
  have hc : Aᶜ.card = Sᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  -- Bijection between {π | A.image π = S} and (A ≃ S) × (Aᶜ ≃ Sᶜ)
  let eA : {x // x ∈ A} ≃ {y // y ∈ S} := Fintype.equivOfCardEq (by simp [hcard])
  let eAc : {x // x ∉ A} ≃ {y // y ∉ S} := Fintype.equivOfCardEq (by
    simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard])
  have hbij : (Finset.univ.filter (fun π : Equiv.Perm (Fin M) => A.image π = S)).card =
      Fintype.card (Equiv.Perm {x // x ∈ A} × Equiv.Perm {x // x ∉ A}) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun (p : Equiv.Perm {x // x ∈ A} × Equiv.Perm {x // x ∉ A}) _ =>
        (Equiv.sumCompl (· ∈ A)).symm.trans
          ((Equiv.sumCongr (p.1.trans eA) (p.2.trans eAc)).trans (Equiv.sumCompl (· ∈ S))))
      ?_ ?_ ?_ |> Eq.symm
    · intro p _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext y
      simp only [Finset.mem_image, Equiv.trans_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h1 : (Equiv.sumCompl (· ∈ A)).symm x = Sum.inl ⟨x, hx⟩ := by
          simp [Equiv.sumCompl, hx]
        rw [h1]
        simp [Equiv.sumCompl]
      · intro hy
        let x' := p.1.symm (eA.symm ⟨y, hy⟩)
        refine ⟨x'.val, x'.prop, ?_⟩
        have h1 : (Equiv.sumCompl (· ∈ A)).symm x'.val = Sum.inl x' := by
          simp [Equiv.sumCompl, x'.prop]
        rw [h1]
        simp [x', Equiv.sumCompl]
    · intro p₁ _ p₂ _ heq
      refine Prod.ext (Equiv.ext fun ⟨x, hx⟩ => ?_) (Equiv.ext fun ⟨x, hx⟩ => ?_)
      · have h := Equiv.congr_fun heq x
        have h1 : (Equiv.sumCompl (· ∈ A)).symm x = Sum.inl ⟨x, hx⟩ := by
          simp [Equiv.sumCompl, hx]
        simp only [Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inl] at h
        have h2 : eA (p₁.1 ⟨x, hx⟩) = eA (p₂.1 ⟨x, hx⟩) := Subtype.ext (by simpa [Equiv.sumCompl] using h)
        exact eA.injective h2
      · have h := Equiv.congr_fun heq x
        have h1 : (Equiv.sumCompl (· ∈ A)).symm x = Sum.inr ⟨x, hx⟩ := by
          simp [Equiv.sumCompl, hx]
        simp only [Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inr] at h
        have h2 : eAc (p₁.2 ⟨x, hx⟩) = eAc (p₂.2 ⟨x, hx⟩) := Subtype.ext (by simpa [Equiv.sumCompl] using h)
        exact eAc.injective h2
    · intro π hπ
      have hπS : A.image π = S := (Finset.mem_filter.mp hπ).2
      have hmem : ∀ x, π x ∈ S ↔ x ∈ A := fun x => by
        rw [← hπS, Finset.mem_image]
        exact ⟨fun ⟨x', hx', heq⟩ => π.injective heq ▸ hx', fun hx => ⟨x, hx, rfl⟩⟩
      let g₁ : {x // x ∈ A} ≃ {y // y ∈ S} :=
        { toFun := fun x => ⟨π x.val, (hmem x.val).mpr x.prop⟩
          invFun := fun y => ⟨π.symm y.val, (hmem _).mp (by simp [y.prop])⟩
          left_inv := fun x => Subtype.ext (π.symm_apply_apply x.val)
          right_inv := fun y => Subtype.ext (π.apply_symm_apply y.val) }
      let g₂ : {x // x ∉ A} ≃ {y // y ∉ S} :=
        { toFun := fun x => ⟨π x.val, fun h => x.prop ((hmem x.val).mp h)⟩
          invFun := fun y => ⟨π.symm y.val, fun h => y.prop (by simpa using (hmem (π.symm y.val)).mpr h)⟩
          left_inv := fun x => Subtype.ext (π.symm_apply_apply x.val)
          right_inv := fun y => Subtype.ext (π.apply_symm_apply y.val) }
      refine ⟨(g₁.trans eA.symm, g₂.trans eAc.symm), Finset.mem_univ _, ?_⟩
      ext x
      by_cases hx : x ∈ A
      · simp [Equiv.sumCompl, hx, g₁]
      · simp [Equiv.sumCompl, hx, g₂]
  rw [hbij, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

private lemma card_perm_with_inter {M : ℕ} (A_L A_R : Finset (Fin M)) {m₁₁ : ℕ}
    (hm : m₁₁ ≤ A_L.card) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin M) =>
      (A_L.filter (fun x => π x ∈ A_R)).card = m₁₁)).card =
      A_R.card.choose m₁₁ * (M - A_R.card).choose (A_L.card - m₁₁) *
        A_L.card.factorial * (M - A_L.card).factorial := by
  let Targets := Finset.univ.filter (fun S : Finset (Fin M) =>
    S.card = A_L.card ∧ (S ∩ A_R).card = m₁₁)
  have hLHS : (Finset.univ.filter (fun π : Equiv.Perm (Fin M) =>
        (A_L.filter (fun x => π x ∈ A_R)).card = m₁₁)).card =
      ∑ S ∈ Targets, (Finset.univ.filter (fun π : Equiv.Perm (Fin M) => A_L.image π = S)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext π
      simp only [Targets, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        refine ⟨A_L.image π, ⟨Finset.card_image_of_injective A_L π.injective, ?_⟩, rfl⟩
        have hEq : A_L.image π ∩ A_R = (A_L.filter (fun x => π x ∈ A_R)).image π := by
          ext y; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
          · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hy⟩
        rw [hEq, Finset.card_image_of_injective _ π.injective, h]
      · rintro ⟨S, ⟨_, hS⟩, rfl⟩
        have hEq : A_L.image π ∩ A_R = (A_L.filter (fun x => π x ∈ A_R)).image π := by
          ext y; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
          · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hy⟩
        rw [hEq, Finset.card_image_of_injective _ π.injective] at hS
        exact hS
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro π h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hLHS]
  have hsum : ∑ S ∈ Targets, (Finset.univ.filter (fun π : Equiv.Perm (Fin M) => A_L.image π = S)).card =
      Targets.card * (A_L.card.factorial * (M - A_L.card).factorial) := by
    calc ∑ S ∈ Targets, (Finset.univ.filter (fun π : Equiv.Perm (Fin M) => A_L.image π = S)).card
        = ∑ _S ∈ Targets, (A_L.card.factorial * (M - A_L.card).factorial) :=
          Finset.sum_congr rfl fun S hS => card_perm_image_eq A_L S (Finset.mem_filter.mp hS).2.1.symm
      _ = Targets.card * (A_L.card.factorial * (M - A_L.card).factorial) := by simp
  rw [hsum]
  -- Count Targets: bijection with powersetCard m₁₁ A_R × powersetCard (A_L.card - m₁₁) A_Rᶜ
  have hT : Targets.card = A_R.card.choose m₁₁ * (M - A_R.card).choose (A_L.card - m₁₁) := by
      have h1 : (A_R.powersetCard m₁₁ ×ˢ A_Rᶜ.powersetCard (A_L.card - m₁₁)).card =
          A_R.card.choose m₁₁ * (M - A_R.card).choose (A_L.card - m₁₁) := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_compl, Fintype.card_fin]
      rw [← h1]
      refine Finset.card_bij (fun (p : Finset (Fin M) × Finset (Fin M)) _ => p.1 ∪ p.2) ?_ ?_ ?_ |> Eq.symm
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        obtain ⟨h1sub, h1card⟩ := Finset.mem_powersetCard.mp hp1
        obtain ⟨h2sub, h2card⟩ := Finset.mem_powersetCard.mp hp2
        have hdisj : Disjoint p.1 p.2 :=
          Disjoint.mono h1sub h2sub disjoint_compl_right
        have hinter : (p.1 ∪ p.2) ∩ A_R = p.1 := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hyR⟩
            · exact h1
            · exact False.elim ((Finset.mem_compl.mp (h2sub h2)) hyR)
          · intro h1; exact ⟨Or.inl h1, h1sub h1⟩
        simp only [Targets, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, by rw [hinter, h1card]⟩
        rw [Finset.card_union_of_disjoint hdisj, h1card, h2card]
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨hp11, hp12⟩ := Finset.mem_product.mp hp₁
        obtain ⟨hp21, hp22⟩ := Finset.mem_product.mp hp₂
        have h11 : (p₁.1 ∪ p₁.2) ∩ A_R = p₁.1 := by
          ext y; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hy⟩ => h.elim id (fun h2 => False.elim ((Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hp12).1 h2)) hy)),
            fun h => ⟨Or.inl h, (Finset.mem_powersetCard.mp hp11).1 h⟩⟩
        have h21 : (p₂.1 ∪ p₂.2) ∩ A_R = p₂.1 := by
          ext y; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hy⟩ => h.elim id (fun h2 => False.elim ((Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hp22).1 h2)) hy)),
            fun h => ⟨Or.inl h, (Finset.mem_powersetCard.mp hp21).1 h⟩⟩
        have h12 : (p₁.1 ∪ p₁.2) \ A_R = p₁.2 := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hy⟩ => h.elim (fun h1 => False.elim (hy ((Finset.mem_powersetCard.mp hp11).1 h1))) id,
            fun h => ⟨Or.inr h, Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hp12).1 h)⟩⟩
        have h22 : (p₂.1 ∪ p₂.2) \ A_R = p₂.2 := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hy⟩ => h.elim (fun h1 => False.elim (hy ((Finset.mem_powersetCard.mp hp21).1 h1))) id,
            fun h => ⟨Or.inr h, Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hp22).1 h)⟩⟩
        exact Prod.ext (by rw [← h11, heq, h21]) (by rw [← h12, heq, h22])
      · intro S hS
        obtain ⟨hScard, hSinter⟩ := (Finset.mem_filter.mp hS).2
        refine ⟨(S ∩ A_R, S \ A_R), ?_, by rw [Finset.union_comm, Finset.sdiff_union_inter]⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hSinter⟩,
          Finset.mem_powersetCard.mpr ⟨fun y hy => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hy).2, ?_⟩⟩
        have h := Finset.card_sdiff_add_card_inter S A_R
        change (S \ A_R).card = A_L.card - m₁₁
        omega
  rw [hT]; ring

private lemma permCut_add_two_mul_inter {M : ℕ} (π : Equiv.Perm (Fin M)) (A_L A_R : Finset (Fin M)) :
    permCut π A_L A_R + 2 * (A_L.filter (fun x => π x ∈ A_R)).card = A_L.card + A_R.card := by
  unfold permCut
  have h1 : (A_L.filter (fun x => π x ∉ A_R)).card + (A_L.filter (fun x => π x ∈ A_R)).card = A_L.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (fun x => π x ∈ A_R)
  have h2 : (A_Lᶜ.filter (fun x => π x ∈ A_R)).card + (A_L.filter (fun x => π x ∈ A_R)).card = A_R.card := by
    have hunion : (A_Lᶜ.filter (fun x => π x ∈ A_R)) ∪ (A_L.filter (fun x => π x ∈ A_R)) =
        A_R.image π.symm := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_image]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩)
        · exact ⟨π x, h, π.symm_apply_apply x⟩
        · exact ⟨π x, h, π.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        by_cases hx : π.symm y ∈ A_L
        · exact Or.inr ⟨hx, by simpa using hy⟩
        · exact Or.inl ⟨hx, by simpa using hy⟩
    have hdisj : Disjoint (A_Lᶜ.filter (fun x => π x ∈ A_R)) (A_L.filter (fun x => π x ∈ A_R)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp h1).1) (Finset.mem_filter.mp h2).1
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_image_of_injective A_R π.symm.injective]
  omega

/-! ### Section 5: Elementary binomial entropy bounds & rate function analysis -/

private noncomputable def xlogx (u : ℝ) : ℝ := u * Real.log u

private lemma xlogx_zero : xlogx 0 = 0 := by simp [xlogx]

private lemma xlogx_mul_nat (M : ℕ) (u : ℝ) (hM : 0 < M) :
    xlogx ((M : ℝ) * u) = (M : ℝ) * u * Real.log M + (M : ℝ) * xlogx u := by
  by_cases hu : u = 0
  · subst hu; simp [xlogx]
  · unfold xlogx
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    rw [Real.log_mul hM' hu]
    ring

private lemma choose_le_exp_xlogx (N j : ℕ) (hj : j ≤ N) :
    (N.choose j : ℝ) ≤ Real.exp (xlogx N - xlogx j - xlogx ((N - j : ℕ) : ℝ)) := by
  by_cases hj0 : j = 0
  · subst hj0; simp [xlogx]
  by_cases hjN : j = N
  · subst hjN; simp [xlogx]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hNjpos : (0 : ℝ) < (N - j : ℕ) := Nat.cast_pos.mpr (by omega)
  let p : ℝ := (j : ℝ) / N
  have hp_pos : 0 < p := div_pos hjpos hNpos
  have h1p : 1 - p = ((N - j : ℕ) : ℝ) / N := by
    rw [Nat.cast_sub hj]; simp only [p]; field_simp [hNpos.ne']
  have h1p_pos : 0 < 1 - p := by rw [h1p]; exact div_pos hNjpos hNpos
  have hbinom : (N.choose j : ℝ) * (p ^ j * (1 - p) ^ (N - j)) ≤ 1 := by
    have hsum : ∑ r ∈ Finset.range (N + 1), (N.choose r : ℝ) * (p ^ r * (1 - p) ^ (N - r)) = 1 := by
      have h := add_pow p (1 - p) N
      rw [add_sub_cancel, one_pow] at h
      conv_rhs => rw [h]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    conv_rhs => rw [← hsum]
    refine Finset.single_le_sum (f := fun r => (N.choose r : ℝ) * (p ^ r * (1 - p) ^ (N - r)))
      (fun r _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hpow : p ^ j * (1 - p) ^ (N - j) = Real.exp (-(xlogx N - xlogx j - xlogx ((N - j : ℕ) : ℝ))) := by
    rw [← Real.exp_log (mul_pos (pow_pos hp_pos j) (pow_pos h1p_pos (N - j)))]
    congr 1
    rw [Real.log_mul (pow_pos hp_pos j).ne' (pow_pos h1p_pos (N - j)).ne',
      Real.log_pow, Real.log_pow, h1p, Real.log_div hjpos.ne' hNpos.ne',
      Real.log_div hNjpos.ne' hNpos.ne']
    have hcast : ((N - j : ℕ) : ℝ) = (N : ℝ) - j := Nat.cast_sub hj
    unfold xlogx
    rw [hcast]
    ring
  rw [hpow] at hbinom
  have hpos := Real.exp_pos (xlogx N - xlogx j - xlogx ((N - j : ℕ) : ℝ))
  calc (N.choose j : ℝ)
      = ((N.choose j : ℝ) * Real.exp (-(xlogx N - xlogx j - xlogx ((N - j : ℕ) : ℝ)))) *
          Real.exp (xlogx N - xlogx j - xlogx ((N - j : ℕ) : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (xlogx N - xlogx j - xlogx ((N - j : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hbinom hpos.le
    _ = Real.exp (xlogx N - xlogx j - xlogx ((N - j : ℕ) : ℝ)) := one_mul _

private lemma exp_xlogx_le_mul_choose (N j : ℕ) (hj : j ≤ N) :
    Real.exp (xlogx N - xlogx j - xlogx ((N - j : ℕ) : ℝ)) ≤ (N + 1 : ℝ) * (N.choose j : ℝ) := by
  by_cases hj0 : j = 0
  · subst hj0; simp [xlogx]
  by_cases hjN : j = N
  · subst hjN; simp [xlogx]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hNjpos : (0 : ℝ) < (N - j : ℕ) := Nat.cast_pos.mpr (by omega)
  let p : ℝ := (j : ℝ) / N
  have hp_pos : 0 < p := div_pos hjpos hNpos
  have h1p : 1 - p = ((N - j : ℕ) : ℝ) / N := by
    rw [Nat.cast_sub hj]; simp only [p]; field_simp [hNpos.ne']
  have h1p_pos : 0 < 1 - p := by rw [h1p]; exact div_pos hNjpos hNpos
  let T : ℕ → ℝ := fun r => (N.choose r : ℝ) * p ^ r * (1 - p) ^ (N - r)
  have hstep_up : ∀ r, r < j → T r ≤ T (r + 1) := by
    intro r hr
    have hrec : ((r + 1 : ℕ) : ℝ) * (N.choose (r + 1) : ℝ) = ((N - r : ℕ) : ℝ) * (N.choose r : ℝ) := by
      have h := Nat.choose_succ_right_eq N r
      have h' : (r + 1) * N.choose (r + 1) = (N - r) * N.choose r := by linarith
      exact_mod_cast h'
    have hNr : N - r = (N - (r + 1)) + 1 := by omega
    have hr1pos : (0 : ℝ) < (r + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos r)
    have h1 : ((r + 1 : ℕ) : ℝ) * (1 - p) * T (r + 1) =
        ((N - r : ℕ) : ℝ) * p * T r := by
      simp only [T]
      have hpow1p : (1 - p) ^ (N - r) = (1 - p) ^ (N - (r + 1)) * (1 - p) := by
        rw [hNr, pow_succ]
      rw [hpow1p, pow_succ p r]
      calc ((r + 1 : ℕ) : ℝ) * (1 - p) *
            ((N.choose (r + 1) : ℝ) * (p ^ r * p) * (1 - p) ^ (N - (r + 1)))
          = (((r + 1 : ℕ) : ℝ) * (N.choose (r + 1) : ℝ)) *
              (p ^ r * p * ((1 - p) ^ (N - (r + 1)) * (1 - p))) := by ring
        _ = (((N - r : ℕ) : ℝ) * (N.choose r : ℝ)) *
              (p ^ r * p * ((1 - p) ^ (N - (r + 1)) * (1 - p))) := by rw [hrec]
        _ = ((N - r : ℕ) : ℝ) * p *
              ((N.choose r : ℝ) * p ^ r * ((1 - p) ^ (N - (r + 1)) * (1 - p))) := by ring
    have hineq : ((r + 1 : ℕ) : ℝ) * (1 - p) ≤ ((N - r : ℕ) : ℝ) * p := by
      rw [h1p]
      have hcast1 : ((N - r : ℕ) : ℝ) = (N : ℝ) - r := Nat.cast_sub (by omega)
      have hcast2 : ((N - j : ℕ) : ℝ) = (N : ℝ) - j := Nat.cast_sub hj
      have hcast3 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := Nat.cast_succ r
      have hrj : (r : ℝ) + 1 ≤ j := by exact_mod_cast hr
      rw [hcast1, hcast2, hcast3]
      simp only [p]
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hNpos]
      nlinarith
    have hTnonneg : 0 ≤ T r := by simp only [T]; positivity
    have h2 : ((r + 1 : ℕ) : ℝ) * (1 - p) * T r ≤ ((r + 1 : ℕ) : ℝ) * (1 - p) * T (r + 1) := by
      rw [h1]; exact mul_le_mul_of_nonneg_right hineq hTnonneg
    exact le_of_mul_le_mul_left h2 (mul_pos hr1pos h1p_pos)
  have hstep_down : ∀ r, j ≤ r → r < N → T (r + 1) ≤ T r := by
    intro r hjr hrN
    have hrec : ((r + 1 : ℕ) : ℝ) * (N.choose (r + 1) : ℝ) = ((N - r : ℕ) : ℝ) * (N.choose r : ℝ) := by
      have h := Nat.choose_succ_right_eq N r
      have h' : (r + 1) * N.choose (r + 1) = (N - r) * N.choose r := by linarith
      exact_mod_cast h'
    have hNr : N - r = (N - (r + 1)) + 1 := by omega
    have hr1pos : (0 : ℝ) < (r + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos r)
    have h1 : ((r + 1 : ℕ) : ℝ) * (1 - p) * T (r + 1) =
        ((N - r : ℕ) : ℝ) * p * T r := by
      simp only [T]
      have hpow1p : (1 - p) ^ (N - r) = (1 - p) ^ (N - (r + 1)) * (1 - p) := by
        rw [hNr, pow_succ]
      rw [hpow1p, pow_succ p r]
      calc ((r + 1 : ℕ) : ℝ) * (1 - p) *
            ((N.choose (r + 1) : ℝ) * (p ^ r * p) * (1 - p) ^ (N - (r + 1)))
          = (((r + 1 : ℕ) : ℝ) * (N.choose (r + 1) : ℝ)) *
              (p ^ r * p * ((1 - p) ^ (N - (r + 1)) * (1 - p))) := by ring
        _ = (((N - r : ℕ) : ℝ) * (N.choose r : ℝ)) *
              (p ^ r * p * ((1 - p) ^ (N - (r + 1)) * (1 - p))) := by rw [hrec]
        _ = ((N - r : ℕ) : ℝ) * p *
              ((N.choose r : ℝ) * p ^ r * ((1 - p) ^ (N - (r + 1)) * (1 - p))) := by ring
    have hineq : ((N - r : ℕ) : ℝ) * p ≤ ((r + 1 : ℕ) : ℝ) * (1 - p) := by
      rw [h1p]
      have hcast1 : ((N - r : ℕ) : ℝ) = (N : ℝ) - r := Nat.cast_sub (by omega)
      have hcast2 : ((N - j : ℕ) : ℝ) = (N : ℝ) - j := Nat.cast_sub hj
      have hcast3 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := Nat.cast_succ r
      have hjr' : (j : ℝ) ≤ r := Nat.cast_le.mpr hjr
      rw [hcast1, hcast2, hcast3]
      simp only [p]
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hNpos]
      nlinarith
    have hTnonneg : 0 ≤ T r := by simp only [T]; positivity
    have h2 : ((r + 1 : ℕ) : ℝ) * (1 - p) * T (r + 1) ≤ ((r + 1 : ℕ) : ℝ) * (1 - p) * T r := by
      rw [h1]; exact mul_le_mul_of_nonneg_right hineq hTnonneg
    exact le_of_mul_le_mul_left h2 (mul_pos hr1pos h1p_pos)
  have hmax : ∀ r ≤ N, T r ≤ T j := by
    intro r hrN
    by_cases hrj : r ≤ j
    · have hup : ∀ d, r + d ≤ j → T r ≤ T (r + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle
          exact (ih (by omega)).trans (hstep_up (r + d) (by omega))
      simpa [Nat.add_sub_of_le hrj] using hup (j - r) (by omega)
    · have hdn : ∀ d, j + d ≤ N → T (j + d) ≤ T j := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle
          exact (hstep_down (j + d) (by omega) (by omega)).trans (ih (by omega))
      simpa [Nat.add_sub_of_le (show j ≤ r by omega)] using hdn (r - j) (by omega)
  have hsum : ∑ r ∈ Finset.range (N + 1), T r = 1 := by
    have h := add_pow p (1 - p) N
    rw [add_sub_cancel, one_pow] at h
    rw [h]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [T]; ring
  have h1le : 1 ≤ (N + 1 : ℝ) * T j := by
    calc (1 : ℝ) = ∑ r ∈ Finset.range (N + 1), T r := hsum.symm
      _ ≤ ∑ _r ∈ Finset.range (N + 1), T j :=
          Finset.sum_le_sum fun r hr => hmax r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      _ = (N + 1 : ℝ) * T j := by simp
  have hpow : p ^ j * (1 - p) ^ (N - j) = Real.exp (-(xlogx N - xlogx j - xlogx ((N - j : ℕ) : ℝ))) := by
    rw [← Real.exp_log (mul_pos (pow_pos hp_pos j) (pow_pos h1p_pos (N - j)))]
    congr 1
    rw [Real.log_mul (pow_pos hp_pos j).ne' (pow_pos h1p_pos (N - j)).ne',
      Real.log_pow, Real.log_pow, h1p, Real.log_div hjpos.ne' hNpos.ne',
      Real.log_div hNjpos.ne' hNpos.ne']
    have hcast : ((N - j : ℕ) : ℝ) = (N : ℝ) - j := Nat.cast_sub hj
    unfold xlogx
    rw [hcast]
    ring
  have hTj : T j = (N.choose j : ℝ) * Real.exp (-(xlogx N - xlogx j - xlogx ((N - j : ℕ) : ℝ))) := by
    simp only [T, mul_assoc, hpow]
  rw [hTj] at h1le
  have hpos := Real.exp_pos (xlogx N - xlogx j - xlogx ((N - j : ℕ) : ℝ))
  calc Real.exp (xlogx N - xlogx j - xlogx ((N - j : ℕ) : ℝ))
      = 1 * Real.exp (xlogx N - xlogx j - xlogx ((N - j : ℕ) : ℝ)) := (one_mul _).symm
    _ ≤ ((N + 1 : ℝ) * ((N.choose j : ℝ) * Real.exp (-(xlogx N - xlogx j - xlogx ((N - j : ℕ) : ℝ))))) *
          Real.exp (xlogx N - xlogx j - xlogx ((N - j : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right h1le hpos.le
    _ = (N + 1 : ℝ) * (N.choose j : ℝ) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private noncomputable def H (u : ℝ) : ℝ := -xlogx u - xlogx (1 - u)

private noncomputable def phi (p q s : ℝ) : ℝ :=
  -H p - H q - xlogx ((p + q - s) / 2) - xlogx (1 - (p + q + s) / 2) -
    xlogx ((p - q + s) / 2) - xlogx ((q - p + s) / 2)

private noncomputable def rateF (p q s : ℝ) : ℝ :=
  H p + H q + 3 * phi p q s

private lemma neg_xlogx_concave_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    -xlogx a + (-xlogx b) + (-xlogx c) ≤ 3 * (-xlogx ((a + b + c) / 3)) := by
  have hconv := Real.convexOn_mul_log
  have h1 := hconv.2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h2 := hconv.2 (Set.mem_Ici.mpr (by linarith : 0 ≤ (a + b) / 2)) (Set.mem_Ici.mpr hc)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  simp only [smul_eq_mul] at h1 h2
  have hcomb : (2 : ℝ) / 3 * ((a + b) / 2) + (1 : ℝ) / 3 * c = (a + b + c) / 3 := by ring
  have hcomb1 : (1 : ℝ) / 2 * a + (1 : ℝ) / 2 * b = (a + b) / 2 := by ring
  rw [hcomb1] at h1
  rw [hcomb] at h2
  unfold xlogx
  linarith

private lemma phi_sum_le_three_phi_avg {p q s₁ s₂ s₃ : ℝ}
    (h1 : 0 ≤ p + q - s₁ ∧ 0 ≤ 1 - (p + q + s₁) / 2 ∧ 0 ≤ p - q + s₁ ∧ 0 ≤ q - p + s₁)
    (h2 : 0 ≤ p + q - s₂ ∧ 0 ≤ 1 - (p + q + s₂) / 2 ∧ 0 ≤ p - q + s₂ ∧ 0 ≤ q - p + s₂)
    (h3 : 0 ≤ p + q - s₃ ∧ 0 ≤ 1 - (p + q + s₃) / 2 ∧ 0 ≤ p - q + s₃ ∧ 0 ≤ q - p + s₃) :
    phi p q s₁ + phi p q s₂ + phi p q s₃ ≤ 3 * phi p q ((s₁ + s₂ + s₃) / 3) := by
  have c1 := neg_xlogx_concave_three (a := (p + q - s₁) / 2) (b := (p + q - s₂) / 2)
    (c := (p + q - s₃) / 2) (by linarith) (by linarith) (by linarith)
  have c2 := neg_xlogx_concave_three (a := 1 - (p + q + s₁) / 2) (b := 1 - (p + q + s₂) / 2)
    (c := 1 - (p + q + s₃) / 2) h1.2.1 h2.2.1 h3.2.1
  have c3 := neg_xlogx_concave_three (a := (p - q + s₁) / 2) (b := (p - q + s₂) / 2)
    (c := (p - q + s₃) / 2) (by linarith) (by linarith) (by linarith)
  have c4 := neg_xlogx_concave_three (a := (q - p + s₁) / 2) (b := (q - p + s₂) / 2)
    (c := (q - p + s₃) / 2) (by linarith) (by linarith) (by linarith)
  have e1 : ((p + q - s₁) / 2 + (p + q - s₂) / 2 + (p + q - s₃) / 2) / 3 =
      (p + q - (s₁ + s₂ + s₃) / 3) / 2 := by ring
  have e2 : (1 - (p + q + s₁) / 2 + (1 - (p + q + s₂) / 2) + (1 - (p + q + s₃) / 2)) / 3 =
      1 - (p + q + (s₁ + s₂ + s₃) / 3) / 2 := by ring
  have e3 : ((p - q + s₁) / 2 + (p - q + s₂) / 2 + (p - q + s₃) / 2) / 3 =
      (p - q + (s₁ + s₂ + s₃) / 3) / 2 := by ring
  have e4 : ((q - p + s₁) / 2 + (q - p + s₂) / 2 + (q - p + s₃) / 2) / 3 =
      (q - p + (s₁ + s₂ + s₃) / 3) / 2 := by ring
  rw [e1] at c1; rw [e2] at c2; rw [e3] at c3; rw [e4] at c4
  unfold phi
  linarith

private lemma hasDerivAt_xlogx {u : ℝ} (hu : 0 < u) :
    HasDerivAt xlogx (Real.log u + 1) u := by
  have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log u + u * u⁻¹) u :=
    (hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')
  rw [one_mul, mul_inv_cancel₀ hu.ne'] at h1
  exact h1

private lemma hasDerivAt_H {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt H (Real.log ((1 - u) / u)) u := by
  have h1 := hasDerivAt_xlogx hu0
  have h2 : HasDerivAt (fun x => xlogx (1 - x)) ((Real.log (1 - u) + 1) * (-1)) u :=
    (hasDerivAt_xlogx (by linarith : 0 < 1 - u)).comp u
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u) |>.congr_deriv (by ring))
  have h3 := h1.neg.sub h2
  refine h3.congr_deriv ?_
  rw [Real.log_div (by linarith) hu0.ne']
  ring

private lemma continuous_xlogx : Continuous xlogx := Real.continuous_mul_log

private lemma rateF_le_symm {a d s : ℝ} (ha1 : (5 : ℝ) / 12 ≤ a) (ha2 : a ≤ 1 / 2)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 18) (hd : |d| ≤ s / 2) :
    rateF (a + d) (a - d) s ≤ rateF a a s := by
  by_cases hs_zero : s = 0
  · have hd0 : d = 0 := abs_nonpos_iff.mp (by linarith)
    subst hd0; simp
  have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
  -- By symmetry in d, reduce to 0 ≤ d ≤ s / 2
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → t ≤ s / 2 → rateF (a + t) (a - t) s ≤ rateF a a s by
    by_cases hsign : 0 ≤ d
    · exact hnonneg d hsign (by rwa [abs_of_nonneg hsign] at hd)
    · have hsym : rateF (a + d) (a - d) s = rateF (a + (-d)) (a - (-d)) s := by
        unfold rateF phi
        have e1 : a + d + (a - d) = a + -d + (a - -d) := by ring
        have e2 : a + d - (a - d) + s = a - -d - (a + -d) + s := by ring
        have e3 : a - d - (a + d) + s = a + -d - (a - -d) + s := by ring
        have e4 : a + (-d) = a - d := by ring
        have e5 : a - (-d) = a + d := by ring
        rw [e1, e2, e3, e4, e5]; ring
      rw [hsym]
      exact hnonneg (-d) (by linarith) (by rwa [abs_of_neg (not_le.mp hsign)] at hd)
  intro t ht0 ht1
  let f : ℝ → ℝ := fun x => rateF (a + x) (a - x) s
  have hcont : ContinuousOn f (Set.Icc 0 (s / 2)) := by
    have hcont_all : Continuous f := by
      unfold f rateF phi H xlogx
      exact (((Real.continuous_mul_log.comp (continuous_const.add continuous_id)).neg.sub
        (Real.continuous_mul_log.comp (continuous_const.sub (continuous_const.add continuous_id)))).add
        ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg.sub
        (Real.continuous_mul_log.comp (continuous_const.sub (continuous_const.sub continuous_id))))).add
        (continuous_const.mul ((((Real.continuous_mul_log.comp (continuous_const.add continuous_id)).neg.sub
          (Real.continuous_mul_log.comp (continuous_const.sub (continuous_const.add continuous_id)))).neg.sub
          ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).neg.sub
          (Real.continuous_mul_log.comp (continuous_const.sub (continuous_const.sub continuous_id))))).sub
          (Real.continuous_mul_log.comp ((((continuous_const.add continuous_id).add (continuous_const.sub continuous_id)).sub continuous_const).div_const 2))
          |>.sub (Real.continuous_mul_log.comp (continuous_const.sub ((((continuous_const.add continuous_id).add (continuous_const.sub continuous_id)).add continuous_const).div_const 2)))
          |>.sub (Real.continuous_mul_log.comp ((((continuous_const.add continuous_id).sub (continuous_const.sub continuous_id)).add continuous_const).div_const 2))
          |>.sub (Real.continuous_mul_log.comp ((((continuous_const.sub continuous_id).sub (continuous_const.add continuous_id)).add continuous_const).div_const 2))))
    exact hcont_all.continuousOn
  have hderiv : ∀ x ∈ Set.Ioo 0 (s / 2), HasDerivAt f
      (2 * Real.log (((a + x) * (1 - a + x)) / ((1 - a - x) * (a - x))) -
        3 * Real.log ((s / 2 + x) / (s / 2 - x))) x := by
    intro x ⟨hx0, hx1⟩
    have hp0 : 0 < a + x := by linarith
    have hp1 : a + x < 1 := by linarith
    have hq0 : 0 < a - x := by linarith
    have hq1 : a - x < 1 := by linarith
    have hsp : 0 < s / 2 + x := by linarith
    have hsm : 0 < s / 2 - x := by linarith
    have hH1 : HasDerivAt (fun y => H (a + y)) (Real.log ((1 - (a + x)) / (a + x))) x := by
      have h := (hasDerivAt_H hp0 hp1).comp x ((hasDerivAt_const x a).add (hasDerivAt_id x))
      exact h.congr_deriv (by ring)
    have hH2 : HasDerivAt (fun y => H (a - y)) (-Real.log ((1 - (a - x)) / (a - x))) x := by
      have h := (hasDerivAt_H hq0 hq1).comp x ((hasDerivAt_const x a).sub (hasDerivAt_id x))
      exact h.congr_deriv (by ring)
    have hX1 : HasDerivAt (fun y => xlogx (s / 2 + y)) (Real.log (s / 2 + x) + 1) x := by
      have h := (hasDerivAt_xlogx hsp).comp x ((hasDerivAt_const x (s / 2)).add (hasDerivAt_id x))
      exact h.congr_deriv (by ring)
    have hX2 : HasDerivAt (fun y => xlogx (s / 2 - y)) (-(Real.log (s / 2 - x) + 1)) x := by
      have h := (hasDerivAt_xlogx hsm).comp x ((hasDerivAt_const x (s / 2)).sub (hasDerivAt_id x))
      exact h.congr_deriv (by ring)
    have hf_eq : f = fun y => -2 * H (a + y) - 2 * H (a - y) -
        3 * xlogx (a - s / 2) - 3 * xlogx (1 - a - s / 2) -
        3 * xlogx (s / 2 + y) - 3 * xlogx (s / 2 - y) := by
      ext y; unfold f rateF phi
      have e1 : (a + y + (a - y) - s) / 2 = a - s / 2 := by ring
      have e2 : 1 - (a + y + (a - y) + s) / 2 = 1 - a - s / 2 := by ring
      have e3 : (a + y - (a - y) + s) / 2 = s / 2 + y := by ring
      have e4 : (a - y - (a + y) + s) / 2 = s / 2 - y := by ring
      rw [e1, e2, e3, e4]; ring
    rw [hf_eq]
    have hcomb := (((((hH1.const_mul (-2)).sub (hH2.const_mul 2)).sub
      (hasDerivAt_const x (3 * xlogx (a - s / 2)))).sub
      (hasDerivAt_const x (3 * xlogx (1 - a - s / 2)))).sub
      (hX1.const_mul 3)).sub (hX2.const_mul 3)
    refine hcomb.congr_deriv ?_
    have hlog1 : Real.log ((1 - (a + x)) / (a + x)) = Real.log (1 - a - x) - Real.log (a + x) := by
      have : 1 - (a + x) = 1 - a - x := by ring
      rw [this, Real.log_div (by linarith) hp0.ne']
    have hlog2 : Real.log ((1 - (a - x)) / (a - x)) = Real.log (1 - a + x) - Real.log (a - x) := by
      have : 1 - (a - x) = 1 - a + x := by ring
      rw [this, Real.log_div (by linarith) hq0.ne']
    have hlog3 : Real.log (((a + x) * (1 - a + x)) / ((1 - a - x) * (a - x))) =
        Real.log (a + x) + Real.log (1 - a + x) - Real.log (1 - a - x) - Real.log (a - x) := by
      have h1ax : 0 < 1 - a + x := by linarith
      have h1amx : 0 < 1 - a - x := by linarith
      rw [Real.log_div (mul_pos hp0 h1ax).ne' (mul_pos h1amx hq0).ne',
        Real.log_mul hp0.ne' h1ax.ne', Real.log_mul h1amx.ne' hq0.ne']
      ring
    have hlog4 : Real.log ((s / 2 + x) / (s / 2 - x)) = Real.log (s / 2 + x) - Real.log (s / 2 - x) :=
      Real.log_div hsp.ne' hsm.ne'
    rw [hlog1, hlog2, hlog3, hlog4]
    ring
  have hderiv_nonpos : ∀ x ∈ Set.Ioo 0 (s / 2), deriv f x ≤ 0 := by
    intro x hx
    rw [(hderiv x hx).deriv]
    rcases hx with ⟨hx0, hx1⟩
    have hpos1 : 0 < (a + x) * (1 - a + x) := by nlinarith
    have hpos2 : 0 < (1 - a - x) * (a - x) := by nlinarith
    have hlog_le : Real.log (((a + x) * (1 - a + x)) / ((1 - a - x) * (a - x))) ≤
        Real.log ((s / 2 + x) / (s / 2 - x)) := by
      refine Real.log_le_log (div_pos hpos1 hpos2) ?_
      rw [div_le_div_iff₀ hpos2 (by linarith)]
      have hdiff : (s / 2 + x) * ((1 - a - x) * (a - x)) - (a + x) * (1 - a + x) * (s / 2 - x) =
          2 * x * (a * (1 - a) + x ^ 2 - s / 2) := by ring
      have hfac : 0 ≤ a * (1 - a) + x ^ 2 - s / 2 := by nlinarith
      nlinarith
    have hlog_nonneg : 0 ≤ Real.log ((s / 2 + x) / (s / 2 - x)) :=
      Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
    linarith
  have hanti : AntitoneOn f (Set.Icc 0 (s / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (s / 2)) hcont
      (fun x hx => (hderiv x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => hderiv_nonpos x (by simpa [interior_Icc] using hx))
  have hres := hanti ⟨le_rfl, by linarith⟩ ⟨ht0, ht1⟩ ht0
  simpa [f] using hres

private lemma rateF_symm_le_s0 {a s : ℝ} (ha1 : (5 : ℝ) / 12 ≤ a) (ha2 : a ≤ 1 / 2)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 18) :
    rateF a a s ≤ rateF a a (1 / 18) := by
  let g : ℝ → ℝ := fun u => rateF a a u
  have hg_eq : g = fun y => -4 * H a - 3 * xlogx (a - y / 2) -
      3 * xlogx (1 - a - y / 2) - 6 * xlogx (y / 2) := by
    ext y; unfold g rateF phi
    have e1 : (a + a - y) / 2 = a - y / 2 := by ring
    have e2 : 1 - (a + a + y) / 2 = 1 - a - y / 2 := by ring
    have e3 : (a - a + y) / 2 = y / 2 := by ring
    rw [e1, e2, e3]; ring
  have hcont : ContinuousOn g (Set.Icc 0 (1 / 18)) := by
    rw [hg_eq]
    have hcont_all : Continuous (fun y : ℝ => -4 * H a - 3 * xlogx (a - y / 2) -
        3 * xlogx (1 - a - y / 2) - 6 * xlogx (y / 2)) :=
      ((continuous_const.sub (continuous_const.mul (continuous_xlogx.comp
        (continuous_const.sub (continuous_id.div_const 2))))).sub
        (continuous_const.mul (continuous_xlogx.comp
        (continuous_const.sub (continuous_id.div_const 2))))).sub
        (continuous_const.mul (continuous_xlogx.comp (continuous_id.div_const 2)))
    exact hcont_all.continuousOn
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 18), HasDerivAt g
      ((3 : ℝ) / 2 * Real.log ((a - u / 2) * (1 - a - u / 2) / ((u / 2) * (u / 2)))) u := by
    intro u ⟨hu0, hu1⟩
    have h1 : 0 < a - u / 2 := by linarith
    have h2 : 0 < 1 - a - u / 2 := by linarith
    have h3 : 0 < u / 2 := by linarith
    rw [hg_eq]
    have d1 : HasDerivAt (fun y => xlogx (a - y / 2)) ((Real.log (a - u / 2) + 1) * (-1 / 2)) u := by
      have h := (hasDerivAt_xlogx h1).comp u ((hasDerivAt_const u a).sub ((hasDerivAt_id u).div_const 2))
      exact h.congr_deriv (by ring)
    have d2 : HasDerivAt (fun y => xlogx (1 - a - y / 2)) ((Real.log (1 - a - u / 2) + 1) * (-1 / 2)) u := by
      have h := (hasDerivAt_xlogx h2).comp u ((hasDerivAt_const u (1 - a)).sub ((hasDerivAt_id u).div_const 2))
      exact h.congr_deriv (by ring)
    have d3 : HasDerivAt (fun y => xlogx (y / 2)) ((Real.log (u / 2) + 1) * (1 / 2)) u := by
      have h := (hasDerivAt_xlogx h3).comp u ((hasDerivAt_id u).div_const 2)
      exact h.congr_deriv (by ring)
    have hcomb := (((hasDerivAt_const u (-4 * H a)).sub (d1.const_mul 3)).sub
      (d2.const_mul 3)).sub (d3.const_mul 6)
    refine hcomb.congr_deriv ?_
    have hlog : Real.log ((a - u / 2) * (1 - a - u / 2) / ((u / 2) * (u / 2))) =
        Real.log (a - u / 2) + Real.log (1 - a - u / 2) - 2 * Real.log (u / 2) := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul h1.ne' h2.ne', Real.log_mul h3.ne' h3.ne']
      ring
    rw [hlog]
    ring
  have hderiv_nonneg : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 18), 0 ≤ deriv g u := by
    intro u hu
    rw [(hderiv u hu).deriv]
    rcases hu with ⟨hu0, hu1⟩
    have hlog : 0 ≤ Real.log ((a - u / 2) * (1 - a - u / 2) / ((u / 2) * (u / 2))) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith))
    linarith
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 18)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 18)) hcont
      (fun u hu => (hderiv u (by simpa [interior_Icc] using hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => hderiv_nonneg u (by simpa [interior_Icc] using hu))
  exact hmono ⟨hs0, hs1⟩ ⟨by norm_num, le_rfl⟩ hs1

private lemma rateF_a_le_a0 {a : ℝ} (ha1 : (5 : ℝ) / 12 ≤ a) (ha2 : a ≤ 1 / 2) :
    rateF a a (1 / 18) ≤ rateF (5 / 12) (5 / 12) (1 / 18) := by
  let h : ℝ → ℝ := fun x => rateF x x (1 / 18)
  have hh_eq : h = fun y => -4 * H y - 3 * xlogx (y - 1 / 36) -
      3 * xlogx (1 - y - 1 / 36) - 6 * xlogx (1 / 36) := by
    ext y; unfold h rateF phi
    have e1 : (y + y - 1 / 18) / 2 = y - 1 / 36 := by ring
    have e2 : 1 - (y + y + 1 / 18) / 2 = 1 - y - 1 / 36 := by ring
    have e3 : (y - y + 1 / 18) / 2 = 1 / 36 := by ring
    rw [e1, e2, e3]; ring
  have hcont : ContinuousOn h (Set.Icc (5 / 12) (1 / 2)) := by
    rw [hh_eq]
    have hcont_H : Continuous H :=
      continuous_xlogx.neg.sub (continuous_xlogx.comp (continuous_const.sub continuous_id))
    have hcont_all : Continuous (fun y : ℝ => -4 * H y - 3 * xlogx (y - 1 / 36) -
        3 * xlogx (1 - y - 1 / 36) - 6 * xlogx (1 / 36)) :=
      (((continuous_const.mul hcont_H).sub
        (continuous_const.mul (continuous_xlogx.comp (continuous_id.sub continuous_const)))).sub
        (continuous_const.mul (continuous_xlogx.comp ((continuous_const.sub continuous_id).sub continuous_const)))).sub
        continuous_const
    exact hcont_all.continuousOn
  have hderiv : ∀ x ∈ Set.Ioo ((5 : ℝ) / 12) (1 / 2), HasDerivAt h
      (Real.log ((x ^ 4 * (1 - x - 1 / 36) ^ 3) / ((1 - x) ^ 4 * (x - 1 / 36) ^ 3))) x := by
    intro x ⟨hx1, hx2⟩
    have hx0 : 0 < x := by linarith
    have hx1' : x < 1 := by linarith
    have h1 : 0 < x - 1 / 36 := by linarith
    have h2 : 0 < 1 - x - 1 / 36 := by linarith
    rw [hh_eq]
    have dH := hasDerivAt_H hx0 hx1'
    have d1 : HasDerivAt (fun y => xlogx (y - 1 / 36)) (Real.log (x - 1 / 36) + 1) x := by
      have d := (hasDerivAt_xlogx h1).comp x ((hasDerivAt_id x).sub (hasDerivAt_const x (1 / 36 : ℝ)))
      exact d.congr_deriv (by ring)
    have d2 : HasDerivAt (fun y => xlogx (1 - y - 1 / 36)) (-(Real.log (1 - x - 1 / 36) + 1)) x := by
      have d := (hasDerivAt_xlogx h2).comp x
        (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).sub (hasDerivAt_const x (1 / 36 : ℝ)))
      exact d.congr_deriv (by ring)
    have hcomb := (((dH.const_mul (-4)).sub (d1.const_mul 3)).sub (d2.const_mul 3)).sub
      (hasDerivAt_const x (6 * xlogx (1 / 36)))
    refine hcomb.congr_deriv ?_
    have hlogH : Real.log ((1 - x) / x) = Real.log (1 - x) - Real.log x :=
      Real.log_div (by linarith) hx0.ne'
    have hlogR : Real.log ((x ^ 4 * (1 - x - 1 / 36) ^ 3) / ((1 - x) ^ 4 * (x - 1 / 36) ^ 3)) =
        4 * Real.log x + 3 * Real.log (1 - x - 1 / 36) - 4 * Real.log (1 - x) - 3 * Real.log (x - 1 / 36) := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hlogH, hlogR]
    ring
  have hderiv_nonpos : ∀ x ∈ Set.Ioo ((5 : ℝ) / 12) (1 / 2), deriv h x ≤ 0 := by
    intro x hx
    rw [(hderiv x hx).deriv]
    rcases hx with ⟨hx1, hx2⟩
    have hx0 : 0 < x := by linarith
    have h1x : 0 < 1 - x := by linarith
    have h1 : 0 < x - 1 / 36 := by linarith
    have h2 : 0 < 1 - x - 1 / 36 := by linarith
    refine Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr ?_)
    let t : ℝ := 1 / 2 - x
    have ht0 : 0 < t := by simp only [t]; linarith
    have ht1 : t < 1 / 12 := by simp only [t]; linarith
    have hx_eq : x = 1 / 2 - t := by simp only [t]; ring
    rw [hx_eq]
    have hdiff : (1 - (1 / 2 - t)) ^ 4 * (1 / 2 - t - 1 / 36) ^ 3 -
        (1 / 2 - t) ^ 4 * (1 - (1 / 2 - t) - 1 / 36) ^ 3 =
        t * (2023 / 93312 - 1715 / 5832 * t ^ 2 + 287 / 216 * t ^ 4 - 2 * t ^ 6) := by ring
    have ht2 : t ^ 2 ≤ (1 / 12 : ℝ) ^ 2 := by nlinarith
    have ht6 : t ^ 6 ≤ (1 / 12 : ℝ) ^ 6 := by
      have ht4 : t ^ 4 ≤ (1 / 12 : ℝ) ^ 4 := by nlinarith [sq_nonneg t]
      nlinarith [sq_nonneg (t ^ 2)]
    have hpos_factor : 0 ≤ 2023 / 93312 - 1715 / 5832 * t ^ 2 + 287 / 216 * t ^ 4 - 2 * t ^ 6 := by
      nlinarith [sq_nonneg (t ^ 2)]
    nlinarith
  have hanti : AntitoneOn h (Set.Icc (5 / 12) (1 / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc (5 / 12) (1 / 2)) hcont
      (fun x hx => (hderiv x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => hderiv_nonpos x (by simpa [interior_Icc] using hx))
  exact hanti ⟨le_rfl, by norm_num⟩ ⟨ha1, ha2⟩ ha1

private lemma exp_twelve_rateF_base_lt :
    Real.exp (12 * rateF (5 / 12) (5 / 12) (1 / 18)) < 2 / 3 := by
  have h1 : 12 * rateF (5 / 12) (5 / 12) (1 / 18) =
      Real.log (((5 / 12 : ℝ) ^ 20 * (7 / 12 : ℝ) ^ 28) /
        ((7 / 18 : ℝ) ^ 14 * (5 / 9 : ℝ) ^ 20 * (1 / 36 : ℝ) ^ 2)) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    unfold rateF phi H xlogx
    have e1 : (1 : ℝ) - 5 / 12 = 7 / 12 := by norm_num
    have e2 : ((5 : ℝ) / 12 + 5 / 12 - 1 / 18) / 2 = 7 / 18 := by norm_num
    have e3 : (1 : ℝ) - (5 / 12 + 5 / 12 + 1 / 18) / 2 = 5 / 9 := by norm_num
    have e4 : ((5 : ℝ) / 12 - 5 / 12 + 1 / 18) / 2 = 1 / 36 := by norm_num
    rw [e1, e2, e3, e4]
    push_cast
    ring
  rw [h1, Real.exp_log (by positivity)]
  norm_num

private lemma exp_rateF_le {p q s : ℝ}
    (ha1 : (5 : ℝ) / 12 ≤ (p + q) / 2) (ha2 : (p + q) / 2 ≤ 1 / 2)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 18) (hd : |p - q| ≤ s) :
    Real.exp (rateF p q s) ≤ ((2 : ℝ) / 3) ^ ((1 : ℝ) / 12) := by
  let a : ℝ := (p + q) / 2
  let d : ℝ := (p - q) / 2
  have hp : p = a + d := by simp only [a, d]; ring
  have hq : q = a - d := by simp only [a, d]; ring
  have hd' : |d| ≤ s / 2 := by
    simp only [d, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hle : rateF p q s ≤ rateF (5 / 12) (5 / 12) (1 / 18) := by
    calc rateF p q s
        = rateF (a + d) (a - d) s := by rw [hp, hq]
      _ ≤ rateF a a s := rateF_le_symm ha1 ha2 hs0 hs1 hd'
      _ ≤ rateF a a (1 / 18) := rateF_symm_le_s0 ha1 ha2 hs0 hs1
      _ ≤ rateF (5 / 12) (5 / 12) (1 / 18) := rateF_a_le_a0 ha1 ha2
  have h12 : Real.exp (rateF (5 / 12) (5 / 12) (1 / 18)) ≤ ((2 : ℝ) / 3) ^ ((1 : ℝ) / 12) := by
    rw [Real.le_rpow_iff_log_le (Real.exp_pos _) (by norm_num), Real.log_exp]
    have hlog := Real.log_lt_log (Real.exp_pos _) exp_twelve_rateF_base_lt
    rw [Real.log_exp] at hlog
    linarith
  exact (Real.exp_le_exp.mpr hle).trans h12

/-! ### Section 6: Union bound, existence of high-pathwidth cubic graphs, and main theorem -/

private lemma card_perm_cut_le_exp {M : ℕ} (hM : 0 < M) (A_L A_R : Finset (Fin M)) (s : ℕ) :
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin M) => permCut π A_L A_R = s)).card : ℝ) ≤
      if _ : A_L.card + A_R.card ≥ s ∧ (A_L.card + A_R.card - s) % 2 = 0 ∧
             (A_L.card + A_R.card - s) / 2 ≤ A_L.card ∧
             (A_L.card + A_R.card - s) / 2 ≤ A_R.card ∧
             A_L.card - (A_L.card + A_R.card - s) / 2 ≤ M - A_R.card then
        (M + 1 : ℝ) * (M.factorial : ℝ) *
          Real.exp ((M : ℝ) * phi ((A_L.card : ℝ) / M) ((A_R.card : ℝ) / M) ((s : ℝ) / M))
      else 0 := by
  split_ifs with h
  · rcases h with ⟨hsum, heven, hmL, hmR, hcomp⟩
    let m₁₁ := (A_L.card + A_R.card - s) / 2
    have h2m : 2 * m₁₁ = A_L.card + A_R.card - s := by omega
    have hfilter_eq : Finset.univ.filter (fun π : Equiv.Perm (Fin M) => permCut π A_L A_R = s) =
        Finset.univ.filter (fun π : Equiv.Perm (Fin M) => (A_L.filter (fun x => π x ∈ A_R)).card = m₁₁) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hp := permCut_add_two_mul_inter π A_L A_R
      omega
    rw [hfilter_eq, card_perm_with_inter A_L A_R hmL]
    have hAL_le : A_L.card ≤ M := (Finset.card_le_univ A_L).trans (by simp)
    have hAR_le : A_R.card ≤ M := (Finset.card_le_univ A_R).trans (by simp)
    have hMfac : (M.choose A_L.card : ℝ) * (A_L.card.factorial : ℝ) * ((M - A_L.card).factorial : ℝ) =
        (M.factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial hAL_le
      exact_mod_cast h
    have hch1 := choose_le_exp_xlogx A_R.card m₁₁ hmR
    have hch2 := choose_le_exp_xlogx (M - A_R.card) (A_L.card - m₁₁) hcomp
    have hch3 := exp_xlogx_le_mul_choose M A_L.card hAL_le
    have hMch_pos : (0 : ℝ) < M.choose A_L.card :=
      Nat.cast_pos.mpr (Nat.choose_pos hAL_le)
    have hprod_eq : (A_R.card.choose m₁₁ * (M - A_R.card).choose (A_L.card - m₁₁) *
        A_L.card.factorial * (M - A_L.card).factorial : ℕ) =
        ((A_R.card.choose m₁₁ : ℝ) * ((M - A_R.card).choose (A_L.card - m₁₁) : ℝ) /
          (M.choose A_L.card : ℝ)) * (M.factorial : ℝ) := by
      push_cast
      rw [← hMfac]
      field_simp [hMch_pos.ne']
    rw [hprod_eq]
    have hdiv_le : (A_R.card.choose m₁₁ : ℝ) * ((M - A_R.card).choose (A_L.card - m₁₁) : ℝ) /
        (M.choose A_L.card : ℝ) ≤
        (M + 1 : ℝ) * Real.exp ((M : ℝ) * phi ((A_L.card : ℝ) / M) ((A_R.card : ℝ) / M) ((s : ℝ) / M)) := by
      have h3' : 1 / (M.choose A_L.card : ℝ) ≤
          (M + 1 : ℝ) * Real.exp (-(xlogx M - xlogx A_L.card - xlogx ((M - A_L.card : ℕ) : ℝ))) := by
        rw [div_le_iff₀ hMch_pos]
        calc (1 : ℝ)
            = Real.exp (xlogx M - xlogx A_L.card - xlogx ((M - A_L.card : ℕ) : ℝ)) *
                Real.exp (-(xlogx M - xlogx A_L.card - xlogx ((M - A_L.card : ℕ) : ℝ))) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ ((M + 1 : ℝ) * (M.choose A_L.card : ℝ)) *
                Real.exp (-(xlogx M - xlogx A_L.card - xlogx ((M - A_L.card : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hch3 (Real.exp_pos _).le
          _ = (M + 1 : ℝ) * Real.exp (-(xlogx M - xlogx A_L.card - xlogx ((M - A_L.card : ℕ) : ℝ))) *
                (M.choose A_L.card : ℝ) := by ring
      have hexp_eq :
          (xlogx A_R.card - xlogx m₁₁ - xlogx (A_R.card - m₁₁ : ℕ)) +
          (xlogx (M - A_R.card : ℕ) - xlogx (A_L.card - m₁₁ : ℕ) -
            xlogx ((M - A_R.card) - (A_L.card - m₁₁) : ℕ)) +
          (-(xlogx M - xlogx A_L.card - xlogx (M - A_L.card : ℕ))) =
          (M : ℝ) * phi ((A_L.card : ℝ) / M) ((A_R.card : ℝ) / M) ((s : ℝ) / M) := by
        have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        set p : ℝ := (A_L.card : ℝ) / M with hp_def
        set q : ℝ := (A_R.card : ℝ) / M with hq_def
        set sr : ℝ := (s : ℝ) / M with hsr_def
        have ha1_r : (A_L.card : ℝ) = (M : ℝ) * p := by rw [hp_def, mul_div_cancel₀ _ hMne]
        have ha2_r : (A_R.card : ℝ) = (M : ℝ) * q := by rw [hq_def, mul_div_cancel₀ _ hMne]
        have hm₁₁_r : (m₁₁ : ℝ) = (M : ℝ) * ((p + q - sr) / 2) := by
          have : (2 : ℝ) * m₁₁ = (A_L.card : ℝ) + A_R.card - s := by
            have h' : 2 * m₁₁ + s = A_L.card + A_R.card := by omega
            have h'' : (2 * m₁₁ + s : ℕ) = (A_L.card + A_R.card : ℕ) := h'
            have h''' : (2 : ℝ) * m₁₁ + s = A_L.card + A_R.card := by exact_mod_cast h''
            linarith
          have hsr_r : (s : ℝ) = (M : ℝ) * sr := by rw [hsr_def, mul_div_cancel₀ _ hMne]
          have h1 : (M : ℝ) * ((p + q - sr) / 2) =
              ((M : ℝ) * p + (M : ℝ) * q - (M : ℝ) * sr) / 2 := by ring
          rw [h1, ← ha1_r, ← ha2_r, ← hsr_r]
          linarith
        have hMa1_r : ((M - A_L.card : ℕ) : ℝ) = (M : ℝ) * (1 - p) := by
          rw [Nat.cast_sub hAL_le, mul_sub, mul_one, ← ha1_r]
        have hMa2_r : ((M - A_R.card : ℕ) : ℝ) = (M : ℝ) * (1 - q) := by
          rw [Nat.cast_sub hAR_le, mul_sub, mul_one, ← ha2_r]
        have hARm_r : ((A_R.card - m₁₁ : ℕ) : ℝ) = (M : ℝ) * ((q - p + sr) / 2) := by
          rw [Nat.cast_sub hmR, ha2_r, hm₁₁_r]; ring
        have hALm_r : ((A_L.card - m₁₁ : ℕ) : ℝ) = (M : ℝ) * ((p - q + sr) / 2) := by
          rw [Nat.cast_sub hmL, ha1_r, hm₁₁_r]; ring
        have h00_r : (((M - A_R.card) - (A_L.card - m₁₁) : ℕ) : ℝ) =
            (M : ℝ) * (1 - (p + q + sr) / 2) := by
          rw [Nat.cast_sub hcomp, Nat.cast_sub hAR_le, Nat.cast_sub hmL, ha1_r, ha2_r, hm₁₁_r]; ring
        rw [hMa1_r, hMa2_r, hARm_r, hALm_r, h00_r, hm₁₁_r, ha2_r, ha1_r]
        rw [xlogx_mul_nat M _ hM, xlogx_mul_nat M _ hM, xlogx_mul_nat M _ hM,
          xlogx_mul_nat M _ hM, xlogx_mul_nat M _ hM, xlogx_mul_nat M _ hM,
          xlogx_mul_nat M _ hM, xlogx_mul_nat M _ hM]
        unfold phi H
        have hxM : xlogx (M : ℝ) = (M : ℝ) * Real.log M := rfl
        rw [hxM]
        ring
      calc (A_R.card.choose m₁₁ : ℝ) * ((M - A_R.card).choose (A_L.card - m₁₁) : ℝ) / (M.choose A_L.card : ℝ)
          = (A_R.card.choose m₁₁ : ℝ) * ((M - A_R.card).choose (A_L.card - m₁₁) : ℝ) *
              (1 / (M.choose A_L.card : ℝ)) := by ring
        _ ≤ Real.exp (xlogx A_R.card - xlogx m₁₁ - xlogx (A_R.card - m₁₁ : ℕ)) *
              Real.exp (xlogx (M - A_R.card : ℕ) - xlogx (A_L.card - m₁₁ : ℕ) -
                xlogx ((M - A_R.card) - (A_L.card - m₁₁) : ℕ)) *
              ((M + 1 : ℝ) * Real.exp (-(xlogx M - xlogx A_L.card - xlogx (M - A_L.card : ℕ)))) := by
            gcongr
        _ = (M + 1 : ℝ) * Real.exp ((M : ℝ) * phi ((A_L.card : ℝ) / M) ((A_R.card : ℝ) / M) ((s : ℝ) / M)) := by
            rw [← hexp_eq, Real.exp_add, Real.exp_add]; ring
    calc ((A_R.card.choose m₁₁ : ℝ) * ((M - A_R.card).choose (A_L.card - m₁₁) : ℝ) /
            (M.choose A_L.card : ℝ)) * (M.factorial : ℝ)
        ≤ ((M + 1 : ℝ) * Real.exp ((M : ℝ) * phi ((A_L.card : ℝ) / M) ((A_R.card : ℝ) / M) ((s : ℝ) / M))) *
            (M.factorial : ℝ) := mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg _)
      _ = (M + 1 : ℝ) * (M.factorial : ℝ) *
            Real.exp ((M : ℝ) * phi ((A_L.card : ℝ) / M) ((A_R.card : ℝ) / M) ((s : ℝ) / M)) := by ring
  · -- Empty filter when arithmetic conditions fail
    have hempty : Finset.univ.filter (fun π : Equiv.Perm (Fin M) => permCut π A_L A_R = s) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro π _ hcut
      have hp := permCut_add_two_mul_inter π A_L A_R
      let m := (A_L.filter (fun x => π x ∈ A_R)).card
      have hmL : m ≤ A_L.card := Finset.card_filter_le _ _
      have hmR : m ≤ A_R.card := by
        have h1 : (A_L.filter (fun x => π x ∈ A_R)).image π ⊆ A_R := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact (Finset.mem_filter.mp hx).2
        have h2 := Finset.card_le_card h1
        rwa [Finset.card_image_of_injective _ π.injective] at h2
      have hcomp : A_L.card - m ≤ M - A_R.card := by
        have h1 : (A_L.filter (fun x => π x ∉ A_R)).image π ⊆ A_Rᶜ := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact Finset.mem_compl.mpr (Finset.mem_filter.mp hx).2
        have h2 : (A_L.filter (fun x => π x ∉ A_R)).card + m = A_L.card := by
          rw [add_comm]
          exact Finset.card_filter_add_card_filter_not (fun x => π x ∈ A_R)
        have h3 := Finset.card_le_card h1
        rw [Finset.card_image_of_injective _ π.injective, Finset.card_compl, Fintype.card_fin] at h3
        omega
      exact h ⟨by omega, by omega, by omega, by omega, by omega⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero]

private lemma exists_good_triple_large (M : ℕ) (hM : 4 ≤ M)
    (hbound : (M + 1 : ℝ) ^ 8 * ((2 : ℝ) / 3) ^ ((M : ℝ) / 12) < 1 / (4 * (M : ℝ) ^ 4)) :
    ∃ π₁ π₂ π₃ : Equiv.Perm (Fin M), PairwiseDisjoint π₁ π₂ π₃ ∧
      ∀ A_L A_R : Finset (Fin M),
        M - M / 6 ≤ A_L.card + A_R.card → A_L.card + A_R.card ≤ M →
        M / 6 < permCut π₁ A_L A_R + permCut π₂ A_L A_R + permCut π₃ A_L A_R := by
  let k := M / 6
  let Good := Finset.univ.filter
    (fun t : Equiv.Perm (Fin M) × Equiv.Perm (Fin M) × Equiv.Perm (Fin M) =>
      PairwiseDisjoint t.1 t.2.1 t.2.2)
  let Bad := Finset.univ.filter
    (fun t : Equiv.Perm (Fin M) × Equiv.Perm (Fin M) × Equiv.Perm (Fin M) =>
      ∃ A_L A_R : Finset (Fin M),
        M - k ≤ A_L.card + A_R.card ∧ A_L.card + A_R.card ≤ M ∧
        permCut t.1 A_L A_R + permCut t.2.1 A_L A_R + permCut t.2.2 A_L A_R ≤ k)
  have hMpos : 0 < M := by omega
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  -- Step A: Upper bound Bad.card
  have hBad_le : (Bad.card : ℝ) ≤
      (M + 1 : ℝ) ^ 8 * (M.factorial : ℝ) ^ 3 * ((2 : ℝ) / 3) ^ ((M : ℝ) / 12) := by
    let IndexSet := ((Finset.range (M + 1) ×ˢ Finset.range (M + 1)) ×ˢ
      ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1))).filter
      (fun idx => M - k ≤ idx.1.1 + idx.1.2 ∧ idx.1.1 + idx.1.2 ≤ M ∧
        idx.2.1.1 + idx.2.1.2 + idx.2.2 ≤ k)
    let Slice (idx : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) :=
      Finset.univ.filter
        (fun t : Equiv.Perm (Fin M) × Equiv.Perm (Fin M) × Equiv.Perm (Fin M) =>
          ∃ A_L A_R : Finset (Fin M),
            A_L.card = idx.1.1 ∧ A_R.card = idx.1.2 ∧
            permCut t.1 A_L A_R = idx.2.1.1 ∧
            permCut t.2.1 A_L A_R = idx.2.1.2 ∧
            permCut t.2.2 A_L A_R = idx.2.2)
    have hBad_sub : Bad ⊆ IndexSet.biUnion Slice := by
      intro t ht
      obtain ⟨A_L, A_R, hlo, hhi, hcut⟩ := (Finset.mem_filter.mp ht).2
      refine Finset.mem_biUnion.mpr ⟨((A_L.card, A_R.card),
        ((permCut t.1 A_L A_R, permCut t.2.1 A_L A_R), permCut t.2.2 A_L A_R)), ?_, ?_⟩
      · simp only [IndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        have h1 : A_L.card ≤ M := (Finset.card_le_univ A_L).trans (by simp)
        have h2 : A_R.card ≤ M := (Finset.card_le_univ A_R).trans (by simp)
        omega
      · simp only [Slice, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨A_L, A_R, rfl, rfl, rfl, rfl, rfl⟩
    have hSlice_le : ∀ idx ∈ IndexSet, (Slice idx).card ≤
        ((M + 1 : ℝ) ^ 3 * (M.factorial : ℝ) ^ 3 * ((2 : ℝ) / 3) ^ ((M : ℝ) / 12)) := by
      intro idx hidx
      rcases idx with ⟨⟨a₁, a₂⟩, ⟨⟨s₁, s₂⟩, s₃⟩⟩
      simp only [IndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hidx
      rcases hidx with ⟨⟨⟨ha₁_lt, ha₂_lt⟩, ⟨⟨hs₁_lt, hs₂_lt⟩, hs₃_lt⟩⟩, hlo, hhi, hssum⟩
      have ha₁ : a₁ ≤ M := Nat.lt_succ_iff.mp ha₁_lt
      have ha₂ : a₂ ≤ M := Nat.lt_succ_iff.mp ha₂_lt
      let PairSets : Finset (Finset (Fin M) × Finset (Fin M)) :=
        ((Finset.univ : Finset (Fin M)).powersetCard a₁) ×ˢ ((Finset.univ : Finset (Fin M)).powersetCard a₂)
      have hsub_pairs : Slice ((a₁, a₂), ((s₁, s₂), s₃)) ⊆
          PairSets.biUnion (fun P =>
            (Finset.univ.filter (fun π₁ : Equiv.Perm (Fin M) => permCut π₁ P.1 P.2 = s₁)) ×ˢ
            ((Finset.univ.filter (fun π₂ : Equiv.Perm (Fin M) => permCut π₂ P.1 P.2 = s₂)) ×ˢ
             (Finset.univ.filter (fun π₃ : Equiv.Perm (Fin M) => permCut π₃ P.1 P.2 = s₃)))) := by
        intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨A_L, A_R, hL, hR, hc1, hc2, hc3⟩
        refine Finset.mem_biUnion.mpr ⟨(A_L, A_R), ?_, ?_⟩
        · simp [PairSets, Finset.mem_powersetCard, hL, hR]
        · simp [hc1, hc2, hc3]
      have hcard_nat : (Slice ((a₁, a₂), ((s₁, s₂), s₃))).card ≤
          ∑ P ∈ PairSets,
            (Finset.univ.filter (fun π₁ : Equiv.Perm (Fin M) => permCut π₁ P.1 P.2 = s₁)).card *
            ((Finset.univ.filter (fun π₂ : Equiv.Perm (Fin M) => permCut π₂ P.1 P.2 = s₂)).card *
             (Finset.univ.filter (fun π₃ : Equiv.Perm (Fin M) => permCut π₃ P.1 P.2 = s₃)).card) := by
        calc (Slice ((a₁, a₂), ((s₁, s₂), s₃))).card
            ≤ (PairSets.biUnion _).card := Finset.card_le_card hsub_pairs
          _ ≤ ∑ P ∈ PairSets, _ := Finset.card_biUnion_le
          _ = ∑ P ∈ PairSets, _ := by
              refine Finset.sum_congr rfl fun P _ => ?_
              rw [Finset.card_product, Finset.card_product]
      have hPair_card : (PairSets.card : ℝ) = (M.choose a₁ : ℝ) * (M.choose a₂ : ℝ) := by
        simp [PairSets, Finset.card_product, Finset.card_powersetCard]
      -- Check if all three s_r satisfy the arithmetic conditions for (a₁, a₂)
      let ok (s : ℕ) : Prop :=
        a₁ + a₂ ≥ s ∧ (a₁ + a₂ - s) % 2 = 0 ∧
        (a₁ + a₂ - s) / 2 ≤ a₁ ∧ (a₁ + a₂ - s) / 2 ≤ a₂ ∧
        a₁ - (a₁ + a₂ - s) / 2 ≤ M - a₂
      by_cases hok : ok s₁ ∧ ok s₂ ∧ ok s₃
      · rcases hok with ⟨hok1, hok2, hok3⟩
        have hterm : ∀ P ∈ PairSets,
            ((Finset.univ.filter (fun π₁ : Equiv.Perm (Fin M) => permCut π₁ P.1 P.2 = s₁)).card : ℝ) *
            (((Finset.univ.filter (fun π₂ : Equiv.Perm (Fin M) => permCut π₂ P.1 P.2 = s₂)).card : ℝ) *
             ((Finset.univ.filter (fun π₃ : Equiv.Perm (Fin M) => permCut π₃ P.1 P.2 = s₃)).card : ℝ)) ≤
            (M + 1 : ℝ) ^ 3 * (M.factorial : ℝ) ^ 3 *
              Real.exp ((M : ℝ) * (phi ((a₁ : ℝ) / M) ((a₂ : ℝ) / M) ((s₁ : ℝ) / M) +
                phi ((a₁ : ℝ) / M) ((a₂ : ℝ) / M) ((s₂ : ℝ) / M) +
                phi ((a₁ : ℝ) / M) ((a₂ : ℝ) / M) ((s₃ : ℝ) / M))) := by
          intro P hP
          have hP1 : P.1.card = a₁ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hP).1).2
          have hP2 : P.2.card = a₂ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hP).2).2
          have c1 := card_perm_cut_le_exp hMpos P.1 P.2 s₁
          have c2 := card_perm_cut_le_exp hMpos P.1 P.2 s₂
          have c3 := card_perm_cut_le_exp hMpos P.1 P.2 s₃
          rw [hP1, hP2] at c1 c2 c3
          rw [dite_eq_left hok1] at c1
          rw [dite_eq_left hok2] at c2
          rw [dite_eq_left hok3] at c3
          calc _ ≤ ((M + 1 : ℝ) * (M.factorial : ℝ) * Real.exp ((M : ℝ) * phi ((a₁ : ℝ) / M) ((a₂ : ℝ) / M) ((s₁ : ℝ) / M))) *
                (((M + 1 : ℝ) * (M.factorial : ℝ) * Real.exp ((M : ℝ) * phi ((a₁ : ℝ) / M) ((a₂ : ℝ) / M) ((s₂ : ℝ) / M))) *
                 ((M + 1 : ℝ) * (M.factorial : ℝ) * Real.exp ((M : ℝ) * phi ((a₁ : ℝ) / M) ((a₂ : ℝ) / M) ((s₃ : ℝ) / M)))) := by
                gcongr
            _ = (M + 1 : ℝ) ^ 3 * (M.factorial : ℝ) ^ 3 *
                  Real.exp ((M : ℝ) * (phi ((a₁ : ℝ) / M) ((a₂ : ℝ) / M) ((s₁ : ℝ) / M) +
                    phi ((a₁ : ℝ) / M) ((a₂ : ℝ) / M) ((s₂ : ℝ) / M) +
                    phi ((a₁ : ℝ) / M) ((a₂ : ℝ) / M) ((s₃ : ℝ) / M))) := by
                rw [mul_add, mul_add, Real.exp_add, Real.exp_add]; ring
        -- Bound M.choose a₁ * M.choose a₂ ≤ exp(M * (H p + H q))
        have hch1 := choose_le_exp_xlogx M a₁ ha₁
        have hch2 := choose_le_exp_xlogx M a₂ ha₂
        have hH1 : xlogx M - xlogx a₁ - xlogx (M - a₁ : ℕ) = (M : ℝ) * H ((a₁ : ℝ) / M) := by
          set u : ℝ := (a₁ : ℝ) / M with hu_def
          have ha1_r : (a₁ : ℝ) = (M : ℝ) * u := by rw [hu_def]; field_simp [hMne]
          have hMa1_r : ((M - a₁ : ℕ) : ℝ) = (M : ℝ) * (1 - u) := by
            rw [Nat.cast_sub ha₁, hu_def]; field_simp [hMne]
          rw [hMa1_r, ha1_r]
          rw [xlogx_mul_nat M _ hMpos, xlogx_mul_nat M _ hMpos]
          unfold H; have hxM : xlogx (M : ℝ) = (M : ℝ) * Real.log M := rfl; rw [hxM]; ring
        have hH2 : xlogx M - xlogx a₂ - xlogx (M - a₂ : ℕ) = (M : ℝ) * H ((a₂ : ℝ) / M) := by
          set u : ℝ := (a₂ : ℝ) / M with hu_def
          have ha2_r : (a₂ : ℝ) = (M : ℝ) * u := by rw [hu_def]; field_simp [hMne]
          have hMa2_r : ((M - a₂ : ℕ) : ℝ) = (M : ℝ) * (1 - u) := by
            rw [Nat.cast_sub ha₂, hu_def]; field_simp [hMne]
          rw [hMa2_r, ha2_r]
          rw [xlogx_mul_nat M _ hMpos, xlogx_mul_nat M _ hMpos]
          unfold H; have hxM : xlogx (M : ℝ) = (M : ℝ) * Real.log M := rfl; rw [hxM]; ring
        rw [hH1] at hch1; rw [hH2] at hch2
        -- Apply concavity of phi and rateF bound
        let p : ℝ := (a₁ : ℝ) / M
        let q : ℝ := (a₂ : ℝ) / M
        let sr1 : ℝ := (s₁ : ℝ) / M
        let sr2 : ℝ := (s₂ : ℝ) / M
        let sr3 : ℝ := (s₃ : ℝ) / M
        have hok_real : ∀ s : ℕ, ok s →
            0 ≤ p + q - (s : ℝ) / M ∧ 0 ≤ 1 - (p + q + (s : ℝ) / M) / 2 ∧
            0 ≤ p - q + (s : ℝ) / M ∧ 0 ≤ q - p + (s : ℝ) / M := by
          intro s ⟨hs1, hs2, hs3, hs4, hs5⟩
          have hMpos_r : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
          have ha1' : (a₁ : ℝ) + a₂ ≥ s := by exact_mod_cast hs1
          have ha2' : (a₁ : ℝ) + a₂ + s ≤ 2 * M := by
            have : a₁ + a₂ + s ≤ 2 * M := by omega
            exact_mod_cast this
          have ha3' : (a₂ : ℝ) ≤ a₁ + s := by
            have : a₂ ≤ a₁ + s := by omega
            exact_mod_cast this
          have ha4' : (a₁ : ℝ) ≤ a₂ + s := by
            have : a₁ ≤ a₂ + s := by omega
            exact_mod_cast this
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [p, q]; rw [← add_div, ← sub_div]; exact div_nonneg (by linarith) hMpos_r.le
          · simp only [p, q]
            have : 1 - ((a₁ : ℝ) / M + (a₂ : ℝ) / M + (s : ℝ) / M) / 2 =
                (2 * M - (a₁ + a₂ + s)) / (2 * M) := by field_simp [hMne]
            rw [this]; exact div_nonneg (by linarith) (by positivity)
          · simp only [p, q]; rw [← sub_div, ← add_div]; exact div_nonneg (by linarith) hMpos_r.le
          · simp only [p, q]; rw [← sub_div, ← add_div]; exact div_nonneg (by linarith) hMpos_r.le
        have hphi_conc := phi_sum_le_three_phi_avg (hok_real s₁ hok1) (hok_real s₂ hok2) (hok_real s₃ hok3)
        let savg : ℝ := (sr1 + sr2 + sr3) / 3
        have ha1_lo : (5 : ℝ) / 12 ≤ (p + q) / 2 := by
          have hk_le : (6 * k : ℝ) ≤ M := by exact_mod_cast (Nat.mul_div_le M 6)
          have hlo' : (M : ℝ) - k ≤ a₁ + a₂ := by
            have : M ≤ a₁ + a₂ + k := by omega
            have h' : (M : ℝ) ≤ a₁ + a₂ + k := by exact_mod_cast this
            linarith
          have hMpos_r : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
          simp only [p, q]
          rw [← add_div, div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        have ha2_hi : (p + q) / 2 ≤ 1 / 2 := by
          have hhi' : (a₁ : ℝ) + a₂ ≤ M := by exact_mod_cast hhi
          have hMpos_r : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
          simp only [p, q]
          rw [← add_div, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have hs0 : 0 ≤ savg := by simp only [savg, sr1, sr2, sr3]; positivity
        have hs1 : savg ≤ 1 / 18 := by
          have hk_le : (6 * k : ℝ) ≤ M := by exact_mod_cast (Nat.mul_div_le M 6)
          have hsum' : (s₁ : ℝ) + s₂ + s₃ ≤ k := by exact_mod_cast hssum
          have hMpos_r : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
          simp only [savg, sr1, sr2, sr3]
          rw [← add_div, ← add_div, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have hd_le : |p - q| ≤ savg := by
          have r1 := hok_real s₁ hok1
          have r2 := hok_real s₂ hok2
          have r3 := hok_real s₃ hok3
          rw [abs_le]
          constructor <;> (simp only [savg, sr1, sr2, sr3]; linarith)
        have hrate := exp_rateF_le ha1_lo ha2_hi hs0 hs1 hd_le
        have hexp_bound : Real.exp ((M : ℝ) * (H p + H q + (phi p q sr1 + phi p q sr2 + phi p q sr3))) ≤
            ((2 : ℝ) / 3) ^ ((M : ℝ) / 12) := by
          have h1 : (M : ℝ) * (H p + H q + (phi p q sr1 + phi p q sr2 + phi p q sr3)) ≤
              (M : ℝ) * rateF p q savg := by
            unfold rateF
            exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M)
          calc Real.exp ((M : ℝ) * (H p + H q + (phi p q sr1 + phi p q sr2 + phi p q sr3)))
              ≤ Real.exp ((M : ℝ) * rateF p q savg) := Real.exp_le_exp.mpr h1
            _ = (Real.exp (rateF p q savg)) ^ (M : ℝ) := by
                rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
            _ ≤ (((2 : ℝ) / 3) ^ ((1 : ℝ) / 12)) ^ (M : ℝ) :=
                Real.rpow_le_rpow (Real.exp_pos _).le hrate (Nat.cast_nonneg M)
            _ = ((2 : ℝ) / 3) ^ ((M : ℝ) / 12) := by
                rw [← Real.rpow_mul (by norm_num)]; ring_nf
        calc ((Slice ((a₁, a₂), ((s₁, s₂), s₃))).card : ℝ)
            ≤ ∑ P ∈ PairSets,
                ((Finset.univ.filter (fun π₁ : Equiv.Perm (Fin M) => permCut π₁ P.1 P.2 = s₁)).card : ℝ) *
                (((Finset.univ.filter (fun π₂ : Equiv.Perm (Fin M) => permCut π₂ P.1 P.2 = s₂)).card : ℝ) *
                 ((Finset.univ.filter (fun π₃ : Equiv.Perm (Fin M) => permCut π₃ P.1 P.2 = s₃)).card : ℝ)) := by
              exact_mod_cast hcard_nat
          _ ≤ ∑ _P ∈ PairSets,
                ((M + 1 : ℝ) ^ 3 * (M.factorial : ℝ) ^ 3 *
                  Real.exp ((M : ℝ) * (phi p q sr1 + phi p q sr2 + phi p q sr3))) :=
              Finset.sum_le_sum hterm
          _ = (PairSets.card : ℝ) * ((M + 1 : ℝ) ^ 3 * (M.factorial : ℝ) ^ 3 *
                Real.exp ((M : ℝ) * (phi p q sr1 + phi p q sr2 + phi p q sr3))) := by simp
          _ = (M.choose a₁ : ℝ) * (M.choose a₂ : ℝ) * ((M + 1 : ℝ) ^ 3 * (M.factorial : ℝ) ^ 3 *
                Real.exp ((M : ℝ) * (phi p q sr1 + phi p q sr2 + phi p q sr3))) := by rw [hPair_card]
          _ ≤ Real.exp ((M : ℝ) * H p) * Real.exp ((M : ℝ) * H q) *
                ((M + 1 : ℝ) ^ 3 * (M.factorial : ℝ) ^ 3 *
                  Real.exp ((M : ℝ) * (phi p q sr1 + phi p q sr2 + phi p q sr3))) := by gcongr
          _ = (M + 1 : ℝ) ^ 3 * (M.factorial : ℝ) ^ 3 *
                Real.exp ((M : ℝ) * (H p + H q + (phi p q sr1 + phi p q sr2 + phi p q sr3))) := by
              have hexp : Real.exp ((M : ℝ) * (H p + H q + (phi p q sr1 + phi p q sr2 + phi p q sr3))) =
                  Real.exp ((M : ℝ) * H p) * Real.exp ((M : ℝ) * H q) *
                  Real.exp ((M : ℝ) * (phi p q sr1 + phi p q sr2 + phi p q sr3)) := by
                rw [mul_add, mul_add, Real.exp_add, Real.exp_add]
              rw [hexp]; ring
          _ ≤ (M + 1 : ℝ) ^ 3 * (M.factorial : ℝ) ^ 3 * ((2 : ℝ) / 3) ^ ((M : ℝ) / 12) := by
              gcongr
      · -- At least one s_r fails ok, so every term in the sum is 0!
        have hzero : ∀ P ∈ PairSets,
            ((Finset.univ.filter (fun π₁ : Equiv.Perm (Fin M) => permCut π₁ P.1 P.2 = s₁)).card : ℝ) *
            (((Finset.univ.filter (fun π₂ : Equiv.Perm (Fin M) => permCut π₂ P.1 P.2 = s₂)).card : ℝ) *
             ((Finset.univ.filter (fun π₃ : Equiv.Perm (Fin M) => permCut π₃ P.1 P.2 = s₃)).card : ℝ)) = 0 := by
          intro P hP
          have hP1 : P.1.card = a₁ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hP).1).2
          have hP2 : P.2.card = a₂ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hP).2).2
          by_cases h1 : ok s₁
          · by_cases h2 : ok s₂
            · have h3 : ¬ ok s₃ := fun h3 => hok ⟨h1, h2, h3⟩
              have c3 := card_perm_cut_le_exp hMpos P.1 P.2 s₃
              rw [hP1, hP2, dite_eq_right h3] at c3
              have cz : ((Finset.univ.filter (fun π₃ : Equiv.Perm (Fin M) => permCut π₃ P.1 P.2 = s₃)).card : ℝ) = 0 :=
                le_antisymm c3 (Nat.cast_nonneg _)
              simp [cz]
            · have c2 := card_perm_cut_le_exp hMpos P.1 P.2 s₂
              rw [hP1, hP2, dite_eq_right h2] at c2
              have cz : ((Finset.univ.filter (fun π₂ : Equiv.Perm (Fin M) => permCut π₂ P.1 P.2 = s₂)).card : ℝ) = 0 :=
                le_antisymm c2 (Nat.cast_nonneg _)
              simp [cz]
          · have c1 := card_perm_cut_le_exp hMpos P.1 P.2 s₁
            rw [hP1, hP2, dite_eq_right h1] at c1
            have cz : ((Finset.univ.filter (fun π₁ : Equiv.Perm (Fin M) => permCut π₁ P.1 P.2 = s₁)).card : ℝ) = 0 :=
              le_antisymm c1 (Nat.cast_nonneg _)
            simp [cz]
        have hS0 : ((Slice ((a₁, a₂), ((s₁, s₂), s₃))).card : ℝ) ≤ 0 := by
          calc ((Slice ((a₁, a₂), ((s₁, s₂), s₃))).card : ℝ)
              ≤ ∑ P ∈ PairSets, _ := by exact_mod_cast hcard_nat
            _ = ∑ _P ∈ PairSets, (0 : ℝ) := Finset.sum_congr rfl hzero
            _ = 0 := by simp
        exact hS0.trans (by positivity)
    have hIdx_card : (IndexSet.card : ℝ) ≤ (M + 1 : ℝ) ^ 5 := by
      have h1 : IndexSet.card ≤
          (((Finset.range (M + 1) ×ˢ Finset.range (M + 1)) ×ˢ
            ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)))).card :=
        Finset.card_filter_le _ _
      simp only [Finset.card_product, Finset.card_range] at h1
      have hkM : k + 1 ≤ M + 1 := by omega
      have h2 : (M + 1) * (M + 1) * ((k + 1) * (k + 1) * (k + 1)) ≤ (M + 1) ^ 5 := by
        calc (M + 1) * (M + 1) * ((k + 1) * (k + 1) * (k + 1))
            ≤ (M + 1) * (M + 1) * ((M + 1) * (M + 1) * (M + 1)) := by gcongr
          _ = (M + 1) ^ 5 := by ring
      exact_mod_cast h1.trans h2
    calc (Bad.card : ℝ)
        ≤ ((IndexSet.biUnion Slice).card : ℝ) := by exact_mod_cast Finset.card_le_card hBad_sub
      _ ≤ ∑ idx ∈ IndexSet, ((Slice idx).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _idx ∈ IndexSet, ((M + 1 : ℝ) ^ 3 * (M.factorial : ℝ) ^ 3 * ((2 : ℝ) / 3) ^ ((M : ℝ) / 12)) :=
          Finset.sum_le_sum hSlice_le
      _ = (IndexSet.card : ℝ) * ((M + 1 : ℝ) ^ 3 * (M.factorial : ℝ) ^ 3 * ((2 : ℝ) / 3) ^ ((M : ℝ) / 12)) := by simp
      _ ≤ (M + 1 : ℝ) ^ 5 * ((M + 1 : ℝ) ^ 3 * (M.factorial : ℝ) ^ 3 * ((2 : ℝ) / 3) ^ ((M : ℝ) / 12)) := by gcongr
      _ = (M + 1 : ℝ) ^ 8 * (M.factorial : ℝ) ^ 3 * ((2 : ℝ) / 3) ^ ((M : ℝ) / 12) := by ring
  -- Step B: Lower bound Good.card
  have hGood_ge : (M.factorial : ℝ) ^ 3 / (4 * (M : ℝ) ^ 4) ≤ (Good.card : ℝ) := by
    have hnat := card_pairwiseDisjoint_triples_ge hM
    have hfac_eq : M.factorial = M * (M - 1) * (M - 2).factorial := by
      obtain ⟨r, rfl⟩ : ∃ r, M = r + 2 := ⟨M - 2, by omega⟩
      simp [Nat.factorial_succ, mul_assoc]
    have hM2_ge : (M.factorial : ℝ) ≤ (M : ℝ) ^ 2 * ((M - 2).factorial : ℝ) := by
      have hnat_le : M.factorial ≤ M ^ 2 * (M - 2).factorial := by
        rw [hfac_eq]
        have : M * (M - 1) ≤ M ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul_left M (Nat.sub_le M 1)
        exact Nat.mul_le_mul_right _ this
      exact_mod_cast hnat_le
    have hreal : (M.factorial : ℝ) * ((M - 2).factorial : ℝ) * ((M - 2).factorial : ℝ) ≤
        4 * (Good.card : ℝ) := by exact_mod_cast hnat
    rw [div_le_iff₀ (by positivity)]
    have h1 : (M.factorial : ℝ) ^ 3 ≤
        (M : ℝ) ^ 4 * ((M.factorial : ℝ) * ((M - 2).factorial : ℝ) * ((M - 2).factorial : ℝ)) := by
      calc (M.factorial : ℝ) ^ 3
          = (M.factorial : ℝ) * (M.factorial : ℝ) * (M.factorial : ℝ) := by ring
        _ ≤ (M.factorial : ℝ) * ((M : ℝ) ^ 2 * ((M - 2).factorial : ℝ)) *
              ((M : ℝ) ^ 2 * ((M - 2).factorial : ℝ)) := by gcongr
        _ = (M : ℝ) ^ 4 * ((M.factorial : ℝ) * ((M - 2).factorial : ℝ) * ((M - 2).factorial : ℝ)) := by ring
    nlinarith [pow_pos (Nat.cast_pos.mpr hMpos : (0 : ℝ) < M) 4]
  -- Step C: Bad.card < Good.card, so ∃ t ∈ Good \ Bad
  have hlt : Bad.card < Good.card := by
    have hMfac_pos : (0 : ℝ) < (M.factorial : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos M)) 3
    have hreal_lt : (Bad.card : ℝ) < (Good.card : ℝ) := by
      calc (Bad.card : ℝ)
          ≤ (M + 1 : ℝ) ^ 8 * (M.factorial : ℝ) ^ 3 * ((2 : ℝ) / 3) ^ ((M : ℝ) / 12) := hBad_le
        _ = ((M + 1 : ℝ) ^ 8 * ((2 : ℝ) / 3) ^ ((M : ℝ) / 12)) * (M.factorial : ℝ) ^ 3 := by ring
        _ < (1 / (4 * (M : ℝ) ^ 4)) * (M.factorial : ℝ) ^ 3 :=
            mul_lt_mul_of_pos_right hbound hMfac_pos
        _ = (M.factorial : ℝ) ^ 3 / (4 * (M : ℝ) ^ 4) := by ring
        _ ≤ (Good.card : ℝ) := hGood_ge
    exact_mod_cast hreal_lt
  have hne : (Good \ Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Good ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨⟨π₁, π₂, π₃⟩, ht⟩ := hne
  obtain ⟨hG, hB⟩ := Finset.mem_sdiff.mp ht
  refine ⟨π₁, π₂, π₃, (Finset.mem_filter.mp hG).2, ?_⟩
  intro A_L A_R hlo hhi
  by_contra hle
  push Not at hle
  exact hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A_L, A_R, hlo, hhi, hle⟩)

private lemma pathwidthLE_comap {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (e : W ≃ V) (k : ℕ) (h : PathwidthLE (G.comap e) k) :
    PathwidthLE G k := by
  rcases h with ⟨m, X, hcov, hedge, hcons, hbag⟩
  refine ⟨m, fun i => (X i).map e.toEmbedding, ?_, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨i, hi⟩ := hcov (e.symm v)
    exact ⟨i, Finset.mem_map.mpr ⟨e.symm v, hi, e.apply_symm_apply v⟩⟩
  · intro v w hadj
    have hadj' : (G.comap e).Adj (e.symm v) (e.symm w) := by
      simpa [SimpleGraph.comap_adj] using hadj
    obtain ⟨i, hv, hw⟩ := hedge (e.symm v) (e.symm w) hadj'
    exact ⟨i, Finset.mem_map.mpr ⟨e.symm v, hv, e.apply_symm_apply v⟩,
      Finset.mem_map.mpr ⟨e.symm w, hw, e.apply_symm_apply w⟩⟩
  · intro v i j l hij hjl hvi hvl
    rcases Finset.mem_map.mp hvi with ⟨u₁, hu₁, he₁⟩
    rcases Finset.mem_map.mp hvl with ⟨u₂, hu₂, he₂⟩
    have hu : u₁ = u₂ := e.injective (he₁.trans he₂.symm)
    subst hu
    exact Finset.mem_map.mpr ⟨u₁, hcons u₁ i j l hij hjl hu₁ hu₂, he₁⟩
  · intro i
    rw [Finset.card_map]
    exact hbag i

private lemma tendsto_bad_bound :
    Tendsto (fun M : ℕ => 4 * (M : ℝ) ^ 4 * (M + 1 : ℝ) ^ 8 * ((2 : ℝ) / 3) ^ ((M : ℝ) / 12))
      atTop (nhds 0) := by
  let r : ℝ := ((3 : ℝ) / 2) ^ ((1 : ℝ) / 12)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  have h1 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ 12 / r ^ M) atTop (nhds 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 12 hr
    have hshift : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ 12 / r ^ (M + 1)) atTop (nhds 0) :=
      h0.comp (tendsto_add_atTop_nat 1)
    have hmul := hshift.const_mul r
    rw [mul_zero] at hmul
    refine hmul.congr' (Eventually.of_forall fun M => ?_)
    have hrne : r ≠ 0 := by linarith
    rw [pow_succ]; field_simp [hrne]; ring
  have h2 := h1.const_mul 4
  rw [mul_zero] at h2
  refine squeeze_zero (fun M => by positivity) (fun M => ?_) h2
  have hpow_eq : ((2 : ℝ) / 3) ^ ((M : ℝ) / 12) = 1 / r ^ M := by
    rw [one_div, ← Real.rpow_natCast r M, ← Real.rpow_neg (by positivity)]
    simp only [r]
    rw [← Real.rpow_mul (by norm_num)]
    have hinv : ((2 : ℝ) / 3) = ((3 : ℝ) / 2)⁻¹ := by norm_num
    rw [hinv, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1; ring
  rw [hpow_eq]
  have hM_le : (M : ℝ) ^ 4 * (M + 1 : ℝ) ^ 8 ≤ ((M + 1 : ℕ) : ℝ) ^ 12 := by
    have h1 : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : (M + 1 : ℝ) = ((M + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h2]
    calc (M : ℝ) ^ 4 * ((M + 1 : ℕ) : ℝ) ^ 8
        ≤ ((M + 1 : ℕ) : ℝ) ^ 4 * ((M + 1 : ℕ) : ℝ) ^ 8 := by gcongr
      _ = ((M + 1 : ℕ) : ℝ) ^ 12 := by ring
  have hrpos : 0 < r ^ M := pow_pos (by linarith) M
  calc 4 * (M : ℝ) ^ 4 * (M + 1 : ℝ) ^ 8 * (1 / r ^ M)
      = 4 * ((M : ℝ) ^ 4 * (M + 1 : ℝ) ^ 8 / r ^ M) := by ring
    _ ≤ 4 * (((M + 1 : ℕ) : ℝ) ^ 12 / r ^ M) := by gcongr

end Proof

/--
For infinitely many $n$ there is a cubic graph on $n$ vertices with pathwidth at least
$0.082n$ [FH06].
-/
theorem cubic_pathwidth.variants.lower_bound :
    ∃ᶠ n : ℕ in atTop, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧ (0.082 : ℝ) * n ≤ pathwidth G := by
  have hev : ∀ᶠ M : ℕ in atTop,
      4 * (M : ℝ) ^ 4 * (M + 1 : ℝ) ^ 8 * ((2 : ℝ) / 3) ^ ((M : ℝ) / 12) < 1 :=
    (tendsto_bad_bound.eventually (gt_mem_nhds zero_lt_one))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  rw [Filter.frequently_atTop]
  intro N
  let M := max (max M₀ N) 400
  refine ⟨2 * M, by omega, ?_⟩
  have hM4 : 4 ≤ M := by omega
  have hM_ge : M₀ ≤ M := le_trans (le_max_left M₀ N) (le_max_left _ 400)
  have hbound : (M + 1 : ℝ) ^ 8 * ((2 : ℝ) / 3) ^ ((M : ℝ) / 12) < 1 / (4 * (M : ℝ) ^ 4) := by
    have h1 := hM₀ M hM_ge
    have hpos : (0 : ℝ) < 4 * (M : ℝ) ^ 4 := by
      have : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      positivity
    rw [lt_div_iff₀ hpos]
    linarith
  obtain ⟨π₁, π₂, π₃, hpd, hnocut⟩ := exists_good_triple_large M hM4 hbound
  let e : Fin (2 * M) ≃ Fin M ⊕ Fin M :=
    (finCongr (two_mul M)).trans finSumFinEquiv.symm
  classical
  let G : SimpleGraph (Fin (2 * M)) := (bipGraph π₁ π₂ π₃).comap e
  refine ⟨G, inferInstance, ?_, ?_⟩
  · -- G is 3-regular
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : (G.neighborFinset u).card = ((bipGraph π₁ π₂ π₃).neighborFinset (e u)).card := by
      refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
      · intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv ⊢
        exact hv
      · intro v₁ _ v₂ _ h; exact e.injective h
      · intro w hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        simpa [G, SimpleGraph.comap_adj] using hw
    rw [hbij, SimpleGraph.card_neighborFinset_eq_degree]
    exact bipGraph_isRegularOfDegree_three hpd (e u)
  · -- (0.082 : ℝ) * (2 * M) ≤ pathwidth G
    have hne_pw : {k | PathwidthLE G k}.Nonempty := by
      refine ⟨2 * M, 1, fun _ => Finset.univ, fun _ => ⟨0, Finset.mem_univ _⟩,
        fun _ _ _ => ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩,
        fun _ _ _ _ _ _ _ _ => Finset.mem_univ _, fun _ => by simp⟩
    have hge_k : M / 6 ≤ pathwidth G := by
      apply le_csInf hne_pw
      intro k hk
      by_contra hlt
      push Not at hlt
      have hk1 : k + 1 ≤ M / 6 := hlt
      have hpw_bip : PathwidthLE (bipGraph π₁ π₂ π₃) k := pathwidthLE_comap (bipGraph π₁ π₂ π₃) e k hk
      have hcard_sum : Fintype.card (Fin M ⊕ Fin M) = 2 * M := by
        rw [Fintype.card_sum, Fintype.card_fin]; omega
      obtain ⟨V₁, hVlo, hVhi, hVcut⟩ := exists_balanced_cut_of_pathwidthLE (bipGraph π₁ π₂ π₃)
        (bipGraph_isRegularOfDegree_three hpd) hcard_sum hpw_bip (by omega)
      let A_L := Finset.univ.filter (fun x : Fin M => Sum.inl x ∈ V₁)
      let A_R := Finset.univ.filter (fun y : Fin M => Sum.inr y ∈ V₁)
      have hVcard : V₁.card = A_L.card + A_R.card := by
        have h1 : V₁ = A_L.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A_R.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext u
          cases u with
          | inl x => simp [A_L]
          | inr y => simp [A_R]
        have hdisj : Disjoint (A_L.map ⟨Sum.inl, Sum.inl_injective⟩) (A_R.map ⟨Sum.inr, Sum.inr_injective⟩) := by
          rw [Finset.disjoint_left]
          intro u h1 h2
          rcases Finset.mem_map.mp h1 with ⟨x, _, rfl⟩
          rcases Finset.mem_map.mp h2 with ⟨y, _, hy⟩
          exact Sum.inl_ne_inr hy.symm
        rw [h1, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      have hcut_eq := edgeCut_bipGraph_eq hpd V₁
      change edgeCut (bipGraph π₁ π₂ π₃) V₁ = permCut π₁ A_L A_R + permCut π₂ A_L A_R + permCut π₃ A_L A_R at hcut_eq
      have hstrict := hnocut A_L A_R (by omega) (by omega)
      omega
    have hM_bound : (0.082 : ℝ) * ((2 * M : ℕ) : ℝ) ≤ (M / 6 : ℕ) := by
      have h1 : M - 5 ≤ 6 * (M / 6) := by omega
      have h1r : (M : ℝ) - 5 ≤ 6 * ((M / 6 : ℕ) : ℝ) := by
        have h2 : M ≤ 6 * (M / 6) + 5 := by omega
        have h2r : (M : ℝ) ≤ 6 * ((M / 6 : ℕ) : ℝ) + 5 := by exact_mod_cast h2
        linarith
      have hM400 : (400 : ℝ) ≤ M := by exact_mod_cast (le_max_right (max M₀ N) 400)
      push_cast
      linarith
    exact hM_bound.trans (Nat.cast_le.mpr hge_k)

end CubicPathwidth
