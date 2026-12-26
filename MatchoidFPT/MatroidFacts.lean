module

public import Mathlib

@[expose] public section

/-! Matroid facts used in the paper (facts (i)-(iv) of the preliminaries, in the
form we need them). -/

namespace Matroid

variable {α : Type*} {M : Matroid α}

/-- Intersections of closures are closed (fact (i) for flats `cl A`, `cl B`). -/
lemma closure_inter_closure (M : Matroid α) (A B : Set α) :
    M.closure (M.closure A ∩ M.closure B) = M.closure A ∩ M.closure B := by
  apply Set.Subset.antisymm
  · refine Set.subset_inter ?_ ?_
    · simpa using M.closure_subset_closure (Set.inter_subset_left (s := M.closure A))
    · simpa using M.closure_subset_closure (Set.inter_subset_right (t := M.closure B))
  · exact M.subset_closure _
      ((Set.inter_subset_left).trans (M.closure_subset_ground A))

/-- The independent finsets of a matroid of finite rank: an independent set that is
contained in the closure of a finite independent set is finite. -/
lemma Indep.finite_of_subset_closure {I : Set α} {Z : Finset α} (hI : M.Indep I)
    (hIZ : I ⊆ M.closure Z) : I.Finite := by
  have h1 := hI.encard_le_eRk_of_subset hIZ
  rw [eRk_closure_eq] at h1
  have h2 : M.eRk (Z : Set α) ≤ (Z : Set α).encard := M.eRk_le_encard _
  have : I.encard < ⊤ := lt_of_le_of_lt (h1.trans h2) (by simp)
  exact Set.encard_lt_top_iff.mp this

/-- Lemma 2.3 (restriction), single-matroid part: for independent `Z` and a flat
`cl J`, there is an independent `I` with `cl I = cl Z ∩ cl J` and `|I| ≤ |Z|`. -/
lemma exists_indep_closure_eq_inter (M : Matroid α) {Z : Finset α} (hZ : M.Indep Z)
    (J : Set α) :
    ∃ I : Finset α, M.Indep I ∧ M.closure I = M.closure Z ∩ M.closure J ∧
      (I : Set α) ⊆ M.closure Z ∧ I.card ≤ Z.card := by
  set Y := M.closure Z ∩ M.closure J
  have hYE : Y ⊆ M.E := Set.inter_subset_left.trans (M.closure_subset_ground _)
  obtain ⟨I, hI⟩ := M.exists_isBasis Y hYE
  have hIY : I ⊆ M.closure Z := hI.subset.trans Set.inter_subset_left
  have hfin : I.Finite := hI.indep.finite_of_subset_closure hIY
  refine ⟨hfin.toFinset, by simpa using hI.indep, ?_, by simpa using hIY, ?_⟩
  · rw [Set.Finite.coe_toFinset, hI.closure_eq_closure, closure_inter_closure]
  · have h1 := hI.indep.encard_le_eRk_of_subset hIY
    rw [eRk_closure_eq, hZ.eRk_eq_encard, hfin.encard_eq_coe_toFinset_card,
      Set.encard_coe_eq_coe_finsetCard] at h1
    exact_mod_cast h1

/-- Facts (ii)+(iii): a proper subflat of `cl J` spanned by an independent set has
smaller rank. -/
lemma card_lt_of_closure_ssubset (M : Matroid α) {I J : Finset α} (hI : M.Indep I)
    (hJ : M.Indep J) (hIJ : (I : Set α) ⊆ M.closure J) {c : α} (hcJ : c ∈ M.closure J)
    (hcI : c ∉ M.closure I) : I.card < J.card := by
  by_contra hlt
  push Not at hlt
  have hle : M.eRk (M.closure J) ≤ M.eRk I := by
    rw [eRk_closure_eq, hJ.eRk_eq_encard, hI.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard,
      Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hlt
  have hB := hI.isBasis_of_eRk_ge I.finite_toSet hIJ hle (M.closure_subset_ground _)
  have := hB.closure_eq_closure
  rw [closure_closure] at this
  exact hcI (this ▸ hcJ)

end Matroid
