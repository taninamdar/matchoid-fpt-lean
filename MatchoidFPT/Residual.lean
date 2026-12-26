module

public import MatchoidFPT.RepSet

@[expose] public section

namespace MatchoidFPT

/-!
# Feasible sets, traces, and the residual matchoid `𝕄_{A,s}`

* `Matchoid.feasible_insert_iff`: Observation 2.2.
* `Matchoid.trace_size_le`: the trace of `S` has size at most `t |S|`.
* `Matchoid.residual`: the residual matchoid (contract `A ∩ E_a`, truncate to rank `s`,
  restrict to `U_A`), built directly from independence axioms.
* `Matchoid.residual_feasible_iff`: for `S ⊆ U_A` with `|S| ≤ s`, `S` is feasible in
  `𝕄_{A,s}` iff `A ∪ S` is feasible.
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} {l : ℕ} (MM : Matchoid α l)

variable {MM}

lemma Feasible.subset {S T : Finset α} (hS : MM.Feasible S) (hTS : T ⊆ S) : MM.Feasible T :=
  Indep.subset hS (by exact_mod_cast hTS)

/-- The trace `𝒵(S) = (S ∩ E_1, …, S ∩ E_ℓ)` of a feasible set. -/
def trace (S : Finset α) (hS : MM.Feasible S) : Profile MM :=
  ⟨fun a => S.filter (· ∈ (MM.M a).E), fun a => by
    have := hS a
    convert this using 1
    ext x; simp⟩

lemma coe_trace_Z (S : Finset α) (hS : MM.Feasible S) (a : Fin l) :
    (((trace S hS).Z a : Finset α) : Set α) = (S : Set α) ∩ (MM.M a).E := by
  ext x; simp [trace]

/-- **Observation 2.2.** For feasible `S` and `x ∉ S`, `S + x` is feasible iff the trace
of `S` does not block `x`. -/
theorem feasible_insert_iff {S : Finset α} (hS : MM.Feasible S) {x : α} (hx : x ∉ S) :
    MM.Feasible (insert x S) ↔ ¬ (trace S hS).Blocks x := by
  unfold Feasible Matchoid.Indep Profile.Blocks
  push Not
  refine forall_congr' fun a => ?_
  rw [coe_trace_Z]
  have hI := hS a
  by_cases hxa : x ∈ (MM.M a).E
  · have : ((insert x S : Finset α) : Set α) ∩ (MM.M a).E = insert x ((S : Set α) ∩ (MM.M a).E) := by
      ext y; simp only [coe_insert, Set.mem_inter_iff, Set.mem_insert_iff, mem_coe]
      constructor
      · rintro ⟨rfl | h, h'⟩; exact Or.inl rfl; exact Or.inr ⟨h, h'⟩
      · rintro (rfl | ⟨h, h'⟩); exact ⟨Or.inl rfl, hxa⟩; exact ⟨Or.inr h, h'⟩
    rw [this, hI.insert_indep_iff_of_notMem (fun h => hx (by simpa using h.1))]
    simp [hxa]
  · have : ((insert x S : Finset α) : Set α) ∩ (MM.M a).E = (S : Set α) ∩ (MM.M a).E := by
      ext y; simp only [coe_insert, Set.mem_inter_iff, Set.mem_insert_iff, mem_coe]
      constructor
      · rintro ⟨rfl | h, h'⟩; exact absurd h' hxa; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨Or.inr h, h'⟩
    rw [this]
    exact ⟨fun _ h => hxa ((MM.M a).closure_subset_ground _ h), fun _ => hI⟩

/-- The trace of `S` in a `t`-matchoid has size at most `t |S|`. -/
theorem trace_size_le {t : ℕ} (ht : MM.FreqLe' t) (S : Finset α) (hS : MM.Feasible S) :
    (trace S hS).size ≤ t * S.card := by
  unfold Profile.size trace
  simp only
  calc ∑ a, (S.filter (· ∈ (MM.M a).E)).card
      = ∑ a, ∑ x ∈ S, if x ∈ (MM.M a).E then 1 else 0 := by
        refine sum_congr rfl fun a _ => ?_; rw [card_filter]
    _ = ∑ x ∈ S, ∑ a, if x ∈ (MM.M a).E then 1 else 0 := sum_comm
    _ = ∑ x ∈ S, (univ.filter fun a => x ∈ (MM.M a).E).card := by
        refine sum_congr rfl fun x _ => ?_; rw [card_filter]
    _ ≤ ∑ x ∈ S, t := sum_le_sum fun x _ => ht x
    _ = t * S.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-! ### The residual matchoid -/

variable (MM)

variable {MM}

lemma resMatroid_E (A : Finset α) (hA : MM.Feasible A) (s : ℕ) (a : Fin l) :
    (resMatroid A hA s a).E = MM.resGround A a := rfl

lemma residual_loopless (A : Finset α) (hA : MM.Feasible A) {s : ℕ} (hs : 1 ≤ s) :
    (residual A hA s).Loopless := by
  intro a
  show (resMatroid A hA s a).closure ∅ = ∅
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hxE : x ∈ (resMatroid A hA s a).E := (resMatroid A hA s a).closure_subset_ground _ hx
  have hind : (resMatroid A hA s a).Indep {x} := by
    rw [resMatroid_indep_iff]
    rw [resMatroid_E] at hxE
    refine ⟨by simpa using hxE, ?_, by simpa using hs⟩
    have h := hxE.2.2 a
    refine h.subset ?_
    intro y hy
    simp only [Set.singleton_union, Set.mem_insert_iff, Set.mem_inter_iff, mem_coe] at hy
    simp only [coe_insert, Set.mem_inter_iff, Set.mem_insert_iff, mem_coe]
    rcases hy with rfl | ⟨h1, h2⟩
    · exact ⟨Or.inl rfl, hxE.1⟩
    · exact ⟨Or.inr h1, h2⟩
  have := (resMatroid A hA s a).empty_indep.insert_indep_iff_of_notMem
    (Set.notMem_empty x) |>.mp (by simpa using hind)
  exact this.2 (by simpa using hx)

lemma residual_rankLe (A : Finset α) (hA : MM.Feasible A) (s : ℕ) :
    (residual A hA s).RankLe s := by
  intro a
  obtain ⟨B, hB⟩ := (resMatroid A hA s a).exists_isBase
  change (resMatroid A hA s a).eRank ≤ s
  rw [← hB.encard_eq_eRank]
  exact ((resMatroid_indep_iff A hA s a B).mp hB.indep).2.2

lemma residual_freqLe (A : Finset α) (hA : MM.Feasible A) (s : ℕ) {t : ℕ} (ht : MM.FreqLe' t) :
    (residual A hA s).FreqLe' t := by
  intro x
  refine le_trans (card_le_card ?_) (ht x)
  intro a
  simp only [mem_filter, mem_univ, true_and]
  intro h
  change x ∈ (resMatroid A hA s a).E at h
  rw [resMatroid_E] at h
  exact h.1

/-- For `S ⊆ U_A` with `|S| ≤ s`, `S` is feasible in `𝕄_{A,s}` iff `A ∪ S` is feasible. -/
theorem residual_feasible_iff (A : Finset α) (hA : MM.Feasible A) (s : ℕ) {S : Finset α}
    (hSU : ∀ x ∈ S, MM.Addable A x) (hSs : S.card ≤ s) :
    (residual A hA s).Feasible S ↔ MM.Feasible (A ∪ S) := by
  have hcap : ∀ a, (S : Set α) ∩ (resMatroid A hA s a).E = (S : Set α) ∩ (MM.M a).E := by
    intro a
    rw [resMatroid_E]
    ext x
    simp only [Set.mem_inter_iff, mem_coe, resGround, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hSU x h.1⟩⟩
  have hunion : ∀ a, ((A ∪ S : Finset α) : Set α) ∩ (MM.M a).E =
      ((S : Set α) ∩ (MM.M a).E) ∪ ((A : Set α) ∩ (MM.M a).E) := by
    intro a; ext x; simp only [coe_union, Set.mem_inter_iff, Set.mem_union, mem_coe]; tauto
  unfold Feasible Matchoid.Indep
  refine forall_congr' fun a => ?_
  change (resMatroid A hA s a).Indep ((S : Set α) ∩ (resMatroid A hA s a).E) ↔ _
  rw [hcap, resMatroid_indep_iff, hunion]
  constructor
  · exact fun h => h.2.1
  · intro h
    refine ⟨?_, h, ?_⟩
    · rw [← resMatroid_E (hA := hA) (s := s), ← hcap]
      exact Set.inter_subset_right
    · calc ((S : Set α) ∩ (MM.M a).E).encard ≤ (S : Set α).encard :=
            Set.encard_le_encard Set.inter_subset_left
        _ = S.card := Set.encard_coe_eq_coe_finsetCard S
        _ ≤ s := by exact_mod_cast hSs

lemma addable_of_feasible_union {A S : Finset α} (h : MM.Feasible (A ∪ S)) (hd : Disjoint A S)
    {x : α} (hx : x ∈ S) : MM.Addable A x :=
  ⟨fun hxA => disjoint_left.mp hd hxA hx,
    h.subset (insert_subset (mem_union_right _ hx) subset_union_left)⟩

end Matchoid

end

end MatchoidFPT
