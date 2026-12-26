module

public import MatchoidFPT.Exact
public import MatchoidFPT.Analysis

@[expose] public section

namespace MatchoidFPT

/-!
# Completion with the reserve set (Lemma 6.7)

`completion`: if `A ⊆ C₀`, the sets `R` and `T` avoid `C₀`, and `A ∪ R ∪ T` is feasible of
size `k`, then some `Y ⊆ C₀ \ A` makes `A ∪ R ∪ Y` feasible of size `k` with
`f(A ∪ R ∪ Y) ≥ (1 - 1/λ) f(A ∪ R)`. The proof replaces `T` by `λ` pairwise disjoint sets
`Y¹, …, Y^λ ⊆ C₀` (Lemma 4.7(i) with `ν = 1`, applied in `𝕄_{∅,k}`), and then picks the best of them.
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} [Fintype α] {l : ℕ} {MM : Matchoid α l}

section Complete

/-- The distribution concentrated on one profile. -/
def Dist.point (P : Profile MM) : Dist MM where
  ι := Unit
  p := fun _ => 1
  nonneg := fun _ => zero_le_one
  sum_one := by simp
  Z := fun _ => P

lemma Dist.point_blocks {P : Profile MM} {x : α} (h : (Dist.point P).prob x ≤ 1 / 2) :
    ¬ P.Blocks x := by
  intro hb
  simp only [Dist.prob, Dist.point, hb, if_true, Finset.sum_const] at h
  change ((Finset.univ : Finset Unit).card • (1 : ℝ)) ≤ 1 / 2 at h
  simp at h
  norm_num at h

lemma feasible_iff_res0 {k : ℕ} {S : Finset α} (hS : S.card ≤ k)
    (hU : ∀ x ∈ S, MM.Addable ∅ x) :
    (MM.residual ∅ MM.feasible_empty k).Feasible S ↔ MM.Feasible S := by
  rw [residual_feasible_iff ∅ MM.feasible_empty k hU hS, empty_union]

lemma addable_empty_of_feasible {S : Finset α} (h : MM.Feasible S) {x : α} (hx : x ∈ S) :
    MM.Addable ∅ x :=
  addable_of_feasible_union (by rwa [empty_union]) (disjoint_empty_left _) hx

variable (q k lam : ℕ)

/-- One swap: an element `o ∉ B` of a feasible set `X` with `|X| ≤ k` can be replaced by an
element of `C₀ \ B`, provided `X ∩ C₀ ⊆ B` and `|B| < kλ`. -/
lemma swap_step {t : ℕ} (ht : MM.FreqLe' t) (hq : (t + 1) * k + k * lam ≤ q) (hq1 : 1 ≤ q) (hk : 1 ≤ k)
    {X B : Finset α} (hX : MM.Feasible X) (hXk : X.card ≤ k) {o : α} (ho : o ∈ X)
    (hoB : o ∉ B) (hXB : X ∩ MM.reserve q k ⊆ B) (hB : B.card < k * lam) :
    ∃ y ∈ MM.reserve q k, y ∉ B ∧ MM.Feasible (insert y (X.erase o)) := by
  set M0 := MM.residual ∅ MM.feasible_empty k
  have hXU : ∀ x ∈ X, MM.Addable ∅ x := fun x hx => addable_empty_of_feasible hX hx
  have hX0 : M0.Feasible X := (feasible_iff_res0 hXk hXU).mpr hX
  have hE : M0.Feasible (X.erase o) := hX0.subset (erase_subset _ _)
  have hoE : o ∉ X.erase o := fun h => (mem_erase.mp h).1 rfl
  have hL : M0.Loopless := residual_loopless ∅ MM.feasible_empty hk
  have hcand : M0.IsCand q (univ.filter fun x => MM.Addable ∅ x) (fun _ => 0) (MM.reserve q k) :=
    rep_isCand hL (residual_rankLe ∅ MM.feasible_empty k) q _ _
  obtain ⟨y, hyC, hyB, -, hy⟩ := extend_i hL (residual_freqLe ∅ MM.feasible_empty k ht)
    (ν := 1) (by simpa using hq) hcand (mem_filter.mpr ⟨mem_univ _, hXU o ho⟩) hoB hB.le
    (fun _ => X.erase o) (fun _ => ⟨hE, (card_erase_le).trans hXk, by
      rintro (h | h)
      · exact hoE h
      · exact h (by rwa [insert_erase ho])⟩)
  refine ⟨y, hyC, hyB, ?_⟩
  have hyX : y ∉ X := fun h => hyB (hXB (mem_inter.mpr ⟨h, hyC⟩))
  have hyE : y ∉ X.erase o := fun h => hyX (mem_of_mem_erase h)
  have h1 : M0.Feasible (insert y (X.erase o)) := by
    by_contra hc; exact hy 0 (Or.inr hc)
  have hyU : MM.Addable ∅ y := (mem_filter.mp (rep'_subset _ _ _ _ hyC)).2
  refine (feasible_iff_res0 ?_ ?_).mp h1
  · rw [card_insert_of_notMem hyE, card_erase_of_mem ho]; omega
  · intro x hx
    rcases mem_insert.mp hx with h | h
    · rw [h]; exact hyU
    · exact hXU x (mem_of_mem_erase h)

/-- Replacing a set `T ⊆ X` that avoids `C₀` by a set `Y ⊆ C₀ \ B₀` of the same size. -/
lemma swap_many {t : ℕ} (ht : MM.FreqLe' t) (hq : (t + 1) * k + k * lam ≤ q) (hq1 : 1 ≤ q) (hk : 1 ≤ k)
    {X B0 : Finset α} (hX : MM.Feasible X) (hXk : X.card ≤ k)
    (hB0 : B0 ⊆ MM.reserve q k) (hXB : X ∩ MM.reserve q k ⊆ B0) :
    ∀ T : Finset α, T ⊆ X → Disjoint T (MM.reserve q k) → B0.card + T.card ≤ k * lam →
      ∃ Y ⊆ MM.reserve q k, Disjoint Y B0 ∧ Y.card = T.card ∧ MM.Feasible ((X \ T) ∪ Y) := by
  set C0 := MM.reserve q k
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ _ _; exact ⟨∅, empty_subset _, disjoint_empty_left _, rfl, by simpa using hX⟩
  | @insert o T' hoT' ih =>
    intro hT hTC hcard
    have hT' : T' ⊆ X := (subset_insert _ _).trans hT
    rw [card_insert_of_notMem hoT'] at hcard
    obtain ⟨Y', hY'C, hY'B, hY'card, hY'f⟩ :=
      ih hT' (disjoint_of_subset_left (subset_insert _ _) hTC) (by omega)
    have hoX : o ∈ X := hT (mem_insert_self _ _)
    have hoC : o ∉ C0 := disjoint_left.mp hTC (mem_insert_self _ _)
    set X1 := (X \ T') ∪ Y'
    have hoX1 : o ∈ X1 := mem_union_left _ (mem_sdiff.mpr ⟨hoX, hoT'⟩)
    have hX1k : X1.card ≤ k := by
      calc X1.card ≤ (X \ T').card + Y'.card := card_union_le _ _
        _ = X.card := by rw [card_sdiff_of_subset hT', hY'card]; have := card_le_card hT'; omega
        _ ≤ k := hXk
    have hX1B : X1 ∩ C0 ⊆ B0 ∪ Y' := by
      intro x hx
      obtain ⟨hx1, hxC⟩ := mem_inter.mp hx
      rcases mem_union.mp hx1 with h | h
      · exact mem_union_left _ (hXB (mem_inter.mpr ⟨(mem_sdiff.mp h).1, hxC⟩))
      · exact mem_union_right _ h
    have hBcard : (B0 ∪ Y').card < k * lam := by
      calc (B0 ∪ Y').card ≤ B0.card + Y'.card := card_union_le _ _
        _ < k * lam := by omega
    have hoB : o ∉ B0 ∪ Y' := fun h => hoC ((union_subset hB0 hY'C) h)
    obtain ⟨y, hyC, hyB, hyf⟩ := swap_step q k lam ht hq hq1 hk hY'f hX1k hoX1 hoB hX1B hBcard
    have hyY' : y ∉ Y' := fun h => hyB (mem_union_right _ h)
    refine ⟨insert y Y', insert_subset hyC hY'C, ?_, ?_, ?_⟩
    · exact disjoint_insert_left.mpr ⟨fun h => hyB (mem_union_left _ h), hY'B⟩
    · rw [card_insert_of_notMem hyY', card_insert_of_notMem hoT', hY'card]
    · have hoY' : o ∉ Y' := fun h => hoC (hY'C h)
      have e : insert y (X1.erase o) = (X \ insert o T') ∪ insert y Y' := by
        ext x
        simp only [X1, mem_insert, mem_erase, mem_union, mem_sdiff]
        constructor
        · rintro (h | ⟨hxo, (⟨hxX, hxT⟩ | hxY)⟩)
          · exact Or.inr (Or.inl h)
          · exact Or.inl ⟨hxX, by tauto⟩
          · exact Or.inr (Or.inr hxY)
        · rintro (⟨hxX, hxT⟩ | h | hxY)
          · exact Or.inr ⟨by tauto, Or.inl ⟨hxX, by tauto⟩⟩
          · exact Or.inl h
          · exact Or.inr ⟨fun h => hoY' (h ▸ hxY), Or.inr hxY⟩
      rw [← e]; exact hyf

/-- For pairwise disjoint sets, `∑_{i<r} g(Yᵢ) ≥ g(⋃ Yᵢ) + (r - 1) g(∅)`. -/
lemma sum_disjoint_ge {g : Finset α → ℝ} (hg : Submodular g) (Ys : ℕ → Finset α) :
    ∀ r : ℕ, (∀ i < r, ∀ j < r, i ≠ j → Disjoint (Ys i) (Ys j)) →
      g ((range r).biUnion Ys) + r * g ∅ ≤ ∑ i ∈ range r, g (Ys i) + g ∅
  | 0, _ => by simp
  | r + 1, hdis => by
    have ih := sum_disjoint_ge hg Ys r fun i hi j hj hij => hdis i (by omega) j (by omega) hij
    have hD : Disjoint ((range r).biUnion Ys) (Ys r) := by
      rw [disjoint_biUnion_left]
      intro i hi
      exact hdis i (by simp at hi; omega) r (by omega) (by simp at hi; omega)
    have hs := hg ((range r).biUnion Ys) (Ys r)
    rw [disjoint_iff_inter_eq_empty.mp hD] at hs
    rw [sum_range_succ, range_add_one, biUnion_insert, union_comm]
    push_cast
    linarith

/-- **Lemma 6.7** (completion). -/
theorem completion {t : ℕ} (ht : MM.FreqLe' t) (hq : (t + 1) * k + k * lam ≤ q) (hq1 : 1 ≤ q)
    (hk : 1 ≤ k) (hlam : 1 ≤ lam) {f : Finset α → ℝ} (hf : Submodular f) (hf0 : ∀ S, 0 ≤ f S)
    {A R T : Finset α} (hA : A ⊆ MM.reserve q k) (hR : Disjoint R (MM.reserve q k))
    (hT : Disjoint T (MM.reserve q k)) (hRT : Disjoint R T)
    (hfeas : MM.Feasible (A ∪ R ∪ T)) (hcard : (A ∪ R ∪ T).card = k) :
    ∃ Y ⊆ MM.reserve q k \ A, MM.Feasible (A ∪ R ∪ Y) ∧ (A ∪ R ∪ Y).card = k ∧
      (1 - 1 / (lam : ℝ)) * f (A ∪ R) ≤ f (A ∪ R ∪ Y) := by
  set C0 := MM.reserve q k
  set X := A ∪ R ∪ T
  have hAR : Disjoint A R := disjoint_of_subset_left hA (disjoint_comm.mp hR)
  have hAT : Disjoint A T := disjoint_of_subset_left hA (disjoint_comm.mp hT)
  have hART : Disjoint (A ∪ R) T := disjoint_union_left.mpr ⟨hAT, hRT⟩
  have hXk : X.card ≤ k := hcard.le
  have hcardX : A.card + R.card + T.card = k := by
    rw [← hcard, card_union_of_disjoint hART, card_union_of_disjoint hAR]
  have hXC : ∀ B0, A ⊆ B0 → X ∩ C0 ⊆ B0 := by
    intro B0 hAB x hx
    obtain ⟨hxX, hxC⟩ := mem_inter.mp hx
    rcases mem_union.mp hxX with h | h
    · rcases mem_union.mp h with h | h
      · exact hAB h
      · exact absurd hxC (disjoint_left.mp hR h)
    · exact absurd hxC (disjoint_left.mp hT h)
  have hXT : X \ T = A ∪ R := by
    simp only [X]
    rw [union_sdiff_right, sdiff_eq_self_of_disjoint hART]
  have hTX : T ⊆ X := subset_union_right
  -- `λ` pairwise disjoint replacements
  have build : ∀ r ≤ lam, ∃ Ys : ℕ → Finset α, (∀ i < r, Ys i ⊆ C0 ∧ Disjoint (Ys i) A ∧
      (Ys i).card = T.card ∧ MM.Feasible ((A ∪ R) ∪ Ys i)) ∧
      ∀ i < r, ∀ j < r, i ≠ j → Disjoint (Ys i) (Ys j) := by
    intro r
    induction r with
    | zero => intro _; exact ⟨fun _ => ∅, by simp, by simp⟩
    | succ r ih =>
      intro hr
      obtain ⟨Ys, hY, hYd⟩ := ih (by omega)
      set B0 := A ∪ (range r).biUnion Ys
      have hB0C : B0 ⊆ C0 := union_subset hA (biUnion_subset.mpr fun i hi =>
        (hY i (by simpa using hi)).1)
      have hB0card : B0.card + T.card ≤ k * lam := by
        have h1 : ((range r).biUnion Ys).card ≤ r * T.card := by
          calc ((range r).biUnion Ys).card ≤ ∑ i ∈ range r, (Ys i).card := card_biUnion_le
            _ = ∑ i ∈ range r, T.card := sum_congr rfl fun i hi => (hY i (by simpa using hi)).2.2.1
            _ = r * T.card := by rw [sum_const, card_range, smul_eq_mul]
        have h2 : B0.card ≤ A.card + r * T.card := (card_union_le _ _).trans (by omega)
        have h3 : (r + 1) * T.card ≤ lam * T.card := Nat.mul_le_mul_right _ hr
        have h4 : A.card ≤ lam * A.card := Nat.le_mul_of_pos_left _ hlam
        have h5 : lam * A.card + lam * T.card ≤ k * lam := by
          rw [← mul_add, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
        nlinarith
      obtain ⟨Y, hYC, hYB, hYcard, hYf⟩ := swap_many q k lam ht hq hq1 hk hfeas hXk hB0C
        (hXC B0 subset_union_left) T hTX hT hB0card
      rw [hXT] at hYf
      refine ⟨fun i => if i = r then Y else Ys i, ?_, ?_⟩
      · intro i hi
        by_cases hir : i = r
        · simp only [hir, if_true]
          exact ⟨hYC, disjoint_of_subset_right subset_union_left hYB, hYcard, hYf⟩
        · simp only [hir, if_false]; exact hY i (by omega)
      · intro i hi j hj hij
        have hYi : ∀ i < r, Disjoint Y (Ys i) := fun i hi =>
          disjoint_of_subset_right (subset_union_right.trans' (subset_biUnion_of_mem Ys
            (mem_range.mpr hi))) hYB
        by_cases hir : i = r <;> by_cases hjr : j = r <;> simp only [hir, hjr, if_true, if_false]
        · omega
        · exact hYi j (by omega)
        · exact disjoint_comm.mp (hYi i (by omega))
        · exact hYd i (by omega) j (by omega) hij
  obtain ⟨Ys, hY, hYd⟩ := build lam le_rfl
  -- the best replacement
  set g : Finset α → ℝ := fun S => f ((A ∪ R) ∪ S)
  have hsum := sum_disjoint_ge (submodular_union_left hf (A ∪ R)) Ys lam hYd
  have hne : (range lam).Nonempty := nonempty_range_iff.mpr (by omega)
  obtain ⟨r, hr, hmax⟩ := exists_max_image (range lam) (fun i => g (Ys i)) hne
  have hr' : r < lam := mem_range.mp hr
  have hsum_le : ∑ i ∈ range lam, g (Ys i) ≤ lam * g (Ys r) := by
    calc ∑ i ∈ range lam, g (Ys i) ≤ ∑ _i ∈ range lam, g (Ys r) := sum_le_sum hmax
      _ = lam * g (Ys r) := by rw [sum_const, card_range, nsmul_eq_mul]
  have hg0 : g ∅ = f (A ∪ R) := by simp [g]
  have hgU := hf0 ((A ∪ R) ∪ (range lam).biUnion Ys)
  have hl : (0 : ℝ) < lam := by exact_mod_cast hlam
  obtain ⟨hYC, hYA, hYcard, hYf⟩ := hY r hr'
  refine ⟨Ys r, subset_sdiff.mpr ⟨hYC, hYA⟩, hYf, ?_, ?_⟩
  · have hYR : Disjoint (A ∪ R) (Ys r) := disjoint_union_left.mpr
      ⟨disjoint_comm.mp hYA, disjoint_of_subset_right hYC hR⟩
    rw [card_union_of_disjoint hYR, card_union_of_disjoint hAR, hYcard]; exact hcardX
  · have key : ((lam : ℝ) - 1) * f (A ∪ R) ≤ lam * f (A ∪ R ∪ Ys r) := by
      have : g ((range lam).biUnion Ys) + lam * g ∅ ≤ lam * g (Ys r) + g ∅ := hsum.trans
        (by linarith)
      simp only [g] at this hg0 ⊢
      simp only [union_empty] at this
      nlinarith
    rw [show (1 - 1 / (lam : ℝ)) * f (A ∪ R) = ((lam - 1) * f (A ∪ R)) / lam by field_simp]
    rw [div_le_iff₀ hl]; linarith

end Complete

end Matchoid

end

end MatchoidFPT
