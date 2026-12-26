module

public import Mathlib
public import MatchoidFPT.Defs

@[expose] public section

namespace MatchoidFPT

open Finset

variable {α : Type*} [DecidableEq α]

/-- Diminishing returns: marginals shrink as the base set grows. -/
theorem marginal_antitone {f : Finset α → ℝ} (hf : Submodular f)
    {A B : Finset α} (hAB : A ⊆ B) {x : α} (hx : x ∉ B) :
    marginal f x B ≤ marginal f x A := by
  have h := hf (insert x A) B
  have hu : insert x A ∪ B = insert x B := by
    ext y; simp only [mem_union, mem_insert]; constructor
    · rintro ((rfl | hy) | hy)
      · exact Or.inl rfl
      · exact Or.inr (hAB hy)
      · exact Or.inr hy
    · rintro (rfl | hy)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hy
  have hi : insert x A ∩ B = A := by
    ext y; simp only [mem_inter, mem_insert]; constructor
    · rintro ⟨rfl | h, h'⟩
      · exact absurd h' hx
      · exact h
    · intro h; exact ⟨Or.inr h, hAB h⟩
  rw [hu, hi] at h
  unfold marginal
  linarith

/-- The basic inequality `f (A ∪ B) ≤ f A + ∑_{b ∈ B} f_A(b)`. -/
theorem le_add_sum_marginal {f : Finset α → ℝ} (hf : Submodular f) (A B : Finset α) :
    f (A ∪ B) ≤ f A + ∑ b ∈ B, marginal f b A := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert b B hb ih =>
    rw [sum_insert hb]
    have h1 : A ∪ insert b B = insert b (A ∪ B) := by
      ext y; simp only [mem_union, mem_insert]; tauto
    rw [h1]
    by_cases hbAB : b ∈ A ∪ B
    · have hbA : b ∈ A := by
        rcases mem_union.mp hbAB with h | h
        · exact h
        · exact absurd h hb
      have h0 : marginal f b A = 0 := by simp [marginal, insert_eq_of_mem hbA]
      rw [insert_eq_of_mem hbAB, h0]
      linarith
    · have hm := marginal_antitone hf subset_union_left hbAB
      unfold marginal at hm ih ⊢
      linarith

end MatchoidFPT
