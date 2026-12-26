module

public import MatchoidFPT.NoRestart

@[expose] public section

namespace MatchoidFPT

/-!
# Theorem 1.3(i): monotone objectives, solutions of size exactly `k`, without restarts

The final state of the good branch of `BlankSearch(k)` (`Matchoid.IsFinalM`) is analyzed as in
Section 5, with invariant (I') in place of (I):

* `IsFinalM.progressM`: Lemma 5.3(a), `E[g(R)] ≥ (1 - (λ/(λ+1))^λ) g(O)` for monotone `g`.
* `IsFinalM.infeasible_probM`: Corollary 5.4, `Pr[R infeasible] ≤ sδ`.
* `IsFinalM.extractM`: Lemma 5.5(a), `g(R(J₀)) ≤ λ E[g(R)]` for monotone `g`.
* `Matchoid.theorem_1_3_mono`: Theorem 1.3(i).
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} [Fintype α] {l : ℕ}

section Final

variable {s lam : ℕ} [NeZero s] [NeZero lam] {MM : Matchoid α l} {f : Finset α → ℝ} {d : ℕ}
  {δ : ℝ} {o : Fin s → α} {τ : Fin s → Fin lam → Option α}

variable (MM f d δ) in
/-- The final state `τ` of the good branch of `BlankSearch(s)` in setting (i). -/
def IsFinalM (o : Fin s → α) (τ : Fin s → Fin lam → Option α) : Prop :=
  pre τ (s * lam) = τ ∧ ∀ n < s * lam, MM.PupdM f d δ o τ n

lemma IsFinalM.entry (hF : MM.IsFinalM f d δ o τ) {i : Fin s} {j : Fin lam} {y : α}
    (h : τ i j = some y) :
    MM.Addable ∅ y ∧
      (y = o i ∨ ((∀ a, o a ≠ y) ∧ ∀ i' j', τ i' j' = some y → i' = i ∧ j' = j)) :=
  invM MM f d δ hF.1 hF.2 h

lemma IsFinalM.slot_eq (hF : MM.IsFinalM f d δ o τ) (ho_inj : Function.Injective o)
    {i i' : Fin s} {j j' : Fin lam} {y : α} (h : τ i j = some y) (h' : τ i' j' = some y) :
    i' = i :=
  slot_eqM MM f d δ ho_inj hF.1 hF.2 h h'

lemma IsFinalM.full (hF : MM.IsFinalM f d δ o τ) (i : Fin s) (j : Fin lam) :
    ∃ y, τ i j = some y := by
  obtain ⟨y, hy, -⟩ := hF.2 _ (idx_lt i j)
  obtain ⟨e1, e2⟩ := slot_round_of_idx (lam := lam) i j
  rw [e1, e2] at hy
  exact ⟨y, hy⟩

lemma pre_succ_gen {n : ℕ} (hn : n < s * lam) {y : α}
    (hy : τ (slotOf n) (roundOf s n) = some y) :
    pre τ (n + 1) = upd (pre τ n) (slotOf n) (roundOf s n) y ∧
      pre τ n (slotOf n) (roundOf s n) = none := by
  have hidx := idx_slot_round (lam := lam) (s := s) hn
  refine ⟨?_, pre_apply_ge hidx.ge⟩
  funext i' j'
  rw [upd_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [pre_apply_lt (by omega), hy]
  · simp only [pre]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      have : j'.val * s + i'.val = n := by omega
      rw [← hidx] at this
      exact h ⟨(idx_inj this).1, (idx_inj this).2⟩
    · omega
    · rfl

lemma Vn_succ_gen {n : ℕ} (hn : n < s * lam) {y : α}
    (hy : τ (slotOf n) (roundOf s n) = some y) :
    Vn f ∅ τ (n + 1) - Vn f ∅ τ n = 1 / lam * weight f ∅ (pre τ n) (slotOf n) y := by
  obtain ⟨h1, h2⟩ := pre_succ_gen hn hy
  unfold Vn
  rw [h1]
  exact expect_upd f ∅ _ _ _ y h2

/-- One round of **Lemma 5.3(a)**: `λ (V_{r+1} - V_r) ≥ g(O) - V_{r+1}` for monotone `g`. -/
lemma IsFinalM.round (hF : MM.IsFinalM f d δ o τ) (hf : Submodular f) (hmono : Monotone f)
    (ho_inj : Function.Injective o) {r : ℕ} (hr : r < lam) :
    f (univ.image o) - Vn f ∅ τ ((r + 1) * s) ≤
      lam * (Vn f ∅ τ ((r + 1) * s) - Vn f ∅ τ (r * s)) := by
  have hl : (0 : ℝ) < lam := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne lam)
  set N := (r + 1) * s
  set R' := fun J => Rset (pre τ N) J
  have htel : Vn f ∅ τ N - Vn f ∅ τ (r * s) =
      ∑ i : Fin s, (Vn f ∅ τ (r * s + i.val + 1) - Vn f ∅ τ (r * s + i.val)) := by
    rw [Fin.sum_univ_eq_sum_range (fun m => Vn f ∅ τ (r * s + m + 1) - Vn f ∅ τ (r * s + m))]
    have := sum_range_sub (fun m => Vn f ∅ τ (r * s + m)) s
    simp only [← add_assoc, add_zero] at this
    rw [this]
    simp only [N]; ring_nf
  have hstep : ∀ i : Fin s, 1 / lam * expect (fun J => marginal f (o i) (∅ ∪ R' J)) ≤
      Vn f ∅ τ (r * s + i.val + 1) - Vn f ∅ τ (r * s + i.val) := by
    intro i
    set n := r * s + i.val
    have hn : n < s * lam := by
      have := idx_lt i (⟨r, hr⟩ : Fin lam); simpa [n, mul_comm] using this
    obtain ⟨e1, -⟩ := slot_round_of_idx (s := s) i (⟨r, hr⟩ : Fin lam)
    have e1' : slotOf (s := s) n = i := by simpa [n] using e1
    obtain ⟨y, hy, -, -, hw, -, -⟩ := hF.2 n hn
    rw [Vn_succ_gen hn hy, e1']
    rw [e1'] at hw
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hw) (by positivity)
    unfold weight
    refine expect_mono fun J => ?_
    have hsub : ∅ ∪ Rminus (pre τ n) i J ⊆ ∅ ∪ R' J :=
      union_subset_union (subset_refl _)
        (Rminus_subset_pre (by simp [n, N]; nlinarith [i.isLt]) i J)
    by_cases ho : o i ∈ ∅ ∪ R' J
    · have h0 : marginal f (o i) (∅ ∪ R' J) = 0 := by unfold marginal; rw [insert_eq_of_mem ho, sub_self]
      rw [h0]
      have := hmono (subset_insert (o i) (∅ ∪ Rminus (pre τ n) i J))
      unfold marginal; linarith
    · exact marginal_antitone hf hsub ho
  have hsum : 1 / lam * expect (fun J => ∑ i : Fin s, marginal f (o i) (∅ ∪ R' J)) ≤
      Vn f ∅ τ N - Vn f ∅ τ (r * s) := by
    rw [htel, expect_sum, mul_sum]
    exact sum_le_sum fun i _ => hstep i
  have hle : f (univ.image o) - Vn f ∅ τ N ≤
      expect (fun J => ∑ i : Fin s, marginal f (o i) (∅ ∪ R' J)) := by
    unfold Vn
    rw [← expect_const (s := s) (lam := lam) (f (univ.image o)), ← expect_sub]
    refine expect_mono fun J => ?_
    have h := le_add_sum_marginal hf (∅ ∪ R' J) (univ.image o)
    rw [sum_image (fun a _ b _ h => ho_inj h)] at h
    have hm : f (univ.image o) ≤ f ((∅ ∪ R' J) ∪ univ.image o) :=
      hmono (subset_union_right)
    simp only [R'] at h hm ⊢
    linarith
  have h1 := mul_le_mul_of_nonneg_left hsum hl.le
  rw [← mul_assoc, mul_one_div_cancel hl.ne', one_mul] at h1
  linarith

/-- **Lemma 5.3(a).** `E[g(R)] ≥ (1 - (λ/(λ+1))^λ) g(O)` for monotone `g`. -/
lemma IsFinalM.progressM (hF : MM.IsFinalM f d δ o τ) (hf : Submodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) (ho_inj : Function.Injective o) :
    (1 - ((lam : ℝ) / (lam + 1)) ^ lam) * f (univ.image o) ≤
      expect fun J => f (Rset τ J) := by
  have hL : 0 ≤ f (univ.image o) := hf0.trans (hmono (empty_subset _))
  have hV0 : 0 ≤ Vn f ∅ τ (0 * s) := by
    unfold Vn; simp only [zero_mul, Rset_pre_zero, union_empty]; rw [expect_const]; exact hf0
  have h := recurrence lam (fun r => Vn f ∅ τ (r * s)) _ hL hV0
    (fun r hr => hF.round hf hmono ho_inj hr)
  have e : Vn f ∅ τ (lam * s) = expect fun J => f (Rset τ J) := by
    unfold Vn; rw [mul_comm, hF.1]; simp only [empty_union]
  simpa [e] using h

/-! ### Feasibility -/

lemma IsFinalM.shadow_final (hF : MM.IsFinalM f d δ o τ) (J : Fin s → Fin lam) :
    shadow o (pre τ (s * lam)) J = Rset τ J := by
  rw [hF.1]
  ext x
  simp only [shadow, mem_image, mem_univ, true_and, mem_Rset]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨y, hy⟩ := hF.full a (J a)
    exact ⟨a, by rw [hy, Option.getD_some]⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [ha, Option.getD_some]⟩

/-- **Lemma 5.2(ii)** under (I'). -/
lemma IsFinalM.bad_prob (hF : MM.IsFinalM f d δ o τ) (hδ0 : 0 ≤ δ) {n : ℕ} (hn : n < s * lam) :
    expect (fun J => if MM.badEvent ∅ MM.feasible_empty o τ n J then (1 : ℝ) else 0) ≤
      1 / lam * δ := by
  obtain ⟨y, hy, hyO, -, -, hμ, -⟩ := hF.2 n hn
  set i := slotOf (s := s) n
  set j := roundOf (lam := lam) s n
  obtain ⟨h1, h2⟩ := pre_succ_gen hn hy
  rcases hyO with rfl | ⟨hyO, -⟩
  · -- writing `o_i` does not change the shadow solution
    have hsame : ∀ J, shadow o (pre τ (n + 1)) J = shadow o (pre τ n) J := by
      intro J
      rw [h1, shadow_eq_insert _ i J, shadowMinus_upd, shadow_eq_insert (pre τ n) i J]
      congr 1
      rw [upd_apply]
      by_cases hJ : J i = j
      · rw [if_pos ⟨rfl, hJ⟩, hJ, h2]; rfl
      · rw [if_neg (fun h => hJ h.2)]
    have : (fun J => if MM.badEvent ∅ MM.feasible_empty o τ n J then (1 : ℝ) else 0) =
        fun _ => 0 := by
      funext J
      rw [if_neg]
      rintro ⟨hb1, hb2⟩
      rw [hsame J] at hb2
      exact hb2 hb1
    rw [this, expect_const]
    positivity
  set μ := shadowDist ∅ MM.feasible_empty o (pre τ n) i
  have hind : ∀ J, (if MM.badEvent ∅ MM.feasible_empty o τ n J then (1 : ℝ) else 0) ≤
      if J i = j then (if (μ.Z J).Blocks y then 1 else 0) else 0 := by
    intro J
    by_cases hbad : MM.badEvent ∅ MM.feasible_empty o τ n J
    · obtain ⟨hb1, hb2⟩ := hbad
      rw [h1, shadow_eq_insert _ i J, shadowMinus_upd] at hb2
      rw [shadow_eq_insert _ i J] at hb1
      by_cases hJ : J i = j
      · rw [hJ, upd_apply, if_pos ⟨rfl, rfl⟩, Option.getD_some] at hb2
        rw [hJ, h2, Option.getD_none] at hb1
        have hyB : y ∉ shadowMinus o (pre τ n) i J := by
          intro hyB
          obtain ⟨a, ha, he⟩ := mem_image.mp hyB
          cases hσ : pre τ n a (J a) with
          | none => rw [hσ, Option.getD_none] at he; exact hyO a he
          | some z =>
            rw [hσ, Option.getD_some] at he
            subst he
            rcases (hF.entry hy).2 with he' | ⟨-, hu⟩
            · exact hyO i he'.symm
            · exact (mem_erase.mp ha).1 (hu a (J a) (pre_some hσ)).1
        have hZ : μ.Z J = trace (shadowMinus o (pre τ n) i J)
            (hb1.subset (subset_insert _ _)) := by
          simp only [μ, shadowDist, dif_pos hb1]
        rw [if_pos (show MM.badEvent ∅ MM.feasible_empty o τ n J from
          ⟨by rwa [shadow_eq_insert _ i J, hJ, h2],
          by rwa [h1, shadow_eq_insert _ i J, shadowMinus_upd, hJ, upd_apply,
            if_pos ⟨rfl, rfl⟩]⟩), if_pos hJ, if_pos]
        rw [hZ]
        exact (not_not.mp (mt (feasible_insert_iff _ hyB).mpr hb2))
      · exfalso
        rw [upd_apply, if_neg (fun h => hJ h.2)] at hb2
        exact hb2 hb1
    · rw [if_neg hbad]; split_ifs <;> norm_num
  calc expect (fun J => if MM.badEvent ∅ MM.feasible_empty o τ n J then (1 : ℝ) else 0)
      ≤ expect (fun J => if J i = j then (if (μ.Z J).Blocks y then (1 : ℝ) else 0) else 0) :=
        expect_mono hind
    _ = 1 / lam * expect (fun J => if (μ.Z J).Blocks y then (1 : ℝ) else 0) := by
        refine expect_coord i j _ (fun J v => ?_)
        simp only [μ, shadowDist, shadowMinus_update]
        rfl
    _ = 1 / lam * μ.prob y := by
        congr 1
        rw [expect_eq_sum_mul]
        unfold Dist.prob
        refine sum_congr rfl fun J _ => ?_
        simp only [μ, shadowDist]
        split_ifs <;> simp
    _ ≤ 1 / lam * δ := mul_le_mul_of_nonneg_left hμ (by positivity)

/-- **Corollary 5.4** under (I'). -/
lemma IsFinalM.infeasible_prob (hF : MM.IsFinalM f d δ o τ) (hδ0 : 0 ≤ δ)
    (hO0 : (MM.residual ∅ MM.feasible_empty s).Feasible (univ.image o)) :
    expect (fun J => if (MM.residual ∅ MM.feasible_empty s).Feasible (Rset τ J) then (0 : ℝ)
      else 1) ≤ s * δ := by
  set MR := MM.residual ∅ MM.feasible_empty s
  have hunion : ∀ N J, (if MR.Feasible (shadow o (pre τ N) J) then (0 : ℝ)
      else 1) ≤ ∑ n ∈ range N,
        (if MM.badEvent ∅ MM.feasible_empty o τ n J then (1 : ℝ) else 0) := by
    intro N J
    induction N with
    | zero => rw [shadow_zero, if_pos hO0]; simp
    | succ N ih =>
      rw [sum_range_succ]
      by_cases h : MR.Feasible (shadow o (pre τ N) J)
      · by_cases h' : MR.Feasible (shadow o (pre τ (N + 1)) J)
        · rw [if_pos h']
          exact add_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
            (by split_ifs <;> norm_num)
        · rw [if_neg h', if_pos (show MM.badEvent ∅ MM.feasible_empty o τ N J from ⟨h, h'⟩)]
          have := sum_nonneg fun n (_ : n ∈ range N) =>
            (by split_ifs <;> norm_num :
              (0 : ℝ) ≤ if MM.badEvent ∅ MM.feasible_empty o τ n J then 1 else 0)
          linarith
      · rw [if_neg h] at ih
        have : (if MR.Feasible (shadow o (pre τ (N + 1)) J) then (0 : ℝ) else 1) ≤ 1 := by
          split_ifs <;> norm_num
        have h0 : (0 : ℝ) ≤ if MM.badEvent ∅ MM.feasible_empty o τ N J then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
  calc expect (fun J => if MR.Feasible (Rset τ J) then (0 : ℝ) else 1)
      ≤ expect (fun J => ∑ n ∈ range (s * lam),
          (if MM.badEvent ∅ MM.feasible_empty o τ n J then (1 : ℝ) else 0)) := by
        refine expect_mono fun J => ?_
        have := hunion (s * lam) J
        rwa [hF.shadow_final] at this
    _ = ∑ n ∈ range (s * lam), expect (fun J =>
          (if MM.badEvent ∅ MM.feasible_empty o τ n J then (1 : ℝ) else 0)) := expect_sum _ _
    _ ≤ ∑ n ∈ range (s * lam), 1 / (lam : ℝ) * δ :=
        sum_le_sum fun n hn => hF.bad_prob hδ0 (mem_range.mp hn)
    _ = s * δ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have : (lam : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne lam
        push_cast; field_simp

/-! ### Extraction (Lemma 5.5(a)) -/

/-- **Lemma 5.5(a).** For monotone `g`, every outcome satisfies `g(R(J₀)) ≤ λ E[g(R)]`. -/
lemma IsFinalM.extractM (hF : MM.IsFinalM f d δ o τ) (ho_inj : Function.Injective o)
    (hf : Submodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅) (J0 : Fin s → Fin lam) :
    f (Rset τ J0) ≤ lam * expect fun J => f (Rset τ J) := by
  have hl : (0 : ℝ) < lam := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne lam)
  have hf0' : ∀ S, 0 ≤ f S := fun S => hf0.trans (hmono (empty_subset S))
  have huniq0 : ∀ i j i' j' y, keep0 τ J0 i j = some y → keep0 τ J0 i' j' = some y →
      i' = i ∧ j' = j := by
    intro i j i' j' y h h'
    obtain ⟨h1, rfl⟩ := keep0_some h
    obtain ⟨h1', rfl⟩ := keep0_some h'
    have := hF.slot_eq ho_inj h1 h1'
    subst this
    exact ⟨rfl, rfl⟩
  have hQP : ∀ J, Rset (keep0 τ J0) J ⊆ Rset τ J0 := by
    intro J x hx
    obtain ⟨i, h⟩ := mem_Rset.mp hx
    obtain ⟨h1, h2⟩ := keep0_some h
    exact mem_Rset.mpr ⟨i, h2 ▸ h1⟩
  have hπ : ∀ x ∈ Rset τ J0, 1 / (lam : ℝ) ≤ inclProb (fun _ => 1 / (lam : ℝ) ^ s)
      (Rset (keep0 τ J0)) x ∧ inclProb (fun _ => 1 / (lam : ℝ) ^ s)
      (Rset (keep0 τ J0)) x ≤ 1 / lam := by
    intro x hx
    obtain ⟨i, h⟩ := mem_Rset.mp hx
    have hk : keep0 τ J0 i (J0 i) = some x := by simp [keep0, h]
    rw [(inclProb_Rset _ huniq0 x).2 i (J0 i) hk]
    exact ⟨le_rfl, le_rfl⟩
  have hA' := marginal_lemma (fun _ => 1 / (lam : ℝ) ^ s) (fun _ => by positivity) sum_uniform
    hf hf0' (Rset τ J0) (Rset (keep0 τ J0)) hQP le_rfl hπ
  have hstepA : 1 / lam * f (Rset τ J0) ≤ expect fun J => f (Rset (keep0 τ J0) J) := by
    rw [expect_eq_sum_mul]
    have : 0 ≤ (1 - 1 / (lam : ℝ)) * f ∅ := by
      have : 1 / (lam : ℝ) ≤ 1 := by
        rw [div_le_one hl]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne lam)
      exact mul_nonneg (by linarith) hf0
    linarith
  have hstepB : (expect fun J => f (Rset (keep0 τ J0) J)) ≤ expect fun J => f (Rset τ J) :=
    expect_mono fun J => hmono (Rset_keep0_subset J0 J)
  have : f (Rset τ J0) = lam * (1 / lam * f (Rset τ J0)) := by field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left (hstepA.trans hstepB) hl.le

end Final

/-- **Lemmas 5.2–5.5 combined for setting (i).** The final state of the good branch has an
outcome `J` such that `R(J)` is feasible, has size `s`, and has value at least
`(1 - 1/e - 1/λ) f(O)`. -/
theorem final_mono {s lam : ℕ} [NeZero s] [NeZero lam] (MM : Matchoid α l) (f : Finset α → ℝ)
    (d : ℕ) (δ : ℝ) (hf : Submodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅) (hδ0 : 0 ≤ δ)
    (hδ : (s : ℝ) * δ ≤ 1 / (4 * (lam : ℝ) ^ 2)) (hlam : 2 ≤ lam) (o : Fin s → α)
    (ho_inj : Function.Injective o) (ho_add : ∀ a, MM.Addable ∅ (o a))
    (hO : MM.Feasible (univ.image o)) (τ : Fin s → Fin lam → Option α)
    (hF : MM.IsFinalM f d δ o τ) :
    ∃ J, MM.Feasible (Rset τ J) ∧ (Rset τ J).card = s ∧
      (1 - Real.exp (-1) - 1 / lam) * f (univ.image o) ≤ f (Rset τ J) := by
  have hl : (2 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hl0 : (0 : ℝ) < lam := by linarith
  set MR := MM.residual ∅ MM.feasible_empty s
  have hRadd : ∀ J, ∀ x ∈ Rset τ J, MM.Addable ∅ x := by
    intro J x hx
    obtain ⟨i, h⟩ := mem_Rset.mp hx
    exact (hF.entry h).1
  have hRcard : ∀ J, (Rset τ J).card = s := by
    intro J
    unfold Rset
    rw [card_biUnion]
    · have : ∀ i : Fin s, ((τ i (J i)).toFinset).card = 1 := by
        intro i
        obtain ⟨y, hy⟩ := hF.full i (J i)
        simp [hy]
      rw [sum_congr rfl fun i _ => this i]
      simp
    · intro i _ i' _ hii'
      rw [Function.onFun, disjoint_left]
      intro x hx hx'
      simp only [Option.mem_toFinset, Option.mem_def] at hx hx'
      exact hii' (hF.slot_eq ho_inj hx hx').symm
  have hfeas : ∀ J, MR.Feasible (Rset τ J) ↔ MM.Feasible (Rset τ J) := by
    intro J
    have := residual_feasible_iff ∅ MM.feasible_empty s (hRadd J) (hRcard J).le
    rwa [empty_union] at this
  have hO0 : MR.Feasible (univ.image o) := by
    have := residual_feasible_iff ∅ MM.feasible_empty s (S := univ.image o)
      (fun x hx => by obtain ⟨a, -, rfl⟩ := mem_image.mp hx; exact ho_add a)
      (card_image_le.trans (by simp))
    rw [this, empty_union]; exact hO
  set V := expect fun J => f (Rset τ J)
  have hf0' : ∀ S, 0 ≤ f S := fun S => hf0.trans (hmono (empty_subset S))
  have hV0 : 0 ≤ V := expect_nonneg fun J => hf0' _
  have hprog := hF.progressM hf hmono hf0 ho_inj
  have hratio := ratio_bound lam (by omega)
  have hinf := hF.infeasible_prob hδ0 hO0
  have hext := hF.extractM ho_inj hf hmono hf0
  set X := expect fun J => if MR.Feasible (Rset τ J) then f (Rset τ J) else 0
  have hX : (1 - 1 / (4 * lam)) * V ≤ X := by
    have h1 : V - X = expect fun J =>
        if MR.Feasible (Rset τ J) then 0 else f (Rset τ J) := by
      rw [← expect_sub]; congr 1; funext J; split_ifs <;> ring
    have h2 : (expect fun J => if MR.Feasible (Rset τ J) then (0 : ℝ) else f (Rset τ J)) ≤
        lam * V * expect fun J => if MR.Feasible (Rset τ J) then (0 : ℝ) else 1 := by
      rw [show (lam * V * expect fun J => if MR.Feasible (Rset τ J) then (0 : ℝ) else 1) =
          expect (fun J => lam * V *
            (if MR.Feasible (Rset τ J) then (0 : ℝ) else 1)) by
        rw [expect_eq_sum_mul, expect_eq_sum_mul, mul_sum]
        exact sum_congr rfl fun J _ => by ring]
      refine expect_mono fun J => ?_
      split_ifs
      · simp
      · simpa using hext J
    have h3 : lam * V * (expect fun J => if MR.Feasible (Rset τ J) then (0 : ℝ) else 1) ≤
        lam * V * (1 / (4 * (lam : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (hinf.trans hδ) (by positivity)
    have h4 : (lam : ℝ) * V * (1 / (4 * (lam : ℝ) ^ 2)) = 1 / (4 * lam) * V := by
      field_simp
    linarith
  have hfO := hf0' (univ.image o)
  have hVbound : (1 - Real.exp (-1) - 1 / (2 * lam)) * f (univ.image o) ≤ V := by
    have : (1 - Real.exp (-1) - 1 / (2 * lam)) ≤ 1 - ((lam : ℝ) / (lam + 1)) ^ lam := by
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right this hfO) hprog
  have hc1 : 0 ≤ 1 - 1 / (4 * (lam : ℝ)) := by
    have : 1 / (4 * (lam : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hc : 1 - Real.exp (-1) - 1 / lam ≤
      (1 - 1 / (4 * (lam : ℝ))) * (1 - Real.exp (-1) - 1 / (2 * lam)) := by
    have he := Real.exp_pos (-1)
    have he1 : Real.exp (-1) < 1 := by
      have := Real.exp_neg_one_lt_d9; linarith
    set u := 1 / (lam : ℝ) with hu
    have hu0 : 0 < u := by positivity
    have e4 : 1 / (4 * (lam : ℝ)) = u / 4 := by rw [hu]; field_simp
    have e2 : 1 / (2 * (lam : ℝ)) = u / 2 := by rw [hu]; field_simp
    rw [e4, e2]
    nlinarith [mul_pos hu0 he, mul_pos hu0 hu0]
  have hgoal : (1 - Real.exp (-1) - 1 / lam) * f (univ.image o) ≤ X := by
    have h3 := mul_le_mul_of_nonneg_left hVbound hc1
    have h4 := mul_le_mul_of_nonneg_right hc hfO
    nlinarith
  have hX0 : 0 ≤ X := le_trans (mul_nonneg hc1 hV0) hX
  by_contra hcon
  push Not at hcon
  have hall : ∀ J, MR.Feasible (Rset τ J) → f (Rset τ J) < X := by
    intro J hJ
    by_contra h
    push Not at h
    exact absurd (lt_of_lt_of_le (hcon J ((hfeas J).mp hJ) (hRcard J)) (le_trans hgoal h))
      (lt_irrefl _)
  have hex : ∃ J, MR.Feasible (Rset τ J) := by
    by_contra h
    push Not at h
    have : (expect fun J => if MR.Feasible (Rset τ J) then (0 : ℝ) else 1) = 1 := by
      rw [show (fun J => if MR.Feasible (Rset τ J) then (0 : ℝ) else 1) =
        fun _ => 1 from funext fun J => if_neg (h J)]
      exact expect_const 1
    have h5 : 1 / (4 * (lam : ℝ) ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  obtain ⟨J1, hJ1⟩ := hex
  have hlt : (∑ J, if MR.Feasible (Rset τ J) then f (Rset τ J) else 0) <
      ∑ J, if MR.Feasible (Rset τ J) then X else 0 := by
    refine sum_lt_sum (fun J _ => ?_) ⟨J1, mem_univ _, ?_⟩
    · split_ifs with h
      · exact (hall J h).le
      · exact le_rfl
    · rw [if_pos hJ1, if_pos hJ1]; exact hall J1 hJ1
  have hle : (∑ J : Fin s → Fin lam, if MR.Feasible (Rset τ J) then X else 0) ≤
      ∑ _J : Fin s → Fin lam, X :=
    sum_le_sum fun J _ => by split_ifs <;> linarith
  have hXdef : X * (lam : ℝ) ^ s = ∑ J, if MR.Feasible (Rset τ J)
      then f (Rset τ J) else 0 := by
    simp only [X, expect]; field_simp [lam_pow_pos.ne']
  have hsumX : ∑ _J : Fin s → Fin lam, X = X * (lam : ℝ) ^ s := by
    rw [sum_const, card_univ, nsmul_eq_mul, card_outcomes]; ring
  linarith

section Output

variable (MM : Matchoid α l) (f : Finset α → ℝ) (d : ℕ) (δ : ℝ)

lemma mem_mleaves {s lam : ℕ} (exact : Prop) (τ : Fin s → Fin lam → Option α) (Q : Finset α) :
    Q ∈ MM.mleaves exact τ ↔ (∃ J, Q ⊆ Rset τ J) ∧ MM.Feasible Q ∧ (exact → Q.card = s) := by
  unfold mleaves
  rw [mem_filter]
  simp only [mem_biUnion, mem_univ, true_and, mem_powerset]

/-- Every examined set is feasible, of size exactly `s` if `exact` holds. -/
lemma mfill_spec {s lam : ℕ} [NeZero s] [NeZero lam] (exact : Prop) :
    ∀ (m : ℕ) (τ : Fin s → Fin lam → Option α), ∀ S ∈ MM.mfill f d δ exact m τ,
      MM.Feasible S ∧ (exact → S.card = s)
  | 0, τ, S, hS => ((mem_mleaves MM exact τ S).mp hS).2
  | m + 1, τ, S, hS => by
    rcases mem_union.mp hS with h | h
    · obtain ⟨y, -, hy⟩ := mem_biUnion.mp h
      exact mfill_spec exact m _ S hy
    · exact mfill_spec exact m τ S h

/-- The algorithm of Theorem 1.3(i): a set of maximum value among the sets examined by
`BlankSearch(k)` in setting (i) (`none` if there is none). -/
def algorithmMono (k lam : ℕ) [NeZero k] [NeZero lam] : Option (Finset α) :=
  let T := MM.msearch f d δ True k lam
  if h : T.Nonempty then some (T.exists_max_image f h).choose else none

/-- **Theorem 1.3(i).** Let `𝕄` be a `t`-matchoid (`t ≥ 1`), `f` monotone submodular with
`f(∅) ≥ 0`, `k ≥ 1`, `0 < ε < 1`, `λ = ⌈2/ε⌉`, `d = tk`, `δ = 1/(4kλ²)`. If a feasible set
`O` of size `k` exists, the restart-free algorithm returns a feasible set `S` of size `k`
with `f(S) ≥ (1 - 1/e - ε) f(O)`. -/
theorem theorem_1_3_mono (hf : Submodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅) {t k : ℕ}
    [NeZero k] (ht : MM.FreqLe' t) (ht1 : 1 ≤ t) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (lam : ℕ) (hlam : lam = ⌈2 / ε⌉₊) [NeZero lam] (O : Finset α) (hO : MM.Feasible O)
    (hOk : O.card = k) :
    ∃ S, MM.algorithmMono f (t * k) (1 / (4 * k * (lam : ℝ) ^ 2)) k lam = some S ∧
      MM.Feasible S ∧ S.card = k ∧ (1 - Real.exp (-1) - ε) * f O ≤ f S := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hlamε : 2 / ε ≤ lam := by rw [hlam]; exact Nat.le_ceil _
  have h2ε : (2 : ℝ) < 2 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hlam2 : 2 ≤ lam := by
    have : (2 : ℝ) < lam := lt_of_lt_of_le h2ε hlamε
    exact_mod_cast this.le
  have hlampos : (0 : ℝ) < lam := by positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set δ' : ℝ := 1 / (4 * k * (lam : ℝ) ^ 2)
  have hδ0 : 0 ≤ δ' := by positivity
  have hδ : (k : ℝ) * δ' ≤ 1 / (4 * (lam : ℝ) ^ 2) := by
    simp only [δ']; field_simp; rfl
  have hd0 : 0 < t * k := Nat.mul_pos ht1 hk
  -- the optimal solution as `o : Fin k → α`
  let e := O.equivFin
  let o : Fin k → α := fun a => (e.symm (Fin.cast hOk.symm a)).1
  have ho_inj : Function.Injective o := by
    intro a b h
    have := Subtype.ext h
    simpa using this
  have ho_mem : ∀ a, o a ∈ O := fun a => (e.symm (Fin.cast hOk.symm a)).2
  have hOo : univ.image o = O := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact ho_mem a
    · intro hx
      exact ⟨Fin.cast hOk (e ⟨x, hx⟩), by simp [o]⟩
  have ho_add : ∀ a, MM.Addable ∅ (o a) := fun a =>
    ⟨notMem_empty _, hO.subset (by simp [ho_mem a])⟩
  have hτ0 : pre (fun (_ : Fin k) (_ : Fin lam) => (none : Option α)) (k * lam - k * lam) =
      fun _ _ => none := by
    funext i j; simp [pre]
  obtain ⟨τf, hpre, hP, hsub⟩ := branchM MM f (t * k) δ' ht
    (le_trans (Nat.mul_le_mul_left t (Nat.sub_le k 1)) le_rfl) hd0 hδ0 o ho_inj ho_add True
    (k * lam) le_rfl _ hτ0 (fun n hn => by omega)
  obtain ⟨J, hJF, hJcard, hJval⟩ := final_mono MM f (t * k) δ' hf hmono hf0 hδ0 hδ hlam2 o
    ho_inj ho_add (by rw [hOo]; exact hO) τf ⟨hpre, hP⟩
  rw [hOo] at hJval
  have hε2 : 1 / (lam : ℝ) ≤ ε := by
    rw [div_le_iff₀ hlampos]; rw [div_le_iff₀ hε0] at hlamε; linarith
  have hfO : 0 ≤ f O := hf0.trans (hmono (empty_subset O))
  have hval : (1 - Real.exp (-1) - ε) * f O ≤ f (Rset τf J) := by nlinarith
  have hmemT : Rset τf J ∈ MM.msearch f (t * k) δ' True k lam := by
    apply hsub
    exact (mem_mleaves MM True τf _).mpr ⟨⟨J, subset_refl _⟩, hJF, fun _ => hJcard⟩
  unfold algorithmMono
  set T := MM.msearch f (t * k) δ' True k lam
  have hT : T.Nonempty := ⟨_, hmemT⟩
  rw [dif_pos hT]
  obtain ⟨hmem, hmax⟩ := (T.exists_max_image f hT).choose_spec
  obtain ⟨h1, h2⟩ := mfill_spec MM f (t * k) δ' True _ _ _ hmem
  exact ⟨_, rfl, h1, h2 trivial, hval.trans (hmax _ hmemT)⟩

end Output

end Matchoid

end

end MatchoidFPT
