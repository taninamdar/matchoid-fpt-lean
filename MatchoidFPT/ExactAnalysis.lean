module

public import MatchoidFPT.Exact
public import MatchoidFPT.NoRestartAtMostAnalysis

@[expose] public section

namespace MatchoidFPT

/-!
# Analysis of the algorithm of Theorem 1.1 (Section 6)

For the final state `τ` of the good branch of `Search(A)`:
* `IsFinalX.progressX`, `IsFinalX.progress_paper`: Lemma 6.5, `E[g(R)] ≥ (1 - (λ/(λ+1))^λ)(1 - η) g(O)`.
* `IsFinalX.infeasible_prob`: Corollary 6.3, the shadow solution is infeasible with
  probability at most `sδ`.
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} [Fintype α] {l : ℕ}

section Final

variable {s lam : ℕ} [NeZero s] [NeZero lam] {MM : Matchoid α l} {f : Finset α → ℝ} {q : ℕ}
  {δ : ℝ} {k : ℕ} {A : Finset α} {hA : MM.Feasible A} {C0 : Finset α} {o : Fin s → α}
  {τ : Fin s → Fin lam → Option α}

variable (MM f q δ A hA C0) in
/-- The final state `τ` of the good branch of `Search(A)`. -/
def IsFinalX (o : Fin s → α) (τ : Fin s → Fin lam → Option α) : Prop :=
  pre τ (s * lam) = τ ∧ ∀ n < s * lam, MM.PupdX f q δ A hA C0 o τ n

lemma IsFinalX.ent (hF : MM.IsFinalX f q δ A hA C0 o τ) : MM.EntryInvX A C0 o τ :=
  invX MM f q δ A hA C0 hF.1 hF.2

lemma Vn_succ_A {n : ℕ} (hn : n < s * lam) {y : α}
    (hy : τ (slotOf n) (roundOf s n) = some y) :
    Vn f A τ (n + 1) - Vn f A τ n = 1 / lam * weight f A (pre τ n) (slotOf n) y := by
  obtain ⟨h1, h2⟩ := pre_succ_gen hn hy
  unfold Vn
  rw [h1]
  exact expect_upd f A _ _ _ y h2

/-- One round of **Lemma 6.5**: `λ (V_{r+1} - V_r) ≥ (1 - η) g(O) - V_{r+1}`. -/
lemma IsFinalX.round (hF : MM.IsFinalX f q δ A hA C0 o τ) (hf : Submodular f)
    (hf0 : ∀ S, 0 ≤ f S) (ho_inj : Function.Injective o) (ho_add : ∀ a, MM.Addable A (o a))
    {r : ℕ} (hr : r < lam) :
    (1 - 1 / lam) * f (A ∪ univ.image o) - Vn f A τ ((r + 1) * s) ≤
      lam * (Vn f A τ ((r + 1) * s) - Vn f A τ (r * s)) := by
  have hl : (0 : ℝ) < lam := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne lam)
  have hent := hF.ent
  set O := univ.image o
  set N := (r + 1) * s
  set R' := fun J => Rset (pre τ N) J
  set F : Fin s → Fin lam → ℝ := fun i v => if pre τ N i v = some (o i) then 1 else 0
  set p : Fin s → ℝ := fun i => expect fun J => F i (J i)
  have hp : ∀ i, 0 ≤ 1 - p i ∧ 1 - p i ≤ 1 := by
    intro i
    have h0 : 0 ≤ p i := expect_nonneg fun J => by simp only [F]; split_ifs <;> norm_num
    have h1 : p i ≤ 1 := by
      have : p i ≤ expect (fun (_ : Fin s → Fin lam) => (1 : ℝ)) :=
        expect_mono fun J => by simp only [F]; split_ifs <;> norm_num
      rwa [expect_const] at this
    constructor <;> linarith
  have htel : Vn f A τ N - Vn f A τ (r * s) =
      ∑ i : Fin s, (Vn f A τ (r * s + i.val + 1) - Vn f A τ (r * s + i.val)) := by
    rw [Fin.sum_univ_eq_sum_range (fun m => Vn f A τ (r * s + m + 1) - Vn f A τ (r * s + m))]
    have := sum_range_sub (fun m => Vn f A τ (r * s + m)) s
    simp only [← add_assoc, add_zero] at this
    rw [this]
    simp only [N]; ring_nf
  have hstep : ∀ i : Fin s, expect (fun J => marginal f (o i) (A ∪ R' J)) ≤
      lam * (Vn f A τ (r * s + i.val + 1) - Vn f A τ (r * s + i.val)) := by
    intro i
    set n := r * s + i.val
    have hn : n < s * lam := by
      have := idx_lt i (⟨r, hr⟩ : Fin lam); simpa [n, mul_comm] using this
    obtain ⟨e1, -⟩ := slot_round_of_idx (s := s) i (⟨r, hr⟩ : Fin lam)
    have e1' : slotOf (s := s) n = i := by simpa [n] using e1
    set w := weight f A (pre τ n) i (o i)
    have hnN : n < N := by simp only [n, N]; nlinarith [i.isLt]
    have hterm : expect (fun J => marginal f (o i) (A ∪ R' J)) ≤ (1 - p i) * w := by
      have hpt : ∀ J, marginal f (o i) (A ∪ R' J) ≤
          (1 - F i (J i)) * marginal f (o i) (A ∪ Rminus (pre τ n) i J) := by
        intro J
        by_cases hFi : pre τ N i (J i) = some (o i)
        · have hmem : o i ∈ A ∪ R' J := mem_union_right _ (mem_Rset.mpr ⟨i, hFi⟩)
          have h0 : marginal f (o i) (A ∪ R' J) = 0 := by
            unfold marginal; rw [insert_eq_of_mem hmem, sub_self]
          rw [h0]; simp [F, hFi]
        · have hnot : o i ∉ A ∪ R' J := by
            rw [mem_union, not_or]
            refine ⟨(ho_add i).1, fun hm => ?_⟩
            obtain ⟨a, ha⟩ := mem_Rset.mp hm
            have := hent.slot_o ho_inj (pre_some ha)
            subst this
            exact hFi ha
          have hsub : A ∪ Rminus (pre τ n) i J ⊆ A ∪ R' J :=
            union_subset_union (subset_refl _) (Rminus_subset_pre hnN.le i J)
          simp only [F, if_neg hFi, sub_zero, one_mul]
          exact marginal_antitone hf hsub hnot
      calc expect (fun J => marginal f (o i) (A ∪ R' J))
          ≤ expect (fun J => (1 - F i (J i)) * marginal f (o i) (A ∪ Rminus (pre τ n) i J)) :=
            expect_mono hpt
        _ = expect (fun J => 1 - F i (J i)) *
              expect (fun J => marginal f (o i) (A ∪ Rminus (pre τ n) i J)) :=
            expect_indep i (fun v => 1 - F i v) _ (fun J v => by rw [Rminus_update])
        _ = (1 - p i) * w := by
            rw [expect_sub, expect_const]; rfl
    have hΔ : (1 - p i) * w ≤ lam * (Vn f A τ (n + 1) - Vn f A τ n) := by
      rcases hF.2 n hn with ⟨hnone, hneg⟩ | ⟨y, hy, -, -, hw0, hw, -, -⟩
      · have hV : Vn f A τ (n + 1) = Vn f A τ n := by unfold Vn; rw [pre_succ_none hn hnone]
        rw [hV, sub_self, mul_zero]
        rw [e1'] at hneg
        exact mul_nonpos_of_nonneg_of_nonpos (hp i).1 hneg.le
      · rw [Vn_succ_A hn hy, e1']
        rw [e1'] at hw hw0
        rw [← mul_assoc, mul_one_div_cancel hl.ne', one_mul]
        calc (1 - p i) * w ≤ 1 * w := mul_le_mul_of_nonneg_right (hp i).2 hw0
          _ = w := one_mul w
          _ ≤ _ := hw
    exact hterm.trans hΔ
  have hsum : expect (fun J => ∑ i : Fin s, marginal f (o i) (A ∪ R' J)) ≤
      lam * (Vn f A τ N - Vn f A τ (r * s)) := by
    rw [htel, expect_sum, mul_sum]
    exact sum_le_sum fun i _ => hstep i
  have hle : expect (fun J => f ((A ∪ O) ∪ R' J)) - Vn f A τ N ≤
      expect (fun J => ∑ i : Fin s, marginal f (o i) (A ∪ R' J)) := by
    unfold Vn
    rw [← expect_sub]
    refine expect_mono fun J => ?_
    have h := le_add_sum_marginal hf (A ∪ R' J) (univ.image o)
    rw [sum_image (fun a _ b _ h => ho_inj h)] at h
    have e : (A ∪ R' J) ∪ univ.image o = (A ∪ O) ∪ R' J := by
      ext x; simp only [mem_union, O]; tauto
    rw [e] at h
    simp only [R'] at h ⊢
    linarith
  have hlemma : (1 - 1 / lam) * f (A ∪ O) ≤ expect (fun J => f ((A ∪ O) ∪ R' J)) := by
    have hπ : ∀ x ∈ (univ : Finset α), (0 : ℝ) ≤ inclProb (fun _ => 1 / (lam : ℝ) ^ s)
        (fun J => R' J \ O) x ∧
        inclProb (fun _ => 1 / (lam : ℝ) ^ s) (fun J => R' J \ O) x ≤ 1 / lam := by
      intro x _
      refine ⟨sum_nonneg fun J _ => by split_ifs <;> positivity, ?_⟩
      rw [inclProb_uniform]
      by_cases hx : ∃ a j0, pre τ N a j0 = some x ∧ x ∉ O
      · obtain ⟨a, j0, ha, hxO⟩ := hx
        have hu : ∀ a' j', pre τ N a' j' = some x → a' = a ∧ j' = j0 := by
          intro a' j' h'
          rcases (hent a j0 x (pre_some ha)).2.2 with he | ⟨-, hu⟩
          · exact absurd (he ▸ mem_image_of_mem o (mem_univ a)) hxO
          · exact hu a' j' (pre_some h')
        have hle' : (fun J => if x ∈ R' J \ O then (1 : ℝ) else 0) ≤
            fun J => if J a = j0 then (1 : ℝ) else 0 := by
          intro J
          by_cases hm : x ∈ R' J \ O
          · obtain ⟨a', ha'⟩ := mem_Rset.mp (mem_sdiff.mp hm).1
            obtain ⟨rfl, h2⟩ := hu a' (J a') ha'
            simp [hm, h2]
          · simp only [if_neg hm]; split_ifs <;> norm_num
        calc expect (fun J => if x ∈ R' J \ O then (1 : ℝ) else 0)
            ≤ expect (fun J => if J a = j0 then (1 : ℝ) else 0) := expect_mono hle'
          _ = 1 / lam := by
              rw [expect_coord a j0 (fun _ => (1 : ℝ)) (fun _ _ => rfl), expect_const, mul_one]
      · push Not at hx
        have : (fun J => if x ∈ R' J \ O then (1 : ℝ) else 0) = fun _ => 0 := by
          funext J
          rw [if_neg]
          intro hm
          obtain ⟨a, ha⟩ := mem_Rset.mp (mem_sdiff.mp hm).1
          exact (mem_sdiff.mp hm).2 (hx a _ ha)
        rw [this, expect_const]; positivity
    have := marginal_lemma (fun _ => 1 / (lam : ℝ) ^ s) (fun _ => by positivity) sum_uniform
      (submodular_union_left hf (A ∪ O)) (fun S => hf0 _) univ (fun J => R' J \ O)
      (fun _ => subset_univ _) (by positivity : (0 : ℝ) ≤ 1 / lam) hπ
    rw [expect_eq_sum_mul]
    have e : ∀ J, (A ∪ O) ∪ (R' J \ O) = (A ∪ O) ∪ R' J := fun J => by
      ext x; simp only [mem_union, mem_sdiff]; tauto
    simp only [e, union_empty, zero_mul, zero_add] at this
    linarith
  linarith

/-- **Lemma 6.5.** `E[g(R)] ≥ (1 - (λ/(λ+1))^λ)(1 - η) g(O)`. -/
lemma IsFinalX.progressX (hF : MM.IsFinalX f q δ A hA C0 o τ) (hf : Submodular f)
    (hf0 : ∀ S, 0 ≤ f S) (ho_inj : Function.Injective o) (ho_add : ∀ a, MM.Addable A (o a)) :
    (1 - ((lam : ℝ) / (lam + 1)) ^ lam) * ((1 - 1 / lam) * f (A ∪ univ.image o)) ≤
      expect fun J => f (A ∪ Rset τ J) := by
  have hl : (1 : ℝ) ≤ lam := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne lam)
  have hL : 0 ≤ (1 - 1 / (lam : ℝ)) * f (A ∪ univ.image o) := by
    have : 1 / (lam : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hl
    exact mul_nonneg (by linarith) (hf0 _)
  have hV0 : 0 ≤ Vn f A τ (0 * s) := by
    unfold Vn; simp only [zero_mul, Rset_pre_zero, union_empty]; rw [expect_const]; exact hf0 _
  have h := recurrence lam (fun r => Vn f A τ (r * s)) _ hL hV0
    (fun r hr => hF.round hf hf0 ho_inj ho_add hr)
  have e : Vn f A τ (lam * s) = expect fun J => f (A ∪ Rset τ J) := by
    unfold Vn; rw [mul_comm, hF.1]
  simpa [e] using h

/-- **Lemma 6.5** in the form stated in the paper:
`V_λ ≥ (1 - 1/e - 1/(2λ))(1 - η) g(O)`. -/
lemma IsFinalX.progress_paper (hF : MM.IsFinalX f q δ A hA C0 o τ) (hf : Submodular f)
    (hf0 : ∀ S, 0 ≤ f S) (ho_inj : Function.Injective o) (ho_add : ∀ a, MM.Addable A (o a)) :
    (1 - Real.exp (-1) - 1 / (2 * lam)) * ((1 - 1 / lam) * f (A ∪ univ.image o)) ≤
      expect fun J => f (A ∪ Rset τ J) := by
  have hl : (1 : ℝ) ≤ lam := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne lam)
  have hL : 0 ≤ (1 - 1 / (lam : ℝ)) * f (A ∪ univ.image o) := by
    have : 1 / (lam : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hl
    exact mul_nonneg (by linarith) (hf0 _)
  have hr := ratio_bound lam (Nat.one_le_iff_ne_zero.mpr (NeZero.ne lam))
  refine le_trans ?_ (hF.progressX hf hf0 ho_inj ho_add)
  exact mul_le_mul_of_nonneg_right (by linarith) hL

/-! ### Feasibility of the shadow solution -/

/-- **Lemma 6.2(ii).** -/
lemma IsFinalX.bad_prob (hF : MM.IsFinalX f q δ A hA C0 o τ) (hδ0 : 0 ≤ δ) {n : ℕ}
    (hn : n < s * lam) :
    expect (fun J => if MM.badEvent A hA o τ n J then (1 : ℝ) else 0) ≤ 1 / lam * δ := by
  rcases hF.2 n hn with ⟨hnone, -⟩ | ⟨y, hy, hyO, -, -, -, hμ, -⟩
  · have hsame : pre τ (n + 1) = pre τ n := pre_succ_none hn hnone
    have : (fun J => if MM.badEvent A hA o τ n J then (1 : ℝ) else 0) = fun _ => 0 := by
      funext J
      rw [if_neg]
      rintro ⟨hb1, hb2⟩
      rw [hsame] at hb2
      exact hb2 hb1
    rw [this, expect_const]
    positivity
  set i := slotOf (s := s) n
  set j := roundOf (lam := lam) s n
  obtain ⟨h1, h2⟩ := pre_succ_gen hn hy
  rcases hyO with rfl | ⟨hyO, -⟩
  · have hsame : ∀ J, shadow o (pre τ (n + 1)) J = shadow o (pre τ n) J := by
      intro J
      rw [h1, shadow_eq_insert _ i J, shadowMinus_upd, shadow_eq_insert (pre τ n) i J]
      congr 1
      rw [upd_apply]
      by_cases hJ : J i = j
      · rw [if_pos ⟨rfl, hJ⟩, hJ, h2]; rfl
      · rw [if_neg (fun h => hJ h.2)]
    have : (fun J => if MM.badEvent A hA o τ n J then (1 : ℝ) else 0) = fun _ => 0 := by
      funext J
      rw [if_neg]
      rintro ⟨hb1, hb2⟩
      rw [hsame J] at hb2
      exact hb2 hb1
    rw [this, expect_const]
    positivity
  set μ := shadowDist A hA o (pre τ n) i
  have hind : ∀ J, (if MM.badEvent A hA o τ n J then (1 : ℝ) else 0) ≤
      if J i = j then (if (μ.Z J).Blocks y then 1 else 0) else 0 := by
    intro J
    by_cases hbad : MM.badEvent A hA o τ n J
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
            rcases (hF.ent i j z hy).2.2 with he' | ⟨-, hu⟩
            · exact hyO i he'.symm
            · exact (mem_erase.mp ha).1 (hu a (J a) (pre_some hσ)).1
        have hZ : μ.Z J = trace (shadowMinus o (pre τ n) i J)
            (hb1.subset (subset_insert _ _)) := by
          simp only [μ, shadowDist, dif_pos hb1]
        rw [if_pos (show MM.badEvent A hA o τ n J from
          ⟨by rwa [shadow_eq_insert _ i J, hJ, h2],
          by rwa [h1, shadow_eq_insert _ i J, shadowMinus_upd, hJ, upd_apply,
            if_pos ⟨rfl, rfl⟩]⟩), if_pos hJ, if_pos]
        rw [hZ]
        exact (not_not.mp (mt (feasible_insert_iff _ hyB).mpr hb2))
      · exfalso
        rw [upd_apply, if_neg (fun h => hJ h.2)] at hb2
        exact hb2 hb1
    · rw [if_neg hbad]; split_ifs <;> norm_num
  calc expect (fun J => if MM.badEvent A hA o τ n J then (1 : ℝ) else 0)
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

/-- **Corollary 6.3.** The final shadow solution is infeasible with probability at most
`sδ`. -/
lemma IsFinalX.infeasible_prob (hF : MM.IsFinalX f q δ A hA C0 o τ) (hδ0 : 0 ≤ δ)
    (hO0 : (MM.residual A hA s).Feasible (univ.image o)) :
    expect (fun J => if (MM.residual A hA s).Feasible (shadow o τ J) then (0 : ℝ)
      else 1) ≤ s * δ := by
  set MR := MM.residual A hA s
  have hunion : ∀ N J, (if MR.Feasible (shadow o (pre τ N) J) then (0 : ℝ)
      else 1) ≤ ∑ n ∈ range N,
        (if MM.badEvent A hA o τ n J then (1 : ℝ) else 0) := by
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
        · rw [if_neg h', if_pos (show MM.badEvent A hA o τ N J from ⟨h, h'⟩)]
          have := sum_nonneg fun n (_ : n ∈ range N) =>
            (by split_ifs <;> norm_num :
              (0 : ℝ) ≤ if MM.badEvent A hA o τ n J then 1 else 0)
          linarith
      · rw [if_neg h] at ih
        have : (if MR.Feasible (shadow o (pre τ (N + 1)) J) then (0 : ℝ) else 1) ≤ 1 := by
          split_ifs <;> norm_num
        have h0 : (0 : ℝ) ≤ if MM.badEvent A hA o τ N J then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
  calc expect (fun J => if MR.Feasible (shadow o τ J) then (0 : ℝ) else 1)
      ≤ expect (fun J => ∑ n ∈ range (s * lam),
          (if MM.badEvent A hA o τ n J then (1 : ℝ) else 0)) := by
        refine expect_mono fun J => ?_
        have := hunion (s * lam) J
        rwa [hF.1] at this
    _ = ∑ n ∈ range (s * lam), expect (fun J =>
          (if MM.badEvent A hA o τ n J then (1 : ℝ) else 0)) := expect_sum _ _
    _ ≤ ∑ n ∈ range (s * lam), 1 / (lam : ℝ) * δ :=
        sum_le_sum fun n hn => hF.bad_prob hδ0 (mem_range.mp hn)
    _ = s * δ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have : (lam : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne lam
        push_cast; field_simp

end Final

end Matchoid

end

end MatchoidFPT
