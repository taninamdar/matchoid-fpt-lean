module

public import MatchoidFPT.ExactAnalysis
public import MatchoidFPT.Outcome
public import MatchoidFPT.Complete
public import MatchoidFPT.Params

@[expose] public section

namespace MatchoidFPT

/-!
# Theorem 1.1 (exact size `k`, no restarts)

`theorem_1_1`: for a nonnegative submodular `f`, a `t`-matchoid and `λ = ⌈4/ε⌉`, the
algorithm `xalgorithm` with the parameter `q = qParam t k λ` (Lemma 5.1) returns a feasible set
of size `k`
whose value is at least `(1 - 1/e - ε) f(S*)` for every feasible `S*` of size `k`.
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} [Fintype α] {l : ℕ}

section Assemble

variable {s lam : ℕ} [NeZero s] [NeZero lam] {MM : Matchoid α l} {f : Finset α → ℝ}

lemma shadow_eq_union (o : Fin s → α) (τ : Fin s → Fin lam → Option α) (J : Fin s → Fin lam) :
    shadow o τ J = Rset τ J ∪ (univ.filter fun i => τ i (J i) = none).image o := by
  ext x
  simp only [shadow, mem_image, mem_univ, true_and, mem_union, mem_Rset, mem_filter]
  constructor
  · rintro ⟨a, ha⟩
    cases h : τ a (J a) with
    | none => rw [h, Option.getD_none] at ha; exact Or.inr ⟨a, h, ha⟩
    | some y => rw [h, Option.getD_some] at ha; subst ha; exact Or.inl ⟨a, h⟩
  · rintro (⟨a, ha⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, by rw [ha, Option.getD_some]⟩
    · exact ⟨a, by rw [ha, Option.getD_none]⟩

/-- The numerical part of the final step: `(1-η)³(1 - 1/e - η/2) ≥ 1 - 1/e - 7η/2`. -/
lemma final_ratio {lam : ℕ} (hlam : 3 ≤ lam) {F V G S : ℝ} (hF : 0 ≤ F)
    (hV : (1 - ((lam : ℝ) / (lam + 1)) ^ lam) * ((1 - 1 / lam) * F) ≤ V)
    (hG : (1 - 1 / (lam : ℝ)) * V ≤ G) (hS : (1 - 1 / (lam : ℝ)) * G ≤ S) :
    (1 - Real.exp (-1) - 7 / (2 * lam)) * F ≤ S := by
  have hl : (3 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hl0 : (0 : ℝ) < lam := by linarith
  have hr := ratio_bound lam (by omega)
  set η : ℝ := 1 / lam with hη
  have hη0 : 0 < η := by positivity
  have hη3 : η ≤ 1 / 3 := by rw [hη, div_le_div_iff₀ hl0 (by norm_num)]; linarith
  have he := Real.exp_pos (-1)
  have he1 : Real.exp (-1) < 1 / 2 := by have := Real.exp_neg_one_lt_d9; linarith
  have e2 : 1 / (2 * (lam : ℝ)) = η / 2 := by rw [hη]; field_simp
  have e7 : 7 / (2 * (lam : ℝ)) = 7 * η / 2 := by rw [hη]; field_simp
  rw [e2] at hr
  rw [e7]
  set c : ℝ := 1 - ((lam : ℝ) / (lam + 1)) ^ lam
  have hc : 1 - Real.exp (-1) - η / 2 ≤ c := by simp only [c]; linarith
  have hc0 : 0 ≤ 1 - Real.exp (-1) - η / 2 := by linarith
  have h1 : 0 ≤ 1 - η := by linarith
  -- chain
  have hV' : (1 - Real.exp (-1) - η / 2) * ((1 - η) * F) ≤ V :=
    le_trans (mul_le_mul_of_nonneg_right hc (mul_nonneg h1 hF)) hV
  have hS' : (1 - η) * ((1 - η) * ((1 - Real.exp (-1) - η / 2) * ((1 - η) * F))) ≤ S := by
    calc _ ≤ (1 - η) * ((1 - η) * V) := by gcongr
      _ ≤ (1 - η) * G := by gcongr
      _ ≤ S := hS
  have key : (1 - Real.exp (-1) - 7 * η / 2) ≤
      (1 - η) * ((1 - η) * ((1 - Real.exp (-1) - η / 2) * (1 - η))) := by
    nlinarith [mul_pos hη0 hη0, mul_pos (mul_pos hη0 hη0) hη0]
  calc (1 - Real.exp (-1) - 7 * η / 2) * F
      ≤ (1 - η) * ((1 - η) * ((1 - Real.exp (-1) - η / 2) * (1 - η))) * F :=
        mul_le_mul_of_nonneg_right key hF
    _ = (1 - η) * ((1 - η) * ((1 - Real.exp (-1) - η / 2) * ((1 - η) * F))) := by ring
    _ ≤ S := hS'

/-- The good leaf of `Search(A)` with `s ≥ 1` rows. -/
theorem xsearch_good (hf : Submodular f) (hf0 : ∀ S, 0 ≤ f S) {t k q ν h : ℕ}
    (ht : MM.FreqLe' t) (hq1 : 1 ≤ q) (hν : 1 ≤ ν) (hq : (t + 1) * k * ν + h ≤ q)
    (hh : k * lam + k + lam ≤ h) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hQ : ((((t + 1) * k * q + 2) ^ (2 * ((t + 1) * k)) : ℕ) : ℝ) * (1 - δ) ^ ν < 1)
    (hδ : (s : ℝ) * δ ≤ 1 / (4 * (lam : ℝ) ^ 3)) (hlam : 3 ≤ lam)
    {A : Finset α} (hA : MM.Feasible A) (hAC : A ⊆ MM.reserve q k) (hs : A.card + s = k)
    (o : Fin s → α) (ho_inj : Function.Injective o) (ho_add : ∀ a, MM.Addable A (o a))
    (ho_C0 : ∀ a, o a ∉ MM.reserve q k) (hO : MM.Feasible (A ∪ univ.image o)) :
    ∃ S ∈ MM.xfill f q (s := s) (lam := lam) k A hA (MM.reserve q k) (s * lam)
      (fun _ _ => none),
      MM.Feasible S ∧ S.card = k ∧
      (1 - Real.exp (-1) - 7 / (2 * lam)) * f (A ∪ univ.image o) ≤ f S := by
  set C0 := MM.reserve q k
  set MR := MM.residual A hA s
  have hk : 1 ≤ k := by have := NeZero.ne s; omega
  have hl : (3 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hl0 : (0 : ℝ) < lam := by linarith
  have hqc : (t + 1) * k + k * lam ≤ q := by
    have : (t + 1) * k ≤ (t + 1) * k * ν := Nat.le_mul_of_pos_right _ hν
    omega
  have hτ0 : pre (fun (_ : Fin s) (_ : Fin lam) => (none : Option α)) (s * lam - s * lam) =
      fun _ _ => none := by
    funext i j; simp [pre]
  obtain ⟨τ, hpre, hP, hsub⟩ := branchX MM f q δ k A hA C0 ht (by omega) hq1 hq (by omega) hδ1
    hQ o ho_inj ho_add ho_C0 (s * lam) le_rfl _ hτ0 (fun n hn => by omega)
  have hF : MM.IsFinalX f q δ A hA C0 o τ := ⟨hpre, hP⟩
  have hent := hF.ent
  -- the optimum in the residual matchoid
  have hOadd : ∀ x ∈ univ.image o, MM.Addable A x := by
    intro x hx; obtain ⟨a, -, rfl⟩ := mem_image.mp hx; exact ho_add a
  have hO0 : MR.Feasible (univ.image o) :=
    (residual_feasible_iff A hA s hOadd (card_image_le.trans (by simp))).mpr hO
  set V := expect fun J => f (A ∪ Rset τ J)
  have hV0 : 0 ≤ V := expect_nonneg fun J => hf0 _
  have hprog := hF.progressX hf hf0 ho_inj ho_add
  have hout : ∀ J, f (A ∪ Rset τ J) ≤ (2 * lam : ℝ) ^ 2 * V := fun J =>
    outcome_bound τ J hf hf0 A fun i j i' j' y h h' => hent.slot_eq ho_inj h h'
  have hinf := hF.infeasible_prob hδ0 hO0
  set X := expect fun J => if MR.Feasible (shadow o τ J) then f (A ∪ Rset τ J) else 0
  have hX : (1 - 1 / (lam : ℝ)) * V ≤ X := by
    have h1 : V - X = expect fun J =>
        if MR.Feasible (shadow o τ J) then 0 else f (A ∪ Rset τ J) := by
      rw [← expect_sub]; congr 1; funext J; split_ifs <;> ring
    have h2 : (expect fun J => if MR.Feasible (shadow o τ J) then (0 : ℝ) else
        f (A ∪ Rset τ J)) ≤ (2 * lam : ℝ) ^ 2 * V *
          expect fun J => if MR.Feasible (shadow o τ J) then (0 : ℝ) else 1 := by
      rw [show ((2 * lam : ℝ) ^ 2 * V *
          expect fun J => if MR.Feasible (shadow o τ J) then (0 : ℝ) else 1) =
          expect (fun J => (2 * lam : ℝ) ^ 2 * V *
            (if MR.Feasible (shadow o τ J) then (0 : ℝ) else 1)) by
        rw [expect_eq_sum_mul, expect_eq_sum_mul, mul_sum]
        exact sum_congr rfl fun J _ => by ring]
      refine expect_mono fun J => ?_
      split_ifs
      · simp
      · simpa using hout J
    have h3 : (2 * lam : ℝ) ^ 2 * V *
        (expect fun J => if MR.Feasible (shadow o τ J) then (0 : ℝ) else 1) ≤
        (2 * lam : ℝ) ^ 2 * V * (1 / (4 * (lam : ℝ) ^ 3)) :=
      mul_le_mul_of_nonneg_left (hinf.trans hδ) (by positivity)
    have h4 : (2 * lam : ℝ) ^ 2 * V * (1 / (4 * (lam : ℝ) ^ 3)) = 1 / lam * V := by
      field_simp; ring
    linarith
  -- an outcome with a feasible shadow and a large value
  have hpick : ∃ J, MR.Feasible (shadow o τ J) ∧
      (1 - 1 / (lam : ℝ)) * V ≤ f (A ∪ Rset τ J) := by
    by_contra hcon
    push Not at hcon
    set c := (1 - 1 / (lam : ℝ)) * V
    have hc0 : 0 ≤ c := mul_nonneg (by rw [sub_nonneg, div_le_one hl0]; linarith) hV0
    have hexF : ∃ J, MR.Feasible (shadow o τ J) := by
      by_contra hno
      push Not at hno
      have : (expect fun J => if MR.Feasible (shadow o τ J) then (0 : ℝ) else 1) = 1 := by
        simp only [hno, if_false]; exact expect_const 1
      have h5 : (s : ℝ) * δ < 1 := by
        refine lt_of_le_of_lt hδ ?_
        have h27 : (3 : ℝ) ^ 3 ≤ (lam : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hl 3
        rw [div_lt_one (by positivity)]; norm_num at h27; linarith
      linarith
    obtain ⟨J1, hJ1⟩ := hexF
    have hlt : ∑ J, (if MR.Feasible (shadow o τ J) then f (A ∪ Rset τ J) else 0) <
        ∑ J : Fin s → Fin lam, (if MR.Feasible (shadow o τ J) then c else 0) := by
      refine sum_lt_sum (fun J _ => ?_) ⟨J1, mem_univ _, ?_⟩
      · split_ifs with h
        · exact (hcon J h).le
        · exact le_rfl
      · rw [if_pos hJ1, if_pos hJ1]; exact hcon J1 hJ1
    have hle : ∑ J : Fin s → Fin lam, (if MR.Feasible (shadow o τ J) then c else 0) ≤
        ∑ _J : Fin s → Fin lam, c :=
      sum_le_sum fun J _ => by split_ifs <;> linarith
    have hXc : X < c := by
      have hpos := lam_pow_pos (s := s) (lam := lam)
      have e1 : X = (∑ J, (if MR.Feasible (shadow o τ J) then f (A ∪ Rset τ J) else 0)) /
          (lam : ℝ) ^ s := rfl
      have e2 : ∑ _J : Fin s → Fin lam, c = (lam : ℝ) ^ s * c := by
        rw [sum_const, card_univ, nsmul_eq_mul, card_outcomes]
      rw [e1, div_lt_iff₀ hpos]; linarith
    linarith
  obtain ⟨J, hJF, hJval⟩ := hpick
  -- completion of the outcome `J`
  set R := Rset τ J
  set T := (univ.filter fun i => τ i (J i) = none).image o
  have hsh : shadow o τ J = R ∪ T := shadow_eq_union o τ J
  have hRC : Disjoint R C0 := by
    rw [disjoint_left]; intro x hx
    obtain ⟨i, hi⟩ := mem_Rset.mp hx
    exact (hent i (J i) x hi).2.1
  have hTC : Disjoint T C0 := by
    rw [disjoint_left]; intro x hx
    obtain ⟨a, -, rfl⟩ := mem_image.mp hx
    exact ho_C0 a
  have hRT : Disjoint R T := by
    rw [disjoint_left]; intro x hx hxT
    obtain ⟨i, hi⟩ := mem_Rset.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hxT
    have hia : i = a := hent.slot_o ho_inj hi
    subst hia
    rw [(mem_filter.mp ha).2] at hi
    cases hi
  have hshadd : ∀ x ∈ shadow o τ J, MM.Addable A x := by
    intro x hx
    rw [hsh] at hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨i, hi⟩ := mem_Rset.mp h; exact (hent i (J i) x hi).1
    · exact hOadd x (image_subset_image (filter_subset _ _) h)
  have hshinj : Function.Injective fun a => (τ a (J a)).getD (o a) := by
    intro a b hab
    simp only at hab
    cases ha : τ a (J a) with
    | none =>
      cases hb : τ b (J b) with
      | none => rw [ha, hb] at hab; exact ho_inj hab
      | some y =>
        rw [ha, hb] at hab; simp only [Option.getD_none, Option.getD_some] at hab
        rw [← hab] at hb; exact (hent.slot_o ho_inj hb).symm
    | some x =>
      cases hb : τ b (J b) with
      | none =>
        rw [ha, hb] at hab; simp only [Option.getD_none, Option.getD_some] at hab
        rw [hab] at ha; exact hent.slot_o ho_inj ha
      | some y =>
        rw [ha, hb] at hab; simp only [Option.getD_some] at hab
        subst hab; exact (hent.slot_eq ho_inj ha hb).symm
  have hshcard : (shadow o τ J).card = s := by
    unfold shadow; rw [card_image_of_injective _ hshinj]; simp
  have hshfeas : MM.Feasible (A ∪ shadow o τ J) :=
    (residual_feasible_iff A hA s hshadd hshcard.le).mp hJF
  have hAsh : Disjoint A (shadow o τ J) := by
    rw [disjoint_right]; intro x hx; exact (hshadd x hx).1
  have hfeas : MM.Feasible (A ∪ R ∪ T) := by rw [union_assoc, ← hsh]; exact hshfeas
  have hcard : (A ∪ R ∪ T).card = k := by
    rw [union_assoc, ← hsh, card_union_of_disjoint hAsh, hshcard, hs]
  obtain ⟨Y, hYC, hYf, hYcard, hYval⟩ := completion q k lam ht hqc hq1 hk (by omega) hf hf0
    hAC hRC hTC hRT hfeas hcard
  refine ⟨A ∪ R ∪ Y, hsub ?_, hYf, hYcard, ?_⟩
  · show A ∪ R ∪ Y ∈ MM.xleaves k A C0 τ
    have hYs : Y.card ≤ s := by
      have hAY : Disjoint A Y := by
        rw [disjoint_right]; intro x hx; exact (mem_sdiff.mp (hYC hx)).2
      have := card_le_card (show A ∪ Y ⊆ A ∪ R ∪ Y from by
        intro x hx; rcases mem_union.mp hx with h | h
        · exact mem_union_left _ (mem_union_left _ h)
        · exact mem_union_right _ h)
      rw [card_union_of_disjoint hAY, hYcard] at this
      omega
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨J, mem_univ _, mem_image.mpr ⟨Y, ?_, rfl⟩⟩,
      hYf, hYcard⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr hYC, hYs⟩
  · exact final_ratio hlam (hf0 _) hprog hJval hYval

end Assemble

section Theorem

variable {MM : Matchoid α l} {f : Finset α → ℝ}

lemma mem_xexamined_feasible {q : ℕ} {k lam : ℕ} [NeZero lam] {S : Finset α}
    (h : S ∈ (MM.xexamined f q k lam).filter fun S => MM.Feasible S ∧ S.card = k) :
    MM.Feasible S ∧ S.card = k := (mem_filter.mp h).2

/-- **Theorem 1.1** (exact size `k`, no restarts). For a nonnegative submodular `f`, a
`t`-matchoid, `0 < ε < 1` and `λ = ⌈4/ε⌉`, the algorithm with `q = qParam t k λ` returns a feasible set of size `k` of value at least `(1 - 1/e - ε) f(S*)`, for every feasible
`S*` of size `k`. -/
theorem theorem_1_1 (hf : Submodular f) (hf0 : ∀ S, 0 ≤ f S) {t k : ℕ}
    (ht : MM.FreqLe' t) (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (lam : ℕ) (hlam : lam = ⌈4 / ε⌉₊) [NeZero lam] (O : Finset α) (hO : MM.Feasible O)
    (hOk : O.card = k) :
    ∃ S, MM.xalgorithm f (qParam t k lam) k lam = some S ∧
      MM.Feasible S ∧ S.card = k ∧ (1 - Real.exp (-1) - ε) * f O ≤ f S := by
  have hlamε : 4 / ε ≤ lam := by rw [hlam]; exact Nat.le_ceil _
  have h4ε : (4 : ℝ) < 4 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hlam3 : 3 ≤ lam := by
    have : (4 : ℝ) < lam := lt_of_lt_of_le h4ε hlamε
    exact_mod_cast (show (3 : ℕ) ≤ lam by exact_mod_cast (show (3 : ℝ) ≤ lam by linarith))
  have hlampos : (0 : ℝ) < lam := by positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set δ' : ℝ := 1 / (4 * k * (lam : ℝ) ^ 3)
  have hlam5 : 5 ≤ lam := by
    have : (4 : ℝ) < lam := lt_of_lt_of_le h4ε hlamε
    have : 4 < lam := by exact_mod_cast this
    omega
  set q := qParam t k lam
  set C0 := MM.reserve q k
  have hδ0 : 0 ≤ δ' := by positivity
  obtain ⟨hpar1, hpar2⟩ := params (t := t) hk hlam5
  have hq1 : 1 ≤ q := by
    have : 1 ≤ k * lam + k + lam := by omega
    simp only [q]; omega
  have hδ1 : δ' ≤ 1 := by
    simp only [δ']
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (1 : ℝ) ≤ (lam : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hν : 1 ≤ nuParam t k lam := by
    by_contra h0
    have h0' : nuParam t k lam = 0 := by omega
    rw [h0', pow_zero, mul_one] at hpar2
    have : (1 : ℕ) ≤ ((t + 1) * k * qParam t k lam + 2) ^ (2 * ((t + 1) * k)) :=
      Nat.one_le_pow _ _ (by omega)
    have : (1 : ℝ) ≤ ((((t + 1) * k * qParam t k lam + 2) ^ (2 * ((t + 1) * k)) : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith
  have h7 : 7 / (2 * (lam : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ hε0] at hlamε; nlinarith
  have hfO := hf0 O
  -- the guess `A = S* ∩ C₀`
  set A := O ∩ C0
  have hAO : A ⊆ O := inter_subset_left
  have hA : MM.Feasible A := hO.subset hAO
  have hAC : A ⊆ C0 := inter_subset_right
  have hAk : A.card ≤ k := hOk ▸ card_le_card hAO
  have hAguess : A ∈ MM.guesses k C0 :=
    mem_filter.mpr ⟨mem_powerset.mpr hAC, hA, hAk⟩
  -- a good examined set
  have hgood : ∃ S ∈ MM.xsearch f q k lam C0 A, MM.Feasible S ∧ S.card = k ∧
      (1 - Real.exp (-1) - ε) * f O ≤ f S := by
    unfold xsearch
    rw [dif_pos hA]
    by_cases hs : k - A.card = 0
    · rw [dif_pos hs]
      have hAeq : A = O := eq_of_subset_of_card_le hAO (by omega)
      refine ⟨A, mem_singleton_self _, hA, by omega, ?_⟩
      rw [hAeq]
      have : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
      nlinarith
    · rw [dif_neg hs]
      haveI : NeZero (k - A.card) := ⟨hs⟩
      set s := k - A.card
      set W := O \ A
      have hWcard : W.card = s := by rw [card_sdiff_of_subset hAO, hOk]
      let e := W.equivFin
      let o : Fin s → α := fun a => (e.symm (Fin.cast hWcard.symm a)).1
      have ho_inj : Function.Injective o := by
        intro a b h
        have := Subtype.ext h
        simpa using this
      have ho_mem : ∀ a, o a ∈ W := fun a => (e.symm (Fin.cast hWcard.symm a)).2
      have hWo : univ.image o = W := by
        ext x
        simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩; exact ho_mem a
        · intro hx
          exact ⟨Fin.cast hWcard (e ⟨x, hx⟩), by simp [o]⟩
      have hAW : A ∪ W = O := union_sdiff_of_subset hAO
      have ho_add : ∀ a, MM.Addable A (o a) := by
        intro a
        refine ⟨(mem_sdiff.mp (ho_mem a)).2, hO.subset ?_⟩
        exact insert_subset (mem_sdiff.mp (ho_mem a)).1 hAO
      have ho_C0 : ∀ a, o a ∉ C0 := by
        intro a hC
        obtain ⟨h1, h2⟩ := mem_sdiff.mp (ho_mem a)
        exact h2 (mem_inter.mpr ⟨h1, hC⟩)
      have hδs : (s : ℝ) * δ' ≤ 1 / (4 * (lam : ℝ) ^ 3) := by
        have hsk : (s : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k A.card
        simp only [δ']
        rw [show (s : ℝ) * (1 / (4 * k * (lam : ℝ) ^ 3)) = s / k * (1 / (4 * (lam : ℝ) ^ 3)) by
          field_simp]
        have : (s : ℝ) / k ≤ 1 := by rw [div_le_one hkpos]; exact hsk
        have : 0 < 1 / (4 * (lam : ℝ) ^ 3) := by positivity
        nlinarith
      obtain ⟨S, hS, hSf, hSc, hSv⟩ := xsearch_good (s := s) hf hf0 ht hq1 hν hpar1 le_rfl hδ0 hδ1 hpar2 hδs hlam3 hA
        hAC (by omega) o ho_inj ho_add ho_C0 (by rw [hWo, hAW]; exact hO)
      rw [hWo, hAW] at hSv
      refine ⟨S, hS, hSf, hSc, ?_⟩
      have : (1 - Real.exp (-1) - ε) ≤ 1 - Real.exp (-1) - 7 / (2 * lam) := by linarith
      exact le_trans (mul_le_mul_of_nonneg_right this hfO) hSv
  obtain ⟨S, hSmem, hSf, hSc, hSv⟩ := hgood
  have hmemT : S ∈ (MM.xexamined f q k lam).filter fun S => MM.Feasible S ∧ S.card = k :=
    mem_filter.mpr ⟨mem_biUnion.mpr ⟨A, hAguess, hSmem⟩, hSf, hSc⟩
  unfold xalgorithm
  simp only
  set T := (MM.xexamined f q k lam).filter fun S => MM.Feasible S ∧ S.card = k
  have hT : T.Nonempty := ⟨_, hmemT⟩
  rw [dif_pos hT]
  obtain ⟨hmem, hmax⟩ := (T.exists_max_image f hT).choose_spec
  obtain ⟨h1, h2⟩ := mem_xexamined_feasible hmem
  exact ⟨_, rfl, h1, h2, hSv.trans (hmax _ hmemT)⟩

end Theorem

end Matchoid

end

end MatchoidFPT
