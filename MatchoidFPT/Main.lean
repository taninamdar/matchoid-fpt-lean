module

public import MatchoidFPT.Analysis

@[expose] public section

namespace MatchoidFPT

/-!
# Theorem 1.2

`Matchoid.search_good`: induction on the number of free slots (Section 5.4).
`Matchoid.theorem_1_2`: the algorithm returns a feasible set of size `k` of value at least
`(1 - 1/e - ε) f(O)` for every feasible `O` of size `k`.
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} [Fintype α] {l : ℕ} (MM : Matchoid α l) (f : Finset α → ℝ) (d : ℕ) (δ : ℝ)

theorem search_good {lam : ℕ} [NeZero lam] (hf : Submodular f) (hf0 : ∀ S, 0 ≤ f S) {t k : ℕ}
    (ht : MM.FreqLe' t) (hd : t * k ≤ d) (hd0 : 0 < d) (hδ0 : 0 ≤ δ)
    (hδ : (k : ℝ) * δ ≤ 1 / (4 * (lam : ℝ) ^ 2)) (hlam : 3 ≤ lam) :
    ∀ (s : ℕ) (A : Finset α), MM.Feasible A → ∀ O : Finset α, MM.Feasible O → A ⊆ O →
      O.card = A.card + s → s ≤ k →
      ∃ S ∈ MM.searchAux f (lam := lam) d δ s A, MM.Feasible S ∧ S.card = O.card ∧
        (1 - Real.exp (-1) - 2 / lam) * f O ≤ f S := by
  intro s
  induction s with
  | zero =>
    intro A hA O hO hAO hcard _
    have hOA : O = A := (eq_of_subset_of_card_le hAO (by omega)).symm
    subst hOA
    refine ⟨O, by simp [searchAux], hO, rfl, ?_⟩
    have h1 : 0 < Real.exp (-1) := Real.exp_pos _
    have h2 : (0 : ℝ) ≤ 2 / lam := by positivity
    nlinarith [hf0 O]
  | succ s ih =>
  intro A hA O hO hAO hcard hsk
  set O' := O \ A with hO'
  have hO'card : O'.card = s + 1 := by rw [hO', card_sdiff_of_subset hAO]; omega
  let e := O'.equivFin
  let o : Fin (s + 1) → α := fun a => (e.symm (Fin.cast hO'card.symm a)).1
  have ho_inj : Function.Injective o := by
    intro a b h
    have := Subtype.ext h
    simpa using this
  have ho_mem : ∀ a, o a ∈ O ∧ o a ∉ A := fun a =>
    mem_sdiff.mp (e.symm (Fin.cast hO'card.symm a)).2
  have ho_surj : ∀ x ∈ O, x ∉ A → ∃ a, o a = x := by
    intro x hx hxA
    have hx' : x ∈ O' := by simp [hO', hx, hxA]
    refine ⟨Fin.cast hO'card (e ⟨x, hx'⟩), ?_⟩
    simp [o]
  have ho_add : ∀ a, MM.Addable A (o a) := fun a =>
    ⟨(ho_mem a).2, hO.subset (insert_subset (ho_mem a).1 hAO)⟩
  have hrec : ∀ a, ∃ S ∈ MM.searchAux f (lam := lam) d δ s (insert (o a) A),
      MM.Feasible S ∧ S.card = O.card ∧ (1 - Real.exp (-1) - 2 / lam) * f O ≤ f S := by
    intro a
    refine ih (insert (o a) A) (hO.subset (insert_subset (ho_mem a).1 hAO)) O hO
      (insert_subset (ho_mem a).1 hAO) ?_ (by omega)
    rw [card_insert_of_notMem (ho_mem a).2]; omega
  have hdt : t * (s + 1 - 1) ≤ d := le_trans (Nat.mul_le_mul_left t (by omega)) hd
  have hτ0 : pre (fun (_ : Fin (s + 1)) (_ : Fin lam) => (none : Option α))
      ((s + 1) * lam - (s + 1) * lam) = fun _ _ => none := by
    funext i j; simp [pre]
  rcases branch_exists MM f d δ (MM.searchAux f (lam := lam) d δ s) A hA ht hdt hd0 hδ0 o
      ho_inj ho_add _ hrec ((s + 1) * lam) le_rfl _ hτ0 (fun n hn => by omega) with
    ⟨S, hS, hG⟩ | ⟨τf, hpre, hP, hsub⟩
  · exact ⟨S, hS, hG⟩
  · have hδs : ((s + 1 : ℕ) : ℝ) * δ ≤ 1 / (4 * (lam : ℝ) ^ 2) :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) hδ0) hδ
    obtain ⟨J, hJF, hJcard, hJval⟩ := final_analysis MM f d δ A hA hf hf0 ht hdt hd0 hδ0 hδs
      hlam O hO hAO o ho_inj ho_mem ho_surj τf hpre hP
    refine ⟨A ∪ Rset τf J, ?_, hJF, by rw [hJcard]; omega, hJval⟩
    apply hsub
    exact mem_filter.mpr ⟨mem_image.mpr ⟨J, mem_univ _, rfl⟩, hJF⟩

/-- The output of Algorithm 3: a set of maximum value among the examined sets that are
feasible and have size `k` (`none` if there is none). -/
def algorithm (k lam : ℕ) [NeZero lam] : Option (Finset α) :=
  let T := (MM.searchAux f (lam := lam) d δ k ∅).filter fun S => MM.Feasible S ∧ S.card = k
  if h : T.Nonempty then some (T.exists_max_image f h).choose else none

/-- **Theorem 1.2.** Let `𝕄` be a `t`-matchoid (`t ≥ 1`), `f` nonnegative submodular, `k ≥ 1`,
`0 < ε < 1`, `λ = ⌈2/ε⌉`, `d = tk`, `δ = 1/(4kλ²)`. If a feasible set `O` of size `k`
exists, the algorithm returns a feasible set `S` of size `k` with
`f(S) ≥ (1 - 1/e - ε) f(O)`. -/
theorem theorem_1_2 (hf : Submodular f) (hf0 : ∀ S, 0 ≤ f S) {t k : ℕ} (ht : MM.FreqLe' t)
    (ht1 : 1 ≤ t) (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (lam : ℕ) (hlam : lam = ⌈2 / ε⌉₊)
    [NeZero lam] (O : Finset α) (hO : MM.Feasible O) (hOk : O.card = k) :
    ∃ S, MM.algorithm f (t * k) (1 / (4 * k * (lam : ℝ) ^ 2)) k lam = some S ∧
      MM.Feasible S ∧ S.card = k ∧ (1 - Real.exp (-1) - ε) * f O ≤ f S := by
  have hlamε : 2 / ε ≤ lam := by rw [hlam]; exact Nat.le_ceil _
  have h2ε : (2 : ℝ) < 2 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hlam3 : 3 ≤ lam := by
    have : (2 : ℝ) < lam := lt_of_lt_of_le h2ε hlamε
    exact_mod_cast (show (2 : ℕ) < lam by exact_mod_cast this)
  have hlampos : (0 : ℝ) < lam := by positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set δ' : ℝ := 1 / (4 * k * (lam : ℝ) ^ 2)
  have hδ0 : 0 ≤ δ' := by positivity
  have hδ : (k : ℝ) * δ' ≤ 1 / (4 * (lam : ℝ) ^ 2) := by
    simp only [δ']; field_simp; rfl
  have hd0 : 0 < t * k := Nat.mul_pos ht1 hk
  obtain ⟨S, hS, hSF, hScard, hSval⟩ := search_good MM f (t * k) δ' hf hf0 ht le_rfl hd0 hδ0 hδ
    hlam3 k ∅ (by simp [Feasible, Matchoid.Indep, (MM.M _).empty_indep]) O hO (empty_subset _)
    (by simp [hOk]) le_rfl
  have hε2 : 2 / (lam : ℝ) ≤ ε := by
    rw [div_le_iff₀ hlampos]; rw [div_le_iff₀ hε0] at hlamε; linarith
  have hval : (1 - Real.exp (-1) - ε) * f O ≤ f S := by
    nlinarith [hf0 O]
  unfold algorithm
  set T := (MM.searchAux f (lam := lam) (t * k) δ' k ∅).filter fun S => MM.Feasible S ∧ S.card = k
  have hST : S ∈ T := mem_filter.mpr ⟨hS, hSF, by rw [hScard, hOk]⟩
  have hT : T.Nonempty := ⟨S, hST⟩
  rw [dif_pos hT]
  obtain ⟨hmem, hmax⟩ := (T.exists_max_image f hT).choose_spec
  refine ⟨_, rfl, (mem_filter.mp hmem).2.1, (mem_filter.mp hmem).2.2, ?_⟩
  exact hval.trans (hmax S hST)

end Matchoid

end

end MatchoidFPT
