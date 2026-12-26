module

public import MatchoidFPT.NoRestartMono

@[expose] public section

namespace MatchoidFPT

/-!
# Theorem 1.3(ii), part 1: the pruned shadow solution and the good branch with blank tickets

* `Matchoid.pshadow`: the pruned shadow solution `Ĥ` (`none` is `⊥`), and
  `Matchoid.prunedAt`: the element pruned at an update, if any.
* `Matchoid.pdist`: the distribution `ν_{a,j}` of `Ẑ_{a,j}`.
* `Matchoid.pinv`: the invariants of `Ĥ`, which give Lemma 6.4(i) and the inclusion
  `R \ P ⊆ Ĥ`.
* `Matchoid.pdist_valid`: Lemma 6.4(ii).
* `Matchoid.branchB`: Lemma 6.1 with `ν_{a,j}` (setting (ii)).
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} [Fintype α] {l : ℕ}

section Defs

variable {s lam : ℕ} [NeZero s] [NeZero lam] (MM : Matchoid α l) (o : Fin s → α)

/-- `{Ĥ_b : b ≠ i, Ĥ_b ≠ ⊥}`. -/
def Bset (H : Fin s → Option α) (i : Fin s) : Finset α :=
  (univ.erase i).biUnion fun b => (H b).toFinset

/-- `{Ĥ_b : Ĥ_b ≠ ⊥}`. -/
def Hset (H : Fin s → Option α) : Finset α := univ.biUnion fun b => (H b).toFinset

/-- The element `y` written on slot `i` is pruned: `B̂` is infeasible, or its trace blocks `y`. -/
def prunes (H : Fin s → Option α) (i : Fin s) (y : α) : Prop :=
  if h : (MM.residual ∅ MM.feasible_empty s).Feasible (Bset H i) then
    (trace (Bset H i) h).Blocks y
  else True

/-- The change of `Ĥ` at update number `n`, for the outcome `J`. -/
def pstep (σ : Fin s → Fin lam → Option α) (n : ℕ) (J : Fin s → Fin lam)
    (H : Fin s → Option α) : Fin s → Option α :=
  if J (slotOf n) = roundOf s n then
    match σ (slotOf n) (roundOf s n) with
    | none => H
    | some y =>
      if y = o (slotOf n) then H
      else if MM.prunes H (slotOf n) y then Function.update H (slotOf n) none
      else Function.update H (slotOf n) (some y)
  else H

/-- The pruned shadow solution `Ĥ` after `n` updates. -/
def pshadow (σ : Fin s → Fin lam → Option α) : ℕ → (Fin s → Fin lam) → Fin s → Option α
  | 0, _ => fun a => some (o a)
  | n + 1, J => MM.pstep o σ n J (pshadow σ n J)

/-- The element pruned at update number `n`, if any. -/
def prunedAt (σ : Fin s → Fin lam → Option α) (n : ℕ) (J : Fin s → Fin lam) : Option α :=
  if J (slotOf n) = roundOf s n then
    match σ (slotOf n) (roundOf s n) with
    | none => none
    | some y =>
      if y ≠ o (slotOf n) ∧ MM.prunes (MM.pshadow o σ n J) (slotOf n) y then some y else none
  else none

/-- The set `P` of elements pruned in the first `N` updates. -/
def Pset (σ : Fin s → Fin lam → Option α) (N : ℕ) (J : Fin s → Fin lam) : Finset α :=
  (range N).biUnion fun n => (MM.prunedAt o σ n J).toFinset

/-- The distribution `ν_{a,j}` of update number `n`: the trace of `B̂` evaluated at the outcome
with `J_a` replaced by `j`, if `B̂` is feasible there, and the empty profile otherwise. -/
def pdist (σ : Fin s → Fin lam → Option α) (n : ℕ) : Dist (MM.residual ∅ MM.feasible_empty s) where
  ι := Fin s → Fin lam
  p := fun _ => 1 / (lam : ℝ) ^ s
  nonneg := fun _ => by positivity
  sum_one := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    have : (lam : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne lam
    push_cast; field_simp
  Z := fun J =>
    if h : (MM.residual ∅ MM.feasible_empty s).Feasible
        (Bset (MM.pshadow o σ n (Function.update J (slotOf n) (roundOf s n))) (slotOf n)) then
      trace _ h
    else Profile.empty

end Defs

section Lemmas

variable {s lam : ℕ} [NeZero s] [NeZero lam] {MM : Matchoid α l} {o : Fin s → α}

lemma Hset_eq (H : Fin s → Option α) (i : Fin s) : Hset H = (H i).toFinset ∪ Bset H i := by
  ext x
  simp only [Hset, Bset, mem_biUnion, mem_univ, true_and, mem_union, mem_erase, ne_eq, and_true]
  constructor
  · rintro ⟨b, hb⟩
    by_cases h : b = i
    · subst h; exact Or.inl hb
    · exact Or.inr ⟨b, h, hb⟩
  · rintro (h | ⟨b, -, hb⟩)
    · exact ⟨i, h⟩
    · exact ⟨b, hb⟩

lemma Bset_update (H : Fin s → Option α) (i : Fin s) (v : Option α) :
    Bset (Function.update H i v) i = Bset H i := by
  ext x
  simp only [Bset, mem_biUnion, mem_erase]
  constructor
  · rintro ⟨b, ⟨hb, h0⟩, h⟩; exact ⟨b, ⟨hb, h0⟩, by rwa [Function.update_of_ne hb] at h⟩
  · rintro ⟨b, ⟨hb, h0⟩, h⟩; exact ⟨b, ⟨hb, h0⟩, by rwa [Function.update_of_ne hb]⟩

lemma Bset_card_le (H : Fin s → Option α) (i : Fin s) : (Bset H i).card ≤ s - 1 := by
  refine card_biUnion_le.trans ?_
  calc ∑ b ∈ univ.erase i, ((H b).toFinset).card ≤ ∑ _b ∈ univ.erase i, 1 :=
        sum_le_sum fun b _ => by cases H b <;> simp
    _ = s - 1 := by simp [card_erase_of_mem (mem_univ i)]

lemma Hset_card_le (H : Fin s → Option α) : (Hset H).card ≤ s := by
  refine card_biUnion_le.trans ?_
  calc ∑ b : Fin s, ((H b).toFinset).card ≤ ∑ _b : Fin s, 1 :=
        sum_le_sum fun b _ => by cases H b <;> simp
    _ = s := by simp

lemma idx_eq_iff {n : ℕ} (hn : n < s * lam) (a : Fin s) (v : Fin lam) :
    v.val * s + a.val = n ↔ a = slotOf n ∧ v = roundOf (lam := lam) s n := by
  constructor
  · intro h
    rw [← idx_slot_round (lam := lam) hn] at h
    exact idx_inj h
  · rintro ⟨rfl, rfl⟩
    exact idx_slot_round hn

lemma Pset_succ (σ : Fin s → Fin lam → Option α) (n : ℕ) (J : Fin s → Fin lam) :
    MM.Pset o σ (n + 1) J = MM.Pset o σ n J ∪ (MM.prunedAt o σ n J).toFinset := by
  simp only [Pset, range_add_one, biUnion_insert]
  exact union_comm _ _

lemma pshadow_pre (σ : Fin s → Fin lam → Option α) {N : ℕ} (hN : N ≤ s * lam) :
    ∀ n ≤ N, ∀ J, MM.pshadow o (pre σ N) n J = MM.pshadow o σ n J
  | 0, _, _ => rfl
  | n + 1, hn, J => by
    have hlt : n < s * lam := by omega
    have e : pre σ N (slotOf n) (roundOf s n) = σ (slotOf n) (roundOf s n) :=
      pre_apply_lt (by rw [idx_slot_round hlt]; omega)
    simp only [pshadow, pstep, e, pshadow_pre σ hN n (by omega) J]

lemma pdist_pre (σ : Fin s → Fin lam → Option α) {n N : ℕ} (hnN : n ≤ N) (hN : N ≤ s * lam) :
    MM.pdist o (pre σ N) n = MM.pdist o σ n := by
  simp only [pdist, pshadow_pre σ hN n hnN]


section PstepLemmas

variable (MM) (o) (σ : Fin s → Fin lam → Option α) (n : ℕ) (J : Fin s → Fin lam)
  (H : Fin s → Option α)

lemma pstep_ne (hJ : J (slotOf n) ≠ roundOf s n) : MM.pstep o σ n J H = H := by
  simp [pstep, hJ]

lemma pstep_none (hJ : J (slotOf n) = roundOf s n) (hσ : σ (slotOf n) (roundOf s n) = none) :
    MM.pstep o σ n J H = H := by
  simp [pstep, hJ, hσ]

lemma pstep_o (hJ : J (slotOf n) = roundOf s n)
    (hσ : σ (slotOf n) (roundOf s n) = some (o (slotOf n))) : MM.pstep o σ n J H = H := by
  simp [pstep, hJ, hσ]

lemma pstep_pr {y : α} (hJ : J (slotOf n) = roundOf s n)
    (hσ : σ (slotOf n) (roundOf s n) = some y) (hy : y ≠ o (slotOf n))
    (hpr : MM.prunes H (slotOf n) y) :
    MM.pstep o σ n J H = Function.update H (slotOf n) none := by
  simp [pstep, hJ, hσ, hy, hpr]

lemma pstep_np {y : α} (hJ : J (slotOf n) = roundOf s n)
    (hσ : σ (slotOf n) (roundOf s n) = some y) (hy : y ≠ o (slotOf n))
    (hpr : ¬ MM.prunes H (slotOf n) y) :
    MM.pstep o σ n J H = Function.update H (slotOf n) (some y) := by
  simp [pstep, hJ, hσ, hy, hpr]

lemma prunedAt_pr {y : α} (hJ : J (slotOf n) = roundOf s n)
    (hσ : σ (slotOf n) (roundOf s n) = some y) (hy : y ≠ o (slotOf n))
    (hpr : MM.prunes (MM.pshadow o σ n J) (slotOf n) y) :
    MM.prunedAt o σ n J = some y := by
  simp [prunedAt, hJ, hσ, hy, hpr]

/-- An element pruned at update `n` is the element written there, outside `O`, on the event
`J_i = j`, and it is pruned by `Ĥ`. -/
lemma prunedAt_some {y : α} (h : MM.prunedAt o σ n J = some y) :
    J (slotOf n) = roundOf s n ∧ σ (slotOf n) (roundOf s n) = some y ∧ y ≠ o (slotOf n) ∧
      MM.prunes (MM.pshadow o σ n J) (slotOf n) y := by
  unfold prunedAt at h
  split_ifs at h with hJ
  cases hσ : σ (slotOf n) (roundOf s n) with
  | none => simp [hσ] at h
  | some z =>
    simp only [hσ] at h
    split_ifs at h with h2
    cases h
    exact ⟨hJ, rfl, h2.1, h2.2⟩

end PstepLemmas

/-- The hypothesis on the entries: invariant (I'). -/
def EntryInv (o : Fin s → α) (σ : Fin s → Fin lam → Option α) : Prop :=
  ∀ i j y, σ i j = some y → MM.Addable ∅ y ∧
    (y = o i ∨ ((∀ a, o a ≠ y) ∧ ∀ i' j', σ i' j' = some y → i' = i ∧ j' = j))

/-- **Invariants of the pruned shadow solution** (Lemma 6.4(i) and `R \ P ⊆ Ĥ`): after `n`
updates and for every outcome `J`,
(A) `Ĥ` is feasible in `𝕄_{∅,s}`;
(B) `Ĥ_a = o_a` if ticket `J_a` of slot `a` is not written yet;
(C) every `Ĥ_a ≠ ⊥` is `o_a`, or an element outside `O` that is the entry `τ_a(J_a)`;
(D) every written entry `Y_a = τ_a(J_a)` is `Ĥ_a` or has been pruned. -/
lemma pinv (σ : Fin s → Fin lam → Option α) (hent : MM.EntryInv o σ)
    (hO0 : (MM.residual ∅ MM.feasible_empty s).Feasible (univ.image o)) :
    ∀ n ≤ s * lam, ∀ J : Fin s → Fin lam,
      (MM.residual ∅ MM.feasible_empty s).Feasible (Hset (MM.pshadow o σ n J)) ∧
      (∀ a, n ≤ (J a).val * s + a.val → MM.pshadow o σ n J a = some (o a)) ∧
      (∀ a x, MM.pshadow o σ n J a = some x →
        x = o a ∨ ((∀ b, o b ≠ x) ∧ σ a (J a) = some x)) ∧
      (∀ a x, (J a).val * s + a.val < n → σ a (J a) = some x →
        MM.pshadow o σ n J a = some x ∨ x ∈ MM.Pset o σ n J)
  | 0, _, J => by
    refine ⟨?_, fun a _ => rfl, fun a x h => Or.inl (Option.some_injective _ h).symm,
      fun a x h => absurd h (Nat.not_lt_zero _)⟩
    convert hO0 using 2
    ext x; simp [Hset, pshadow, eq_comm]
  | n + 1, hn, J => by
    have hlt : n < s * lam := by omega
    obtain ⟨hA, hB, hC, hD⟩ := pinv σ hent hO0 n (by omega) J
    set i := slotOf (s := s) n
    set j := roundOf (lam := lam) s n
    set H := MM.pshadow o σ n J
    have hidx := idx_eq_iff (lam := lam) hlt
    have hPmono : MM.Pset o σ n J ⊆ MM.Pset o σ (n + 1) J := by
      rw [Pset_succ]; exact subset_union_left
    -- the elements of `Ĥ` other than slot `i` are not a non-`O` entry of slot `i`
    have hnotB : ∀ y, (∀ b, o b ≠ y) → (∃ j', σ i j' = some y) → y ∉ Bset H i := by
      rintro y hyO ⟨j', hj'⟩ hy
      obtain ⟨b, hb, hbH⟩ := mem_biUnion.mp hy
      have hbH' : H b = some y := by simpa using hbH
      rcases hC b y hbH' with h | ⟨-, hσb⟩
      · exact hyO b h.symm
      · rcases (hent i j' y hj').2 with h | ⟨-, hu⟩
        · exact hyO i h.symm
        · exact (mem_erase.mp hb).1 (hu b (J b) hσb).1
    -- the cases where `Ĥ` does not change
    have hsame : MM.pshadow o σ (n + 1) J = H →
        (∀ a x, (J a).val * s + a.val = n → σ a (J a) = some x →
          H a = some x ∨ x ∈ MM.Pset o σ (n + 1) J) →
        (MM.residual ∅ MM.feasible_empty s).Feasible (Hset (MM.pshadow o σ (n + 1) J)) ∧
        (∀ a, n + 1 ≤ (J a).val * s + a.val → MM.pshadow o σ (n + 1) J a = some (o a)) ∧
        (∀ a x, MM.pshadow o σ (n + 1) J a = some x →
          x = o a ∨ ((∀ b, o b ≠ x) ∧ σ a (J a) = some x)) ∧
        (∀ a x, (J a).val * s + a.val < n + 1 → σ a (J a) = some x →
          MM.pshadow o σ (n + 1) J a = some x ∨ x ∈ MM.Pset o σ (n + 1) J) := by
      intro he hnew
      rw [he]
      refine ⟨hA, fun a ha => hB a (by omega), hC, fun a x ha hx => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | ha
      · rcases hD a x ha hx with h | h
        · exact Or.inl h
        · exact Or.inr (hPmono h)
      · exact hnew a x ha hx
    have hpsucc : MM.pshadow o σ (n + 1) J = MM.pstep o σ n J H := rfl
    by_cases hJ : J i = j
    swap
    · refine hsame (by rw [hpsucc, pstep_ne MM o σ n J H hJ]) fun a x ha _ => ?_
      obtain ⟨rfl, h2⟩ := (hidx a (J a)).mp ha
      exact absurd h2 hJ
    cases hσ : σ i j with
    | none =>
      refine hsame (by rw [hpsucc, pstep_none MM o σ n J H hJ hσ]) fun a x ha hx => ?_
      obtain ⟨rfl, h2⟩ := (hidx a (J a)).mp ha
      rw [h2, hσ] at hx
      exact absurd hx (by simp)
    | some y =>
    by_cases hyo : y = o i
    · refine hsame (by rw [hpsucc, pstep_o MM o σ n J H hJ (hyo ▸ hσ)]) fun a x ha hx => ?_
      obtain ⟨rfl, h2⟩ := (hidx a (J a)).mp ha
      rw [h2, hσ] at hx
      cases hx
      left
      rw [hyo]
      exact hB _ (by rw [ha])
    have hyO : ∀ b, o b ≠ y := by
      rcases (hent i j y hσ).2 with h | ⟨h, -⟩
      · exact absurd h hyo
      · exact h
    have hyB : y ∉ Bset H i := hnotB y hyO ⟨j, hσ⟩
    -- the slots other than `i`
    have hother : ∀ v, MM.pshadow o σ (n + 1) J = Function.update H i v →
        (∀ a, a ≠ i → MM.pshadow o σ (n + 1) J a = H a) := by
      intro v he a ha
      rw [he, Function.update_of_ne ha]
    have hJi : (J i).val * s + i.val = n := by rw [hJ]; exact idx_slot_round hlt
    by_cases hpr : MM.prunes H i y
    · have he : MM.pshadow o σ (n + 1) J = Function.update H i none := by
        rw [hpsucc, pstep_pr MM o σ n J H hJ hσ hyo hpr]
      have hP : y ∈ MM.Pset o σ (n + 1) J := by
        rw [Pset_succ]
        refine mem_union_right _ ?_
        rw [prunedAt_pr MM o σ n J hJ hσ hyo hpr]
        simp
      refine ⟨?_, fun a ha => ?_, fun a x hx => ?_, fun a x ha hx => ?_⟩
      · rw [he, Hset_eq _ i, Function.update_self, Bset_update]
        simp only [Option.toFinset_none, empty_union]
        exact hA.subset (by rw [Hset_eq H i]; exact subset_union_right)
      · have hai : a ≠ i := by rintro rfl; omega
        rw [hother _ he a hai]; exact hB a (by omega)
      · have hai : a ≠ i := by rintro rfl; rw [he, Function.update_self] at hx; cases hx
        rw [hother _ he a hai] at hx; exact hC a x hx
      · by_cases hai : a = i
        · subst hai
          rw [hJ, hσ] at hx; cases hx
          exact Or.inr hP
        · rw [hother _ he a hai]
          rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | ha
          · rcases hD a x ha hx with h | h
            · exact Or.inl h
            · exact Or.inr (hPmono h)
          · exact absurd ((hidx a (J a)).mp ha).1 hai
    · have he : MM.pshadow o σ (n + 1) J = Function.update H i (some y) := by
        rw [hpsucc, pstep_np MM o σ n J H hJ hσ hyo hpr]
      refine ⟨?_, fun a ha => ?_, fun a x hx => ?_, fun a x ha hx => ?_⟩
      · rw [he, Hset_eq _ i, Function.update_self, Bset_update]
        simp only [Option.toFinset_some]
        have hBf : (MM.residual ∅ MM.feasible_empty s).Feasible (Bset H i) :=
          hA.subset (by rw [Hset_eq H i]; exact subset_union_right)
        have hnb : ¬ (trace (Bset H i) hBf).Blocks y := by
          intro hb; apply hpr; simp only [prunes, dif_pos hBf]; exact hb
        rw [← insert_eq]
        exact (feasible_insert_iff hBf hyB).mpr hnb
      · have hai : a ≠ i := by rintro rfl; omega
        rw [hother _ he a hai]; exact hB a (by omega)
      · by_cases hai : a = i
        · subst hai
          rw [he, Function.update_self] at hx; cases hx
          exact Or.inr ⟨hyO, by rw [hJ]; exact hσ⟩
        · rw [hother _ he a hai] at hx; exact hC a x hx
      · by_cases hai : a = i
        · subst hai
          rw [hJ, hσ] at hx; cases hx
          left; rw [he, Function.update_self]
        · rw [hother _ he a hai]
          rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | ha
          · rcases hD a x ha hx with h | h
            · exact Or.inl h
            · exact Or.inr (hPmono h)
          · exact absurd ((hidx a (J a)).mp ha).1 hai

/-- **Lemma 6.4(ii).** `ν_{a,j}` is a `t(s-1)`-distribution avoiding `o_a`. -/
lemma pdist_valid (σ : Fin s → Fin lam → Option α) (hent : MM.EntryInv o σ)
    (ho_inj : Function.Injective o)
    (hO0 : (MM.residual ∅ MM.feasible_empty s).Feasible (univ.image o))
    {t : ℕ} (ht : MM.FreqLe' t) {d : ℕ} (hd : t * (s - 1) ≤ d) {n : ℕ} (hn : n < s * lam) :
    (MM.pdist o σ n).IsD d ∧ (MM.pdist o σ n).Avoids (o (slotOf n)) := by
  set i := slotOf (s := s) n
  set j := roundOf (lam := lam) s n
  refine ⟨fun J => ?_, fun J => ?_⟩
  · simp only [pdist]
    split_ifs with h
    · refine (trace_size_le (residual_freqLe ∅ MM.feasible_empty s ht) _ _).trans ?_
      exact le_trans (Nat.mul_le_mul_left t (Bset_card_le _ _)) hd
    · simp [Profile.empty, Profile.size]
  · set J' := Function.update J i j
    obtain ⟨hA, hB, hC, -⟩ := pinv σ hent hO0 n hn.le J'
    have hHi : MM.pshadow o σ n J' i = some (o i) := by
      apply hB
      rw [show J' i = j from Function.update_self .., idx_slot_round hn]
    have hoB : o i ∉ Bset (MM.pshadow o σ n J') i := by
      intro h
      obtain ⟨b, hb, hbH⟩ := mem_biUnion.mp h
      have hbH' : MM.pshadow o σ n J' b = some (o i) := by simpa using hbH
      rcases hC b (o i) hbH' with h | ⟨h, -⟩
      · exact (mem_erase.mp hb).1 (ho_inj h.symm)
      · exact h i rfl
    have hins : (MM.residual ∅ MM.feasible_empty s).Feasible
        (insert (o i) (Bset (MM.pshadow o σ n J') i)) := by
      rw [insert_eq]
      convert hA using 1
      rw [Hset_eq _ i, hHi]; rfl
    simp only [pdist]
    split_ifs with h
    · exact (feasible_insert_iff h hoB).mp hins
    · rintro ⟨a, ha⟩
      have hL := residual_loopless ∅ MM.feasible_empty (s := s)
        (Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)) a
      simp [Profile.empty, hL] at ha

end Lemmas


section BranchB

variable {s lam : ℕ} [NeZero s] [NeZero lam] (MM : Matchoid α l) (f : Finset α → ℝ) (d : ℕ)
  (δ : ℝ)

/-- The properties of update number `n` on the good branch of setting (ii) (Lemma 6.1):
if `w(o_i) < 0`, the ticket is left empty; otherwise it writes `y = o_i`, or a `y ∉ O` that is
not an entry yet, with `y ∈ D_i`, `w(y) ≥ w(o_i)` and `ν_{i,j}[y] ≤ δ`. -/
def PupdB (o : Fin s → α) (τ : Fin s → Fin lam → Option α) (n : ℕ) : Prop :=
  (τ (slotOf n) (roundOf s n) = none ∧
    weight f ∅ (pre τ n) (slotOf n) (o (slotOf n)) < 0) ∨
  ∃ y, τ (slotOf n) (roundOf s n) = some y ∧
    (y = o (slotOf n) ∨ ((∀ a, o a ≠ y) ∧ y ∉ entries (pre τ n))) ∧
    y ∈ MM.mdomain (pre τ n) (slotOf n) ∧
    0 ≤ weight f ∅ (pre τ n) (slotOf n) (o (slotOf n)) ∧
    weight f ∅ (pre τ n) (slotOf n) (o (slotOf n)) ≤ weight f ∅ (pre τ n) (slotOf n) y ∧
    (MM.pdist o (pre τ n) n).prob y ≤ δ ∧
    y ∈ MM.mcand f d δ (pre τ n) n

lemma PupdB_pre (o : Fin s → α) (τ : Fin s → Fin lam → Option α) {n N : ℕ} (hnN : n < N)
    (hn : n < s * lam) : MM.PupdB f d δ o (pre τ N) n ↔ MM.PupdB f d δ o τ n := by
  unfold PupdB
  rw [pre_pre τ hnN.le, pre_apply_lt (by rw [idx_slot_round hn]; exact hnN)]

/-- Invariant (I') on a branch of setting (ii). -/
lemma invB {o : Fin s → α} {τ : Fin s → Fin lam → Option α} {N : ℕ} (hpre : pre τ N = τ)
    (hP : ∀ n < N, MM.PupdB f d δ o τ n) : MM.EntryInv o τ := by
  have hlt : ∀ i' j', τ i' j' ≠ none → j'.val * s + i'.val < N := by
    intro i' j' h'
    by_contra hge
    rw [← hpre, pre_apply_ge (not_lt.mp hge)] at h'
    exact h' rfl
  have key : ∀ i' j' y', τ i' j' = some y' →
      (y' = o i' ∨ ((∀ a, o a ≠ y') ∧ y' ∉ entries (pre τ (j'.val * s + i'.val)))) ∧
      MM.Addable ∅ y' := by
    intro i' j' y' h'
    obtain ⟨e1, e2⟩ := slot_round_of_idx (lam := lam) i' j'
    rcases hP _ (hlt i' j' (by simp [h'])) with ⟨hnone, -⟩ | ⟨y'', hy'', hO, hD, -⟩
    · rw [e1, e2, h'] at hnone; cases hnone
    rw [e1, e2, h'] at hy''
    rw [e1] at hO
    cases hy''
    exact ⟨hO, (mem_filter.mp hD).2.1⟩
  intro i j y h
  obtain ⟨hO, hA⟩ := key i j y h
  refine ⟨hA, ?_⟩
  rcases hO with hO | ⟨hO, hfresh⟩
  · exact Or.inl hO
  refine Or.inr ⟨hO, fun i' j' h' => ?_⟩
  obtain ⟨hO' | ⟨-, hfresh'⟩, -⟩ := key i' j' y h'
  · exact absurd hO'.symm (hO i')
  rcases lt_trichotomy (j.val * s + i.val) (j'.val * s + i'.val) with hc | hc | hc
  · exact absurd (mem_entries.mpr ⟨i, j, by rw [pre_apply_lt hc]; exact h⟩) hfresh'
  · exact ⟨(idx_inj hc).1.symm, (idx_inj hc).2.symm⟩
  · exact absurd (mem_entries.mpr ⟨i', j', by rw [pre_apply_lt hc]; exact h'⟩) hfresh

/-- **Lemma 6.1** in setting (ii), with the distributions `ν_{a,j}` of the pruned shadow
solution: there is a branch completing all `sλ` updates with the properties `PupdB`. -/
theorem branchB {t : ℕ} (ht : MM.FreqLe' t) (hd : t * (s - 1) ≤ d) (hd0 : 0 < d)
    (hδ : 0 ≤ δ) (o : Fin s → α) (ho_inj : Function.Injective o)
    (ho_add : ∀ a, MM.Addable ∅ (o a))
    (hO0 : (MM.residual ∅ MM.feasible_empty s).Feasible (univ.image o)) (exact : Prop) :
    ∀ m ≤ s * lam, ∀ τ : Fin s → Fin lam → Option α, pre τ (s * lam - m) = τ →
      (∀ n < s * lam - m, MM.PupdB f d δ o τ n) →
      ∃ τf : Fin s → Fin lam → Option α, pre τf (s * lam) = τf ∧
        (∀ n < s * lam, MM.PupdB f d δ o τf n) ∧
        MM.mfill f d δ exact 0 τf ⊆ MM.mfill f d δ exact m τ := by
  intro m
  induction m with
  | zero =>
    intro _ τ hpre hP
    exact ⟨τ, by simpa using hpre, by simpa using hP, subset_refl _⟩
  | succ m ih =>
  intro hm τ hpre hP
  set n := s * lam - (m + 1) with hn_def
  have hn : n < s * lam := by omega
  set i : Fin s := slotOf n
  set j : Fin lam := roundOf s n
  set C := MM.mcand f d δ τ n
  have hfill : MM.mfill f d δ exact (m + 1) τ =
      (C.biUnion fun y => MM.mfill f d δ exact m (upd τ i j y)) ∪ MM.mfill f d δ exact m τ := rfl
  have hent := invB MM f d δ hpre hP
  have hidx : j.val * s + i.val = n := idx_slot_round hn
  have hτn : τ i j = none := by rw [← hpre, pre_apply_ge hidx.ge]
  by_cases hneg : weight f ∅ τ i (o i) < 0
  · -- the blank branch
    have hpre' : pre τ (s * lam - m) = τ := by
      funext i' j'
      simp only [pre]
      split_ifs with h
      · rfl
      · rcases Nat.lt_or_ge (j'.val * s + i'.val) n with h' | h'
        · omega
        · rw [← hpre, pre_apply_ge h']
    have hP' : ∀ n' < s * lam - m, MM.PupdB f d δ o τ n' := by
      intro n' hn'
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : n' < n + 1)) with h | h
      · exact hP n' h
      · subst h
        left
        rw [hpre]
        exact ⟨hτn, hneg⟩
    obtain ⟨τf, h1, h2, h3⟩ := ih (by omega) τ hpre' hP'
    refine ⟨τf, h1, h2, h3.trans ?_⟩
    rw [hfill]
    exact subset_union_right
  push Not at hneg
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
  obtain ⟨hIsD, havoid⟩ := pdist_valid τ hent ho_inj hO0 ht hd hn
  have hoD : o i ∈ MM.mdomain τ i := by
    refine mem_filter.mpr ⟨mem_univ _, ho_add i, fun a ha j' h => ?_⟩
    rcases (hent a j' (o i) h).2 with he | ⟨hO, -⟩
    · exact ha (ho_inj he).symm
    · exact hO i rfl
  set X : Finset α := (univ.image o).erase (o i) ∪
    ((univ : Finset (Fin lam)).biUnion fun j' => (τ i j').toFinset).filter fun x => ∀ a, o a ≠ x
    with hX
  have hXcard : X.card < s + lam := by
    have h1 : ((univ.image o).erase (o i)).card ≤ s - 1 := by
      rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ _))]
      have := card_image_le (s := (univ : Finset (Fin s))) (f := o)
      simp only [card_univ, Fintype.card_fin] at this
      omega
    have h2 : (((univ : Finset (Fin lam)).biUnion fun j' => (τ i j').toFinset).filter
        fun x => ∀ a, o a ≠ x).card ≤ lam := by
      refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
      calc ∑ j' : Fin lam, ((τ i j').toFinset).card ≤ ∑ _j' : Fin lam, 1 :=
            sum_le_sum fun j' _ => by cases τ i j' <;> simp
        _ = lam := by simp
    have : X.card ≤ ((univ.image o).erase (o i)).card +
        (((univ : Finset (Fin lam)).biUnion fun j' => (τ i j').toFinset).filter
          fun x => ∀ a, o a ≠ x).card := card_union_le _ _
    omega
  have hoX : o i ∉ X := by
    rw [hX, mem_union, not_or]
    exact ⟨fun h => (mem_erase.mp h).1 rfl, fun h => (mem_filter.mp h).2 i rfl⟩
  obtain ⟨y, hyC, hyX, hwy, hpy⟩ := layered_spec (residual_loopless ∅ MM.feasible_empty hs1) hd0
    hδ (weight f ∅ τ i) (s + lam) (MM.mdomain τ i) X (o i) hoD hoX hXcard _ hIsD havoid
  have hyC' : y ∈ C := hyC
  have hyD : y ∈ MM.mdomain τ i := layered_subset d δ _ _ _ hyC
  have hyprop : y = o i ∨ ((∀ a, o a ≠ y) ∧ y ∉ entries τ) := by
    by_cases hyo : y = o i
    · exact Or.inl hyo
    right
    have hyO : ∀ a, o a ≠ y := by
      intro a ha
      exact hyX (mem_union_left _ (mem_erase.mpr ⟨hyo, ha ▸ mem_image_of_mem _ (mem_univ _)⟩))
    refine ⟨hyO, fun hy => ?_⟩
    obtain ⟨a, j', h⟩ := mem_entries.mp hy
    by_cases ha : a = i
    · subst ha
      exact hyX (mem_union_right _ (mem_filter.mpr ⟨mem_biUnion.mpr ⟨j', mem_univ _, by
        simp [h]⟩, hyO⟩))
    · exact (mem_filter.mp hyD).2.2 a ha j' h
  set τ' := upd τ i j y with hτ'
  have hagree : ∀ i' j', j'.val * s + i'.val ≠ n → τ' i' j' = τ i' j' := by
    intro i' j' hne
    rw [hτ', upd_apply, if_neg]
    rintro ⟨rfl, rfl⟩; exact hne hidx
  have hpre' : pre τ' (s * lam - m) = τ' := by
    funext i' j'
    simp only [pre]
    split_ifs with h
    · rfl
    · rw [hagree i' j' (by omega), ← hpre, pre_apply_ge (by omega)]
  have hpreN : pre τ' n = τ := by
    funext i' j'
    simp only [pre]
    split_ifs with h
    · rw [hagree i' j' (by omega), ← hpre, pre_apply_lt h]
    · rw [← hpre, pre_apply_ge (not_lt.mp h)]
  have hP' : ∀ n' < s * lam - m, MM.PupdB f d δ o τ' n' := by
    intro n' hn'
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : n' < n + 1)) with h | h
    · have e : pre τ' (n' + 1) = pre τ (n' + 1) := by
        funext i' j'
        simp only [pre]
        split_ifs with h1
        · exact hagree i' j' (by omega)
        · rfl
      rw [← PupdB_pre MM f d δ o τ' (Nat.lt_succ_self n') (by omega), e,
        PupdB_pre MM f d δ o τ (Nat.lt_succ_self n') (by omega)]
      exact hP n' (by omega)
    · subst h
      right
      refine ⟨y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hτ', upd_apply, if_pos ⟨rfl, rfl⟩]
      · rw [hpreN]; exact hyprop
      · rw [hpreN]; exact hyD
      · rw [hpreN]; exact hneg
      · rw [hpreN]; exact hwy
      · rw [hpreN]; exact hpy
      · rw [hpreN]; exact hyC'
  obtain ⟨τf, h1, h2, h3⟩ := ih (by omega) τ' hpre' hP'
  refine ⟨τf, h1, h2, h3.trans ?_⟩
  rw [hfill]
  intro S hS
  exact mem_union_left _ (mem_biUnion.mpr ⟨y, hyC', hS⟩)

end BranchB

end Matchoid

end

end MatchoidFPT
