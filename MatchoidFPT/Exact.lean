module

public import MatchoidFPT.NoRestart
public import MatchoidFPT.CandSize

@[expose] public section

namespace MatchoidFPT

/-!
# The algorithm of Theorem 1.1 without restarts (Section 5) and its good branch

* `Matchoid.reserve`: the reserve set `C₀ = Rep(U_∅, 0)` in `𝕄_{∅,k}`, with the parameter `q`.
* `Matchoid.xdomain`, `xcand`, `xleaves`, `xfill`, `xsearch`: Algorithm 3 (`Search(A)` with
  nested `Fill`). The domain `D_i` consists of the elements of `U_A \ C₀` that are not an
  entry of another row, the candidates are `Rep(D_i, w)` in `𝕄_{A,s}`, every
  update also has the blank branch, and a leaf examines the feasible sets `A ∪ R ∪ Y` of size
  `k` with `Y ⊆ C₀ \ A`. `xsearch` returns the set of examined solutions.
* `Matchoid.xalgorithm`: a set of maximum value among the sets examined by `Search(A)` for the
  feasible `A ⊆ C₀` with `|A| ≤ k`.
* `Matchoid.PupdX`, `Matchoid.branchX`: Lemma 6.4 (the good branch).
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} [Fintype α] {l : ℕ}

section Defs

variable (MM : Matchoid α l) (f : Finset α → ℝ) (q : ℕ) (δ : ℝ)

variable {s lam : ℕ}

end Defs

section Branch

variable {s lam : ℕ} [NeZero s] [NeZero lam] (MM : Matchoid α l) (f : Finset α → ℝ) (q : ℕ)
  (δ : ℝ) (k : ℕ) (A : Finset α) (hA : MM.Feasible A) (C0 : Finset α)

/-- The properties of update number `n` on the good branch (Lemma 6.4): if `w(o_i) < 0`, the
cell is left empty; otherwise it writes `y = o_i`, or a `y ∉ O` that is not an entry yet,
with `y ∈ D_i`, `w(y) ≥ w(o_i)` and `μ_{i,j}[y] ≤ δ`. -/
def PupdX (o : Fin s → α) (τ : Fin s → Fin lam → Option α) (n : ℕ) : Prop :=
  (τ (slotOf n) (roundOf s n) = none ∧
    weight f A (pre τ n) (slotOf n) (o (slotOf n)) < 0) ∨
  ∃ y, τ (slotOf n) (roundOf s n) = some y ∧
    (y = o (slotOf n) ∨ ((∀ a, o a ≠ y) ∧ y ∉ entries (pre τ n))) ∧
    y ∈ MM.xdomain A C0 (pre τ n) (slotOf n) ∧
    0 ≤ weight f A (pre τ n) (slotOf n) (o (slotOf n)) ∧
    weight f A (pre τ n) (slotOf n) (o (slotOf n)) ≤ weight f A (pre τ n) (slotOf n) y ∧
    (shadowDist A hA o (pre τ n) (slotOf n)).prob y ≤ δ ∧
    y ∈ MM.xcand f q A hA C0 (pre τ n) n

lemma PupdX_pre (o : Fin s → α) (τ : Fin s → Fin lam → Option α) {n N : ℕ} (hnN : n < N)
    (hn : n < s * lam) : MM.PupdX f q δ A hA C0 o (pre τ N) n ↔ MM.PupdX f q δ A hA C0 o τ n := by
  unfold PupdX
  rw [pre_pre τ hnN.le, pre_apply_lt (by rw [idx_slot_round hn]; exact hnN)]

/-- Invariant (I'), together with `y ∈ U_A \ C₀` for every entry `y`. -/
def EntryInvX (o : Fin s → α) (σ : Fin s → Fin lam → Option α) : Prop :=
  ∀ i j y, σ i j = some y → MM.Addable A y ∧ y ∉ C0 ∧
    (y = o i ∨ ((∀ a, o a ≠ y) ∧ ∀ i' j', σ i' j' = some y → i' = i ∧ j' = j))

lemma invX {o : Fin s → α} {τ : Fin s → Fin lam → Option α} {N : ℕ} (hpre : pre τ N = τ)
    (hP : ∀ n < N, MM.PupdX f q δ A hA C0 o τ n) : MM.EntryInvX A C0 o τ := by
  have hlt : ∀ i' j', τ i' j' ≠ none → j'.val * s + i'.val < N := by
    intro i' j' h'
    by_contra hge
    rw [← hpre, pre_apply_ge (not_lt.mp hge)] at h'
    exact h' rfl
  have key : ∀ i' j' y', τ i' j' = some y' →
      (y' = o i' ∨ ((∀ a, o a ≠ y') ∧ y' ∉ entries (pre τ (j'.val * s + i'.val)))) ∧
      MM.Addable A y' ∧ y' ∉ C0 := by
    intro i' j' y' h'
    obtain ⟨e1, e2⟩ := slot_round_of_idx (lam := lam) i' j'
    rcases hP _ (hlt i' j' (by simp [h'])) with ⟨hnone, -⟩ | ⟨y'', hy'', hO, hD, -⟩
    · rw [e1, e2, h'] at hnone; cases hnone
    rw [e1, e2, h'] at hy''
    rw [e1] at hO
    cases hy''
    exact ⟨hO, (mem_filter.mp hD).2.1, (mem_filter.mp hD).2.2.1⟩
  intro i j y h
  obtain ⟨hO, hA', hC⟩ := key i j y h
  refine ⟨hA', hC, ?_⟩
  rcases hO with hO | ⟨hO, hfresh⟩
  · exact Or.inl hO
  refine Or.inr ⟨hO, fun i' j' h' => ?_⟩
  obtain ⟨hO' | ⟨-, hfresh'⟩, -⟩ := key i' j' y h'
  · exact absurd hO'.symm (hO i')
  rcases lt_trichotomy (j.val * s + i.val) (j'.val * s + i'.val) with hc | hc | hc
  · exact absurd (mem_entries.mpr ⟨i, j, by rw [pre_apply_lt hc]; exact h⟩) hfresh'
  · exact ⟨(idx_inj hc).1.symm, (idx_inj hc).2.symm⟩
  · exact absurd (mem_entries.mpr ⟨i', j', by rw [pre_apply_lt hc]; exact h'⟩) hfresh

variable {MM A C0} in
lemma EntryInvX.slot_o {o : Fin s → α} {τ : Fin s → Fin lam → Option α}
    (hent : MM.EntryInvX A C0 o τ) (ho_inj : Function.Injective o) {a i : Fin s}
    {j : Fin lam} (h : τ a j = some (o i)) : a = i := by
  rcases (hent a j (o i) h).2.2 with he | ⟨hO, -⟩
  · exact (ho_inj he).symm
  · exact absurd rfl (hO i)

variable {MM A C0} in
lemma EntryInvX.slot_eq {o : Fin s → α} {τ : Fin s → Fin lam → Option α}
    (hent : MM.EntryInvX A C0 o τ) (ho_inj : Function.Injective o)
    {i i' : Fin s} {j j' : Fin lam} {y : α}
    (h : τ i j = some y) (h' : τ i' j' = some y) : i' = i := by
  rcases (hent i j y h).2.2 with rfl | ⟨hO, hu⟩
  · exact hent.slot_o ho_inj h'
  · exact (hu i' j' h').1

/-- The random set `B_{i,j}` of Lemma 6.2: `H_{-i}` if `H_{-i} + o_i` is feasible in `𝕄_{A,s}`,
and `∅` otherwise. -/
def shadowB (o : Fin s → α) (τ : Fin s → Fin lam → Option α) (i : Fin s) (J : Fin s → Fin lam) :
    Finset α :=
  if (MM.residual A hA s).Feasible (insert (o i) (shadowMinus o τ i J)) then shadowMinus o τ i J
  else ∅

/-- `B_{i,j}` is feasible in `𝕄_{A,s}`, has at most `s` elements, and `o_i` does not fail for it. -/
lemma shadowB_spec {o : Fin s → α} (ho_inj : Function.Injective o) (ho_add : ∀ a, MM.Addable A (o a))
    {τ : Fin s → Fin lam → Option α} (hent : MM.EntryInvX A C0 o τ) (i : Fin s)
    (J : Fin s → Fin lam) :
    (MM.residual A hA s).Feasible (MM.shadowB A hA o τ i J) ∧
      (MM.shadowB A hA o τ i J).card ≤ s ∧
      ¬ (MM.residual A hA s).Fails (MM.shadowB A hA o τ i J) (o i) := by
  have hnot : ∀ a, a ≠ i → ∀ j, τ a j ≠ some (o i) := by
    intro a ha j h
    exact ha (hent.slot_o ho_inj h)
  have hnotB : o i ∉ shadowMinus o τ i J := by
    intro h
    obtain ⟨a, ha, he⟩ := mem_image.mp h
    cases hτ : τ a (J a) with
    | none =>
      rw [hτ, Option.getD_none] at he
      exact (mem_erase.mp ha).1 (ho_inj he)
    | some y =>
      rw [hτ, Option.getD_some] at he
      subst he
      exact hnot a (mem_erase.mp ha).1 _ hτ
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
  unfold shadowB
  split_ifs with h
  · refine ⟨h.subset (subset_insert _ _), ?_, ?_⟩
    · calc (shadowMinus o τ i J).card ≤ (univ.erase i).card := card_image_le
        _ ≤ s := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
    · rintro (h1 | h1)
      · exact hnotB h1
      · exact h1 h
  · refine ⟨(MM.residual A hA s).feasible_empty, by simp, ?_⟩
    rintro (h1 | h1)
    · simp at h1
    · apply h1
      rw [residual_feasible_iff A hA s (by simpa using ho_add i) (by simpa using hs1)]
      have := (ho_add i).2
      rwa [insert_eq, union_comm] at this

/-- `μ_{i,j}[y] ≤ Pr[y fails for B_{i,j}]`. -/
lemma shadow_prob_le (o : Fin s → α) (τ : Fin s → Fin lam → Option α) (i : Fin s) (y : α) :
    (shadowDist A hA o τ i).prob y ≤
      ((univ.filter fun J => (MM.residual A hA s).Fails (MM.shadowB A hA o τ i J) y).card : ℝ) /
        (lam : ℝ) ^ s := by
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
  have hblk : ∀ J, (shadowDist A hA o τ i).Z J |>.Blocks y →
      (MM.residual A hA s).Fails (MM.shadowB A hA o τ i J) y := by
    intro J hb
    simp only [shadowDist, shadowB] at hb ⊢
    split_ifs at hb ⊢ with h
    · by_cases hy : y ∈ shadowMinus o τ i J
      · exact Or.inl hy
      · exact Or.inr fun h' =>
          (feasible_insert_iff (h.subset (subset_insert _ _)) hy).mp h' hb
    · exfalso
      obtain ⟨a, ha⟩ := hb
      have hL := residual_loopless A hA hs1 a
      simp [Profile.empty, hL] at ha
  unfold Dist.prob
  calc (∑ J, if ((shadowDist A hA o τ i).Z J).Blocks y then (shadowDist A hA o τ i).p J else 0)
      ≤ ∑ J : Fin s → Fin lam,
          if (MM.residual A hA s).Fails (MM.shadowB A hA o τ i J) y then 1 / (lam : ℝ) ^ s
          else 0 := by
        apply sum_le_sum
        intro J _
        by_cases hb : ((shadowDist A hA o τ i).Z J).Blocks y
        · rw [if_pos hb, if_pos (hblk J hb)]; rfl
        · rw [if_neg hb]; split_ifs <;> positivity
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]; ring

/-- **Lemma 6.4**: there is a branch completing all `sλ` updates with the properties `PupdX`.
The parameters satisfy `q ≥ (t + 1) k ν + h`, `h ≥ s + λ` and `Q (1 - δ)^ν < 1` with
`Q = ((t + 1) k q + 2)^{2(t + 1)k}` (Lemma 5.1). -/
theorem branchX {t : ℕ} (ht : MM.FreqLe' t) {ν h : ℕ} (hsk : s ≤ k) (hq1 : 1 ≤ q)
    (hq : (t + 1) * k * ν + h ≤ q) (hh : s + lam ≤ h) (hδ1 : δ ≤ 1)
    (hQ : ((((t + 1) * k * q + 2) ^ (2 * ((t + 1) * k)) : ℕ) : ℝ) * (1 - δ) ^ ν < 1)
    (o : Fin s → α) (ho_inj : Function.Injective o)
    (ho_add : ∀ a, MM.Addable A (o a)) (ho_C0 : ∀ a, o a ∉ C0) :
    ∀ m ≤ s * lam, ∀ τ : Fin s → Fin lam → Option α, pre τ (s * lam - m) = τ →
      (∀ n < s * lam - m, MM.PupdX f q δ A hA C0 o τ n) →
      ∃ τf : Fin s → Fin lam → Option α, pre τf (s * lam) = τf ∧
        (∀ n < s * lam, MM.PupdX f q δ A hA C0 o τf n) ∧
        MM.xfill f q k A hA C0 0 τf ⊆ MM.xfill f q k A hA C0 m τ := by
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
  set C := MM.xcand f q A hA C0 τ n
  have hfill : MM.xfill f q k A hA C0 (m + 1) τ =
      (C.biUnion fun y => MM.xfill f q k A hA C0 m (upd τ i j y)) ∪
        MM.xfill f q k A hA C0 m τ := rfl
  have hent := invX MM f q δ A hA C0 hpre hP
  have hidx : j.val * s + i.val = n := idx_slot_round hn
  have hτn : τ i j = none := by rw [← hpre, pre_apply_ge hidx.ge]
  by_cases hneg : weight f A τ i (o i) < 0
  · -- the blank branch
    have hpre' : pre τ (s * lam - m) = τ := by
      funext i' j'
      simp only [pre]
      split_ifs with h
      · rfl
      · rcases Nat.lt_or_ge (j'.val * s + i'.val) n with h' | h'
        · omega
        · rw [← hpre, pre_apply_ge h']
    have hP' : ∀ n' < s * lam - m, MM.PupdX f q δ A hA C0 o τ n' := by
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
  have hoD : o i ∈ MM.xdomain A C0 τ i := by
    refine mem_filter.mpr ⟨mem_univ _, ho_add i, ho_C0 i, fun a ha j' h => ?_⟩
    exact ha (hent.slot_o ho_inj h)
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
  -- Lemma 4.7(ii) in `𝕄_{A,s}`, with `B = B_{i,j}`
  set N := MM.residual A hA s
  have hL : N.Loopless := residual_loopless A hA hs1
  have htN : N.FreqLe' t := residual_freqLe A hA s ht
  have hcand : N.IsCand q (MM.xdomain A C0 τ i) (weight f A τ i) C :=
    rep_isCand hL (residual_rankLe A hA s) q _ _
  have hq' : (t + 1) * s * ν + h ≤ q :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsk)) _) hq
  have hCcard : (C.card : ℝ) * (1 - δ) ^ ν < 1 := by
    have h1 : C.card ≤ ((t + 1) * s * q + 2) ^ (2 * ((t + 1) * s)) :=
      rep'_card_le hL htN (residual_rankLe A hA s) hs1 hq1 _ _
    have h2 : ((t + 1) * s * q + 2) ^ (2 * ((t + 1) * s)) ≤
        ((t + 1) * k * q + 2) ^ (2 * ((t + 1) * k)) := by
      calc ((t + 1) * s * q + 2) ^ (2 * ((t + 1) * s)) ≤
            ((t + 1) * k * q + 2) ^ (2 * ((t + 1) * s)) := by
            apply Nat.pow_le_pow_left
            have := Nat.mul_le_mul_right q (Nat.mul_le_mul_left (t + 1) hsk)
            omega
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by
            have := Nat.mul_le_mul_left (t + 1) hsk; omega)
    have h3 : (C.card : ℝ) ≤ ((((t + 1) * k * q + 2) ^ (2 * ((t + 1) * k)) : ℕ) : ℝ) := by
      exact_mod_cast h1.trans h2
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith) _)) hQ
  obtain ⟨y, hyC, hyX, hwy, hcnt⟩ := extend_ii hL htN hq' hcand hoD hoX
    (by omega : X.card ≤ h) (MM.shadowB A hA o τ i)
    (fun J => shadowB_spec MM A hA C0 ho_inj ho_add hent i J) hδ1 hCcard
  have hpy : (shadowDist A hA o τ i).prob y ≤ δ := by
    refine (shadow_prob_le MM A hA o τ i y).trans ?_
    have hlam : (0 : ℝ) < (lam : ℝ) ^ s := by
      have : (0 : ℝ) < lam := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne lam)
      positivity
    rw [div_le_iff₀ hlam]
    have : (Fintype.card (Fin s → Fin lam) : ℝ) = (lam : ℝ) ^ s := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
    rw [this] at hcnt; exact hcnt
  have hyC' : y ∈ C := hyC
  have hyD : y ∈ MM.xdomain A C0 τ i := rep'_subset _ _ _ _ hyC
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
    · exact (mem_filter.mp hyD).2.2.2 a ha j' h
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
  have hP' : ∀ n' < s * lam - m, MM.PupdX f q δ A hA C0 o τ' n' := by
    intro n' hn'
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : n' < n + 1)) with h | h
    · have e : pre τ' (n' + 1) = pre τ (n' + 1) := by
        funext i' j'
        simp only [pre]
        split_ifs with h1
        · exact hagree i' j' (by omega)
        · rfl
      rw [← PupdX_pre MM f q δ A hA C0 o τ' (Nat.lt_succ_self n') (by omega), e,
        PupdX_pre MM f q δ A hA C0 o τ (Nat.lt_succ_self n') (by omega)]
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

end Branch

end Matchoid

end

end MatchoidFPT
