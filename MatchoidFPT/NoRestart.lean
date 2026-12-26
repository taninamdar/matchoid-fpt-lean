module

public import MatchoidFPT.Analysis

@[expose] public section

namespace MatchoidFPT

/-!
# Search without restarts (Section 6): the procedure `BlankSearch(s)` and the good branch

* `Matchoid.mfill`, `Matchoid.msearch`: Algorithm 4 (`BlankSearch(s)` with `BlankFill`).
  There are no recursive branches. The domain `D_i` of an update of slot `i` excludes only
  the entries of the other slots, the candidates are `LayeredRep(D_i, w, s + λ)` computed in
  `𝕄_{∅,s}`, and every update also has the blank branch. A leaf examines every feasible
  subset `Q` of every outcome of `R` (of size exactly `s` if `exact` holds).
* `Matchoid.PupdM`: the properties of an update on the good branch, with invariant (I').
* `Matchoid.branchM`: Lemma 6.1 in the case without blank tickets (setting (i)).
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} [Fintype α] {l : ℕ}

section Defs

variable {s lam : ℕ} (MM : Matchoid α l) (f : Finset α → ℝ) (d : ℕ) (δ : ℝ)

/-- The domain `D_i`: elements of `U_∅` that are not an entry of a slot other than `i`. -/
def mdomain (τ : Fin s → Fin lam → Option α) (i : Fin s) : Finset α :=
  univ.filter fun x => MM.Addable ∅ x ∧ ∀ a, a ≠ i → ∀ j, τ a j ≠ some x

/-- The candidates `LayeredRep(D_i, w, s + λ)` of update number `n`, computed in `𝕄_{∅,s}`. -/
def mcand [NeZero s] [NeZero lam] (τ : Fin s → Fin lam → Option α) (n : ℕ) : Finset α :=
  (MM.residual ∅ MM.feasible_empty s).layered d δ (weight f ∅ τ (slotOf n)) (s + lam)
    (MM.mdomain τ (slotOf n))

/-- The sets examined at a leaf: the feasible subsets of the outcomes of `R`
(of size exactly `s` if `exact` holds). -/
def mleaves (exact : Prop) (τ : Fin s → Fin lam → Option α) : Finset (Finset α) :=
  ((univ : Finset (Fin s → Fin lam)).biUnion fun J => (Rset τ J).powerset).filter
    fun Q => MM.Feasible Q ∧ (exact → Q.card = s)

/-- `BlankFill(τ, i, j)` with `m` updates remaining: the branches of the candidates and the
blank branch. -/
def mfill [NeZero s] [NeZero lam] (exact : Prop) :
    ℕ → (Fin s → Fin lam → Option α) → Finset (Finset α)
  | 0, τ => MM.mleaves exact τ
  | m + 1, τ =>
    ((MM.mcand f d δ τ (s * lam - (m + 1))).biUnion fun y =>
      mfill exact m (upd τ (slotOf (s * lam - (m + 1))) (roundOf s (s * lam - (m + 1))) y)) ∪
    mfill exact m τ

/-- `BlankSearch(s)` (Algorithm 4): the set of examined solutions. -/
def msearch (exact : Prop) (s lam : ℕ) [NeZero s] [NeZero lam] : Finset (Finset α) :=
  MM.mfill f d δ (s := s) (lam := lam) exact (s * lam) fun _ _ => none

end Defs

section Branch

variable {s lam : ℕ} [NeZero s] [NeZero lam] (MM : Matchoid α l) (f : Finset α → ℝ) (d : ℕ)
  (δ : ℝ)

/-- The properties of update number `n` on the good branch of setting (i) (Lemma 6.1):
it writes `y = o_i`, or a `y ∉ O` that is not an entry yet, with `y ∈ D_i`, `w(y) ≥ w(o_i)`
and `μ_{i,j}[y] ≤ δ`. -/
def PupdM (o : Fin s → α) (τ : Fin s → Fin lam → Option α) (n : ℕ) : Prop :=
  ∃ y, τ (slotOf n) (roundOf s n) = some y ∧
    (y = o (slotOf n) ∨ ((∀ a, o a ≠ y) ∧ y ∉ entries (pre τ n))) ∧
    y ∈ MM.mdomain (pre τ n) (slotOf n) ∧
    weight f ∅ (pre τ n) (slotOf n) (o (slotOf n)) ≤ weight f ∅ (pre τ n) (slotOf n) y ∧
    (shadowDist ∅ MM.feasible_empty o (pre τ n) (slotOf n)).prob y ≤ δ ∧
    y ∈ MM.mcand f d δ (pre τ n) n

lemma PupdM_pre (o : Fin s → α) (τ : Fin s → Fin lam → Option α) {n N : ℕ} (hnN : n < N)
    (hn : n < s * lam) : MM.PupdM f d δ o (pre τ N) n ↔ MM.PupdM f d δ o τ n := by
  unfold PupdM
  rw [pre_pre τ hnN.le, pre_apply_lt (by rw [idx_slot_round hn]; exact hnN)]

/-- Invariant (I'): an entry of slot `i` is `o_i`, or an element outside `O` that is the entry
of exactly one ticket. -/
lemma invM {o : Fin s → α} {τ : Fin s → Fin lam → Option α} {N : ℕ} (hpre : pre τ N = τ)
    (hP : ∀ n < N, MM.PupdM f d δ o τ n) {i : Fin s} {j : Fin lam} {y : α}
    (h : τ i j = some y) :
    MM.Addable ∅ y ∧
      (y = o i ∨ ((∀ a, o a ≠ y) ∧ ∀ i' j', τ i' j' = some y → i' = i ∧ j' = j)) := by
  have hlt : ∀ i' j', τ i' j' ≠ none → j'.val * s + i'.val < N := by
    intro i' j' h'
    by_contra hge
    rw [← hpre, pre_apply_ge (not_lt.mp hge)] at h'
    exact h' rfl
  have key : ∀ i' j' y', τ i' j' = some y' →
      (y' = o i' ∨ ((∀ a, o a ≠ y') ∧ y' ∉ entries (pre τ (j'.val * s + i'.val)))) ∧
      MM.Addable ∅ y' := by
    intro i' j' y' h'
    obtain ⟨y'', hy'', hO, hD, -⟩ := hP _ (hlt i' j' (by simp [h']))
    obtain ⟨e1, e2⟩ := slot_round_of_idx (lam := lam) i' j'
    rw [e1, e2, h'] at hy''
    rw [e1] at hO
    cases hy''
    exact ⟨hO, (mem_filter.mp hD).2.1⟩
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

lemma slot_eqM {o : Fin s → α} (ho_inj : Function.Injective o)
    {τ : Fin s → Fin lam → Option α} {N : ℕ} (hpre : pre τ N = τ)
    (hP : ∀ n < N, MM.PupdM f d δ o τ n) {i i' : Fin s} {j j' : Fin lam} {y : α}
    (h : τ i j = some y) (h' : τ i' j' = some y) : i' = i := by
  rcases (invM MM f d δ hpre hP h).2 with rfl | ⟨hO, hu⟩
  · rcases (invM MM f d δ hpre hP h').2 with he | ⟨hO', -⟩
    · exact ho_inj he.symm
    · exact absurd rfl (hO' i)
  · exact (hu i' j' h').1

/-- Lemma 5.2(i) under (I'): `o_i ∈ D_i`, and `μ_{i,j}` is a `d`-distribution avoiding `o_i`. -/
lemma shadow_validM {o : Fin s → α} (ho_inj : Function.Injective o)
    (ho_add : ∀ a, MM.Addable ∅ (o a)) {t : ℕ} (ht : MM.FreqLe' t) (hd : t * (s - 1) ≤ d)
    {τ : Fin s → Fin lam → Option α} {N : ℕ} (hpre : pre τ N = τ)
    (hP : ∀ n < N, MM.PupdM f d δ o τ n) (i : Fin s) :
    o i ∈ MM.mdomain τ i ∧ (shadowDist ∅ MM.feasible_empty o τ i).IsD d ∧
      (shadowDist ∅ MM.feasible_empty o τ i).Avoids (o i) := by
  have hnot : ∀ a, a ≠ i → ∀ j, τ a j ≠ some (o i) := by
    intro a ha j h
    rcases (invM MM f d δ hpre hP h).2 with he | ⟨hO, -⟩
    · exact ha (ho_inj he).symm
    · exact hO i rfl
  have hnotB : ∀ J, o i ∉ shadowMinus o τ i J := by
    intro J h
    obtain ⟨a, ha, he⟩ := mem_image.mp h
    cases hτ : τ a (J a) with
    | none =>
      rw [hτ, Option.getD_none] at he
      exact (mem_erase.mp ha).1 (ho_inj he)
    | some y =>
      rw [hτ, Option.getD_some] at he
      subst he
      exact hnot a (mem_erase.mp ha).1 _ hτ
  refine ⟨?_, fun J => ?_, fun J => ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, ho_add i, hnot⟩
  · simp only [shadowDist]
    split_ifs with h
    · refine (trace_size_le (residual_freqLe ∅ MM.feasible_empty s ht) _ _).trans ?_
      refine le_trans (Nat.mul_le_mul_left t ?_) hd
      calc (shadowMinus o τ i J).card ≤ (univ.erase i).card := card_image_le
        _ = s - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    · simp [Profile.empty, Profile.size]
  · simp only [shadowDist]
    split_ifs with h
    · exact (feasible_insert_iff _ (hnotB J)).mp h
    · rintro ⟨a, ha⟩
      have hL := residual_loopless ∅ MM.feasible_empty (s := s)
        (Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)) a
      simp [Profile.empty, hL] at ha

/-- **Lemma 6.1** in setting (i), where no ticket is left empty: there is a branch completing
all `sλ` updates with the properties `PupdM`. -/
theorem branchM {t : ℕ} (ht : MM.FreqLe' t) (hd : t * (s - 1) ≤ d) (hd0 : 0 < d)
    (hδ : 0 ≤ δ) (o : Fin s → α) (ho_inj : Function.Injective o)
    (ho_add : ∀ a, MM.Addable ∅ (o a)) (exact : Prop) :
    ∀ m ≤ s * lam, ∀ τ : Fin s → Fin lam → Option α, pre τ (s * lam - m) = τ →
      (∀ n < s * lam - m, MM.PupdM f d δ o τ n) →
      ∃ τf : Fin s → Fin lam → Option α, pre τf (s * lam) = τf ∧
        (∀ n < s * lam, MM.PupdM f d δ o τf n) ∧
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
  obtain ⟨hoD, hIsD, havoid⟩ := shadow_validM MM f d δ ho_inj ho_add ht hd hpre hP i
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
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
  have hidx : j.val * s + i.val = n := idx_slot_round hn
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
  have hP' : ∀ n' < s * lam - m, MM.PupdM f d δ o τ' n' := by
    intro n' hn'
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : n' < n + 1)) with h | h
    · have e : pre τ' (n' + 1) = pre τ (n' + 1) := by
        funext i' j'
        simp only [pre]
        split_ifs with h1
        · exact hagree i' j' (by omega)
        · rfl
      rw [← PupdM_pre MM f d δ o τ' (Nat.lt_succ_self n') (by omega), e,
        PupdM_pre MM f d δ o τ (Nat.lt_succ_self n') (by omega)]
      exact hP n' (by omega)
    · subst h
      refine ⟨y, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hτ', upd_apply, if_pos ⟨rfl, rfl⟩]
      · rw [hpreN]; exact hyprop
      · rw [hpreN]; exact hyD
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
