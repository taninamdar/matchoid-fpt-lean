module

public import MatchoidFPT.Cand

@[expose] public section

namespace MatchoidFPT

/-!
# The procedures `Rep` and `Peel` (Algorithm 1) and their correctness

`Peel(C, x)` repeatedly removes from `Y` a flat `F` with `x ∉ F` and `|F ∩ Y| ≥ |Y|/q`. By
Lemma 4.6, it suffices to look at the flats `{y}` for `y ∈ Y`, and `cl_a(I)` for nonempty
independent `I ⊆ Y ∩ E_a` with `|I| ≤ k`. We list these flats by *descriptors*, in a fixed
order, and `Peel` removes the first one that qualifies (any choice works in the paper).

* `Matchoid.peel`, `Matchoid.rep`: the procedures, with fuel that is provably sufficient.
* `Matchoid.generated`: Lemma 4.6.
* `Matchoid.rep_isCand`: Lemma 4.2 (`Rep(D, w)` is a `q`-candidate set).
* `Matchoid.Chain`, `Matchoid.rep_chain`: the order of the chosen elements, with the test
  each of them passed (used for the size bound).
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} [Fintype α] {l : ℕ} (N : Matchoid α l)

variable {N}

/-! ### Descriptors -/

lemma dflat_isFlatM (D : Desc α l) : N.IsFlatM (N.dflat D) := by
  rcases D with y | ⟨a, I⟩
  · exact N.singleton_isFlatM y
  · exact N.clF_isFlatM a I

lemma mem_descs_inr {k : ℕ} {Y : Finset α} {a : Fin l} {I : Finset α} :
    Sum.inr (a, I) ∈ N.descs k Y ↔ I ⊆ Y.filter (· ∈ (N.M a).E) ∧ I.Nonempty ∧ I.card ≤ k := by
  simp [descs]

lemma mem_descs_inl {k : ℕ} {Y : Finset α} {y : α} :
    (Sum.inl y : Desc α l) ∈ N.descs k Y ↔ y ∈ Y := by
  simp [descs]

/-- **Lemma 4.6.** A flat `F` with `x ∉ F` and `F ∩ Y ≠ ∅` has the same intersection with `Y`
as the flat of a valid descriptor for `Y` that avoids `x`. -/
lemma generated (hL : N.Loopless) {k : ℕ} (hk : N.RankLe k) {Y F : Finset α} {x : α}
    (hF : N.IsFlatM F) (hxF : x ∉ F) (hne : (F ∩ Y).Nonempty) :
    ∃ D ∈ N.descs k Y, N.dvalid D ∧ x ∉ N.dflat D ∧ N.dflat D ∩ Y = F ∩ Y := by
  rcases hF with ⟨a, hFa⟩ | hF1
  · -- a maximal independent subset `I` of `F ∩ Y`
    set T : Finset (Finset α) := (F ∩ Y).powerset.filter fun I => (N.M a).Indep (I : Set α)
    have hT : T.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
    obtain ⟨I, hIT, hImax⟩ := T.exists_max_image card hT
    obtain ⟨hIsub, hIind⟩ := mem_filter.mp hIT
    rw [mem_powerset] at hIsub
    have hFE : (F : Set α) ⊆ (N.M a).E := hFa.subset_ground
    have hcl : ∀ z ∈ F ∩ Y, z ∈ (N.M a).closure (I : Set α) := by
      intro z hz
      rw [hIind.mem_closure_iff']
      refine ⟨hFE (mem_inter.mp hz).1, fun hzI => ?_⟩
      by_contra hzn
      have : insert z I ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hz hIsub),
        by simpa using hzI⟩
      have := hImax _ this
      rw [card_insert_of_notMem hzn] at this
      omega
    have hclF : (N.M a).closure (I : Set α) ⊆ F := by
      have := (N.M a).closure_subset_closure (show (I : Set α) ⊆ F from
        fun z hz => (mem_inter.mp (hIsub hz)).1)
      rwa [hFa.closure] at this
    have hIne : I.Nonempty := by
      obtain ⟨z, hz⟩ := hne
      by_contra h0
      rw [not_nonempty_iff_eq_empty] at h0
      have := hcl z hz
      rw [h0, coe_empty, hL a] at this
      exact this
    have hIk : I.card ≤ k := by
      have h1 := hIind.encard_le_eRank
      have h2 := h1.trans (hk a)
      rw [Set.encard_coe_eq_coe_finsetCard] at h2
      exact_mod_cast h2
    refine ⟨Sum.inr (a, I), mem_descs_inr.mpr ⟨?_, hIne, hIk⟩, hIind, ?_, ?_⟩
    · intro z hz
      exact mem_filter.mpr ⟨(mem_inter.mp (hIsub hz)).2, hFE (mem_inter.mp (hIsub hz)).1⟩
    · intro hx
      exact hxF (by simpa using hclF (by simpa [dflat, clF] using hx))
    · ext z
      simp only [dflat, clF, mem_inter, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by simpa using hclF h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨hcl z (mem_inter.mpr ⟨h1, h2⟩), h2⟩
  · obtain ⟨y, hy⟩ := hne
    have hFy : F = {y} := by
      rw [eq_singleton_iff_unique_mem]
      refine ⟨(mem_inter.mp hy).1, fun z hz => ?_⟩
      exact card_le_one.mp hF1 z hz y (mem_inter.mp hy).1
    refine ⟨Sum.inl y, mem_descs_inl.mpr (mem_inter.mp hy).2, trivial, ?_, ?_⟩
    · simp only [dflat, mem_singleton]
      rintro rfl; exact hxF (by rw [hFy]; exact mem_singleton_self _)
    · rw [hFy]; rfl

/-! ### `Peel` -/

lemma peelF_false {k q : ℕ} {x : α} :
    ∀ (n : ℕ) (Y : Finset α), Y.card ≤ n → N.peelF k q x n Y = false →
      ∃ Z ⊆ Y, Z.Nonempty ∧ ∀ D ∈ N.descs k Z, ¬ N.cond q x Z D
  | 0, Y, hY, h => by
    have : Y = ∅ := card_eq_zero.mp (by omega)
    simp [peelF, this] at h
  | n + 1, Y, hY, h => by
    unfold peelF at h
    by_cases hY0 : Y = ∅
    · simp [hY0] at h
    rw [if_neg hY0] at h
    cases hf : (N.descs k Y).find? (fun D => decide (N.cond q x Y D)) with
    | none =>
      refine ⟨Y, subset_refl _, nonempty_iff_ne_empty.mpr hY0, fun D hD hc => ?_⟩
      have := List.find?_eq_none.mp hf D hD
      simp [hc] at this
    | some D =>
      rw [hf] at h
      have hc : N.cond q x Y D := by simpa using List.find?_some hf
      have hpos : 0 < (N.dflat D ∩ Y).card := by
        have : 0 < Y.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hY0)
        rcases Nat.eq_zero_or_pos (N.dflat D ∩ Y).card with h0 | h0
        · have := hc.2.2; rw [h0, mul_zero] at this; omega
        · exact h0
      have hlt : (Y \ N.dflat D).card < Y.card := by
        have e := card_sdiff_add_card_inter Y (N.dflat D)
        rw [inter_comm] at hpos
        omega
      obtain ⟨Z, hZ, hZne, hZD⟩ := peelF_false n (Y \ N.dflat D) (by omega) h
      exact ⟨Z, hZ.trans sdiff_subset, hZne, hZD⟩

lemma peel_false {k q : ℕ} {x : α} {Y : Finset α} (h : N.peel k q x Y = false) :
    ∃ Z ⊆ Y, Z.Nonempty ∧ ∀ D ∈ N.descs k Z, ¬ N.cond q x Z D :=
  peelF_false Y.card Y le_rfl h

/-- The certificate of a passing test: flats avoiding `x` that cover `Y`, at most
`b` of them with `(1 - 1/q)^{b-1} |Y| ≥ 1`. -/
lemma peelF_true {k q : ℕ} {x : α} :
    ∀ (n : ℕ) (Y : Finset α), Y.card ≤ n → N.peelF k q x n Y = true →
      ∃ Fs : List (Finset α), (∀ F ∈ Fs, N.IsFlatM F ∧ x ∉ F) ∧ (∀ y ∈ Y, ∃ F ∈ Fs, y ∈ F) ∧
        (Y.Nonempty → (1 : ℝ) ≤ (1 - 1 / (q : ℝ)) ^ (Fs.length - 1) * Y.card)
  | 0, Y, hY, _ => by
    have : Y = ∅ := card_eq_zero.mp (by omega)
    exact ⟨[], by simp, by simp [this], by simp [this]⟩
  | n + 1, Y, hY, h => by
    unfold peelF at h
    by_cases hY0 : Y = ∅
    · exact ⟨[], by simp, by simp [hY0], by simp [hY0]⟩
    rw [if_neg hY0] at h
    cases hf : (N.descs k Y).find? (fun D => decide (N.cond q x Y D)) with
    | none => rw [hf] at h; simp at h
    | some D =>
      rw [hf] at h
      have hc : N.cond q x Y D := by simpa using List.find?_some hf
      set F := N.dflat D
      have hYpos : 0 < Y.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hY0)
      have hpos : 0 < (F ∩ Y).card := by
        rcases Nat.eq_zero_or_pos (F ∩ Y).card with h0 | h0
        · have := hc.2.2; rw [h0, mul_zero] at this; omega
        · exact h0
      have e := card_sdiff_add_card_inter Y F
      have hFY : (Y ∩ F).card = (F ∩ Y).card := by rw [inter_comm]
      have hlt : (Y \ F).card < Y.card := by omega
      -- `|Y \ F| ≤ (1 - 1/q) |Y|`
      have hshrink : ((Y \ F).card : ℝ) ≤ (1 - 1 / (q : ℝ)) * Y.card := by
        have hq : 0 < q := by
          rcases Nat.eq_zero_or_pos q with h0 | h0
          · have := hc.2.2; rw [h0, zero_mul] at this; omega
          · exact h0
        have hqr : (0 : ℝ) < q := by exact_mod_cast hq
        have h1 : (Y.card : ℝ) ≤ q * (F ∩ Y).card := by exact_mod_cast hc.2.2
        have h2 : ((Y \ F).card : ℝ) = Y.card - (F ∩ Y).card := by
          have : ((Y \ F).card : ℝ) + (Y ∩ F).card = Y.card := by exact_mod_cast e
          rw [hFY] at this; linarith
        rw [h2]
        have : (Y.card : ℝ) / q ≤ (F ∩ Y).card := by rw [div_le_iff₀ hqr]; linarith
        have e2 : (1 - 1 / (q : ℝ)) * Y.card = Y.card - Y.card / q := by ring
        rw [e2]; linarith
      have hflat : N.IsFlatM F ∧ x ∉ F := ⟨dflat_isFlatM D, hc.2.1⟩
      by_cases hY' : Y \ F = ∅
      · refine ⟨[F], by simpa using hflat, fun y hy => ⟨F, by simp, ?_⟩, fun _ => ?_⟩
        · by_contra hyF
          have : y ∈ Y \ F := mem_sdiff.mpr ⟨hy, hyF⟩
          rw [hY'] at this; exact notMem_empty _ this
        · simp only [List.length_singleton, Nat.sub_self, pow_zero, one_mul]
          exact_mod_cast hYpos
      obtain ⟨Fs, hFs, hcov, hb⟩ := peelF_true n (Y \ F) (by omega) h
      have hFsne : Fs ≠ [] := by
        obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hY'
        obtain ⟨F', hF', -⟩ := hcov y hy
        rintro rfl; simp at hF'
      refine ⟨F :: Fs, ?_, ?_, fun _ => ?_⟩
      · intro F' hF'
        rcases List.mem_cons.mp hF' with rfl | h'
        · exact hflat
        · exact hFs F' h'
      · intro y hy
        by_cases hyF : y ∈ F
        · exact ⟨F, List.mem_cons_self, hyF⟩
        · obtain ⟨F', hF', hyF'⟩ := hcov y (mem_sdiff.mpr ⟨hy, hyF⟩)
          exact ⟨F', List.mem_cons_of_mem _ hF', hyF'⟩
      · have hb' := hb (nonempty_iff_ne_empty.mpr hY')
        have hlen : (F :: Fs).length - 1 = (Fs.length - 1) + 1 := by
          have := List.length_pos_iff.mpr hFsne
          simp only [List.length_cons]; omega
        rw [hlen, pow_succ]
        have h0 : 0 ≤ (1 - 1 / (q : ℝ)) := by
          rcases Nat.eq_zero_or_pos q with h0 | h0
          · simp [h0]
          · have : (1 : ℝ) ≤ q := by exact_mod_cast h0
            rw [sub_nonneg, div_le_one (by linarith)]; exact this
        calc (1 : ℝ) ≤ (1 - 1 / (q : ℝ)) ^ (Fs.length - 1) * (Y \ F).card := hb'
          _ ≤ (1 - 1 / (q : ℝ)) ^ (Fs.length - 1) * ((1 - 1 / (q : ℝ)) * Y.card) :=
            mul_le_mul_of_nonneg_left hshrink (pow_nonneg h0 _)
          _ = _ := by ring

lemma peel_true {k q : ℕ} {x : α} {Y : Finset α} (h : N.peel k q x Y = true) :
    ∃ Fs : List (Finset α), (∀ F ∈ Fs, N.IsFlatM F ∧ x ∉ F) ∧ (∀ y ∈ Y, ∃ F ∈ Fs, y ∈ F) ∧
      (Y.Nonempty → (1 : ℝ) ≤ (1 - 1 / (q : ℝ)) ^ (Fs.length - 1) * Y.card) :=
  peelF_true Y.card Y le_rfl h

lemma peel_empty (k q : ℕ) (x : α) : N.peel k q x ∅ = true := by
  simp [peel, peelF]

/-! ### `Rep` -/

/-- The chosen elements, last chosen first, each with the test it passed when it was chosen. -/
inductive Chain (N : Matchoid α l) (k q : ℕ) : List α → Prop
  | nil : Chain N k q []
  | cons {c : α} {rest : List α} : Chain N k q rest → c ∉ rest →
      N.peel k q c rest.toFinset = true → Chain N k q (c :: rest)

/-- The invariant of the loop of `Rep`. -/
structure RepInv (k q : ℕ) (D : Finset α) (w : α → ℝ) (L : List α) (P : Finset α) : Prop where
  sub : P ⊆ D
  subL : ∀ c ∈ L, c ∈ D
  disj : ∀ y ∈ P, y ∉ L
  pass : ∀ y ∈ P, N.peel k q y L.toFinset = true
  heavy : ∀ y ∈ P, ∀ c ∈ L, w y ≤ w c
  removed : ∀ x ∈ D, x ∉ P → x ∉ L →
    ∃ Cx ⊆ L.toFinset, N.peel k q x Cx = false ∧ ∀ c ∈ Cx, w x ≤ w c
  chain : Chain N k q L

lemma repF_inv {k q : ℕ} {D : Finset α} {w : α → ℝ} :
    ∀ (n : ℕ) (L : List α) (P : Finset α), P.card ≤ n → N.RepInv k q D w L P →
      N.RepInv k q D w (N.repF k q w n L P) ∅
  | 0, L, P, hn, hI => by
    have : P = ∅ := card_eq_zero.mp (by omega)
    subst this; exact hI
  | n + 1, L, P, hn, hI => by
    unfold repF
    by_cases hP : P.Nonempty
    · rw [dif_pos hP]
      set x := (P.exists_max_image w hP).choose
      have hx : x ∈ P ∧ ∀ y ∈ P, w y ≤ w x := (P.exists_max_image w hP).choose_spec
      set L' := x :: L
      set P' := (P.erase x).filter fun y => N.peel k q y L'.toFinset = true
      have hcard : P'.card ≤ n := by
        have h1 := card_erase_of_mem hx.1 (s := P)
        have h2 : P'.card ≤ (P.erase x).card := card_filter_le _ _
        have h3 := card_pos.mpr hP
        omega
      refine repF_inv n L' P' hcard ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (filter_subset _ _).trans ((erase_subset _ _).trans hI.sub)
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | h
        · exact hI.sub hx.1
        · exact hI.subL c h
      · intro y hy
        have hy' := mem_filter.mp hy
        rw [List.mem_cons, not_or]
        exact ⟨(mem_erase.mp hy'.1).1, hI.disj y (mem_erase.mp hy'.1).2⟩
      · intro y hy; exact (mem_filter.mp hy).2
      · intro y hy c hc
        have hyP := (mem_erase.mp (mem_filter.mp hy).1).2
        rcases List.mem_cons.mp hc with rfl | h
        · exact hx.2 y hyP
        · exact hI.heavy y hyP c h
      · intro z hzD hzP' hzL'
        rw [List.mem_cons, not_or] at hzL'
        by_cases hzP : z ∈ P
        · refine ⟨L'.toFinset, subset_refl _, ?_, ?_⟩
          · by_contra hne
            exact hzP' (mem_filter.mpr ⟨mem_erase.mpr ⟨hzL'.1, hzP⟩, by simpa using hne⟩)
          · intro c hc
            rcases List.mem_cons.mp (List.mem_toFinset.mp hc) with rfl | h
            · exact hx.2 z hzP
            · exact hI.heavy z hzP c h
        · obtain ⟨Cx, hCx, h1, h2⟩ := hI.removed z hzD hzP hzL'.2
          refine ⟨Cx, hCx.trans ?_, h1, h2⟩
          intro c hc; exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hc))
      · exact Chain.cons hI.chain (hI.disj x hx.1) (hI.pass x hx.1)
    · rw [dif_neg hP]
      rw [not_nonempty_iff_eq_empty] at hP
      subst hP; exact hI

lemma rep_inv (k q : ℕ) (D : Finset α) (w : α → ℝ) :
    N.RepInv k q D w (N.repList k q D w) ∅ := by
  refine repF_inv D.card [] D le_rfl ⟨subset_refl _, by simp, by simp, ?_, by simp, ?_, Chain.nil⟩
  · intro y _; simpa using peel_empty (N := N) k q y
  · intro x hx hxD; exact absurd hx hxD

lemma rep'_subset (k q : ℕ) (D : Finset α) (w : α → ℝ) : N.rep' k q D w ⊆ D := by
  intro c hc
  exact (N.rep_inv k q D w).subL c (List.mem_toFinset.mp hc)

/-- **Lemma 4.2.** `Rep(D, w)` is a `q`-candidate set for `(D, w)`. -/
theorem rep_isCand (hL : N.Loopless) {k : ℕ} (hk : N.RankLe k) (q : ℕ) (D : Finset α)
    (w : α → ℝ) : N.IsCand q D w (N.rep' k q D w) := by
  have hI := N.rep_inv k q D w
  refine ⟨N.rep'_subset k q D w, fun x hx Fs hFs hflat hxW => ?_⟩
  by_cases hxL : x ∈ N.repList k q D w
  · exact ⟨x, List.mem_toFinset.mpr hxL, hxW, le_rfl⟩
  obtain ⟨Cx, hCx, hfalse, hheavy⟩ := hI.removed x hx (notMem_empty _) hxL
  obtain ⟨Y, hYC, hYne, hYD⟩ := peel_false hfalse
  -- some element of `Y` lies outside `W`
  by_contra hno
  push Not at hno
  have hYW : Y ⊆ Fs.biUnion id := by
    intro y hy
    by_contra hyW
    have := hno y (hCx (hYC hy)) hyW
    linarith [hheavy y (hYC hy)]
  have hYpos : 0 < Y.card := card_pos.mpr hYne
  have hsmall : ∀ F ∈ Fs, q * (F ∩ Y).card < Y.card := by
    intro F hF
    rcases (F ∩ Y).eq_empty_or_nonempty with h0 | h0
    · rw [h0, card_empty, mul_zero]; exact hYpos
    have hxF : x ∉ F := fun h => hxW (mem_biUnion.mpr ⟨F, hF, h⟩)
    obtain ⟨D', hD', hval, hxD', heq⟩ := generated hL hk (hflat F hF) hxF h0
    have := hYD D' hD'
    unfold cond at this
    push Not at this
    rw [heq] at this
    exact this hval hxD'
  have hcov : Y.card ≤ ∑ F ∈ Fs, (F ∩ Y).card := by
    have : Y = Fs.biUnion fun F => F ∩ Y := by
      ext y
      simp only [mem_biUnion, mem_inter]
      constructor
      · intro hy
        obtain ⟨F, hF, hyF⟩ := mem_biUnion.mp (hYW hy)
        exact ⟨F, hF, hyF, hy⟩
      · rintro ⟨F, -, -, hy⟩; exact hy
    calc Y.card = (Fs.biUnion fun F => F ∩ Y).card := by rw [← this]
      _ ≤ _ := card_biUnion_le
  have hFsne : Fs.Nonempty := by
    obtain ⟨y, hy⟩ := hYne
    obtain ⟨F, hF, -⟩ := mem_biUnion.mp (hYW hy)
    exact ⟨F, hF⟩
  have hlt : q * ∑ F ∈ Fs, (F ∩ Y).card < Fs.card * Y.card := by
    rw [mul_sum]
    calc ∑ F ∈ Fs, q * (F ∩ Y).card < ∑ _F ∈ Fs, Y.card := sum_lt_sum_of_nonempty hFsne hsmall
      _ = Fs.card * Y.card := by rw [sum_const, smul_eq_mul]
  have h1 : q * Y.card ≤ q * ∑ F ∈ Fs, (F ∩ Y).card := Nat.mul_le_mul_left q hcov
  have h2 : Fs.card * Y.card ≤ q * Y.card := Nat.mul_le_mul_right _ hFs
  omega

lemma rep_chain (k q : ℕ) (D : Finset α) (w : α → ℝ) : Chain N k q (N.repList k q D w) :=
  (N.rep_inv k q D w).chain

lemma Chain.nodup {k q : ℕ} {L : List α} (h : Chain N k q L) : L.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons _ hc _ ih => exact List.nodup_cons.mpr ⟨hc, ih⟩

end Matchoid

end

end MatchoidFPT
