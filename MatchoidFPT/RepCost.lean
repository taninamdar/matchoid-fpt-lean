module

public import MatchoidFPT.RepLP

@[expose] public section

namespace MatchoidFPT

/-!
# The cost of `OnlineRep` and `LayeredRep` (Theorem 1.1, Lemma 3.7)

* `Matchoid.IndOracle`: access to the independence oracles of a matchoid; a query costs one
  step. Membership in the ground sets `E_a` is part of the input and free.
* `Matchoid.keepC`: the test `val(C,x) > δ/d`: enumerate the candidate columns, test them,
  fill in the matrix with queries, and solve one linear program.
* `Matchoid.repC`, `Matchoid.layeredC`: `OnlineRep` and `LayeredRep` as counted computations.
* `repC_val`, `layeredC_val`: they compute `rep` and `layered`.
* `repC_cost`, `layeredC_cost`: the numbers of queries and linear programs, and the size of
  the linear programs.
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} {l : ℕ}

/-- The oracle of the matchoid itself: every query costs one step. -/
def IndOracle.self (N : Matchoid α l) : IndOracle N where
  ind a S := Counted.tick (decide ((N.M a).Indep (S : Set α)))
  ind_val _ _ := rfl
  ind_cost _ _ := ⟨le_rfl, rfl, rfl⟩

/-! ### Counting subsets -/

lemma card_powerset_filter_le (s : Finset α) :
    ∀ κ : ℕ, (s.powerset.filter fun Z => Z.card ≤ κ).card ≤ (s.card + 1) ^ κ := by
  induction s using Finset.induction_on with
  | empty =>
    intro κ
    simp only [powerset_empty, card_empty, zero_add, one_pow]
    exact (card_filter_le _ _).trans (by simp)
  | insert a s ha ih =>
    intro κ
    rw [powerset_insert, filter_union, card_insert_of_notMem ha]
    refine (card_union_le _ _).trans ?_
    rcases Nat.eq_zero_or_pos κ with rfl | hκ
    · have h2 : ((s.powerset.image (insert a)).filter fun Z => Z.card ≤ 0) = ∅ := by
        ext Z
        simp only [mem_filter, mem_image, mem_powerset, notMem_empty, iff_false, not_and,
          nonpos_iff_eq_zero, card_eq_zero]
        rintro ⟨Y, -, rfl⟩
        exact insert_ne_empty _ _
      rw [h2, card_empty, add_zero]
      simpa using ih 0
    · have h2 : ((s.powerset.image (insert a)).filter fun Z => Z.card ≤ κ) ⊆
          (s.powerset.filter fun Z => Z.card ≤ κ - 1).image (insert a) := by
        intro Z hZ
        obtain ⟨hZ1, hZ2⟩ := mem_filter.mp hZ
        obtain ⟨Y, hY, rfl⟩ := mem_image.mp hZ1
        have hYs := mem_powerset.mp hY
        have haY : a ∉ Y := fun h => ha (hYs h)
        rw [card_insert_of_notMem haY] at hZ2
        exact mem_image.mpr ⟨Y, mem_filter.mpr ⟨hY, by omega⟩, rfl⟩
      have h3 := (card_le_card h2).trans card_image_le
      have h4 := ih (κ - 1)
      have h5 := ih κ
      have h6 : (s.card + 1) ^ κ + (s.card + 1) ^ (κ - 1) ≤ (s.card + 1 + 1) ^ κ := by
        obtain ⟨m, rfl⟩ : ∃ m, κ = m + 1 := ⟨κ - 1, by omega⟩
        simp only [Nat.add_sub_cancel, pow_succ]
        have : (s.card + 1) ^ m ≤ (s.card + 1 + 1) ^ m := Nat.pow_le_pow_left (by omega) m
        nlinarith
      omega

/-! ### The test `val(C,x) > δ/d` -/

variable {N : Matchoid α l} (O : IndOracle N)

/-- Is the candidate column independent, and does it avoid blocking `x`? Two queries. -/
def colQ (x : α) : Col α l → Counted Bool
  | none => Counted.ret true
  | some (a, Z) => (O.ind a Z).bind fun b =>
      if b then (blocksQ O a Z x).bind fun bl => Counted.ret (!bl) else Counted.ret false

/-- An entry of the matrix of the linear program. -/
def blkQ : Col α l → α → Counted Bool
  | none, _ => Counted.ret false
  | some (a, Z), y => blocksQ O a Z y

/-- The test `val(C,x) > δ/d` of `OnlineRep`, by one linear program over `𝒫₁(C,x)`. -/
def keepC (d κ : ℕ) (δ : ℝ) (C : Finset α) (x : α) : Counted Prop :=
  (Counted.filter (N.cands C κ) (colQ O x)).bind fun S =>
  (Counted.filter (C ×ˢ S) (fun p => blkQ O p.2 p.1)).bind fun T =>
  Counted.lp S C (fun c col => decide ((c, col) ∈ T)) (δ / d)

lemma blocksQ_val {a : Fin l} {Z : Finset α} (hZ : (N.M a).Indep (Z : Set α)) (y : α) :
    (blocksQ O a Z y).val = decide (y ∈ (N.M a).closure Z) := by
  rw [hZ.mem_closure_iff']
  unfold blocksQ
  by_cases hE : y ∈ (N.M a).E
  · by_cases hy : y ∈ Z
    · simp [hE, hy]
    · simp only [hE, hy, if_true, if_false, Counted.bind_val, Counted.ret_val, O.ind_val]
      simp [hy]
  · simp [hE]

lemma blocksQ_cost (a : Fin l) (Z : Finset α) (y : α) :
    (blocksQ O a Z y).cost.q ≤ 1 ∧ (blocksQ O a Z y).cost.lp = 0 ∧
      (blocksQ O a Z y).cost.sz = 0 := by
  unfold blocksQ
  split_ifs
  · simp
  · simp only [Counted.bind_cost, Counted.ret_cost, add_zero]
    exact O.ind_cost _ _
  · simp

lemma colQ_val (hL : N.Loopless) (x : α) (col : Col α l) :
    (colQ O x col).val = decide (N.colIndep col ∧ ¬ (N.colProfile col).Blocks x) := by
  rcases col with _ | ⟨a, Z⟩
  · simp [colQ, colIndep, colProfile_blocks_none hL]
  · simp only [colQ, Counted.bind_val, O.ind_val]
    by_cases h : (N.M a).Indep (Z : Set α)
    · simp only [h, decide_true, if_true, Counted.bind_val, Counted.ret_val, blocksQ_val O h,
        colIndep, colProfile_blocks_some hL h]
      simp
    · simp [h, colIndep]

lemma colQ_cost (x : α) (col : Col α l) :
    (colQ O x col).cost.q ≤ 2 ∧ (colQ O x col).cost.lp = 0 ∧ (colQ O x col).cost.sz = 0 := by
  rcases col with _ | ⟨a, Z⟩
  · simp [colQ]
  · obtain ⟨h1, h2, h3⟩ := O.ind_cost a Z
    simp only [colQ, Counted.bind_cost]
    split_ifs
    · obtain ⟨g1, g2, g3⟩ := blocksQ_cost O a Z x
      simp only [Counted.bind_cost, Counted.ret_cost, add_zero, Tally.add_q, Tally.add_lp,
        Tally.add_sz]
      refine ⟨by omega, by omega, by simp [h3, g3]⟩
    · simp only [Counted.ret_cost, add_zero]
      exact ⟨by omega, h2, h3⟩

lemma blkQ_cost (col : Col α l) (y : α) :
    (blkQ O col y).cost.q ≤ 1 ∧ (blkQ O col y).cost.lp = 0 ∧ (blkQ O col y).cost.sz = 0 := by
  rcases col with _ | ⟨a, Z⟩
  · simp [blkQ]
  · exact blocksQ_cost O a Z y

lemma LPFeas_congr {ι ρ : Type*} {cols : Finset ι} {rows : Finset ρ} {A A' : ρ → ι → Bool}
    (θ : ℝ) (h : ∀ c ∈ rows, ∀ i ∈ cols, A c i = A' c i) :
    LPFeas cols rows A θ ↔ LPFeas cols rows A' θ := by
  unfold LPFeas
  have e : ∀ c ∈ rows, cols.filter (fun i => A c i = true) = cols.filter (fun i => A' c i = true) :=
    fun c hc => filter_congr fun i hi => by rw [h c hc i hi]
  constructor
  · rintro ⟨p, h1, h2, h3⟩; exact ⟨p, h1, h2, fun c hc => by rw [← e c hc]; exact h3 c hc⟩
  · rintro ⟨p, h1, h2, h3⟩; exact ⟨p, h1, h2, fun c hc => by rw [e c hc]; exact h3 c hc⟩

/-- `keepC` decides the test `val(C,x) > δ/d` of `OnlineRep`. -/
lemma keepC_val (hL : N.Loopless) {k : ℕ} (hk : N.RankLe k) (d : ℕ) (δ : ℝ) (C : Finset α)
    (x : α) : (keepC O d (min d k) δ C x).val = N.Keep d δ C x := by
  have hS : (Counted.filter (N.cands C (min d k)) (colQ O x)).val = N.cols C (min d k) x := by
    rw [Counted.filter_val]
    unfold cols
    exact filter_congr fun col _ => by rw [colQ_val O hL]; simp
  simp only [keepC, Counted.bind_val, hS, lp_val]
  rw [keep_iff_lp hL hk d δ C x]
  refine propext (LPFeas_congr _ fun c hc col hcol => ?_)
  rw [Counted.filter_val]
  have hind : N.colIndep col := (mem_filter.mp hcol).2.1
  have hb : (blkQ O col c).val = decide ((N.colProfile col).Blocks c) := by
    rcases col with _ | ⟨a, Z⟩
    · simp [blkQ, colProfile_blocks_none hL]
    · simp only [blkQ, blocksQ_val O hind, colProfile_blocks_some hL hind]
  simp [mem_filter, mem_product, hc, hcol, hb]

/-- The number of candidate columns. -/
def candBound (t c κ : ℕ) : ℕ := 1 + t * c * (c + 1) ^ κ

lemma card_cands_le {t : ℕ} (ht : N.FreqLe' t) (C : Finset α) (κ : ℕ) :
    (N.cands C κ).card ≤ candBound t C.card κ := by
  unfold cands candBound
  refine (card_insert_le (none : Col α l) _).trans ?_
  rw [add_comm 1]
  refine Nat.add_le_add_right ((card_image_le (f := (some : Fin l × Finset α → Col α l))).trans ?_) 1
  rw [card_product]
  refine Nat.mul_le_mul ?_ (card_powerset_filter_le C κ)
  refine card_biUnion_le.trans ?_
  calc ∑ c ∈ C, (N.Lset c).card ≤ ∑ _c ∈ C, t := sum_le_sum fun c _ => ht c
    _ = t * C.card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma keepC_cost {t : ℕ} (ht : N.FreqLe' t) (d κ : ℕ) (δ : ℝ) (C : Finset α) (x : α) :
    (keepC O d κ δ C x).cost.q ≤ (2 + C.card) * candBound t C.card κ ∧
      (keepC O d κ δ C x).cost.lp = 1 ∧
      (keepC O d κ δ C x).cost.sz ≤ candBound t C.card κ + C.card := by
  have hSc : (Counted.filter (N.cands C κ) (colQ O x)).val.card ≤ candBound t C.card κ :=
    (card_le_card (by rw [Counted.filter_val]; exact filter_subset _ _)).trans
      (card_cands_le ht C κ)
  have c1 := Counted.filter_cost (N.cands C κ) (colQ O x)
  have c2 := Counted.filter_cost (C ×ˢ (Counted.filter (N.cands C κ) (colQ O x)).val)
    (fun p => blkQ O p.2 p.1)
  simp only [keepC, Counted.bind_cost, Counted.lp, Tally.add_q, Tally.add_lp, Tally.add_sz]
  rw [c1, c2]
  simp only [Tally.sum_q, Tally.sum_lp]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ∑ col ∈ N.cands C κ, (colQ O x col).cost.q ≤ 2 * candBound t C.card κ := by
      calc _ ≤ ∑ _col ∈ N.cands C κ, 2 := sum_le_sum fun col _ => (colQ_cost O x col).1
        _ ≤ _ := by rw [sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left 2
                      (card_cands_le ht C κ)
    have h2 : ∑ p ∈ C ×ˢ (Counted.filter (N.cands C κ) (colQ O x)).val,
        (blkQ O p.2 p.1).cost.q ≤ C.card * candBound t C.card κ := by
      calc _ ≤ ∑ _p ∈ C ×ˢ (Counted.filter (N.cands C κ) (colQ O x)).val, 1 :=
            sum_le_sum fun p _ => (blkQ_cost O p.2 p.1).1
        _ ≤ _ := by rw [sum_const, smul_eq_mul, mul_one, card_product]
                    exact Nat.mul_le_mul_left _ hSc
    have : (2 + C.card) * candBound t C.card κ =
        2 * candBound t C.card κ + C.card * candBound t C.card κ := by ring
    omega
  · simp [(colQ_cost O x _).2.1, (blkQ_cost O _ _).2.1]
  · have s1 := Tally.sum_sz_le (N.cands C κ) (fun col => (colQ O x col).cost) 0
      (fun col _ => (colQ_cost O x col).2.2.le)
    have s2 := Tally.sum_sz_le (C ×ˢ (Counted.filter (N.cands C κ) (colQ O x)).val)
      (fun p => (blkQ O p.2 p.1).cost) 0 (fun p _ => (blkQ_cost O p.2 p.1).2.2.le)
    simp only [max_le_iff]
    omega

/-! ### `OnlineRep` and `LayeredRep` -/

/-- One step of `OnlineRep`. -/
def stepC (d κ : ℕ) (δ : ℝ) (C : Finset α) (x : α) : Counted (Finset α) :=
  (keepC O d κ δ C x).bind fun b => Counted.ret (if b then insert x C else C)

/-- **Algorithm 1** (`OnlineRep`) as a counted computation. -/
def repC (d κ : ℕ) (δ : ℝ) (D : Finset α) (w : α → ℝ) : Counted (Finset α) :=
  Counted.foldl (stepC O d κ δ) ∅ (sortByWeight D w)

lemma foldl_stepC_val (hL : N.Loopless) {k : ℕ} (hk : N.RankLe k) (d : ℕ) (δ : ℝ) :
    ∀ (L : List α) (C : Finset α),
      (Counted.foldl (stepC O d (min d k) δ) C L).val = L.foldl (N.step d δ) C
  | [], _ => rfl
  | x :: L, C => by
    simp only [Counted.foldl, Counted.bind_val, List.foldl_cons]
    rw [foldl_stepC_val hL hk d δ L]
    congr 1
    simp only [stepC, Counted.bind_val, Counted.ret_val, keepC_val O hL hk, step]

lemma repC_val (hL : N.Loopless) {k : ℕ} (hk : N.RankLe k) (d : ℕ) (δ : ℝ) (D : Finset α)
    (w : α → ℝ) : (repC O d (min d k) δ D w).val = N.rep d δ D w :=
  foldl_stepC_val O hL hk d δ _ ∅

lemma foldl_stepC_cost (hL : N.Loopless) {k t : ℕ} (hk : N.RankLe k) (ht : N.FreqLe' t)
    (d : ℕ) (δ : ℝ) (H : ℕ) :
    ∀ (L : List α) (C : Finset α), (L.foldl (N.step d δ) C).card ≤ H →
      (Counted.foldl (stepC O d (min d k) δ) C L).cost.q ≤
          L.length * ((2 + H) * candBound t H (min d k)) ∧
        (Counted.foldl (stepC O d (min d k) δ) C L).cost.lp ≤ L.length ∧
        (Counted.foldl (stepC O d (min d k) δ) C L).cost.sz ≤ candBound t H (min d k) + H
  | [], _, _ => by simp [Counted.foldl]
  | x :: L, C, hH => by
    simp only [Counted.foldl, Counted.bind_cost, Tally.add_q, Tally.add_lp, Tally.add_sz,
      List.length_cons]
    have hval := foldl_stepC_val O hL hk d δ [x] C
    simp only [Counted.foldl, Counted.bind_val, Counted.ret_val, List.foldl_cons,
      List.foldl_nil] at hval
    have hstep : (stepC O d (min d k) δ C x).val = N.step d δ C x := by
      simp only [stepC, Counted.bind_val, Counted.ret_val, keepC_val O hL hk, step]
    rw [hstep]
    have hC : C.card ≤ H := by
      refine le_trans (card_le_card ?_) hH
      exact (foldl_step_superset (MM := N) d δ (x :: L) C)
    have ih := foldl_stepC_cost hL hk ht d δ H L (N.step d δ C x) (by simpa using hH)
    have hk1 := keepC_cost O ht d (min d k) δ C x
    have hmono : (2 + C.card) * candBound t C.card (min d k) ≤
        (2 + H) * candBound t H (min d k) := by
      unfold candBound
      have : (C.card + 1) ^ (min d k) ≤ (H + 1) ^ (min d k) := Nat.pow_le_pow_left (by omega) _
      have h2 : t * C.card * (C.card + 1) ^ (min d k) ≤ t * H * (H + 1) ^ (min d k) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left t hC) this
      exact Nat.mul_le_mul (by omega) (by omega)
    have hsz : candBound t C.card (min d k) + C.card ≤ candBound t H (min d k) + H := by
      unfold candBound
      have : (C.card + 1) ^ (min d k) ≤ (H + 1) ^ (min d k) := Nat.pow_le_pow_left (by omega) _
      have h2 : t * C.card * (C.card + 1) ^ (min d k) ≤ t * H * (H + 1) ^ (min d k) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left t hC) this
      omega
    simp only [stepC, Counted.bind_cost, Counted.ret_cost, add_zero]
    refine ⟨?_, ?_, ?_⟩
    · have := hk1.1.trans hmono
      rw [Nat.succ_mul]; omega
    · rw [hk1.2.1]; omega
    · exact max_le (hk1.2.2.trans hsz) ih.2.2

/-- **Theorem 1.1, cost.** `OnlineRep(D, w)` uses at most `|D| (2 + H) (1 + tH(H+1)^κ)`
queries and `|D|` linear programs with at most `1 + tH(H+1)^κ + H` variables and constraints,
where `H` bounds the size of the output. -/
theorem repC_cost (hL : N.Loopless) {k t : ℕ} (hk : N.RankLe k) (ht : N.FreqLe' t) (d : ℕ)
    (δ : ℝ) (D : Finset α) (w : α → ℝ) (H : ℕ) (hH : (N.rep d δ D w).card ≤ H) :
    (repC O d (min d k) δ D w).cost.q ≤ D.card * ((2 + H) * candBound t H (min d k)) ∧
      (repC O d (min d k) δ D w).cost.lp ≤ D.card ∧
      (repC O d (min d k) δ D w).cost.sz ≤ candBound t H (min d k) + H := by
  have h := foldl_stepC_cost O hL hk ht d δ H (sortByWeight D w) ∅ hH
  have hlen : (sortByWeight D w).length = D.card := by simp [sortByWeight]
  rw [hlen] at h
  exact h

/-- **Algorithm 2** (`LayeredRep`) as a counted computation. -/
def layeredC (d κ : ℕ) (δ : ℝ) (w : α → ℝ) : ℕ → Finset α → Counted (Finset α)
  | 0, _ => Counted.ret ∅
  | m + 1, D => (repC O d κ δ D w).bind fun C =>
      (layeredC d κ δ w m (D \ C)).bind fun C' => Counted.ret (C ∪ C')

lemma layeredC_val (hL : N.Loopless) {k : ℕ} (hk : N.RankLe k) (d : ℕ) (δ : ℝ) (w : α → ℝ) :
    ∀ (m : ℕ) (D : Finset α), (layeredC O d (min d k) δ w m D).val = N.layered d δ w m D
  | 0, _ => rfl
  | m + 1, D => by
    simp only [layeredC, Counted.bind_val, Counted.ret_val, repC_val O hL hk,
      layeredC_val hL hk d δ w m, layered]

/-- **Lemma 3.7, cost.** -/
theorem layeredC_cost (hL : N.Loopless) {k t : ℕ} (hk : N.RankLe k) (ht : N.FreqLe' t)
    (d : ℕ) (δ : ℝ) (w : α → ℝ) (H n : ℕ) (hH : ∀ D, (N.rep d δ D w).card ≤ H) :
    ∀ (m : ℕ) (D : Finset α), D.card ≤ n →
      (layeredC O d (min d k) δ w m D).cost.q ≤ m * (n * ((2 + H) * candBound t H (min d k))) ∧
        (layeredC O d (min d k) δ w m D).cost.lp ≤ m * n ∧
        (layeredC O d (min d k) δ w m D).cost.sz ≤ candBound t H (min d k) + H
  | 0, _, _ => by simp [layeredC]
  | m + 1, D, hD => by
    simp only [layeredC, Counted.bind_cost, Counted.ret_cost, add_zero, Tally.add_q,
      Tally.add_lp, Tally.add_sz]
    obtain ⟨r1, r2, r3⟩ := repC_cost O hL hk ht d δ D w H (hH D)
    obtain ⟨i1, i2, i3⟩ := layeredC_cost hL hk ht d δ w H n hH m _
      ((card_le_card sdiff_subset).trans hD)
    have e1 : D.card * ((2 + H) * candBound t H (min d k)) ≤
        n * ((2 + H) * candBound t H (min d k)) := Nat.mul_le_mul_right _ hD
    refine ⟨?_, ?_, max_le r3 i3⟩
    · rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul]; omega

end Matchoid

end

end MatchoidFPT
