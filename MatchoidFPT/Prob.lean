module

public import MatchoidFPT.Submodular

@[expose] public section

namespace MatchoidFPT

/-!
# Finite probability tools for the analysis (Section 2 and Section 5)

* `marginal_lemma`: Lemma 2.5 (parts (i) and (ii) in one statement) for random sets on a
  finite probability space.
* `sum_ite_coord_eq`: the coordinate `J i` of a uniform `J : Fin s → Fin λ` is uniform and
  independent of the other coordinates.
* `ratio_bound`: the numerical estimate `(λ/(λ+1))^λ ≤ 1/e + 1/(2λ)` of Lemma 5.3.
-/

open Finset

noncomputable section

section Lemma25

variable {Ω β : Type*} [Fintype Ω] [DecidableEq β]

open Classical in
/-- `π x = Pr[x ∈ Q]`. -/
def inclProb (P : Ω → ℝ) (Q : Ω → Finset β) (x : β) : ℝ :=
  ∑ ω, if x ∈ Q ω then P ω else 0

/-- The chain increments along a list, counted for the elements of `Q`. The head of the
list is the element added last. -/
def chainSum (g : Finset β → ℝ) (Q : Finset β) : List β → ℝ
  | [] => 0
  | x :: L => (if x ∈ Q then g (insert x L.toFinset) - g L.toFinset else 0) + chainSum g Q L

/-- The expected chain sum. -/
def chainExp (g : Finset β → ℝ) (π : β → ℝ) : List β → ℝ
  | [] => 0
  | x :: L => π x * (g (insert x L.toFinset) - g L.toFinset) + chainExp g π L

lemma chainSum_congr (g : Finset β → ℝ) {Q Q' : Finset β} :
    ∀ L : List β, (∀ y ∈ L, y ∈ Q ↔ y ∈ Q') → chainSum g Q L = chainSum g Q' L
  | [], _ => rfl
  | x :: L, h => by
    simp only [chainSum]
    rw [chainSum_congr g L (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    by_cases hx : x ∈ Q
    · rw [if_pos hx, if_pos ((h x (List.mem_cons_self ..)).mp hx)]
    · rw [if_neg hx, if_neg (fun h' => hx ((h x (List.mem_cons_self ..)).mpr h'))]

/-- Per outcome: `g(∅) + ∑_{x_i ∈ Q} g(x_i | S_{i-1}) ≤ g(Q)`. -/
lemma chainSum_le {g : Finset β → ℝ} (hg : Submodular g) :
    ∀ (L : List β), L.Nodup → ∀ Q : Finset β, Q ⊆ L.toFinset → g ∅ + chainSum g Q L ≤ g Q
  | [], _, Q, hQ => by
    have : Q = ∅ := by simpa using hQ
    subst this; simp [chainSum]
  | x :: L, hL, Q, hQ => by
    rw [List.nodup_cons] at hL
    have hQ' : Q.erase x ⊆ L.toFinset := by
      intro y hy
      obtain ⟨hyx, hyQ⟩ := mem_erase.mp hy
      have := hQ hyQ
      simp only [List.toFinset_cons, mem_insert, List.mem_toFinset] at this
      simpa using this.resolve_left hyx
    have hc : chainSum g Q L = chainSum g (Q.erase x) L :=
      chainSum_congr g L fun y hy => by
        rw [mem_erase]; exact ⟨fun h => ⟨fun e => hL.1 (e ▸ hy), h⟩, fun h => h.2⟩
    have ih := chainSum_le hg L hL.2 (Q.erase x) hQ'
    simp only [chainSum]
    rw [hc]
    by_cases hx : x ∈ Q
    · rw [if_pos hx]
      have hm := marginal_antitone hg hQ' (x := x) (by simpa using hL.1)
      unfold marginal at hm
      rw [insert_erase hx] at hm
      linarith
    · rw [if_neg hx, erase_eq_of_notMem hx] at *
      linarith

lemma sum_chainSum (P : Ω → ℝ) (g : Finset β → ℝ) (Q : Ω → Finset β) :
    ∀ L : List β, ∑ ω, P ω * chainSum g (Q ω) L = chainExp g (inclProb P Q) L
  | [] => by simp [chainSum, chainExp]
  | x :: L => by
    simp only [chainSum, chainExp, mul_add, sum_add_distrib, sum_chainSum P g Q L]
    congr 1
    unfold inclProb
    rw [sum_mul]
    refine sum_congr rfl fun ω _ => ?_
    split_ifs <;> ring

/-- The Abel summation step. -/
lemma chainExp_ge {g : Finset β → ℝ} (hg0 : ∀ S, 0 ≤ g S) {π : β → ℝ} {p : ℝ} :
    ∀ (L : List β), L.Pairwise (fun a b => π a ≤ π b) → (∀ x ∈ L, π x ≤ p) →
      ∀ q, q ≤ p → (∀ x ∈ L, q ≤ π x) → q * g L.toFinset - p * g ∅ ≤ chainExp g π L
  | [], _, _, q, hqp, _ => by
    simp only [List.toFinset_nil, chainExp]
    nlinarith [hg0 ∅]
  | x :: L, hL, hp, q, hqp, hq => by
    rw [List.pairwise_cons] at hL
    have ih := chainExp_ge hg0 L hL.2 (fun y hy => hp y (List.mem_cons_of_mem _ hy)) (π x)
      (hp x (List.mem_cons_self ..)) (fun y hy => hL.1 y hy)
    simp only [chainExp, List.toFinset_cons]
    have h1 := hq x (List.mem_cons_self ..)
    nlinarith [hg0 (insert x L.toFinset), hg0 L.toFinset]

/-- **Lemma 2.5.** Let `g ≥ 0` be submodular and `Q ⊆ W` a random set on a finite
probability space. If every `x ∈ W` lies in `Q` with probability between `q` and `p`
(`q ≤ p`), then `E[g(Q)] ≥ q g(W) + (1 - p) g(∅)`. Part (i) is the case `q = 0`, and
part (ii) is the case `q = p`. -/
theorem marginal_lemma (P : Ω → ℝ) (hP0 : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    {g : Finset β → ℝ} (hg : Submodular g) (hg0 : ∀ S, 0 ≤ g S) (W : Finset β)
    (Q : Ω → Finset β) (hQ : ∀ ω, Q ω ⊆ W) {q p : ℝ} (hqp : q ≤ p)
    (hπ : ∀ x ∈ W, q ≤ inclProb P Q x ∧ inclProb P Q x ≤ p) :
    q * g W + (1 - p) * g ∅ ≤ ∑ ω, P ω * g (Q ω) := by
  classical
  set π := inclProb P Q
  set L := W.toList.mergeSort fun a b => decide (π a ≤ π b)
  have hLW : L.toFinset = W := by ext x; simp [L]
  have hLnd : L.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_toList W)
  have hLs : L.Pairwise (fun a b => π a ≤ π b) := by
    have := List.pairwise_mergeSort (le := fun a b => decide (π a ≤ π b))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; linarith)
      (fun a b => by simpa using le_total (π a) (π b)) W.toList
    simpa using this
  have hmem : ∀ x ∈ L, x ∈ W := fun x hx => by simpa [L] using hx
  have hA := chainExp_ge hg0 L hLs (fun x hx => (hπ x (hmem x hx)).2) q hqp
    (fun x hx => (hπ x (hmem x hx)).1)
  rw [hLW] at hA
  have hB : ∑ ω, P ω * (g ∅ + chainSum g (Q ω) L) ≤ ∑ ω, P ω * g (Q ω) :=
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (chainSum_le hg L hLnd (Q ω) (hLW ▸ hQ ω)) (hP0 ω)
  have hC : ∑ ω, P ω * (g ∅ + chainSum g (Q ω) L) = g ∅ + chainExp g π L := by
    rw [← sum_chainSum P g Q L]
    simp only [mul_add, sum_add_distrib, ← sum_mul, hP1, one_mul]
  linarith

end Lemma25

section Coordinates

variable {s lam : ℕ}

/-- The coordinate `J i` of a uniformly random `J : Fin s → Fin λ` takes the value `j` with
probability `1/λ`, independently of a function `F` of the other coordinates. -/
lemma sum_ite_coord_eq (i : Fin s) (j : Fin lam) (F : (Fin s → Fin lam) → ℝ)
    (hF : ∀ J v, F (Function.update J i v) = F J) :
    (lam : ℝ) * ∑ J, (if J i = j then F J else 0) = ∑ J, F J := by
  classical
  have key : ∀ v : Fin lam, ∑ J, (if J i = v then F J else 0) =
      ∑ J, (if J i = j then F J else 0) := by
    intro v
    let σ : (Fin s → Fin lam) ≃ (Fin s → Fin lam) :=
      { toFun := fun J => Function.update J i (Equiv.swap v j (J i))
        invFun := fun J => Function.update J i (Equiv.swap v j (J i))
        left_inv := fun J => by ext a; by_cases h : a = i <;> simp [h]
        right_inv := fun J => by ext a; by_cases h : a = i <;> simp [h] }
    refine Fintype.sum_equiv σ _ _ fun J => ?_
    have hiff : (Equiv.swap v j (J i) = j) ↔ (J i = v) := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    simp only [σ, Equiv.coe_fn_mk, Function.update_self, hF]
    simp only [hiff]
  calc (lam : ℝ) * ∑ J, (if J i = j then F J else 0)
      = ∑ v : Fin lam, ∑ J, (if J i = v then F J else 0) := by
        rw [sum_congr rfl fun v _ => key v, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ = ∑ J, F J := by
        rw [sum_comm]
        refine sum_congr rfl fun J _ => ?_
        simp [Finset.sum_ite_eq]

end Coordinates

section Numerics

/-- The estimate in the proof of Lemma 5.3: `(λ/(λ+1))^λ ≤ 1/e + 1/(2λ)`. -/
lemma ratio_bound (lam : ℕ) (hlam : 1 ≤ lam) :
    ((lam : ℝ) / (lam + 1)) ^ lam ≤ Real.exp (-1) + 1 / (2 * lam) := by
  have hl : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  set y : ℝ := 1 / (2 * lam + 1) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one (by positivity)]; linarith
  have hlog := Real.sum_range_le_log_div hy0 hy1 1
  simp only [range_one, sum_singleton, mul_zero, zero_add, pow_one, Nat.cast_zero,
    div_one] at hlog
  have hfrac : (1 + y) / (1 - y) = (lam + 1) / lam := by
    rw [hy]; field_simp; ring
  rw [hfrac] at hlog
  have hpos : (0 : ℝ) < lam / (lam + 1) := by positivity
  have hrw : ((lam : ℝ) / (lam + 1)) ^ lam = Real.exp (-(lam * Real.log ((lam + 1) / lam))) := by
    rw [← Real.exp_log (pow_pos hpos lam), Real.log_pow]
    congr 1
    rw [show (lam : ℝ) / ((lam : ℝ) + 1) = (((lam : ℝ) + 1) / (lam : ℝ))⁻¹ by rw [inv_div],
      Real.log_inv]
    ring
  rw [hrw]
  have hu : -(lam * Real.log ((lam + 1) / lam)) ≤ -1 + y := by
    have : (lam : ℝ) * (2 * y) ≤ lam * Real.log ((lam + 1) / lam) := by
      nlinarith
    have h2 : (lam : ℝ) * (2 * y) = 1 - y := by rw [hy]; field_simp; ring
    linarith
  calc Real.exp (-(lam * Real.log ((lam + 1) / lam))) ≤ Real.exp (-1 + y) :=
        Real.exp_le_exp.mpr hu
    _ = Real.exp (-1) * Real.exp y := Real.exp_add _ _
    _ ≤ Real.exp (-1) * (1 / (1 - y)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [le_div_iff₀ (by linarith)]
        have := Real.add_one_le_exp (-y)
        have h3 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos y]
    _ = Real.exp (-1) + Real.exp (-1) * (y / (1 - y)) := by
        have : (1 - y) ≠ 0 := by linarith
        field_simp; ring
    _ ≤ Real.exp (-1) + 1 * (y / (1 - y)) := by
        have : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
        have : 0 ≤ y / (1 - y) := div_nonneg hy0 (by linarith)
        nlinarith
    _ = Real.exp (-1) + 1 / (2 * lam) := by
        congr 1; rw [hy, one_mul]; field_simp; ring

/-- The final estimate in the proof of Theorem 1.2: for `λ ≥ 3`,
`(1 - 1/(2λ)) (1 - 1/λ) (1 - 1/e - 1/(2λ)) ≥ 1 - 1/e - 2/λ`. -/
lemma rho_bound (lam : ℝ) (hlam : 3 ≤ lam) :
    1 - Real.exp (-1) - 2 / lam ≤
      (1 - 1 / (2 * lam)) * (1 - 1 / lam) * (1 - Real.exp (-1) - 1 / (2 * lam)) := by
  have he : Real.exp (-1) < 0.3678794412 := Real.exp_neg_one_lt_d9
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  set a := 1 / (2 * lam) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 / 6 := by rw [ha, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hb : 1 / lam = 2 * a := by rw [ha]; field_simp
  have hb2 : 2 / lam = 4 * a := by rw [ha]; field_simp; ring
  rw [hb, hb2]
  have hc : 0 ≤ 1 - Real.exp (-1) - a := by linarith
  nlinarith [mul_nonneg ha0 hc, mul_nonneg (mul_nonneg ha0 ha0) hc]

end Numerics

end

end MatchoidFPT
