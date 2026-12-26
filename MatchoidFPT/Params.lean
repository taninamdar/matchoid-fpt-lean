module

public import Mathlib
public import MatchoidFPT.Defs

@[expose] public section

namespace MatchoidFPT

/-!
# The parameters of the algorithm (Lemma 5.1)

With `d = (t + 1) k`, `δ = 1/(4kλ³)`, `q = ⌈(13 d²/δ) ln(d/δ)⌉`, `Q = (dq + 2)^{2d}`,
`ν = ⌈(1 + ln Q)/δ⌉` and `h = kλ + k + λ`, we have `q ≥ dν + h` and `Q (1 - δ)^ν < 1`.
-/

open Real

namespace Matchoid

/-- The number `ν` of Lemma 4.7 used in the analysis. -/
noncomputable def nuParam (t k lam : ℕ) : ℕ :=
  ⌈(1 + Real.log ((((t + 1) * k * qParam t k lam + 2) ^ (2 * ((t + 1) * k)) : ℕ) : ℝ)) *
    (4 * k * (lam : ℝ) ^ 3)⌉₊

/-- **Lemma 5.1.** -/
theorem params {t k lam : ℕ} (hk : 1 ≤ k) (hlam : 5 ≤ lam) :
    (t + 1) * k * nuParam t k lam + (k * lam + k + lam) ≤ qParam t k lam ∧
    ((((t + 1) * k * qParam t k lam + 2) ^ (2 * ((t + 1) * k)) : ℕ) : ℝ) *
      (1 - 1 / (4 * k * (lam : ℝ) ^ 3)) ^ nuParam t k lam < 1 := by
  set d := (t + 1) * k with hd_def
  set q := qParam t k lam
  set ν := nuParam t k lam
  set Q := (d * q + 2) ^ (2 * d)
  have hd1 : 1 ≤ d := by rw [hd_def]; nlinarith
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL5 : (5 : ℝ) ≤ lam := by exact_mod_cast hlam
  set P : ℝ := 4 * k * (lam : ℝ) ^ 3 with hP_def
  have hlam3 : (125 : ℝ) ≤ (lam : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hL5 3; norm_num at this; linarith
  have hP : (500 : ℝ) ≤ P := by rw [hP_def]; nlinarith
  set θ : ℝ := d * P with hθ_def
  have hθP : P ≤ θ := by rw [hθ_def]; nlinarith
  have hθd : 500 * (d : ℝ) ≤ θ := by rw [hθ_def]; nlinarith
  have hθ : (500 : ℝ) ≤ θ := by linarith
  set L := Real.log θ with hL_def
  have hL1 : 1 ≤ L := by
    rw [hL_def, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLθ : L ≤ θ := by
    have := Real.log_le_sub_one_of_pos (show 0 < θ by linarith)
    linarith
  -- `q` lies between `13 d θ L` and `13 d θ L + 1`
  have hqdef : (q : ℝ) = ⌈13 * (d : ℝ) ^ 2 * P * L⌉₊ := by
    simp only [q, qParam, d, P, L, θ]
  have hq_lo : 13 * (d : ℝ) * θ * L ≤ q := by
    rw [hqdef]
    have := Nat.le_ceil (13 * (d : ℝ) ^ 2 * P * L)
    rw [hθ_def]; nlinarith
  have hq_hi : (q : ℝ) ≤ 13 * (d : ℝ) * θ * L + 1 := by
    rw [hqdef]
    have hpos : 0 ≤ 13 * (d : ℝ) ^ 2 * P * L := by positivity
    have := Nat.ceil_lt_add_one hpos
    rw [hθ_def]; nlinarith
  -- `ln Q ≤ 10 d L`
  have hdq : (d : ℝ) * q + 2 ≤ θ ^ 5 := by
    have h1 : (d : ℝ) * q ≤ 13 * (d : ℝ) ^ 2 * θ * L + d := by nlinarith
    have h2 : 13 * (d : ℝ) ^ 2 * θ * L ≤ θ ^ 4 / 2 := by
      have hd' : (d : ℝ) ≤ θ / 500 := by linarith
      have e1 : (d : ℝ) ^ 2 ≤ (θ / 500) ^ 2 := pow_le_pow_left₀ (by linarith) hd' 2
      have e2 : θ * L ≤ θ * θ := mul_le_mul_of_nonneg_left hLθ (by linarith)
      have e3 : 13 * (d : ℝ) ^ 2 * (θ * L) ≤ 13 * (θ / 500) ^ 2 * (θ * θ) := by
        apply mul_le_mul (by linarith) e2 (by positivity) (by positivity)
      nlinarith
    have h3 : (d : ℝ) + 2 ≤ θ ^ 4 / 2 := by
      have : θ ≤ θ ^ 4 / 2 := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 500) hθ 3]
      linarith
    have h4 : θ ^ 4 ≤ θ ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hQpos : (0 : ℝ) < Q := by positivity
  have hlogQ : Real.log (Q : ℝ) ≤ 10 * d * L := by
    have e : ((Q : ℕ) : ℝ) = ((d : ℝ) * q + 2) ^ (2 * d) := by simp [Q]
    rw [e, Real.log_pow]
    have h1 : Real.log ((d : ℝ) * q + 2) ≤ Real.log (θ ^ 5) :=
      Real.log_le_log (by positivity) hdq
    rw [Real.log_pow] at h1
    push_cast at h1 ⊢
    have : 0 ≤ (2 * (d : ℝ)) := by positivity
    nlinarith
  have hlogQ0 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by
    have : (1 : ℕ) ≤ Q := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this)
  have hνdef : (ν : ℝ) = ⌈(1 + Real.log (Q : ℝ)) * P⌉₊ := by simp only [ν, nuParam, Q, d, q, P]
  have hν_lo : (1 + Real.log (Q : ℝ)) * P ≤ ν := by rw [hνdef]; exact Nat.le_ceil _
  have hν_hi : (ν : ℝ) ≤ (1 + 10 * d * L) * P + 1 := by
    rw [hνdef]
    have := Nat.ceil_lt_add_one (show 0 ≤ (1 + Real.log (Q : ℝ)) * P by positivity)
    nlinarith
  refine ⟨?_, ?_⟩
  · -- `dν + h ≤ q`
    have hh : ((k * lam + k + lam : ℕ) : ℝ) ≤ θ := by
      push_cast
      have h1 : (k : ℝ) * lam + k + lam ≤ 3 * k * lam := by nlinarith
      have h2 : 3 * (k : ℝ) * lam ≤ P := by
        rw [hP_def]
        have e1 : (lam : ℝ) ≤ (lam : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
        have e2 : 3 * (k : ℝ) * lam ≤ 4 * k * lam := by nlinarith
        have e3 : 4 * (k : ℝ) * lam ≤ 4 * k * (lam : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
        linarith
      linarith
    have hdν : (d : ℝ) * ν ≤ d + θ + 10 * d * θ * L := by
      have := mul_le_mul_of_nonneg_left hν_hi (show (0 : ℝ) ≤ d by positivity)
      calc (d : ℝ) * ν ≤ d * ((1 + 10 * d * L) * P + 1) := this
        _ = d + θ + 10 * d * θ * L := by rw [hθ_def]; ring
    have hdθ : (d : ℝ) ≤ θ := by linarith
    have hdL : θ ≤ d * θ * L := by
      have h1 : 1 ≤ (d : ℝ) * L := one_le_mul_of_one_le_of_one_le hD hL1
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ θ by linarith)
      calc θ = θ * 1 := by ring
        _ ≤ θ * (d * L) := h2
        _ = d * θ * L := by ring
    have : ((d * ν + (k * lam + k + lam) : ℕ) : ℝ) ≤ q := by
      push_cast at hh ⊢
      linarith
    exact_mod_cast this
  · -- `Q (1 - δ)^ν < 1`
    have hδ : 1 / P = 1 / (4 * k * (lam : ℝ) ^ 3) := rfl
    rw [← hδ]
    have hδ0 : 0 ≤ 1 - 1 / P := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have h1 : (1 - 1 / P) ^ ν ≤ Real.exp (-(ν / P)) := by
      calc (1 - 1 / P) ^ ν ≤ (Real.exp (-(1 / P))) ^ ν :=
            pow_le_pow_left₀ hδ0 (Real.one_sub_le_exp_neg _) _
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : 1 + Real.log (Q : ℝ) ≤ ν / P := by
      rw [le_div_iff₀ (by linarith)]; exact hν_lo
    have h3 : Real.exp (-(ν / P)) ≤ Real.exp (-1 - Real.log (Q : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h4 : (Q : ℝ) * Real.exp (-1 - Real.log (Q : ℝ)) = Real.exp (-1) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hQpos]
      field_simp
    have h5 : Real.exp (-1) < 1 := by
      have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
      rwa [Real.exp_zero] at this
    calc (Q : ℝ) * (1 - 1 / P) ^ ν ≤ (Q : ℝ) * Real.exp (-1 - Real.log (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) hQpos.le
      _ < 1 := by rw [h4]; exact h5

end Matchoid

end MatchoidFPT
