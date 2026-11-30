/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# Numerical bounds for the Euler–Mascheroni constant and the Odlyzko constants

The sequence a n = H_n - log n - 1/(2n) is increasing (for n ≥ 1), u n = H_n - log (n + 1/2) is
decreasing, a n ≤ u n, and a n → γ; hence a n ≤ γ ≤ u n. We evaluate at n = 128.
-/

namespace Odlyzko
open Real Filter Topology

/-- log (1 + 1/a) ≤ 1/(2a) + 1/(2(a+1)) (trapezoid bound), from the series of log (1 + 1/a). -/
lemma log_one_add_inv_le {a : ℝ} (ha : 0 < a) :
    Real.log (1 + a⁻¹) ≤ 1 / (2 * a) + 1 / (2 * (a + 1)) := by
  have hy0 : (0 : ℝ) < 1 / (2 * a + 1) := by positivity
  have hy1 : 1 / (2 * a + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hy2 : (1 / (2 * a + 1)) ^ 2 < 1 := by nlinarith
  have hgeo : HasSum (fun k : ℕ => 2 * (1 / (2 * a + 1)) * ((1 / (2 * a + 1)) ^ 2) ^ k)
      (2 * (1 / (2 * a + 1)) * (1 - (1 / (2 * a + 1)) ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left _
  have hle : Real.log (1 + a⁻¹) ≤ 2 * (1 / (2 * a + 1)) * (1 - (1 / (2 * a + 1)) ^ 2)⁻¹ := by
    refine hasSum_le (fun k => ?_) (Real.hasSum_log_one_add_inv ha) hgeo
    have h1 : (1 : ℝ) / (2 * k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hp : 0 ≤ (1 / (2 * a + 1)) ^ (2 * k + 1) := by positivity
    calc 2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1)
        ≤ 2 * 1 * (1 / (2 * a + 1)) ^ (2 * k + 1) := by gcongr
      _ = 2 * (1 / (2 * a + 1)) * ((1 / (2 * a + 1)) ^ 2) ^ k := by rw [← pow_mul]; ring
  have he : 1 - (1 / (2 * a + 1)) ^ 2 = 4 * a * (a + 1) / (2 * a + 1) ^ 2 := by
    field_simp; ring
  have he2 : 2 * (1 / (2 * a + 1)) * (1 - (1 / (2 * a + 1)) ^ 2)⁻¹
      = 1 / (2 * a) + 1 / (2 * (a + 1)) := by
    rw [he]; field_simp; ring
  linarith

/-- 2/(2a+1) ≤ log (1 + 1/a) (first term of the series). -/
lemma two_div_le_log_one_add_inv {a : ℝ} (ha : 0 < a) :
    2 / (2 * a + 1) ≤ Real.log (1 + a⁻¹) := by
  have h := le_hasSum (Real.hasSum_log_one_add_inv ha) 0 (fun j _ => by positivity)
  norm_num at h
  rw [div_eq_mul_inv]; linarith

/-- Lower sequence H_n - log n - 1/(2n). -/
noncomputable def gammaLow (n : ℕ) : ℝ := (harmonic n : ℝ) - Real.log n - 1 / (2 * n)

/-- Upper sequence H_n - log (n + 1/2). -/
noncomputable def gammaUp (n : ℕ) : ℝ := (harmonic n : ℝ) - Real.log (n + 1 / 2)

lemma gammaLow_le_succ {n : ℕ} (hn : 1 ≤ n) : gammaLow n ≤ gammaLow (n + 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := log_one_add_inv_le hn0
  have hlog : Real.log (1 + (n : ℝ)⁻¹) = Real.log ((n : ℝ) + 1) - Real.log n := by
    rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
  have e : ((n : ℝ) + 1)⁻¹ - 1 / (2 * ((n : ℝ) + 1)) = 1 / (2 * ((n : ℝ) + 1)) := by
    field_simp; ring
  unfold gammaLow
  rw [harmonic_succ]; push_cast
  rw [hlog] at h
  linarith

lemma gammaUp_succ_le (n : ℕ) : gammaUp (n + 1) ≤ gammaUp n := by
  have ha : (0 : ℝ) < n + 1 / 2 := by positivity
  have h := two_div_le_log_one_add_inv ha
  have hlog : Real.log (1 + ((n : ℝ) + 1 / 2)⁻¹)
      = Real.log ((n : ℝ) + 1 + 1 / 2) - Real.log (n + 1 / 2) := by
    rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp; ring
  have e : 2 / (2 * ((n : ℝ) + 1 / 2) + 1) = ((n : ℝ) + 1)⁻¹ := by field_simp; ring
  unfold gammaUp
  rw [harmonic_succ]; push_cast
  rw [hlog, e] at h
  linarith

lemma gammaLow_le_gammaUp {n : ℕ} (hn : 1 ≤ n) : gammaLow n ≤ gammaUp n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 1 / 2) / n by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  have e : ((n : ℝ) + 1 / 2) / n - 1 = 1 / (2 * n) := by field_simp; ring
  unfold gammaLow gammaUp
  linarith

lemma gammaLow_mono {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) : gammaLow n ≤ gammaLow m := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (gammaLow_le_succ (hn.trans hm))

lemma gammaUp_anti {n m : ℕ} (hnm : n ≤ m) : gammaUp m ≤ gammaUp n := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (gammaUp_succ_le m).trans ih

lemma tendsto_gammaLow : Tendsto gammaLow atTop (𝓝 eulerMascheroniConstant) := by
  have h1 := Real.tendsto_harmonic_sub_log
  have h2 : Tendsto (fun n : ℕ => 1 / (2 * (n : ℝ))) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).congr (fun n => by ring)
  have h := h1.sub h2
  rw [sub_zero] at h
  exact h

theorem gammaLow_le_eulerMascheroni {n : ℕ} (hn : 1 ≤ n) :
    gammaLow n ≤ eulerMascheroniConstant :=
  ge_of_tendsto tendsto_gammaLow (eventually_atTop.2 ⟨n, fun _ hm => gammaLow_mono hn hm⟩)

theorem eulerMascheroni_le_gammaUp {n : ℕ} (hn : 1 ≤ n) :
    eulerMascheroniConstant ≤ gammaUp n :=
  le_of_tendsto tendsto_gammaLow (eventually_atTop.2
    ⟨n, fun _ hm => (gammaLow_le_gammaUp (hn.trans hm)).trans (gammaUp_anti hm)⟩)

lemma harmonic_128_bounds :
    (543314709 / 100000000 : ℚ) < harmonic 128 ∧ harmonic 128 < (54331471 / 10000000 : ℚ) := by
  have h : harmonic 128 = (72552921080947538317446905633815133414572988188576608701 / 13353756090997411579403749204440236542538872688049072000 : ℚ) := by
    norm_num [harmonic, Finset.sum_range_succ]
  rw [h]; constructor <;> norm_num

theorem eulerMascheroni_gt : (0.5772 : ℝ) < eulerMascheroniConstant := by
  have h := gammaLow_le_eulerMascheroni (n := 128) (by norm_num)
  have hH : ((543314709 / 100000000 : ℚ) : ℝ) < ((harmonic 128 : ℚ) : ℝ) :=
    Rat.cast_lt.2 harmonic_128_bounds.1
  have hlog : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
  unfold gammaLow at h
  push_cast at h hH
  rw [hlog] at h
  have := Real.log_two_lt_d9
  norm_num at h hH this ⊢
  linarith

theorem eulerMascheroni_lt : eulerMascheroniConstant < 0.5773 := by
  have h := eulerMascheroni_le_gammaUp (n := 128) (by norm_num)
  have hH : ((harmonic 128 : ℚ) : ℝ) < ((54331471 / 10000000 : ℚ) : ℝ) :=
    Rat.cast_lt.2 harmonic_128_bounds.2
  have hlog : Real.log ((128 : ℝ) + 1 / 2) = 7 * Real.log 2 + Real.log (257 / 256) := by
    rw [show (128 : ℝ) + 1 / 2 = 2 ^ 7 * (257 / 256) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h3 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 257 / 256 by norm_num)
  unfold gammaUp at h
  push_cast at h hH
  rw [hlog] at h
  have := Real.log_two_gt_d9
  norm_num at h hH h3 this ⊢
  linarith

lemma exp_two_gt : (7.389 : ℝ) < Real.exp 2 := by
  have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h]; nlinarith [Real.exp_one_gt_d9]

lemma exp_two_lt : Real.exp 2 < (7.3891 : ℝ) := by
  have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h]; nlinarith [Real.exp_one_lt_d9, Real.exp_one_gt_d9]

theorem totallyReal_const_gt :
    (215.3 : ℝ) < 8 * π * Real.exp (eulerMascheroniConstant + π / 2) := by
  have hγ := eulerMascheroni_gt
  have hπ := Real.pi_gt_d6
  have h1 : Real.exp (2 + 0.147996) ≤ Real.exp (eulerMascheroniConstant + π / 2) :=
    Real.exp_le_exp.2 (by linarith)
  have hs : (1.1595 : ℝ) < Real.exp 0.147996 :=
    lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (by norm_num) 5)
  have hE : (8.567 : ℝ) < Real.exp (eulerMascheroniConstant + π / 2) := by
    refine lt_of_lt_of_le ?_ h1
    rw [Real.exp_add]
    calc (8.567 : ℝ) < 7.389 * 1.1595 := by norm_num
      _ < _ := mul_lt_mul exp_two_gt hs.le (by norm_num) (Real.exp_pos _).le
  nlinarith

theorem totallyReal_const_lt :
    8 * π * Real.exp (eulerMascheroniConstant + π / 2) < 215.4 := by
  have hγ := eulerMascheroni_lt
  have hπ := Real.pi_lt_d6
  have hπ0 := Real.pi_pos
  have h1 : Real.exp (eulerMascheroniConstant + π / 2) ≤ Real.exp (2 + 0.1480965) :=
    Real.exp_le_exp.2 (by linarith)
  have hs : Real.exp 0.1480965 < (1.1597 : ℝ) :=
    lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 5) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hE : Real.exp (eulerMascheroniConstant + π / 2) < (8.5692 : ℝ) := by
    refine lt_of_le_of_lt h1 ?_
    rw [Real.exp_add]
    calc Real.exp 2 * Real.exp 0.1480965 < 7.3891 * 1.1597 :=
          mul_lt_mul exp_two_lt hs.le (Real.exp_pos _) (by norm_num)
      _ < 8.5692 := by norm_num
  have hE0 := Real.exp_pos (eulerMascheroniConstant + π / 2)
  nlinarith

theorem cm_const_gt : (44.7 : ℝ) < 8 * π * Real.exp eulerMascheroniConstant := by
  have hγ := eulerMascheroni_gt
  have hπ := Real.pi_gt_d6
  have h1 : Real.exp 0.5772 ≤ Real.exp eulerMascheroniConstant := Real.exp_le_exp.2 hγ.le
  have hs : (1.781 : ℝ) < Real.exp 0.5772 :=
    lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (by norm_num) 8)
  nlinarith

theorem cm_const_lt : 8 * π * Real.exp eulerMascheroniConstant < 44.8 := by
  have hγ := eulerMascheroni_lt
  have hπ := Real.pi_lt_d6
  have hπ0 := Real.pi_pos
  have h1 : Real.exp eulerMascheroniConstant ≤ Real.exp 0.5773 := Real.exp_le_exp.2 hγ.le
  have hs : Real.exp 0.5773 < (1.7813 : ℝ) :=
    lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 8) (by norm_num))
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hE0 := Real.exp_pos eulerMascheroniConstant
  nlinarith

end Odlyzko

