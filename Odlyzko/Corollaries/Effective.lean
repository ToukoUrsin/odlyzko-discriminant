/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Main
import Odlyzko.Corollaries.EffectivePart2
import Odlyzko.Corollaries.EffectivePart3

/-!
# An effective form of the Odlyzko–Serre GRH discriminant bound

The o(1) of the asymptotic bound is made explicit, with the classical rate O(1 / (log n)²):
for a number field K of degree n ≥ 2 whose Dedekind zeta function satisfies GRH,

  log |d_K| ≥ r₁ (log 8π + γ + π/2) + 2 r₂ (log 8π + γ) - n * effErr n,
  effErr n = 165 / Λ² + 62 / (log n * Λ * sqrt Λ),   Λ = 2 log n - 2 log (log n),

so effErr n ~ (165/4) / (log n)².

Proof.  Poitou's inequality (ZetaData.poitou) with the test function
g_m(y) = ℓ(y) (H_m - ℓ(y)), ℓ(y) = ∑_{j ≤ m} (1 - e^{-y})^j / j (Part3), m = n ⌈n / (log n)²⌉:

* g_m(0) = 0, hence 1 - F(x) ≤ ε x² / 2 with ε = ∫ g'² / ∫ g² ≤ 10 / H_m² (Part2, Part3), and
  the two correction integrals are at most (17/2) ε and 8 ε;
* F ≤ 1 and F(x) ≤ (30 m / H_m³) e^{-x}, hence ∫₀^∞ F cosh (x/2) ≤ 2 sqrt (30 m / H_m³);
* H_m ≥ log (m + 1) ≥ Λ.
-/

namespace Odlyzko

open NumberField Module Real Filter Topology

namespace Eff

/-- Poitou's inequality for g_m, with all three integrals bounded explicitly. -/
theorem zetaData_bound_gm (D : ZetaData) {m : ℕ} (hm : 1 ≤ m) :
    D.r₁ * (Real.log (8 * π) + eulerMascheroniConstant + π / 2)
      + 2 * D.r₂ * (Real.log (8 * π) + eulerMascheroniConstant)
      - ((D.r₁ : ℝ) + 2 * D.r₂) * (165 / Hm m ^ 2)
      - 8 * Real.sqrt (30 * m / Hm m ^ 3) ≤ Real.log D.d := by
  have adm := gm_admissible hm
  have hH := Hm_pos hm
  have hε : (0 : ℝ) ≤ 10 / Hm m ^ 2 := by positivity
  have hs := sinh_integral_le adm (gm_eval_zero m) hε (gm_deriv_le hm)
  have hc := cosh_integral_le adm (gm_eval_zero m) hε (gm_deriv_le hm)
  have h3 := gm_I3_le_sqrt hm
  have hP := D.poitou (gm m) adm
  unfold poitouBound at hP
  have hr1 : (0 : ℝ) ≤ D.r₁ := Nat.cast_nonneg _
  have hr2 : (0 : ℝ) ≤ D.r₂ := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hs (add_nonneg hr1 (mul_nonneg zero_le_two hr2))
  have h2 := mul_le_mul_of_nonneg_left hc hr1
  have h4 : 0 ≤ (D.r₂ : ℝ) * (10 / Hm m ^ 2) := mul_nonneg hr2 hε
  have e : (165 : ℝ) / Hm m ^ 2 = 33 / 2 * (10 / Hm m ^ 2) := by ring
  rw [e]
  linarith

lemma self_le_exp_half {s : ℝ} (hs : 0 ≤ s) : s ≤ Real.exp (s / 2) := by
  have h1 : s / 4 + 1 ≤ Real.exp (s / 4) := Real.add_one_le_exp _
  have h2 : Real.exp (s / 2) = Real.exp (s / 4) * Real.exp (s / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 := mul_le_mul h1 h1 (by linarith) (le_trans (by linarith) h1)
  rw [h2]
  nlinarith [sq_nonneg (s / 4 - 1)]

/-- (log n)² ≤ n for n ≥ 1. -/
lemma log_sq_le {n : ℝ} (hn : 1 ≤ n) : Real.log n ^ 2 ≤ n := by
  have hn0 : 0 ≤ n := by linarith
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have h1 : Real.log (Real.sqrt n) ≤ Real.sqrt n / 2 :=
    (Real.log_le_iff_le_exp hs).mpr (self_le_exp_half hs.le)
  rw [Real.log_sqrt hn0] at h1
  have h2 : Real.log n ≤ Real.sqrt n := by linarith
  have h3 : 0 ≤ Real.log n := Real.log_nonneg hn
  calc Real.log n ^ 2 ≤ Real.sqrt n ^ 2 := pow_le_pow_left₀ h3 h2 2
    _ = n := Real.sq_sqrt hn0

end Eff

/-- Explicit error function (per unit of degree):
165 / Λ² + 62 / (log n * Λ * sqrt Λ) with Λ = 2 log n - 2 log (log n). -/
noncomputable def effErr (n : ℝ) : ℝ :=
  165 / (2 * Real.log n - 2 * Real.log (Real.log n)) ^ 2
    + 62 / (Real.log n * (2 * Real.log n - 2 * Real.log (Real.log n))
        * Real.sqrt (2 * Real.log n - 2 * Real.log (Real.log n)))

theorem effErr_tendsto_zero : Tendsto effErr atTop (𝓝 0) := by
  have hLt : Tendsto (fun n : ℝ => Real.log n) atTop atTop := Real.tendsto_log_atTop
  have hH0 : Tendsto (fun n : ℝ => 2 * Real.log n - 2 * Real.log (Real.log n)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hLt
    filter_upwards [hLt.eventually_gt_atTop 0] with n hn
    have := (Real.log_le_iff_le_exp hn).mpr (Eff.self_le_exp_half hn.le)
    linarith
  have h1 : Tendsto (fun n : ℝ => 165 / (2 * Real.log n - 2 * Real.log (Real.log n)) ^ 2)
      atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp hH0).const_div_atTop 165
  have h2 : Tendsto (fun n : ℝ => 62 / (Real.log n
      * (2 * Real.log n - 2 * Real.log (Real.log n))
      * Real.sqrt (2 * Real.log n - 2 * Real.log (Real.log n)))) atTop (𝓝 0) :=
    ((hLt.atTop_mul_atTop₀ hH0).atTop_mul_atTop₀
      (Real.tendsto_sqrt_atTop.comp hH0)).const_div_atTop 62
  have h := h1.add h2
  rw [add_zero] at h
  exact h

/-- Effective abstract form. -/
theorem ZetaData.log_d_effective (D : ZetaData) (hn : 2 ≤ (D.r₁ : ℝ) + 2 * D.r₂) :
    D.r₁ * (Real.log (8 * π) + eulerMascheroniConstant + π / 2)
      + 2 * D.r₂ * (Real.log (8 * π) + eulerMascheroniConstant)
      - ((D.r₁ : ℝ) + 2 * D.r₂) * effErr ((D.r₁ : ℝ) + 2 * D.r₂) ≤ Real.log D.d := by
  unfold effErr
  have hN : 2 ≤ D.r₁ + 2 * D.r₂ := by
    have : (2 : ℝ) ≤ ((D.r₁ + 2 * D.r₂ : ℕ) : ℝ) := by push_cast; exact hn
    exact_mod_cast this
  set n : ℝ := (D.r₁ : ℝ) + 2 * D.r₂ with hn_def
  have hn0 : 0 < n := by linarith
  have hL : 0 < Real.log n := Real.log_pos (by linarith)
  have hLn : Real.log n ^ 2 ≤ n := Eff.log_sq_le (by linarith)
  set L : ℝ := Real.log n with hL_def
  have hlogL : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos hL
  set H0 : ℝ := 2 * L - 2 * Real.log L with hH0_def
  have hH0 : 0 < H0 := by linarith
  have hq : 0 < n / L ^ 2 := by positivity
  set k : ℕ := ⌈n / L ^ 2⌉₊ with hk_def
  have hk1 : n / L ^ 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hk2 : (k : ℝ) < n / L ^ 2 + 1 := Nat.ceil_lt_add_one hq.le
  have hk0 : 0 < k := Nat.ceil_pos.mpr hq
  set m : ℕ := (D.r₁ + 2 * D.r₂) * k with hm_def
  have hmR : (m : ℝ) = n * k := by rw [hm_def, hn_def]; push_cast; ring
  have hm1 : 1 ≤ m := Nat.mul_pos (by omega) hk0
  have hB := Eff.zetaData_bound_gm D hm1
  rw [← hn_def] at hB
  -- H_m ≥ Λ
  have hHH : H0 ≤ Eff.Hm m := by
    have h1 := Eff.log_le_Hm m
    have h2 : n ^ 2 / L ^ 2 ≤ (m : ℝ) + 1 := by
      rw [hmR]
      have h := mul_le_mul_of_nonneg_left hk1 hn0.le
      have e : n ^ 2 / L ^ 2 = n * (n / L ^ 2) := by ring
      linarith
    have h3 : Real.log (n ^ 2 / L ^ 2) ≤ Real.log ((m : ℝ) + 1) :=
      Real.log_le_log (by positivity) h2
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h3
    push_cast at h3
    linarith
  have hH : 0 < Eff.Hm m := lt_of_lt_of_le hH0 hHH
  have hmain : 165 / Eff.Hm m ^ 2 ≤ 165 / H0 ^ 2 := by gcongr
  have hm2 : (m : ℝ) ≤ 2 * n ^ 2 / L ^ 2 := by
    rw [hmR]
    have h1 : n * k ≤ n * (n / L ^ 2 + 1) := mul_le_mul_of_nonneg_left hk2.le hn0.le
    have h2 : n ≤ n ^ 2 / L ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have e : n * (n / L ^ 2 + 1) = n ^ 2 / L ^ 2 + n := by ring
    have e' : 2 * n ^ 2 / L ^ 2 = n ^ 2 / L ^ 2 + n ^ 2 / L ^ 2 := by ring
    linarith
  have hsH : 0 < Real.sqrt H0 := Real.sqrt_pos.mpr hH0
  have hA : 30 * (m : ℝ) / Eff.Hm m ^ 3 ≤ (31 / 4 * n / (L * H0 * Real.sqrt H0)) ^ 2 := by
    have hs : Real.sqrt H0 ^ 2 = H0 := Real.sq_sqrt hH0.le
    have e : (31 / 4 * n / (L * H0 * Real.sqrt H0)) ^ 2
        = 961 / 16 * (n ^ 2 / (L ^ 2 * H0 ^ 3)) := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, hs]; ring
    have e2 : 30 * (2 * n ^ 2 / L ^ 2) / H0 ^ 3 = 60 * (n ^ 2 / (L ^ 2 * H0 ^ 3)) := by
      field_simp; ring
    have hpos : 0 ≤ n ^ 2 / (L ^ 2 * H0 ^ 3) := by positivity
    calc 30 * (m : ℝ) / Eff.Hm m ^ 3 ≤ 30 * (2 * n ^ 2 / L ^ 2) / H0 ^ 3 := by gcongr
      _ = 60 * (n ^ 2 / (L ^ 2 * H0 ^ 3)) := e2
      _ ≤ 961 / 16 * (n ^ 2 / (L ^ 2 * H0 ^ 3)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hpos
      _ = _ := e.symm
  have hsq : Real.sqrt (30 * (m : ℝ) / Eff.Hm m ^ 3) ≤ 31 / 4 * n / (L * H0 * Real.sqrt H0) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hA⟩
  have h5 := mul_le_mul_of_nonneg_left hmain hn0.le
  have e1 : n * (165 / H0 ^ 2 + 62 / (L * H0 * Real.sqrt H0))
      = n * (165 / H0 ^ 2) + 8 * (31 / 4 * n / (L * H0 * Real.sqrt H0)) := by ring
  rw [e1]
  linarith

theorem log_discr_effective_of_zetaGRH (K : Type) [Field K] [NumberField K] (h : ZetaGRH K)
    (hn : 2 ≤ finrank ℚ K) :
    (InfinitePlace.nrRealPlaces K : ℝ) * (Real.log (8 * π) + eulerMascheroniConstant + π / 2)
      + 2 * (InfinitePlace.nrComplexPlaces K : ℝ) * (Real.log (8 * π) + eulerMascheroniConstant)
      - (finrank ℚ K : ℝ) * effErr (finrank ℚ K) ≤ Real.log ((|discr K| : ℤ) : ℝ) := by
  have e : (finrank ℚ K : ℝ) =
      (InfinitePlace.nrRealPlaces K : ℝ) + 2 * (InfinitePlace.nrComplexPlaces K : ℝ) := by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank K]
    push_cast
    rfl
  have hn' : (2 : ℝ) ≤ (finrank ℚ K : ℝ) := by exact_mod_cast hn
  rw [e] at hn' ⊢
  exact (zetaData K h).log_d_effective hn'

/-- Totally real fields, GRH from the upstream axiom: explicit root discriminant bound. -/
theorem totallyReal_rootDiscr_effective (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (hn : 2 ≤ finrank ℚ K) :
    8 * π * Real.exp (eulerMascheroniConstant + π / 2) * Real.exp (-(effErr (finrank ℚ K)))
      ≤ ((|discr K| : ℤ) : ℝ) ^ (1 / (finrank ℚ K : ℝ)) := by
  have h := log_discr_effective_of_zetaGRH K (zetaGRH_of_isTotallyReal K) hn
  rw [IsTotallyReal.nrComplexPlaces_eq_zero K, ← IsTotallyReal.finrank K] at h
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at h
  have hd := abs_discr_cast_pos K
  have hnR : (0 : ℝ) < (finrank ℚ K : ℝ) := by exact_mod_cast finrank_pos
  have h3 : Real.log (8 * π) + (eulerMascheroniConstant + π / 2) + -(effErr (finrank ℚ K))
      ≤ Real.log ((|discr K| : ℤ) : ℝ) * (1 / (finrank ℚ K : ℝ)) := by
    rw [mul_one_div, le_div_iff₀ hnR]
    linarith
  rw [Real.rpow_def_of_pos hd, ← Real.exp_log (show (0 : ℝ) < 8 * π by positivity),
    ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr h3

end Odlyzko

