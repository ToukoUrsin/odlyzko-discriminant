/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Analytic.Family
import Odlyzko.Analytic.Poitou
import Odlyzko.Analytic.CorrLip
import Odlyzko.Corollaries.EffectivePart2

/-!
# A flat test function: g_m(y) = ℓ(y) (H_m - ℓ(y))

Here ℓ(y) = L_m(1 - e^{-y}) with L_m(v) = ∑_{j=1}^m v^j / j (the truncated series of
-log(1 - v)), and H_m = L_m(1) is the m-th harmonic number.  The function ℓ increases from 0
to H_m with derivative ℓ' = 1 - (1 - e^{-y})^m ∈ [0, 1] (≈ 1 for y < log m and ≈ 0 beyond), and
g_m is a polynomial in e^{-y} without constant term, so it is an exponential sum with rates
1, 2, ….  Substituting s = ℓ(y):

* ∫ g_m'² ≤ ∫ ℓ' (H - 2ℓ)² = H³/3,
* ∫ g_m² ≥ ∫ ℓ' ℓ² (H - ℓ)² = H⁵/30,
* F(x) ≤ 30 m e^{-x} / H³, and F ≤ 1.
-/

namespace Odlyzko

namespace Eff

open MeasureTheory Real Polynomial Filter Topology

/-- e^{-y} p(e^{-y}) as an exponential sum, with rates 1, 2, …. -/
noncomputable def polyExp (p : ℝ[X]) : ExpSum where
  n := p.natDegree + 1
  a := fun i => p.coeff i
  τ := fun i => ((i : ℕ) : ℝ) + 1

lemma polyExp_eval (p : ℝ[X]) (y : ℝ) :
    (polyExp p).eval y = Real.exp (-y) * p.eval (Real.exp (-y)) := by
  show ∑ i : Fin (p.natDegree + 1), p.coeff (i : ℕ) * Real.exp (-((((i : ℕ) : ℝ) + 1) * y)) = _
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine (Fin.sum_univ_eq_sum_range
    (fun i => p.coeff i * Real.exp (-(((i : ℝ) + 1) * y))) (p.natDegree + 1)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Real.exp (-(((i : ℝ) + 1) * y)) = Real.exp (-y) * Real.exp (-y) ^ i := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [this]; ring

/-- L_m(v) = ∑_{j<m} v^{j+1}/(j+1). -/
noncomputable def Lr (m : ℕ) (v : ℝ) : ℝ := ∑ j ∈ Finset.range m, v ^ (j + 1) / ((j : ℝ) + 1)

/-- The harmonic number H_m. -/
noncomputable def Hm (m : ℕ) : ℝ := ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1)

noncomputable def polyA (m : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range m, C (1 / ((j : ℝ) + 1)) * (1 - X) ^ (j + 1)

noncomputable def polyB (m : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range m, C (1 / ((j : ℝ) + 1)) * ∑ i ∈ Finset.range (j + 1), (1 - X) ^ i

/-- The test function g_m. -/
noncomputable def gm (m : ℕ) : ExpSum := polyExp (polyA m * polyB m)

/-- ℓ(y) = L_m(1 - e^{-y}). -/
noncomputable def ell (m : ℕ) (y : ℝ) : ℝ := Lr m (1 - Real.exp (-y))

/-- ℓ'(y) = 1 - (1 - e^{-y})^m. -/
noncomputable def ellD (m : ℕ) (y : ℝ) : ℝ := 1 - (1 - Real.exp (-y)) ^ m

lemma polyA_eval (m : ℕ) (u : ℝ) : (polyA m).eval u = Lr m (1 - u) := by
  unfold polyA Lr
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
  ring

lemma polyB_eval (m : ℕ) (u : ℝ) : u * (polyB m).eval u = Hm m - Lr m (1 - u) := by
  unfold polyB Lr Hm
  rw [Polynomial.eval_finsetSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, Polynomial.eval_finsetSum]
  have h := mul_neg_geom_sum (1 - u) (j + 1)
  rw [sub_sub_cancel] at h
  linear_combination (1 / ((j : ℝ) + 1)) * h

lemma gm_eval (m : ℕ) (y : ℝ) : (gm m).eval y = ell m y * (Hm m - ell m y) := by
  unfold gm
  have hB := polyB_eval m (Real.exp (-y))
  unfold ell
  rw [polyExp_eval, eval_mul, polyA_eval, ← hB]
  ring

lemma v_mem {y : ℝ} (hy : 0 ≤ y) : 0 ≤ 1 - Real.exp (-y) ∧ 1 - Real.exp (-y) ≤ 1 := by
  have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 := Real.exp_pos (-y)
  constructor <;> linarith

lemma Lr_nonneg (m : ℕ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ Lr m v :=
  Finset.sum_nonneg fun j _ => by positivity

lemma Lr_le_Hm (m : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : Lr m v ≤ Hm m := by
  unfold Lr Hm
  refine Finset.sum_le_sum fun j _ => ?_
  exact div_le_div_of_nonneg_right (pow_le_one₀ hv0 hv1) (by positivity)

lemma Hm_sub_Lr_le (m : ℕ) {v : ℝ} (hv0 : 0 ≤ v) :
    Hm m - Lr m v ≤ m * (1 - v) := by
  unfold Lr Hm
  rw [← Finset.sum_sub_distrib]
  calc ∑ j ∈ Finset.range m, (1 / ((j : ℝ) + 1) - v ^ (j + 1) / ((j : ℝ) + 1))
      ≤ ∑ j ∈ Finset.range m, (1 - v) := Finset.sum_le_sum fun j _ => by
        have hb : 1 + ((j + 1 : ℕ) : ℝ) * (v - 1) ≤ (1 + (v - 1)) ^ (j + 1) :=
          one_add_mul_le_pow (by linarith) (j + 1)
        rw [show 1 + (v - 1) = v by ring] at hb
        push_cast at hb
        rw [← sub_div, div_le_iff₀ (by positivity)]
        linarith
    _ = m * (1 - v) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma ell_nonneg (m : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ ell m y := Lr_nonneg m (v_mem hy).1

lemma ell_le_Hm (m : ℕ) {y : ℝ} (hy : 0 ≤ y) : ell m y ≤ Hm m :=
  Lr_le_Hm m (v_mem hy).1 (v_mem hy).2

lemma Hm_sub_ell_le (m : ℕ) {y : ℝ} (hy : 0 ≤ y) : Hm m - ell m y ≤ m * Real.exp (-y) := by
  have := Hm_sub_Lr_le m (v_mem hy).1
  rwa [sub_sub_cancel] at this

lemma ell_zero (m : ℕ) : ell m 0 = 0 := by simp [ell, Lr]

lemma ellD_nonneg (m : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ ellD m y :=
  sub_nonneg.2 (pow_le_one₀ (v_mem hy).1 (v_mem hy).2)

lemma ellD_le_one (m : ℕ) {y : ℝ} (hy : 0 ≤ y) : ellD m y ≤ 1 := by
  have := pow_nonneg (v_mem hy).1 m
  unfold ellD
  linarith

lemma hasDerivAt_ell (m : ℕ) (y : ℝ) : HasDerivAt (ell m) (ellD m y) y := by
  have hv : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) (Real.exp (-y)) y := by
    have h1 : HasDerivAt (fun y : ℝ => -y) (-1) y := (hasDerivAt_id' y).fun_neg
    exact (h1.exp.const_sub 1).congr_deriv (by ring)
  have hsum : HasDerivAt
      (fun y => ∑ j ∈ Finset.range m, (1 - Real.exp (-y)) ^ (j + 1) / ((j : ℝ) + 1))
      (∑ j ∈ Finset.range m, (1 - Real.exp (-y)) ^ j * Real.exp (-y)) y := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    refine ((hv.fun_pow (j + 1)).div_const ((j : ℝ) + 1)).congr_deriv ?_
    have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  have e : ∑ j ∈ Finset.range m, (1 - Real.exp (-y)) ^ j * Real.exp (-y) = ellD m y := by
    rw [← Finset.sum_mul, mul_comm]
    have := mul_neg_geom_sum (1 - Real.exp (-y)) m
    rwa [sub_sub_cancel] at this
  rw [← e]
  exact hsum

lemma ell_le_self (m : ℕ) {y : ℝ} (hy : 0 ≤ y) : ell m y ≤ y := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => t - ell m t) (1 - ellD m t) t :=
    fun t => (hasDerivAt_id' t).fun_sub (hasDerivAt_ell m t)
  have hmono : MonotoneOn (fun t => t - ell m t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd t).deriv]
      have := ellD_le_one m (le_of_lt ht)
      linarith
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  simp only [ell_zero, sub_zero] at this
  linarith

lemma tendsto_ell (m : ℕ) : Tendsto (ell m) atTop (𝓝 (Hm m)) := by
  have hc : Continuous (Lr m) := by unfold Lr; fun_prop
  have h1 : Tendsto (fun y : ℝ => 1 - Real.exp (-y)) atTop (𝓝 (1 - 0)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1
  have h2 := (hc.tendsto (1 - 0)).comp h1
  have e : Lr m (1 - 0) = Hm m := by simp [Lr, Hm]
  rw [e] at h2
  exact h2

/-- Substitution s = ℓ(y). -/
lemma integral_comp_ell (m : ℕ) {Ψ q : ℝ → ℝ} (hΨ : ∀ s, HasDerivAt Ψ (q s) s)
    (hq : ∀ s, 0 ≤ q s) :
    IntegrableOn (fun y => q (ell m y) * ellD m y) (Set.Ioi 0) ∧
      ∫ y in Set.Ioi (0 : ℝ), q (ell m y) * ellD m y = Ψ (Hm m) - Ψ 0 := by
  have hderiv : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun y => Ψ (ell m y)) (q (ell m y) * ellD m y) y :=
    fun y _ => (hΨ (ell m y)).comp y (hasDerivAt_ell m y)
  have hpos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ q (ell m y) * ellD m y :=
    fun y hy => mul_nonneg (hq _) (ellD_nonneg m (le_of_lt hy))
  have hlim : Tendsto (fun y => Ψ (ell m y)) atTop (𝓝 (Ψ (Hm m))) :=
    ((hΨ (Hm m)).continuousAt.tendsto).comp (tendsto_ell m)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim, ell_zero]

lemma integral_q1 (m : ℕ) :
    IntegrableOn (fun y => (ell m y * (Hm m - ell m y)) ^ 2 * ellD m y) (Set.Ioi 0) ∧
      ∫ y in Set.Ioi (0 : ℝ), (ell m y * (Hm m - ell m y)) ^ 2 * ellD m y = Hm m ^ 5 / 30 := by
  have hΨ : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => Hm m ^ 2 * s ^ 3 / 3 - Hm m * s ^ 4 / 2 + s ^ 5 / 5)
      ((fun s : ℝ => (s * (Hm m - s)) ^ 2) s) s := by
    intro s
    have := ((((hasDerivAt_pow 3 s).const_mul (Hm m ^ 2)).div_const 3).fun_sub
      (((hasDerivAt_pow 4 s).const_mul (Hm m)).div_const 2)).fun_add
      ((hasDerivAt_pow 5 s).div_const 5)
    refine this.congr_deriv ?_
    norm_num; ring
  have h := integral_comp_ell m hΨ (fun s => sq_nonneg _)
  refine ⟨h.1, h.2.trans ?_⟩
  ring

lemma integral_q2 (m : ℕ) :
    IntegrableOn (fun y => (Hm m - 2 * ell m y) ^ 2 * ellD m y) (Set.Ioi 0) ∧
      ∫ y in Set.Ioi (0 : ℝ), (Hm m - 2 * ell m y) ^ 2 * ellD m y = Hm m ^ 3 / 3 := by
  have hΨ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -((Hm m - 2 * s) ^ 3 / 6))
      ((fun s : ℝ => (Hm m - 2 * s) ^ 2) s) s := by
    intro s
    have := (((((hasDerivAt_id' s).const_mul 2).const_sub (Hm m)).fun_pow 3).div_const 6).fun_neg
    refine this.congr_deriv ?_
    norm_num; ring
  have h := integral_comp_ell m hΨ (fun s => sq_nonneg _)
  refine ⟨h.1, h.2.trans ?_⟩
  ring

lemma gm_tau_pos (m : ℕ) (i : Fin (gm m).n) : 0 < (gm m).τ i := by
  show (0 : ℝ) < ((i : ℕ) : ℝ) + 1
  positivity

lemma gm_eval_nonneg (m : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ (gm m).eval y := by
  rw [gm_eval]
  exact mul_nonneg (ell_nonneg m hy) (sub_nonneg.2 (ell_le_Hm m hy))

lemma gm_eval_zero (m : ℕ) : (gm m).eval 0 = 0 := by
  rw [gm_eval, ell_zero, zero_mul]

lemma gm_corr_zero' (m : ℕ) :
    (gm m).corr 0 = ∫ y in Set.Ioi (0 : ℝ), (gm m).eval y * (gm m).eval y := by
  simp only [ExpSum.corr, abs_zero, add_zero]

lemma gm_sq_integrable (m : ℕ) :
    IntegrableOn (fun y => (gm m).eval y * (gm m).eval y) (Set.Ioi 0) := by
  have := (gm m).integrableOn_eval_mul (gm_tau_pos m) 0
  simpa using this

/-- ∫ g_m² ≥ H⁵/30. -/
theorem gm_corr_lower (m : ℕ) : Hm m ^ 5 / 30 ≤ (gm m).corr 0 := by
  obtain ⟨hint, hval⟩ := integral_q1 m
  rw [gm_corr_zero', ← hval]
  refine setIntegral_mono_on hint (gm_sq_integrable m) measurableSet_Ioi fun y hy => ?_
  have hy0 : (0 : ℝ) ≤ y := le_of_lt hy
  rw [gm_eval]
  have hD0 := ellD_nonneg m hy0
  have hD1 := ellD_le_one m hy0
  have h := mul_nonneg (sq_nonneg (ell m y * (Hm m - ell m y))) (sub_nonneg.2 hD1)
  nlinarith

lemma gm_deriv_eval (m : ℕ) (y : ℝ) :
    (gm m).derivSum.eval y = ellD m y * (Hm m - 2 * ell m y) := by
  have h1 := FamilyAux.hasDerivAt_eval (gm m) y
  have e : (gm m).eval = fun y => ell m y * (Hm m - ell m y) := funext (gm_eval m)
  rw [e] at h1
  have hl := hasDerivAt_ell m y
  have h2 := hl.fun_mul (hl.const_sub (Hm m))
  exact h1.unique (h2.congr_deriv (by ring))

/-- ∫ g_m'² ≤ H³/3. -/
theorem gm_deriv_corr_le (m : ℕ) : (gm m).derivSum.corr 0 ≤ Hm m ^ 3 / 3 := by
  have hc : (gm m).derivSum.corr 0
      = ∫ y in Set.Ioi (0 : ℝ), (gm m).derivSum.eval y * (gm m).derivSum.eval y := by
    simp only [ExpSum.corr, abs_zero, add_zero]
  have hint0 : IntegrableOn (fun y => (gm m).derivSum.eval y * (gm m).derivSum.eval y)
      (Set.Ioi 0) := by
    have := (gm m).derivSum.integrableOn_eval_mul (gm_tau_pos m) 0
    simpa using this
  obtain ⟨hint, hval⟩ := integral_q2 m
  rw [hc, ← hval]
  refine setIntegral_mono_on hint0 hint measurableSet_Ioi fun y hy => ?_
  have hy0 : (0 : ℝ) ≤ y := le_of_lt hy
  rw [gm_deriv_eval]
  have hD0 := ellD_nonneg m hy0
  have hD1 := ellD_le_one m hy0
  have h := mul_nonneg (sq_nonneg (Hm m - 2 * ell m y)) (mul_nonneg hD0 (sub_nonneg.2 hD1))
  nlinarith

lemma Hm_eq_harmonic (m : ℕ) : Hm m = (harmonic m : ℝ) := by
  unfold Hm harmonic
  push_cast
  simp [one_div]

lemma log_le_Hm (m : ℕ) : Real.log ((m : ℝ) + 1) ≤ Hm m := by
  have := log_add_one_le_harmonic m
  rw [Hm_eq_harmonic]
  push_cast at this
  exact this

lemma Hm_pos {m : ℕ} (hm : 1 ≤ m) : 0 < Hm m := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact lt_of_lt_of_le (Real.log_pos (by linarith)) (log_le_Hm m)

theorem gm_admissible {m : ℕ} (hm : 1 ≤ m) : Admissible (gm m) := by
  refine ⟨fun i => ?_, fun y hy => gm_eval_nonneg m hy, ?_⟩
  · show (1 : ℝ) / 2 < ((i : ℕ) : ℝ) + 1
    have := Nat.cast_nonneg (α := ℝ) (i : ℕ)
    linarith
  · have := Hm_pos hm
    exact lt_of_lt_of_le (by positivity) (gm_corr_lower m)

/-- ∫ g_m'² ≤ (10 / H²) ∫ g_m². -/
theorem gm_deriv_le {m : ℕ} (hm : 1 ≤ m) :
    (gm m).derivSum.corr 0 ≤ 10 / Hm m ^ 2 * (gm m).corr 0 := by
  have hH := Hm_pos hm
  have h1 := gm_deriv_corr_le m
  have h2 := gm_corr_lower m
  have h3 : Hm m ^ 3 / 3 = 10 / Hm m ^ 2 * (Hm m ^ 5 / 30) := by field_simp; ring
  have h4 : 10 / Hm m ^ 2 * (Hm m ^ 5 / 30) ≤ 10 / Hm m ^ 2 * (gm m).corr 0 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- corr x ≤ H² m e^{-x} for x ≥ 0. -/
theorem gm_corr_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (gm m).corr x ≤ Hm m ^ 2 * m * Real.exp (-x) := by
  have hR : IntegrableOn (fun y : ℝ => Hm m ^ 2 * m * Real.exp (-x)
      * (y * Real.exp (-(1 * y)))) (Set.Ioi 0) := Integrable.const_mul integrableOn_id_exp _
  have hL := (gm m).integrableOn_eval_mul (gm_tau_pos m) x
  have hmono : (gm m).corr x ≤ ∫ y in Set.Ioi (0 : ℝ), Hm m ^ 2 * m * Real.exp (-x)
      * (y * Real.exp (-(1 * y))) := by
    unfold ExpSum.corr
    refine setIntegral_mono_on hL hR measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) ≤ y := le_of_lt hy
    have hz0 : (0 : ℝ) ≤ y + x := add_nonneg hy0 hx
    rw [abs_of_nonneg hx, gm_eval, gm_eval]
    have he : Real.exp (-(y + x)) = Real.exp (-x) * Real.exp (-(1 * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    have a1 := ell_nonneg m hy0
    have a2 := ell_le_Hm m hy0
    have a3 := ell_le_self m hy0
    have b1 := ell_nonneg m hz0
    have b2 := ell_le_Hm m hz0
    have b3 := Hm_sub_ell_le m hz0
    rw [he] at b3
    have hH : 0 ≤ Hm m := a1.trans a2
    have hE : 0 ≤ (m : ℝ) * (Real.exp (-x) * Real.exp (-(1 * y))) := by positivity
    have c1 : ell m y * (Hm m - ell m y) ≤ y * Hm m :=
      mul_le_mul a3 (by linarith) (by linarith) hy0
    have c2 : ell m (y + x) * (Hm m - ell m (y + x))
        ≤ Hm m * (m * (Real.exp (-x) * Real.exp (-(1 * y)))) :=
      mul_le_mul b2 b3 (by linarith) hH
    calc ell m y * (Hm m - ell m y) * (ell m (y + x) * (Hm m - ell m (y + x)))
        ≤ y * Hm m * (Hm m * (m * (Real.exp (-x) * Real.exp (-(1 * y))))) :=
          mul_le_mul c1 c2 (mul_nonneg b1 (by linarith)) (mul_nonneg hy0 hH)
      _ = _ := by ring
  rw [integral_const_mul, integral_id_exp, mul_one] at hmono
  exact hmono

/-- F(x) ≤ (30 m / H³) e^{-x} for x ≥ 0. -/
theorem gm_F_le {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    (gm m).F x ≤ 30 * m / Hm m ^ 3 * Real.exp (-x) := by
  have hH := Hm_pos hm
  have hc := (gm_admissible hm).corr_pos
  have h1 := gm_corr_le m hx
  have h2 := gm_corr_lower m
  unfold ExpSum.F
  rw [div_le_iff₀ hc]
  have hex := Real.exp_pos (-x)
  have h3 : Hm m ^ 2 * m * Real.exp (-x)
      = 30 * m / Hm m ^ 3 * Real.exp (-x) * (Hm m ^ 5 / 30) := by field_simp
  have h4 : 30 * m / Hm m ^ 3 * Real.exp (-x) * (Hm m ^ 5 / 30)
      ≤ 30 * m / Hm m ^ 3 * Real.exp (-x) * (gm m).corr 0 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- If F(x) ≤ A e^{-x} for x ≥ 0 then ∫₀^∞ F(x) cosh (x/2) dx ≤ (4/3) A. -/
theorem I3_le_of_F_le {g : ExpSum} (adm : Admissible g) {A : ℝ}
    (hF : ∀ x : ℝ, 0 ≤ x → g.F x ≤ A * Real.exp (-x)) :
    ∫ x in Set.Ioi (0 : ℝ), g.F x * Real.cosh (x / 2) ≤ 4 / 3 * A := by
  have hA : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2) * x)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have hB : IntegrableOn (fun x : ℝ => Real.exp (-(3 / 2) * x)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have hI : IntegrableOn (fun x : ℝ => A *
      ((Real.exp (-(1 / 2) * x) + Real.exp (-(3 / 2) * x)) / 2)) (Set.Ioi 0) :=
    Integrable.const_mul (Integrable.div_const (Integrable.add hA hB) 2) _
  calc ∫ x in Set.Ioi (0 : ℝ), g.F x * Real.cosh (x / 2)
      ≤ ∫ x in Set.Ioi (0 : ℝ), A *
          ((Real.exp (-(1 / 2) * x) + Real.exp (-(3 / 2) * x)) / 2) := by
        refine setIntegral_mono_on (integrableOn_poitou_F_cosh _ adm) hI measurableSet_Ioi ?_
        intro x hx
        have hF' := hF x (le_of_lt hx)
        have hcosh : 0 ≤ Real.cosh (x / 2) := (Real.cosh_pos _).le
        have e : Real.exp (-x) * Real.cosh (x / 2)
            = (Real.exp (-(1 / 2) * x) + Real.exp (-(3 / 2) * x)) / 2 := by
          have e1 : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-(1 / 2) * x) := by
            rw [← Real.exp_add]; congr 1; ring
          have e2 : Real.exp (-x) * Real.exp (-(x / 2)) = Real.exp (-(3 / 2) * x) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [Real.cosh_eq, ← e1, ← e2]; ring
        calc g.F x * Real.cosh (x / 2)
            ≤ A * Real.exp (-x) * Real.cosh (x / 2) := mul_le_mul_of_nonneg_right hF' hcosh
          _ = _ := by rw [mul_assoc, e]
    _ = 4 / 3 * A := by
        rw [integral_const_mul, integral_div, integral_add hA hB,
          integral_exp_mul_Ioi (by norm_num) 0, integral_exp_mul_Ioi (by norm_num) 0]
        norm_num
        ring

lemma F_le_one {g : ExpSum} (adm : Admissible g) (x : ℝ) : g.F x ≤ 1 := by
  have hτ : ∀ i, 0 < g.τ i := fun i => lt_trans (by norm_num) (adm.half_lt i)
  unfold ExpSum.F
  rw [div_le_one adm.corr_pos]
  exact g.corr_le_corr_zero hτ x

/-- Splitting at X: use F ≤ 1 on [0, X] and F(x) ≤ A e^{-x} beyond. -/
theorem I3_le_split {g : ExpSum} (adm : Admissible g) {A X : ℝ} (hX : 0 ≤ X)
    (hF : ∀ x : ℝ, 0 ≤ x → g.F x ≤ A * Real.exp (-x)) :
    ∫ x in Set.Ioi (0 : ℝ), g.F x * Real.cosh (x / 2)
      ≤ 2 * Real.sinh (X / 2)
        + A * (Real.exp (-(1 / 2) * X) + Real.exp (-(3 / 2) * X) / 3) := by
  have hint := integrableOn_poitou_F_cosh g adm
  have hintX : IntegrableOn (fun x => g.F x * Real.cosh (x / 2)) (Set.Ioi X) :=
    hint.mono_set (Set.Ioi_subset_Ioi hX)
  rw [← intervalIntegral.integral_interval_add_Ioi hint hintX]
  have hcc : Continuous fun x : ℝ => Real.cosh (x / 2) := by fun_prop
  have h1 : ∫ x in (0 : ℝ)..X, g.F x * Real.cosh (x / 2) ≤ 2 * Real.sinh (X / 2) := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) X,
        HasDerivAt (fun x : ℝ => 2 * Real.sinh (x / 2)) (Real.cosh (x / 2)) x := by
      intro x _
      have := ((Real.hasDerivAt_sinh (x / 2)).comp x ((hasDerivAt_id' x).div_const 2)).const_mul 2
      exact this.congr_deriv (by ring)
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcc.intervalIntegrable 0 X)
    have hmono : ∫ x in (0 : ℝ)..X, g.F x * Real.cosh (x / 2)
        ≤ ∫ x in (0 : ℝ)..X, Real.cosh (x / 2) := by
      refine intervalIntegral.integral_mono_on hX ?_ (hcc.intervalIntegrable 0 X) ?_
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mpr
          (hint.mono_set Set.Ioc_subset_Ioi_self)
      · intro x _
        exact mul_le_of_le_one_left (Real.cosh_pos _).le (F_le_one adm x)
    rw [hval] at hmono
    simpa using hmono
  have hA : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2) * x)) (Set.Ioi X) :=
    integrableOn_exp_mul_Ioi (by norm_num) X
  have hB : IntegrableOn (fun x : ℝ => Real.exp (-(3 / 2) * x)) (Set.Ioi X) :=
    integrableOn_exp_mul_Ioi (by norm_num) X
  have hI : IntegrableOn (fun x : ℝ => A *
      ((Real.exp (-(1 / 2) * x) + Real.exp (-(3 / 2) * x)) / 2)) (Set.Ioi X) :=
    Integrable.const_mul (Integrable.div_const (Integrable.add hA hB) 2) _
  have h2 : ∫ x in Set.Ioi X, g.F x * Real.cosh (x / 2)
      ≤ A * (Real.exp (-(1 / 2) * X) + Real.exp (-(3 / 2) * X) / 3) := by
    calc ∫ x in Set.Ioi X, g.F x * Real.cosh (x / 2)
        ≤ ∫ x in Set.Ioi X, A *
            ((Real.exp (-(1 / 2) * x) + Real.exp (-(3 / 2) * x)) / 2) := by
          refine setIntegral_mono_on hintX hI measurableSet_Ioi ?_
          intro x hx
          have hx0 : (0 : ℝ) ≤ x := hX.trans (le_of_lt hx)
          have hF' := hF x hx0
          have hcosh : 0 ≤ Real.cosh (x / 2) := (Real.cosh_pos _).le
          have e : Real.exp (-x) * Real.cosh (x / 2)
              = (Real.exp (-(1 / 2) * x) + Real.exp (-(3 / 2) * x)) / 2 := by
            have e1 : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-(1 / 2) * x) := by
              rw [← Real.exp_add]; congr 1; ring
            have e2 : Real.exp (-x) * Real.exp (-(x / 2)) = Real.exp (-(3 / 2) * x) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [Real.cosh_eq, ← e1, ← e2]; ring
          calc g.F x * Real.cosh (x / 2)
              ≤ A * Real.exp (-x) * Real.cosh (x / 2) := mul_le_mul_of_nonneg_right hF' hcosh
            _ = _ := by rw [mul_assoc, e]
      _ = A * (Real.exp (-(1 / 2) * X) + Real.exp (-(3 / 2) * X) / 3) := by
          rw [integral_const_mul, integral_div, integral_add hA hB,
            integral_exp_mul_Ioi (by norm_num) X, integral_exp_mul_Ioi (by norm_num) X]
          ring
  linarith

/-- If F(x) ≤ A e^{-x} for x ≥ 0 then ∫₀^∞ F(x) cosh (x/2) dx ≤ 2 √A. -/
theorem I3_le_sqrt {g : ExpSum} (adm : Admissible g) {A : ℝ} (hA : 0 < A)
    (hF : ∀ x : ℝ, 0 ≤ x → g.F x ≤ A * Real.exp (-x)) :
    ∫ x in Set.Ioi (0 : ℝ), g.F x * Real.cosh (x / 2) ≤ 2 * Real.sqrt A := by
  have hE0 : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hA2 : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
  rcases le_total A 1 with h | h
  · have h1 := I3_le_of_F_le adm hF
    have h2 : Real.sqrt A ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one, by rw [one_pow]; exact h⟩
    nlinarith
  · have hX : 0 ≤ Real.log A := Real.log_nonneg h
    have h1 := I3_le_split adm hX hF
    have hE1 : 1 ≤ Real.sqrt A := by
      rw [Real.one_le_sqrt]
      exact h
    have e1 : Real.exp (Real.log A / 2) = Real.sqrt A := by
      rw [← Real.log_sqrt hA.le, Real.exp_log hE0]
    have e2 : Real.exp (-(1 / 2) * Real.log A) = 1 / Real.sqrt A := by
      rw [show -(1 / 2) * Real.log A = -(Real.log A / 2) by ring, Real.exp_neg, e1, one_div]
    have e3 : Real.exp (-(3 / 2) * Real.log A) = 1 / Real.sqrt A ^ 3 := by
      rw [show -(3 / 2) * Real.log A = ((3 : ℕ) : ℝ) * (-(Real.log A / 2)) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_neg, e1, one_div, inv_pow]
    rw [Real.sinh_eq, e1, Real.exp_neg, e1, e2, e3] at h1
    have h3 : 2 * ((Real.sqrt A - (Real.sqrt A)⁻¹) / 2)
        + A * (1 / Real.sqrt A + 1 / Real.sqrt A ^ 3 / 3)
        = 2 * Real.sqrt A - 2 / (3 * Real.sqrt A) := by
      nth_rewrite 3 [← hA2]
      field_simp
      ring
    have h4 : 0 < 2 / (3 * Real.sqrt A) := by positivity
    linarith

/-- ∫₀^∞ F(x) cosh (x/2) dx ≤ 40 m / H³. -/
theorem gm_I3_le {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in Set.Ioi (0 : ℝ), (gm m).F x * Real.cosh (x / 2) ≤ 40 * m / Hm m ^ 3 := by
  have h := I3_le_of_F_le (gm_admissible hm) (A := 30 * m / Hm m ^ 3)
    (fun x hx => gm_F_le hm hx)
  have e : 4 / 3 * (30 * (m : ℝ) / Hm m ^ 3) = 40 * m / Hm m ^ 3 := by ring
  rw [e] at h
  exact h

/-- ∫₀^∞ F(x) cosh (x/2) dx ≤ 2 √(30 m / H³). -/
theorem gm_I3_le_sqrt {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in Set.Ioi (0 : ℝ), (gm m).F x * Real.cosh (x / 2)
      ≤ 2 * Real.sqrt (30 * m / Hm m ^ 3) := by
  have hH := Hm_pos hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  exact I3_le_sqrt (gm_admissible hm) (by positivity) (fun x hx => gm_F_le hm hx)

end Eff

end Odlyzko
