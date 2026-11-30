/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Defs

/-!
# Admissible exponential sums with small derivative

Family: g(y) = (e^{-hy} (1 - e^{-hy}))^{k+2} with h = 1/(k+2), i.e.
g(y) = e^{-y} (1 - e^{-y/(k+2)})^{k+2}, rates 1 + j/(k+2), 0 ≤ j ≤ k+2.
With u = e^{-hy} and W = g g', one has pointwise
2(k+1) g'^2 - 5 h^2 (k+2)^2 g^2 ≤ (k+2) W' and ∫₀^∞ W' = 0, hence
∫ g'^2 ≤ 5/(2(k+1)) ∫ g^2.
-/

namespace Odlyzko

namespace FamilyAux

open MeasureTheory Filter Topology

/-- u = e^{-hy}. -/
noncomputable def u (h y : ℝ) : ℝ := Real.exp (-(h * y))

/-- g as a polynomial in u. -/
noncomputable def gP (k : ℕ) (x : ℝ) : ℝ := x ^ (k + 2) * (1 - x) ^ (k + 2)

/-- g' as a polynomial in u. -/
noncomputable def dP (h : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  -(((k : ℝ) + 2) * h) * (x ^ (k + 2) * (1 - x) ^ (k + 1) * (1 - 2 * x))

/-- g'' as a polynomial in u. -/
noncomputable def d2P (h : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  -(((k : ℝ) + 2) * h ^ 2) * x ^ (k + 2) * (1 - x) ^ k *
    (-((k : ℝ) + 2) * (1 - x) * (1 - 2 * x) + ((k : ℝ) + 1) * x * (1 - 2 * x) + 2 * (1 - x) * x)

/-- The family. -/
noncomputable def fam (h : ℝ) (k : ℕ) : ExpSum where
  n := k + 2 + 1
  a := fun j => (-1 : ℝ) ^ (j : ℕ) * ((k + 2).choose (j : ℕ) : ℝ)
  τ := fun j => h * ((k + 2 + (j : ℕ) : ℕ) : ℝ)

lemma hasDerivAt_eval (g : ExpSum) (y : ℝ) : HasDerivAt g.eval (g.derivSum.eval y) y := by
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin g.n)),
      HasDerivAt (fun y : ℝ => g.a i * Real.exp (-(g.τ i * y)))
        (-(g.τ i) * g.a i * Real.exp (-(g.τ i * y))) y := by
    intro i _
    have h1 : HasDerivAt (fun y : ℝ => -(g.τ i * y)) (-(g.τ i)) y := by
      simpa using ((hasDerivAt_id' y).const_mul (g.τ i)).fun_neg
    exact (h1.exp.const_mul (g.a i)).congr_deriv (by ring)
  exact HasDerivAt.fun_sum hi

lemma hasDerivAt_u (h y : ℝ) : HasDerivAt (u h) (-h * u h y) y := by
  have h1 : HasDerivAt (fun y : ℝ => -(h * y)) (-h) y := by
    simpa using ((hasDerivAt_id' y).const_mul h).fun_neg
  exact h1.exp.congr_deriv (by simp only [u]; ring)

lemma hasDerivAt_gP (h : ℝ) (k : ℕ) (y : ℝ) :
    HasDerivAt (fun y => gP k (u h y)) (dP h k (u h y)) y := by
  have hu := hasDerivAt_u h y
  have h1 := hu.fun_pow (k + 2)
  have h2 := (hu.const_sub 1).fun_pow (k + 2)
  rw [show k + 2 - 1 = k + 1 by omega] at h1 h2
  refine (h1.fun_mul h2).congr_deriv ?_
  simp only [dP]; push_cast; ring

lemma hasDerivAt_dP (h : ℝ) (k : ℕ) (y : ℝ) :
    HasDerivAt (fun y => dP h k (u h y)) (d2P h k (u h y)) y := by
  have hu := hasDerivAt_u h y
  have hA := hu.fun_pow (k + 2)
  have hS := (hu.const_sub 1).fun_pow (k + 1)
  have hT := (hu.const_mul 2).const_sub 1
  rw [show k + 2 - 1 = k + 1 by omega] at hA
  rw [show k + 1 - 1 = k by omega] at hS
  refine (((hA.fun_mul hS).fun_mul hT).const_mul (-(((k : ℝ) + 2) * h))).congr_deriv ?_
  simp only [d2P]; push_cast; ring

lemma fam_eval (h : ℝ) (k : ℕ) (y : ℝ) : (fam h k).eval y = gP k (u h y) := by
  have key : ∀ j : ℕ, Real.exp (-(h * ((k + 2 + j : ℕ) : ℝ) * y)) = u h y ^ (k + 2 + j) := by
    intro j
    unfold u
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hbin : (1 - u h y) ^ (k + 2) = ∑ j ∈ Finset.range (k + 2 + 1),
      (-(u h y)) ^ j * 1 ^ (k + 2 - j) * ((k + 2).choose j : ℝ) := by
    rw [← add_pow]; congr 1; ring
  show ∑ j : Fin (k + 2 + 1), ((-1 : ℝ) ^ (j : ℕ) * ((k + 2).choose (j : ℕ) : ℝ)) *
      Real.exp (-(h * ((k + 2 + (j : ℕ) : ℕ) : ℝ) * y)) = u h y ^ (k + 2) * (1 - u h y) ^ (k + 2)
  simp only [key]
  rw [hbin, Finset.mul_sum]
  refine (Fin.sum_univ_eq_sum_range
    (fun j => (-1 : ℝ) ^ j * ((k + 2).choose j : ℝ) * u h y ^ (k + 2 + j)) (k + 2 + 1)).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_pow (u h y) j, one_pow]; ring

lemma fam_deriv_eval (h : ℝ) (k : ℕ) (y : ℝ) : (fam h k).derivSum.eval y = dP h k (u h y) := by
  have h1 := hasDerivAt_eval (fam h k) y
  have e : (fam h k).eval = fun y => gP k (u h y) := funext (fam_eval h k)
  rw [e] at h1
  exact h1.unique (hasDerivAt_gP h k y)

lemma key_ineq (h : ℝ) (k : ℕ) (x : ℝ) :
    2 * ((k : ℝ) + 1) * (dP h k x * dP h k x) - 5 * h ^ 2 * ((k : ℝ) + 2) ^ 2 * (gP k x * gP k x)
      ≤ ((k : ℝ) + 2) * (dP h k x * dP h k x + gP k x * d2P h k x) := by
  have e : ((k : ℝ) + 2) * (dP h k x * dP h k x + gP k x * d2P h k x)
      - (2 * ((k : ℝ) + 1) * (dP h k x * dP h k x)
          - 5 * h ^ 2 * ((k : ℝ) + 2) ^ 2 * (gP k x * gP k x))
      = ((k : ℝ) + 2) ^ 2 * h ^ 2 * (x ^ (k + 2) * (1 - x) ^ (k + 1)) ^ 2
          * (13 * x ^ 2 - 19 * x + 7) := by
    simp only [gP, dP, d2P]; ring
  have h1 : 0 ≤ 13 * x ^ 2 - 19 * x + 7 := by nlinarith [sq_nonneg (26 * x - 19)]
  have h2 : 0 ≤ ((k : ℝ) + 2) ^ 2 * h ^ 2 * (x ^ (k + 2) * (1 - x) ^ (k + 1)) ^ 2
      * (13 * x ^ 2 - 19 * x + 7) := mul_nonneg (by positivity) h1
  linarith

lemma tendsto_u {h : ℝ} (hh : 0 < h) : Tendsto (u h) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => h * y) atTop atTop := tendsto_id.const_mul_atTop hh
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1

lemma intOn {h : ℝ} (hh : 0 < h) {P : ℝ → ℝ} (hP : Continuous P) :
    IntegrableOn (fun y => u h y * P (u h y)) (Set.Ioi 0) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hP.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hint : IntegrableOn (fun y : ℝ => C * Real.exp (-h * y)) (Set.Ioi 0) :=
    Integrable.const_mul (exp_neg_integrableOn_Ioi 0 hh) C
  have hcont : Continuous (fun y => u h y * P (u h y)) := by unfold u; fun_prop
  refine Integrable.mono' hint hcont.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_
  have hy0 : (0 : ℝ) < y := hy
  have hu0 : 0 ≤ u h y := (Real.exp_pos _).le
  have hu1 : u h y ≤ 1 := by
    unfold u; rw [Real.exp_le_one_iff]; nlinarith [mul_pos hh hy0]
  have hb := hC _ ⟨hu0, hu1⟩
  have e : Real.exp (-h * y) = u h y := by unfold u; congr 1; ring
  rw [norm_mul, Real.norm_of_nonneg hu0, e, mul_comm C]
  exact mul_le_mul_of_nonneg_left hb hu0

lemma intOn_GG {h : ℝ} (hh : 0 < h) (k : ℕ) :
    IntegrableOn (fun y => gP k (u h y) * gP k (u h y)) (Set.Ioi 0) := by
  have := intOn hh (P := fun x => x ^ (k + 1) * (1 - x) ^ (k + 2) * gP k x)
    (by unfold gP; fun_prop)
  refine this.congr_fun (fun y _ => ?_) measurableSet_Ioi
  simp only [gP]; ring

lemma intOn_DD {h : ℝ} (hh : 0 < h) (k : ℕ) :
    IntegrableOn (fun y => dP h k (u h y) * dP h k (u h y)) (Set.Ioi 0) := by
  have := intOn hh
    (P := fun x => -(((k : ℝ) + 2) * h) * (x ^ (k + 1) * (1 - x) ^ (k + 1) * (1 - 2 * x))
      * dP h k x)
    (by unfold dP; fun_prop)
  refine this.congr_fun (fun y _ => ?_) measurableSet_Ioi
  simp only [dP]; ring

lemma intOn_GD2 {h : ℝ} (hh : 0 < h) (k : ℕ) :
    IntegrableOn (fun y => gP k (u h y) * d2P h k (u h y)) (Set.Ioi 0) := by
  have := intOn hh (P := fun x => x ^ (k + 1) * (1 - x) ^ (k + 2) * d2P h k x)
    (by unfold d2P; fun_prop)
  refine this.congr_fun (fun y _ => ?_) measurableSet_Ioi
  simp only [gP]; ring

lemma intOn_W' {h : ℝ} (hh : 0 < h) (k : ℕ) :
    IntegrableOn (fun y => dP h k (u h y) * dP h k (u h y) + gP k (u h y) * d2P h k (u h y))
      (Set.Ioi 0) :=
  Integrable.add (intOn_DD hh k) (intOn_GD2 hh k)

lemma integral_W' {h : ℝ} (hh : 0 < h) (k : ℕ) :
    ∫ y in Set.Ioi (0 : ℝ),
      (dP h k (u h y) * dP h k (u h y) + gP k (u h y) * d2P h k (u h y)) = 0 := by
  have hW : Continuous fun y => gP k (u h y) * dP h k (u h y) := by
    unfold gP dP u; fun_prop
  have hQ : Continuous fun x => gP k x * dP h k x := by unfold gP dP; fun_prop
  have ht : Tendsto (fun y => gP k (u h y) * dP h k (u h y)) atTop (𝓝 0) :=
    (hQ.tendsto' 0 0 (by simp [gP])).comp (tendsto_u hh)
  have key := integral_Ioi_of_hasDerivAt_of_tendsto
    (f := fun y => gP k (u h y) * dP h k (u h y))
    (f' := fun y => dP h k (u h y) * dP h k (u h y) + gP k (u h y) * d2P h k (u h y))
    (a := 0) (m := 0) hW.continuousWithinAt
    (fun y _ => (hasDerivAt_gP h k y).fun_mul (hasDerivAt_dP h k y)) (intOn_W' hh k) ht
  rw [key]; simp [gP, u]

lemma main_ineq {h : ℝ} (hh : 0 < h) (k : ℕ) :
    2 * ((k : ℝ) + 1) * ∫ y in Set.Ioi (0 : ℝ), dP h k (u h y) * dP h k (u h y)
      ≤ 5 * h ^ 2 * ((k : ℝ) + 2) ^ 2 * ∫ y in Set.Ioi (0 : ℝ), gP k (u h y) * gP k (u h y) := by
  have hDD := Integrable.const_mul (intOn_DD hh k) (2 * ((k : ℝ) + 1))
  have hGG := Integrable.const_mul (intOn_GG hh k) (5 * h ^ 2 * ((k : ℝ) + 2) ^ 2)
  have hW := Integrable.const_mul (intOn_W' hh k) ((k : ℝ) + 2)
  have hmono : ∫ y in Set.Ioi (0 : ℝ),
      (2 * ((k : ℝ) + 1) * (dP h k (u h y) * dP h k (u h y))
        - 5 * h ^ 2 * ((k : ℝ) + 2) ^ 2 * (gP k (u h y) * gP k (u h y)))
      ≤ ∫ y in Set.Ioi (0 : ℝ),
        ((k : ℝ) + 2) * (dP h k (u h y) * dP h k (u h y) + gP k (u h y) * d2P h k (u h y)) :=
    setIntegral_mono (Integrable.sub hDD hGG) hW (fun y => key_ineq h k (u h y))
  rw [integral_sub hDD hGG, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_W' hh k, mul_zero] at hmono
  linarith

lemma GG_pos {h : ℝ} (hh : 0 < h) (k : ℕ) :
    0 < ∫ y in Set.Ioi (0 : ℝ), gP k (u h y) * gP k (u h y) := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun y => mul_self_nonneg _) (intOn_GG hh k)]
  have hsub : Set.Ioi (0 : ℝ) ⊆
      Function.support (fun y => gP k (u h y) * gP k (u h y)) ∩ Set.Ioi 0 := by
    intro y hy
    refine ⟨?_, hy⟩
    have hy0 : (0 : ℝ) < y := hy
    have h0 : 0 < u h y := Real.exp_pos _
    have h1 : u h y < 1 := by
      unfold u; rw [Real.exp_lt_one_iff]; nlinarith [mul_pos hh hy0]
    have h2 : 0 < gP k (u h y) := by
      unfold gP; exact mul_pos (pow_pos h0 _) (pow_pos (sub_pos.2 h1) _)
    exact (mul_pos h2 h2).ne'
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

lemma final_arith {ID IG h δ : ℝ} {k : ℕ} (hmul : h * ((k : ℝ) + 2) = 1)
    (hk : 5 < (k : ℝ) * (2 * δ ^ 2)) (hIG : 0 < IG)
    (hm : 2 * ((k : ℝ) + 1) * ID ≤ 5 * h ^ 2 * ((k : ℝ) + 2) ^ 2 * IG) : ID ≤ δ ^ 2 * IG := by
  have hone : h ^ 2 * ((k : ℝ) + 2) ^ 2 = 1 := by rw [← mul_pow, hmul, one_pow]
  have h5 : (5 : ℝ) ≤ 2 * ((k : ℝ) + 1) * δ ^ 2 := by nlinarith [sq_nonneg δ]
  have h6 : 2 * ((k : ℝ) + 1) * ID ≤ 2 * ((k : ℝ) + 1) * (δ ^ 2 * IG) := by
    calc 2 * ((k : ℝ) + 1) * ID ≤ 5 * h ^ 2 * ((k : ℝ) + 2) ^ 2 * IG := hm
      _ = 5 * (h ^ 2 * ((k : ℝ) + 2) ^ 2) * IG := by ring
      _ = 5 * IG := by rw [hone, mul_one]
      _ ≤ 2 * ((k : ℝ) + 1) * δ ^ 2 * IG := mul_le_mul_of_nonneg_right h5 hIG.le
      _ = 2 * ((k : ℝ) + 1) * (δ ^ 2 * IG) := by ring
  exact le_of_mul_le_mul_left h6 (by positivity)

end FamilyAux

open FamilyAux in
theorem exists_admissible_small_deriv {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ExpSum, Admissible g ∧ g.derivSum.corr 0 ≤ δ ^ 2 * g.corr 0 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (5 / (2 * δ ^ 2))
  rw [div_lt_iff₀ (by positivity)] at hk
  obtain ⟨h, hpos, hmul⟩ : ∃ h : ℝ, 0 < h ∧ h * ((k : ℝ) + 2) = 1 :=
    ⟨1 / ((k : ℝ) + 2), by positivity, by field_simp⟩
  have hc0 : (fam h k).corr 0 = ∫ y in Set.Ioi (0 : ℝ), gP k (u h y) * gP k (u h y) := by
    simp only [ExpSum.corr, abs_zero, add_zero, fam_eval]
  have hd0 : (fam h k).derivSum.corr 0
      = ∫ y in Set.Ioi (0 : ℝ), dP h k (u h y) * dP h k (u h y) := by
    simp only [ExpSum.corr, abs_zero, add_zero, fam_deriv_eval]
  refine ⟨fam h k, ⟨fun i => ?_, fun y hy => ?_, ?_⟩, ?_⟩
  · show (1 : ℝ) / 2 < h * ((k + 2 + (i : ℕ) : ℕ) : ℝ)
    push_cast
    nlinarith [mul_nonneg hpos.le (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ ((i : ℕ) : ℝ))]
  · rw [fam_eval]
    have h0 : 0 ≤ u h y := (Real.exp_pos _).le
    have h1 : u h y ≤ 1 := by
      unfold u; rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hpos.le hy]
    unfold gP
    exact mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.2 h1) _)
  · rw [hc0]; exact GG_pos hpos k
  · rw [hd0, hc0]; exact final_arith hmul hk (GG_pos hpos k) (main_ineq hpos k)

end Odlyzko

