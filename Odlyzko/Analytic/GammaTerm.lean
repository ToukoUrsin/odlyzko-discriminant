/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Defs
import Odlyzko.Analytic.CorrBasic
import Odlyzko.Analytic.CorrLaplace
import Odlyzko.Analytic.CorrLip
import Odlyzko.Analytic.QuadPos
import Odlyzko.Analytic.DigammaSeries

/-!
# The quadratic functional applied to the digamma function
-/

namespace Odlyzko

open MeasureTheory

namespace ExpSum

variable (g : ExpSum)

private lemma integrableOn_exp_neg_mul' {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => Real.exp (-(c * x))) (Set.Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0
  simpa only [neg_mul] using h

private lemma integral_exp_neg_mul' {c : ℝ} (hc : 0 < c) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(c * x)) = 1 / c := by
  have h := integral_exp_mul_Ioi (a := -c) (by linarith) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at h
  rw [h, neg_div_neg_eq]

private lemma mul_exp_neg_le {c : ℝ} (x : ℝ) (hc : 0 < c) :
    x * Real.exp (-(c * x)) ≤ 2 / c * Real.exp (-(c / 2 * x)) := by
  have hy : c / 2 * x + 1 ≤ Real.exp (c / 2 * x) := Real.add_one_le_exp _
  have hPN : Real.exp (c / 2 * x) * Real.exp (-(c / 2 * x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE : Real.exp (-(c * x)) = Real.exp (-(c / 2 * x)) * Real.exp (-(c / 2 * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hN : 0 < Real.exp (-(c / 2 * x)) := Real.exp_pos _
  rw [hE]
  generalize Real.exp (-(c / 2 * x)) = N at hPN hN ⊢
  have h1 : c / 2 * x * N ≤ 1 := by
    calc c / 2 * x * N ≤ Real.exp (c / 2 * x) * N :=
          mul_le_mul_of_nonneg_right (by linarith) hN.le
      _ = 1 := hPN
  have hc' : c ≠ 0 := hc.ne'
  have h2 : 2 / c * (c / 2) = 1 := by field_simp
  calc x * (N * N) = (2 / c * (c / 2)) * (x * (N * N)) := by rw [h2, one_mul]
    _ = 2 / c * ((c / 2 * x * N) * N) := by ring
    _ ≤ 2 / c * (1 * N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hN.le) (by positivity)
    _ = 2 / c * N := by rw [one_mul]

private lemma le_one_sub_exp_mul {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    0 < 1 - Real.exp (-(x / b)) ∧ x ≤ (1 - Real.exp (-(x / b))) * (b + x) := by
  have hu : 0 < x / b := div_pos hx hb
  have h1 : x / b + 1 ≤ Real.exp (x / b) := Real.add_one_le_exp _
  have hPN : Real.exp (x / b) * Real.exp (-(x / b)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlt : Real.exp (-(x / b)) < 1 := by
    have := Real.exp_lt_exp.mpr (show -(x / b) < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hN : 0 < Real.exp (-(x / b)) := Real.exp_pos _
  generalize Real.exp (-(x / b)) = N at hPN hN hlt ⊢
  have h2 : (x / b + 1) * N ≤ 1 := by
    calc (x / b + 1) * N ≤ Real.exp (x / b) * N := mul_le_mul_of_nonneg_right h1 hN.le
      _ = 1 := hPN
  have hb' : b ≠ 0 := hb.ne'
  have h3 : b * (x / b + 1) = x + b := by field_simp
  have h4 : (x + b) * N ≤ b := by
    calc (x + b) * N = b * ((x / b + 1) * N) := by rw [← h3]; ring
      _ ≤ b * 1 := mul_le_mul_of_nonneg_left h2 hb.le
      _ = b := mul_one b
  refine ⟨by linarith, ?_⟩
  have h5 : (1 - N) * (b + x) = (b + x) - (x + b) * N := by ring
  rw [h5]; linarith

theorem integrableOn_gammaKernel (adm : Admissible g) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x => (g.corr 0 - g.corr x) * Real.exp (-(a / b * x))
      / (1 - Real.exp (-(x / b)))) (Set.Ioi 0) := by
  have hτ : ∀ i, 0 < g.τ i := fun i => lt_trans (by norm_num) (adm.half_lt i)
  have hc : 0 < a / b := div_pos ha hb
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.sqrt (g.derivSum.corr 0 * g.corr 0) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ Real.sqrt_nonneg _
  have hLip : ∀ x : ℝ, 0 < x → g.corr 0 - g.corr x ≤ x * L := by
    intro x hx
    have := g.corr_zero_sub_corr_le hτ x
    rwa [abs_of_pos hx, ← hL] at this
  have hcm : Measurable g.corrSum := g.continuous_corrSum.measurable
  have hfun : (fun x => (g.corr 0 - g.corr x) * Real.exp (-(a / b * x))
        / (1 - Real.exp (-(x / b))))
      = (fun x => (g.corrSum 0 - g.corrSum x) * Real.exp (-(a / b * x))
        / (1 - Real.exp (-(x / b)))) := by
    funext x; rw [g.corr_eq_corrSum hτ, g.corr_eq_corrSum hτ]
  have hmeas : Measurable (fun x : ℝ => (g.corr 0 - g.corr x) * Real.exp (-(a / b * x))
        / (1 - Real.exp (-(x / b)))) := by
    rw [hfun]; fun_prop
  have hG : IntegrableOn (fun x : ℝ => L * (b * Real.exp (-(a / b * x))
      + 2 / (a / b) * Real.exp (-(a / b / 2 * x)))) (Set.Ioi 0) :=
    Integrable.const_mul (Integrable.add
      (Integrable.const_mul (integrableOn_exp_neg_mul' hc) b)
      (Integrable.const_mul (integrableOn_exp_neg_mul' (half_pos hc)) (2 / (a / b)))) L
  refine Integrable.mono' hG hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  have hx0 : (0 : ℝ) < x := hx
  obtain ⟨hW, hWx⟩ := le_one_sub_exp_mul hb hx0
  have hD0 : 0 ≤ g.corr 0 - g.corr x := sub_nonneg.mpr (g.corr_le_corr_zero hτ x)
  have hD1 : g.corr 0 - g.corr x ≤ x * L := hLip x hx0
  have hE : 0 < Real.exp (-(a / b * x)) := Real.exp_pos _
  have hxE := mul_exp_neg_le (c := a / b) x hc
  show ‖(g.corr 0 - g.corr x) * Real.exp (-(a / b * x)) / (1 - Real.exp (-(x / b)))‖
    ≤ L * (b * Real.exp (-(a / b * x)) + 2 / (a / b) * Real.exp (-(a / b / 2 * x)))
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hD0 hE.le) hW.le), div_le_iff₀ hW]
  calc (g.corr 0 - g.corr x) * Real.exp (-(a / b * x))
      ≤ (x * L) * Real.exp (-(a / b * x)) := mul_le_mul_of_nonneg_right hD1 hE.le
    _ ≤ ((1 - Real.exp (-(x / b))) * (b + x) * L) * Real.exp (-(a / b * x)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWx hL0) hE.le
    _ = L * (b * Real.exp (-(a / b * x)) + x * Real.exp (-(a / b * x)))
          * (1 - Real.exp (-(x / b))) := by ring
    _ ≤ L * (b * Real.exp (-(a / b * x)) + 2 / (a / b) * Real.exp (-(a / b / 2 * x)))
          * (1 - Real.exp (-(x / b))) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hL0) hW.le
        linarith

/-- The k-th term of the digamma series under Q, as a Laplace-type integral. -/
private lemma quad_term (hτ : ∀ i, 0 < g.τ i) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    IntegrableOn (fun x => (g.corr 0 - g.corr x) * Real.exp (-(a / b * x))
        * Real.exp (-(x / b)) ^ k) (Set.Ioi 0) ∧
    g.quad (fun t => 1 / (a + k) - 1 / (a + k + b * t)) =
      2 / b * ∫ x in Set.Ioi (0 : ℝ), (g.corr 0 - g.corr x) * Real.exp (-(a / b * x))
        * Real.exp (-(x / b)) ^ k := by
  have hak : 0 < a + (k : ℝ) := by positivity
  have hb' : b ≠ 0 := hb.ne'
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (a + k) / b := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ div_pos hak hb
  have hcτ : ∀ i, 0 < c + g.τ i := fun i => add_pos hc0 (hτ i)
  have hcb : b * c = a + k := by rw [hc]; field_simp
  have hF : (fun x => (g.corr 0 - g.corr x) * Real.exp (-(a / b * x)) * Real.exp (-(x / b)) ^ k)
      = fun x => g.corrSum 0 * Real.exp (-(c * x)) - Real.exp (-(c * x)) * g.corrSum x := by
    funext x
    have hexp : Real.exp (-(a / b * x)) * Real.exp (-(x / b)) ^ k = Real.exp (-(c * x)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, hc]; congr 1; ring
    rw [g.corr_eq_corrSum hτ, g.corr_eq_corrSum hτ, mul_assoc, hexp]; ring
  have hI1 : IntegrableOn (fun x => g.corrSum 0 * Real.exp (-(c * x))) (Set.Ioi 0) :=
    Integrable.const_mul (integrableOn_exp_neg_mul' hc0) _
  have hI2 : IntegrableOn (fun x => Real.exp (-(c * x)) * g.corrSum x) (Set.Ioi 0) :=
    g.integrableOn_exp_mul_corrSum c hcτ
  have hint : ∫ x in Set.Ioi (0 : ℝ),
        (g.corrSum 0 * Real.exp (-(c * x)) - Real.exp (-(c * x)) * g.corrSum x)
      = g.corrSum 0 * (1 / c) - ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(c * x)) * g.corrSum x := by
    rw [integral_sub hI1 hI2, integral_const_mul, integral_exp_neg_mul' hc0]
  refine ⟨?_, ?_⟩
  · rw [hF]; exact Integrable.sub hI1 hI2
  · rw [hF, hint]
    have hq : g.quad (fun t => 1 / (a + k) - 1 / (a + k + b * t))
        = g.quad (fun t => 1 / (a + k) - 1 / b * (1 / (c + t))) := by
      refine g.quad_congr fun i => ?_
      have h2 : a + k + b * g.τ i = b * (c + g.τ i) := by rw [← hcb]; ring
      have h3 : 1 / (b * (c + g.τ i)) = 1 / b * (1 / (c + g.τ i)) := by
        rw [one_div, one_div, one_div, mul_inv]
      rw [h2, h3]
    have e1 : g.quad (fun t => 1 / (a + k) - 1 / b * (1 / (c + t)))
        = g.quad (fun _ => 1 / (a + (k : ℝ))) - g.quad (fun t => 1 / b * (1 / (c + t))) :=
      g.quad_sub (fun _ => 1 / (a + (k : ℝ))) (fun t => 1 / b * (1 / (c + t)))
    have e2 : g.quad (fun _ => 1 / (a + (k : ℝ))) = 2 * (1 / (a + k)) * g.corrSum 0 :=
      g.quad_const _
    have e3 : g.quad (fun t => 1 / b * (1 / (c + t))) = 1 / b * g.quad (fun t => 1 / (c + t)) :=
      g.quad_const_mul (1 / b) (fun t => 1 / (c + t))
    have e4 := g.quad_inv_add hτ c hcτ
    rw [hq, e1, e2, e3, e4, ← hcb]
    ring

/-- `Q[ψ(a+b·)] = 2 corr(0) ψ(a) + (2/b) ∫₀^∞ (corr 0 - corr x) e^{-(a/b)x}/(1-e^{-x/b}) dx`. -/
theorem quad_digamma (adm : Admissible g) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    g.quad (fun t => (Complex.digamma ((a + b * t : ℝ) : ℂ)).re) =
      2 * g.corr 0 * (Complex.digamma ((a : ℝ) : ℂ)).re
        + 2 / b * ∫ x in Set.Ioi (0 : ℝ), (g.corr 0 - g.corr x) * Real.exp (-(a / b * x))
            / (1 - Real.exp (-(x / b))) := by
  have hτ : ∀ i, 0 < g.τ i := fun i => lt_trans (by norm_num) (adm.half_lt i)
  have hb' : b ≠ 0 := hb.ne'
  have hcorr0 : g.corr 0 = g.corrSum 0 := g.corr_eq_corrSum hτ 0
  -- the digamma series under Q
  have hS : HasSum (fun k : ℕ => g.quad (fun t => 1 / (a + k) - 1 / (a + k + b * t)))
      (g.quad (fun t => (Complex.digamma ((a + b * t : ℝ) : ℂ)).re
        - (Complex.digamma ((a : ℝ) : ℂ)).re)) := by
    refine g.quad_hasSum (fun (k : ℕ) t => 1 / (a + k) - 1 / (a + k + b * t))
      (fun t => (Complex.digamma ((a + b * t : ℝ) : ℂ)).re
        - (Complex.digamma ((a : ℝ) : ℂ)).re) fun i => ?_
    exact hasSum_digamma_sub ha (mul_nonneg hb.le (hτ i).le)
  have hQ : g.quad (fun t => (Complex.digamma ((a + b * t : ℝ) : ℂ)).re
        - (Complex.digamma ((a : ℝ) : ℂ)).re)
      = g.quad (fun t => (Complex.digamma ((a + b * t : ℝ) : ℂ)).re)
        - 2 * (Complex.digamma ((a : ℝ) : ℂ)).re * g.corrSum 0 := by
    have e1 : g.quad (fun t => (Complex.digamma ((a + b * t : ℝ) : ℂ)).re
          - (Complex.digamma ((a : ℝ) : ℂ)).re)
        = g.quad (fun t => (Complex.digamma ((a + b * t : ℝ) : ℂ)).re)
          - g.quad (fun _ => (Complex.digamma ((a : ℝ) : ℂ)).re) :=
      g.quad_sub (fun t => (Complex.digamma ((a + b * t : ℝ) : ℂ)).re)
        (fun _ => (Complex.digamma ((a : ℝ) : ℂ)).re)
    have e2 : g.quad (fun _ => (Complex.digamma ((a : ℝ) : ℂ)).re)
        = 2 * (Complex.digamma ((a : ℝ) : ℂ)).re * g.corrSum 0 := g.quad_const _
    rw [e1, e2]
  have hterm := fun k : ℕ => g.quad_term hτ ha hb k
  have hFnn : ∀ k : ℕ, ∀ x : ℝ,
      0 ≤ (g.corr 0 - g.corr x) * Real.exp (-(a / b * x)) * Real.exp (-(x / b)) ^ k := by
    intro k x
    have := sub_nonneg.mpr (g.corr_le_corr_zero hτ x)
    exact mul_nonneg (mul_nonneg this (Real.exp_pos _).le) (pow_nonneg (Real.exp_pos _).le _)
  -- exchange of sum and integral
  have hsum_int : HasSum (fun k : ℕ => ∫ x in Set.Ioi (0 : ℝ),
        (g.corr 0 - g.corr x) * Real.exp (-(a / b * x)) * Real.exp (-(x / b)) ^ k)
      (∫ x in Set.Ioi (0 : ℝ), ∑' k : ℕ,
        (g.corr 0 - g.corr x) * Real.exp (-(a / b * x)) * Real.exp (-(x / b)) ^ k) := by
    refine hasSum_integral_of_summable_integral_norm
      (F := fun (k : ℕ) (x : ℝ) =>
        (g.corr 0 - g.corr x) * Real.exp (-(a / b * x)) * Real.exp (-(x / b)) ^ k)
      (fun k => (hterm k).1) ?_
    have hs : Summable (fun k : ℕ =>
        b / 2 * g.quad (fun t => 1 / (a + k) - 1 / (a + k + b * t))) := hS.summable.mul_left _
    refine hs.congr fun k => ?_
    have hn : ∫ x in Set.Ioi (0 : ℝ),
          ‖(g.corr 0 - g.corr x) * Real.exp (-(a / b * x)) * Real.exp (-(x / b)) ^ k‖
        = ∫ x in Set.Ioi (0 : ℝ),
          (g.corr 0 - g.corr x) * Real.exp (-(a / b * x)) * Real.exp (-(x / b)) ^ k :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => Real.norm_of_nonneg (hFnn k x)
    have h2 : b / 2 * (2 / b) = 1 := by field_simp
    show b / 2 * g.quad (fun t => 1 / (a + k) - 1 / (a + k + b * t))
        = ∫ x in Set.Ioi (0 : ℝ),
          ‖(g.corr 0 - g.corr x) * Real.exp (-(a / b * x)) * Real.exp (-(x / b)) ^ k‖
    rw [hn, (hterm k).2, ← mul_assoc, h2, one_mul]
  have htsum : ∫ x in Set.Ioi (0 : ℝ), ∑' k : ℕ,
        (g.corr 0 - g.corr x) * Real.exp (-(a / b * x)) * Real.exp (-(x / b)) ^ k
      = ∫ x in Set.Ioi (0 : ℝ), (g.corr 0 - g.corr x) * Real.exp (-(a / b * x))
            / (1 - Real.exp (-(x / b))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) < x := hx
    have hr : Real.exp (-(x / b)) < 1 := by
      have := Real.exp_lt_exp.mpr (show -(x / b) < 0 by linarith [div_pos hx0 hb])
      rwa [Real.exp_zero] at this
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr]
    exact (div_eq_mul_inv _ _).symm
  have hfe : (fun k : ℕ => g.quad (fun t => 1 / (a + k) - 1 / (a + k + b * t)))
      = fun k : ℕ => 2 / b * ∫ x in Set.Ioi (0 : ℝ),
        (g.corr 0 - g.corr x) * Real.exp (-(a / b * x)) * Real.exp (-(x / b)) ^ k :=
    funext fun k => (hterm k).2
  have hS2 : HasSum (fun k : ℕ => g.quad (fun t => 1 / (a + k) - 1 / (a + k + b * t)))
      (2 / b * ∫ x in Set.Ioi (0 : ℝ), (g.corr 0 - g.corr x) * Real.exp (-(a / b * x))
            / (1 - Real.exp (-(x / b)))) := by
    rw [hfe, ← htsum]
    exact hsum_int.mul_left _
  have hfin := hS.unique hS2
  rw [hQ, ← hcorr0] at hfin
  linarith

end ExpSum

end Odlyzko
