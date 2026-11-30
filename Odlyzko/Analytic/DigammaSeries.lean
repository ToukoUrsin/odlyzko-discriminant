/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# The series ψ(a+t) - ψ(a) = ∑ₖ (1/(a+k) - 1/(a+k+t))

Route: the real digamma function x ↦ Re ψ(x) is the derivative of log ∘ Γ, hence monotone on
(0,∞) by log-convexity of Γ (Bohr–Mollerup); together with the recurrence
ψ(x+n) = ψ(x) + ∑_{k<n} 1/(x+k) this gives 0 ≤ ψ(x+t) - ψ(x) ≤ m/x for t ≤ m ∈ ℕ, so the
telescoped remainder ψ(a+t+N) - ψ(a+N) tends to 0.
-/

namespace Odlyzko

open Filter Topology

/-- The real digamma function x ↦ Re ψ(x). -/
private noncomputable def dg (x : ℝ) : ℝ := (Complex.digamma ((x : ℝ) : ℂ)).re

private lemma ofReal_ne_neg_nat {x : ℝ} (hx : 0 < x) (m : ℕ) : (x : ℂ) ≠ -(m : ℂ) := by
  intro h
  have h' := congrArg Complex.re h
  simp at h'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

private lemma ne_neg_nat {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -(m : ℝ) := by
  intro h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

private lemma dg_eq_deriv {x : ℝ} (hx : 0 < x) :
    dg x = deriv (Real.log ∘ Real.Gamma) x := by
  have hc : HasDerivAt Complex.Gamma (deriv Complex.Gamma (x : ℂ)) (x : ℂ) :=
    (Complex.differentiableAt_Gamma _ (ofReal_ne_neg_nat hx)).hasDerivAt
  have hr : HasDerivAt Real.Gamma (deriv Real.Gamma x) x :=
    (Real.differentiableAt_Gamma (ne_neg_nat hx)).hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ => Complex.Gamma (y : ℂ)) (deriv Complex.Gamma (x : ℂ)) x :=
    hc.comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => ((Real.Gamma y : ℝ) : ℂ))
      ((deriv Real.Gamma x : ℝ) : ℂ) x := hr.ofReal_comp
  have h3 : (fun y : ℝ => Complex.Gamma (y : ℂ)) = (fun y : ℝ => ((Real.Gamma y : ℝ) : ℂ)) :=
    funext Complex.Gamma_ofReal
  rw [h3] at h1
  have hd : deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := h1.unique h2
  have hpos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have h4 : deriv (Real.log ∘ Real.Gamma) x = deriv Real.Gamma x / Real.Gamma x :=
    deriv.log (Real.differentiableAt_Gamma (ne_neg_nat hx)) hpos.ne'
  rw [h4, dg, Complex.digamma_def, logDeriv_apply, hd, Complex.Gamma_ofReal,
    ← Complex.ofReal_div, Complex.ofReal_re]

private lemma dg_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : dg x ≤ dg y := by
  rw [dg_eq_deriv hx, dg_eq_deriv (hx.trans_le hxy)]
  have hder : ∀ z ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (Real.log ∘ Real.Gamma) z := by
    intro z hz
    have hz' : (0 : ℝ) < z := hz
    exact (Real.differentiableAt_Gamma (ne_neg_nat hz')).log (Real.Gamma_pos_of_pos hz').ne'
  exact Real.convexOn_log_Gamma.monotoneOn_deriv hder (Set.mem_Ioi.mpr hx)
    (Set.mem_Ioi.mpr (hx.trans_le hxy)) hxy

private lemma dg_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    dg (x + n) = dg x + ∑ k ∈ Finset.range n, 1 / (x + k) := by
  have h := Complex.digamma_apply_add_nat (ofReal_ne_neg_nat hx) n
  have h' : (((x + n : ℝ)) : ℂ) = (x : ℂ) + (n : ℂ) := by push_cast; ring
  rw [dg, dg, h', h, Complex.add_re, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ((x : ℂ) + (k : ℂ)) = ((x + k : ℝ) : ℂ) := by push_cast; ring
  rw [hk, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]

theorem hasSum_digamma_sub {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    HasSum (fun k : ℕ => 1 / (a + k) - 1 / (a + k + t))
      ((Complex.digamma ((a + t : ℝ) : ℂ)).re - (Complex.digamma ((a : ℝ) : ℂ)).re) := by
  change HasSum (fun k : ℕ => 1 / (a + k) - 1 / (a + k + t)) (dg (a + t) - dg a)
  have hnn : ∀ k : ℕ, 0 ≤ 1 / (a + k) - 1 / (a + k + t) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : 0 < a + k := by linarith
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le h1 (by linarith)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  obtain ⟨m, hm⟩ := exists_nat_ge t
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / (a + k) - 1 / (a + k + t))
      = (dg (a + t) - dg a) - (dg (a + t + N) - dg (a + N)) := by
    intro N
    have h1 := dg_add_nat ha N
    have h2 := dg_add_nat (x := a + t) (by linarith) N
    have h3 : ∑ k ∈ Finset.range N, 1 / (a + k + t) = ∑ k ∈ Finset.range N, 1 / (a + t + k) :=
      Finset.sum_congr rfl fun k _ => by rw [add_right_comm]
    rw [Finset.sum_sub_distrib, h3]
    linarith
  have hlow : ∀ N : ℕ, 0 ≤ dg (a + t + N) - dg (a + N) := by
    intro N
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have := dg_mono (x := a + N) (y := a + t + N) (by linarith) (by linarith)
    linarith
  have hupp : ∀ N : ℕ, dg (a + t + N) - dg (a + N) ≤ m / (a + N) := by
    intro N
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have haN : 0 < a + N := by linarith
    have h1 := dg_mono (x := a + t + N) (y := a + N + m) (by linarith) (by linarith)
    have h2 := dg_add_nat haN m
    have h3 : ∑ k ∈ Finset.range m, 1 / (a + N + k) ≤ ∑ _k ∈ Finset.range m, 1 / (a + N) :=
      Finset.sum_le_sum fun k _ => one_div_le_one_div_of_le haN
        (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div] at h3
    linarith
  have hlim : Tendsto (fun N : ℕ => dg (a + t + N) - dg (a + N)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hlow hupp
    have h1 : Tendsto (fun N : ℕ => a + (N : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun N => by linarith) tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds (x := (m : ℝ))).div_atTop h1
  have hfin := (tendsto_const_nhds (x := dg (a + t) - dg a) (f := (atTop : Filter ℕ))).sub hlim
  rw [sub_zero] at hfin
  exact hfin.congr fun N => (hpart N).symm

end Odlyzko
