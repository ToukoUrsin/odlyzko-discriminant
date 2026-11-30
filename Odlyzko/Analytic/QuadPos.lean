/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Defs

/-!
# Linearity and positivity of the quadratic functional `ExpSum.quad`
-/

namespace Odlyzko

namespace ExpSum

variable (g : ExpSum)

theorem quad_congr {φ ψ : ℝ → ℝ} (h : ∀ i, φ (g.τ i) = ψ (g.τ i)) : g.quad φ = g.quad ψ := by
  unfold quad
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h i, h j]

theorem quad_add (φ ψ : ℝ → ℝ) : g.quad (fun t => φ t + ψ t) = g.quad φ + g.quad ψ := by
  unfold quad
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem quad_sub (φ ψ : ℝ → ℝ) : g.quad (fun t => φ t - ψ t) = g.quad φ - g.quad ψ := by
  unfold quad
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem quad_const_mul (c : ℝ) (φ : ℝ → ℝ) : g.quad (fun t => c * φ t) = c * g.quad φ := by
  unfold quad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem quad_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) :
    g.quad (fun t => ∑ k ∈ s, f k t) = ∑ k ∈ s, g.quad (f k) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [quad]
  · intro a s ha ih
    simp only [Finset.sum_insert ha]
    rw [g.quad_add (f a) (fun t => ∑ k ∈ s, f k t), ih]

theorem quad_hasSum {ι : Type*} (f : ι → ℝ → ℝ) (φ : ℝ → ℝ)
    (h : ∀ i, HasSum (fun k => f k (g.τ i)) (φ (g.τ i))) :
    HasSum (fun k => g.quad (f k)) (g.quad φ) := by
  unfold quad
  refine hasSum_sum fun i _ => hasSum_sum fun j _ => ?_
  exact (((h i).add (h j)).mul_left (g.a i * g.a j)).div_const (g.τ i + g.τ j)

/-- `Q[t ↦ t/(t²+γ²)] = |∑ᵢ aᵢ/(τᵢ - iγ)|² ≥ 0`. -/
theorem quad_lorentz_nonneg (hτ : ∀ i, 0 < g.τ i) (γ : ℝ) :
    0 ≤ g.quad fun t => t / (t ^ 2 + γ ^ 2) := by
  have key : g.quad (fun t => t / (t ^ 2 + γ ^ 2)) =
      (∑ i, g.a i * (g.τ i / (g.τ i ^ 2 + γ ^ 2))) * (∑ i, g.a i * (g.τ i / (g.τ i ^ 2 + γ ^ 2)))
        + (∑ i, g.a i * (γ / (g.τ i ^ 2 + γ ^ 2))) * (∑ i, g.a i * (γ / (g.τ i ^ 2 + γ ^ 2))) := by
    unfold quad
    beta_reduce
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi : g.τ i ^ 2 + γ ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (pow_pos (hτ i) 2) (sq_nonneg γ)).ne'
    have hj : g.τ j ^ 2 + γ ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (pow_pos (hτ j) 2) (sq_nonneg γ)).ne'
    have hij : g.τ i + g.τ j ≠ 0 := (add_pos (hτ i) (hτ j)).ne'
    field_simp
    ring
  rw [key]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- Positivity of `Q` on finite (multiset) sums of Lorentzians. -/
private theorem quad_multiset_lorentz_nonneg (hτ : ∀ i, 0 < g.τ i) (Γ : Multiset ℝ) :
    0 ≤ g.quad fun t => (Γ.map fun γ => t / (t ^ 2 + γ ^ 2)).sum := by
  refine Multiset.induction_on Γ ?_ ?_
  · simp [quad]
  · intro γ Γ ih
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [g.quad_add (fun t => t / (t ^ 2 + γ ^ 2))
      (fun t => (Γ.map fun γ => t / (t ^ 2 + γ ^ 2)).sum)]
    exact add_nonneg (g.quad_lorentz_nonneg hτ γ) ih

/-- `Q` is bounded by the sup norm on the nodes `τᵢ`. -/
private theorem quad_abs_le_exists (hτ : ∀ i, 0 < g.τ i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ → ℝ) (ε : ℝ), (∀ i, |δ (g.τ i)| ≤ ε) → |g.quad δ| ≤ ε * C := by
  refine ⟨∑ i, ∑ j, |g.a i * g.a j| * (2 / (g.τ i + g.τ j)), ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (div_nonneg zero_le_two (add_pos (hτ i) (hτ j)).le)
  · intro δ ε hδ
    unfold quad
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hpos : 0 < g.τ i + g.τ j := add_pos (hτ i) (hτ j)
    have h1 : |δ (g.τ i) + δ (g.τ j)| ≤ 2 * ε :=
      (abs_add_le _ _).trans (by linarith [hδ i, hδ j])
    rw [abs_div, abs_mul, abs_of_pos hpos]
    calc |g.a i * g.a j| * |δ (g.τ i) + δ (g.τ j)| / (g.τ i + g.τ j)
        ≤ |g.a i * g.a j| * (2 * ε) / (g.τ i + g.τ j) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) hpos.le
      _ = ε * (|g.a i * g.a j| * (2 / (g.τ i + g.τ j))) := by ring

theorem quad_nonneg_of_zero_approx (hτ : ∀ i, 0 < g.τ i) (φ : ℝ → ℝ)
    (h : ∀ T ε : ℝ, 0 < T → 0 < ε → ∃ Γ : Multiset ℝ, ∀ t : ℝ, 0 < t → t ≤ T →
      |φ t - (Γ.map fun γ => t / (t ^ 2 + γ ^ 2)).sum| ≤ ε) :
    0 ≤ g.quad φ := by
  obtain ⟨C, hC0, hC⟩ := g.quad_abs_le_exists hτ
  have hT0 : 0 ≤ ∑ i, g.τ i := Finset.sum_nonneg fun i _ => (hτ i).le
  by_contra hq
  have hq' : g.quad φ < 0 := not_le.mp hq
  have hC1 : 0 < C + 1 := by linarith
  have hε : 0 < -g.quad φ / 2 / (C + 1) := div_pos (by linarith) hC1
  obtain ⟨Γ, hΓ⟩ := h (1 + ∑ i, g.τ i) (-g.quad φ / 2 / (C + 1)) (by linarith) hε
  have hψ := g.quad_multiset_lorentz_nonneg hτ Γ
  have hdiff := hC (fun t => φ t - (Γ.map fun γ => t / (t ^ 2 + γ ^ 2)).sum)
    (-g.quad φ / 2 / (C + 1)) (fun i => by
      have hi : g.τ i ≤ ∑ j, g.τ j :=
        Finset.single_le_sum (fun j _ => (hτ j).le) (Finset.mem_univ i)
      exact hΓ (g.τ i) (hτ i) (by linarith))
  rw [g.quad_sub φ (fun t => (Γ.map fun γ => t / (t ^ 2 + γ ^ 2)).sum)] at hdiff
  have hle : -g.quad φ / 2 / (C + 1) * C ≤ -g.quad φ / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC1]
    nlinarith
  have hlow := (abs_le.mp hdiff).1
  linarith

end ExpSum

end Odlyzko
