module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_fundamental_determinant
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

public section
namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_3_fundamental_determinant_v1 : T_5_3_fundamental_determinant := by
  intro A inst alg
  have conserved : ∀ (D : Set ℂ) (κ : ℂ → A) (F : ℂ → Matrix (Fin 2) (Fin 2) A),
      IsPreconnected D → IsOpticalFundamentalOn D κ F → ∀ t ∈ D, (F t).det = 1 := by
    intro D κ F hconn ⟨hd, hzero, hinit, heq⟩ t ht
    have stationary (s : ℂ) (hs : s ∈ D) : HasDerivAt (fun r => (F r).det) 0 s := by
      obtain ⟨hv₀, ha₀⟩ := heq s hs 0
      obtain ⟨hv₁, ha₁⟩ := heq s hs 1
      have h := (hv₀.fun_mul ha₁).fun_sub (hv₁.fun_mul ha₀)
      simp only [Matrix.det_fin_two]
      convert h using 1
      ring
    have h := hd.is_const_of_deriv_eq_zero hconn
      (fun s hs => (stationary s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (stationary s hs).deriv) ht hzero
    simpa [hinit] using h
  refine ⟨conserved, ?_⟩
  intro Z D κ c τ F z hconn hfund ht
  have hdet := conserved (D z) (κ z) (fun t => F t z) hconn hfund (τ z) ht
  rw [opticalHitMatrix, Matrix.det_mul, hdet, mul_one]
  simp [Matrix.det_fin_two]

end ProjectiveTwistorEinsteinGerms.Cards
