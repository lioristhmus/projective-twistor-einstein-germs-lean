module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_bilinear_section
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_p1p1_bilinear_section_v1.diff (a b c d : ℂ) :
    Differentiable ℂ (fun p : ℂ × ℂ => a + b * p.1 + c * p.2 + d * (p.1 * p.2)) :=
  (((differentiable_const a).add (differentiable_fst.const_mul b)).add
    (differentiable_snd.const_mul c)).add ((differentiable_fst.mul differentiable_snd).const_mul d)

theorem S_p1p1_bilinear_section_v1 : T_p1p1_bilinear_section := by
  unfold T_p1p1_bilinear_section
  intro α β γ δ s hs
  have e00 : s false false = fun p => α + β * p.1 + γ * p.2 + δ * (p.1 * p.2) :=
    funext fun p => (hs p).1
  have e10 : s true false = fun p => β + α * p.1 + δ * p.2 + γ * (p.1 * p.2) :=
    funext fun p => (hs p).2.1
  have e01 : s false true = fun p => γ + δ * p.1 + α * p.2 + β * (p.1 * p.2) :=
    funext fun p => (hs p).2.2.1
  have e11 : s true true = fun p => δ + γ * p.1 + β * p.2 + α * (p.1 * p.2) :=
    funext fun p => (hs p).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    cases i <;> cases j
    · rw [e00]
      exact S_p1p1_bilinear_section_v1.diff α β γ δ
    · rw [e01]
      exact S_p1p1_bilinear_section_v1.diff γ δ α β
    · rw [e10]
      exact S_p1p1_bilinear_section_v1.diff β α δ γ
    · rw [e11]
      exact S_p1p1_bilinear_section_v1.diff δ γ β α
  · intro j p hp
    have hinv : p.1 * p.1⁻¹ = 1 := mul_inv_cancel₀ hp
    cases j
    · rw [e00, e10]
      dsimp only
      linear_combination (-(α + γ * p.2)) * hinv
    · rw [e01, e11]
      dsimp only
      linear_combination (-(γ + α * p.2)) * hinv
  · intro i p hp
    have hinv : p.2 * p.2⁻¹ = 1 := mul_inv_cancel₀ hp
    cases i
    · rw [e00, e01]
      dsimp only
      linear_combination (-(α + β * p.1)) * hinv
    · rw [e10, e11]
      dsimp only
      linear_combination (-(β + α * p.1)) * hinv

end ProjectiveTwistorEinsteinGerms.Cards
