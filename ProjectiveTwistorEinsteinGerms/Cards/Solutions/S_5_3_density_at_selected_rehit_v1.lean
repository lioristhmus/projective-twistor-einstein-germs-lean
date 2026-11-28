module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_density_at_selected_rehit
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

theorem S_5_3_density_at_selected_rehit_v1.main {X : Type}
    (E₄ : X → X) (σ : X → ℂ) (ηi ηj : ℂ → X)
    (ci fi fj : ℂ → ℂ) (t₀ a mi mj : ℂ)
    (physical : ηj =ᶠ[𝓝 (0 : ℂ)] fun t => ηi (t₀ + a*t))
    (fj0 : fj 0 = 0) (mjUnit : mj ≠ 0)
    (densityUnit : σ (E₄ (ηi t₀)) ≠ 0)
    (fiLeft : fi ∘ ci =ᶠ[𝓝 t₀] id)
    (ciD : HasDerivAt ci (mi * (σ (E₄ (ηi t₀)))^2) t₀)
    (fjD : HasDerivAt fj (mj * (σ (E₄ (ηi t₀)))^2)⁻¹ 0)
    (src : DifferentiableAt ℂ (σ ∘ E₄ ∘ ηi ∘ fi) (ci t₀)) :
    let r := fun u => ci (t₀ + a * fj u)
    let c := (mi / mj) * a
    let xi := E₄ ∘ ηi ∘ fi
    let xj := E₄ ∘ ηj ∘ fj
    r 0 = ci t₀ ∧ HasDerivAt r c 0 ∧ xi ∘ r =ᶠ[𝓝 (0 : ℂ)] xj ∧
      opticalCauchyJet (σ ∘ xj) 0 =
        (!![1, 0; 0, c] : Matrix (Fin 2) (Fin 2) ℂ).mulVec (opticalCauchyJet (σ ∘ xi) (ci t₀)) := by
  intro r c xi xj
  let h := fun u => t₀ + a * fj u
  let d₀ := σ (E₄ (ηi t₀))
  have h₀ : h 0 = t₀ := by simp only [h,fj0,mul_zero,add_zero]
  have hD : HasDerivAt h (a * (mj * d₀^2)⁻¹) 0 := (fjD.const_mul a).const_add t₀
  have pD : HasDerivAt ci (mi * d₀^2) (h 0) := h₀.symm ▸ ciD
  have rD : HasDerivAt r c 0 := (pD.comp 0 hD).congr_deriv (by
    change (mi * d₀^2) * (a * (mj * d₀^2)⁻¹) = (mi / mj) * a
    change d₀ ≠ 0 at densityUnit
    field_simp [mjUnit,densityUnit])
  have r₀ : r 0 = ci t₀ := congrArg ci h₀
  have ht : Tendsto h (𝓝 0) (𝓝 t₀) := h₀ ▸ hD.continuousAt.tendsto
  have jt : Tendsto fj (𝓝 0) (𝓝 0) := by
    simpa only [fj0] using fjD.continuousAt.tendsto
  have eqPath : xi ∘ r =ᶠ[𝓝 (0 : ℂ)] xj := by
    filter_upwards [ht.eventually fiLeft,jt.eventually physical] with u hu hp
    change (fi ∘ ci) (h u) = h u at hu
    change E₄ (ηi (fi (ci (h u)))) = E₄ (ηj (fj u))
    rw [show fi (ci (h u)) = h u from hu,hp]
  have eqDensity : (σ ∘ xi) ∘ r =ᶠ[𝓝 (0 : ℂ)] σ ∘ xj :=
    eqPath.mono fun _ h => congrArg σ h
  have src' : DifferentiableAt ℂ (σ ∘ xi) (r 0) := r₀.symm ▸ src
  have dst := (src'.hasDerivAt.comp 0 rD).congr_of_eventuallyEq eqDensity.symm
  refine ⟨r₀,rD,eqPath,?_⟩
  funext q
  fin_cases q
  · simpa [opticalCauchyJet,r₀,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      using eqDensity.self_of_nhds.symm
  · simpa [opticalCauchyJet,r₀,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm] using dst.deriv

theorem S_5_3_density_at_selected_rehit_v1 : T_5_3_density_at_selected_rehit :=
  @S_5_3_density_at_selected_rehit_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
