module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- (Universe `Type`, i.e. level 0, version of the card `T_6_3_to6_exists_preimage_near`.) Statement of `to6_exists_preimage_near`. -/
def T_6_3_to6_exists_preimage_near_type0 : Prop :=
  ∀ {Λ : Type}, ∀ {E : Type}, ∀ {F : Type}, ∀ [NormedAddCommGroup Λ], ∀ [NormedSpace ℂ Λ], ∀ [FiniteDimensional ℂ Λ], ∀ [NormedAddCommGroup E], ∀ [NormedSpace ℂ E], ∀ [FiniteDimensional ℂ E], ∀ [NormedAddCommGroup F], ∀ [NormedSpace ℂ F], ∀ [FiniteDimensional ℂ F], ∀ {f : Λ × E → F}, ∀ {l₀ : Λ}, ∀ {e₀ : E}, (AnalyticAt ℂ f (l₀, e₀)) → (Function.Bijective (fderiv ℂ (fun e => f (l₀, e)) e₀)) → ∀ {V : Set E}, (V ∈ 𝓝 e₀) → ∀ᶠ p : Λ × F in 𝓝 (l₀, f (l₀, e₀)), ∃ e ∈ V, f (p.1, e) = p.2

end ProjectiveTwistorEinsteinGerms.Cards
