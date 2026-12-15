module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

/-- The ordinary metric as a rational function of the value and first
derivative of the actual line at 0, infinity and 1.  The formula is valid
in any three suitable charts. Neither a choice of normal frame across
parameters nor division by the label of the germ is required. -/
def T_7_1_three_ruling_metric_formula_v1 : Prop :=
  ∀ {ι : Type} (W : OrdinaryTuple ι),
    IsOrdinaryUnlabeled W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ →
    ∃ g : MetricField, IsOrdinaryPhysicalScale W.O W.φ W.ℓ W.lam W.aK W.τ g ∧
      let F := fun (a : Bool) (z : ℂ) (i : ι) (x : MPt) => atlasCoord W.φ (W.ℓ x a z) i
      let V := fun (a : Bool) (z : ℂ) (i : ι) (x : MPt) => curveVel W.φ (W.ℓ x) a z i
      let c := fun a z i x => W.τ i (F a z i x) (V a z i x)
      let A := fun a z i (x : MPt) =>
        let L := fderiv ℂ (F a z i) x
        let e := fun j : Index => Pi.single j (1 : ℂ)
        Matrix.of (fun j k : Index =>
          (W.aK i (F a z i x) * (c a z i x ^ 2)⁻¹) *
            (Matrix.of ![(if a then (1 : ℂ) else -1) • V a z i x, L (e j), L (e k)]).det)
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ i j k,
        AtlasInChart W.O (W.ℓ x false 0) i →
        AtlasInChart W.O (W.ℓ x true 0) j →
        AtlasInChart W.O (W.ℓ x false 1) k →
        DifferentiableAt ℂ (F false 0 i) x →
        DifferentiableAt ℂ (F true 0 j) x →
        DifferentiableAt ℂ (F false 1 k) x →
        let A₀ := A false 0 i x
        let A₂ := A true 0 j x
        let A₁ := A false 1 k x
        c false 0 i x ≠ 0 ∧ c true 0 j x ≠ 0 ∧ c false 1 k x ≠ 0 ∧
        (A₀ + A₂).det ≠ 0 ∧
        g x = (A₀ - A₂) * (A₀ + A₂)⁻¹ * (A₁ - A₀ - A₂)

end ProjectiveTwistorEinsteinGerms.Cards
end
