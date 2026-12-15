module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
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

/-- Local entries of a family of complete ordinary lines. The three probes for
the metric only require line coordinates, the root density and the form.
Joint incidence is required near every marked direction. No metric, scale,
spin frame on the moduli, or presentation by a quotient is supplied. -/
def IsOrdinaryLineFamilyV4 {k : ℕ} {ι : Type}
    (Ω : Set (GenerationParam k)) (W : GenerationParam k → OrdinaryTuple ι) : Prop :=
  IsOpen Ω ∧
  (∀ p ∈ Ω, let Z := W p
    IsOrdinaryUnlabeled Z.U Z.O Z.φ Z.ℓ Z.lam Z.aK Z.τ Z.β Z.κ) ∧
  ∀ p ∈ Ω, ∀ (a : Bool) (z : ℂ),
    ∃ i : ι,
      let f := fun y : (GenerationParam k × MPt) × ℂ =>
        let X := W y.1.1
        atlasCoord X.φ (X.ℓ y.1.2 a y.2) i
      let u := ((p,(0 : MPt)),z)
      (∀ᶠ y in 𝓝 u, AtlasInChart (W y.1.1).O ((W y.1.1).ℓ y.1.2 a y.2) i) ∧
      AnalyticAt ℂ f u ∧
      AnalyticAt ℂ (fun y => (W y.1.1).aK i (f y)) u ∧
      AnalyticAt ℂ (fun y => (W y.1.1).τ i (f y)) u

/-- A family of independently supplied representatives, including the
cocycle, the actual degree-one bundle, the form and the root calibration.
Coordinate and overlap sets are open in the total space. -/
def IsOrdinaryRepresentativeFamilyV4 {k : ℕ} {ι : Type}
    (Ω : Set (GenerationParam k)) (W : GenerationParam k → OrdinaryTuple ι) : Prop :=
  IsOrdinaryLineFamilyV4 Ω W ∧
  (∀ i, let U := {z : GenerationParam k × (Fin 3 → ℂ) | z.1 ∈ Ω ∧ z.2 ∈ (W z.1).U i}
    IsOpen U ∧ AnalyticOnNhd ℂ (fun z => (W z.1).aK i z.2) U ∧
      AnalyticOnNhd ℂ (fun z => (W z.1).τ i z.2) U) ∧
  (∀ i j, let O := {z : GenerationParam k × (Fin 3 → ℂ) | z.1 ∈ Ω ∧ z.2 ∈ (W z.1).O i j}
    IsOpen O ∧ AnalyticOnNhd ℂ (fun z => (W z.1).φ i j z.2) O ∧
      AnalyticOnNhd ℂ (fun z => (W z.1).lam i j z.2) O ∧
      AnalyticOnNhd ℂ (fun z => (W z.1).β i j z.2) O) ∧
  ∀ a i, let Q := {z : GenerationParam k × ℂ | z.1 ∈ Ω ∧
    AtlasInChart (W z.1).O ((W z.1).ℓ 0 a z.2) i}
    IsOpen Q ∧ AnalyticOnNhd ℂ (fun z => (W z.1).κ a z.2 i) Q

end ProjectiveTwistorEinsteinGerms.Cards
end
