module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_spin_gauge_lift

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

/-- A common, jointly holomorphic ordinary cocycle on the correspondence
space in a varying normal spin gauge. The individual line calibrations
l need not be assumed to vary with q. -/
def T_7_1_joint_incidence_split_v4 : Prop :=
  ∀ {k : ℕ} {ι : Type} {Ω : Set (GenerationParam k)}
    (W : GenerationParam k → OrdinaryTuple ι), IsOrdinaryRepresentativeFamilyV4 Ω W →
    ∀ p ∈ Ω, ∀ (χ : GenerationParam k × MPt → MPt)
      (B : GenerationParam k × MPt → Matrix SpinIndex SpinIndex ℂ)
      (l : GenerationParam k → MPt → Bool → ℂ → ι → ℂ),
      AnalyticAt ℂ χ (p,0) → (∀ i j, AnalyticAt ℂ (fun t => B t i j) (p,0)) →
      (∀ᶠ q in 𝓝 p, let Z := W q
        χ (q,0) = 0 ∧ B (q,0) = 1 ∧
        ∀ᶠ x in 𝓝 (0 : MPt),
          IsLineEmbedding Z.O Z.φ (Z.ℓ (χ (q,x))) ∧
          IsLineCentralCalibration Z.O Z.φ Z.lam Z.τ (Z.ℓ (χ (q,x))) (l q x)) →
      let L := fun (a : Bool) (t : GenerationParam k × MPt) (z : ℂ) =>
        (W t.1).ℓ (χ t) a (spinMobius (B t) a z)
      let K := fun (a : Bool) (i : ι) (t : GenerationParam k × MPt) (z : ℂ) =>
        spinMobiusMult (B t) a z * l t.1 t.2 a (spinMobius (B t) a z) i
      let C := fun a i j (t : GenerationParam k × MPt) z =>
        (K a i t z)⁻¹ ^ 6 * (W t.1).β i j (atlasCoord (W t.1).φ (L a t z) i)
      ∃ (r : ℝ) (F : (GenerationParam k × MPt) × ℂ → ℂ)
        (b : Bool → ι → (GenerationParam k × MPt) × ℂ → ℂ)
        (V : Bool → ι → Set ((GenerationParam k × MPt) × ℂ)),
        0 < r ∧ (∀ a i, IsOpen (V a i) ∧
          ∀ u ∈ V a i, AtlasInChart (W u.1.1).O (L a u.1 u.2) i) ∧
        (∀ a t, t ∈ ball (p,(0 : MPt)) r → ∀ z : ℂ, ‖z‖ < 4/3 → ∃ i, (t,z) ∈ V a i) ∧
        DifferentiableOn ℂ F (ball (p,(0 : MPt)) r ×ˢ {z : ℂ | (4/3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4/3}) ∧
        (∀ a i, DifferentiableOn ℂ (b a i) (V a i)) ∧
        ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt),
          (∀ a i j z, ((q,x),z) ∈ V a i → ((q,x),z) ∈ V a j →
            C a i j (q,x) z = b a j ((q,x),z) - b a i ((q,x),z)) ∧
          ∀ i j z, (4/3 : ℝ)⁻¹ < ‖z‖ → ‖z‖ < 4/3 →
            ((q,x),z) ∈ V false i → ((q,x),z⁻¹) ∈ V true j →
            C false i j (q,x) z - F ((q,x),z) =
              z ^ (-6 : ℤ) * b true j ((q,x),z⁻¹) - b false i ((q,x),z)

end ProjectiveTwistorEinsteinGerms.Cards
