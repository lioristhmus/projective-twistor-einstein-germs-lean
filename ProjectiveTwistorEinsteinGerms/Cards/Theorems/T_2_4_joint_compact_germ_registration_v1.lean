module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology

/-- Recover a single bounded original input on a common shrink directly
from an analytic family of marked Einstein germs.  Holomorphy of the
numerical function is a conclusion.  No generated-image hypothesis is used. -/
def T_2_4_joint_compact_germ_registration_v1 : Prop :=
  ∀ {k : ℕ} (V K : Set (GenerationParam k)) (r : ℝ) (L : GenerationParam k → ℂ)
    (g : GenerationParam k → MetricField),
    IsOpen V → IsCompact K → K.Nonempty → K ⊆ V → 0 < r →
    (∀ i j, AnalyticOnNhd ℂ (fun z : GenerationParam k × MPt => g z.1 z.2 i j)
      (V ×ˢ ball (0 : MPt) r)) →
    (∀ p ∈ V, IsMarkedEinsteinGerm (L p) (g p)) →
    AnalyticOnNhd ℂ L V ∧
    ∃ (U : Set (GenerationParam k)) (r₁ δ ρ C R₀ : ℝ),
      let a : GenerationInput k :=
        ⟨U,K,L,fun p => germInput (L p) (g p) δ ρ, fun _ _ => 1, fun _ _ => 1⟩
      IsGenerationInput a ∧ IsBoundedGenerationInput a ∧
      closure U ⊆ V ∧ IsCompact (closure U) ∧ 0 < r₁ ∧ r₁ ≤ r ∧
      (∀ p ∈ U, ∀ x ∈ ball (0 : MPt) r₁, (g p x).det ≠ 0 ∧ ∀ i j, g p x i j = g p x j i) ∧
      0 < C ∧ 0 < R₀ ∧
      (∀ p ∈ U, generationPlus (a.input p) = germPlusRecord (L p) (g p) ∧
        generationMinus (a.input p) = germMinusRecord (L p) (g p) ∧
        ∀ n, residueEvNormPlus n (generationPlus (a.input p) n) ≤
          C * (n.factorial : ℝ) * (R₀ ^ n)⁻¹ ∧
          residueEvNormMinus n (generationMinus (a.input p) n) ≤
          C * (n.factorial : ℝ) * (R₀ ^ n)⁻¹) ∧
      ∀ n b j, AnalyticOnNhd ℂ (fun p => residuePlusComp n (germPlusRecord (L p) (g p) n) b j) U ∧
        AnalyticOnNhd ℂ (fun p => residueMinusComp n (germMinusRecord (L p) (g p) n) b j) U

end ProjectiveTwistorEinsteinGerms.Cards
end
