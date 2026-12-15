module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4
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


/-- Recover the metric and both input records from an independently presented
ray family. The whole compact set is retained, with a single ball and
factorial constants. No parameter-dependent frame is supplied. -/
def T_4_3_independent_ray_family_registration_v4 : Prop :=
  ∀ {k : ℕ} {ι : Type} [Fintype ι] {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
    (S : GenerationParam k → RayTuple ι), IsIndependentRayFamilyV4 Ω L S →
    ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
    ∃ (a : GenerationInput k) (g : GenerationParam k → MetricField) (r C R : ℝ),
      IsGenerationInput a ∧ IsBoundedGenerationInput a ∧ a.retained = K ∧ a.label = L ∧
      closure a.base ⊆ Ω ∧ IsCompact (closure a.base) ∧ 0 < r ∧ 0 < C ∧ 0 < R ∧
      (∀ i j, AnalyticOnNhd ℂ (fun t : R4Base k => g t.1 t.2 i j)
        (a.base ×ˢ ball (0 : MPt) r)) ∧
      (∀ p ∈ a.base, ∀ x ∈ ball (0 : MPt) r,
        (g p x).det ≠ 0 ∧ ∀ i j, g p x i j = g p x j i) ∧
      (∀ p ∈ a.base, IsMarkedEinsteinGerm (L p) (g p) ∧ RayRecoversT (S p) (g p) ∧
        (∀ f, RayRecoversT (S p) f → g p =ᶠ[𝓝 (0 : MPt)] f) ∧
        generationPlus (a.input p) = germPlusRecord (L p) (g p) ∧
        generationMinus (a.input p) = germMinusRecord (L p) (g p) ∧
        ∀ n, residueEvNormPlus n (generationPlus (a.input p) n) ≤
          C * (n.factorial : ℝ) * (R ^ n)⁻¹ ∧
          residueEvNormMinus n (generationMinus (a.input p) n) ≤
          C * (n.factorial : ℝ) * (R ^ n)⁻¹) ∧
      ∀ n b j, AnalyticOnNhd ℂ (fun p => residuePlusComp n (germPlusRecord (L p) (g p) n) b j) a.base ∧
        AnalyticOnNhd ℂ (fun p => residueMinusComp n (germMinusRecord (L p) (g p) n) b j) a.base

end ProjectiveTwistorEinsteinGerms.Cards
end
