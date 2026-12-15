module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology


/-- Recreate the physical object from the opposite side of the independent
ray correspondence. For the same recovered records, both isometries are
joint on neighborhoods, are inverse and lift to actual ray comparisons.
This works for the Cartan witness of any fixed admissible presentation. -/
def T_2_4_independent_ray_family_return_v4 : Prop :=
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
      (∀ n b j, AnalyticOnNhd ℂ (fun p => residuePlusComp n (germPlusRecord (L p) (g p) n) b j) a.base ∧
        AnalyticOnNhd ℂ (fun p => residueMinusComp n (germMinusRecord (L p) (g p) n) b j) a.base) ∧
      ∀ P : GenerationPresentation,
        (∃ B : CartanGenerationWitness k, IsCartanGenerationWitness P a B) ∧
        ∀ B : CartanGenerationWitness k, IsCartanGenerationWitness P a B →
        ∀ p ∈ a.base, ∃ f r : R4Base k → MPt,
          AnalyticAt ℂ f (p,0) ∧ AnalyticAt ℂ r (p,0) ∧
          (∀ᶠ t : R4Base k in 𝓝 (p,0), f (t.1,r t) = t.2 ∧ r (t.1,f t) = t.2) ∧
          ∀ᶠ q in 𝓝 p,
            q ∈ a.base ∧ IsRayObjectT (L q) (B.ray q 1) ∧
            RayRecoversT (B.ray q 1) (B.metric q 1) ∧
            germPlusRecord (L q) (B.metric q 1) = generationPlus (a.input q) ∧
            germMinusRecord (L q) (B.metric q 1) = generationMinus (a.input q) ∧
            IsFixedMarkIsometryVia (fun x => f (q,x)) (g q) (B.metric q 1) ∧
            IsFixedMarkIsometryVia (fun x => r (q,x)) (B.metric q 1) (g q) ∧
            ∃ (h : RayHom ι K5Chart) (j : RayHom K5Chart ι),
              IsRayComparisonT (S q) (B.ray q 1) h ∧
              IsRayComparisonT (B.ray q 1) (S q) j ∧
              RayHom.base h =ᶠ[𝓝 (0 : MPt)] (fun x => f (q,x)) ∧
              RayHom.base j =ᶠ[𝓝 (0 : MPt)] (fun x => r (q,x))

end ProjectiveTwistorEinsteinGerms.Cards
end
