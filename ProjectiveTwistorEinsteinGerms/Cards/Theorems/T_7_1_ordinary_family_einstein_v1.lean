module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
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

/-- The background and positive records of any admitted ordinary family.
The numerical parameter is computed, including when it vanishes.  Only the
background has zero negative curvature. The independent negative class of
the given ordinary atlas is retained for the separate contour operation. -/
def T_7_1_ordinary_family_einstein_v1 : Prop :=
  ∀ {k : ℕ} {ι : Type} {Ω : Set (GenerationParam k)}
    (W : GenerationParam k → OrdinaryTuple ι),
    IsOrdinaryLineFamilyV4 Ω W →
    ∀ K : Set (GenerationParam k), IsCompact K → K.Nonempty → K ⊆ Ω →
    ∃ (a : GenerationInput k) (s : ℝ) (g : GenerationParam k → MetricField),
      IsGenerationInput a ∧ IsBoundedGenerationInput a ∧ a.retained = K ∧
      closure a.base ⊆ Ω ∧ IsCompact (closure a.base) ∧ 0 < s ∧
      AnalyticOnNhd ℂ a.label a.base ∧
      (∀ i j, AnalyticOnNhd ℂ (fun y : GenerationParam k × MPt => g y.1 y.2 i j)
        (a.base ×ˢ ball (0 : MPt) s)) ∧
      (∀ i j n, AnalyticOnNhd ℂ
        (fun y : GenerationParam k × MPt =>
          iteratedFDeriv ℂ n (fun z : GenerationParam k × MPt => g z.1 z.2 i j) y)
        (a.base ×ˢ ball (0 : MPt) s)) ∧
      (∀ p ∈ a.base, ∀ x ∈ ball (0 : MPt) s,
        (g p x).det ≠ 0 ∧ ∀ i j, g p x i j = g p x j i) ∧
      (∀ p ∈ a.base, let Z := W p
        IsOrdinaryTuple (a.label p) Z ∧
        IsOrdinaryPhysicalScale Z.O Z.φ Z.ℓ Z.lam Z.aK Z.τ (g p) ∧
        (∀ h : MetricField, IsOrdinaryPhysicalScale Z.O Z.φ Z.ℓ Z.lam Z.aK Z.τ h →
          h =ᶠ[𝓝 (0 : MPt)] g p) ∧
        a.label p = markScalarCurvature (g p) / 4 ∧
        (∀ Λ, IsOrdinaryTuple Λ Z → Λ = a.label p) ∧
        IsMarkedEinsteinGerm (a.label p) (g p) ∧
        generationPlus (a.input p) = germPlusRecord (a.label p) (g p) ∧
        generationMinus (a.input p) = germMinusRecord (a.label p) (g p) ∧
        (∀ r, generationMinus (a.input p) r = 0) ∧
        ∃ (r : ℝ) (E : MPt → Matrix Index Index ℂ), 0 < r ∧ E 0 = 1 ∧
          (∀ i j, AnalyticOnNhd ℂ (fun x => E x i j) (ball (0 : MPt) r)) ∧
          ∀ x ∈ ball (0 : MPt) r, (E x)ᵀ * g p x * E x = FixedTangent.metric ∧
            ∀ A B C D : SpinIndex, negativeWeylSpinor (a.label p) (g p) E x A B C D = 0) ∧
      ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
        (∀ p ∈ a.base, ∀ n, residueEvNormPlus n (generationPlus (a.input p) n) ≤
          C * (n.factorial : ℝ) * (R ^ n)⁻¹) ∧
        ∀ n b j, AnalyticOnNhd ℂ (fun p => residuePlusComp n
          (germPlusRecord (a.label p) (g p) n) b j) a.base

end ProjectiveTwistorEinsteinGerms.Cards
end
