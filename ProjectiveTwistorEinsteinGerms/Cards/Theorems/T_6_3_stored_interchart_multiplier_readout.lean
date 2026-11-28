module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- On the actual normalized overlap, the stored contact multiplier is the
evaluation of the pullback of the fixed form on the first coordinate vector.
Both the physical hit and the destination Moser image come from this overlap. -/
def T_6_3_stored_interchart_multiplier_readout : Prop :=
  ∀ (P : GenerationPresentation), ∀ (Λ : ℂ), ∀ (g : MetricField), ∀ (F : Point → Matrix Index Index ℂ), ∀ (γ : Point → Point → ℂ → Point), ∀ (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ {ρ : ℝ}, ∀ {R : ℝ}, ∀ {K : ℝ}, ∀ {T : ℝ}, (IsHitFlowData g F γ ρ R K T) → (IsHitTransition F γ T R P.physicalChart
      (hitTransition F γ T R P.physicalChart)) → ∀ (D : GenerationDomains), ∀ (Y : StoredRayTuple ℂ), ∀ (S : RayTuple K5Chart), (IsPrescribedMoser P (hilbertForm g F P.physicalChart) D Y) → (IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) S) → (IsStoredRayGeometry D Y S) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (z : P9Pt), (∀ᶠ u in 𝓝 z,
      u ∈ S.2.1 i j ∧ u ∈ bufferedConjugatedOverlap D Y (generationRayTupleWithFrame P Λ g F γ A R T) i j) → (let phys := hitTransition F γ T R P.physicalChart i j
    let Mi := storedMoser Y i false
    let Mj := storedMoser Y j false
    let φ := S.2.2.1 i j
    DifferentiableAt ℂ Mi z → DifferentiableAt ℂ phys (Mi z) → DifferentiableAt ℂ Mj (φ z) →
    let e₀ : P9Pt := Pi.single 0 1
    Y (.multiplier i j false) z =
      k5AlphaCLM (storedPoint Y i j z) (fderiv ℂ (storedPoint Y i j) z e₀) ∧
    Y (.multiplier i j false) z * Y (.multiplier i j true) z = 1)

end ProjectiveTwistorEinsteinGerms.Cards
