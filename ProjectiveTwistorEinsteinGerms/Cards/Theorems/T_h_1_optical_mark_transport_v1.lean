module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_optical_mark_family_v3

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Central optical calibration of bounded H.1 families, in the same root frame over
one parameter chart. The mark follows the affine forgetful map, analytic changes of
density frame, and actual operator refinements. The map from a normalized physical
root frame to another calibrated center uses the ratio of the marked coefficients. -/
def T_h_1_optical_mark_transport_v1 : Prop :=
  (∀ {k : ℕ} {ι V E U C : Type} [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    {a : GenerationInput k} {Tin : ℝ} {D : ConditionedDiagramData k V E U C}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι},
    IsOpBoundedFamilyV3 a Tin D O →
    let Ω := a.base ×ˢ Metric.ball (0 : ℂ) Tin
    IsOpBoundedFamilyV2 a Tin D O ∧
    AnalyticOnNhd ℂ (fun z : GenerationParam k × ℂ => (opToCalibratedAffine (O z.1 z.2)).e0) Ω ∧
    (IsOpen a.base → AnalyticOnNhd ℂ (fun z : GenerationParam k × ℂ => (O z.1 z.2).beta0) Ω)) ∧
  (∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {s : Set P} {e e' u : P → ℂ},
    IsOpen s → AnalyticOnNhd ℂ u s → (∀ z ∈ s, u z ≠ 0) →
    EqOn e' (fun z => e z / u z) s → (AnalyticOnNhd ℂ e s ↔ AnalyticOnNhd ℂ e' s)) ∧
  (∀ {k : ℕ} {ι V E U C : Type} [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    {a : GenerationInput k} {Tin : ℝ} {D : ConditionedDiagramData k V E U C}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι},
    IsOpBoundedFamilyV2 a Tin D O → IsOpen a.base →
    let Ω := a.base ×ˢ Metric.ball (0 : ℂ) Tin
    ((∀ e : GenerationParam k × ℂ → ℂ, AnalyticOnNhd ℂ e Ω →
        EqOn e (fun z => (O z.1 z.2).e0) Ω → IsOpBoundedFamilyV3 a Tin D O) ∧
      ((∀ z ∈ Ω, (O z.1 z.2).e0 = 1) → IsOpBoundedFamilyV3 a Tin D O))) ∧
  (∀ {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι},
    IsOpFiniteRefinementV2 O O' ref → O'.e0 = O.e0 ∧ O'.beta0 = O.beta0) ∧
  (∀ {k : ℕ} {ι κ V E U C V' E' U' C' : Type}
    [Fintype κ] [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    [Fintype V'] [Fintype E'] [Fintype U'] [Fintype C']
    {a : GenerationInput k} {Tin : ℝ} {D : ConditionedDiagramData k V E U C}
    {D' : ConditionedDiagramData k V' E' U' C'}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {O' : GenerationParam k → ℂ → IndependentOperatorTuple κ},
    IsOpBoundedFamilyV3 a Tin D O → IsOpen a.base → IsOpBoundedFamilyV2 a Tin D' O' →
    (∀ z ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin,
      ∃ ref, IsOpFiniteRefinementV2 (O z.1 z.2) (O' z.1 z.2) ref) →
    IsOpBoundedFamilyV3 a Tin D' O') ∧
  (∀ {eSource eTarget betaSource betaTarget : ℂ}, eSource ≠ 0 → eTarget ≠ 0 →
    betaSource * eSource ^ 2 = 1 → betaTarget * eTarget ^ 2 = 1 →
    let m := eTarget / eSource
    m * eSource = eTarget ∧ betaTarget * m ^ 2 = betaSource ∧ (eSource / eTarget) * m = 1)

end ProjectiveTwistorEinsteinGerms.Cards
