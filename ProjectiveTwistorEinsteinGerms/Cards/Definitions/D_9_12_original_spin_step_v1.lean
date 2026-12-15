module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The original physical data of one short step. The initialized
transport is along the given image of the original radial segment.
Neither the endpoint frame nor a composite spin is prescribed.
The two sky actions are read on the original open parent. -/
def Thm912OriginalStepV1 {ι κ : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    {Q : IndependentOperatorTuple κ} {x y : MPt}
    (M : Thm912OriginalMarkV1 Λ O x) (N : Thm912OriginalMarkV1 Λ Q y)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) : Prop :=
  let C := opToCalibratedAffine O
  let D := opToCalibratedAffine Q
  let G := fun z => N.psi (h.base (M.phi z))
  let b := M.psi x
  h.base x = y ∧
  IsCalibratedAffinePhysicalArrow C D N.r N.E N.phi N.psi h A ∧
  IsPhysicalSpinIsometry M.hN N.hN N.r N.E G A ∧
  (∃ W : Set MPt, IsOpen W ∧ x ∈ W ∧ ∀ u ∈ W,
    AnalyticAt ℂ h.base u ∧ N.phi (N.psi (h.base u)) = h.base u ∧
    h4c2c_affineSkyMapAt C D h u ∧
    ∀ a b z, ∃ a' b' z', AtlasMapsTo D.O D.phi C.O C.phi h.Vtgt h.fInv
      (D.Q (h.base u) a b z) (C.Q u a' b' z')) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ G ((t : ℂ) • b) ∧
    G ((t : ℂ) • b) ∈ Metric.ball (0 : Point) N.r) ∧
  ∃ S, IsSpinTransportAlong N.hN N.E (fun t => G ((t : ℂ) • b))
    (fun t => (ActualNonlinearMetricPullback.jacobian G ((t : ℂ) • b)).mulVec b) S

/-- Only the point coordinates change. All chart representatives,
inverse representatives, contact multipliers and shifts are retained. -/
def thm912MarkedHomV1 {ι κ : Type} (x y : MPt) (e f : MPt ≃L[ℂ] MPt)
    (h : CalibratedAffineHom ι κ) : CalibratedAffineHom ι κ :=
  { h with base := thm912MarkOutV1 y f ∘ h.base ∘ thm912MarkInV1 x e }

end ProjectiveTwistorEinsteinGerms.Cards
end
