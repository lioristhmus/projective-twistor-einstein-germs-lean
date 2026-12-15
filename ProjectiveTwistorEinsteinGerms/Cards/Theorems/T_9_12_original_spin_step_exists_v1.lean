module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_spin_step_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The original physical arrow, sky reads and admissible image of the
whole radial segment supply a step at arbitrary specified marks. The
initialized spin transport in that step is constructed along the image,
without any further restriction on its endpoint. -/
def T_9_12_original_spin_step_exists_v1 : Prop :=
  ∀ {ι κ : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    {Q : IndependentOperatorTuple κ} {x y : MPt}
    (M : Thm912OriginalMarkV1 Λ O x) (N : Thm912OriginalMarkV1 Λ Q y)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
    let C := opToCalibratedAffine O
    let D := opToCalibratedAffine Q
    let G := fun z => N.psi (h.base (M.phi z))
    let b := M.psi x
    h.base x = y →
    IsCalibratedAffinePhysicalArrow C D N.r N.E N.phi N.psi h A →
    IsPhysicalSpinIsometry M.hN N.hN N.r N.E G A →
    (∃ W : Set MPt, IsOpen W ∧ x ∈ W ∧ ∀ u ∈ W,
      AnalyticAt ℂ h.base u ∧ N.phi (N.psi (h.base u)) = h.base u ∧
      h4c2c_affineSkyMapAt C D h u ∧
      ∀ a b z, ∃ a' b' z', AtlasMapsTo D.O D.phi C.O C.phi h.Vtgt h.fInv
        (D.Q (h.base u) a b z) (C.Q u a' b' z')) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ G ((t : ℂ) • b) ∧
      G ((t : ℂ) • b) ∈ Metric.ball (0 : Point) N.r) →
    Thm912OriginalStepV1 M N h A

end ProjectiveTwistorEinsteinGerms.Cards
end
