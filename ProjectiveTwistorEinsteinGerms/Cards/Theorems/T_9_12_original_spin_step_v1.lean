module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_spin_step_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- For a supplied short step, identify its full spin in moving
frames. The resulting fixed-mark physical arrow works in any
normal presentation of its reindexed target, even with a smaller
radius. Its reads are exactly those on the original sky. -/
def T_9_12_original_spin_step_v1 : Prop :=
  ∀ {ι κ : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    {Q : IndependentOperatorTuple κ} {x y : MPt}
    (M : Thm912OriginalMarkV1 Λ O x) (N : Thm912OriginalMarkV1 Λ Q y)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
    Thm912OriginalStepV1 M N h A →
    ∀ (e f : MPt ≃L[ℂ] MPt),
      (e : MPt →L[ℂ] MPt) = (Matrix.toLin' (thm912OriginalFrameV1 M)).toContinuousLinearMap →
      (f : MPt →L[ℂ] MPt) = (Matrix.toLin' (thm912OriginalFrameV1 N)).toContinuousLinearMap →
      let P := thm912MarkInV1 x e
      let R := thm912MarkInV1 y f
      let l := thm912MarkedHomV1 x y e f h
      let C := opToCalibratedAffine (h4ReindexPointV1 O P)
      let D := opToCalibratedAffine (h4ReindexPointV1 Q R)
      l.base 0 = 0 ∧ (∀ z, R (l.base z) = h.base (P z)) ∧
      ∃ K : FullSpinGroup.Spin,
        IsDoubleShift N.hN N.r N.E (N.psi (h.base 0))
          (FullSpinGroup.vectorAction A (M.psi x)) (N.psi y) K ∧
        (∀ B, IsArrowComposite N.hN N.r N.E (N.psi (h.base 0)) A
          (M.psi x) B (N.psi y) (K * A * B)) ∧
        ActualNonlinearMetricPullback.jacobian h.base x * thm912OriginalFrameV1 M =
          thm912OriginalFrameV1 N * FullSpinGroup.vectorMatrix (K * A) ∧
        ∀ (g hN : MetricField) (r : ℝ) (E : Point → Matrix Index Index ℂ)
          (φ ψ : Point → Point), IsCanonicalNormalChartOf Λ g hN r E φ ψ →
          IsCalibratedAffinePhysicalArrow C D r E φ ψ l (K * A)

end ProjectiveTwistorEinsteinGerms.Cards
end
