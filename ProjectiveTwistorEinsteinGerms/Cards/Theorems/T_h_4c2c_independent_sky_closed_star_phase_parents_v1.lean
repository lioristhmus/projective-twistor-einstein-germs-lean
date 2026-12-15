module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology

/-- A finite refinement of an independently supplied finite operator atlas at
the marked sky. Each closed star retains one actual sky witness and reserves
the parent chart, double, triple and quadruple domains for all ordered lists
of its incident labels, at every nonzero scale, on the entire closed balls. -/
def T_h_4c2c_independent_sky_closed_star_phase_parents_v1 : Prop :=
  ∀ (Lam : ℂ) (ι : Type) [Fintype ι] (O : IndependentOperatorTuple ι)
    (V : ι → P9Pt → Set P9Pt),
    IsIndependentOperatorObjectV2 Lam O →
    (∀ i a b z, AtlasInChart O.OY (O.Q 0 a b z) i →
      let x := atlasCoord O.phiY (O.Q 0 a b z) i
      IsOpen (V i x) ∧ x ∈ V i x) →
    ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n))
      (ref : Fin n → ι) (center : Fin n → P9Pt) (rad : Fin n → ℝ)
      (hTo : CalibratedAffineHom ι (Fin n)) (hFrom : CalibratedAffineHom (Fin n) ι),
      let C := opToCalibratedAffine O
      let D := opToCalibratedAffine R
      IsIndependentOperatorObjectV2 Lam R ∧ IsOpFiniteRefinementV2 O R ref ∧
      (∀ a : Fin n, 0 < rad a ∧ R.UY a = Metric.ball (center a) (rad a) ∧
        Metric.closedBall (center a) (rad a) ⊆ O.UY (ref a)) ∧
      hTo.base = id ∧ hFrom.base = id ∧
      IsCalibratedAffineComparison C D hTo ∧ IsCalibratedAffineComparison D C hFrom ∧
      CalibratedAffineComparisonGermEq C C (h4CompAffHom D hTo hFrom) (idCalibratedAffineHom C) ∧
      CalibratedAffineComparisonGermEq D D (h4CompAffHom C hFrom hTo) (idCalibratedAffineHom D) ∧
      ∀ a : Fin n, ∃ (s t : Bool) (z : ℂ × ℂ),
        let P := O.Q 0 s t z
        let B := fun b => Metric.closedBall (center b) (rad b)
        let Touch := fun b => (R.OY a b).Nonempty
        (∀ b, Touch b →
          AtlasInChart O.OY P (ref b) ∧ B b ⊆ V (ref b) (atlasCoord O.phiY P (ref b)) ∧
          ∀ y ∈ B b, ∀ u : ℂ, u ≠ 0 → f1ContactToPhase y u ∈ O.UOp (ref b)) ∧
        (∀ b c, Touch b → Touch c →
          ∀ y ∈ B b, ∀ u : ℂ, u ≠ 0 → f1ContactToPhase y u ∈ O.OOp (ref b) (ref c)) ∧
        (∀ b c d, Touch b → Touch c → Touch d →
          ∀ y ∈ B b, ∀ u : ℂ, u ≠ 0 → f1ContactToPhase y u ∈ O.O3Op (ref b) (ref c) (ref d)) ∧
        (∀ b c d e, Touch b → Touch c → Touch d → Touch e →
          ∀ y ∈ B b, ∀ u : ℂ, u ≠ 0 →
            f1ContactToPhase y u ∈ O.O4Op (ref b) (ref c) (ref d) (ref e))

end ProjectiveTwistorEinsteinGerms.Cards

end
