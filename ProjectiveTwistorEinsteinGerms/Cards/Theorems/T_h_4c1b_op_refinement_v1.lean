module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block C1b: Finite Closed-Star & Moving-Sky Refinements of Independent Operator Objects (`T_h_4c1b_op_refinement_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out Parts (2)
and (3) of `T_h_4c1_direct_quantizer_v1`: arbitrary finite closed-star Darboux ball refinements of
any `O ∈ 𝔒_Λ`, and finite buffered ball refinements preserving both `O.Q 0` and an open neighborhood
of a moving sky `O.Q x2`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block C1b: (1) arbitrary finite closed-star Darboux ball refinement of any
`O ∈ 𝔒_Λ`; (2) finite buffered ball refinement preserving both `Q_0` and an open neighborhood of a
moving sky `Q_{x2}`. -/
def T_h_4c1b_op_refinement_v1 : Prop :=
  -- (1) Arbitrary finite closed-star Darboux ball refinement of any O ∈ 𝔒_Λ.
  (∀ (Lam : ℂ) (ι : Type) (O : IndependentOperatorTuple ι) (ρ_req : ι → P9Pt → ℝ),
      IsIndependentOperatorObjectV2 Lam O →
      (∀ (i : ι) (ab1 ab2 : Bool) (z : ℂ × ℂ),
        AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i →
        0 < ρ_req i (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i)) →
      ∃ (n : ℕ) (O' : IndependentOperatorTuple (Fin n))
        (ref : Fin n → ι) (center : Fin n → P9Pt) (rad : Fin n → ℝ)
        (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι),
        IsIndependentOperatorObjectV2 Lam O' ∧
        IsOpFiniteRefinementV2 O O' ref ∧
        (h4HasOrder0SymbolLaw O → h4HasOrder0SymbolLaw O') ∧
        (∀ a : Fin n, 0 < rad a ∧ O'.UY a = Metric.ball (center a) (rad a) ∧
          Metric.closedBall (center a) (rad a) ⊆ O.UY (ref a)) ∧
        (∀ a : Fin n,
          ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
            ∀ b : Fin n, (O'.OY a b).Nonempty →
              AtlasInChart O.OY (O.Q 0 ab1 ab2 z) (ref b) ∧
              Metric.closedBall (center b) (rad b) ⊆
                Metric.ball (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) (ref b))
                  (ρ_req (ref b) (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) (ref b)))) ∧
        h_to.base = id ∧ h_from.base = id ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
          (h4CompAffHom (opToCalibratedAffine O') h_to h_from)
          (idCalibratedAffineHom (opToCalibratedAffine O)) ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O') (opToCalibratedAffine O')
          (h4CompAffHom (opToCalibratedAffine O) h_from h_to)
          (idCalibratedAffineHom (opToCalibratedAffine O'))) ∧
  -- (2) Finite buffered ball refinement preserving both Q_0 and an open neighborhood of moving Q_{x2}.
  (∀ (Lam : ℂ) (ι : Type) (O : IndependentOperatorTuple ι) (x2 : MPt),
      IsIndependentOperatorObjectV2 Lam O →
      h4IsOpLocalDataNear O x2 →
      ∃ (n : ℕ) (O' : IndependentOperatorTuple (Fin n))
        (ref : Fin n → ι) (center : Fin n → P9Pt) (rad : Fin n → ℝ)
        (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι),
        IsIndependentOperatorObjectV2 Lam O' ∧
        IsOpFiniteRefinementV2 O O' ref ∧
        (h4HasOrder0SymbolLaw O → h4HasOrder0SymbolLaw O') ∧
        h4IsOpLocalDataNear O' x2 ∧
        h4IsOpRefinementNear O O' ref x2 ∧
        (∀ a : Fin n, 0 < rad a ∧ O'.UY a = Metric.ball (center a) (rad a) ∧
          Metric.closedBall (center a) (rad a) ⊆ O.UY (ref a)) ∧
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
          AtlasInChart O.OY (O.Q x2 ab1 ab2 z) i →
          atlasCoord O.phiY (O.Q x2 ab1 ab2 z) i ∈ h_to.Vsrc i) ∧
        (∀ᶠ x in 𝓝 x2, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
          AtlasMapsTo O.OY O.phiY O'.OY O'.phiY h_to.Vsrc h_to.f
            (O.Q x ab1 ab2 z) (O'.Q x ab1 ab2 z) ∧
          ∀ (i : ι) (a : Fin n), AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
            let y := atlasCoord O.phiY (O.Q x ab1 ab2 z) i
            y ∈ h_to.Vsrc i → AtlasInChart O'.OY (h_to.f (i, y)) a →
            AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a →
            O'.tau x ab1 ab2 z a = (h_to.unit i a y)⁻¹ * O.tau x ab1 ab2 z i + h_to.shift i a y) ∧
        h_to.base = id ∧ h_from.base = id ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
          (h4CompAffHom (opToCalibratedAffine O') h_to h_from)
          (idCalibratedAffineHom (opToCalibratedAffine O)) ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O') (opToCalibratedAffine O')
          (h4CompAffHom (opToCalibratedAffine O) h_from h_to)
          (idCalibratedAffineHom (opToCalibratedAffine O')))

end ProjectiveTwistorEinsteinGerms.Cards

end
