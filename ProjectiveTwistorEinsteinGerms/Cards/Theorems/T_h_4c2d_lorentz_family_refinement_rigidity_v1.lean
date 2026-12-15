module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.4a1a1: Fiberwise Scalar Conjugation & Refinement Inclusion Rigidity
(`T_h_4c2d_lorentz_family_refinement_rigidity_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division
by `Λ`; zero legacy V2/order-0 predicates) providing:

1. **Scalar conjugation (1a)**: `Lam2 = star Lam1` from `IsIndependentOperatorObjectV2 Lam2 O_bar_src`
   and `IsIndependentOperatorObjectV2 Lam1 (conjOpTuple O_bar_src)`.
2. **Refinement inclusion rigidity (1b)**: any `IsCalibratedAffineComparison` `h_from : R → O` on a
   finite refinement `IsOpFiniteRefinementV2 O R ref` agrees with `(a, y) ↦ (ref a, y)` and
   `unit a i y = O.cY (ref a) i y` on an open neighborhood `W_inc` covering `R.Q 0` in every chart.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.4a1a1: fiberwise scalar conjugation identity and refinement inclusion rigidity
near the central sky `R.Q 0`. -/
def T_h_4c2d_lorentz_family_refinement_rigidity_v1 : Prop :=
  -- (1a) Scalar conjugation identity
  (∀ {Lam1 Lam2 : ℂ} {ι : Type} {O_bar_src : IndependentOperatorTuple ι},
      IsIndependentOperatorObjectV2 Lam2 O_bar_src →
      IsIndependentOperatorObjectV2 Lam1 (conjOpTuple O_bar_src) →
      Lam2 = star Lam1) ∧
  -- (1b) Refinement inclusion rigidity near the central sky `R.Q 0`
  (∀ {Lam : ℂ} {ι : Type} {n : ℕ}
      {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple (Fin n)}
      {ref : Fin n → ι} {h_from : CalibratedAffineHom (Fin n) ι},
      IsIndependentOperatorObjectV2 Lam O →
      IsIndependentOperatorObjectV2 Lam R →
      IsOpFiniteRefinementV2 O R ref →
      IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from →
      ∃ W_inc : Fin n → Set P9Pt,
        (∀ a : Fin n, IsOpen (W_inc a) ∧ W_inc a ⊆ R.UY a) ∧
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : Fin n),
          AtlasInChart R.OY (R.Q 0 ab1 ab2 z) a →
          atlasCoord R.phiY (R.Q 0 ab1 ab2 z) a ∈ W_inc a) ∧
        (∀ (a : Fin n) (y : P9Pt), y ∈ W_inc a → y ∈ h_from.Vsrc a →
          AtlasInChart O.OY (h_from.f (a, y)) (ref a) ∧
          atlasCoord O.phiY (h_from.f (a, y)) (ref a) = y ∧
          h_from.unit a (ref a) y = 1 ∧
          ∀ i : ι, AtlasInChart O.OY (ref a, y) i →
            AtlasInChart O.OY (h_from.f (a, y)) i ∧
            atlasCoord O.phiY (h_from.f (a, y)) i = O.phiY (ref a) i y ∧
            h_from.unit a i y = O.cY (ref a) i y))

end ProjectiveTwistorEinsteinGerms.Cards

end
