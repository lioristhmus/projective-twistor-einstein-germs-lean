module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_independent_rooted_source_counit_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open ActualNonlinearMetricPullback (pullback)
open scoped BigOperators Matrix Topology


/-- Compare the point selection and a family fibre, without moving either
root. Equality of recovered metric germs forces the comparison over the
identity germ. The inverse and both composites are included. -/
def T_9_12_selected_operator_to_family_fibre_v1 : Prop :=
  ∀ (Λ : ℂ) (out : SameRootedGeneratedOperator)
    {ι α : Type} (Q : IndependentOperatorTuple ι) (x : MPt → MPt)
    (R_old : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) x),
    let n := out.n
    let O_new := out.tuple
    let A_new := out.root
    let C_new := opToCalibratedAffine O_new
    let C_old := opToCalibratedAffine Q
    IsIndependentOperatorObjectV2 Λ O_new →
    (∀ i, A_new.index i = i ∧ A_new.X i = univ ∧ A_new.V i = {q | sameSourceKeep O_new 0 i q}) →
    (∀ i s, A_new.standard i s = id) →
    (∀ s, A_new.flat s ((false,false),false) f1CalibratedConePt = O_new.coneFrame 0) →
    IsIndependentOperatorObjectV2 Λ Q → x 0 = 0 →
    SameSourceOldStraightening R_old → SameSourceOldAngularCover R_old →
    R_old.flat 0 ((false,false),false) f1CalibratedConePt = Q.coneFrame 0 →
    ∀ g_new g : MetricField, CalibratedAffineRecovers C_new g_new →
    CalibratedAffineRecovers C_old g → g =ᶠ[𝓝 (0 : MPt)] g_new →
    ∀ Froot : Finset α,
    let A_old := h1LocalSlitFiniteRestrictionV1 R_old Froot
    (∀ l m (q : ℂ × ℂ), ∃ c, 0 ∈ A_old.X c ∧
      let τ := Q.modPatch (A_old.index c)
      (l ≠ τ.1 → q.1 ≠ 0) ∧ (m ≠ τ.2 → q.2 ≠ 0) ∧
      let w := p1p1Coord (l,m) τ q
      (![w.1,w.2] : H3ModQ) ∈ A_old.V c) →
    ∃ (h : CalibratedAffineHom (Fin n) ι) (hInv : CalibratedAffineHom ι (Fin n))
      (hNewNew : CalibratedAffineHom (Fin n) (Fin n)) (hOldOld : CalibratedAffineHom ι ι),
      IsCalibratedAffineComparison C_new C_old h ∧
      IsCalibratedAffineComparison C_old C_new hInv ∧
      hInv.f = h.fInv ∧ hInv.fInv = h.f ∧
      hInv.Vsrc = h.Vtgt ∧ hInv.Vtgt = h.Vsrc ∧
      IsFixedMarkIsometryVia h.base g_new g ∧ IsFixedMarkIsometryVia hInv.base g g_new ∧
      h4FixedRootChartSelectedPhysicalCounitV1 Λ O_new Q 1 (fun _ => 1)
        id id h hInv (fun _ => 0) x A_new A_old ∧
      hNewNew.base = hInv.base ∘ h.base ∧ hOldOld.base = h.base ∘ hInv.base ∧
      IsCalibratedAffineComparison C_new C_new hNewNew ∧
      IsCalibratedAffineComparison C_old C_old hOldOld ∧
      CalibratedAffineComparisonGermEq C_new C_new hNewNew (idCalibratedAffineHom C_new) ∧
      CalibratedAffineComparisonGermEq C_old C_old hOldOld (idCalibratedAffineHom C_old) ∧
      h.base =ᶠ[𝓝 (0 : MPt)] id ∧ hInv.base =ᶠ[𝓝 (0 : MPt)] id

end ProjectiveTwistorEinsteinGerms.Cards
end
