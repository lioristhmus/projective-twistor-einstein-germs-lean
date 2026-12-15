module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_finite_physical_hom_cover_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat


/-- The old P at the designated target angle, with equality on its actual
inverse angular graph and the same center source read. -/
def T_j_6e_h3d_actual_fixed_physical_parent_with_graph_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) (k : ι → κ → F1ZSym → F1ZSym),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A →
    (∀ i j, f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j)
      (k i j) (opCompPhaseMap O1 h i j)) →
    ContinuousAt h.base 0 →
    (∀ᶠ x in 𝓝 0,
      h4c2c_affineSkyMapAt (opToCalibratedAffine O1) (opToCalibratedAffine O2) h x) →
    h4HasLocalSkyModuleDataV1 O1 0 → h4HasLocalSkyModuleDataV1 O2 (h.base 0) →
    h4c2c_chartsCoverSky O1 0 id h.Vsrc →
    h4c2c_chartsCoverSky O2 (h.base 0) id h.Vtgt →
    ∀ (i : ι) (j : κ) (q : ℂ × ℂ),
      (q,(1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h 0 i j →
      ∃ P : H4FinitePhysicalParentV1 O1 O2 h k,
        P.i = i ∧ P.j = j ∧ P.center = q ∧
        (∃ qS : ℂ × ℂ,
          AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
            (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 qS)
            (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q) ∧
          P.angle ![q.1,q.2] = ![qS.1,qS.2]) ∧
        (∀ qt qs : H3ModQ, qt ∈ Metric.ball ![q.1,q.2] P.radius →
          AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
            (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (qs 0,qs 1))
            (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 (qt 0,qt 1)) →
          P.angle qt = qs)
end ProjectiveTwistorEinsteinGerms.Cards

end
