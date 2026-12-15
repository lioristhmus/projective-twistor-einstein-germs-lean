module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_roundtrip_inner_units_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_root_chart_selected_physical_counit_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- From the two arbitrary independently admitted operator objects and their
original root atlases covering the physical marked sky, retain both original finite restrictions,
the actual lifted opposite arrows, and the same pair of further finite
contact refinements. Both resulting concrete operator/module composites are
physical and carry their normalized counits to the canonical identities. -/
def T_h_4c2c_fixed_mark_root_chart_selected_counit_v1 : Prop :=
  ∀ (Lam : ℂ) (ι κ α β : Type) [Fintype α] [Fintype β]
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    0 < rho → psi 0 = 0 → phi 0 = 0 → E 0 = 1 →
    HasFDerivAt phi (ContinuousLinearMap.id ℂ Point) 0 →
    let C := opToCalibratedAffine O1
    let D := opToCalibratedAffine O2
    IsCalibratedAffineComparison C D h → IsCalibratedAffineComparison D C g →
    (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id →
    (h.base ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id →
    ∀ (x_s x_t : MPt → MPt) {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) x_s rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) x_t rt),
    x_s 0 = 0 → x_t 0 = 0 →
    (∀ a, 0 ∈ Cs.X a → ∀ W, IsOpen W → W ⊆ Cs.V a →
      (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModIsAnalytic 0 (h1SymbolCone W) (Cs.standard a 0 v)) ∧
      (∀ b v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModEqOn (h1SymbolCone W) (Cs.standard a 0 (opModSmul b v))
          (opModSmul b (Cs.standard a 0 v)))) →
    (∀ a, 0 ∈ Ct.X a → ∀ W, IsOpen W → W ⊆ Ct.V a →
      (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModIsAnalytic 0 (h1SymbolCone W) (Ct.standard a 0 v)) ∧
      (∀ b v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModEqOn (h1SymbolCone W) (Ct.standard a 0 (opModSmul b v))
          (opModSmul b (Ct.standard a 0 v)))) →
    (∀ a b (q : ℂ × ℂ), ∃ c : α, 0 ∈ Cs.X c ∧
      let τ := O1.modPatch (Cs.index c)
      (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧
      let w := p1p1Coord (a,b) τ q
      (![w.1,w.2] : H3ModQ) ∈ Cs.V c) →
    (∀ a b (q : ℂ × ℂ), ∃ c : β, 0 ∈ Ct.X c ∧
      let τ := O2.modPatch (Ct.index c)
      (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧
      let w := p1p1Coord (a,b) τ q
      (![w.1,w.2] : H3ModQ) ∈ Ct.V c) →
    Cs.flat 0 ((false,false),false) f1CalibratedConePt = O1.coneFrame 0 →
    Ct.flat 0 ((false,false),false) f1CalibratedConePt = O2.coneFrame 0 →
    h4FixedRootChartSelectedPhysicalCounitV1 Lam O1 O2 rho E phi psi h g x_s x_t Cs Ct

end ProjectiveTwistorEinsteinGerms.Cards

end
