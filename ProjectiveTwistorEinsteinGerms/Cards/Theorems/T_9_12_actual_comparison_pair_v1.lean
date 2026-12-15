module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_leg_windows_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- For a genuine angular pair in the graph of the chosen leg, retain all nonzero
heights in open return parents inside the specified unit domains. Both actual
module maps have rooted, two-sided tests at those very angles. No saturation
of either comparison away from the marked sky is required. -/
def T_9_12_actual_comparison_pair_v1 : Prop :=
  ∀ {ι κ α β : Type} [Fintype α] [Fintype β] {Λ : ℂ}
    {O : IndependentOperatorTuple ι} {I : IndependentOperatorTuple κ}
    {c : OpPhysicalComparison ι κ} {d : OpPhysicalComparison κ ι}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0,q 1),(1 : ℂ)) ∈ O.modDom 0 i))
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => I) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0,q 1),(1 : ℂ)) ∈ I.modDom 0 i))
    (h0 : c.affHom.base 0 = 0) (g0 : d.affHom.base 0 = 0)
    (W : ι → Set P9Pt) (Z : κ → Set P9Pt),
    let C := opToCalibratedAffine O
    let D := opToCalibratedAffine I
    let h := c.affHom
    let g := d.affHom
    let Ct' : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => I)
      (fun _ => h.base 0) (fun _ i q => ((q 0,q 1),(1 : ℂ)) ∈ I.modDom 0 i) := h0.symm ▸ Ct
    let Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O)
      (fun _ => g.base 0) (fun _ i q => ((q 0,q 1),(1 : ℂ)) ∈ O.modDom 0 i) := g0.symm ▸ Cs
    IsIndependentOperatorObjectV2 Λ O → IsIndependentOperatorObjectV2 Λ I →
    IsCalibratedAffineComparison C D h → IsCalibratedAffineComparison D C g →
    CalibratedAffineComparisonGermEq C C (h4CompAffHom D h g) (idCalibratedAffineHom C) →
    CalibratedAffineComparisonGermEq D D (h4CompAffHom C g h) (idCalibratedAffineHom D) →
    IsRootedOpPhysicalComparisonV1 O I 1 (fun _ => 1) id id c Cs Ct' →
    IsRootedOpPhysicalComparisonV1 I O 1 (fun _ => 1) id id d Ct Cs' →
    (∀ R : H4RootedPhysicalSliceWindowV1 (h := h) (k := c.kOp) Cs Ct',
      h4GluedSliceWindowSlitMarkComparisonV1 R c.FMod) →
    (∀ R : H4RootedPhysicalSliceWindowV1 (h := g) (k := d.kOp) Ct Cs',
      h4GluedSliceWindowSlitMarkComparisonV1 R d.FMod) →
    IsAtlasNbhd O.UY O.OY O.phiY W {p | ∃ a b z, p = O.Q 0 a b z} →
    IsAtlasNbhd I.UY I.OY I.phiY Z {p | ∃ a b z, p = I.Q 0 a b z} →
    ∀ i j (u v : ℂ × ℂ), (u,1) ∈ O.modDom 0 i → (v,1) ∈ I.modDom 0 j →
    AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f
      (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 u)
      (I.Q 0 (I.modPatch j).1 (I.modPatch j).2 v) →
    h912ActualPhasePairV1 O I c d W Z i j u v ∧
    h912ActualModuleArrowV1 O I c Cs Ct' i j u v ∧
    h912ActualModuleArrowV1 I O d Ct Cs' j i v u

end ProjectiveTwistorEinsteinGerms.Cards

end
