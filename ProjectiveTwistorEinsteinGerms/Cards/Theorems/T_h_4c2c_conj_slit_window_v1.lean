module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_moving_full_spin_original_root_lift_v1

/-!
# Appendix H.4 Block C2c Helper 1D2b-b3b: Conjugated Slit-Mark Compatibility (`T_h_4c2c_conj_slit_window_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) proving rooted slit-mark
compatibility `h4GluedSliceWindowSlitMarkComparisonV1 R c2_C.FMod` for every rooted slice window `R` of
a common-refinement conjugated comparison `c2_C : O1_C → O2_C` whose root atlases `(Cs_C, Ct_C)` and
`(B1, B2)` share the same original endpoint roots `(oldS, oldT)` over `(O1, O2)` (zero
`h4HasOrder0SymbolLaw`, zero raw `opModGen0` in hypotheses, zero division by `Lam`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Appendix H.4 Block C2c Helper 1D2b-b3b: rooted slit-mark compatibility on any rooted slice window
of a common-refinement conjugated physical operator comparison. -/
def T_h_4c2c_conj_slit_window_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ α β γ δ α₀ β₀ α₂ β₂ γC δC : Type} {m n : ℕ}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype α₀] [Fintype β₀] [Fintype α₂] [Fintype β₂] [Fintype γC] [Fintype δC]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1A : α → ι} {r2A : β → κ} {r1B : γ → ι} {r2B : δ → κ}
    {r1C : Fin m → ι} {r2C : Fin n → κ} {p1B : Fin m → γ} {p2B : Fin n → δ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c2 : OpPhysicalComparison γ δ} {c2_C : OpPhysicalComparison (Fin m) (Fin n)}
    {bsrc : MPt → γ → H3ModQ → Prop} {btgt : MPt → δ → H3ModQ → Prop}
    {keep1C : MPt → Fin m → H3ModQ → Prop} {keep2C : MPt → Fin n → H3ModQ → Prop}
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 (c2.affHom.base 0))
    (CsA : H1SlitProjectiveCalibrationAtlasV1 (α := α × α₀) (fun _ => O1) (fun _ => (0 : MPt))
      (fun _ i q => (∃ a, r1A a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
    (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := β × β₀) (fun _ => O2)
      (fun _ => c2.affHom.base 0)
      (fun _ j q => (∃ b, r2A b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom (c2.affHom.base 0) j))
    (CsB : H1SlitProjectiveCalibrationAtlasV1 (α := γ × α₀) (fun _ => O1) (fun _ => (0 : MPt))
      (fun _ i q => (∃ a, r1B a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
    (CtB : H1SlitProjectiveCalibrationAtlasV1 (α := δ × β₀) (fun _ => O2)
      (fun _ => c2.affHom.base 0)
      (fun _ j q => (∃ b, r2B b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom (c2.affHom.base 0) j))
    (B1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc)
    (B2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2_B)
      (fun _ => c2.affHom.base 0) btgt)
    (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C) (fun _ => (0 : MPt)) keep1C)
    (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C)
      (fun _ => c2.affHom.base 0) keep2C)
    (oldCS : γC → α × α₀) (oldCT : δC → β × β₀)
    (oldBS : α₂ → γ × α₀) (oldBT : β₂ → δ × β₀)
    (h2C0 : c2_C.affHom.base 0 = c2.affHom.base 0),
    let x2 := c2.affHom.base 0
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsIndependentOperatorObjectV2 Lam O1_B → IsIndependentOperatorObjectV2 Lam O2_B →
    IsIndependentOperatorObjectV2 Lam O1_C → IsIndependentOperatorObjectV2 Lam O2_C →
    IsOpFiniteRefinementV2 O1 O1_B r1B → IsOpFiniteRefinementV2 O2 O2_B r2B →
    IsOpFiniteRefinementV2 O1 O1_C r1C → IsOpFiniteRefinementV2 O2 O2_C r2C →
    h4HasLocalSkyModuleDataV1 O1 0 → h4HasLocalSkyModuleDataV1 O2 x2 →
    h4HasLocalSkyModuleDataV1 O1_B 0 → h4HasLocalSkyModuleDataV1 O2_B x2 →
    h4HasLocalSkyModuleDataV1 O1_C 0 → h4HasLocalSkyModuleDataV1 O2_C x2 →
    h4IsOpRefinementNear O1 O1_B r1B 0 → h4IsOpRefinementNear O2 O2_B r2B x2 →
    h4IsOpRefinementNear O1 O1_C r1C 0 → h4IsOpRefinementNear O2 O2_C r2C x2 →
    IsRootedOpPhysicalComparisonV1 O1_B O2_B rho E phi psi c2 B1 B2 →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
      rho E phi psi c2_C.affHom c2_C.spin →
    (∀ i j W_src W_tgt, OpCompModPair O1_C O2_C c2_C.affHom i j W_src W_tgt →
      ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c2_C.FMod i j v)) →
    c2_C.affHom.base = c2.affHom.base →
    (∀ a b, c2_C.FMod a b =
      O2.tauMod x2 (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘
        O1.tauMod 0 (r1B (p1B a)) (r1C a)) →
    (∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a)
        (O1_B.UY (p1B a) ∩ c2.affHom.Vsrc (p1B a))) →
    (∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b))) →
    (∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q 0 a b z) u →
      AtlasInChart O1_B.OY (O1_B.Q 0 a b z) (p1B u)) →
    (∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q x2 a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q x2 a b z) (p2B v)) →
    (∀ u v y, y ∈ c2_C.affHom.Vsrc u → AtlasInChart O2_C.OY (c2_C.affHom.f (u, y)) v →
      let y1B := O1.phiY (r1C u) (r1B (p1B u)) y
      AtlasInChart O2_B.OY (c2.affHom.f (p1B u, y1B)) (p2B v) ∧
      let y2B := atlasCoord O2_B.phiY (c2.affHom.f (p1B u, y1B)) (p2B v)
      atlasCoord O2_C.phiY (c2_C.affHom.f (u, y)) v = O2.phiY (r2B (p2B v)) (r2C v) y2B ∧
      c2_C.affHom.unit u v y =
        O2.cY (r2B (p2B v)) (r2C v) y2B * c2.affHom.unit (p1B u) (p2B v) y1B *
          O1.cY (r1C u) (r1B (p1B u)) y) →
    (∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C c2_C.affHom u v) (opCompDtgt O1_B O2_B c2.affHom (p1B u) (p2B v)) ∧
      ∀ q ∈ opCompDtgt O1_C O2_C c2_C.affHom u v,
        opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
          (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
          f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
            (opCompPhaseMap O1_C c2_C.affHom u v q)) →
    (∀ u, ∀ pt ∈ O1_C.modDom 0 u,
      ((O1_C.modPatch u).1 ≠ (O1_B.modPatch (p1B u)).1 → pt.1.1 ≠ 0) ∧
      ((O1_C.modPatch u).2 ≠ (O1_B.modPatch (p1B u)).2 → pt.1.2 ≠ 0)) →
    (∀ v, ∀ pt ∈ O2_C.modDom x2 v,
      ((O2_C.modPatch v).1 ≠ (O2_B.modPatch (p2B v)).1 → pt.1.1 ≠ 0) ∧
      ((O2_C.modPatch v).2 ≠ (O2_B.modPatch (p2B v)).2 → pt.1.2 ≠ 0)) →
    h4AnchoredEndpointRootV1 (C := oldS) r1A CsA →
    h4AnchoredEndpointRootV1 (C := oldT) r2A CtA →
    h4AnchoredEndpointRootV1 (C := oldS) r1B CsB →
    h4AnchoredEndpointRootV1 (C := oldT) r2B CtB →
    h4SameOriginalRootSliceV1 CsA Cs_C oldCS →
    h4SameOriginalRootSliceV1 CtA Ct_C oldCT →
    (∀ a, CsA.index (oldCS a) = r1C (Cs_C.index a)) →
    (∀ b, CtA.index (oldCT b) = r2C (Ct_C.index b)) →
    h4SameOriginalRootSliceV1 CsB B1 oldBS →
    h4SameOriginalRootSliceV1 CtB B2 oldBT →
    (∀ a, CsB.index (oldBS a) = r1B (B1.index a)) →
    (∀ b, CtB.index (oldBT b) = r2B (B2.index b)) →
    ∀ (R : H4RootedPhysicalSliceWindowV1 (h := c2_C.affHom) (k := c2_C.kOp) Cs_C (h2C0.symm ▸ Ct_C)),
      h4GluedSliceWindowSlitMarkComparisonV1 R c2_C.FMod

end ProjectiveTwistorEinsteinGerms.Cards

end
