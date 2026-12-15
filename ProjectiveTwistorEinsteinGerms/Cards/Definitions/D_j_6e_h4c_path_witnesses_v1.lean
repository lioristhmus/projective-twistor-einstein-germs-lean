module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Exact output of the eta bottom construction, kept separate so H4c's
assembly can consume it together with the independently constructed upper path. -/
def j6eH4cEtaBottomData (Λ : ℂ) {ι₁ κ₁ κ₂ α₁ β₁ β₂' : Type}
    [Fintype α₁] [Fintype β₁] [Fintype β₂']
    (O₁ : IndependentOperatorTuple ι₁) (Q₁ : IndependentOperatorTuple κ₁)
    (Q₂ : IndependentOperatorTuple κ₂)
    (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
    (oldQ₁ : H4OriginalRootAtEndpointV1 (α := β₁) Q₁ 0)
    (h_leg₁ : CalibratedAffineHom ι₁ κ₁)
    (L₁ : J6eFixedMarkLegData Λ O₁ Q₁)
    (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (h_can : CalibratedAffineHom κ₁ κ₂) (s : FullSpinGroup.Spin) (y₂ : MPt)
    (oldQ₂_y2 : H4OriginalRootAtEndpointV1 (α := β₂') Q₂ y₂) : Prop :=
    ∃ (m_c n_c : ℕ)
      (Q₁_c : IndependentOperatorTuple (Fin m_c))
      (Q₂_c : IndependentOperatorTuple (Fin n_c))
      (r1_c : Fin m_c → Fin L₁.n) (r2_c : Fin n_c → κ₂)
      (c_can : OpPhysicalComparison (Fin m_c) (Fin n_c))
      (m_bot n_bot : ℕ)
      (O₁_bot : IndependentOperatorTuple (Fin m_bot))
      (Q₂_bot : IndependentOperatorTuple (Fin n_bot))
      (p1_bot : Fin m_bot → Fin L₁.m) (p2_bot : Fin n_bot → Fin n_c)
      (mid_bot : Fin n_bot → Fin m_c)
      (h_from_botO : CalibratedAffineHom (Fin m_bot) ι₁)
      (h_to_botQ : CalibratedAffineHom κ₂ (Fin n_bot))
      (c_bot : OpPhysicalComparison (Fin m_bot) (Fin n_bot))
      (k_bot1 k_bot2 : ℕ)
      (Cs_bot : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_bot1) (fun _ : MPt => O₁_bot)
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_bot.modDom 0 a))
      (Ct_bot_y2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_bot2) (fun _ : MPt => Q₂_bot)
        (fun _ => y₂) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_bot.modDom y₂ b))
      (hBot0 : c_bot.affHom.base 0 = y₂),
      IsIndependentOperatorObjectV2 Λ Q₁_c ∧ IsIndependentOperatorObjectV2 Λ Q₂_c ∧
      IsOpFiniteRefinementV2 L₁.tgtObj Q₁_c r1_c ∧
      IsOpFiniteRefinementV2 Q₁ Q₁_c (L₁.tgtRef ∘ r1_c) ∧
      IsOpFiniteRefinementV2 Q₂ Q₂_c r2_c ∧
      j6eIsAnchoredRefLift Q₁ Q₂ Q₁_c Q₂_c (L₁.tgtRef ∘ r1_c) r2_c
        ρ₂ E₂ φ₂ ψ₂ h_can s y₂ oldQ₁ oldQ₂_y2 c_can ∧
      IsIndependentOperatorObjectV2 Λ O₁_bot ∧ IsIndependentOperatorObjectV2 Λ Q₂_bot ∧
      IsOpFiniteRefinementV2 L₁.srcObj O₁_bot p1_bot ∧
      IsOpFiniteRefinementV2 O₁ O₁_bot (L₁.srcRef ∘ p1_bot) ∧
      IsOpFiniteRefinementV2 Q₂_c Q₂_bot p2_bot ∧
      IsOpFiniteRefinementV2 Q₂ Q₂_bot (r2_c ∘ p2_bot) ∧
      h4HasLocalSkyModuleDataV1 Q₂_bot y₂ ∧
      h4IsOpRefinementNear Q₂ Q₂_bot (r2_c ∘ p2_bot) y₂ ∧
      h_from_botO.base = id ∧ h_from_botO.Vsrc = O₁_bot.UY ∧
      h_from_botO.f = (fun p => ((L₁.srcRef ∘ p1_bot) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O₁_bot) (opToCalibratedAffine O₁) h_from_botO ∧
      h_to_botQ.base = id ∧ h_to_botQ.Vtgt = Q₂_bot.UY ∧
      h_to_botQ.fInv = (fun p => ((r2_c ∘ p2_bot) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Q₂) (opToCalibratedAffine Q₂_bot) h_to_botQ ∧
      (∀ a b z j, AtlasInChart Q₂.OY (Q₂.Q y₂ a b z) j →
        atlasCoord Q₂.phiY (Q₂.Q y₂ a b z) j ∈ h_to_botQ.Vsrc j) ∧
      c_bot.affHom.base = (fun u => c_can.affHom.base (L₁.cTo.affHom.base u)) ∧
      c_bot.spin = s ∧
      j6eCompDomainGuard L₁.srcObj L₁.tgtObj L₁.cTo.affHom Q₁_c Q₂_c c_can.affHom
        O₁_bot Q₂_bot c_bot.affHom p1_bot (r1_c ∘ mid_bot) mid_bot p2_bot ∧
      (∀ a b, c_bot.kOp a b =
        c_can.kOp (mid_bot b) (p2_bot b) ∘ L₁.cTo.kOp (p1_bot a) (r1_c (mid_bot b))) ∧
      (∀ a1 a2 b1 b2, c_bot.TOp a1 a2 b1 b2 =
        j6CompUnit (c_can.kOp (mid_bot b1) (p2_bot b1))
          (L₁.cTo.TOp (p1_bot a1) (p1_bot a2) (r1_c (mid_bot b1)) (r1_c (mid_bot b2)))
          (c_can.TOp (mid_bot b1) (mid_bot b2) (p2_bot b1) (p2_bot b2))) ∧
      (∀ a b, c_bot.FMod a b =
        c_can.FMod (mid_bot b) (p2_bot b) ∘ L₁.cTo.FMod (p1_bot a) (r1_c (mid_bot b))) ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁_bot) (opToCalibratedAffine Q₂_bot)
        (c_bot.affHom, c_bot.spin)
        (h4CompAffHom (opToCalibratedAffine Q₂)
          (h4CompAffHom (opToCalibratedAffine O₁) h_from_botO
            (h4CompAffHom (opToCalibratedAffine Q₁) h_leg₁ h_can))
          h_to_botQ, s) ∧
      j6eRefRootSliceAnchoredTo (L₁.srcRef ∘ p1_bot) root₁ Cs_bot ∧
      j6eRefRootSliceAnchoredTo (r2_c ∘ p2_bot) oldQ₂_y2 Ct_bot_y2 ∧
      IsRootedOpPhysicalComparisonV1 O₁_bot Q₂_bot ρ₂ E₂ φ₂ ψ₂ c_bot Cs_bot (hBot0.symm ▸ Ct_bot_y2) ∧
      (∀ R : H4RootedPhysicalSliceWindowV1 (h := c_bot.affHom) (k := c_bot.kOp) Cs_bot (hBot0.symm ▸ Ct_bot_y2),
        h4GluedSliceWindowSlitMarkComparisonV1 R c_bot.FMod)

/-- The complete top witness of H4c, plus its normalized outer refinements used for the common comparator. -/
def j6eH4cEtaTopData
    (Λ : ℂ) {ι₁ ι₂ κ₂ α₁ α₂ β₂ : Type} [Fintype α₁] [Fintype α₂] [Fintype β₂]
    (O₁ : IndependentOperatorTuple ι₁) (O₂ : IndependentOperatorTuple ι₂)
    (Q₂ : IndependentOperatorTuple κ₂)
    (f : OpPhysicalComparison ι₁ ι₂)
    (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
    (oldO₂_x2 : H4OriginalRootAtEndpointV1 (α := α₂) O₂ (f.affHom.base 0))
    (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (h_leg₂ : CalibratedAffineHom ι₂ κ₂)
    (oldQ₂_y2 : H4OriginalRootAtEndpointV1 (α := β₂) Q₂ (h_leg₂.base (f.affHom.base 0)))
    (L₂ : J6eFixedMarkLegData Λ O₂ Q₂) : Prop :=
  let x₂ : MPt := f.affHom.base 0
  let y₂ : MPt := h_leg₂.base x₂
  let C_O₁ := opToCalibratedAffine O₁
  let C_O₂ := opToCalibratedAffine O₂
  let C_Q₂ := opToCalibratedAffine Q₂
  let O₂_pb := h4ReindexPointV1 L₂.srcObj f.affHom.base
  let g₂_pb : CalibratedAffineHom (Fin L₂.m) (Fin L₂.n) :=
    { L₂.cTo.affHom with base := fun u => L₂.cTo.affHom.base (f.affHom.base u) }
  ∃ (k_pb k_y2 : ℕ)
    (C₂_x2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_pb) (fun _ : MPt => L₂.srcObj)
      (fun _ => x₂) (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ L₂.srcObj.modDom x₂ j))
    (C₂_pb : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_pb) (fun _ : MPt => O₂_pb)
      (fun _ => (0 : MPt)) (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ O₂_pb.modDom 0 j))
    (C_Q₂_y2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_y2) (fun _ : MPt => L₂.tgtObj)
      (fun _ => g₂_pb.base 0) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ L₂.tgtObj.modDom (g₂_pb.base 0) b))
    (M₂ : h4HasSliceGluedModuleMapsV1 O₂_pb L₂.tgtObj g₂_pb L₂.cTo.kOp L₂.cTo.TOp C₂_pb C_Q₂_y2)
    (m_top n_top : ℕ)
    (O₁_top : IndependentOperatorTuple (Fin m_top))
    (Q₂_top : IndependentOperatorTuple (Fin n_top))
    (p1_top : Fin m_top → ι₁) (p2_top : Fin n_top → Fin L₂.n) (mid_top : Fin n_top → Fin L₂.m)
    (c_top : OpPhysicalComparison (Fin m_top) (Fin n_top))
    (k_top1 k_top2 : ℕ)
    (Cs_top : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_top1) (fun _ : MPt => O₁_top)
      (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_top.modDom 0 a))
    (Ct_top : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_top2) (fun _ : MPt => Q₂_top)
      (fun _ => c_top.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_top.modDom (c_top.affHom.base 0) b))
    (h_from_topO : CalibratedAffineHom (Fin m_top) ι₁)
    (h_to_topQ : CalibratedAffineHom κ₂ (Fin n_top))
    (hTop0 : c_top.affHom.base 0 = y₂),
    let FMod_L2_y2 := Classical.choose (Classical.choose_spec M₂)
    -- Tied recentered root atlases on L₂ and Top path properties
    (j6eRefRootSliceAnchoredTo L₂.srcRef oldO₂_x2 C₂_x2 ∧
     j6eTransportedRootAt C₂_x2 C₂_pb ∧
     (∃ hg0 : g₂_pb.base 0 = y₂,
       j6eRefRootSliceAnchoredTo L₂.tgtRef oldQ₂_y2 (hg0 ▸ C_Q₂_y2)) ∧
     IsIndependentOperatorObjectV2 Λ O₁_top ∧ IsIndependentOperatorObjectV2 Λ Q₂_top ∧
     IsOpFiniteRefinementV2 O₁ O₁_top p1_top ∧
     IsOpFiniteRefinementV2 L₂.tgtObj Q₂_top p2_top ∧
     IsOpFiniteRefinementV2 Q₂ Q₂_top (L₂.tgtRef ∘ p2_top) ∧
     h4HasLocalSkyModuleDataV1 L₂.srcObj x₂ ∧
     h4IsOpRefinementNear O₂ L₂.srcObj L₂.srcRef x₂ ∧
     h4HasLocalSkyModuleDataV1 L₂.tgtObj y₂ ∧
     h4IsOpRefinementNear Q₂ L₂.tgtObj L₂.tgtRef y₂ ∧
     h4HasLocalSkyModuleDataV1 Q₂_top y₂ ∧
     h4IsOpRefinementNear Q₂ Q₂_top (L₂.tgtRef ∘ p2_top) y₂ ∧
     c_top.affHom.base = (fun u => L₂.cTo.affHom.base (f.affHom.base u)) ∧
     c_top.spin = f.spin ∧
     j6eCompDomainGuard O₁ O₂ f.affHom L₂.srcObj L₂.tgtObj L₂.cTo.affHom
       O₁_top Q₂_top c_top.affHom p1_top (L₂.srcRef ∘ mid_top) mid_top p2_top ∧
     (∀ a b, c_top.kOp a b =
       L₂.cTo.kOp (mid_top b) (p2_top b) ∘ f.kOp (p1_top a) (L₂.srcRef (mid_top b))) ∧
     (∀ a1 a2 b1 b2, c_top.TOp a1 a2 b1 b2 =
       j6CompUnit (L₂.cTo.kOp (mid_top b1) (p2_top b1))
         (f.TOp (p1_top a1) (p1_top a2) (L₂.srcRef (mid_top b1)) (L₂.srcRef (mid_top b2)))
         (L₂.cTo.TOp (mid_top b1) (mid_top b2) (p2_top b1) (p2_top b2))) ∧
     (∀ a b, c_top.FMod a b =
       FMod_L2_y2 (mid_top b) (p2_top b) ∘ f.FMod (p1_top a) (L₂.srcRef (mid_top b))) ∧
     j6eRefRootSliceAnchoredTo p1_top root₁ Cs_top ∧
     (∃ htop0 : c_top.affHom.base 0 = y₂,
       j6eRefRootSliceAnchoredTo (L₂.tgtRef ∘ p2_top) oldQ₂_y2 (htop0 ▸ Ct_top)) ∧
     IsRootedOpPhysicalComparisonV1 O₁_top Q₂_top ρ₂ E₂ φ₂ ψ₂ c_top Cs_top Ct_top ∧
     (∀ R : H4RootedPhysicalSliceWindowV1 (h := c_top.affHom) (k := c_top.kOp) Cs_top Ct_top,
       h4GluedSliceWindowSlitMarkComparisonV1 R c_top.FMod)) ∧
    h_from_topO.base = id ∧ h_from_topO.Vsrc = O₁_top.UY ∧
    h_from_topO.f = (fun p => (p1_top p.1, p.2)) ∧
    IsCalibratedAffineComparison (opToCalibratedAffine O₁_top) C_O₁ h_from_topO ∧
    h_to_topQ.base = id ∧ h_to_topQ.Vtgt = Q₂_top.UY ∧
    h_to_topQ.fInv = (fun p => ((L₂.tgtRef ∘ p2_top) p.1, p.2)) ∧
    IsCalibratedAffineComparison C_Q₂ (opToCalibratedAffine Q₂_top) h_to_topQ ∧
    (∀ a b z j, AtlasInChart Q₂.OY (Q₂.Q y₂ a b z) j →
        atlasCoord Q₂.phiY (Q₂.Q y₂ a b z) j ∈ h_to_topQ.Vsrc j) ∧
    j6eRefRootSliceAnchoredTo (L₂.tgtRef ∘ p2_top) oldQ₂_y2
      (@Eq.rec MPt (c_top.affHom.base 0)
        (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_top2) (fun _ => Q₂_top) (fun _ => z)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_top.modDom (c_top.affHom.base 0) b))
        Ct_top y₂ hTop0) ∧
    CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁_top) (opToCalibratedAffine Q₂_top)
      (c_top.affHom, c_top.spin)
      (h4CompAffHom C_Q₂ (h4CompAffHom C_O₁ h_from_topO
        (h4CompAffHom C_O₂ f.affHom h_leg₂)) h_to_topQ, f.spin)


end ProjectiveTwistorEinsteinGerms.Cards

end
