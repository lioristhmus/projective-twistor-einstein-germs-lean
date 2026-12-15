module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Exact final common-refinement tail of H3d, conditional only on the supplied
actual live top and bottom arrows and their witnessed ambient affine pins.
The endpoint maps r1t,r3t,r1b,r3b are the composites of the incoming branch
indices to the original O₁,Q₃. Neither branch is chosen by this comparison.
The two final rooted arrows include both actual triple-overlap descents. -/
def T_j_6e_h3d_exact_final_common_refinement_v1 : Prop :=
  ∀ (Λ : ℂ) {ι κ α₀ β₀ αt βt αb βb : Type}
    [Fintype α₀] [Fintype β₀] [Fintype αt] [Fintype βt] [Fintype αb] [Fintype βb]
    {mt nt mb nb : ℕ}
    (O₁ : IndependentOperatorTuple ι) (Q₃ : IndependentOperatorTuple κ)
    (O₁t : IndependentOperatorTuple (Fin mt)) (Q₃t : IndependentOperatorTuple (Fin nt))
    (O₁b : IndependentOperatorTuple (Fin mb)) (Q₃b : IndependentOperatorTuple (Fin nb))
    (r1t : Fin mt → ι) (r3t : Fin nt → κ) (r1b : Fin mb → ι) (r3b : Fin nb → κ)
    (fromTop : CalibratedAffineHom (Fin mt) ι) (toTop : CalibratedAffineHom κ (Fin nt))
    (fromBot : CalibratedAffineHom (Fin mb) ι) (toBot : CalibratedAffineHom κ (Fin nb))
    (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (K : FullSpinGroup.Spin) (hTop hBot : CalibratedAffineHom ι κ)
    (cTop : OpPhysicalComparison (Fin mt) (Fin nt))
    (cBot : OpPhysicalComparison (Fin mb) (Fin nb))
    (x₃ : MPt) (_hTopBase0 : hTop.base 0 = x₃)
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁ 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) Q₃ x₃)
    {rST : MPt → Fin mt → H3ModQ → Prop} {rTT : MPt → Fin nt → H3ModQ → Prop}
    {rSB : MPt → Fin mb → H3ModQ → Prop} {rTB : MPt → Fin nb → H3ModQ → Prop}
    (ST : H1SlitProjectiveCalibrationAtlasV1 (α := αt) (fun _ => O₁t) (fun _ => (0 : MPt)) rST)
    (TT : H1SlitProjectiveCalibrationAtlasV1 (α := βt) (fun _ => Q₃t) (fun _ => cTop.affHom.base 0) rTT)
    (SB : H1SlitProjectiveCalibrationAtlasV1 (α := αb) (fun _ => O₁b) (fun _ => (0 : MPt)) rSB)
    (TB : H1SlitProjectiveCalibrationAtlasV1 (α := βb) (fun _ => Q₃b) (fun _ => cBot.affHom.base 0) rTB)
    (ht0 : cTop.affHom.base 0 = x₃) (hb0 : cBot.affHom.base 0 = x₃),
    let C₁ := opToCalibratedAffine O₁
    let C₃ := opToCalibratedAffine Q₃
    IsIndependentOperatorObjectV2 Λ O₁ → IsIndependentOperatorObjectV2 Λ Q₃ →
    IsIndependentOperatorObjectV2 Λ O₁t → IsIndependentOperatorObjectV2 Λ Q₃t →
    IsIndependentOperatorObjectV2 Λ O₁b → IsIndependentOperatorObjectV2 Λ Q₃b →
    h4HasLocalSkyModuleDataV1 Q₃ x₃ →
    (∀ᶠ u in 𝓝 x₃, h4MovingAffineClockAtV1 Q₃ u) →
    IsOpFiniteRefinementV2 O₁ O₁t r1t → IsOpFiniteRefinementV2 Q₃ Q₃t r3t →
    IsOpFiniteRefinementV2 O₁ O₁b r1b → IsOpFiniteRefinementV2 Q₃ Q₃b r3b →
    h4HasLocalSkyModuleDataV1 Q₃t x₃ → h4HasLocalSkyModuleDataV1 Q₃b x₃ →
    h4IsOpRefinementNear Q₃ Q₃t r3t x₃ → h4IsOpRefinementNear Q₃ Q₃b r3b x₃ →
    fromTop.base = id → fromTop.Vsrc = O₁t.UY → fromTop.f = (fun p => (r1t p.1, p.2)) →
    IsCalibratedAffineComparison (opToCalibratedAffine O₁t) C₁ fromTop →
    toTop.base = id → toTop.Vtgt = Q₃t.UY → toTop.fInv = (fun p => (r3t p.1, p.2)) →
    IsCalibratedAffineComparison C₃ (opToCalibratedAffine Q₃t) toTop →
    (∀ a b z j, AtlasInChart Q₃.OY (Q₃.Q x₃ a b z) j →
      atlasCoord Q₃.phiY (Q₃.Q x₃ a b z) j ∈ toTop.Vsrc j) →
    fromBot.base = id → fromBot.Vsrc = O₁b.UY → fromBot.f = (fun p => (r1b p.1, p.2)) →
    IsCalibratedAffineComparison (opToCalibratedAffine O₁b) C₁ fromBot →
    toBot.base = id → toBot.Vtgt = Q₃b.UY → toBot.fInv = (fun p => (r3b p.1, p.2)) →
    IsCalibratedAffineComparison C₃ (opToCalibratedAffine Q₃b) toBot →
    (∀ a b z j, AtlasInChart Q₃.OY (Q₃.Q x₃ a b z) j →
      atlasCoord Q₃.phiY (Q₃.Q x₃ a b z) j ∈ toBot.Vsrc j) →
    cTop.spin = K → cBot.spin = K →
    IsCalibratedAffinePhysicalArrow C₁ C₃ ρ E φ ψ hTop K →
    IsCalibratedAffinePhysicalArrow C₁ C₃ ρ E φ ψ hBot K →
    CalibratedAffinePhysicalArrowGermEq C₁ C₃ (hTop, K) (hBot, K) →
    CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁t) (opToCalibratedAffine Q₃t)
      cTop.affHom (h4CompAffHom C₃ (h4CompAffHom C₁ fromTop hTop) toTop) →
    CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁b) (opToCalibratedAffine Q₃b)
      cBot.affHom (h4CompAffHom C₃ (h4CompAffHom C₁ fromBot hBot) toBot) →
    j6eRefRootSliceAnchoredTo r1t oldS ST → j6eRefRootSliceAnchoredTo r3t oldT (ht0 ▸ TT) →
    j6eRefRootSliceAnchoredTo r1b oldS SB → j6eRefRootSliceAnchoredTo r3b oldT (hb0 ▸ TB) →
    IsRootedOpPhysicalComparisonV1 O₁t Q₃t ρ E φ ψ cTop ST TT →
    IsRootedOpPhysicalComparisonV1 O₁b Q₃b ρ E φ ψ cBot SB TB →
    ∃ (mC nC : ℕ)
      (O₁_C : IndependentOperatorTuple (Fin mC))
      (Q₃_C : IndependentOperatorTuple (Fin nC))
      (q1_top : Fin mC → Fin mt) (q3_top : Fin nC → Fin nt)
      (q1_bot : Fin mC → Fin mb) (q3_bot : Fin nC → Fin nb)
      (c_top_C c_bot_C : OpPhysicalComparison (Fin mC) (Fin nC))
      (kC1 kC3 : ℕ)
      (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kC1) (fun _ : MPt => O₁_C)
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_C.modDom 0 a))
      (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kC3) (fun _ : MPt => Q₃_C)
        (fun _ => x₃) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₃_C.modDom x₃ b))
      (hTopC0 : c_top_C.affHom.base 0 = x₃) (hBotC0 : c_bot_C.affHom.base 0 = x₃),
      IsIndependentOperatorObjectV2 Λ O₁_C ∧ IsIndependentOperatorObjectV2 Λ Q₃_C ∧
      IsOpFiniteRefinementV2 O₁t O₁_C q1_top ∧
      IsOpFiniteRefinementV2 Q₃t Q₃_C q3_top ∧
      IsOpFiniteRefinementV2 O₁ O₁_C (r1t ∘ q1_top) ∧
      IsOpFiniteRefinementV2 Q₃ Q₃_C (r3t ∘ q3_top) ∧
      h4HasLocalSkyModuleDataV1 Q₃_C x₃ ∧
      h4IsOpRefinementNear Q₃ Q₃_C (r3t ∘ q3_top) x₃ ∧
      c_top_C.spin = K ∧ c_bot_C.spin = K ∧
      c_top_C.affHom.base = cTop.affHom.base ∧
      c_bot_C.affHom.base = cBot.affHom.base ∧
      (∀ a b, opCompDtgt O₁_C Q₃_C c_top_C.affHom a b ⊆
        opCompDtgt O₁t Q₃t cTop.affHom (q1_top a) (q3_top b)) ∧
      (∀ a b, c_top_C.kOp a b = cTop.kOp (q1_top a) (q3_top b)) ∧
      (∀ a1 a2 b1 b2, c_top_C.TOp a1 a2 b1 b2 =
        cTop.TOp (q1_top a1) (q1_top a2) (q3_top b1) (q3_top b2)) ∧
      (∀ a b, c_top_C.FMod a b = cTop.FMod (q1_top a) (q3_top b)) ∧
      j6eChartChangeDomainGuard O₁ Q₃ O₁b Q₃b cBot.affHom O₁_C Q₃_C c_bot_C.affHom
        (r1t ∘ q1_top) (r1b ∘ q1_bot) (r3t ∘ q3_top) (r3b ∘ q3_bot) q1_bot q3_bot ∧
      (∀ a b, c_bot_C.kOp a b =
        Q₃.phiOp (r3t (q3_top b)) (r3b (q3_bot b)) ∘ cBot.kOp (q1_bot a) (q3_bot b) ∘
          O₁.phiOp (r1b (q1_bot a)) (r1t (q1_top a))) ∧
      (∀ a1 a2 b1 b2, c_bot_C.TOp a1 a2 b1 b2 =
        j6eChartChangeTOp O₁ Q₃ cBot
          (r1t (q1_top a1)) (r1t (q1_top a2)) (r1b (q1_bot a1)) (r1b (q1_bot a2))
          (r3t (q3_top b1)) (r3t (q3_top b2)) (r3b (q3_bot b1)) (r3b (q3_bot b2))
          (q1_bot a1) (q1_bot a2) (q3_bot b1) (q3_bot b2)) ∧
      (∀ a b, c_bot_C.FMod a b =
        Q₃.tauMod x₃ (r3t (q3_top b)) (r3b (q3_bot b)) ∘ cBot.FMod (q1_bot a) (q3_bot b) ∘
          O₁.tauMod 0 (r1b (q1_bot a)) (r1t (q1_top a))) ∧
      j6eRefRootSliceAnchoredTo (r1t ∘ q1_top) oldS Cs_C ∧
      j6eRefRootSliceAnchoredTo (r3t ∘ q3_top) oldT Ct_C ∧
      IsRootedOpPhysicalComparisonV1 O₁_C Q₃_C ρ E φ ψ c_top_C Cs_C (hTopC0.symm ▸ Ct_C) ∧
      IsRootedOpPhysicalComparisonV1 O₁_C Q₃_C ρ E φ ψ c_bot_C Cs_C (hBotC0.symm ▸ Ct_C) ∧
      j6eUniqueCompIsoWithShadow O₁_C Q₃_C c_top_C c_bot_C ∧
      (∀ c_cen : OpPhysicalComparison (Fin mC) (Fin nC),
        c_cen.spin = FullSpinGroup.central * K →
        ¬ OpPhysicalHomEquivV2 O₁_C Q₃_C c_top_C c_cen ∧
        ¬ OpPhysicalHomEquivV2 O₁_C Q₃_C c_bot_C c_cen)

end ProjectiveTwistorEinsteinGerms.Cards

end
