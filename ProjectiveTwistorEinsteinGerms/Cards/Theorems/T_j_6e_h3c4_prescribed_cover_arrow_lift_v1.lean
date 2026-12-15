module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# S4 Helper H3c4: Prescribed-Target-Cover Unconditional Arrow Lift
(`T_j_6e_h3c4_prescribed_cover_arrow_lift_v1`)

Pure statement helper card (imports ONLY `D_j_6e_shared_beta_v1`, single public `Prop`,
`set_option autoImplicit false`). Same as `T_h_4c2c_unconditional_arrow_lift_v1`, except that the
target charts are prescribed: for open `V j ⊆ O2.UY j` covering the sky of `O2` at `0` and at
`h.base 0`, the lifted target refinement `O2'` has every chart inside `V (ref2 b)`, the parent
transition maps, and exactly the induced overlaps
`O2'.OY a b = {y ∈ O2.OY (ref2 a) (ref2 b) | y ∈ O2'.UY a ∧ O2.phiY (ref2 a) (ref2 b) y ∈ O2'.UY b}`.
Used by `h3c3` (Clause 1b) to lift `h_CanRf₁` into a refinement of `tauLeg₂.srcObj` inside
`tauLeg₂.cTo.affHom.Vsrc`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/-- S4 Helper H3c4: unconditional moving full-spin arrow lift with prescribed target cover and
induced target overlaps. -/
def T_j_6e_h3c4_prescribed_cover_arrow_lift_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin)
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 (h.base 0))
    (V : κ → Set P9Pt),
    let C1 := opToCalibratedAffine O1
    let C2 := opToCalibratedAffine O2
    let x2 := h.base 0
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h A →
    (∀ j, IsOpen (V j)) → (∀ j, V j ⊆ O2.UY j) →
    h4c2c_chartsCoverSky O2 0 id V → h4c2c_chartsCoverSky O2 x2 id V →
    h4HasLocalSkyModuleDataV1 O2 x2 →
    (∀ᶠ u in 𝓝 x2, h4MovingAffineClockAtV1 O2 u) →
    (∃ (W2 : Set MPt) (f₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
      W2 ∈ 𝓝 x2 ∧ IsOpen W2 ∧
      (∀ x ∈ W2, f1IsConeLocalSystemIso (O2.coneLocSys x) f1TrivialConeLocalSystem (f₂ x) ∧
        f₂ x ((false, false), false) f1CalibratedConePt = O2.coneFrame x ∧
        O2.coneFrame x ≠ 0) ∧
      ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂ x I z) W2) →
    ∃ (m n : ℕ)
      (O1' : IndependentOperatorTuple (Fin m)) (O2' : IndependentOperatorTuple (Fin n))
      (ref1 : Fin m → ι) (ref2 : Fin n → κ)
      (h_from1 : CalibratedAffineHom (Fin m) ι) (h_to2 : CalibratedAffineHom κ (Fin n))
      (comp : OpPhysicalComparison (Fin m) (Fin n))
      (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
      letI := fγ
      letI := fδ
      let keepS : MPt → ι → H3ModQ → Prop := fun _ i q =>
        (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i
      let keepT : MPt → κ → H3ModQ → Prop := fun _ j q =>
        (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j
      let keep1 : MPt → Fin m → H3ModQ → Prop := fun _ a q =>
        ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
      let keep2 : MPt → Fin n → H3ModQ → Prop := fun _ b q =>
        ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b
      ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin m × α₀) (fun _ => O1)
          (fun _ => (0 : MPt)) keepS)
        (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × β₀) (fun _ => O2)
          (fun _ => x2) keepT)
        (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt))
          keep1)
        (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2) keep2)
        (old1 : γ → Fin m × α₀) (old2 : δ → Fin n × β₀)
        (hc0 : comp.affHom.base 0 = x2),
        IsIndependentOperatorObjectV2 Lam O1' ∧ IsIndependentOperatorObjectV2 Lam O2' ∧
        IsOpFiniteRefinementV2 O1 O1' ref1 ∧ IsOpFiniteRefinementV2 O2 O2' ref2 ∧
        (∀ b, O2'.UY b ⊆ V (ref2 b)) ∧
        (∀ a b, O2'.phiY a b = O2.phiY (ref2 a) (ref2 b)) ∧
        (∀ a b, O2'.OY a b =
          {y ∈ O2.OY (ref2 a) (ref2 b) | y ∈ O2'.UY a ∧ O2.phiY (ref2 a) (ref2 b) y ∈ O2'.UY b}) ∧
        h4HasLocalSkyModuleDataV1 O2' x2 ∧
        h4IsOpRefinementNear O2 O2' ref2 x2 ∧
        h_from1.base = id ∧ h_from1.Vsrc = O1'.UY ∧
        h_from1.f = (fun p => (ref1 p.1, p.2)) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O1') C1 h_from1 ∧
        h_to2.base = id ∧ h_to2.Vtgt = O2'.UY ∧
        h_to2.fInv = (fun p => (ref2 p.1, p.2)) ∧
        IsCalibratedAffineComparison C2 (opToCalibratedAffine O2') h_to2 ∧
        (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
          atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2.Vsrc j) ∧
        comp.affHom.base = h.base ∧ comp.spin = A ∧
        CalibratedAffinePhysicalArrowGermEq
          (opToCalibratedAffine O1') (opToCalibratedAffine O2')
          (comp.affHom, comp.spin)
          (h4CompAffHom C2 (h4CompAffHom C1 h_from1 h) h_to2, A) ∧
        h4AnchoredEndpointRootV1 (C := oldS) ref1 Cs ∧
        h4AnchoredEndpointRootV1 (C := oldT) ref2 Ct ∧
        (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
        (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
        (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
        h4SameOriginalRootSliceV1 Cs N1 old1 ∧ h4SameOriginalRootSliceV1 Ct N2 old2 ∧
        IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi comp N1 (hc0.symm ▸ N2)

end ProjectiveTwistorEinsteinGerms.Cards

end
