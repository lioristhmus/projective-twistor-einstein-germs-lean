module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Given a moving rooted comparison and an anchored target refinement as in
J.6, choose a finite source refinement inside prescribed open sets containing
every source chart reading of the sky at zero. The same comparison retains
its base map, spin, literal operator and module restrictions, target phase
domain inclusion and both original root anchors. -/
def T_9_12_guarded_source_window_v1 : Prop :=
  ∀ {Λ : ℂ} {ι₀ κ₀ κ α₀ β₀ γ₁ δ₁ : Type}
      [Fintype κ] [Fintype α₀] [Fintype β₀] [Fintype γ₁] [Fintype δ₁] {m n₂ : ℕ}
      (O₁₀ : IndependentOperatorTuple ι₀) (O₂₀ : IndependentOperatorTuple κ₀)
      (O₁ : IndependentOperatorTuple (Fin m)) (O₂ : IndependentOperatorTuple κ)
      (O₂' : IndependentOperatorTuple (Fin n₂)) (b1 : Fin m → ι₀) (b2 : κ → κ₀) (r2 : Fin n₂ → κ)
      (h_to2 : CalibratedAffineHom κ (Fin n₂))
      (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
      (c : OpPhysicalComparison (Fin m) κ)
      (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁₀ 0)
      (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O₂₀ (c.affHom.base 0))
      {r1c : MPt → Fin m → H3ModQ → Prop} {r2c : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O₁) (fun _ => (0 : MPt)) r1c)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := δ₁) (fun _ => O₂)
        (fun _ => c.affHom.base 0) r2c)
      (W : Fin m → Set P9Pt),
      let C₁ := opToCalibratedAffine O₁
      let C₂ := opToCalibratedAffine O₂
      let x2 := c.affHom.base 0
      IsIndependentOperatorObjectV2 Λ O₁₀ → IsIndependentOperatorObjectV2 Λ O₂₀ →
      IsIndependentOperatorObjectV2 Λ O₁ → IsIndependentOperatorObjectV2 Λ O₂ →
      IsIndependentOperatorObjectV2 Λ O₂' →
      IsOpFiniteRefinementV2 O₁₀ O₁ b1 → IsOpFiniteRefinementV2 O₂₀ O₂ b2 →
      IsOpFiniteRefinementV2 O₂ O₂' r2 →
      h4HasLocalSkyModuleDataV1 O₂₀ x2 →
      h4HasLocalSkyModuleDataV1 O₂ x2 →
      h4HasLocalSkyModuleDataV1 O₂' x2 →
      h4IsOpRefinementNear O₂₀ O₂ b2 x2 →
      h4IsOpRefinementNear O₂ O₂' r2 x2 →
      h_to2.base = id → h_to2.Vtgt = O₂'.UY →
      h_to2.fInv = (fun p => (r2 p.1, p.2)) →
      IsCalibratedAffineComparison C₂ (opToCalibratedAffine O₂') h_to2 →
      (∀ a b z j, AtlasInChart O₂.OY (O₂.Q x2 a b z) j →
        atlasCoord O₂.phiY (O₂.Q x2 a b z) j ∈ h_to2.Vsrc j) →
      j6eRefRootSliceAnchoredTo b1 oldS Cs →
      j6eRefRootSliceAnchoredTo b2 oldT Ct →
      IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ E φ ψ c Cs Ct →
      ((∀ i, IsOpen (W i) ∧ W i ⊆ O₁.UY i) ∧
       (∀ a b z i, AtlasInChart O₁.OY (O₁.Q 0 a b z) i →
         atlasCoord O₁.phiY (O₁.Q 0 a b z) i ∈ W i)) →
      ∃ (mE : ℕ)
        (O₁_E : IndependentOperatorTuple (Fin mE))
        (r1 : Fin mE → Fin m)
        (h_from1 : CalibratedAffineHom (Fin mE) (Fin m))
        (c_E : OpPhysicalComparison (Fin mE) (Fin n₂))
        (kE1 kE2 : ℕ)
        (Cs_E : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE1) (fun _ => O₁_E)
          (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_E.modDom 0 a))
        (Ct_E : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE2) (fun _ => O₂')
          (fun _ => x2) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom x2 b))
        (hcE0 : c_E.affHom.base 0 = x2),
        IsIndependentOperatorObjectV2 Λ O₁_E ∧
        IsOpFiniteRefinementV2 O₁ O₁_E r1 ∧
        h_from1.base = id ∧ h_from1.Vsrc = O₁_E.UY ∧
        h_from1.f = (fun p => (r1 p.1, p.2)) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O₁_E) C₁ h_from1 ∧
        c_E.affHom.base = c.affHom.base ∧
        c_E.spin = c.spin ∧
        (∀ a b, c_E.kOp a b = c.kOp (r1 a) (r2 b)) ∧
        (∀ a1 a2 b1 b2, c_E.TOp a1 a2 b1 b2 = c.TOp (r1 a1) (r1 a2) (r2 b1) (r2 b2)) ∧
        (∀ a b, c_E.FMod a b = c.FMod (r1 a) (r2 b)) ∧
        (∀ a b, opCompDtgt O₁_E O₂' c_E.affHom a b ⊆ opCompDtgt O₁ O₂ c.affHom (r1 a) (r2 b)) ∧
        CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁_E) (opToCalibratedAffine O₂')
          (c_E.affHom, c_E.spin)
          (h4CompAffHom C₂ (h4CompAffHom C₁ h_from1 c.affHom) h_to2, c.spin) ∧
        j6eRefRootSliceAnchoredTo (b1 ∘ r1) oldS Cs_E ∧
        j6eRefRootSliceAnchoredTo (b2 ∘ r2) oldT Ct_E ∧
        h4RootSliceStandardAtV1 Cs_E ∧ h4RootSliceStandardAtV1 Ct_E ∧
        Cs_E.flat 0 ((false, false), false) f1CalibratedConePt = O₁_E.coneFrame 0 ∧
        Ct_E.flat x2 ((false, false), false) f1CalibratedConePt = O₂'.coneFrame x2 ∧
        IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_E Cs_E (hcE0.symm ▸ Ct_E) ∧
        (∀ a, O₁_E.UY a ⊆ W (r1 a))

end ProjectiveTwistorEinsteinGerms.Cards

end
