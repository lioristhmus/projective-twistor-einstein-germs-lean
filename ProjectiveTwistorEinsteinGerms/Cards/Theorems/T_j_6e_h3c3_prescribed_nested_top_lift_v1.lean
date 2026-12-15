module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The first lift in the upper path of the two-choice transport square.
An actual moving physical arrow into the intermediate target is lifted into
the prescribed open cover, keeping its spin and its affine germ *into that
intermediate*. The same operator arrow also carries a target root directly
anchored in the ambient target along the composed index map. These data do
not assert the upper composite or its later germ comparison in the ambient. -/
def T_j_6e_h3c3_prescribed_nested_top_lift_v1 : Prop :=
  ∀ {Λ : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β] {m_mid : ℕ}
    (Q₁₁ : IndependentOperatorTuple ι) (Q₁₂ : IndependentOperatorTuple κ)
    (M : IndependentOperatorTuple (Fin m_mid)) (b : Fin m_mid → κ)
    (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (h : CalibratedAffineHom ι (Fin m_mid)) (s : FullSpinGroup.Spin)
    (oldS : H4OriginalRootAtEndpointV1 (α := α) Q₁₁ 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β) Q₁₂ (h.base 0))
    (V : Fin m_mid → Set P9Pt),
    let x₂ := h.base 0
    IsIndependentOperatorObjectV2 Λ Q₁₁ →
    IsIndependentOperatorObjectV2 Λ Q₁₂ →
    IsIndependentOperatorObjectV2 Λ M →
    IsOpFiniteRefinementV2 Q₁₂ M b →
    h4IsOpRefinementNear Q₁₂ M b x₂ →
    h4HasLocalSkyModuleDataV1 Q₁₂ x₂ →
    h4HasLocalSkyModuleDataV1 M x₂ →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q₁₁) (opToCalibratedAffine M) ρ E φ ψ h s →
    (∀ j, IsOpen (V j)) → (∀ j, V j ⊆ M.UY j) →
    h4c2c_chartsCoverSky M 0 id V → h4c2c_chartsCoverSky M x₂ id V →
    (∀ᶠ u in 𝓝 x₂, h4MovingAffineClockAtV1 M u) →
    (∃ (W : Set MPt) (f : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
      W ∈ 𝓝 x₂ ∧ IsOpen W ∧
      (∀ x ∈ W, f1IsConeLocalSystemIso (M.coneLocSys x) f1TrivialConeLocalSystem (f x) ∧
        f x ((false, false), false) f1CalibratedConePt = M.coneFrame x ∧ M.coneFrame x ≠ 0) ∧
      ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f x I z) W) →
    ∃ (m n : ℕ) (A : IndependentOperatorTuple (Fin m)) (B : IndependentOperatorTuple (Fin n))
      (r1 : Fin m → ι) (r2 : Fin n → Fin m_mid)
      (h_from : CalibratedAffineHom (Fin m) ι) (h_to : CalibratedAffineHom (Fin m_mid) (Fin n))
      (c : OpPhysicalComparison (Fin m) (Fin n))
      (kS kT : ℕ)
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kS) (fun _ : MPt => A)
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ A.modDom 0 a))
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT) (fun _ : MPt => B)
        (fun _ => x₂) (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ B.modDom x₂ j))
      (hc0 : c.affHom.base 0 = x₂),
      IsIndependentOperatorObjectV2 Λ A ∧ IsIndependentOperatorObjectV2 Λ B ∧
      IsOpFiniteRefinementV2 Q₁₁ A r1 ∧ IsOpFiniteRefinementV2 M B r2 ∧
      IsOpFiniteRefinementV2 Q₁₂ B (b ∘ r2) ∧
      h4HasLocalSkyModuleDataV1 B x₂ ∧ h4IsOpRefinementNear M B r2 x₂ ∧
      h4IsOpRefinementNear Q₁₂ B (b ∘ r2) x₂ ∧
      (∀ j, B.UY j ⊆ V (r2 j)) ∧
      (∀ i j, B.phiY i j = M.phiY (r2 i) (r2 j)) ∧
      (∀ i j, B.OY i j =
        {y ∈ M.OY (r2 i) (r2 j) | y ∈ B.UY i ∧ M.phiY (r2 i) (r2 j) y ∈ B.UY j}) ∧
      h_from.base = id ∧ h_from.Vsrc = A.UY ∧ h_from.f = (fun p => (r1 p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine A) (opToCalibratedAffine Q₁₁) h_from ∧
      h_to.base = id ∧ h_to.Vtgt = B.UY ∧ h_to.fInv = (fun p => (r2 p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine M) (opToCalibratedAffine B) h_to ∧
      (∀ a b' z j, AtlasInChart M.OY (M.Q x₂ a b' z) j →
        atlasCoord M.phiY (M.Q x₂ a b' z) j ∈ h_to.Vsrc j) ∧
      c.affHom.base = h.base ∧ c.spin = s ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine A) (opToCalibratedAffine B)
        (c.affHom, c.spin)
        (h4CompAffHom (opToCalibratedAffine M)
          (h4CompAffHom (opToCalibratedAffine Q₁₁) h_from h) h_to, s) ∧
      j6eRefRootSliceAnchoredTo r1 oldS Cs ∧
      j6eRefRootSliceAnchoredTo (b ∘ r2) oldT Ct ∧
      h4RootSliceStandardAtV1 Cs ∧ h4RootSliceStandardAtV1 Ct ∧
      IsRootedOpPhysicalComparisonV1 A B ρ E φ ψ c Cs (hc0.symm ▸ Ct)

end ProjectiveTwistorEinsteinGerms.Cards

end
