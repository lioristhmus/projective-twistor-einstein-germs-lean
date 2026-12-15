module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1


@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Two specified rooted representatives on an actual common cover.
The first one is restricted and the second one is moved by the displayed
chart changes. The normalized comparison on this cover is unique as a
germ, with its full-spin shadow and the central alternative separated. -/
def J6eNormalizedRefinementIso (Λ : ℂ) {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
    {mt nt mb nb : ℕ}
    (O₁ : IndependentOperatorTuple ι) (Q₃ : IndependentOperatorTuple κ)
    (O₁t : IndependentOperatorTuple (Fin mt)) (Q₃t : IndependentOperatorTuple (Fin nt))
    (O₁b : IndependentOperatorTuple (Fin mb)) (Q₃b : IndependentOperatorTuple (Fin nb))
    (r1t : Fin mt → ι) (r3t : Fin nt → κ) (r1b : Fin mb → ι) (r3b : Fin nb → κ)
    (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (K : FullSpinGroup.Spin)
    (cTop : OpPhysicalComparison (Fin mt) (Fin nt))
    (cBot : OpPhysicalComparison (Fin mb) (Fin nb))
    (x₃ : MPt)
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁ 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) Q₃ x₃) : Prop :=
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

/-- Compare the displayed representative with every anchored realization
of its physical affine germ, including any other parenthesization realized
on a different finite cover with these same endpoint roots and spin. -/
def J6eAllAnchoredComparisons (Λ : ℂ) {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
    {mt nt : ℕ}
    (O₁ : IndependentOperatorTuple ι) (Q₃ : IndependentOperatorTuple κ)
    (O₁t : IndependentOperatorTuple (Fin mt)) (Q₃t : IndependentOperatorTuple (Fin nt))
    (r1t : Fin mt → ι) (r3t : Fin nt → κ)
    (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (K : FullSpinGroup.Spin) (hTop : CalibratedAffineHom ι κ)
    (cTop : OpPhysicalComparison (Fin mt) (Fin nt))
    (x₃ : MPt)
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁ 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) Q₃ x₃) : Prop :=
  ∀ {mb nb : ℕ} (O₁b : IndependentOperatorTuple (Fin mb)) (Q₃b : IndependentOperatorTuple (Fin nb))
    (r1b : Fin mb → ι) (r3b : Fin nb → κ) (hBot : CalibratedAffineHom ι κ)
    (cBot : OpPhysicalComparison (Fin mb) (Fin nb)),
    IsIndependentOperatorObjectV2 Λ O₁b → IsIndependentOperatorObjectV2 Λ Q₃b →
    IsOpFiniteRefinementV2 O₁ O₁b r1b → IsOpFiniteRefinementV2 Q₃ Q₃b r3b →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine Q₃)
      ρ E φ ψ hBot K →
    CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine Q₃)
      (hTop, K) (hBot, K) →
    j6eIsAnchoredRefLift O₁ Q₃ O₁b Q₃b r1b r3b ρ E φ ψ hBot K x₃ oldS oldT cBot →
    J6eNormalizedRefinementIso Λ O₁ Q₃ O₁t Q₃t O₁b Q₃b r1t r3t r1b r3b
      ρ E φ ψ K cTop cBot x₃ oldS oldT

/-- Transfer the actual S2 representative of gf to a lift into the
prescribed source of the chosen terminal leg. Display the comparison
between those lifts and the literal operator, unit and module formulas
for postcomposition by this leg on the moving slice. -/
def J6eNormalizedUpper (Λ : ℂ) {ι₁₁ ι₁₂ α₁ α₂ β₂ : Type}
    [Fintype α₁] [Fintype α₂] [Fintype β₂] {n₂₂ m n m_tr1 n_tr1 : ℕ}
    (Q₁₁ : IndependentOperatorTuple ι₁₁) (Q₁₂ : IndependentOperatorTuple ι₁₂)
    (Q₂₂ : IndependentOperatorTuple (Fin n₂₂))
    (old₁₁ : H4OriginalRootAtEndpointV1 (α := α₁) Q₁₁ 0)
    (x₂ : MPt)
    (old₁₂ : H4OriginalRootAtEndpointV1 (α := α₂) Q₁₂ x₂)
    (old₂₂ : H4OriginalRootAtEndpointV1 (α := β₂) Q₂₂ x₂)
    (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (s : FullSpinGroup.Spin) (h_CanRf₁ : CalibratedAffineHom ι₁₁ ι₁₂)
    (tauLeg₂ : J6eFixedMarkLegData Λ Q₁₂ Q₂₂)
    (A : IndependentOperatorTuple (Fin m)) (B : IndependentOperatorTuple (Fin n))
    (p : Fin m → ι₁₁) (q : Fin n → ι₁₂) (c : OpPhysicalComparison (Fin m) (Fin n))
    (Q₁₁_top : IndependentOperatorTuple (Fin m_tr1)) (Q₂₂_top : IndependentOperatorTuple (Fin n_tr1))
    (rt : Fin m_tr1 → ι₁₁) (st : Fin n_tr1 → Fin n₂₂)
    (c_tr_top : OpPhysicalComparison (Fin m_tr1) (Fin n_tr1)) : Prop :=
    ∃ (m₁ n₁ : ℕ)
    (Q₁₁' : IndependentOperatorTuple (Fin m₁))
    (Q₁₂' : IndependentOperatorTuple (Fin n₁))
    (r1₁ : Fin m₁ → ι₁₁) (r2₁ : Fin n₁ → Fin tauLeg₂.m)
    (c_CanRf₁ : OpPhysicalComparison (Fin m₁) (Fin n₁))
    (h_tau2_r : CalibratedAffineHom (Fin n₁) (Fin tauLeg₂.n))
    (k_tr_pb k_tr_x2 : ℕ)
    (C_tr_x2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_pb) (fun _ : MPt => Q₁₂')
      (fun _ => c_CanRf₁.affHom.base 0)
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁₂'.modDom (c_CanRf₁.affHom.base 0) j))
    (C_tr_pb : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_pb)
      (fun _ : MPt => h4ReindexPointV1 Q₁₂' c_CanRf₁.affHom.base)
      (fun _ => (0 : MPt))
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈
        (h4ReindexPointV1 Q₁₂' c_CanRf₁.affHom.base).modDom 0 j))
    (C_tr_tgt : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_x2)
      (fun _ : MPt => tauLeg₂.tgtObj)
      (fun _ => h_tau2_r.base (c_CanRf₁.affHom.base 0))
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈
        tauLeg₂.tgtObj.modDom (h_tau2_r.base (c_CanRf₁.affHom.base 0)) b))
    (M_tr : h4HasSliceGluedModuleMapsV1
      (h4ReindexPointV1 Q₁₂' c_CanRf₁.affHom.base) tauLeg₂.tgtObj
      { h_tau2_r with base := fun u => h_tau2_r.base (c_CanRf₁.affHom.base u) }
      (fun u b => tauLeg₂.cTo.kOp (r2₁ u) b)
      (fun u1 u2 b1 b2 => tauLeg₂.cTo.TOp (r2₁ u1) (r2₁ u2) b1 b2)
      C_tr_pb C_tr_tgt)
    (p1_tr : Fin m_tr1 → Fin m₁) (p2_tr : Fin n_tr1 → Fin tauLeg₂.n)
    (mid_tr : Fin n_tr1 → Fin n₁)
    (k_tr_t1 k_tr_t2 : ℕ)
    (Cs_tr_top : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_t1) (fun _ : MPt => Q₁₁_top)
      (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁₁_top.modDom 0 a))
    (Ct_tr_top : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_t2) (fun _ : MPt => Q₂₂_top)
      (fun _ => c_tr_top.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂₂_top.modDom (c_tr_top.affHom.base 0) b)),
    let FMod_tr := Classical.choose (Classical.choose_spec M_tr)
    (IsIndependentOperatorObjectV2 Λ Q₁₁' ∧ IsIndependentOperatorObjectV2 Λ Q₁₂' ∧
     IsOpFiniteRefinementV2 Q₁₁ Q₁₁' r1₁ ∧
     IsOpFiniteRefinementV2 tauLeg₂.srcObj Q₁₂' r2₁ ∧
     IsOpFiniteRefinementV2 Q₁₂ Q₁₂' (tauLeg₂.srcRef ∘ r2₁) ∧
     h4HasLocalSkyModuleDataV1 tauLeg₂.srcObj x₂ ∧
     h4IsOpRefinementNear Q₁₂ tauLeg₂.srcObj tauLeg₂.srcRef x₂ ∧
     h4HasLocalSkyModuleDataV1 tauLeg₂.tgtObj x₂ ∧
     h4IsOpRefinementNear Q₂₂ tauLeg₂.tgtObj tauLeg₂.tgtRef x₂ ∧
     h4IsOpRefinementNear tauLeg₂.srcObj Q₁₂' r2₁ x₂ ∧
     j6eIsAnchoredRefLift Q₁₁ Q₁₂ Q₁₁' Q₁₂' r1₁ (tauLeg₂.srcRef ∘ r2₁)
       ρ E φ ψ h_CanRf₁ s x₂ old₁₁ old₁₂ c_CanRf₁ ∧
     IsCalibratedAffineComparison (opToCalibratedAffine Q₁₂')
       (opToCalibratedAffine tauLeg₂.tgtObj) h_tau2_r ∧
     h_tau2_r.base = tauLeg₂.cTo.affHom.base ∧
     (∃ h_from_r2 : CalibratedAffineHom (Fin n₁) (Fin tauLeg₂.m),
       h_from_r2.base = id ∧ h_from_r2.Vsrc = Q₁₂'.UY ∧
       h_from_r2.f = (fun p => (r2₁ p.1, p.2)) ∧
       IsCalibratedAffineComparison (opToCalibratedAffine Q₁₂')
         (opToCalibratedAffine tauLeg₂.srcObj) h_from_r2 ∧
       CalibratedAffineComparisonGermEq (opToCalibratedAffine Q₁₂')
         (opToCalibratedAffine tauLeg₂.tgtObj) h_tau2_r
         (h4CompAffHom (opToCalibratedAffine tauLeg₂.srcObj) h_from_r2 tauLeg₂.cTo.affHom)) ∧
     (∃ hc10 : c_CanRf₁.affHom.base 0 = x₂,
       j6eRefRootSliceAnchoredTo (tauLeg₂.srcRef ∘ r2₁) old₁₂ (hc10 ▸ C_tr_x2)) ∧
     j6eTransportedRootAt C_tr_x2 C_tr_pb ∧
     (∃ htg0 : h_tau2_r.base (c_CanRf₁.affHom.base 0) = x₂,
       j6eRefRootSliceAnchoredTo tauLeg₂.tgtRef old₂₂ (htg0 ▸ C_tr_tgt))) ∧
    (IsIndependentOperatorObjectV2 Λ Q₁₁_top ∧ IsIndependentOperatorObjectV2 Λ Q₂₂_top ∧
     IsOpFiniteRefinementV2 Q₁₁' Q₁₁_top p1_tr ∧
     IsOpFiniteRefinementV2 tauLeg₂.tgtObj Q₂₂_top p2_tr ∧
     IsOpFiniteRefinementV2 Q₁₁ Q₁₁_top (r1₁ ∘ p1_tr) ∧
     IsOpFiniteRefinementV2 Q₂₂ Q₂₂_top (tauLeg₂.tgtRef ∘ p2_tr) ∧
     h4HasLocalSkyModuleDataV1 Q₂₂_top x₂ ∧
     h4IsOpRefinementNear Q₂₂ Q₂₂_top (tauLeg₂.tgtRef ∘ p2_tr) x₂ ∧
     c_tr_top.spin = s ∧
     c_tr_top.affHom.base = (fun u => tauLeg₂.cTo.affHom.base (c_CanRf₁.affHom.base u)) ∧
     j6eCompDomainGuard Q₁₁' Q₁₂' c_CanRf₁.affHom tauLeg₂.srcObj tauLeg₂.tgtObj tauLeg₂.cTo.affHom
       Q₁₁_top Q₂₂_top c_tr_top.affHom p1_tr mid_tr (r2₁ ∘ mid_tr) p2_tr ∧
     (∀ a b, c_tr_top.kOp a b =
       tauLeg₂.cTo.kOp (r2₁ (mid_tr b)) (p2_tr b) ∘ c_CanRf₁.kOp (p1_tr a) (mid_tr b)) ∧
     (∀ a1 a2 b1 b2, c_tr_top.TOp a1 a2 b1 b2 =
       j6CompUnit (tauLeg₂.cTo.kOp (r2₁ (mid_tr b1)) (p2_tr b1))
         (c_CanRf₁.TOp (p1_tr a1) (p1_tr a2) (mid_tr b1) (mid_tr b2))
         (tauLeg₂.cTo.TOp (r2₁ (mid_tr b1)) (r2₁ (mid_tr b2)) (p2_tr b1) (p2_tr b2))) ∧
     (∀ a b, c_tr_top.FMod a b =
       FMod_tr (mid_tr b) (p2_tr b) ∘ c_CanRf₁.FMod (p1_tr a) (mid_tr b)) ∧
     j6eRefRootSliceAnchoredTo (r1₁ ∘ p1_tr) old₁₁ Cs_tr_top ∧
     (∃ htrt0 : c_tr_top.affHom.base 0 = x₂,
       j6eRefRootSliceAnchoredTo (tauLeg₂.tgtRef ∘ p2_tr) old₂₂ (htrt0 ▸ Ct_tr_top)) ∧
     IsRootedOpPhysicalComparisonV1 Q₁₁_top Q₂₂_top ρ E φ ψ c_tr_top Cs_tr_top Ct_tr_top) ∧
    rt = r1₁ ∘ p1_tr ∧ st = tauLeg₂.tgtRef ∘ p2_tr ∧
    J6eNormalizedRefinementIso Λ Q₁₁ Q₁₂ A B Q₁₁' Q₁₂' p q r1₁ (tauLeg₂.srcRef ∘ r2₁)
      ρ E φ ψ s c c_CanRf₁ x₂ old₁₁ old₁₂

/-- Lift the literal affine composite of the canonical arrows and
precompose with the actual selected source leg. The intermediate lift
is compared with every same-root realization of the canonical composite. -/
def J6eNormalizedLower (Λ : ℂ) {ι₁₁ α₁ β₁ β₂ : Type}
    [Fintype α₁] [Fintype β₁] [Fintype β₂] {n₂₁ n₂₂ m_tr2 n_tr2 : ℕ}
    (Q₁₁ : IndependentOperatorTuple ι₁₁) (Q₂₁ : IndependentOperatorTuple (Fin n₂₁))
    (Q₂₂ : IndependentOperatorTuple (Fin n₂₂))
    (old₁₁ : H4OriginalRootAtEndpointV1 (α := α₁) Q₁₁ 0)
    (old₂₁ : H4OriginalRootAtEndpointV1 (α := β₁) Q₂₁ 0)
    (x₂ : MPt) (old₂₂ : H4OriginalRootAtEndpointV1 (α := β₂) Q₂₂ x₂)
    (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (s : FullSpinGroup.Spin) (h_CanRf₂ : CalibratedAffineHom (Fin n₂₁) (Fin n₂₂))
    (tauLeg₁ : J6eFixedMarkLegData Λ Q₁₁ Q₂₁)
    (Q₁₁_bot : IndependentOperatorTuple (Fin m_tr2)) (Q₂₂_bot : IndependentOperatorTuple (Fin n_tr2))
    (rb : Fin m_tr2 → ι₁₁) (sb : Fin n_tr2 → Fin n₂₂)
    (c_tr_bot : OpPhysicalComparison (Fin m_tr2) (Fin n_tr2)) : Prop :=
    ∃ (m₂ n₂ : ℕ)
      (Q₂₁' : IndependentOperatorTuple (Fin m₂))
      (Q₂₂' : IndependentOperatorTuple (Fin n₂))
      (r1₂ : Fin m₂ → Fin tauLeg₁.n) (r2₂ : Fin n₂ → Fin n₂₂)
      (c_CanRf₂ : OpPhysicalComparison (Fin m₂) (Fin n₂))
      (p1_tb : Fin m_tr2 → Fin tauLeg₁.m) (p2_tb : Fin n_tr2 → Fin n₂)
      (mid_tb : Fin n_tr2 → Fin m₂)
      (k_tr_b1 k_tr_b2 : ℕ)
      (Cs_tr_bot : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_b1) (fun _ : MPt => Q₁₁_bot)
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁₁_bot.modDom 0 a))
      (Ct_tr_bot : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_b2) (fun _ : MPt => Q₂₂_bot)
        (fun _ => c_tr_bot.affHom.base 0)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂₂_bot.modDom (c_tr_bot.affHom.base 0) b)),
      (IsIndependentOperatorObjectV2 Λ Q₂₁' ∧ IsIndependentOperatorObjectV2 Λ Q₂₂' ∧
       IsOpFiniteRefinementV2 tauLeg₁.tgtObj Q₂₁' r1₂ ∧
       IsOpFiniteRefinementV2 Q₂₁ Q₂₁' (tauLeg₁.tgtRef ∘ r1₂) ∧
       IsOpFiniteRefinementV2 Q₂₂ Q₂₂' r2₂ ∧
       j6eIsAnchoredRefLift Q₂₁ Q₂₂ Q₂₁' Q₂₂' (tauLeg₁.tgtRef ∘ r1₂) r2₂
         ρ E φ ψ h_CanRf₂ s x₂ old₂₁ old₂₂ c_CanRf₂ ∧
       IsIndependentOperatorObjectV2 Λ Q₁₁_bot ∧ IsIndependentOperatorObjectV2 Λ Q₂₂_bot ∧
       IsOpFiniteRefinementV2 tauLeg₁.srcObj Q₁₁_bot p1_tb ∧
       IsOpFiniteRefinementV2 Q₂₂' Q₂₂_bot p2_tb ∧
       IsOpFiniteRefinementV2 Q₁₁ Q₁₁_bot (tauLeg₁.srcRef ∘ p1_tb) ∧
       IsOpFiniteRefinementV2 Q₂₂ Q₂₂_bot (r2₂ ∘ p2_tb) ∧
       h4HasLocalSkyModuleDataV1 Q₂₂_bot x₂ ∧
       h4IsOpRefinementNear Q₂₂ Q₂₂_bot (r2₂ ∘ p2_tb) x₂ ∧
       c_tr_bot.spin = s ∧
       c_tr_bot.affHom.base = (fun u => c_CanRf₂.affHom.base (tauLeg₁.cTo.affHom.base u)) ∧
       j6eCompDomainGuard tauLeg₁.srcObj tauLeg₁.tgtObj tauLeg₁.cTo.affHom
         Q₂₁' Q₂₂' c_CanRf₂.affHom Q₁₁_bot Q₂₂_bot c_tr_bot.affHom
         p1_tb (r1₂ ∘ mid_tb) mid_tb p2_tb ∧
       (∀ a b, c_tr_bot.kOp a b =
         c_CanRf₂.kOp (mid_tb b) (p2_tb b) ∘ tauLeg₁.cTo.kOp (p1_tb a) (r1₂ (mid_tb b))) ∧
       (∀ a1 a2 b1 b2, c_tr_bot.TOp a1 a2 b1 b2 =
         j6CompUnit (c_CanRf₂.kOp (mid_tb b1) (p2_tb b1))
           (tauLeg₁.cTo.TOp (p1_tb a1) (p1_tb a2) (r1₂ (mid_tb b1)) (r1₂ (mid_tb b2)))
           (c_CanRf₂.TOp (mid_tb b1) (mid_tb b2) (p2_tb b1) (p2_tb b2))) ∧
       (∀ a b, c_tr_bot.FMod a b =
         c_CanRf₂.FMod (mid_tb b) (p2_tb b) ∘ tauLeg₁.cTo.FMod (p1_tb a) (r1₂ (mid_tb b))) ∧
       j6eRefRootSliceAnchoredTo (tauLeg₁.srcRef ∘ p1_tb) old₁₁ Cs_tr_bot ∧
       (∃ htrb0 : c_tr_bot.affHom.base 0 = x₂,
         j6eRefRootSliceAnchoredTo (r2₂ ∘ p2_tb) old₂₂ (htrb0 ▸ Ct_tr_bot)) ∧
       IsRootedOpPhysicalComparisonV1 Q₁₁_bot Q₂₂_bot ρ E φ ψ c_tr_bot Cs_tr_bot Ct_tr_bot) ∧
      rb = tauLeg₁.srcRef ∘ p1_tb ∧ sb = r2₂ ∘ p2_tb ∧
      J6eAllAnchoredComparisons Λ Q₂₁ Q₂₂ Q₂₁' Q₂₂' (tauLeg₁.tgtRef ∘ r1₂) r2₂
        ρ E φ ψ s h_CanRf₂ c_CanRf₂ x₂ old₂₁ old₂₂

/-- J.6 composition on the original object types. Both fixed legs are
parameters. The raw rooted gf and the exact affine composite of the two
canonical arrows are parameters as well. The two mixed composites are
realized on actual, possibly different, refinements. They are compared
on a common cover and the upper path also compares to every anchored
realization of that same physical germ. -/
def J6eNormalizedPaste (Λ : ℂ) {ι₁ ι₃ α₁ α₃ β₁ β₃ : Type}
    [Fintype α₁] [Fintype α₃] [Fintype β₁] [Fintype β₃] {n₁ n₃ m n : ℕ}
    (O₁ : IndependentOperatorTuple ι₁) (O₃ : IndependentOperatorTuple ι₃)
    (Q₁ : IndependentOperatorTuple (Fin n₁)) (Q₃ : IndependentOperatorTuple (Fin n₃))
    (old₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
    (oldQ₁ : H4OriginalRootAtEndpointV1 (α := β₁) Q₁ 0)
    (x₃ : MPt) (old₃ : H4OriginalRootAtEndpointV1 (α := α₃) O₃ x₃)
    (oldQ₃ : H4OriginalRootAtEndpointV1 (α := β₃) Q₃ x₃)
    (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (K : FullSpinGroup.Spin) (hgf : CalibratedAffineHom ι₁ ι₃)
    (hCan : CalibratedAffineHom (Fin n₁) (Fin n₃))
    (h₁ : CalibratedAffineHom ι₁ (Fin n₁)) (h₃ : CalibratedAffineHom ι₃ (Fin n₃))
    (L₁ : J6eFixedMarkLegData Λ O₁ Q₁) (L₃ : J6eFixedMarkLegData Λ O₃ Q₃)
    (A : IndependentOperatorTuple (Fin m)) (B : IndependentOperatorTuple (Fin n))
    (p : Fin m → ι₁) (q : Fin n → ι₃) (c : OpPhysicalComparison (Fin m) (Fin n)) : Prop :=
  let ht := h4CompAffHom (opToCalibratedAffine O₃) hgf h₃
  let hb := h4CompAffHom (opToCalibratedAffine Q₁) h₁ hCan
  ∃ (mt nt mb nb : ℕ)
    (At : IndependentOperatorTuple (Fin mt)) (Bt : IndependentOperatorTuple (Fin nt))
    (Ab : IndependentOperatorTuple (Fin mb)) (Bb : IndependentOperatorTuple (Fin nb))
    (rt : Fin mt → ι₁) (st : Fin nt → Fin n₃) (rb : Fin mb → ι₁) (sb : Fin nb → Fin n₃)
    (ct : OpPhysicalComparison (Fin mt) (Fin nt))
    (cb : OpPhysicalComparison (Fin mb) (Fin nb)),
    J6eNormalizedUpper Λ O₁ O₃ Q₃ old₁ x₃ old₃ oldQ₃ ρ E φ ψ K hgf L₃ A B p q c At Bt rt st ct ∧
    J6eNormalizedLower Λ O₁ Q₁ Q₃ old₁ oldQ₁ x₃ oldQ₃ ρ E φ ψ K hCan L₁ Ab Bb rb sb cb ∧
    j6eIsAnchoredRefLift O₁ Q₃ At Bt rt st ρ E φ ψ ht K x₃ old₁ oldQ₃ ct ∧
    j6eIsAnchoredRefLift O₁ Q₃ Ab Bb rb sb ρ E φ ψ hb K x₃ old₁ oldQ₃ cb ∧
    J6eNormalizedRefinementIso Λ O₁ Q₃ At Bt Ab Bb rt st rb sb ρ E φ ψ K ct cb x₃ old₁ oldQ₃ ∧
    J6eAllAnchoredComparisons Λ O₁ Q₃ At Bt rt st ρ E φ ψ K ht ct x₃ old₁ oldQ₃

end ProjectiveTwistorEinsteinGerms.Cards
end
