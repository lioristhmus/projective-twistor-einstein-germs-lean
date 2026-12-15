module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_designated_path_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_designated_path_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_unconditional_arrow_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_exact_final_common_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/- We reuse the rigidity argument of H3e and the endpoint transports
of H3a1a2 and H3a1a3. Only the actual endpoint needs a target root. -/
private lemma pathReduction
    (ι κ : Type) (C₁ : CalibratedAffineTuple ι) (C₂ : CalibratedAffineTuple κ)
    (ρ' : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) :
    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h A ↔
      (AnalyticAt ℂ h.base 0 ∧
        ψ₂ (h.base 0) ∈ Metric.ball (0 : Point) ρ' ∧
        φ₂ (ψ₂ (h.base 0)) = h.base 0 ∧
        HasFDerivAt h.base
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (h.base 0)) *
            E₂ (ψ₂ (h.base 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0) ∧
      IsCalibratedAffineComparison C₁ (calibratedAffineBasePullback h.base C₂) { h with base := id } := by
  constructor
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨⟨h1, h2, h3, h4⟩, analyticAt_id, rfl, hasFDerivAt_id 0, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  · intro ⟨⟨h1, h2, h3, h4⟩, _, _, _, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

private theorem pathRigidity
    (hRecognize : T_5_7_affine_recognition_v1)
    {Lam : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {g₁ g₂ : MetricField} {ρ₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    {h₁ h₂ : CalibratedAffineHom ι κ} {A₁ A₂ : FullSpinGroup.Spin}
    (hC₁ : IsCalibratedAffineObject Lam C₁) (hg₁ : CalibratedAffineRecovers C₁ g₁)
    (hAdm₂ : ∀ (F : Point → Point) (B : FullSpinGroup.Spin),
      AnalyticAt ℂ F 0 → ψ₂ (F 0) ∈ Metric.ball (0 : Point) ρ₂ → φ₂ (ψ₂ (F 0)) = F 0 →
      HasFDerivAt F
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (F 0)) * E₂ (ψ₂ (F 0))) *
          FullSpinGroup.vectorMatrix B)).toContinuousLinearMap 0 →
      IsCalibratedAffineObject Lam (calibratedAffineBasePullback F C₂) ∧
      CalibratedAffineRecovers (calibratedAffineBasePullback F C₂)
        (ActualNonlinearMetricPullback.pullback F g₂))
    (hArr₁ : IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₂ E₂ φ₂ ψ₂ h₁ A₁)
    (hArr₂ : IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₂ E₂ φ₂ ψ₂ h₂ A₂)
    (hBaseEq : h₁.base =ᶠ[𝓝 (0 : Point)] h₂.base) (hAEq : A₁ = A₂) :
    CalibratedAffinePhysicalArrowGermEq C₁ C₂ (h₁, A₁) (h₂, A₂) := by
  obtain ⟨⟨hAn₁, hBall₁, hφψ₁, hFD₁⟩, hComp₁⟩ := (pathReduction ι κ C₁ C₂ ρ₂ E₂ φ₂ ψ₂ h₁ A₁).mp hArr₁
  obtain ⟨_, hComp₂⟩ := (pathReduction ι κ C₁ C₂ ρ₂ E₂ φ₂ ψ₂ h₂ A₂).mp hArr₂
  obtain ⟨hObjPb, hRecPb⟩ := hAdm₂ h₁.base A₁ hAn₁ hBall₁ hφψ₁ hFD₁
  have hB0Eq : h₁.base 0 = h₂.base 0 := hBaseEq.self_of_nhds
  have hComp₂' : IsCalibratedAffineComparison C₁ (calibratedAffineBasePullback h₁.base C₂) { h₂ with base := id } := by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hComp₂
    refine ⟨c1, c2, c3, c4, ?_, c6, c7, c8, c9, c10, c11, c12, ?_⟩
    · simpa only [calibratedAffineBasePullback, hB0Eq] using c5
    · filter_upwards [hBaseEq, c13] with x hx hcx
      simpa only [calibratedAffineBasePullback, id_eq, hx] using hcx
  have hGermPb := (hRecognize.2.2.1 Lam ι κ C₁ (calibratedAffineBasePullback h₁.base C₂)
    hC₁ hObjPb g₁ _ hg₁ hRecPb).2.2 { h₁ with base := id } { h₂ with base := id } hComp₁ hComp₂' EventuallyEq.rfl
  exact ⟨⟨hBaseEq, hGermPb.2⟩, hAEq⟩

private lemma pathAnchor {ι β₀ γ : Type} [Fintype β₀] [Fintype γ] {n : ℕ}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple (Fin n)}
    {ref : Fin n → ι} {W : Set MPt} {oldT : ∀ x, x ∈ W → H4OriginalRootAtEndpointV1 (α := β₀) O x}
    {x1 x2 : MPt} (hx : x1 = x2) (hx1 : x1 ∈ W)
    {keep : MPt → Fin n → H3ModQ → Prop}
    (hk : keep = fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x1 b)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × β₀) (fun _ : MPt => O) (fun _ => x1)
      (fun _ j q => (∃ b, ref b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x1 j))
    (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O') (fun _ => x1) keep)
    (old2 : γ → Fin n × β₀)
    (hAnc : h4AnchoredEndpointRootV1 (C := oldT x1 hx1) ref Ct)
    (hIdx : ∀ a, Ct.index (old2 a) = ref (N2.index a))
    (hFl : ∀ s, N2.flat s = Ct.flat 0)
    (hSame : h4SameOriginalRootSliceV1 Ct N2 old2) :
    j6eRefRootSliceAnchoredTo ref (oldT x2 (hx ▸ hx1)) (hx ▸ N2) := by
  subst hk; subst hx; exact ⟨fun _ _ h => h, Ct, old2, hAnc, hIdx, hFl, hSame⟩

private lemma pathCast {ι₁ α₁ ι₂ β₂ : Type} [Fintype α₁] [Fintype β₂] {m n : ℕ}
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {O1' : IndependentOperatorTuple (Fin m)} {O2' : IndependentOperatorTuple (Fin n)}
    {ref1 : Fin m → ι₁} {ref2 : Fin n → ι₂}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {comp : OpPhysicalComparison (Fin m) (Fin n)}
    {root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0}
    {W₂ : Set MPt} {oldT₂ : ∀ x, x ∈ W₂ → H4OriginalRootAtEndpointV1 (α := β₂) O₂ x}
    {x2 : MPt} (hx2 : x2 ∈ W₂) (h0 : comp.affHom.base 0 = x2)
    {γ δ : Type} [fγ : Fintype γ] [fδ : Fintype δ]
    {keep2 : MPt → Fin n → H3ModQ → Prop}
    (hk2 : keep2 = fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b)
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin m × α₁) (fun _ => O₁) (fun _ => (0 : MPt))
      (fun _ i q => (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O₁.modDom 0 i))
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × β₂) (fun _ => O₂) (fun _ => x2)
      (fun _ j q => (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O₂.modDom x2 j))
    (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a))
    (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2) keep2)
    (old1 : γ → Fin m × α₁) (old2 : δ → Fin n × β₂)
    (hAS : h4AnchoredEndpointRootV1 (C := root₁) ref1 Cs)
    (hAT : h4AnchoredEndpointRootV1 (C := oldT₂ x2 hx2) ref2 Ct)
    (hIS : ∀ a, Cs.index (old1 a) = ref1 (N1.index a))
    (hIT : ∀ a, Ct.index (old2 a) = ref2 (N2.index a))
    (hFS : ∀ s, N1.flat s = Cs.flat 0) (hFT : ∀ s, N2.flat s = Ct.flat 0)
    (hSS : h4SameOriginalRootSliceV1 Cs N1 old1) (hST : h4SameOriginalRootSliceV1 Ct N2 old2)
    (hR : IsRootedOpPhysicalComparisonV1 O1' O2' ρ E φ ψ comp N1 (h0.symm ▸ N2)) :
    ∃ (hx1 : comp.affHom.base 0 ∈ W₂) (γ' δ' : Type) (fγ' : Fintype γ') (fδ' : Fintype δ'),
      letI := fγ'; letI := fδ'
      ∃ (Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := Fin m × α₁) (fun _ => O₁) (fun _ => (0 : MPt))
          (fun _ i q => (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O₁.modDom 0 i))
        (Ct' : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × β₂) (fun _ => O₂) (fun _ => comp.affHom.base 0)
          (fun _ j q => (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O₂.modDom (comp.affHom.base 0) j))
        (N1' : H1SlitProjectiveCalibrationAtlasV1 (α := γ') (fun _ => O1') (fun _ => (0 : MPt))
          (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a))
        (N2' : H1SlitProjectiveCalibrationAtlasV1 (α := δ') (fun _ => O2') (fun _ => comp.affHom.base 0)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom (comp.affHom.base 0) b))
        (old1' : γ' → Fin m × α₁) (old2' : δ' → Fin n × β₂),
        h4AnchoredEndpointRootV1 (C := root₁) ref1 Cs' ∧
        h4AnchoredEndpointRootV1 (C := oldT₂ (comp.affHom.base 0) hx1) ref2 Ct' ∧
        (∀ a, Cs'.index (old1' a) = ref1 (N1'.index a)) ∧
        (∀ a, Ct'.index (old2' a) = ref2 (N2'.index a)) ∧
        (∀ s, N1'.flat s = Cs'.flat 0) ∧ (∀ s, N2'.flat s = Ct'.flat 0) ∧
        h4SameOriginalRootSliceV1 Cs' N1' old1' ∧ h4SameOriginalRootSliceV1 Ct' N2' old2' ∧
        IsRootedOpPhysicalComparisonV1 O1' O2' ρ E φ ψ comp N1' N2' := by
  subst hk2
  subst h0
  exact ⟨hx2, γ, δ, fγ, fδ, Cs, Ct, N1, N2, old1, old2,
    hAS, hAT, hIS, hIT, hFS, hFT, hSS, hST, hR⟩

set_option maxHeartbeats 550000 in
private lemma pathCompare (hFinal : T_j_6e_h3d_exact_final_common_refinement_v1)
    {Λ : ℂ} {ι₁ α₁ ι₂ β₂ : Type} [Fintype α₁] [Fintype β₂]
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0}
    {W₂ : Set MPt} {oldT₂ : ∀ x, x ∈ W₂ → H4OriginalRootAtEndpointV1 (α := β₂) O₂ x}
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁) (hO₂ : IsIndependentOperatorObjectV2 Λ O₂)
    (d1 d2 : J6eRootedOpRef Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂)
    (h1_O h2_O : CalibratedAffineHom ι₁ ι₂)
    (s : FullSpinGroup.Spin)
    (hx : h1_O.base 0 ∈ W₂)
    (hMovAt : h4HasLocalSkyModuleDataV1 O₂ (h1_O.base 0) ∧
      (∀ᶠ u in 𝓝 (h1_O.base 0), h4MovingAffineClockAtV1 O₂ u))
    (h1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁)
      (opToCalibratedAffine O₂) ρ E φ ψ h1_O s)
    (h2 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁)
      (opToCalibratedAffine O₂) ρ E φ ψ h2_O s)
    (hGerm : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁)
      (opToCalibratedAffine O₂) (h1_O, s) (h2_O, s))
    (h1s : J6ePathLiftOf h1_O s d1) (h2s : J6ePathLiftOf h2_O s d2) :
    J6ePathIso d1 d2 s (h1_O.base 0) hx := by
  rcases d1 with ⟨⟨m1, n1, O1A, O2A, r1A, r2A, hfA, htA, c1⟩, hd1P⟩
  rcases d2 with ⟨⟨m2, n2, O1B, O2B, r1B, r2B, hfrB, htoB, c2⟩, hd2P⟩
  have hO1A := hd1P.1
  have hO2A := hd1P.2.1
  have hr1A := hd1P.2.2.1
  have hr2A := hd1P.2.2.2.1
  have hSkyA := hd1P.2.2.2.2.1
  have hNearA := hd1P.2.2.2.2.2.1
  have hf1Ab := hd1P.2.2.2.2.2.2.1
  have hf1AV := hd1P.2.2.2.2.2.2.2.1
  have hf1AF := hd1P.2.2.2.2.2.2.2.2.1
  have hf1Ac := hd1P.2.2.2.2.2.2.2.2.2.1
  have ht2Ab := hd1P.2.2.2.2.2.2.2.2.2.2.1
  have ht2AV := hd1P.2.2.2.2.2.2.2.2.2.2.2.1
  have ht2AI := hd1P.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht2Ac := hd1P.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCovA := hd1P.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hx1W, γ1, δ1, fγ1, fδ1, Cs1, Ct1, N1, N2, old1A, old2A, hP1⟩ := hd1P.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hAnc1S := hP1.1
  have hAnc1T := hP1.2.1
  have hIdx1S := hP1.2.2.1
  have hIdx1T := hP1.2.2.2.1
  have hFl1S := hP1.2.2.2.2.1
  have hFl1T := hP1.2.2.2.2.2.1
  have hSame1S := hP1.2.2.2.2.2.2.1
  have hSame1T := hP1.2.2.2.2.2.2.2.1
  have hRoot1 := hP1.2.2.2.2.2.2.2.2
  have hO1B := hd2P.1
  have hO2B := hd2P.2.1
  have hr1B := hd2P.2.2.1
  have hr2B := hd2P.2.2.2.1
  have hSkyB := hd2P.2.2.2.2.1
  have hNearB := hd2P.2.2.2.2.2.1
  have hf1Bb := hd2P.2.2.2.2.2.2.1
  have hf1BV := hd2P.2.2.2.2.2.2.2.1
  have hf1BF := hd2P.2.2.2.2.2.2.2.2.1
  have hf1Bc := hd2P.2.2.2.2.2.2.2.2.2.1
  have ht2Bb := hd2P.2.2.2.2.2.2.2.2.2.2.1
  have ht2BV := hd2P.2.2.2.2.2.2.2.2.2.2.2.1
  have ht2BI := hd2P.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht2Bc := hd2P.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCovB := hd2P.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hx2W, γ2, δ2, fγ2, fδ2, Cs2, Ct2, M1, M2, old1B, old2B, hP2⟩ := hd2P.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hAnc2S := hP2.1
  have hAnc2T := hP2.2.1
  have hIdx2S := hP2.2.2.1
  have hIdx2T := hP2.2.2.2.1
  have hFl2S := hP2.2.2.2.2.1
  have hFl2T := hP2.2.2.2.2.2.1
  have hSame2S := hP2.2.2.2.2.2.2.1
  have hSame2T := hP2.2.2.2.2.2.2.2.1
  have hRoot2 := hP2.2.2.2.2.2.2.2.2
  let _ := fγ1; let _ := fδ1
  let _ := fγ2; let _ := fδ2
  have hb12 : h1_O.base 0 = h2_O.base 0 := hGerm.1.1.self_of_nhds
  have hc10 : c1.affHom.base 0 = h1_O.base 0 := h1s.1.self_of_nhds
  have hc20 : c2.affHom.base 0 = h1_O.base 0 := h2s.1.self_of_nhds.trans hb12.symm
  have hAnc1S' : j6eRefRootSliceAnchoredTo r1A root₁ N1 :=
    ⟨fun _ _ h => h, Cs1, old1A, hAnc1S, hIdx1S, hFl1S, hSame1S⟩
  have hAnc1T' := pathAnchor (oldT := oldT₂) hc10 hx1W rfl Ct1 N2 old2A hAnc1T hIdx1T hFl1T hSame1T
  have hAnc2S' : j6eRefRootSliceAnchoredTo r1B root₁ M1 :=
    ⟨fun _ _ h => h, Cs2, old1B, hAnc2S, hIdx2S, hFl2S, hSame2S⟩
  have hAnc2T' := pathAnchor (oldT := oldT₂) hc20 hx2W rfl Ct2 M2 old2B hAnc2T hIdx2T hFl2T hSame2T
  exact hFinal Λ O₁ O₂ O1A O2A O1B O2B r1A r2A r1B r2B hfA htA hfrB htoB
      ρ E φ ψ s h1_O h2_O c1 c2 (h1_O.base 0) rfl root₁ (oldT₂ (h1_O.base 0) hx)
      N1 N2 M1 M2 hc10 hc20
      hO₁ hO₂ hO1A hO2A hO1B hO2B hMovAt.1 hMovAt.2 hr1A hr2A hr1B hr2B
      (hc10 ▸ hSkyA) (hc20 ▸ hSkyB) (hc10 ▸ hNearA) (hc20 ▸ hNearB)
      hf1Ab hf1AV hf1AF hf1Ac ht2Ab ht2AV ht2AI ht2Ac (hc10 ▸ hCovA)
      hf1Bb hf1BV hf1BF hf1Bc ht2Bb ht2BV ht2BI ht2Bc (hc20 ▸ hCovB)
      h1s.2.1 h2s.2.1 h1 h2 hGerm h1s.2.2.1 h2s.2.2.1
      hAnc1S' hAnc1T' hAnc2S' hAnc2T' hRoot1 hRoot2

set_option maxHeartbeats 500000 in
private lemma pathNormalize (hRec : T_5_7_affine_recognition_v1)
    (hLift : T_h_4c2c_unconditional_arrow_lift_v1)
    (hFinal : T_j_6e_h3d_exact_final_common_refinement_v1)
    {Λ : ℂ} {ι₁ α₁ ι₂ β₂ : Type} [Fintype α₁] [Fintype β₂]
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0}
    {W₂ W_beta : Set MPt} {oldT₂ : ∀ x, x ∈ W₂ → H4OriginalRootAtEndpointV1 (α := β₂) O₂ x}
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁) (hO₂ : IsIndependentOperatorObjectV2 Λ O₂)
    {g g' hN : MetricField}
    (hCal : CalibratedAffineRecovers (opToCalibratedAffine O₁) g)
    (hAdm : j6eCalPullbackAdm Λ (opToCalibratedAffine O₂) g' hN ρ E φ ψ)
    (hWbeta_o : IsOpen W_beta)
    (hMov : ∀ x ∈ W_beta, h4HasLocalSkyModuleDataV1 O₂ x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O₂ u))
    (hFlat : ∃ f_O : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      (∀ x ∈ W_beta,
        f1IsConeLocalSystemIso (O₂.coneLocSys x) f1TrivialConeLocalSystem (f_O x) ∧
        f_O x ((false, false), false) f1CalibratedConePt = O₂.coneFrame x ∧
        O₂.coneFrame x ≠ 0) ∧
      (∀ I, ∀ z ∈ f1SkyConeSlitDom I, AnalyticOnNhd ℂ (fun x => f_O x I z) W_beta))
    {h : CalibratedAffineHom ι₁ ι₂} {s : FullSpinGroup.Spin}
    (hp : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁)
      (opToCalibratedAffine O₂) ρ E φ ψ h s)
    (hxW : h.base 0 ∈ W₂ ∧ h.base 0 ∈ W_beta) :
    J6eNormalizedPathLift Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂ h s := by
  refine ⟨hp, hxW.1, ?_, ?_⟩
  · let q : J6eCalAffArrow O₁ O₂ ρ E φ ψ := ⟨(h, s), hp⟩
    rcases hFlat with ⟨f_O, hf1, hf2⟩
    have hL := hLift O₁ O₂ ρ E φ ψ q.1.1 q.1.2 root₁ (oldT₂ (q.1.1.base 0) hxW.1)
        hO₁ hO₂ q.2 (hMov _ hxW.2).1 (hMov _ hxW.2).2
        ⟨W_beta, f_O, hWbeta_o.mem_nhds hxW.2, hWbeta_o, hf1, hf2⟩
    rcases hL with
      ⟨m, n, O1', O2', ref1, ref2, h_from1, h_to2, comp, γ, δ, fγ, fδ,
        Cs, Ct, N1, N2, old1, old2, hc0,
        hO1', hO2', hr1, hr2, hSky', hNear', hfB, hfV, hfF, hfC, htB, htV, htI, htC, hCov,
        hBase, hSpin, hGerm, hAS, hAT, hIS, hIT, hFS, hFT, hSS, hST, hRoot⟩
    have hRoots := pathCast (oldT₂ := oldT₂) (fγ := fγ) (fδ := fδ) hxW.1 hc0 rfl Cs Ct N1 N2 old1 old2
      hAS hAT hIS hIT hFS hFT hSS hST hRoot
    exact ⟨⟨⟨m, n, O1', O2', ref1, ref2, h_from1, h_to2, comp⟩,
        hO1', hO2', hr1, hr2, hc0.symm ▸ hSky', hc0.symm ▸ hNear',
        hfB, hfV, hfF, hfC, htB, htV, htI, htC, hc0.symm ▸ hCov,
        ⟨q.1.1, hSpin.symm ▸ q.2, hc0.symm, hSpin.symm ▸ hGerm⟩, hRoots⟩, Eventually.of_forall (congrFun hBase), hSpin, hGerm⟩
  · intro h' d e hp' hbase hd he
    have hGerm := pathRigidity hRec hO₁.2.2.2.2.2.2.2.2.2.2.2.2.1 hCal
      hAdm.2 hp hp' hbase rfl
    exact pathCompare hFinal hO₁ hO₂ d e h h' s hxW.1 (hMov _ hxW.2) hp hp' hGerm hd he

/- Validity projections from H3a1. -/
private lemma pathEntry {Λ : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {Can : J6eCanonicalModelAssignment} {E : J6eObjectBetaEntry Λ O root Can}
    (hB : IsValidJ6eObjectBetaEntry Λ O root Can E) :
    CalibratedAffineRecovers (opToCalibratedAffine O) E.gE ∧
    IsCalibratedAffineComparison (opToCalibratedAffine O)
      (opToCalibratedAffine (Can Λ E.gE E.hgE).Q_can) E.data.h_beta ∧
    E.data.h_beta.base = id ∧
    IsCalibratedAffineComparison (opToCalibratedAffine (Can Λ E.gE E.hgE).Q_can)
      (opToCalibratedAffine O) E.data.h_betaInv ∧
    E.data.h_betaInv.base = id ∧
    E.data.h_betaInv.Vsrc = E.data.h_beta.Vtgt :=
  ⟨hB.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

private lemma pathTail {Λ : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {Can : J6eCanonicalModelAssignment} {E : J6eObjectBetaEntry Λ O root Can}
    (hB : IsValidJ6eObjectBetaEntry Λ O root Can E) :
    IsOpen E.data.W_beta ∧ (0 : MPt) ∈ E.data.W_beta ∧ E.data.W_beta ⊆ (Can Λ E.gE E.hgE).W_can ∧
    (∃ f_O : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      (∀ x ∈ E.data.W_beta,
        f1IsConeLocalSystemIso (O.coneLocSys x) f1TrivialConeLocalSystem (f_O x) ∧
        f_O x ((false, false), false) f1CalibratedConePt = O.coneFrame x ∧
        O.coneFrame x ≠ 0) ∧
      (∀ I, ∀ z ∈ f1SkyConeSlitDom I, AnalyticOnNhd ℂ (fun x => f_O x I z) E.data.W_beta)) ∧
    (∀ x ∈ E.data.W_beta, h4HasLocalSkyModuleDataV1 O x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O u)) ∧
    0 < E.data.ρ_O ∧
    j6eCalPullbackAdm Λ (opToCalibratedAffine O) E.gE (Can Λ E.gE E.hgE).hN_can E.data.ρ_O (Can Λ E.gE E.hgE).E_can (Can Λ E.gE E.hgE).φ_can (Can Λ E.gE E.hgE).ψ_can ∧
    j6eCalPullbackAdm Λ (opToCalibratedAffine (Can Λ E.gE E.hgE).Q_can) E.gE (Can Λ E.gE E.hgE).hN_can E.data.ρ_O (Can Λ E.gE E.hgE).E_can (Can Λ E.gE E.hgE).φ_can (Can Λ E.gE E.hgE).ψ_can := by
  have hT := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1,
    fun x hx => ⟨(hT.2.2.2.2.1 x hx).1, (hT.2.2.2.2.1 x hx).2.1⟩,
    hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.1⟩

set_option maxHeartbeats 650000 in
private lemma pathWindows
    (hRec : T_5_7_affine_recognition_v1)
    (hLift : T_h_4c2c_unconditional_arrow_lift_v1)
    (hFinal : T_j_6e_h3d_exact_final_common_refinement_v1)
    (hAff : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1)
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    (hAll : J6eSharedBetaNaturalityAt Can β)
    {Λ : ℂ} {κ γ : Type} [Fintype κ] [Fintype γ]
    (P : IndependentOperatorTuple κ)
    (target : H4OriginalRootAtEndpointV1 (α := γ) P 0)
    (hP : IsIndependentOperatorObjectV2 Λ P) :
    let D := β Λ P target hP
    let N := Can Λ D.gE D.hgE
    ∃ δ > 0, δ ≤ D.data.ρ_O ∧
      ∀ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
        (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
        (hO : IsIndependentOperatorObjectV2 Λ O)
        (h : CalibratedAffineHom ι κ) (s : FullSpinGroup.Spin),
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine P)
          D.data.ρ_O N.E_can N.φ_can N.ψ_can h s →
        N.ψ_can (h.base 0) ∈ Metric.ball (0 : Point) δ →
        J6ePathSquare (β Λ O root hO) D h s := by
  let D := β Λ P target hP
  let N := Can Λ D.gE D.hgE
  have hD := hAll.1.2.2 Λ P target hP
  have hN := hAll.1.1 Λ D.gE D.hgE
  obtain ⟨δ, hδ, hle, hLoc, hSquare, _⟩ :=
    hAff.2 Can β hAll.1.1 hAll.1.2.2 Λ P target hP
  refine ⟨δ, hδ, hle, ?_⟩
  intro ι α _ O root hO h s hp hsmall
  let B := β Λ O root hO
  let M := Can Λ B.gE B.hgE
  let t := h4CompAffHom (opToCalibratedAffine P) h D.data.h_beta
  let q := h4CompAffHom (opToCalibratedAffine O) B.data.h_betaInv t
  let b := h4CompAffHom (opToCalibratedAffine M.Q_can) B.data.h_beta q
  have hB := hAll.1.2.2 Λ O root hO
  have hM := hAll.1.1 Λ B.gE B.hgE
  have hT := pathTail hD
  have hin := hLoc _ hsmall hp.2.2.1
  obtain ⟨hq, hIso, hpq, hpt, hpb, hGerm⟩ :=
    hSquare O root hO D.data.ρ_O h s hT.2.2.2.2.2.1 le_rfl hp hsmall
  have ht : t.base = h.base := by
    funext x
    change D.data.h_beta.base (h.base x) = h.base x
    exact congrFun (pathEntry hD).2.2.1 (h.base x)
  have hb : b.base = h.base := by
    funext x
    change q.base (B.data.h_beta.base x) = h.base x
    exact (congrArg q.base (congrFun (pathEntry hB).2.2.1 x)).trans (congrFun hq x)
  have hQN : IsIndependentOperatorObjectV2 Λ N.Q_can := hN.2.2.1.2.2.2.2.2.2.1
  have hQM : IsIndependentOperatorObjectV2 Λ M.Q_can := hM.2.2.1.2.2.2.2.2.2.1
  have hw := hN.2.2.2.2.2.2.1
  have hl := hN.2.2.2.2.2.2.2.2.1
  have hm := fun x (hx : x ∈ N.W_can) => And.intro (hl x hx).1 (hl x hx).2.1
  have ha := hN.2.2.2.2.2.2.2.2.2.1
  have hAdm := hT.2.2.2.2.2.2.2
  have hx : ∀ u : MPt → MPt, u = h.base → u 0 ∈ N.W_can := by
    intro u hu
    exact hu.symm ▸ hin.2
  refine ⟨hq, ht, hb, hIso, hGerm, ?_, ⟨hM.2.2.2.2.2.2.2.1, ?_⟩, ?_, ?_⟩
  · intro η _ W old hx'
    exact pathNormalize hRec hLift hFinal hO hP hB.1 hT.2.2.2.2.2.2.1
      hT.1 hT.2.2.2.2.1 hT.2.2.2.1 hp ⟨hx', hin.1⟩
  · exact pathNormalize hRec hLift hFinal hQM hQN hM.2.2.2.2.1 hAdm hw hm
      ⟨N.f_can, fun x h' => (hl x h').2.2, ha⟩ hpq ⟨hx q.base hq, hx q.base hq⟩
  · exact pathNormalize hRec hLift hFinal hO hQN hB.1 hAdm hw hm
      ⟨N.f_can, fun x h' => (hl x h').2.2, ha⟩ hpt ⟨hx t.base ht, hx t.base ht⟩
  · exact pathNormalize hRec hLift hFinal hO hQN hB.1 hAdm hw hm
      ⟨N.f_can, fun x h' => (hl x h').2.2, ha⟩ hpb ⟨hx b.base hb, hx b.base hb⟩

set_option maxHeartbeats 500000 in
theorem S_j_6e_designated_path_naturality_v1_v1
    (hComp : T_j_6e_designated_path_composition_v1)
    (hRec : T_5_7_affine_recognition_v1)
    (hLift : T_h_4c2c_unconditional_arrow_lift_v1)
    (hFinal : T_j_6e_h3d_exact_final_common_refinement_v1)
    (hAff : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1) :
    T_j_6e_designated_path_naturality_v1 := by
  intro Can β hAll Λ V _ ι α _ _ O root hO
  let B := fun v => β Λ (O v) (root v) (hO v)
  let M := fun v => Can Λ (B v).gE (B v).hgE
  let C := fun v => opToCalibratedAffine (O v)
  let r := fun v => (B v).data.ρ_O
  have hw := fun v => pathWindows hRec hLift hFinal hAff hAll (O v) (root v) (hO v)
  let δ := fun v => Classical.choose (hw v)
  have hspec := fun v => Classical.choose_spec (hw v)
  refine ⟨δ, fun v => ⟨(hspec v).1, (hspec v).2.1⟩, ?_⟩
  intro k v h A hp hpar
  have hData : ∀ u, IsCalibratedAffineObject Λ (C u) ∧
      CalibratedAffineRecovers (C u) (B u).gE ∧
      j6eCalPullbackAdm Λ (C u) (B u).gE (M u).hN_can (r u)
        (M u).E_can (M u).φ_can (M u).ψ_can := by
    intro u
    have hB := hAll.1.2.2 Λ (O u) (root u) (hO u)
    exact ⟨(hO u).2.2.2.2.2.2.2.2.2.2.2.2.1, hB.1, (pathTail hB).2.2.2.2.2.2.1⟩
  obtain ⟨H, S, hHS⟩ := hComp (k := k) (ι := fun i => ι (v i))
    (fun i => C (v i)) (fun i => M (v i)) (fun i => r (v i)) (fun i => (B (v i)).gE)
    (fun i => hData (v i)) h A hp hpar
  refine ⟨H, S, hHS, ?_⟩
  intro i hi
  exact (hspec (v i)).2.2 (O (v 0)) (root (v 0)) (hO (v 0)) (H i) (S i)
    (hHS.2.2.1 i).2 hi

end ProjectiveTwistorEinsteinGerms.Cards
end
