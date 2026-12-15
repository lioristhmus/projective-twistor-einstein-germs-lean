module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3_moving_guarded_common_ref_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1a2_rooted_ref_germ_inj_v1

/-!
# Solution of `T_j_6e_h3a1a2_rooted_ref_germ_inj_v1`

Unpack both references, re-anchor the target root slices at the common base point, apply the
guarded common-refinement theorem `h3m3`, and repackage its output as `J6eCommonRefOpEquiv`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3a1a2_mk_anc {ι β₀ γ : Type} [Fintype β₀] [Fintype γ] {n : ℕ}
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

private lemma h3a1a2_transport_root_pair {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀] {mC nC kSC kTC : ℕ}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_C : IndependentOperatorTuple (Fin mC)} {O2_C : IndependentOperatorTuple (Fin nC)}
    {r1C : Fin mC → ι} {r2C : Fin nC → κ}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0}
    {W2 : Set MPt} {oldT : ∀ x, x ∈ W2 → H4OriginalRootAtEndpointV1 (α := β₀) O2 x}
    {c1_C c2_C : OpPhysicalComparison (Fin mC) (Fin nC)}
    {x1 x2 : MPt} (hx : x1 = x2) (hx1 : x1 ∈ W2)
    (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kSC) (fun _ : MPt => O1_C)
      (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a))
    (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTC) (fun _ : MPt => O2_C)
      (fun _ => x2) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b))
    (h1C0 : c1_C.affHom.base 0 = x2) (h2C0 : c2_C.affHom.base 0 = x2)
    (hAncS : j6eRefRootSliceAnchoredTo r1C oldS Cs_C)
    (hAncT : j6eRefRootSliceAnchoredTo r2C (oldT x2 (hx ▸ hx1)) Ct_C)
    (hR1 : IsRootedOpPhysicalComparisonV1 O1_C O2_C ρ E φ ψ c1_C Cs_C (h1C0.symm ▸ Ct_C))
    (hR2 : IsRootedOpPhysicalComparisonV1 O1_C O2_C ρ E φ ψ c2_C Cs_C (h2C0.symm ▸ Ct_C)) :
    ∃ (hx1' : x1 ∈ W2) (γC δC : Type) (fγC : Fintype γC) (fδC : Fintype δC),
      letI := fγC; letI := fδC
      ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ : MPt => O1_C)
          (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a))
        (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ : MPt => O2_C)
          (fun _ => x1) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x1 b))
        (h1 : c1_C.affHom.base 0 = x1) (h2 : c2_C.affHom.base 0 = x1),
        j6eRefRootSliceAnchoredTo r1C oldS Cs ∧
        j6eRefRootSliceAnchoredTo r2C (oldT x1 hx1') Ct ∧
        IsRootedOpPhysicalComparisonV1 O1_C O2_C ρ E φ ψ c1_C Cs (h1.symm ▸ Ct) ∧
        IsRootedOpPhysicalComparisonV1 O1_C O2_C ρ E φ ψ c2_C Cs (h2.symm ▸ Ct) := by
  subst hx
  exact ⟨hx1, Fin kSC, Fin kTC, inferInstance, inferInstance, Cs_C, Ct_C, h1C0, h2C0,
    hAncS, hAncT, hR1, hR2⟩

/-- Opaque packaging of the hypotheses of `h3a1a2_inj_aux` (keeps `rcases` motives small). -/
private def h3a1a2_Hyp {Λ : ℂ} {ι₁ α₁ ι₂ β₂ : Type} [Fintype α₁] [Fintype β₂]
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0}
    {W₂ : Set MPt} {oldT₂ : ∀ x, x ∈ W₂ → H4OriginalRootAtEndpointV1 (α := β₂) O₂ x}
    (d1 d2 : J6eRootedOpRef Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂)
    (h1_O h2_O : CalibratedAffineHom ι₁ ι₂) : Prop :=
    (IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
        ρ E φ ψ h1_O d1.1.2.2.2.2.2.2.2.2.spin ∧
      h1_O.base 0 = d1.1.2.2.2.2.2.2.2.2.affHom.base 0 ∧
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine d1.1.2.2.1) (opToCalibratedAffine d1.1.2.2.2.1)
        (d1.1.2.2.2.2.2.2.2.2.affHom, d1.1.2.2.2.2.2.2.2.2.spin)
        (h4CompAffHom (opToCalibratedAffine O₂)
          (h4CompAffHom (opToCalibratedAffine O₁) d1.1.2.2.2.2.2.2.1 h1_O)
          d1.1.2.2.2.2.2.2.2.1, d1.1.2.2.2.2.2.2.2.2.spin)) ∧
    (IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
        ρ E φ ψ h2_O d2.1.2.2.2.2.2.2.2.2.spin ∧
      h2_O.base 0 = d2.1.2.2.2.2.2.2.2.2.affHom.base 0 ∧
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine d2.1.2.2.1) (opToCalibratedAffine d2.1.2.2.2.1)
        (d2.1.2.2.2.2.2.2.2.2.affHom, d2.1.2.2.2.2.2.2.2.2.spin)
        (h4CompAffHom (opToCalibratedAffine O₂)
          (h4CompAffHom (opToCalibratedAffine O₁) d2.1.2.2.2.2.2.2.1 h2_O)
          d2.1.2.2.2.2.2.2.2.1, d2.1.2.2.2.2.2.2.2.2.spin)) ∧
    (CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
      (h1_O, d1.1.2.2.2.2.2.2.2.2.spin) (h2_O, d2.1.2.2.2.2.2.2.2.2.spin))

/-- Opaque packaging of the conclusion `J6eCommonRefOpEquiv … d1 d2`. -/
private def h3a1a2_Goal {Λ : ℂ} {ι₁ α₁ ι₂ β₂ : Type} [Fintype α₁] [Fintype β₂]
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0}
    {W₂ : Set MPt} {oldT₂ : ∀ x, x ∈ W₂ → H4OriginalRootAtEndpointV1 (α := β₂) O₂ x}
    (d1 d2 : J6eRootedOpRef Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂) : Prop :=
  J6eCommonRefOpEquiv Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂ d1 d2

private lemma h3a1a2_inj_aux
    (hh3m3 : T_j_6e_h3m3_moving_guarded_common_ref_v1)
    {Λ : ℂ} {ι₁ α₁ ι₂ β₂ : Type} [Fintype α₁] [Fintype β₂]
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0}
    {W₂ W_beta : Set MPt} {oldT₂ : ∀ x, x ∈ W₂ → H4OriginalRootAtEndpointV1 (α := β₂) O₂ x}
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁) (hO₂ : IsIndependentOperatorObjectV2 Λ O₂)
    (hMov : ∀ x ∈ W_beta, h4HasLocalSkyModuleDataV1 O₂ x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O₂ u))
    (hIn : ∀ x, ψ x ∈ Metric.ball (0 : Point) ρ → φ (ψ x) = x → x ∈ W₂ ∧ x ∈ W_beta)
    (d1 d2 : J6eRootedOpRef Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂)
    (h1_O h2_O : CalibratedAffineHom ι₁ ι₂)
    (hHyp : h3a1a2_Hyp d1 d2 h1_O h2_O) :
    h3a1a2_Goal d1 d2 := by
  rcases d1 with ⟨⟨m1, n1, O1A, O2A, r1A, r2A, hfA, htA, c1⟩, hd1P⟩
  rcases d2 with ⟨⟨m2, n2, O1B, O2B, r1B, r2B, hfrB, htoB, c2⟩, hd2P⟩
  unfold h3a1a2_Hyp at hHyp
  obtain ⟨h1s, h2s, hGerm⟩ := hHyp
  dsimp only at h1s h2s hGerm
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
  have hc10 : c1.affHom.base 0 = h1_O.base 0 := h1s.2.1.symm
  have hc20 : c2.affHom.base 0 = h1_O.base 0 := h2s.2.1.symm.trans hb12.symm
  have hx1W' : h1_O.base 0 ∈ W₂ ∧ h1_O.base 0 ∈ W_beta := hIn (h1_O.base 0) h1s.1.2.1 h1s.1.2.2.1
  have hMovAt := hMov (h1_O.base 0) hx1W'.2
  have hAnc1S' : j6eRefRootSliceAnchoredTo r1A root₁ N1 :=
    ⟨fun _ _ h => h, Cs1, old1A, hAnc1S, hIdx1S, hFl1S, hSame1S⟩
  have hAnc1T' := h3a1a2_mk_anc (oldT := oldT₂) hc10 hx1W rfl Ct1 N2 old2A hAnc1T hIdx1T hFl1T hSame1T
  have hAnc2S' : j6eRefRootSliceAnchoredTo r1B root₁ M1 :=
    ⟨fun _ _ h => h, Cs2, old1B, hAnc2S, hIdx2S, hFl2S, hSame2S⟩
  have hAnc2T' := h3a1a2_mk_anc (oldT := oldT₂) hc20 hx2W rfl Ct2 M2 old2B hAnc2T hIdx2T hFl2T hSame2T
  have hH := hh3m3 Λ O₁ O₂ O1A O2A O1B O2B r1A r2A r1B r2B hfA htA hfrB htoB
      ρ E φ ψ h1_O h2_O c1 c2 root₁ (oldT₂ (h1_O.base 0) hx1W'.1) N1 N2 M1 M2 hc10 hc20
      hO₁ hO₂ hO1A hO2A hO1B hO2B hMovAt.1 hMovAt.2 hr1A hr2A hr1B hr2B
      (hc10 ▸ hSkyA) (hc20 ▸ hSkyB) (hc10 ▸ hNearA) (hc20 ▸ hNearB)
      hf1Ab hf1AV hf1AF hf1Ac ht2Ab ht2AV ht2AI ht2Ac (hc10 ▸ hCovA)
      hf1Bb hf1BV hf1BF hf1Bc ht2Bb ht2BV ht2BI ht2Bc (hc20 ▸ hCovB)
      h1s.1 h2s.1 h1s.2.2 h2s.2.2 hGerm hAnc1S' hAnc1T' hAnc2S' hAnc2T' hRoot1 hRoot2
  obtain ⟨mC, nC, O1_C, O2_C, p1A, p2A, p1B, p2B, h_from1C, h_to2C, c1_C, c2_C, kSC, kTC, Cs_C, Ct_C, h1C0, h2C0, hHP⟩ := hH
  have hO1C := hHP.1
  have hO2C := hHP.2.1
  have hr1C := hHP.2.2.1
  have hr2C := hHP.2.2.2.1
  have hp1A := hHP.2.2.2.2.1
  have hp2A := hHP.2.2.2.2.2.1
  have hSkyC := hHP.2.2.2.2.2.2.1
  have hNearC := hHP.2.2.2.2.2.2.2.1
  have hNearA' := hHP.2.2.2.2.2.2.2.2.1
  have hfB := hHP.2.2.2.2.2.2.2.2.2.1
  have hfV := hHP.2.2.2.2.2.2.2.2.2.2.1
  have hfF := hHP.2.2.2.2.2.2.2.2.2.2.2.1
  have hfC := hHP.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htB := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htV := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htI := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htC := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCovC := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs1 := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs2 := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDtgt := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk1 := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT1 := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF1 := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGuard := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk2 := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT2 := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF2 := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hG1C := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hG2C := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAncSC := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAncTC := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1C := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR2C := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hIsoC := hHP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hF2' : ∀ a b, c2_C.FMod a b =
      O₂.tauMod (c2.affHom.base 0) ((r2A ∘ p2A) b) (r2B (p2B b)) ∘
        c2.FMod (p1B a) (p2B b) ∘ O₁.tauMod 0 (r1B (p1B a)) ((r1A ∘ p1A) a) :=
    fun a b => by rw [hc20]; exact hF2 a b
  have hRootsC := h3a1a2_transport_root_pair (oldT := oldT₂) hc10 hx1W Cs_C Ct_C h1C0 h2C0 hAncSC hAncTC hR1C hR2C
  have hIsoC' : OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C := hIsoC.choose_spec.2.1.1
  have hSkyC' : h4HasLocalSkyModuleDataV1 O2_C (c1.affHom.base 0) := by rw [hc10]; exact hSkyC
  have hNearC' : h4IsOpRefinementNear O₂ O2_C (r2A ∘ p2A) (c1.affHom.base 0) := by
    rw [hc10]; exact hNearC
  have hNearA'' : h4IsOpRefinementNear O2A O2_C p2A (c1.affHom.base 0) := by rw [hc10]; exact hNearA'
  have hCovC' : ∀ a b z j, AtlasInChart O₂.OY (O₂.Q (c1.affHom.base 0) a b z) j →
      atlasCoord O₂.phiY (O₂.Q (c1.affHom.base 0) a b z) j ∈ h_to2C.Vsrc j := by
    rw [hc10]; exact hCovC
  unfold h3a1a2_Goal
  refine ⟨mC, nC, O1_C, O2_C, p1A, p2A, p1B, p2B, h_from1C, h_to2C, c1_C, c2_C,
    hO1C, hO2C, hr1C, hr2C, hp1A, hp2A,
    hSkyC', hNearC', hNearA'',
    hfB, hfV, hfF, hfC, htB, htV, htI, htC, hCovC',
    hs1, hs2, hDtgt, hk1, hT1, hF1, hGuard, hk2, hT2, hF2', hG1C, hG2C, hRootsC, hIsoC'⟩

theorem S_j_6e_h3a1a2_rooted_ref_germ_inj_v1_v1
    (hh3m3 : T_j_6e_h3m3_moving_guarded_common_ref_v1) :
    T_j_6e_h3a1a2_rooted_ref_germ_inj_v1 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hO₁ hO₂ hMov hIn d1 d2 h1_O h2_O h1s h2s hGerm
  exact h3a1a2_inj_aux hh3m3 hO₁ hO₂ hMov hIn d1 d2 h1_O h2_O
    (by unfold h3a1a2_Hyp; exact ⟨h1s, h2s, hGerm⟩)

end ProjectiveTwistorEinsteinGerms.Cards

end
