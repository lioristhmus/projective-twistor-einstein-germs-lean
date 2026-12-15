module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m2_moving_root_reanchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c1b1_moving_root_and_recenter_leg_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c4_prescribed_cover_arrow_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c5_nested_tgt_root_swap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c3_prescribed_nested_top_lift_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3c3_source_flat
    {ι α : Type} [Fintype α] {m k : ℕ}
    {Q : IndependentOperatorTuple ι} {A : IndependentOperatorTuple (Fin m)}
    {r : Fin m → ι}
    (old : H4OriginalRootAtEndpointV1 (α := α) Q 0)
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ : MPt => A) (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ A.modDom 0 a))
    (hRef : IsOpFiniteRefinementV2 Q A r) (hAnc : j6eRefRootSliceAnchoredTo r old Cs) :
    Cs.flat 0 ((false, false), false) f1CalibratedConePt = A.coneFrame 0 := by
  rcases hAnc.2 with ⟨C, _, hAC, _, hflat, _⟩
  rw [hflat 0, hAC.2.2.2.1 0, old.reference,
    hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

private lemma h3c3_swap_at
    (hSwap : T_j_6e_h3c5_nested_tgt_root_swap_v1)
    {Λ : ℂ} {κ μ β₀ γm α₁ β₁ : Type}
    [Fintype μ] [Fintype β₀] [Fintype γm] [Fintype α₁] [Fintype β₁]
    {m n kT : ℕ}
    {Q : IndependentOperatorTuple κ} {M : IndependentOperatorTuple μ}
    {A : IndependentOperatorTuple (Fin m)} {B : IndependentOperatorTuple (Fin n)}
    {b : μ → κ} {r2 : Fin n → μ}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {c : OpPhysicalComparison (Fin m) (Fin n)} {rM : MPt → μ → H3ModQ → Prop}
    (x : MPt) (hc0 : c.affHom.base 0 = x)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) Q x)
    (NM : H1SlitProjectiveCalibrationAtlasV1 (α := γm) (fun _ : MPt => M) (fun _ => x) rM)
    (oldM : H4OriginalRootAtEndpointV1 (α := γm) M x)
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ : MPt => A) (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ A.modDom 0 a))
    (CtM : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ : MPt => B) (fun _ => x)
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ B.modDom x j))
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT) (fun _ : MPt => B) (fun _ => x)
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ B.modDom x j))
    (hQ : IsIndependentOperatorObjectV2 Λ Q) (hM : IsIndependentOperatorObjectV2 Λ M)
    (hA : IsIndependentOperatorObjectV2 Λ A) (hB : IsIndependentOperatorObjectV2 Λ B)
    (hRefM : IsOpFiniteRefinementV2 Q M b) (hRefB : IsOpFiniteRefinementV2 M B r2)
    (hSkyQ : h4HasLocalSkyModuleDataV1 Q x) (hSkyM : h4HasLocalSkyModuleDataV1 M x)
    (hSkyB : h4HasLocalSkyModuleDataV1 B x) (hNearM : h4IsOpRefinementNear Q M b x)
    (hKeep : oldM.keep = rM) (hAtlas : HEq oldM.atlas NM)
    (hAncM : j6eRefRootSliceAnchoredTo b oldT NM)
    (hAncCM : j6eRefRootSliceAnchoredTo r2 oldM CtM)
    (hAncC : j6eRefRootSliceAnchoredTo (b ∘ r2) oldT Ct)
    (hStdS : h4RootSliceStandardAtV1 Cs) (hStdT : h4RootSliceStandardAtV1 Ct)
    (hFs : Cs.flat 0 ((false, false), false) f1CalibratedConePt = A.coneFrame 0)
    (hFt : Ct.flat x ((false, false), false) f1CalibratedConePt = B.coneFrame x)
    (hRoot : IsRootedOpPhysicalComparisonV1 A B ρ E φ ψ c Cs (hc0.symm ▸ CtM)) :
    IsRootedOpPhysicalComparisonV1 A B ρ E φ ψ c Cs (hc0.symm ▸ Ct) := by
  subst x
  exact hSwap oldT NM oldM Cs CtM Ct hQ hM hA hB hRefM hRefB hSkyQ hSkyM hSkyB hNearM
    hKeep hAtlas hAncM hAncCM hAncC hStdS hStdT hFs hFt hRoot

/-- Compose the prescribed-cover lift with same-arrow endpoint re-anchoring. -/
theorem S_j_6e_h3c3_prescribed_nested_top_lift_v1_v1
    (hAff : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (h3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (h3m2 : T_j_6e_h3m2_moving_root_reanchor_v1)
    (h3c1b1 : T_j_6e_h3c1b1_moving_root_and_recenter_leg_v1)
    (h3c4 : T_j_6e_h3c4_prescribed_cover_arrow_lift_v1)
    (h3c5 : T_j_6e_h3c5_nested_tgt_root_swap_v1) :
    T_j_6e_h3c3_prescribed_nested_top_lift_v1 := by
  intro Λ ι κ α β _ _ m_mid Q₁₁ Q₁₂ M b ρ E φ ψ h s oldS oldT V x₂
    hS hT hM hRefM hNearM hSkyT hSkyM hh hVo hVsub hCov₀ hCovx hClock hFlat
  rcases h3c1b1.1 Q₁₂ M b x₂ oldT hT hM hRefM hSkyT hSkyM hNearM with
    ⟨kM, NM, oldM, hKeepM, hAtlasM, hAncM, _, _⟩
  rcases h3c4 Q₁₁ M ρ E φ ψ h s oldS oldM V hS hM hh hVo hVsub hCov₀ hCovx hSkyM hClock hFlat with
    ⟨m, n, A, B, r1, r2, h_from, h_to, c, γ, δ, fγ, fδ, hdata⟩
  let _ : Fintype γ := fγ
  let _ : Fintype δ := fδ
  rcases hdata with ⟨Csrc, Ctgt, Nsrc, Ntgt, old1, old2, hc0, hd⟩
  have hA := hd.1
  have hB := hd.2.1
  have hR1 := hd.2.2.1
  have hR2 := hd.2.2.2.1
  have hCap := hd.2.2.2.2.1
  have hPhi := hd.2.2.2.2.2.1
  have hOY := hd.2.2.2.2.2.2.1
  have hSkyB := hd.2.2.2.2.2.2.2.1
  have hd8 := hd.2.2.2.2.2.2.2.2
  have hNearB := hd8.1
  have hFromB := hd8.2.1
  have hFromV := hd8.2.2.1
  have hFromF := hd8.2.2.2.1
  have hFromC := hd8.2.2.2.2.1
  have hToB := hd8.2.2.2.2.2.1
  have hToV := hd8.2.2.2.2.2.2.1
  have hToF := hd8.2.2.2.2.2.2.2.1
  have hd16 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hToC := hd16.1
  have hToCov := hd16.2.1
  have hcBase := hd16.2.2.1
  have hcSpin := hd16.2.2.2.1
  have hcGerm := hd16.2.2.2.2.1
  have hCsrcAnc := hd16.2.2.2.2.2.1
  have hCtgtAnc := hd16.2.2.2.2.2.2.1
  have hCsrcIdx := hd16.2.2.2.2.2.2.2.1
  have hd24 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hCtgtIdx := hd24.1
  have hCsrcFlat := hd24.2.1
  have hCtgtFlat := hd24.2.2.1
  have hCsrcSame := hd24.2.2.2.1
  have hCtgtSame := hd24.2.2.2.2.1
  have hRawRoot := hd24.2.2.2.2.2
  have hRefDirect := hAff.1 hT hM hB hRefM hR2
  have hNearDirect := h3b2.2.2.2.1 hM hR2 hNearM hNearB
  rcases h3m2.2 Λ Q₁₁ M A B r1 r2 r1 r2 ρ E φ ψ x₂ c oldS oldM
      Csrc Ctgt Nsrc Ntgt old1 old2 hc0 hS hM hA hB hR1 hR2 hSkyM hSkyB hNearB
      hCsrcAnc hCtgtAnc hCsrcIdx hCtgtIdx hCsrcFlat hCtgtFlat
      (fun _ _ ht => ht) (fun _ _ ht => ht) hCsrcSame hCtgtSame hRawRoot with
    ⟨kS, kTmid, Cs, CtM, hAncS, hAncTmid, hStdS, _, hRootMid⟩
  rcases h3m2.1 Q₁₂ B (b ∘ r2) x₂ oldT hT hB hRefDirect hSkyT hSkyB hNearDirect with
    ⟨kT, Ct, hAncT, hStdT, hFlatT⟩
  have hFlatS := h3c3_source_flat oldS Cs hR1 hAncS
  have hRoot := h3c3_swap_at h3c5 x₂ hc0 oldT NM oldM Cs CtM Ct hT hM hA hB hRefM hR2
    hSkyT hSkyM hSkyB hNearM hKeepM hAtlasM hAncM hAncTmid hAncT hStdS hStdT hFlatS hFlatT hRootMid
  exact ⟨m, n, A, B, r1, r2, h_from, h_to, c, kS, kT, Cs, Ct, hc0,
    hA, hB, hR1, hR2, hRefDirect, hSkyB, hNearB, hNearDirect, hCap, hPhi, hOY,
    hFromB, hFromV, hFromF, hFromC, hToB, hToV, hToF, hToC, hToCov,
    hcBase, hcSpin, hcGerm, hAncS, hAncT, hStdS, hStdT, hRoot⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
