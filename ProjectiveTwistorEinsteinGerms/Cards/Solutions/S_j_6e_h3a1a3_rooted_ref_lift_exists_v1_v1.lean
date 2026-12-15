module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_unconditional_arrow_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1a3_rooted_ref_lift_exists_v1

/-!
# Solution of `T_j_6e_h3a1a3_rooted_ref_lift_exists_v1`

Apply the unconditional arrow lift at the base point of `q` (it lies in `W₂ ∩ W_beta` by the
radius guard), transport the root-slice anchoring along the base-point equation, and package the
lifted comparison as a guarded rooted reference.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3a1a3_lift_cast {ι₁ α₁ ι₂ β₂ : Type} [Fintype α₁] [Fintype β₂] {m n : ℕ}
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

theorem S_j_6e_h3a1a3_rooted_ref_lift_exists_v1_v1
    (hLift : T_h_4c2c_unconditional_arrow_lift_v1) :
    T_j_6e_h3a1a3_rooted_ref_lift_exists_v1 := by
  intro _ _ _ _ _ _ _ O₁ O₂ ρ E φ ψ root₁ _ W_beta oldT₂ hO₁ hO₂ hWbeta_o hMov hFlat hIn q
  have hxW := hIn (q.1.1.base 0) q.2.2.1 q.2.2.2.1
  rcases hFlat with ⟨f_O, hf1, hf2⟩
  have hL := hLift O₁ O₂ ρ E φ ψ q.1.1 q.1.2 root₁ (oldT₂ (q.1.1.base 0) hxW.1)
      hO₁ hO₂ q.2 (hMov _ hxW.2).1 (hMov _ hxW.2).2
      ⟨W_beta, f_O, hWbeta_o.mem_nhds hxW.2, hWbeta_o, hf1, hf2⟩
  rcases hL with
    ⟨m, n, O1', O2', ref1, ref2, h_from1, h_to2, comp, γ, δ, fγ, fδ,
      Cs, Ct, N1, N2, old1, old2, hc0,
      hO1', hO2', hr1, hr2, hSky', hNear', hfB, hfV, hfF, hfC, htB, htV, htI, htC, hCov,
      _, hSpin, hGerm, hAS, hAT, hIS, hIT, hFS, hFT, hSS, hST, hRoot⟩
  have hRoots := h3a1a3_lift_cast (oldT₂ := oldT₂) (fγ := fγ) (fδ := fδ) hxW.1 hc0 rfl Cs Ct N1 N2 old1 old2
    hAS hAT hIS hIT hFS hFT hSS hST hRoot
  exact ⟨⟨⟨m, n, O1', O2', ref1, ref2, h_from1, h_to2, comp⟩,
      hO1', hO2', hr1, hr2, hc0.symm ▸ hSky', hc0.symm ▸ hNear',
      hfB, hfV, hfF, hfC, htB, htV, htI, htC, hc0.symm ▸ hCov,
      ⟨q.1.1, hSpin.symm ▸ q.2, hc0.symm, hSpin.symm ▸ hGerm⟩, hRoots⟩, hGerm⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
