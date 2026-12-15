module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c4_prescribed_cover_arrow_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_full_spin_original_root_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_comparison_assembly_and_id_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_two_part_arrow_v1

/-!
# Proof of `T_j_6e_h3c4_prescribed_cover_arrow_lift_v1`

Same assembly as the proof of `T_h_4c2c_unconditional_arrow_lift_v1`
(`T_h_4c2c_moving_full_spin_original_root_lift_v1` + `T_h_4c2c_rooted_comparison_assembly_and_id_v1`),
with the target parent cover `V` in place of `O2.UY`; the induced target overlaps come from
Clause (1) of `T_h_4c2c_moving_comp_two_part_arrow_v1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3c4_lift_id_cover {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY)
    (hMod : OpIsLocallyStandardModuleAtV2 O x) :
    h4c2c_chartsCoverSky O x id O.UY := by
  intro a b z
  rcases hMod.2.2.2.1 a b z with ⟨j, h1, h2, hIn⟩
  exact ⟨j, h1, h2, hIn, (hAt.2.1 j _).2 (hAt.2.2.2.2.1 _ j hIn)⟩

private lemma h3c4_lift_toHom_cover {ι : Type} {n : ℕ} {Lam : ℂ}
    {O : IndependentOperatorTuple ι} {ref : Fin n → ι} {U : Fin n → Set P9Pt}
    {x : MPt}
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY)
    (hSky : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x)
    (R : H4C2cChosenRefinement Lam O ref U)
    (hCov : h4c2c_chartsCoverSky O x ref U) :
    ∀ a b z j, AtlasInChart O.OY (O.Q x a b z) j →
      atlasCoord O.phiY (O.Q x a b z) j ∈ R.toHom.Vsrc j := by
  intro a b z j hj
  rw [R.toSrc j]
  refine ⟨(hAt.2.1 j _).2 (hAt.2.2.2.2.1 _ j hj), ?_⟩
  rcases hCov a b z with ⟨k, h1, h2, hInK, hMemK⟩
  have hSameP : P1P1Same a b z (O.modPatch (ref k)).1 (O.modPatch (ref k)).2
      (p1p1Coord (a, b) (O.modPatch (ref k)) z) := by
    refine ⟨?_, ?_⟩
    · by_cases h : a = (O.modPatch (ref k)).1
      · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
      · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · by_cases h : b = (O.modPatch (ref k)).2
      · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
      · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  have hSameSky := hSky.1 _ _ _ _ _ _ hSameP
  have hSameJ : AtlasSame O.OY O.phiY (j, atlasCoord O.phiY (O.Q x a b z) j) (O.Q x a b z) :=
    ⟨hAt.2.2.2.2.1 _ j hj, hAt.2.2.2.2.2.1 _ j _ hj⟩
  have hSameK : AtlasSame O.OY O.phiY (O.Q x (O.modPatch (ref k)).1 (O.modPatch (ref k)).2
      (p1p1Coord (a, b) (O.modPatch (ref k)) z))
      (ref k, atlasCoord O.phiY (O.Q x (O.modPatch (ref k)).1 (O.modPatch (ref k)).2
        (p1p1Coord (a, b) (O.modPatch (ref k)) z)) (ref k)) :=
    ⟨hInK, rfl⟩
  have hJK1 : AtlasSame O.OY O.phiY (j, atlasCoord O.phiY (O.Q x a b z) j)
      (O.Q x (O.modPatch (ref k)).1 (O.modPatch (ref k)).2 (p1p1Coord (a, b) (O.modPatch (ref k)) z)) := by
    have h := hAt.2.2.2.2.2.2.1 j _ _ _ hSameJ.1 (by rw [hSameJ.2]; exact hSameSky.1)
    exact ⟨h.1, by rw [← h.2, hSameJ.2, hSameSky.2]⟩
  have hJK : AtlasSame O.OY O.phiY (j, atlasCoord O.phiY (O.Q x a b z) j)
      (ref k, atlasCoord O.phiY (O.Q x (O.modPatch (ref k)).1 (O.modPatch (ref k)).2
        (p1p1Coord (a, b) (O.modPatch (ref k)) z)) (ref k)) := by
    have h := hAt.2.2.2.2.2.2.1 j _ _ _ hJK1.1 (by rw [hJK1.2]; exact hSameK.1)
    exact ⟨h.1, by rw [← h.2, hJK1.2, hSameK.2]⟩
  exact ⟨k, hJK.1, by rw [hJK.2]; exact hMemK⟩

private lemma h3c4_lift_transport_base {κ β₀ : Type} [Fintype β₀] {m n : ℕ}
    {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple (Fin m)} {O2' : IndependentOperatorTuple (Fin n)}
    {ref2 : Fin n → κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {comp : OpPhysicalComparison (Fin m) (Fin n)}
    {x2 : MPt} (hc0 : comp.affHom.base 0 = x2)
    {γ δ : Type} [Fintype γ] [Fintype δ]
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × β₀) (fun _ => O2) (fun _ => x2)
      (fun _ j q => (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j))
    (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a))
    (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => comp.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom (comp.affHom.base 0) b))
    (old2 : δ → Fin n × β₀)
    (hIdx : ∀ a, Ct.index (old2 a) = ref2 (N2.index a))
    (hFlat : ∀ s, N2.flat s = Ct.flat 0)
    (hSame : h4SameOriginalRootSliceV1 Ct N2 old2)
    (hRoot : IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi comp N1 N2) :
    let keep2 : MPt → Fin n → H3ModQ → Prop := fun _ b q =>
      ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b
    ∃ (N2' : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2) keep2),
      (∀ a, Ct.index (old2 a) = ref2 (N2'.index a)) ∧
      (∀ s, N2'.flat s = Ct.flat 0) ∧
      h4SameOriginalRootSliceV1 Ct N2' old2 ∧
      IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi comp N1 (hc0.symm ▸ N2') := by
  cases hc0
  exact ⟨N2, hIdx, hFlat, hSame, hRoot⟩

theorem S_j_6e_h3c4_prescribed_cover_arrow_lift_v1_v1
    (hLift : T_h_4c2c_moving_full_spin_original_root_lift_v1)
    (hAssembly : T_h_4c2c_rooted_comparison_assembly_and_id_v1)
    (hTwo : T_h_4c2c_moving_comp_two_part_arrow_v1) :
    T_j_6e_h3c4_prescribed_cover_arrow_lift_v1 := by
  intro Lam ι κ α₀ β₀ _ _ O1 O2 rho E phi psi h A oldS oldT V C1 C2 x2
    hO1 hO2 hArr hVo hVsub hCovV0 hCovVx2 hLoc2 hClk2 hCone2
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨W1, hW1_nhds, _, hMod1, _, _, _, _, _, _, _, _, _, _, _, hCF1_ne, f1, hf1_iso, hf1_an, hf1_cal⟩ :=
    hO1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q x2 :=
    (hLoc2.choose_spec.2.2.2 x2 (mem_of_mem_nhds hLoc2.choose_spec.1)).1
  have hMod2_x2 : OpIsLocallyStandardModuleAtV2 O2 x2 :=
    (hLoc2.choose_spec.2.2.2 x2 (mem_of_mem_nhds hLoc2.choose_spec.1)).2.2
  have hCov1_0 : h4c2c_chartsCoverSky O1 0 id O1.UY :=
    h3c4_lift_id_cover hAt1 (hMod1 0 (mem_of_mem_nhds hW1_nhds))
  rcases hLift Lam ι κ ι κ α₀ β₀ O1 O2 rho E phi psi h A hO1 hO2 hArr hLoc2 hClk2 oldS oldT
      id O1.UY id V hAt1.1 hCov1_0 hVo hVsub hCovV0 hCovVx2 with
    ⟨m, n, p₁, p₂, c₁, c₂, r₁, r₂, R1, R2, H, k, _, hBall2, _, _, hCov2_ref,
      hHbase, hGerm, hQuant, hLoc1', hLoc2', _, hRef2Near, _, T, hUnits,
      hConeLift, Cs, Ct, hAnchS, hAnchT, γ, δ, fγ, fδ, N1, N2, old1, old2,
      hIdx1, hIdx2, _, _, hFlat1, hFlat2, hSame1, hSame2, M, _⟩
  let := fγ
  let := fδ
  obtain ⟨W2, f2, hW2_nhds, _, hf2_at, hf2_an⟩ := hCone2
  obtain ⟨W, hW_nhds, _, hW_sub1, hW_maps2, _, hW_rho⟩ :=
    hConeLift W1 W2 hW1_nhds hW2_nhds f1 f2 hf1_iso (fun x hx => (hf2_at x hx).1)
      hf1_an hf2_an (fun x hx => ⟨hf1_cal x hx, hCF1_ne x hx⟩) (fun x hx => (hf2_at x hx).2.1)
  obtain ⟨W1', hW1'_nhds, _, _, _, _, _, _, _, _, _, _, _, _, _, hCF1'_ne, _⟩ :=
    R1.independent.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hConeIso : ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      ∀ᶠ x in 𝓝 (0 : MPt),
        R1.object.coneFrame x ≠ 0 ∧ R2.object.coneFrame (H.base x) ≠ 0 ∧
        f1IsConeLocalSystemIso (R2.object.coneLocSys (H.base x)) (R1.object.coneLocSys x) (hF x) ∧
        hF x ((false, false), false) f1CalibratedConePt * R1.object.coneFrame x =
          R2.object.coneFrame (H.base x) := by
    refine ⟨fun x I z => f2 (h.base x) I z / f1 x I z,
      Filter.mem_of_superset (Filter.inter_mem hW_nhds hW1'_nhds) fun x hx => ?_⟩
    have hCF1' : R1.object.coneFrame x ≠ 0 := hCF1'_ne x hx.2
    have hRho := hW_rho x hx.1
    have hRhoPt : f2 (h.base x) ((false, false), false) f1CalibratedConePt /
        f1 x ((false, false), false) f1CalibratedConePt ≠ 0 := by
      rw [(hf2_at (h.base x) (hW_maps2 hx.1)).2.1, hf1_cal x (hW_sub1 hx.1)]
      exact div_ne_zero (hf2_at (h.base x) (hW_maps2 hx.1)).2.2 (hCF1_ne x (hW_sub1 hx.1))
    exact ⟨hCF1', by rw [← hRho.2]; exact mul_ne_zero hRhoPt hCF1', hRho.1, hRho.2⟩
  have hHbase0 : H.base 0 = x2 := congrFun hHbase 0
  have hRootRaw : IsRootedOpPhysicalComparisonV1 R1.object R2.object rho E phi psi
      ⟨H, A, k, T, Classical.choose (Classical.choose_spec M)⟩ N1 N2 :=
    hAssembly.1 R1.independent R2.independent hQuant hUnits hLoc1' (by rwa [hHbase0]) hConeIso M
  obtain ⟨N2', hIdx2', hFlat2', hSame2', hRoot'⟩ :=
    h3c4_lift_transport_base (O2 := O2) (ref2 := id ∘ p₂)
      (comp := ⟨H, A, k, T, Classical.choose (Classical.choose_spec M)⟩)
      hHbase0 Ct N1 N2 old2 hIdx2 hFlat2 hSame2 hRootRaw
  have hOYraw := hTwo.1 (Q := R2) hO2 (fun b => (Metric.ball_subset_closedBall.trans (hBall2 b).2).trans
    (hVsub (p₂ b)))
  obtain ⟨_, _, hOY, _⟩ := hOYraw
  have hUYsub : ∀ b, R2.object.UY b ⊆ V ((id ∘ p₂) b) := fun b => by
    rw [R2.chart]; exact Metric.ball_subset_closedBall.trans (hBall2 b).2
  have hOY' : ∀ a b, R2.object.OY a b =
      {y ∈ O2.OY ((id ∘ p₂) a) ((id ∘ p₂) b) | y ∈ R2.object.UY a ∧
        O2.phiY ((id ∘ p₂) a) ((id ∘ p₂) b) y ∈ R2.object.UY b} := fun a b => by
    rw [R2.chart]; exact hOY a b
  exact ⟨m, n, R1.object, R2.object, id ∘ p₁, id ∘ p₂, R1.fromHom, R2.toHom,
    ⟨H, A, k, T, Classical.choose (Classical.choose_spec M)⟩, γ, δ, fγ, fδ,
    Cs, Ct, N1, N2', old1, old2, hHbase0,
    R1.independent, R2.independent, R1.finite, R2.finite, hUYsub, R2.phi, hOY', hLoc2', hRef2Near,
    R1.fromBase, R1.fromSrc.trans R1.chart.symm, R1.fromMap, R1.backward,
    R2.toBase, R2.toTgt.trans R2.chart.symm, R2.toInv, R2.forward,
    h3c4_lift_toHom_cover hAt2 hSky2 R2 hCov2_ref,
    hHbase, rfl, hGerm, hAnchS, hAnchT, hIdx1, hIdx2', hFlat1, hFlat2', hSame1, hSame2', hRoot'⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
