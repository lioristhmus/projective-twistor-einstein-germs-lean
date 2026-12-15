module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_retained_incidence_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_slit_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_fintype_anchored_canonical_slice_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical


private lemma h3d_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3d_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h3d_cal hO).1.1

private lemma h3d_modAt {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) : OpIsLocallyStandardModuleAtV2 O x := by
  rcases hSky with ⟨W, hWn, _, _, hW⟩
  exact (hW x (mem_of_mem_nhds hWn)).2.2

private def h3d_reindex_atlas {ι α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {x : MPt} {r : MPt → ι → H3ModQ → Prop}
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r)
    (e : β ≃ α) :
    H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => x) r where
  index := fun b => N.index (e b)
  X := fun b => N.X (e b)
  V := fun b => N.V (e b)
  open_base := fun b => N.open_base (e b)
  open_angle := fun b => N.open_angle (e b)
  standard := fun b => N.standard (e b)
  line := fun b => N.line (e b)
  lift := fun b => N.lift (e b)
  cover := fun s i q h => let ⟨a, ha⟩ := N.cover s i q h; ⟨e.symm a, by simpa using ha⟩
  flat := N.flat
  flat_iso := fun s ⟨b, hb⟩ => N.flat_iso s ⟨e b, hb⟩
  square := fun b1 b2 => N.square (e b1) (e b2)
  angular := fun b1 b2 => N.angular (e b1) (e b2)

private lemma h3d_same_reindex {ι κ α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {x : MPt → MPt} {y : MPt}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x rs}
    {N : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => R) (fun _ => y) rt}
    {old : β → α} (hSame : h4SameOriginalRootSliceV1 C N old) (e : γ ≃ β) :
    h4SameOriginalRootSliceV1 C (h3d_reindex_atlas N e) (old ∘ e) :=
  ⟨fun c => hSame.1 (e c), fun c s => hSame.2.1 (e c) s,
   fun c s q => hSame.2.2.1 (e c) s q, fun c s => hSame.2.2.2.1 (e c) s,
   fun c s hs p hp => hSame.2.2.2.2 (e c) s hs p hp⟩

private lemma h3d_direct_anchored_root
    (hRetRoot : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {Lam : ℂ} {ι κ α₀ : Type} [Fintype κ] [Fintype α₀]
    (O : IndependentOperatorTuple ι) (O' : IndependentOperatorTuple κ)
    (r : κ → ι) (x : MPt)
    (old : H4OriginalRootAtEndpointV1 (α := α₀) O x)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hRef : IsOpFiniteRefinementV2 O O' r)
    (hSky : h4HasLocalSkyModuleDataV1 O x) (hSky' : h4HasLocalSkyModuleDataV1 O' x)
    (hNear : h4IsOpRefinementNear O O' r x) :
    ∃ (k : ℕ)
      (N : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ => O') (fun _ => x)
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x a)),
      j6eRefRootSliceAnchoredTo r old N ∧ h4RootSliceStandardAtV1 N ∧
      N.flat x ((false, false), false) f1CalibratedConePt = O'.coneFrame x := by
  rcases hRetRoot (x := x) r (fun _ => x) old.atlas rfl hO hSky
      old.standard old.rootAnalytic old.canonical old.canonicalBase
      (fun j q _ => old.cover (O.modPatch (r j)).1 (O.modPatch (r j)).2 (q 0, q 1)) with
    ⟨C, hC1, hC2, hC3, hC4, hC5, hC6, hC7, _⟩
  have hAnc : h4AnchoredEndpointRootV1 (C := old) r C := ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7⟩
  rcases hRefSlice (B := MPt) (E := MPt) (fun _ => O) (fun _ => x) C 0 O' r
      (fun a q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x a) (h3d_at hO) hRef hNear
      (h3d_modAt hSky) (h3d_modAt hSky') (fun a => hO'.1.1 a)
      (fun a q hq => ⟨hq, ⟨a, rfl⟩, (hNear.self_of_nhds).2.2.1 a hq⟩) with
    ⟨γ, fγ, Nraw, oldRaw, hIdx, hx, hV, _, hStd, hFl, _, hSq, hBf, _, _, hGerm⟩
  let _ : Fintype γ := fγ
  have hSameRaw : h4SameOriginalRootSliceV1 C Nraw oldRaw :=
    ⟨fun a => ⟨hx a, by rw [hV a]; exact Set.inter_subset_left⟩, hStd, hSq, hBf,
     fun a s hs p hp => ⟨hx a, ⟨(hV a ▸ hp.1).1, hp.2⟩, hGerm a s hs p hp⟩⟩
  let e : Fin (Fintype.card γ) ≃ γ := (Fintype.equivFin γ).symm
  let N := h3d_reindex_atlas Nraw e
  have hSame : h4SameOriginalRootSliceV1 C N (oldRaw ∘ e) := h3d_same_reindex hSameRaw e
  refine ⟨Fintype.card γ, N,
    ⟨fun _ _ h => h, C, oldRaw ∘ e, hAnc, fun a => hIdx (e a), hFl, hSame⟩,
    hCoverAnc.2.2.2.2.2.1 hO hSky old C hAnc N (oldRaw ∘ e) hSame, ?_⟩
  change Nraw.flat x ((false, false), false) f1CalibratedConePt = O'.coneFrame x
  rw [hFl x, hC4 0, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  exact old.reference

theorem S_j_6e_h3d_fintype_anchored_canonical_slice_v1_v1
    (hRetRoot : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1) :
    T_j_6e_h3d_fintype_anchored_canonical_slice_v1 := by
  intro Lam ι κ α₀ _ _ O O' r x old hO hO' hRef hSky hSky' hNear
  exact h3d_direct_anchored_root hRetRoot hRefSlice hCoverAnc O O' r x old hO hO' hRef hSky hSky' hNear

end ProjectiveTwistorEinsteinGerms.Cards

end
