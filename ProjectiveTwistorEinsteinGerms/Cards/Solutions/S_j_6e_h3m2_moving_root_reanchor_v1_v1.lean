module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_slit_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_retained_incidence_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m2_moving_root_reanchor_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Basic Sky & Module Helpers -/

private lemma h3m2_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3m2_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h3m2_cal hO).1.1

private lemma h3m2_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3m2_sky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h3m2_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases h3m2_locMod hO with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h3m2_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩

private lemma h3m2_modAt {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) : OpIsLocallyStandardModuleAtV2 O x := by
  rcases hSky with ⟨W, hWn, _, _, hW⟩
  exact (hW x (mem_of_mem_nhds hWn)).2.2

private lemma h3m2_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι}
    {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h3m2_id_cover {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) {V : ι → Set P9Pt}
    (hV : ∀ a b z i, AtlasInChart O.OY (O.Q x a b z) i → atlasCoord O.phiY (O.Q x a b z) i ∈ V i) :
    h4c2c_chartsCoverSky O x id V := fun a b z => by
  rcases (h3m2_modAt hSky).2.2.2.1 a b z with ⟨j, h1, h2, hIn⟩
  exact ⟨j, h1, h2, hIn, hV _ _ _ j hIn⟩

private lemma h3m2_cone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun k => by
    fin_cases k; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst)).inter
    (isOpen_ne.preimage continuous_snd)

private lemma h3m2_rootTrans_self_one {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hM : OpIsLocallyStandardModuleAtV2 O x)
    {i : ι} {pt : (ℂ × ℂ) × ℂ} (hOv : pt ∈ opModDomOv O x i i) :
    O.rootTrans i i x (O.modPatch i).1 (O.modPatch i).2 pt.1 = 1 := by
  have hSelf : p1p1Coord (O.modPatch i) (O.modPatch i) pt.1 = pt.1 := by
    ext <;> simp [p1p1Coord, p1FactorCoord]
  have hEq := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i i pt hOv
  have hsf := (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i pt hOv.1).2
  have hIn := ((hM.2.1 i pt.1 pt.2).mp hOv.1).2
  have hMemU : atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i ∈ O.UY i :=
    ((h3m2_at hO).2.1 i _).2 ((h3m2_at hO).2.2.2.2.1 _ i hIn)
  have hc1 : O.cY i i (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i) = 1 :=
    (h3m2_cal hO).1.2.1.1.2.1 i _ hMemU
  dsimp only at hEq
  rw [hSelf, hc1, one_mul] at hEq
  exact mul_right_cancel₀ hsf (by simpa using hEq.symm)

/-! ### Section 2: Reindexing & Direct `Fin`-Indexed Anchored Root Slice Builder -/

private def h3m2_reindex_atlas {ι α β : Type} [Fintype α] [Fintype β]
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

private lemma h3m2_same_reindex {ι κ α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {x : MPt → MPt} {y : MPt}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x rs}
    {N : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => R) (fun _ => y) rt}
    {old : β → α} (hSame : h4SameOriginalRootSliceV1 C N old) (e : γ ≃ β) :
    h4SameOriginalRootSliceV1 C (h3m2_reindex_atlas N e) (old ∘ e) :=
  ⟨fun c => hSame.1 (e c), fun c s => hSame.2.1 (e c) s,
   fun c s q => hSame.2.2.1 (e c) s q, fun c s => hSame.2.2.2.1 (e c) s,
   fun c s hs p hp => hSame.2.2.2.2 (e c) s hs p hp⟩

private lemma h3m2_direct_anchored_root
    (hRetRoot : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {Lam : ℂ} {ι α₀ : Type} [Fintype α₀] {m : ℕ}
    (O : IndependentOperatorTuple ι) (O' : IndependentOperatorTuple (Fin m))
    (r : Fin m → ι) (x : MPt)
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
      (fun a q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x a) (h3m2_at hO) hRef hNear
      (h3m2_modAt hSky) (h3m2_modAt hSky') (fun a => hO'.1.1 a)
      (fun a q hq => ⟨hq, ⟨a, rfl⟩, (hNear.self_of_nhds).2.2.1 a hq⟩) with
    ⟨γ, fγ, Nraw, oldRaw, hIdx, hx, hV, _, hStd, hFl, _, hSq, hBf, _, _, hGerm⟩
  let _ : Fintype γ := fγ
  have hSameRaw : h4SameOriginalRootSliceV1 C Nraw oldRaw :=
    ⟨fun a => ⟨hx a, by rw [hV a]; exact Set.inter_subset_left⟩, hStd, hSq, hBf,
     fun a s hs p hp => ⟨hx a, ⟨(hV a ▸ hp.1).1, hp.2⟩, hGerm a s hs p hp⟩⟩
  let e : Fin (Fintype.card γ) ≃ γ := (Fintype.equivFin γ).symm
  let N := h3m2_reindex_atlas Nraw e
  have hSame : h4SameOriginalRootSliceV1 C N (oldRaw ∘ e) := h3m2_same_reindex hSameRaw e
  refine ⟨Fintype.card γ, N,
    ⟨fun _ _ h => h, C, oldRaw ∘ e, hAnc, fun a => hIdx (e a), hFl, hSame⟩,
    hCoverAnc.2.2.2.2.2.1 hO hSky old C hAnc N (oldRaw ∘ e) hSame, ?_⟩
  change Nraw.flat x ((false, false), false) f1CalibratedConePt = O'.coneFrame x
  rw [hFl x, hC4 0, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  exact old.reference

/-! ### Section 3: Moving `Fin`-Indexed Anchored Root Re-Anchoring -/

private lemma h3m2_read_eq_anchored (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {Lam : ℂ} {ι₀ α₁₀ νA γA γB : Type} [Fintype α₁₀] [Fintype νA] [Fintype γA] [Fintype γB] {m₀ : ℕ}
    {O : IndependentOperatorTuple ι₀} {O' : IndependentOperatorTuple (Fin m₀)} {x : MPt}
    {r : Fin m₀ → ι₀} {rA : νA → ι₀}
    (old : H4OriginalRootAtEndpointV1 (α := α₁₀) O x)
    (CA : H1SlitProjectiveCalibrationAtlasV1 (α := νA × α₁₀) (fun _ => O) (fun _ => x)
      (fun _ i q => (∃ a, rA a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i))
    (CB : H1SlitProjectiveCalibrationAtlasV1 (α := Fin m₀ × α₁₀) (fun _ => O) (fun _ => x)
      (fun _ i q => (∃ b, r b = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i))
    {kA kB : MPt → Fin m₀ → H3ModQ → Prop}
    (NA : H1SlitProjectiveCalibrationAtlasV1 (α := γA) (fun _ => O') (fun _ => x) kA)
    (NB : H1SlitProjectiveCalibrationAtlasV1 (α := γB) (fun _ => O') (fun _ => x) kB)
    (oA : γA → νA × α₁₀) (oB : γB → Fin m₀ × α₁₀)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hSky : h4HasLocalSkyModuleDataV1 O x)
    (hNear : h4IsOpRefinementNear O O' r x)
    (hAA : h4AnchoredEndpointRootV1 (C := old) rA CA) (hAB : h4AnchoredEndpointRootV1 (C := old) r CB)
    (hSA : h4SameOriginalRootSliceV1 CA NA oA) (hIA : ∀ a, CA.index (oA a) = r (NA.index a))
    (hSB : h4SameOriginalRootSliceV1 CB NB oB) (hIB : ∀ b, CB.index (oB b) = r (NB.index b))
    {a : γA} {b : γB} (ha : x ∈ NA.X a) (hb : x ∈ NB.X b)
    (hEqIdx : NA.index a = NB.index b) {p : (ℂ × ℂ) × ℂ}
    (hpA : p ∈ h1SymbolCone (NA.V a)) (hpB : p ∈ h1SymbolCone (NB.V b))
    (wB : H1RootGermRepV1 O' x (NB.index b) p) :
    h1GermAngularReadV1 (NB.line b) x hb p hpB (Quot.mk _ wB) =
      h1GermAngularReadV1 (NA.line a) x ha p hpA (Quot.mk _ (hEqIdx.symm ▸ wB)) := by
  have hW : ∀ (i j : Fin m₀) (hEq : i = j) (w : H1RootGermRepV1 O' x j p),
      (hEq.symm ▸ w : H1RootGermRepV1 O' x i p).W = w.W ∧
      (hEq.symm ▸ w : H1RootGermRepV1 O' x i p).rep.val = w.rep.val := by
    rintro i _ rfl _; exact ⟨rfl, rfl⟩
  have hMod := h3m2_modAt hSky
  have hSubDom := (hNear.self_of_nhds).2.2.1 (NB.index b)
  have hSelf : ∀ q : ℂ × ℂ, p1p1Coord (O.modPatch (r (NB.index b))) (O.modPatch (r (NB.index b))) q = q := fun q => by
    ext <;> simp [p1p1Coord, p1FactorCoord]
  have hOvSelf : ∀ pt ∈ wB.W, pt ∈ opModDomOv O x (r (NB.index b)) (r (NB.index b)) := fun pt hpt => by
    have hD : pt ∈ O.modDom x (r (NB.index b)) := hSubDom (wB.lift.2.2.2.2.2.1 hpt)
    have hC := (hMod.2.1 (r (NB.index b)) pt.1 pt.2).mp hD
    have hPh := hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)
    exact ⟨hD, fun h => (h rfl).elim, fun h => (h rfl).elim, hC.2, hC.2,
      (hPh.2.1 _ _ pt.1 pt.2 hC.1).2.1 _ _ hC.2 hC.2, by rw [hSelf]; exact hD⟩
  have hOvPair : OpModOvPair O x (r (NB.index b)) (r (NB.index b)) wB.W wB.W :=
    ⟨wB.lift.2.2.2.1, wB.lift.2.2.2.2.1, hOvSelf, wB.lift.2.2.2.1, wB.lift.2.2.2.2.1, hOvSelf,
     fun pt hpt => by rwa [hSelf]⟩
  have hTau := hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (r (NB.index b)) wB.W 0 wB.rep.val hOvPair wB.rep.property
  have hWcast := hW (NA.index a) (NB.index b) hEqIdx wB
  have hRatio := hCoverAnc.2.2.2.2.2.2.2 hO hSky old hAA hSA hIA hAB hSB hIB ha hb hpA hpB
    ⟨by rw [hEqIdx]; exact hSelf p.1, rfl⟩ (hEqIdx.symm ▸ wB) wB
    ⟨wB.W, wB.lift.2.2.2.1, wB.lift.2.2.2.2.1, wB.at_point, Subset.rfl, by rw [hEqIdx]; exact hOvSelf,
      fun pt hpt => by rw [hWcast.1, hEqIdx, hSelf]; exact hpt,
      fun d pt hpt => by rw [hWcast.2, hEqIdx]; exact (hTau d pt hpt).symm⟩
  have hOne : O.rootTrans (r (NB.index b)) (r (NA.index a)) x
      (O.modPatch (r (NB.index b))).1 (O.modPatch (r (NB.index b))).2 p.1 = 1 := by
    rw [hEqIdx]; exact h3m2_rootTrans_self_one hO hMod (hOvSelf p wB.at_point)
  rw [hRatio, hOne, one_mul]

private lemma h3m2_cast_atlas_eq {ι γ : Type} [Fintype γ] {O : IndependentOperatorTuple ι}
    {x y : MPt} (h : y = x) {r : MPt → MPt → ι → H3ModQ → Prop}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => x) (r x)) :
    (h.symm ▸ A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => y) (r y)).index = A.index ∧
    (h.symm ▸ A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => y) (r y)).X = A.X ∧
    (h.symm ▸ A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => y) (r y)).V = A.V ∧
    (h.symm ▸ A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => y) (r y)).flat y = A.flat x := by
  subst h; exact ⟨rfl, rfl, rfl, rfl⟩

private lemma h3m2_single_read {ι₀ α' : Type} [Fintype α'] {O₀ : IndependentOperatorTuple ι₀} {x : MPt}
    {r' : MPt → ι₀ → H3ModQ → Prop}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ : MPt => O₀) (fun _ : MPt => x) r')
    (a : α') (hx : x ∈ A.X a) {i₀ : ι₀} (hIdx : A.index a = i₀)
    {p₀ : (ℂ × ℂ) × ℂ} (hp : p₀ ∈ h1SymbolCone (A.V a)) (w : H1RootGermRepV1 O₀ x i₀ p₀) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 A hx hIdx) x (Set.mem_singleton _) p₀ hp (Quot.mk _ w) =
    h1GermAngularReadV1 (A.line a) x hx p₀ hp (Quot.mk _ (hIdx ▸ w)) := by
  cases hIdx; rfl

private lemma h3m2_swap_anchored_roots
    (hRetRoot : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {Lam : ℂ} {ι κ α₀ β₀ ν₁ ν₂ γ₁ γ₂ : Type}
    [Fintype α₀] [Fintype β₀] [Fintype ν₁] [Fintype ν₂] [Fintype γ₁] [Fintype γ₂] {m n : ℕ}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (O1' : IndependentOperatorTuple (Fin m)) (O2' : IndependentOperatorTuple (Fin n))
    (r1 : Fin m → ι) (r2 : Fin n → κ) (r1A : ν₁ → ι) (r2A : ν₂ → κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point) (x2 : MPt)
    (c : OpPhysicalComparison (Fin m) (Fin n))
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 x2)
    (CsA : H1SlitProjectiveCalibrationAtlasV1 (α := ν₁ × α₀) (fun _ => O1) (fun _ => (0 : MPt))
      (fun _ i q => (∃ a, r1A a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
    (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := ν₂ × β₀) (fun _ => O2) (fun _ => x2)
      (fun _ j q => (∃ b, r2A b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j))
    {r_s : MPt → Fin m → H3ModQ → Prop} {r_t : MPt → Fin n → H3ModQ → Prop}
    (Cs_raw : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1') (fun _ => (0 : MPt)) r_s)
    (Ct_raw : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ => O2') (fun _ => x2) r_t)
    (old1 : γ₁ → ν₁ × α₀) (old2 : γ₂ → ν₂ × β₀) (hc0 : c.affHom.base 0 = x2)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO2' : IsIndependentOperatorObjectV2 Lam O2')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' r1) (hRef2 : IsOpFiniteRefinementV2 O2 O2' r2)
    (hSky2 : h4HasLocalSkyModuleDataV1 O2 x2) (hSky2' : h4HasLocalSkyModuleDataV1 O2' x2)
    (hNear2 : h4IsOpRefinementNear O2 O2' r2 x2)
    (hAnc1A : h4AnchoredEndpointRootV1 (C := oldS) r1A CsA)
    (hAnc2A : h4AnchoredEndpointRootV1 (C := oldT) r2A CtA)
    (hIdx1 : ∀ a, CsA.index (old1 a) = r1 (Cs_raw.index a))
    (hIdx2 : ∀ b, CtA.index (old2 b) = r2 (Ct_raw.index b))
    (hFl1 : ∀ s, Cs_raw.flat s = CsA.flat 0) (hFl2 : ∀ s, Ct_raw.flat s = CtA.flat 0)
    (hKeep1 : ∀ a q, ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a → r_s 0 a q)
    (hKeep2 : ∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b → r_t x2 b q)
    (hSame1 : h4SameOriginalRootSliceV1 CsA Cs_raw old1)
    (hSame2 : h4SameOriginalRootSliceV1 CtA Ct_raw old2)
    (hc : IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi c Cs_raw (hc0.symm ▸ Ct_raw)) :
    ∃ (k1 k2 : ℕ)
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k1) (fun _ => O1') (fun _ => (0 : MPt))
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a))
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2) (fun _ => O2') (fun _ => x2)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b)),
      j6eRefRootSliceAnchoredTo r1 oldS Cs ∧ j6eRefRootSliceAnchoredTo r2 oldT Ct ∧
      h4RootSliceStandardAtV1 Cs ∧ h4RootSliceStandardAtV1 Ct ∧
      IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi c Cs (hc0.symm ▸ Ct) := by
  rcases h3m2_direct_anchored_root hRetRoot hRefSlice hCoverAnc O1 O1' r1 0 oldS hO1 hO1' hRef1
      (h3m2_sky0 hO1) (h3m2_sky0 hO1') (h3m2_near0 hRef1) with
    ⟨k1, Cs, hAncS, hStdS, hFlS⟩
  rcases h3m2_direct_anchored_root hRetRoot hRefSlice hCoverAnc O2 O2' r2 x2 oldT hO2 hO2' hRef2
      hSky2 hSky2' hNear2 with
    ⟨k2, Ct, hAncT, hStdT, hFlT⟩
  rcases hAncS.2 with ⟨Cs_O, oldS_d, hAncS_O, hIdxS_d, hFlS_d, hSameS_d⟩
  rcases hAncT.2 with ⟨Ct_O, oldT_d, hAncT_O, hIdxT_d, hFlT_d, hSameT_d⟩
  have hSlitAll := hFaith.2.2.2 Cs_raw (hc0.symm ▸ Ct_raw) (hc0.symm ▸ Ct_raw) hO1' hO2'
    (hc0.symm ▸ hSky2') (fun _ => rfl) hc
    (fun i j Ws Wt hP d v hv => ((hc.2.2.2.2.2.2.2.1 i j).1 Ws Wt hP).2.2.2 d v hv)
    (hFaith.2.2.1.1 Cs_raw (hc0.symm ▸ Ct_raw) hO1' hO2' hc)
  have hGl : h4HasSliceGluedModuleMapsV1 O1' O2' c.affHom c.kOp c.TOp Cs (hc0.symm ▸ Ct) := by
    have hT0 : ∀ (y : MPt) (hy : y = x2),
        h4RootSliceStandardAtV1 (hy.symm ▸ Ct) ∧
        (hy.symm ▸ Ct).flat y ((false, false), false) f1CalibratedConePt = O2'.coneFrame y := by
      rintro _ rfl; exact ⟨hStdT, hFlT⟩
    exact hGluing O1' O2' c.affHom c.spin c.kOp hO1' hO2' hc.1 hc.2.2.2.2.1 hc.1.1.continuousAt
      hc.1.2.2.2.2.2.2.2.2.2.2.2.2.2 (h3m2_sky0 hO1') (hc0.symm ▸ hSky2')
      (h3m2_id_cover (h3m2_sky0 hO1') hc.2.2.1)
      (by rw [hc0]; exact h3m2_id_cover hSky2' (fun a b z j hj => by
        have := (hc.2.2.2.1 a b z j (by rwa [hc0])).1; rwa [hc0] at this))
      c.TOp hc.2.2.2.2.2.1 Cs (hc0.symm ▸ Ct) hStdS (hT0 _ hc0).1
      (fun _ _ _ hq => by simpa using hq.1.1)
      (fun _ _ _ hq => by simpa using hq.1.1)
      hFlS (hT0 _ hc0).2
  rcases hGl with ⟨cover, _, _, hCov, _⟩
  refine ⟨k1, k2, Cs, Ct, hAncS, hAncT, hStdS, hStdT,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, cover, hCov, ?_⟩
  intro R2 _
  have hR2spec := R2.P.spec
  have hOpenAngle : ContinuousOn R2.P.angle R2.P.target := hR2spec.2.2.2.2.2.1.continuousOn
  have hOpenAngleInv : ContinuousOn R2.P.angleInv R2.P.source := hR2spec.2.2.2.2.2.2.1.continuousOn
  refine ⟨?_, ?_⟩
  · intro q hq
    rcases Cs.lift R2.s 0 R2.source_base with ⟨Us0, hUs0⟩
    rcases (hc0.symm ▸ Ct).lift R2.t (c.affHom.base 0) R2.target_base with ⟨Ut0, hUt0⟩
    let Vt := R2.window ∩ R2.P.angle ⁻¹' (R2.P.source ∩ Cs.V R2.s)
    let Vs := R2.P.source ∩ R2.P.angleInv ⁻¹' Vt
    have hPreOpen : IsOpen Vt :=
      (hOpenAngle.mono R2.in_parent).isOpen_inter_preimage Metric.isOpen_ball (hR2spec.2.1.inter (Cs.open_angle R2.s))
    have hVsOpen : IsOpen Vs := hOpenAngleInv.isOpen_inter_preimage hR2spec.2.1 hPreOpen
    have hVsSub : Vs ⊆ R2.P.source ∩ Cs.V R2.s := fun u hu => by
      rw [← (hR2spec.2.2.2.2.2.2.2.2.1 u hu.1).2]; exact hu.2.2
    have hqMem : q ∈ Vt := ⟨hq, (hR2spec.2.2.2.2.2.2.2.1 q (R2.in_parent hq)).1, R2.in_source hq⟩
    have hLs : OpModDomLiftsInto O1' 0 R2.P.i Us0 (h1SymbolCone Vs) := by
      rw [← R2.source_index]
      exact ⟨hUs0.1, hUs0.2.1, hUs0.2.2.1, h3m2_cone_open hVsOpen,
        fun pt hpt => ⟨hpt.2, fun s hs => ⟨hpt.1, mul_ne_zero hs hpt.2⟩⟩,
        fun pt hpt => hUs0.2.2.2.2.2.1 ⟨(hVsSub hpt.1).2, hpt.2⟩,
        fun pt hpt => hUs0.2.2.2.2.2.2 pt ⟨(hVsSub hpt.1).2, hpt.2⟩⟩
    have hLt : OpModDomLiftsInto O2' (c.affHom.base 0) R2.P.j Ut0 (h1SymbolCone Vt) := by
      rw [← R2.target_index]
      exact ⟨hUt0.1, hUt0.2.1, hUt0.2.2.1, h3m2_cone_open hPreOpen,
        fun pt hpt => ⟨hpt.2, fun s hs => ⟨hpt.1, mul_ne_zero hs hpt.2⟩⟩,
        fun pt hpt => hUt0.2.2.2.2.2.1 ⟨R2.in_target hpt.1.1, hpt.2⟩,
        fun pt hpt => hUt0.2.2.2.2.2.2 pt ⟨R2.in_target hpt.1.1, hpt.2⟩⟩
    exact ⟨Vs, Vt, Us0, Ut0, hVsOpen, hPreOpen,
      ⟨(hR2spec.2.2.2.2.2.2.2.1 q (R2.in_parent hq)).1,
        by show R2.P.angleInv (R2.P.angle q) ∈ Vt
           rw [(hR2spec.2.2.2.2.2.2.2.1 q (R2.in_parent hq)).2.1]; exact hqMem⟩,
      hqMem, hVsSub, Set.inter_subset_left,
      fun u hu => ⟨hu.2.1, by show R2.P.angleInv (R2.P.angle u) ∈ Vt
                              rw [(hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent hu.1)).2.1]; exact hu⟩,
      fun _ hu => hu.2, hLs, hLt⟩
  · intro q hq Vs Vt hVsO hVs hVtO hVt hMap _ Us Ut Ls Lt Is It zs zt hzs hzt ps pt hps hpt hs ht v
    have hPair : OpCompModPair O1' O2' c.affHom R2.P.i R2.P.j (h1SymbolCone Vs) (h1SymbolCone Vt) := by
      refine ⟨Ls.2.2.2.1, Ls.2.2.2.2.1, fun u hu => hR2spec.2.2.2.1 ⟨(hVs hu.1).1, hu.2⟩,
        Lt.2.2.2.1, Lt.2.2.2.2.1, fun u hu => hR2spec.2.2.2.2.1 ⟨R2.in_parent (hVt hu.1), hu.2⟩, fun u hu => ?_⟩
      have hAng := hR2spec.2.2.2.2.2.2.2.1 ![u.1.1, u.1.2] (R2.in_parent (hVt hu.1))
      have hEq : ![R2.P.angle ![u.1.1, u.1.2] 0, R2.P.angle ![u.1.1, u.1.2] 1] = R2.P.angle ![u.1.1, u.1.2] := by
        funext k; fin_cases k <;> rfl
      exact ⟨(R2.P.angle ![u.1.1, u.1.2] 0, R2.P.angle ![u.1.1, u.1.2] 1), ⟨by simpa [hEq] using hMap hu.1, hu.2⟩,
        by simpa using hAng.2.2⟩
    have hf : opModIsAnalytic 0 (h1SymbolCone Vt) (c.FMod R2.P.i R2.P.j v.val) :=
      ((hc.2.2.2.2.2.2.2.1 R2.P.i R2.P.j).1 _ _ hPair).2.2.2 0 v.val v.property
    refine ⟨hf, ?_⟩
    have hqVt : q ∈ Vt := by
      have hqEq : ![pt.1.1, pt.1.2] = q := by funext k; fin_cases k <;> simp [hpt]
      simpa [hqEq] using ht.1
    have hAngQ : R2.P.angle q ∈ Vs := hMap hqVt
    have hDomS : ((R2.P.angle q 0, R2.P.angle q 1), (1 : ℂ)) ∈ O1'.modDom 0 R2.P.i :=
      Ls.2.2.2.2.2.1 ⟨by
        have hEq : ![R2.P.angle q 0, R2.P.angle q 1] = R2.P.angle q := by funext k; fin_cases k <;> rfl
        rw [hEq]; exact hAngQ, one_ne_zero⟩
    have hDomT : ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 R2.P.j := by
      have h1 : ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom (c.affHom.base 0) R2.P.j :=
        Lt.2.2.2.2.2.1 ⟨by
          have hEq : ![q 0, q 1] = q := by funext k; fin_cases k <;> rfl
          change ![q 0, q 1] ∈ Vt; rw [hEq]; exact hqVt, one_ne_zero⟩
      exact (congrArg (fun x => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x R2.P.j) hc0).mp h1
    rcases Cs_raw.cover 0 R2.P.i (R2.P.angle q) (hKeep1 _ _ (by simpa using hDomS)) with ⟨s1, hs1Idx, hs1X, hs1V⟩
    rcases Ct_raw.cover x2 R2.P.j q (hKeep2 _ _ (by simpa using hDomT)) with ⟨t1, ht1Idx, ht1X, ht1V⟩
    have hGoodOpen : IsOpen (Vt ∩ Ct_raw.V t1 ∩ R2.P.angle ⁻¹' (Vs ∩ Cs_raw.V s1)) :=
      (hOpenAngle.mono (Set.inter_subset_left.trans (hVt.trans R2.in_parent))).isOpen_inter_preimage
        (hVtO.inter (Ct_raw.open_angle t1)) (hVsO.inter (Cs_raw.open_angle s1))
    rcases Metric.isOpen_iff.mp hGoodOpen q ⟨⟨hqVt, ht1V⟩, hAngQ, hs1V⟩ with ⟨r', hr'pos, hr'sub⟩
    have hCastRaw := h3m2_cast_atlas_eq (r := fun _ => r_t) hc0 Ct_raw
    have hCastCt := h3m2_cast_atlas_eq (r := fun z _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom z b) hc0 Ct
    let R1 : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs_raw (hc0.symm ▸ Ct_raw) :=
      { P := R2.P, s := s1, t := t1, source_index := hs1Idx,
        target_index := by rw [hCastRaw.1]; exact ht1Idx,
        source_base := hs1X,
        target_base := by rw [hCastRaw.2.1, hc0]; exact ht1X,
        center := q, radius := r', positive_radius := hr'pos,
        in_parent := fun u hu => R2.in_parent (hVt (hr'sub hu).1.1),
        in_target := fun u hu => by rw [hCastRaw.2.2.1]; exact (hr'sub hu).1.2,
        in_source := fun u hu => (hr'sub hu).2.2 }
    let Vt' := Metric.ball q r'; let Vs' := R2.P.source ∩ R2.P.angleInv ⁻¹' Vt'
    have hVs'O : IsOpen Vs' := hOpenAngleInv.isOpen_inter_preimage hR2spec.2.1 Metric.isOpen_ball
    have hVs'Sub : Vs' ⊆ Vs ∩ Cs_raw.V s1 := fun u hu => by
      rw [← (hR2spec.2.2.2.2.2.2.2.2.1 u hu.1).2]; exact (hr'sub hu.2).2
    have hVt'Sub : Vt' ⊆ Vt := fun u hu => (hr'sub hu).1.1
    have hLs' : OpModDomLiftsInto O1' 0 R2.P.i Us (h1SymbolCone Vs') :=
      ⟨Ls.1, Ls.2.1, Ls.2.2.1, h3m2_cone_open hVs'O,
       fun pt' hpt' => ⟨hpt'.2, fun s hs => ⟨hpt'.1, mul_ne_zero hs hpt'.2⟩⟩,
       fun pt' hpt' => Ls.2.2.2.2.2.1 ⟨(hVs'Sub hpt'.1).1, hpt'.2⟩,
       fun pt' hpt' => Ls.2.2.2.2.2.2 pt' ⟨(hVs'Sub hpt'.1).1, hpt'.2⟩⟩
    have hLt' : OpModDomLiftsInto O2' (c.affHom.base 0) R2.P.j Ut (h1SymbolCone Vt') :=
      ⟨Lt.1, Lt.2.1, Lt.2.2.1, h3m2_cone_open Metric.isOpen_ball,
       fun pt' hpt' => ⟨hpt'.2, fun s hs => ⟨hpt'.1, mul_ne_zero hs hpt'.2⟩⟩,
       fun pt' hpt' => Lt.2.2.2.2.2.1 ⟨hVt'Sub hpt'.1, hpt'.2⟩,
       fun pt' hpt' => Lt.2.2.2.2.2.2 pt' ⟨hVt'Sub hpt'.1, hpt'.2⟩⟩
    have hv' : opModIsAnalytic 0 (h1SymbolCone Vs') v.val := by
      have hSubH3 : opModToH3Set (h1SymbolCone Vs') ⊆ opModToH3Set (h1SymbolCone Vs) :=
        fun qt hqt => ⟨(hVs'Sub hqt.1).1, hqt.2⟩
      have hOpenH3 : IsOpen (opModToH3Set (h1SymbolCone Vs')) :=
        (h3m2_cone_open hVs'O).preimage
          (Continuous.prodMk (Continuous.prodMk ((continuous_apply 0).comp continuous_fst)
            ((continuous_apply 1).comp continuous_fst)) continuous_snd)
      exact ⟨fun d hd pt' hpt' => v.property.1 d hd pt' ⟨(hVs'Sub hpt'.1).1, hpt'.2⟩,
        hOpenH3, fun qt hqt s hs => ⟨hqt.1, mul_ne_zero hs hqt.2⟩,
        fun qt hqt => hqt.2,
        fun r => ⟨(v.property.2.2.2.2.1 r).1.mono hSubH3,
          fun qt hqt s hs => (v.property.2.2.2.2.1 r).2 qt (hSubH3 hqt) s hs⟩,
        fun K hK hKsub => v.property.2.2.2.2.2 K hK (hKsub.trans hSubH3)⟩
    have hps' : ps ∈ h1SymbolCone Vs' :=
      ⟨⟨(hVs hs.1).1, by
        have hEq : ![ps.1.1, ps.1.2] = R2.P.angle q := by funext k; fin_cases k <;> simp [hps]
        change R2.P.angleInv ![ps.1.1, ps.1.2] ∈ Metric.ball q r'
        rw [hEq, (hR2spec.2.2.2.2.2.2.2.1 q (R2.in_parent hq)).2.1]; exact Metric.mem_ball_self hr'pos⟩, hs.2⟩
    have hpt' : pt ∈ h1SymbolCone Vt' :=
      ⟨by
        have hEq : ![pt.1.1, pt.1.2] = q := by funext k; fin_cases k <;> simp [hpt]
        change ![pt.1.1, pt.1.2] ∈ Metric.ball q r'
        rw [hEq]; exact Metric.mem_ball_self hr'pos, ht.2⟩
    rcases (hSlitAll R1).2 q (Metric.mem_ball_self hr'pos) Vs' Vt' hVs'O
      (fun u hu => ⟨(hVs (hVs'Sub hu).1).1, (hVs'Sub hu).2⟩) Metric.isOpen_ball Subset.rfl
      (fun u hu => ⟨(hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent (hVt (hVt'Sub hu)))).1,
        by show R2.P.angleInv (R2.P.angle u) ∈ Vt'
           rw [(hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent (hVt (hVt'Sub hu)))).2.1]; exact hu⟩)
      (fun _ hu => hu.2) Us Ut hLs' hLt' Is It zs zt hzs hzt hps hpt hps' hpt' ⟨v.val, hv'⟩ with ⟨hf', hEq1, hEq2⟩
    have hFlatS : Cs.flat 0 = Cs_raw.flat 0 := by rw [hFlS_d 0, hAncS_O.2.2.2.1 0, hFl1 0, hAnc1A.2.2.2.1 0]
    have hFlatT : (hc0.symm ▸ Ct).flat (c.affHom.base 0) = (hc0.symm ▸ Ct_raw).flat (c.affHom.base 0) := by
      rw [hCastCt.2.2.2, hCastRaw.2.2.2, hFlT_d x2, hAncT_O.2.2.2.1 0, hFl2 x2, hAnc2A.2.2.2.1 0]
    have hpsCs : ps ∈ h1SymbolCone (Cs.V R2.s) := ⟨(hVs hs.1).2, hs.2⟩
    have hpsRaw : ps ∈ h1SymbolCone (Cs_raw.V R1.s) := ⟨(hVs'Sub hps'.1).2, hps'.2⟩
    have hSrcEq :
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cs R2.source_base R2.source_index)
          0 (Set.mem_singleton _) (Cs.flat 0) Is zs hpsCs (Quot.mk _ ⟨Us, _, Ls, hs, v⟩) =
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cs_raw R1.source_base R1.source_index)
          0 (Set.mem_singleton _) (Cs_raw.flat 0) Is zs hpsRaw
          (Quot.mk _ ⟨Us, _, hLs', hps', ⟨v.val, hv'⟩⟩) := by
      have hRestr : (Quot.mk (H1RootGermRelV1 (O := O1') (x := 0) (i := R2.P.i) (p := ps))
          ⟨Us, _, Ls, hs, v⟩ : H1RootGermV1 O1' 0 R2.P.i ps) =
          Quot.mk _ ⟨Us, _, hLs', hps', ⟨v.val, hv'⟩⟩ :=
        Quot.sound ⟨Us, h1SymbolCone Vs', hLs', hps', Subset.rfl, Subset.rfl,
          fun u hu => ⟨(hVs'Sub hu.1).1, hu.2⟩, Subset.rfl, ⟨v.val, hv'⟩, ⟨v.val, hv'⟩,
          fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩
      rw [hRestr]; unfold h1GermSlitReadV1; rw [hFlatS]; congr 1
      have hR_cs := h3m2_single_read Cs R2.s R2.source_base R2.source_index hpsCs ⟨Us, _, hLs', hps', ⟨v.val, hv'⟩⟩
      have hR_raw := h3m2_single_read Cs_raw R1.s R1.source_base R1.source_index hpsRaw ⟨Us, _, hLs', hps', ⟨v.val, hv'⟩⟩
      have hE := h3m2_read_eq_anchored hCoverAnc oldS CsA Cs_O Cs_raw Cs old1 oldS_d hO1 (h3m2_sky0 hO1)
        (h3m2_near0 hRef1) hAnc1A hAncS_O hSame1 hIdx1 hSameS_d hIdxS_d hs1X R2.source_base
        (hs1Idx.trans R2.source_index.symm) hpsRaw hpsCs
        (R2.source_index ▸ ⟨Us, _, hLs', hps', ⟨v.val, hv'⟩⟩)
      have hCastEq : ∀ (i0 i1 i2 : Fin m) (h1 : i1 = i0) (h2 : i2 = i0) (w : H1RootGermRepV1 O1' 0 i0 ps),
          ((h1.trans h2.symm).symm ▸ (h2 ▸ w) : H1RootGermRepV1 O1' 0 i1 ps) = (h1 ▸ w) := by
        rintro _ _ _ rfl rfl _; rfl
      rw [hCastEq _ _ _ hs1Idx R2.source_index _] at hE
      exact hR_cs.trans (hE.trans hR_raw.symm)
    have hTgtEq :
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 (hc0.symm ▸ Ct) R2.target_base R2.target_index)
          (c.affHom.base 0) (Set.mem_singleton _) ((hc0.symm ▸ Ct).flat (c.affHom.base 0)) It zt
          ⟨R2.in_target (hVt ht.1), ht.2⟩ (Quot.mk _ ⟨Ut, _, Lt, ht, ⟨c.FMod R2.P.i R2.P.j v.val, hf⟩⟩) =
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 (hc0.symm ▸ Ct_raw) R1.target_base R1.target_index)
          (c.affHom.base 0) (Set.mem_singleton _) ((hc0.symm ▸ Ct_raw).flat (c.affHom.base 0)) It zt
          ⟨R1.in_target hpt'.1, hpt'.2⟩ (Quot.mk _ ⟨Ut, _, hLt', hpt', ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩⟩) := by
      have hRestr : (Quot.mk (H1RootGermRelV1 (O := O2') (x := c.affHom.base 0) (i := R2.P.j) (p := pt))
          ⟨Ut, _, Lt, ht, ⟨c.FMod R2.P.i R2.P.j v.val, hf⟩⟩ : H1RootGermV1 O2' (c.affHom.base 0) R2.P.j pt) =
          Quot.mk _ ⟨Ut, _, hLt', hpt', ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩⟩ :=
        Quot.sound ⟨Ut, h1SymbolCone Vt', hLt', hpt', Subset.rfl, Subset.rfl,
          fun u hu => ⟨hVt'Sub hu.1, hu.2⟩, Subset.rfl, ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩,
          ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩
      rw [hRestr]; unfold h1GermSlitReadV1; rw [hFlatT]; congr 1
      have hTgtAux : ∀ (y : MPt) (hy : y = x2)
          (a2 : Fin k2) (ha2X : y ∈ (hy.symm ▸ Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2)
            (fun _ : MPt => O2') (fun _ : MPt => y) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom y b)).X a2)
          (ha2Idx : (hy.symm ▸ Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2)
            (fun _ : MPt => O2') (fun _ : MPt => y) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom y b)).index a2 = R2.P.j)
          (a1 : γ₂) (ha1X : y ∈ (hy.symm ▸ Ct_raw : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂)
            (fun _ : MPt => O2') (fun _ : MPt => y) r_t).X a1)
          (ha1Idx : (hy.symm ▸ Ct_raw : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂)
            (fun _ : MPt => O2') (fun _ : MPt => y) r_t).index a1 = R2.P.j)
          (hp2 : pt ∈ h1SymbolCone ((hy.symm ▸ Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2)
            (fun _ : MPt => O2') (fun _ : MPt => y) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom y b)).V a2))
          (hp1 : pt ∈ h1SymbolCone ((hy.symm ▸ Ct_raw : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂)
            (fun _ : MPt => O2') (fun _ : MPt => y) r_t).V a1))
          (w : H1RootGermRepV1 O2' y R2.P.j pt),
          h1GermAngularReadV1 (h4SingleRootSliceLineV1 (hy.symm ▸ Ct) ha2X ha2Idx)
            y (Set.mem_singleton _) pt hp2 (Quot.mk _ w) =
          h1GermAngularReadV1 (h4SingleRootSliceLineV1 (hy.symm ▸ Ct_raw) ha1X ha1Idx)
            y (Set.mem_singleton _) pt hp1 (Quot.mk _ w) := by
        rintro _ rfl a2 ha2X ha2Idx a1 ha1X ha1Idx hp2 hp1 w
        rw [h3m2_single_read Ct a2 ha2X ha2Idx, h3m2_single_read Ct_raw a1 ha1X ha1Idx]
        have hE := h3m2_read_eq_anchored hCoverAnc oldT CtA Ct_O Ct_raw Ct old2 oldT_d hO2 hSky2 hNear2
          hAnc2A hAncT_O hSame2 hIdx2 hSameT_d hIdxT_d ha1X ha2X
          (ha1Idx.trans ha2Idx.symm) hp1 hp2 (ha2Idx ▸ w)
        have hCastEq : ∀ (x0 : MPt) (i0 i1 i2 : Fin n) (h1 : i1 = i0) (h2 : i2 = i0)
            (w0 : H1RootGermRepV1 O2' x0 i0 pt),
            ((h1.trans h2.symm).symm ▸ (h2 ▸ w0) : H1RootGermRepV1 O2' x0 i1 pt) = (h1 ▸ w0) := by
          rintro _ _ _ _ rfl rfl _; rfl
        rw [hCastEq _ _ _ _ ha1Idx ha2Idx _] at hE
        exact hE
      exact hTgtAux (c.affHom.base 0) hc0 R2.t R2.target_base R2.target_index R1.t R1.target_base R1.target_index
        ⟨R2.in_target (hVt ht.1), ht.2⟩ ⟨R1.in_target hpt'.1, hpt'.2⟩
        ⟨Ut, _, hLt', hpt', ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩⟩
    rw [hSrcEq, hTgtEq, hFlatS, hFlatT]; exact ⟨hEq1, hEq2⟩

/-! ### Section 4: Main Theorem -/

theorem S_j_6e_h3m2_moving_root_reanchor_v1_v1
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (hRetRoot : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1) :
    T_j_6e_h3m2_moving_root_reanchor_v1 := by
  refine ⟨?_, ?_⟩
  · intro Lam ι α₀ _ m O O' r x old
    exact h3m2_direct_anchored_root hRetRoot hRefSlice hCoverAnc O O' r x old
  · intro Lam ι κ α₀ β₀ ν₁ ν₂ γ₁ γ₂ _ _ _ _ _ _ m n O1 O2 O1' O2' r1 r2 r1A r2A
      rho E phi psi x2 c oldS oldT CsA CtA r_s r_t Cs_raw Ct_raw old1 old2 hc0
    exact h3m2_swap_anchored_roots hRetRoot hRefSlice hGluing hFaith hCoverAnc O1 O2 O1' O2' r1 r2 r1A r2A
      rho E phi psi x2 c oldS oldT CsA CtA Cs_raw Ct_raw old1 old2 hc0

end ProjectiveTwistorEinsteinGerms.Cards

end
