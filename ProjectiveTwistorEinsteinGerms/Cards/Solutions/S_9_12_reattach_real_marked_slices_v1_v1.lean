module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_reattach_real_marked_slices_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_fintype_anchored_canonical_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma rat_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma rat_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (rat_cal hO).1.1

private lemma rat_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma rat_sky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (rat_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases rat_locMod hO with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (rat_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩

private lemma rat_modAt {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) : OpIsLocallyStandardModuleAtV2 O x := by
  rcases hSky with ⟨W, hWn, _, _, hW⟩
  exact (hW x (mem_of_mem_nhds hWn)).2.2

private lemma rat_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι}
    {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma rat_id_cover {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) {V : ι → Set P9Pt}
    (hV : ∀ a b z i, AtlasInChart O.OY (O.Q x a b z) i → atlasCoord O.phiY (O.Q x a b z) i ∈ V i) :
    h4c2c_chartsCoverSky O x id V := fun a b z => by
  rcases (rat_modAt hSky).2.2.2.1 a b z with ⟨j, h1, h2, hIn⟩
  exact ⟨j, h1, h2, hIn, hV _ _ _ j hIn⟩

private lemma rat_cone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun k => by
    fin_cases k; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst)).inter
    (isOpen_ne.preimage continuous_snd)

private lemma rat_rootTrans_self_one {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hM : OpIsLocallyStandardModuleAtV2 O x)
    {i : ι} {pt : (ℂ × ℂ) × ℂ} (hOv : pt ∈ opModDomOv O x i i) :
    O.rootTrans i i x (O.modPatch i).1 (O.modPatch i).2 pt.1 = 1 := by
  have hSelf : p1p1Coord (O.modPatch i) (O.modPatch i) pt.1 = pt.1 := by
    ext <;> simp [p1p1Coord, p1FactorCoord]
  have hEq := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i i pt hOv
  have hsf := (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i pt hOv.1).2
  have hIn := ((hM.2.1 i pt.1 pt.2).mp hOv.1).2
  have hMemU : atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i ∈ O.UY i :=
    ((rat_at hO).2.1 i _).2 ((rat_at hO).2.2.2.2.1 _ i hIn)
  have hc1 : O.cY i i (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i) = 1 :=
    (rat_cal hO).1.2.1.1.2.1 i _ hMemU
  dsimp only at hEq
  rw [hSelf, hc1, one_mul] at hEq
  exact mul_right_cancel₀ hsf (by simpa using hEq.symm)

/- Compare the same representative inside a common angular subwindow.
The index transport is on the lift alone. -/
private lemma rat_single {κ α : Type} [Fintype α] {O : IndependentOperatorTuple κ} {x : MPt}
    {rs : MPt → κ → H3ModQ → Prop}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) rs)
    {a : α} (hx : x ∈ A.X a) {i : κ} (hi : A.index a = i)
    {p : (ℂ × ℂ) × ℂ} (hp : p ∈ h1SymbolCone (A.V a))
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (L : OpModDomLiftsInto O x i U W) (hw : p ∈ W) (v : H1SymbolSection W) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 A hx hi) x (Set.mem_singleton _) p hp
      (Quot.mk _ ⟨U,W,L,hw,v⟩) =
    h1GermAngularReadV1 (A.line a) x hx p hp (Quot.mk _ ⟨U,W,hi ▸ L,hw,v⟩) := by
  subst i
  rfl

private def rat_reads {κ γ δ : Type} [Fintype γ] [Fintype δ]
    {O : IndependentOperatorTuple κ} {x : MPt}
    {rs rt : MPt → κ → H3ModQ → Prop}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => x) rs)
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O) (fun _ => x) rt) : Prop :=
  ∀ {a : γ} {b : δ} (ha : x ∈ A.X a) (hb : x ∈ N.X b)
    {i : κ} (hi : A.index a = i) (hj : N.index b = i)
    {p : (ℂ × ℂ) × ℂ} (hpa : p ∈ h1SymbolCone (A.V a)) (hpb : p ∈ h1SymbolCone (N.V b))
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (L : OpModDomLiftsInto O x i U W) (hw : p ∈ W) (v : H1SymbolSection W),
    W ⊆ h1SymbolCone (A.V a) → W ⊆ h1SymbolCone (N.V b) →
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 N hb hj) x (Set.mem_singleton _) p hpb
      (Quot.mk _ ⟨U,W,L,hw,v⟩) =
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 A ha hi) x (Set.mem_singleton _) p hpa
      (Quot.mk _ ⟨U,W,L,hw,v⟩)

/- In the anchored atlas C the label (i, oldLabel a) and the new anchor
of b both lie over r i. Use C's angular transition with the same section
as in the anchoring identity. This avoids assuming any square or inverse
germ map for the raw atlas. -/
private lemma rat_local_reads {Lam : ℂ} {ι κ α γ δ : Type}
    [Fintype κ] [Fintype α] [Fintype γ] [Fintype δ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {r : κ → ι}
    {rs rt : MPt → κ → H3ModQ → Prop}
    (old : H4OriginalRootAtEndpointV1 (α := α) O 0)
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => (0 : MPt)) rs)
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O') (fun _ => (0 : MPt)) rt)
    (lab : γ → α) (hO : IsIndependentOperatorObjectV2 Lam O)
    (hN : j6eRefRootSliceAnchoredTo r old N)
    (hA : ∀ a, 0 ∈ A.X a →
      0 ∈ old.atlas.X (lab a) ∧ old.atlas.index (lab a) = r (A.index a) ∧
      A.V a ⊆ old.atlas.V (lab a) ∧
      (∀ v, A.standard a 0 v = old.atlas.standard (lab a) 0 v) ∧
      (∀ q, (A.line a).frame.line (0, q) 1 = (old.atlas.line (lab a)).frame.line (0, q) 1)) :
    rat_reads A N := by
  intro a b ha hb i hi hj p hpa hpb U W L hw v hWA hWN
  rcases hA a ha with ⟨hOld, hI, hV, hStd, hFrame⟩
  rcases hN.2 with ⟨C, idx, hAnchor, hIdx, _, hSame⟩
  have hjO : old.atlas.index (lab a) = r i := hI.trans (congrArg r hi)
  have hjC : C.index (idx b) = r i := (hIdx b).trans (congrArg r hj)
  let d := (i, lab a)
  have hd : C.index d = r i := hAnchor.1 i (lab a)
  have hSky := rat_sky0 hO
  have hMod := rat_modAt hSky
  have hSelf : ∀ q, p1p1Coord (O.modPatch (r i)) (O.modPatch (r i)) q = q := by
    intro q
    ext <;> simp [p1p1Coord, p1FactorCoord]
  rw [rat_single N hb hj hpb L hw v, rat_single A ha hi hpa L hw v]
  rcases hSame.2.2.2.2 b 0 hb p hpb with ⟨hxC, hpC, e, hRead, hRep, _⟩
  rcases hRep ⟨U, W, hj ▸ L, hw, v⟩ with ⟨LC, he⟩
  rw [hRead, he]
  change OpModDomLiftsInto O 0 (C.index (idx b)) U W at LC
  have Li : OpModDomLiftsInto O 0 (r i) U W := hjC ▸ LC
  have Lo : OpModDomLiftsInto O 0 (old.atlas.index (lab a)) U W := hjO ▸ Li
  have Ld : OpModDomLiftsInto O 0 (C.index d) U W := hd ▸ Li
  have hOv : W ⊆ opModDomOv O 0 (r i) (r i) := by
    intro u hu
    have hD := Li.2.2.2.2.2.1 hu
    have hC := (hMod.2.1 (r i) u.1 u.2).mp hD
    have hPh := hSky.choose_spec.2.2.2 0 (mem_of_mem_nhds hSky.choose_spec.1)
    exact ⟨hD, fun h => (h rfl).elim, fun h => (h rfl).elim, hC.2, hC.2,
      (hPh.2.1 _ _ u.1 u.2 hC.1).2.1 _ _ hC.2 hC.2, by rw [hSelf]; exact hD⟩
  have hWC : W ⊆ h1SymbolCone (C.V (idx b)) :=
    fun _ hu => ⟨(hSame.1 b).2 (hWN hu).1, (hWN hu).2⟩
  have hWo : W ⊆ h1SymbolCone (old.atlas.V (lab a)) :=
    fun _ hu => ⟨hV (hWA hu).1, (hWA hu).2⟩
  have hWd : W ⊆ h1SymbolCone (C.V d) := by
    intro u hu
    have hu1 := (Li.2.2.2.2.1 u hu).2 u.2⁻¹ (inv_ne_zero (hWo hu).2)
    rw [inv_mul_cancel₀ (hWo hu).2] at hu1
    refine ⟨?_, (hWo hu).2⟩
    rw [show C.V d = _ from hAnchor.2.1 i (lab a), Set.mem_ofPred_eq, hjO]
    refine ⟨hOv hu1, ?_⟩
    change h1ProjectiveAngleV1 (p1p1Coord (O.modPatch (r i)) (O.modPatch (r i)) u.1, 1)
      ∈ old.atlas.V (lab a)
    rw [hSelf]; exact (hWo hu).1
  have hxd : 0 ∈ C.X d :=
    (hAnchor.2.2.1 i (lab a) 0).mpr ⟨hOld, _, (hWd hw).1⟩
  have hPair : OpModOvPair O 0 (C.index d) (C.index (idx b)) W W := by
    rw [hd, hjC]
    exact ⟨Li.2.2.2.1, Li.2.2.2.2.1, hOv, Li.2.2.2.1, Li.2.2.2.2.1, hOv,
      fun u hu => by rwa [hSelf]⟩
  have hTau := (hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ W W hPair).2.2.2 0 v.val v.property
  have hC := C.angular d (idx b) 0 hxd hxC U U W W hPair Ld LC hWd hWC p p
    (by rw [hd, hjC, hSelf]) hw hw (hWd hw) hpC v hTau
  have hD := hAnchor.2.2.2.2.2.2 i (lab a) 0 hxd p p (hWd hw) (hWo hw) hOld
    (by rw [hjO, hSelf]) ⟨U, W, Lo, hw, v⟩
    ⟨U, W, Ld, hw, ⟨O.tauMod 0 (C.index d) (C.index (idx b)) v.val, hTau⟩⟩
    (by change O.tauMod 0 (C.index d) (C.index (idx b)) v.val =
          O.tauMod 0 (r i) (old.atlas.index (lab a)) v.val
        rw [hd, hjC, hjO])
  have hOne := rat_rootTrans_self_one hO hMod (hOv hw)
  have hOneC : O.rootTrans (C.index d) (C.index (idx b)) 0 (O.modPatch (C.index d)).1
      (O.modPatch (C.index d)).2 p.1 = 1 := by rw [hd, hjC]; exact hOne
  have hOneD : O.rootTrans (r i) (old.atlas.index (lab a)) 0 (O.modPatch (r i)).1
      (O.modPatch (r i)).2 p.1 = 1 := by rw [hjO]; exact hOne
  rw [hOneC, one_mul] at hC
  rw [hOneD, one_mul] at hD
  refine hC.symm.trans (hD.trans ?_)
  unfold h1GermAngularReadV1
  rw [(old.atlas.line (lab a)).model_reads 0 hOld p (hWo hw) ⟨U, W, Lo, hw, v⟩ hWo,
    (A.line a).model_reads 0 ha p hpa ⟨U, W, hi ▸ L, hw, v⟩ hWA, hStd]
  have hLin : ∀ z : ℂ, (old.atlas.line (lab a)).frame.line (0, h1ProjectiveAngleV1 p) z =
      (A.line a).frame.line (0, h1ProjectiveAngleV1 p) z := by
    intro z
    have hz := congrArg (fun t : ℂ => z • t) (hFrame (h1ProjectiveAngleV1 p)).symm
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one] at hz
    exact hz
  exact hLin _

private lemma rat_build_at (hBuild : T_j_6e_h3d_fintype_anchored_canonical_slice_v1)
    {Lam : ℂ} {ι κ α γ : Type} [Fintype κ] [Fintype α] [Fintype γ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {r : κ → ι}
    {y : MPt} (hy : y = 0)
    (old : H4OriginalRootAtEndpointV1 (α := α) O 0)
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => y)
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom 0 a))
    (lab : γ → α) (hO : IsIndependentOperatorObjectV2 Lam O)
    (hO' : IsIndependentOperatorObjectV2 Lam O') (hRef : IsOpFiniteRefinementV2 O O' r)
    (hA : ∀ a, 0 ∈ A.X a →
      0 ∈ old.atlas.X (lab a) ∧ old.atlas.index (lab a) = r (A.index a) ∧
      A.V a ⊆ old.atlas.V (lab a) ∧
      (∀ v, A.standard a 0 v = old.atlas.standard (lab a) 0 v) ∧
      (∀ q, (A.line a).frame.line (0, q) 1 = (old.atlas.line (lab a)).frame.line (0, q) 1)) :
    ∃ (k : ℕ)
      (N : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ => O') (fun _ => y)
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom y a)),
      j6eRefRootSliceAnchoredTo r old (hy ▸ N) ∧ h4RootSliceStandardAtV1 N ∧
      N.flat y ((false, false), false) f1CalibratedConePt = O'.coneFrame y ∧
      rat_reads A N := by
  subst y
  rcases hBuild O O' r 0 old hO hO' hRef (rat_sky0 hO) (rat_sky0 hO') (rat_near0 hRef) with
    ⟨k, N, hN, hStd, hFl⟩
  exact ⟨k, N, hN, hStd, hFl, rat_local_reads old A N lab hO hN hA⟩

private lemma rat_flat_nonzero {g : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {flat : F1ConeCoverIdx → F1QuadricPt → ℂ}
    (hIso : f1IsConeLocalSystemIso g f1TrivialConeLocalSystem flat)
    {I : F1ConeCoverIdx} {z : F1QuadricPt} (hz : z ∈ f1SkyConeSlitDom I) :
    h1ProjectiveFlatReadV1 flat I z ≠ 0 := by
  have href : f1CalibratedConePt ∈ f1SkyConeSlitDom ((false, false), false) :=
    ⟨⟨fun h => by simpa [f1CalibratedConePt] using congrArg Prod.fst h,
      by simp [f1CalibratedConePt]⟩, by simp [f1SkyConeSlot, f1CalibratedConePt, f1SlitPlane]⟩
  exact div_ne_zero (hIso.2.1 I z hz) (hIso.2.1 _ _ href)

/- A slit reading multiplies the angular reading by the current flat
ratio. Both sides of the first identity acquire the two ratios. In the
marked implication each ratio cancels on its own side. -/
private lemma rat_reweight {s t a b u v f g h : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0)
    (h1 : t * b * a = f * (s * a) * b) (h2 : s * a = g * a → t * b = h * b) :
    t * v * u = f * (s * u) * v ∧ (s * u = g * u → t * v = h * v) := by
  rw [mul_right_comm t b a, ← mul_assoc f s a] at h1
  have ht := mul_right_cancel₀ ha (mul_right_cancel₀ hb h1)
  refine ⟨?_, fun hsu => ?_⟩
  · rw [mul_right_comm t v u, ← mul_assoc f s u, ht]
  · have hs := mul_right_cancel₀ hu hsu
    exact congrArg (fun z : ℂ => z * v) (mul_right_cancel₀ hb (h2 (by rw [hs])))

/-- Choose two anchored atlases. Reuse the comparison and its sections,
testing the old identities on a common smaller window in each new chart. -/
theorem S_9_12_reattach_real_marked_slices_v1_v1
    (hBuild : T_j_6e_h3d_fintype_anchored_canonical_slice_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1) :
    T_9_12_reattach_real_marked_slices_v1 := by
  intro Lam ι κ α β γ δ _ _ _ _ m n O1 O2 O1' O2' r1 r2 c hc0 oldS oldT
    Cs_raw Ct_raw old1 old2 hO1 hO2 hO1' hO2' hRef1 hRef2 hRawS hRawT hc
  rcases rat_build_at hBuild (y := 0) rfl oldS Cs_raw old1 hO1 hO1' hRef1 hRawS with
    ⟨k1, Cs, hAncS, hStdS, hFlS, hReadS⟩
  rcases rat_build_at hBuild hc0 oldT Ct_raw old2 hO2 hO2' hRef2 hRawT with
    ⟨k2, Ct, hAncT, hStdT, hFlT, hReadT⟩
  have hSkyT : h4HasLocalSkyModuleDataV1 O2' (c.affHom.base 0) := hc0.symm ▸ rat_sky0 hO2'
  have hSlitAll := hFaith.2.2.2 Cs_raw Ct_raw Ct_raw hO1' hO2' hSkyT (fun _ => rfl) hc
    (fun i j Ws Wt hP d v hv => ((hc.2.2.2.2.2.2.2.1 i j).1 Ws Wt hP).2.2.2 d v hv)
    (hFaith.2.2.1.1 Cs_raw Ct_raw hO1' hO2' hc)
  have hGl : h4HasSliceGluedModuleMapsV1 O1' O2' c.affHom c.kOp c.TOp Cs Ct :=
    hGluing O1' O2' c.affHom c.spin c.kOp hO1' hO2' hc.1 hc.2.2.2.2.1 hc.1.1.continuousAt
      hc.1.2.2.2.2.2.2.2.2.2.2.2.2.2 (rat_sky0 hO1') hSkyT
      (rat_id_cover (rat_sky0 hO1') hc.2.2.1)
      (rat_id_cover hSkyT (fun a b z j hj => (hc.2.2.2.1 a b z j hj).1))
      c.TOp hc.2.2.2.2.2.1 Cs Ct hStdS hStdT
      (fun _ _ _ hq => by simpa using hq.1.1) (fun _ _ _ hq => by simpa using hq.1.1) hFlS hFlT
  rcases hGl with ⟨cover, _, _, hCov, _⟩
  refine ⟨k1, k2, Cs, Ct, hAncS, hAncT,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, cover, hCov, ?_⟩
  intro R2 _
  have hR2spec := R2.P.spec
  have hOpenAngle : ContinuousOn R2.P.angle R2.P.target := hR2spec.2.2.2.2.2.1.continuousOn
  have hOpenAngleInv : ContinuousOn R2.P.angleInv R2.P.source := hR2spec.2.2.2.2.2.2.1.continuousOn
  refine ⟨?_, ?_⟩
  · intro q hq
    rcases Cs.lift R2.s 0 R2.source_base with ⟨Us0, hUs0⟩
    rcases Ct.lift R2.t (c.affHom.base 0) R2.target_base with ⟨Ut0, hUt0⟩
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
      exact ⟨hUs0.1, hUs0.2.1, hUs0.2.2.1, rat_cone_open hVsOpen,
        fun pt hpt => ⟨hpt.2, fun s hs => ⟨hpt.1, mul_ne_zero hs hpt.2⟩⟩,
        fun pt hpt => hUs0.2.2.2.2.2.1 ⟨(hVsSub hpt.1).2, hpt.2⟩,
        fun pt hpt => hUs0.2.2.2.2.2.2 pt ⟨(hVsSub hpt.1).2, hpt.2⟩⟩
    have hLt : OpModDomLiftsInto O2' (c.affHom.base 0) R2.P.j Ut0 (h1SymbolCone Vt) := by
      rw [← R2.target_index]
      exact ⟨hUt0.1, hUt0.2.1, hUt0.2.2.1, rat_cone_open hPreOpen,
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
    have hDomT : ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom 0 R2.P.j := by
      have h1 : ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom (c.affHom.base 0) R2.P.j :=
        Lt.2.2.2.2.2.1 ⟨by
          have hEq : ![q 0, q 1] = q := by funext k; fin_cases k <;> rfl
          change ![q 0, q 1] ∈ Vt; rw [hEq]; exact hqVt, one_ne_zero⟩
      exact (congrArg (fun x => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x R2.P.j) hc0).mp h1
    rcases Cs_raw.cover 0 R2.P.i (R2.P.angle q) hDomS with ⟨s1, hs1Idx, hs1X, hs1V⟩
    rcases Ct_raw.cover (c.affHom.base 0) R2.P.j q hDomT with ⟨t1, ht1Idx, ht1X, ht1V⟩
    have hGoodOpen : IsOpen (Vt ∩ Ct_raw.V t1 ∩ R2.P.angle ⁻¹' (Vs ∩ Cs_raw.V s1)) :=
      (hOpenAngle.mono (Set.inter_subset_left.trans (hVt.trans R2.in_parent))).isOpen_inter_preimage
        (hVtO.inter (Ct_raw.open_angle t1)) (hVsO.inter (Cs_raw.open_angle s1))
    rcases Metric.isOpen_iff.mp hGoodOpen q ⟨⟨hqVt, ht1V⟩, hAngQ, hs1V⟩ with ⟨r', hr'pos, hr'sub⟩
    let R1 : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs_raw Ct_raw :=
      { P := R2.P, s := s1, t := t1, source_index := hs1Idx, target_index := ht1Idx,
        source_base := hs1X, target_base := ht1X,
        center := q, radius := r', positive_radius := hr'pos,
        in_parent := fun u hu => R2.in_parent (hVt (hr'sub hu).1.1),
        in_target := fun u hu => (hr'sub hu).1.2,
        in_source := fun u hu => (hr'sub hu).2.2 }
    let Vt' := Metric.ball q r'; let Vs' := R2.P.source ∩ R2.P.angleInv ⁻¹' Vt'
    have hVs'O : IsOpen Vs' := hOpenAngleInv.isOpen_inter_preimage hR2spec.2.1 Metric.isOpen_ball
    have hVs'Sub : Vs' ⊆ Vs ∩ Cs_raw.V s1 := fun u hu => by
      rw [← (hR2spec.2.2.2.2.2.2.2.2.1 u hu.1).2]; exact (hr'sub hu.2).2
    have hVt'Sub : Vt' ⊆ Vt := fun u hu => (hr'sub hu).1.1
    have hLs' : OpModDomLiftsInto O1' 0 R2.P.i Us (h1SymbolCone Vs') :=
      ⟨Ls.1, Ls.2.1, Ls.2.2.1, rat_cone_open hVs'O,
       fun pt' hpt' => ⟨hpt'.2, fun s hs => ⟨hpt'.1, mul_ne_zero hs hpt'.2⟩⟩,
       fun pt' hpt' => Ls.2.2.2.2.2.1 ⟨(hVs'Sub hpt'.1).1, hpt'.2⟩,
       fun pt' hpt' => Ls.2.2.2.2.2.2 pt' ⟨(hVs'Sub hpt'.1).1, hpt'.2⟩⟩
    have hLt' : OpModDomLiftsInto O2' (c.affHom.base 0) R2.P.j Ut (h1SymbolCone Vt') :=
      ⟨Lt.1, Lt.2.1, Lt.2.2.1, rat_cone_open Metric.isOpen_ball,
       fun pt' hpt' => ⟨hpt'.2, fun s hs => ⟨hpt'.1, mul_ne_zero hs hpt'.2⟩⟩,
       fun pt' hpt' => Lt.2.2.2.2.2.1 ⟨hVt'Sub hpt'.1, hpt'.2⟩,
       fun pt' hpt' => Lt.2.2.2.2.2.2 pt' ⟨hVt'Sub hpt'.1, hpt'.2⟩⟩
    have hv' : opModIsAnalytic 0 (h1SymbolCone Vs') v.val := by
      have hSubH3 : opModToH3Set (h1SymbolCone Vs') ⊆ opModToH3Set (h1SymbolCone Vs) :=
        fun qt hqt => ⟨(hVs'Sub hqt.1).1, hqt.2⟩
      have hOpenH3 : IsOpen (opModToH3Set (h1SymbolCone Vs')) :=
        (rat_cone_open hVs'O).preimage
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
    have hpsCs : ps ∈ h1SymbolCone (Cs.V R2.s) := ⟨(hVs hs.1).2, hs.2⟩
    have hpsRaw : ps ∈ h1SymbolCone (Cs_raw.V R1.s) := ⟨(hVs'Sub hps'.1).2, hps'.2⟩
    have hSrcEq :
        h1GermAngularReadV1 (h4SingleRootSliceLineV1 Cs R2.source_base R2.source_index)
          0 (Set.mem_singleton _) ps hpsCs (Quot.mk _ ⟨Us, _, Ls, hs, v⟩) =
        h1GermAngularReadV1 (h4SingleRootSliceLineV1 Cs_raw R1.source_base R1.source_index)
          0 (Set.mem_singleton _) ps hpsRaw
          (Quot.mk _ ⟨Us, _, hLs', hps', ⟨v.val, hv'⟩⟩) := by
      have hRestr : (Quot.mk (H1RootGermRelV1 (O := O1') (x := 0) (i := R2.P.i) (p := ps))
          ⟨Us, _, Ls, hs, v⟩ : H1RootGermV1 O1' 0 R2.P.i ps) =
          Quot.mk _ ⟨Us, _, hLs', hps', ⟨v.val, hv'⟩⟩ :=
        Quot.sound ⟨Us, h1SymbolCone Vs', hLs', hps', Subset.rfl, Subset.rfl,
          fun u hu => ⟨(hVs'Sub hu.1).1, hu.2⟩, Subset.rfl, ⟨v.val, hv'⟩, ⟨v.val, hv'⟩,
          fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩
      rw [hRestr]
      exact hReadS R1.source_base R2.source_base R1.source_index R2.source_index hpsRaw hpsCs
        hLs' hps' ⟨v.val, hv'⟩ (fun _ hu => ⟨(hVs'Sub hu.1).2, hu.2⟩)
        (fun _ hu => ⟨(hVs (hVs'Sub hu.1).1).2, hu.2⟩)
    have hTgtEq :
        h1GermAngularReadV1 (h4SingleRootSliceLineV1 Ct R2.target_base R2.target_index)
          (c.affHom.base 0) (Set.mem_singleton _) pt
          ⟨R2.in_target (hVt ht.1), ht.2⟩ (Quot.mk _ ⟨Ut, _, Lt, ht, ⟨c.FMod R2.P.i R2.P.j v.val, hf⟩⟩) =
        h1GermAngularReadV1 (h4SingleRootSliceLineV1 Ct_raw R1.target_base R1.target_index)
          (c.affHom.base 0) (Set.mem_singleton _) pt
          ⟨R1.in_target hpt'.1, hpt'.2⟩ (Quot.mk _ ⟨Ut, _, hLt', hpt', ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩⟩) := by
      have hRestr : (Quot.mk (H1RootGermRelV1 (O := O2') (x := c.affHom.base 0) (i := R2.P.j) (p := pt))
          ⟨Ut, _, Lt, ht, ⟨c.FMod R2.P.i R2.P.j v.val, hf⟩⟩ : H1RootGermV1 O2' (c.affHom.base 0) R2.P.j pt) =
          Quot.mk _ ⟨Ut, _, hLt', hpt', ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩⟩ :=
        Quot.sound ⟨Ut, h1SymbolCone Vt', hLt', hpt', Subset.rfl, Subset.rfl,
          fun u hu => ⟨hVt'Sub hu.1, hu.2⟩, Subset.rfl, ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩,
          ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩
      rw [hRestr]
      exact hReadT R1.target_base R2.target_base R1.target_index R2.target_index
        ⟨R1.in_target hpt'.1, hpt'.2⟩ ⟨R2.in_target (hVt ht.1), ht.2⟩
        hLt' hpt' ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩
        (fun _ hu => ⟨R1.in_target hu.1, hu.2⟩)
        (fun _ hu => ⟨R2.in_target (hVt (hVt'Sub hu.1)), hu.2⟩)
    have hS := rat_flat_nonzero (Cs_raw.flat_iso 0 ⟨R1.s, R1.source_base⟩) hzs
    have hT := rat_flat_nonzero (Ct_raw.flat_iso (c.affHom.base 0) ⟨R1.t, R1.target_base⟩) hzt
    have hS' := rat_flat_nonzero (Cs.flat_iso 0 ⟨R2.s, R2.source_base⟩) hzs
    unfold h1GermSlitReadV1
    rw [hSrcEq, hTgtEq]
    exact rat_reweight hS hT hS' hEq1 hEq2

end ProjectiveTwistorEinsteinGerms.Cards

end
