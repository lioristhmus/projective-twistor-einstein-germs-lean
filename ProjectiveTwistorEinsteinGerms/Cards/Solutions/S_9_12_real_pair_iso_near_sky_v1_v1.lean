module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_real_pair_iso_near_sky_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_overlap_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_exact_chosen_operator_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_guarded_source_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_upper_full_overlap_of_literal_from_forward_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_real_pair_iso_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem windowCal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem windowSky {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W, hn, ho, hcov⟩
  rcases (windowCal hO).1.2.2.1 with ⟨V, hv, hhol⟩
  have hloc : OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hloc with ⟨U, hu, huo, hmod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hv (windowCal hO).1.2.2.2) with
    ⟨A, ha, hao, ha0⟩
  exact ⟨W ∩ U ∩ A, Filter.inter_mem (Filter.inter_mem hn hu) (hao.mem_nhds ha0),
    (ho.inter huo).inter hao, fun a b y hy => hhol a b y ⟨(ha hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(ha hx.2).2, hcov x hx.1.1, hmod x hx.1.2⟩⟩

private theorem windowNear {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {r : κ → ι}
    (hr : IsOpFiniteRefinementV2 O R r) : h4IsOpRefinementNear O R r 0 := by
  filter_upwards [hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2.1] with x hx hy hz
  exact ⟨hx, hy, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2⟩

-- Use the overlap map of the middle atlas only after proving membership
-- in its overlap. Finite refinement identifies this map there.
private theorem windowFull {ι κ ν : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ}
    {A : IndependentOperatorTuple ν} {r : κ → ι} {p : ν → κ} {W : κ → Set P9Pt}
    (hr : IsOpFiniteRefinementV2 O R r)
    (hw : ∀ i j, O.OY (r i) (r j) ∩ W i ∩ O.phiY (r i) (r j) ⁻¹' W j ⊆ R.OY i j)
    (ha : ∀ a, A.UY a ⊆ W (p a))
    (hf : ∀ a b, R.OY (p a) (p b) ∩ A.UY a ∩ R.phiY (p a) (p b) ⁻¹' A.UY b ⊆ A.OY a b) :
    ∀ a b, O.OY ((r ∘ p) a) ((r ∘ p) b) ∩ A.UY a ∩
      O.phiY ((r ∘ p) a) ((r ∘ p) b) ⁻¹' A.UY b ⊆ A.OY a b := by
  intro a b y hy
  have hm : y ∈ R.OY (p a) (p b) :=
    hw _ _ ⟨⟨hy.1.1, ha a hy.1.2⟩, ha b hy.2⟩
  refine hf a b ⟨⟨hm, hy.1.2⟩, ?_⟩
  change R.phiY (p a) (p b) y ∈ A.UY b
  rw [(hr.2.2.2.2.2.2.1 _ _ y hm).1]
  exact hy.2

-- Move the original root to the actual endpoint while restricting c.
private theorem windowAnchor {κ β₀ : Type} [Fintype β₀] {n k : ℕ}
    {Q : IndependentOperatorTuple κ} {S : IndependentOperatorTuple (Fin n)}
    {x y : MPt} (e : x = y) (t : Fin n → κ)
    (old : H4OriginalRootAtEndpointV1 (α := β₀) Q y)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ : MPt => S)
      (fun _ => x) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ S.modDom x b))
    (h : j6eRefRootSliceAnchoredTo t old (e ▸ C)) :
    j6eRefRootSliceAnchoredTo t (e.symm ▸ old) C := by
  cases e
  exact h

-- Restore the very same target root after restricting the comparison.
private theorem windowRoot {κ β₀ : Type} [Fintype β₀] {m n k l : ℕ}
    {Q : IndependentOperatorTuple κ} {A : IndependentOperatorTuple (Fin m)}
    {B : IndependentOperatorTuple (Fin n)} {c : OpPhysicalComparison (Fin m) (Fin n)}
    {x y : MPt} (e : x = y) (f : c.affHom.base 0 = x) (t : Fin n → κ)
    (old : H4OriginalRootAtEndpointV1 (α := β₀) Q y)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ : MPt => A)
      (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ A.modDom 0 a))
    (D : H1SlitProjectiveCalibrationAtlasV1 (α := Fin l) (fun _ : MPt => B)
      (fun _ => x) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ B.modDom x b))
    (h : j6eRefRootSliceAnchoredTo t (e.symm ▸ old) D)
    (hc : IsRootedOpPhysicalComparisonV1 A B 1 (fun _ => 1) id id c C (f.symm ▸ D)) :
    ∃ D' : H1SlitProjectiveCalibrationAtlasV1 (α := Fin l) (fun _ : MPt => B)
        (fun _ => c.affHom.base 0)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ B.modDom (c.affHom.base 0) b),
      j6eRefRootSliceAnchoredTo t old ((f.trans e) ▸ D') ∧
      IsRootedOpPhysicalComparisonV1 A B 1 (fun _ => 1) id id c C D' := by
  cases e
  cases f
  exact ⟨D, h, hc⟩

-- The bottom leg, chart changes, both roots and the normalized comparison
-- all live on the final cover. Only the two projections to the top and
-- the literal restriction equations there need to be composed.
private theorem windowCompose
    (hTrans : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Λ : ℂ} {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀] {m n u : ℕ}
    {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
    {oldS : H4OriginalRootAtEndpointV1 (α := α₀) O 0}
    {oldT : H4OriginalRootAtEndpointV1 (α := β₀) Q 0}
    (L : J6eFixedMarkLegData Λ O Q)
    {R : IndependentOperatorTuple (Fin m)} {S : IndependentOperatorTuple (Fin n)}
    {A : IndependentOperatorTuple (Fin u)} {B : IndependentOperatorTuple (Fin n)}
    {r : Fin m → ι} {t : Fin n → κ} {p : Fin u → Fin m}
    {c : OpPhysicalComparison (Fin m) (Fin n)} {d : OpPhysicalComparison (Fin u) (Fin n)}
    (hR : IsIndependentOperatorObjectV2 Λ R) (hS : IsIndependentOperatorObjectV2 Λ S)
    (hA : IsIndependentOperatorObjectV2 Λ A) (hB : IsIndependentOperatorObjectV2 Λ B)
    (hp : IsOpFiniteRefinementV2 R A p) (hi : IsOpFiniteRefinementV2 S B id)
    (hb : d.affHom.base = c.affHom.base)
    (hk : ∀ a b, d.kOp a b = c.kOp (p a) b)
    (hu : ∀ a a' b b', d.TOp a a' b b' = c.TOp (p a) (p a') b b')
    (hf : ∀ a b, d.FMod a b = c.FMod (p a) b)
    (hd : ∀ a b, opCompDtgt A B d.affHom a b ⊆ opCompDtgt R S c.affHom (p a) b)
    (hIso : J6eNormalizedRefinementIso Λ O Q A B L.srcObj L.tgtObj (r ∘ p) t
      L.srcRef L.tgtRef 1 (fun _ => 1) id id 1 d L.cTo 0 oldS oldT) :
    J6eNormalizedRefinementIso Λ O Q R S L.srcObj L.tgtObj r t
      L.srcRef L.tgtRef 1 (fun _ => 1) id id 1 c L.cTo 0 oldS oldT := by
  obtain ⟨a, b, X, Y, i, j, k, l, top, bot, v, w, C, D, ht0, hb0, hX, hY,
    hiX, hjY, hrX, htY, hsY, hnY, hst, hsb, hbt, hbb, hdt, hkt, hut, hft, hRest⟩ := hIso
  exact ⟨a, b, X, Y, p ∘ i, j, k, l, top, bot, v, w, C, D, ht0, hb0, hX, hY,
    hTrans.1 hR hA hX hp hiX, hTrans.1 (r1 := id) (r2 := j) hS hB hY hi hjY, hrX, htY, hsY, hnY,
    hst, hsb, hbt.trans hb, hbb,
    fun x y => (hdt x y).trans (hd _ _),
    fun x y => (hkt x y).trans (hk _ _),
    fun x x' y y' => (hut x x' y y').trans (hu _ _ _ _),
    fun x y => (hft x y).trans (hf _ _), hRest⟩

/-- Retain the entire marked sky in both overlap windows, restrict the
target exactly and the source inside its window, and apply the full-overlap
comparison there. Composing the two upper refinements returns the required
normalized comparison for the given physical representative. -/
theorem S_9_12_real_pair_iso_near_sky_v1_v1
    (hWindow : T_9_12_original_overlap_window_v1)
    (hChoose : T_h_4c2c_exact_chosen_operator_restriction_v1)
    (hGuard : T_9_12_guarded_source_window_v1)
    (hLiteral : T_j_6e_h3d_upper_full_overlap_of_literal_from_forward_v1)
    (hTrans : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hIso : T_9_12_real_pair_iso_v1) :
    T_9_12_real_pair_iso_near_sky_v1 := by
  intro Λ ι κ α₀ β₀ _ _ m n O Q oldS oldT h g L R S r t c
    hO hQ hh hL hR hS hr ht hBackR hBackS hSpin hBase hc0 hRoot
  obtain ⟨fR, hfR, hfRc⟩ := hBackR
  obtain ⟨fS, hfS, hfSc⟩ := hBackS
  obtain ⟨W₁, hW₁, hs₁, ho₁⟩ := hWindow hO hR hr hfR hfRc
  obtain ⟨W₂, hW₂, hs₂, ho₂⟩ := hWindow hQ hS ht hfS hfSc
  obtain ⟨k₁, k₂, C₁, C₂, ha₁, ha₂, hc⟩ := hRoot
  have hCov : h4c2c_chartsCoverSky S 0 id W₂ := by
    intro a b z
    obtain ⟨_, _, hMod⟩ :=
      (windowSky hS).choose_spec.2.2.2 0 (mem_of_mem_nhds (windowSky hS).choose_spec.1)
    obtain ⟨i, hi, hj, hIn⟩ := hMod.2.2.2.1 a b z
    exact ⟨i, hi, hj, hIn, hs₂ _ _ _ i hIn⟩
  obtain ⟨B, hOY, _⟩ :=
    hChoose Λ (Fin n) n S id W₂ hS (fun i => (hW₂ i).1) (fun i => (hW₂ i).2) hCov
  have hTo : ∀ a b z i, AtlasInChart S.OY (S.Q (c.affHom.base 0) a b z) i →
      atlasCoord S.phiY (S.Q (c.affHom.base 0) a b z) i ∈ B.toHom.Vsrc i := by
    rw [hc0]
    intro a b z i hIn
    have hy := hs₂ a b z i hIn
    have hu := (hW₂ i).2 hy
    have hs : IsHoloAtlas 5 S.UY S.OY S.phiY := (windowCal hS).1.1
    rw [B.toSrc]
    refine ⟨hu, i, ?_, ?_⟩
    · change atlasCoord S.phiY (S.Q 0 a b z) i ∈ S.OY i i
      rw [(hs.2.2.1 i).1]
      exact hu
    · change S.phiY i i (atlasCoord S.phiY (S.Q 0 a b z) i) ∈ W₂ i
      rw [(hs.2.2.1 i).2 _ hu]
      exact hy
  obtain ⟨u, A, p, f, d, k, l, C, D, hd0, hA, hp, _, hsrc, hmap, hcmp, hb, hs,
    hk, hu, hf, hd, _, hC, hD, _, _, _, _, hRootD, hWin⟩ :=
    hGuard O Q R S B.object r t id B.toHom 1 (fun _ => 1) id id c oldS
      (hc0.symm ▸ oldT) C₁ C₂ W₁ hO hQ hR hS B.independent hr ht B.finite
      (by rw [hc0]; exact windowSky hQ) (by rw [hc0]; exact windowSky hS)
      (by rw [hc0]; exact windowSky B.independent)
      (by rw [hc0]; exact windowNear ht) (by rw [hc0]; exact windowNear B.finite)
      B.toBase (B.toTgt.trans B.chart.symm) B.toInv B.forward hTo
      ha₁ (windowAnchor hc0 t oldT C₂ ha₂) hc ⟨hW₁, hs₁⟩
  have hFullA := windowFull (A := A) (p := p) hr ho₁ hWin
    (hLiteral R A p f (windowCal hR).1.1 (windowCal hA).1.1
      (fun i => (hp.1 i).2.1) hsrc hmap hcmp)
  have hFullB := windowFull (A := B.object) (p := id) ht ho₂
    (fun i => (congrFun B.chart i).le) (by
      intro i j y hy
      rw [hOY i j]
      exact ⟨hy.1.1, (congrFun B.chart i).le hy.1.2, (congrFun B.chart j).le hy.2⟩)
  obtain ⟨D', hD', hRootD'⟩ := windowRoot (c := d) hc0 hd0 t oldT C D hD hRootD
  have hFinal := hIso Λ O Q oldS oldT h g L A B.object (r ∘ p) t d hO hQ hh hL
    hA B.independent (hTrans.1 hO hR hA hr hp) (hTrans.1 hQ hS B.independent ht B.finite)
    hFullA hFullB (hs.trans hSpin) ((EventuallyEq.of_eq hb).trans hBase)
    (hd0.trans hc0) ⟨k, l, C, D', hC, hD', hRootD'⟩
  exact windowCompose hTrans L hR hS hA B.independent hp B.finite hb hk hu hf hd hFinal

end ProjectiveTwistorEinsteinGerms.Cards

end
