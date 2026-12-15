module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c1b2_recenter_c2_at_zero_v1
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical
/-! ### Section 1: Compact Atlas, Phase, Recentering, and Slit-Window Transfer Utilities -/

private lemma h2c1b_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2c1b_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h2c1b_cal hO).1.1
private lemma h2c1b_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2c1b_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 := let ⟨_, hWn, _, hMod, _⟩ := h2c1b_locMod hO; hMod 0 (mem_of_mem_nhds hWn)
private lemma h2c1b_clock0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∀ᶠ x in 𝓝 (0 : MPt), h4MovingAffineClockAtV1 O x := (h2c1b_cal hO).2.2.2.2.1.mono fun _ hx => hx.2.2.2.1
private lemma h2c1b_sky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h2c1b_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases h2c1b_locMod hO with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h2c1b_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩
private lemma h2c1b_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma h2c1b_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1); exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩
private lemma h2c1b_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {i : ι}
    (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩
private lemma h2c1b_id_cover {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    {V : ι → Set P9Pt} (hV : ∀ a b z i, AtlasInChart O.OY (O.Q 0 a b z) i → atlasCoord O.phiY (O.Q 0 a b z) i ∈ V i) :
    h4c2c_chartsCoverSky O 0 id V := fun a b z => by
  rcases (h2c1b_mod0 hO).2.2.2.1 a b z with ⟨j, h1, h2, hIn⟩; exact ⟨j, h1, h2, hIn, hV _ _ _ j hIn⟩
private lemma h2c1b_jac_id (x : Point) : ActualNonlinearMetricPullback.jacobian id x = 1 := by
  ext a b; simp [ActualNonlinearMetricPullback.jacobian, Matrix.one_apply, Pi.single_apply]
private lemma h2c1b_aff_to_phys {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hc : IsCalibratedAffineComparison C1 C2 h) :
    IsCalibratedAffinePhysicalArrow C1 C2 1 (fun _ => 1) id id h 1 := by
  have hL : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (h.base 0) * 1) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    rw [h2c1b_jac_id, mul_one, one_mul, FullSpinGroup.vectorMatrix_one]; ext v; simp
  exact ⟨hc.1, by simp [hc.2.1], by simp, hL.symm ▸ hc.2.2.1, hc.2.2.2.1, by rw [hc.2.1]; exact hc.2.2.2.2.1, hc.2.2.2.2.2⟩
private lemma h2c1b_phys_to_aff {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hb0 : h.base 0 = 0)
    (hp : IsCalibratedAffinePhysicalArrow C1 C2 1 (fun _ => 1) id id h 1) :
    IsCalibratedAffineComparison C1 C2 h := by
  have hL : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (h.base 0) * 1) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    rw [h2c1b_jac_id, mul_one, one_mul, FullSpinGroup.vectorMatrix_one]; ext v; simp
  exact ⟨hp.1, hb0, hL ▸ hp.2.2.2.1, hp.2.2.2.2.1, by rw [← hb0]; exact hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
private def h2c1b2_fiber_equiv {ι : Type} {O : IndependentOperatorTuple ι} {f : MPt → MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ} :
    H1SymbolFiber (h4ReindexPointV1 O f) 0 i U W p ≃ H1SymbolFiber O (f 0) i U W p where
  toFun := Quot.lift (Quot.mk _) fun _ _ h => Quot.sound <| by cases h with | agree h => exact .agree h | lower v hv ha => exact .lower v hv ha | balance P hP v w ha hb => exact .balance P hP v w ha hb
  invFun := Quot.lift (Quot.mk _) fun _ _ h => Quot.sound <| by cases h with | agree h => exact .agree h | lower v hv ha => exact .lower v hv ha | balance P hP v w ha hb => exact .balance P hP v w ha hb
  left_inv q := Quot.inductionOn q fun _ => rfl
  right_inv q := Quot.inductionOn q fun _ => rfl
private def h2c1b2_germ_equiv {ι : Type} {O : IndependentOperatorTuple ι} {f : MPt → MPt} {i : ι}
    {p : (ℂ × ℂ) × ℂ} :
    H1RootGermV1 (h4ReindexPointV1 O f) 0 i p ≃ H1RootGermV1 O (f 0) i p where
  toFun := Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩)
    fun _ _ ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw, hF⟩ =>
      Quot.sound ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw,
        congrArg (h2c1b2_fiber_equiv (O := O) (f := f)) hF⟩
  invFun := Quot.lift (fun r => Quot.mk _ ⟨r.U, r.W, r.lift, r.at_point, r.rep⟩)
    fun _ _ ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw, hF⟩ =>
      Quot.sound ⟨U, W, L, hp, hU1, hU2, hW1, hW2, v, w, hv, hw,
        congrArg (h2c1b2_fiber_equiv (O := O) (f := f)).symm hF⟩
  left_inv q := Quot.inductionOn q fun _ => rfl
  right_inv q := Quot.inductionOn q fun _ => rfl

/-! ### Section 2: Fixed-Point Recentering `O2 → O2_pb` for `c2` (preserving literal `FMod`) -/

private lemma h2c1b_cone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun k => by
    fin_cases k; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst)).inter
    (isOpen_ne.preimage continuous_snd)
private lemma h2c1b_modAn_mono {d : ℤ} {W W' : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hv : opModIsAnalytic d W v) (hWO : IsOpen W')
    (hWC : ∀ pt ∈ W', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W') (hSub : W' ⊆ W) :
    opModIsAnalytic d W' v := by
  have hSubH : opModToH3Set W' ⊆ opModToH3Set W := fun qt hqt => hSub hqt
  have hOpenH : IsOpen (opModToH3Set W') :=
    hWO.preimage (Continuous.prodMk (Continuous.prodMk ((continuous_apply 0).comp continuous_fst)
      ((continuous_apply 1).comp continuous_fst)) continuous_snd)
  exact ⟨fun k hk pt hpt => hv.1 k hk pt (hSub hpt), hOpenH, fun qt hqt c hc => (hWC _ hqt).2 c hc,
    fun qt hqt => (hWC _ hqt).1, fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSubH, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSubH hqt) c hc⟩,
    fun K hK hKsub => hv.2.2.2.2.2 K hK (hKsub.trans hSubH)⟩
private lemma h2c1b_p1p1_of_same {σ τ : P1P1Chart} {z w : ℂ × ℂ} (h : P1P1Same σ.1 σ.2 z τ.1 τ.2 w) :
    (σ.1 ≠ τ.1 → z.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → z.2 ≠ 0) ∧ p1p1Coord σ τ z = w := by
  refine ⟨?_, ?_, Prod.ext ?_ ?_⟩
  · intro hne; rcases h.1 with ⟨he, _⟩ | ⟨_, hz, _⟩; exact (hne he).elim; exact hz
  · intro hne; rcases h.2 with ⟨he, _⟩ | ⟨_, hz, _⟩; exact (hne he).elim; exact hz
  · rcases h.1 with ⟨he, hw⟩ | ⟨hne, _, hw⟩
    · simp [p1p1Coord, p1FactorCoord, he, hw]
    · simp [p1p1Coord, p1FactorCoord, hne, hw]
  · rcases h.2 with ⟨he, hw⟩ | ⟨hne, _, hw⟩
    · simp [p1p1Coord, p1FactorCoord, he, hw]
    · simp [p1p1Coord, p1FactorCoord, hne, hw]
private lemma h2c1b_p1p1_contAt {σ τ : P1P1Chart} {z : ℂ × ℂ} (h1 : σ.1 ≠ τ.1 → z.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → z.2 ≠ 0) :
    ContinuousAt (p1p1Coord σ τ) z := by
  refine ContinuousAt.prodMk ?_ ?_
  · by_cases h : σ.1 = τ.1
    · simpa [p1p1Coord, p1FactorCoord, h] using continuous_fst.continuousAt
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact (continuousAt_inv₀ (h1 h)).comp continuous_fst.continuousAt
  · by_cases h : σ.2 = τ.2
    · simpa [p1p1Coord, p1FactorCoord, h] using continuous_snd.continuousAt
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact (continuousAt_inv₀ (h2 h)).comp continuous_snd.continuousAt
private lemma h2c1b_p1p1_inv {σ τ : P1P1Chart} {z : ℂ × ℂ} (h1 : σ.1 ≠ τ.1 → z.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → z.2 ≠ 0) :
    p1p1Coord τ σ (p1p1Coord σ τ z) = z ∧ (τ.1 ≠ σ.1 → (p1p1Coord σ τ z).1 ≠ 0) ∧ (τ.2 ≠ σ.2 → (p1p1Coord σ τ z).2 ≠ 0) := by
  refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩
  · by_cases h : σ.1 = τ.1 <;> simp [p1p1Coord, p1FactorCoord, h, eq_comm]
  · by_cases h : σ.2 = τ.2 <;> simp [p1p1Coord, p1FactorCoord, h, eq_comm]
  · intro hne; have hne' : σ.1 ≠ τ.1 := Ne.symm hne; simp [p1p1Coord, p1FactorCoord, hne', h1 hne']
  · intro hne; have hne' : σ.2 ≠ τ.2 := Ne.symm hne; simp [p1p1Coord, p1FactorCoord, hne', h2 hne']
private lemma h2c1b_Q_patch {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    {σ τ : P1P1Chart} {z : ℂ × ℂ} (h1 : σ.1 ≠ τ.1 → z.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → z.2 ≠ 0) :
    AtlasSame O.OY O.phiY (O.Q 0 σ.1 σ.2 z) (O.Q 0 τ.1 τ.2 (p1p1Coord σ τ z)) := by
  refine (h2c1b_cal hO).1.2.2.2.self_of_nhds.1 σ.1 σ.2 z τ.1 τ.2 (p1p1Coord σ τ z) ⟨?_, ?_⟩
  · by_cases h : σ.1 = τ.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
private lemma h2c1b_slit_mark_exists (q : ℂ × ℂ) {t : ℂ} (ht : t ≠ 0) :
    ∃ (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I ∧ h1RootOpMarkV1 I z = (q, t) := by
  let s : Bool := if t.im = 0 ∧ t.re ≤ 0 then true else false
  refine ⟨((false, false), s), f1SkyConeChartInv (false, false) (q.1, q.2, t), ⟨⟨fun h0 => ht ?_, by simp [f1SkyConeChartInv]; ring⟩, ?_⟩, ?_⟩
  · simpa [f1SkyConeChartInv] using congrArg Prod.fst h0
  · change t ∈ f1SlitPlane s; by_cases h : t.im = 0 ∧ t.re ≤ 0
    · have hs : s = true := by simp [s, h]
      rw [hs]; intro h2; exact ht (Complex.ext (le_antisymm h.2 h2.2) h.1)
    · have hs : s = false := by simp [s, h]
      rw [hs]; exact h
  · unfold h1RootOpMarkV1 h1FrameConePointV1; simp [f1SkyConeChartCoord, f1SkyConeChartInv, ht]
private lemma h2c1b_p1p1Q_contAt {σ τ : P1P1Chart} {q : H3ModQ}
    (h1 : σ.1 ≠ τ.1 → q 0 ≠ 0) (h2 : σ.2 ≠ τ.2 → q 1 ≠ 0) :
    ContinuousAt (fun u : H3ModQ => (![(p1p1Coord σ τ (u 0, u 1)).1, (p1p1Coord σ τ (u 0, u 1)).2] : H3ModQ)) q := by
  have hc : ContinuousAt (fun u : H3ModQ => p1p1Coord σ τ (u 0, u 1)) q :=
    ContinuousAt.comp (g := p1p1Coord σ τ) (f := fun u : H3ModQ => (u 0, u 1))
      (h2c1b_p1p1_contAt h1 h2) ((continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt)
  exact continuousAt_pi.mpr fun k => by
    fin_cases k
    · exact ContinuousAt.comp (g := Prod.fst) continuous_fst.continuousAt hc
    · exact ContinuousAt.comp (g := Prod.snd) continuous_snd.continuousAt hc
private lemma h2c1b_germ_unit_act {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (L : OpModDomLiftsInto O x i U W) (hp : p ∈ W)
    {T : F1ZSym} (hT : f1ZIsAnalytic 0 U T) (hT1 : f1FirstUnitClass U T)
    (v : H1SymbolSection W) (hAct : opModIsAnalytic 0 W (O.modAct x i T v.val)) :
    (Quot.mk (H1RootGermRelV1 (O := O) (x := x) (i := i) (p := p))
      ⟨U, W, L, hp, ⟨O.modAct x i T v.val, hAct⟩⟩ : H1RootGermV1 O x i p) =
      Quot.mk _ ⟨U, W, L, hp, v⟩ := by
  have hZeroAn : opModIsAnalytic 0 W (fun _ _ _ => 0) := by
    have hOpenH : IsOpen (opModToH3Set W) :=
      L.2.2.2.1.preimage (Continuous.prodMk (Continuous.prodMk ((continuous_apply 0).comp continuous_fst)
        ((continuous_apply 1).comp continuous_fst)) continuous_snd)
    refine ⟨fun _ _ _ _ => rfl, hOpenH, fun qt hqt c hc => (L.2.2.2.2.1 _ hqt).2 c hc,
      fun qt hqt => (L.2.2.2.2.1 _ hqt).1,
      fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [h3ModPiece, opModToH3Form]⟩,
      fun K _ _ => ⟨0, 1, le_refl _, zero_lt_one, fun _ _ _ => by simp [opModToH3Form]⟩⟩
  have hTval : f1Principal 0 T (h1SymbolSkyLift O x i p) = 1 := hT1.2 _ (L.2.2.2.2.2.2 p hp).2
  have hFib : (Quot.mk (H1SymbolFiberRel O x i U W p) ⟨O.modAct x i T v.val, hAct⟩ : H1SymbolFiber O x i U W p) =
      Quot.mk _ v :=
    Quot.sound (H1SymbolFiberRel.balance T hT v ⟨fun _ _ _ => 0, hZeroAn⟩
      (fun _ _ _ => by simp [opModAdd]) (fun _ _ _ => by simp [opModAdd, opModSmul, hTval]))
  exact Quot.sound ⟨U, W, L, hp, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
    ⟨O.modAct x i T v.val, hAct⟩, v, fun _ _ _ => rfl, fun _ _ _ => rfl, hFib⟩
private lemma h2c1b_single_read {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {x : MPt}
    {r : MPt → ι → H3ModQ → Prop}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => x) r)
    (a : α) (hx : x ∈ A.X a) {i : ι} (hi : A.index a = i)
    {p : (ℂ × ℂ) × ℂ} (hp : p ∈ h1SymbolCone (A.V a)) (w : H1RootGermRepV1 O x i p) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 A hx hi) x (mem_singleton _) p hp (Quot.mk _ w) =
      h1GermAngularReadV1 (A.line a) x hx p hp (hi.symm ▸ Quot.mk _ w) := by
  cases hi; rfl
private lemma h2c1b_ang_eq_of_germ {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {x : MPt}
    {r : MPt → ι → H3ModQ → Prop}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => x) r)
    (a : α) (hx : x ∈ A.X a) {i : ι} (hi : A.index a = i)
    {p : (ℂ × ℂ) × ℂ} (hp : p ∈ h1SymbolCone (A.V a))
    {g₁ g₂ : H1RootGermV1 O x i p} (hg : g₁ = g₂) :
    h1GermAngularReadV1 (A.line a) x hx p hp (hi.symm ▸ g₁) =
      h1GermAngularReadV1 (A.line a) x hx p hp (hi.symm ▸ g₂) := by
  cases hi; exact congrArg _ hg
private lemma h2c1b_angular_idx {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {x : MPt}
    {r : MPt → ι → H3ModQ → Prop}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => x) r)
    (a b : α) (ha : x ∈ A.X a) (hb : x ∈ A.X b) {i j : ι} (hi : A.index a = i) (hj : A.index b = j)
    (Ua Ub : Set F1PhasePt) (Wa Wb : Set ((ℂ × ℂ) × ℂ))
    (hOv : OpModOvPair O x i j Wb Wa) (La : OpModDomLiftsInto O x i Ua Wa) (Lb : OpModDomLiftsInto O x j Ub Wb)
    (hWa : Wa ⊆ h1SymbolCone (A.V a)) (hWb : Wb ⊆ h1SymbolCone (A.V b))
    (pa pb : (ℂ × ℂ) × ℂ) (hp : p1p1Coord (O.modPatch i) (O.modPatch j) pa.1 = pb.1)
    (ha' : pa ∈ Wa) (hb' : pb ∈ Wb) (v : H1SymbolSection Wb) (hv : opModIsAnalytic 0 Wa (O.tauMod x i j v.val)) :
    h1GermAngularReadV1 (A.line a) x ha pa (hWa ha') (hi.symm ▸ Quot.mk _ ⟨Ua, Wa, La, ha', ⟨O.tauMod x i j v.val, hv⟩⟩) =
      O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 pa.1 *
      h1GermAngularReadV1 (A.line b) x hb pb (hWb hb') (hj.symm ▸ Quot.mk _ ⟨Ub, Wb, Lb, hb', v⟩) := by
  cases hi; cases hj
  exact A.angular a b x ha hb Ua Ub Wa Wb hOv La Lb hWa hWb pa pb hp ha' hb' (hWa ha') (hWb hb') v hv

private abbrev h2c1b2_c2pb {m2 m3 : ℕ} (f : MPt → MPt) (c2 : OpPhysicalComparison (Fin m2) (Fin m3)) :
    OpPhysicalComparison (Fin m2) (Fin m3) :=
  { c2 with affHom := { c2.affHom with base := fun u => c2.affHom.base (f u) } }

private abbrev h2c1b2_C2pb {m2 kM : ℕ} {O2 : IndependentOperatorTuple (Fin m2)} {f : MPt → MPt}
    (C2x : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kM) (fun _ : MPt => O2) (fun _ => f 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom (f 0) b)) :
    H1SlitProjectiveCalibrationAtlasV1 (α := Fin kM) (fun _ : MPt => h4ReindexPointV1 O2 f) (fun _ => (0 : MPt))
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ (h4ReindexPointV1 O2 f).modDom 0 b) :=
  { index := C2x.index, X := C2x.X, V := C2x.V, open_base := C2x.open_base, open_angle := C2x.open_angle,
    standard := C2x.standard,
    line := fun a =>
      { frame := (C2x.line a).frame
        model := fun s hs p hp => (h2c1b2_germ_equiv (O := O2) (f := f)).trans ((C2x.line a).model s hs p hp)
        model_reads := fun s hs p hp v hv => (C2x.line a).model_reads s hs p hp ⟨v.U, v.W, v.lift, v.at_point, v.rep⟩ hv },
    lift := C2x.lift, cover := C2x.cover, flat := C2x.flat, flat_iso := C2x.flat_iso,
    square := fun a b => C2x.square a b,
    angular := fun a b s hsₐ hsᵦ Uₐ Uᵦ Wₐ Wᵦ hOv Lₐ Lᵦ hWa hWb pₐ pᵦ hp hₐ hᵦ rₐ rᵦ v hv =>
      C2x.angular a b s hsₐ hsᵦ Uₐ Uᵦ Wₐ Wᵦ hOv Lₐ Lᵦ hWa hWb pₐ pᵦ hp hₐ hᵦ rₐ rᵦ v hv }

private lemma h2c1b2_slit_win {Lam : ℂ} {m2 m3 kM kT : ℕ}
    {O2 : IndependentOperatorTuple (Fin m2)} {O3 : IndependentOperatorTuple (Fin m3)} {f : MPt → MPt} (hf0 : f 0 = 0)
    {c2 : OpPhysicalComparison (Fin m2) (Fin m3)} (hc20 : c2.affHom.base 0 = 0)
    {C2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kM) (fun _ => O2) (fun _ => (0 : MPt)) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 b)}
    {C2x : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kM) (fun _ => O2) (fun _ => f 0) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom (f 0) b)}
    {C3 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT) (fun _ => O3) (fun _ => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O3.modDom 0 c)}
    (hC2eq : HEq C2x C2) (hO2 : IsIndependentOperatorObjectV2 Lam O2) (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (hO2pb : IsIndependentOperatorObjectV2 Lam (h4ReindexPointV1 O2 f))
    (hFl2 : C2.flat 0 ((false, false), false) f1CalibratedConePt = O2.coneFrame 0)
    (hFl3 : C3.flat 0 ((false, false), false) f1CalibratedConePt = O3.coneFrame 0)
    (hR2 : IsRootedOpPhysicalComparisonV1 O2 O3 1 (fun _ => 1) id id c2 C2 (hc20.symm ▸ C3))
    (h2pb0 : (h2c1b2_c2pb f c2).affHom.base 0 = 0)
    (hC2x_props : C2x.index = C2.index ∧ C2x.X = C2.X ∧ C2x.V = C2.V ∧ C2x.standard = C2.standard ∧ C2x.flat = C2.flat ∧
      h4RootSliceStandardAtV1 C2x ∧ C2x.flat (f 0) ((false, false), false) f1CalibratedConePt = O2.coneFrame (f 0))
    (hAff2 : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O3) c2.affHom)
    (hFModPb : ∀ i j Ws Wt, OpCompModPair (h4ReindexPointV1 O2 f) O3 (h2c1b2_c2pb f c2).affHom i j Ws Wt →
      ∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt ((h2c1b2_c2pb f c2).FMod i j v))
    (hPairEq : ∀ i j Ws Wt, OpCompModPair (h4ReindexPointV1 O2 f) O3 (h2c1b2_c2pb f c2).affHom i j Ws Wt ↔ OpCompModPair O2 O3 c2.affHom i j Ws Wt)
    (cover_M : Finset (H4RootedPhysicalSliceWindowV1 (h := c2.affHom) (k := c2.kOp) C2 (hc20.symm ▸ C3)))
    (hCovM : ∀ a b z, ∃ R ∈ cover_M, ∃ w : ℂ × ℂ, P1P1Same a b z (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 w ∧ (![w.1, w.2] : H3ModQ) ∈ R.window)
    (hSlitM : ∀ R ∈ cover_M, h4GluedSliceWindowSlitMarkComparisonV1 R c2.FMod)
    (R : H4RootedPhysicalSliceWindowV1 (h := (h2c1b2_c2pb f c2).affHom) (k := (h2c1b2_c2pb f c2).kOp) (h2c1b2_C2pb C2x) (h2pb0.symm ▸ C3)) :
    h4GluedSliceWindowSlitMarkComparisonV1 R (h2c1b2_c2pb f c2).FMod := by
    let O2_pb := h4ReindexPointV1 O2 f
    let c2_pb := h2c1b2_c2pb f c2
    let C2_pb := h2c1b2_C2pb C2x
    have hExWin : ∀ q ∈ R.window, ∃ (Vs Vt : Set H3ModQ) (Us Ut : Set F1PhasePt),
        IsOpen Vs ∧ IsOpen Vt ∧ R.P.angle q ∈ Vs ∧ q ∈ Vt ∧
        Vs ⊆ R.P.source ∩ C2_pb.V R.s ∧ Vt ⊆ R.window ∧
        MapsTo R.P.angle Vt Vs ∧ MapsTo R.P.angleInv Vs Vt ∧
        OpModDomLiftsInto O2_pb 0 R.P.i Us (h1SymbolCone Vs) ∧
        OpModDomLiftsInto O3 (c2_pb.affHom.base 0) R.P.j Ut (h1SymbolCone Vt) := by
      intro q hq
      let Vt0 : Set H3ModQ := R.window
      let Vs0 : Set H3ModQ := R.P.source ∩ R.P.angleInv ⁻¹' Vt0
      have hVs0O : IsOpen Vs0 :=
        ContinuousOn.isOpen_inter_preimage (f := R.P.angleInv)
          (fun u hu => (R.P.spec.2.2.2.2.2.2.1 u hu).continuousAt.continuousWithinAt) R.P.spec.2.1 Metric.isOpen_ball
      have hAngq := R.P.spec.2.2.2.2.2.2.2.1 q (R.in_parent hq)
      refine ⟨Vs0, Vt0, O2_pb.UOp R.P.i, O3.UOp R.P.j, hVs0O, Metric.isOpen_ball, ⟨hAngq.1, by simpa [hAngq.2.1] using hq⟩, hq,
        fun u hu => ⟨hu.1, by rw [← (R.P.spec.2.2.2.2.2.2.2.2.1 u hu.1).2]; exact R.in_source hu.2⟩, Subset.rfl,
        fun u hu => let h := R.P.spec.2.2.2.2.2.2.2.1 u (R.in_parent hu); ⟨h.1, by simpa [h.2.1] using hu⟩, fun _ hu => hu.2,
        ⟨(hO2pb.1.1 R.P.i).1, (hO2pb.1.1 R.P.i).2, Subset.rfl, h2c1b_cone_open hVs0O,
          fun _ hu => ⟨hu.2, fun c hc => ⟨hu.1, mul_ne_zero hc hu.2⟩⟩,
          fun u hu => (R.P.spec.2.2.2.1 ⟨hu.1.1, hu.2⟩).1.1,
          fun u hu =>
            let hM := (R.P.spec.2.2.2.1 ⟨hu.1.1, hu.2⟩).1.1
            ⟨(((h2c1b_mod0 hO2pb).2.1 R.P.i u.1 u.2).mp hM).2, (h2c1b_mod0 hO2pb).2.2.1 R.P.i u hM⟩⟩,
        ⟨(hO3.1.1 R.P.j).1, (hO3.1.1 R.P.j).2, Subset.rfl, h2c1b_cone_open Metric.isOpen_ball,
          fun _ hu => ⟨hu.2, fun c hc => ⟨hu.1, mul_ne_zero hc hu.2⟩⟩,
          fun u hu => (R.P.spec.2.2.2.2.1 ⟨R.in_parent hu.1, hu.2⟩).1.1,
          fun u hu => by
            have hM0 : u ∈ O3.modDom 0 R.P.j :=
              Eq.mp (congrArg (fun y => u ∈ O3.modDom y R.P.j) h2pb0) (R.P.spec.2.2.2.2.1 ⟨R.in_parent hu.1, hu.2⟩).1.1
            have hIn0 := (((h2c1b_mod0 hO3).2.1 R.P.j u.1 u.2).mp hM0).2
            have hU0 := (h2c1b_mod0 hO3).2.2.1 R.P.j u hM0
            exact ⟨Eq.mpr (congrArg (fun y => AtlasInChart O3.OY (O3.Q y (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 u.1) R.P.j) h2pb0) hIn0,
              Eq.mpr (congrArg (fun y => f1ContactToPhase (atlasCoord O3.phiY (O3.Q y (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 u.1) R.P.j) u.2 ∈ O3.UOp R.P.j) h2pb0) hU0⟩⟩⟩
    refine ⟨hExWin, fun q hq Vs Vt hVsO hVs hVtO hVt hMap _ Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v => ?_⟩
    let ps := h1RootOpMarkV1 Is zs
    let pt := h1RootOpMarkV1 It zt
    have hPair : OpCompModPair O2_pb O3 c2_pb.affHom R.P.i R.P.j (h1SymbolCone Vs) (h1SymbolCone Vt) := by
      refine ⟨Ls.2.2.2.1, Ls.2.2.2.2.1, fun u hu => R.P.spec.2.2.2.1 ⟨(hVs hu.1).1, hu.2⟩,
        Lt.2.2.2.1, Lt.2.2.2.2.1, fun u hu => R.P.spec.2.2.2.2.1 ⟨R.in_parent (hVt hu.1), hu.2⟩, fun u hu => ?_⟩
      have hAng := R.P.spec.2.2.2.2.2.2.2.1 ![u.1.1, u.1.2] (R.in_parent (hVt hu.1))
      have hEq : ![R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1] = R.P.angle ![u.1.1, u.1.2] := by funext k; fin_cases k <;> rfl
      exact ⟨(R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1), ⟨by simpa [hEq] using hMap hu.1, hu.2⟩, by simpa using hAng.2.2⟩
    have hf : opModIsAnalytic 0 (h1SymbolCone Vt) (c2_pb.FMod R.P.i R.P.j v.val) :=
      hFModPb R.P.i R.P.j _ _ hPair 0 v.val v.property
    refine ⟨hf, ?_⟩
    rcases hCovM (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1) with ⟨R0, hR0, w, hSameW, hwWin⟩
    have hPW := h2c1b_p1p1_of_same hSameW
    let wQ : H3ModQ := ![w.1, w.2]
    rcases (hSlitM R0 hR0).1 wQ hwWin with ⟨Vs0_b, Vt0_b, Us0, Ut0, hVs0bO, hVt0bO, hAngW, hwVt0b, hVs0bSub, hVt0bSub, hMap0b, hMap0bInv, hLs0b, hLt0b⟩
    -- Build tiny overlapping open neighborhoods around q (in Vt) and wQ (in Vt0_b)
    have hA2 := h2c1b_at hO2; have hA3 := h2c1b_at hO3
    have hAngQ := R.P.spec.2.2.2.2.2.2.2.1 q (R.in_parent hq)
    have hAngW0 := R0.P.spec.2.2.2.2.2.2.2.1 wQ (R0.in_parent hwWin)
    have hQ3Same := h2c1b_Q_patch hO3 hPW.1 hPW.2.1
    have hQ2Same : AtlasSame O2.OY O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1))
        (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 (R0.P.angle wQ 0, R0.P.angle wQ 1)) := by
      have hM1 : AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f
          (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1))
          (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) := by
        simpa [O2_pb, c2_pb, h4ReindexPointV1, Function.comp, hf0, h2pb0, hc20] using hAngQ.2.2
      have hM2 : AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f
          (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 (R0.P.angle wQ 0, R0.P.angle wQ 1))
          (O3.Q 0 (O3.modPatch R0.P.j).1 (O3.modPatch R0.P.j).2 w) := by
        simpa [hc20, wQ] using hAngW0.2.2
      rcases hAff2.2.2.2.2.2.2.2.1 _ _ hM1 with ⟨p1, hp1S, hp1V, hp1F⟩
      rcases hAff2.2.2.2.2.2.2.2.1 _ _ hM2 with ⟨p2, hp2S, hp2V, hp2F⟩
      have hS := hAff2.2.2.2.2.2.2.1.1 p1 p2 hp1V hp2V (h2c1b_same_trans hA3 (h2c1b_same_symm hA3 hp1S) (h2c1b_same_trans hA3 (hPW.2.2 ▸ hQ3Same) hp2S))
      exact h2c1b_same_trans hA2 (h2c1b_same_symm hA2 hp1F) (h2c1b_same_trans hA2 hS hp2F)
    have hPS := (h2c1b_cal hO2).1.2.2.2.self_of_nhds.2.1.1 _ _ _ _ _ _ hQ2Same
    have hPA := h2c1b_p1p1_of_same hPS
    have hPWInv := h2c1b_p1p1_inv hPW.1 hPW.2.1; have hPAInv := h2c1b_p1p1_inv hPA.1 hPA.2.1
    -- Shrink Vt0 around wQ and Vt' around q so all overlap maps and opCompDov hold
    have hqVt : q ∈ Vt := by have hEq : ![pt.1.1, pt.1.2] = q := by funext k; fin_cases k <;> simp [pt, hpt]
                             rw [← hEq]; exact ht.1
    have hOpenPhiT := h2c1b_p1p1Q_contAt (q := q) hPW.1 hPW.2.1
    have hOpenPhiTInv := h2c1b_p1p1Q_contAt (q := wQ) (by simpa [wQ, hPW.2.2] using hPWInv.2.1) (by simpa [wQ, hPW.2.2] using hPWInv.2.2)
    have hOpenPhiSInv := h2c1b_p1p1Q_contAt (q := R0.P.angle wQ) (by simpa [hPA.2.2] using hPAInv.2.1) (by simpa [hPA.2.2] using hPAInv.2.2)
    have hOpenPhiS := h2c1b_p1p1Q_contAt (q := R.P.angle q) hPA.1 hPA.2.1
    -- Because opCompDov, opModDomOv are open in sky coordinates, pick small balls Vt0 (around wQ) and Vt' (around q)
    have hSky2 := (h2c1b_sky0 hO2).choose_spec.2.2.2 0 (mem_of_mem_nhds (h2c1b_sky0 hO2).choose_spec.1)
    have hSky3 := (h2c1b_sky0 hO3).choose_spec.2.2.2 0 (mem_of_mem_nhds (h2c1b_sky0 hO3).choose_spec.1)
    have hInS_R : AtlasInChart O2.OY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1)) R.P.i := by
      have hE : ![R.P.angle q 0, R.P.angle q 1] = R.P.angle q := by funext k; fin_cases k <;> rfl
      have hL : ((R.P.angle q 0, R.P.angle q 1), (1 : ℂ)) ∈ O2_pb.modDom 0 R.P.i :=
        Ls.2.2.2.2.2.1 ⟨by change ![R.P.angle q 0, R.P.angle q 1] ∈ Vs; rw [hE]; exact hMap hqVt, one_ne_zero⟩
      exact (((h2c1b_mod0 hO2).2.1 R.P.i (R.P.angle q 0, R.P.angle q 1) 1).mp
        (by simpa [O2_pb, h4ReindexPointV1, Function.comp, hf0] using hL)).2
    have hInS_R0 : AtlasInChart O2.OY (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 (R0.P.angle wQ 0, R0.P.angle wQ 1)) R0.P.i := by
      have hE : ![R0.P.angle wQ 0, R0.P.angle wQ 1] = R0.P.angle wQ := by funext k; fin_cases k <;> rfl
      have hL : ((R0.P.angle wQ 0, R0.P.angle wQ 1), (1 : ℂ)) ∈ O2.modDom 0 R0.P.i :=
        hLs0b.2.2.2.2.2.1 ⟨by change ![R0.P.angle wQ 0, R0.P.angle wQ 1] ∈ Vs0_b; rw [hE]; exact hAngW, one_ne_zero⟩
      exact (((h2c1b_mod0 hO2).2.1 R0.P.i (R0.P.angle wQ 0, R0.P.angle wQ 1) 1).mp hL).2
    have hInT_R : AtlasInChart O3.OY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) R.P.j := by
      have hE : ![q 0, q 1] = q := by funext k; fin_cases k <;> rfl
      have hL1 : ((q 0, q 1), (1 : ℂ)) ∈ O3.modDom (c2_pb.affHom.base 0) R.P.j :=
        Lt.2.2.2.2.2.1 ⟨by change ![q 0, q 1] ∈ Vt; rw [hE]; exact hqVt, one_ne_zero⟩
      have hL : ((q 0, q 1), (1 : ℂ)) ∈ O3.modDom 0 R.P.j :=
        Eq.mp (congrArg (fun y => ((q 0, q 1), (1 : ℂ)) ∈ O3.modDom y R.P.j) h2pb0) hL1
      exact (((h2c1b_mod0 hO3).2.1 R.P.j (q 0, q 1) 1).mp hL).2
    have hInT_R0 : AtlasInChart O3.OY (O3.Q 0 (O3.modPatch R0.P.j).1 (O3.modPatch R0.P.j).2 w) R0.P.j := by
      have hL : (w, (1 : ℂ)) ∈ O3.modDom (c2.affHom.base 0) R0.P.j :=
        hLt0b.2.2.2.2.2.1 ⟨by change ![w.1, w.2] ∈ Vt0_b; exact hwVt0b, one_ne_zero⟩
      exact (((h2c1b_mod0 hO3).2.1 R0.P.j w 1).mp (Eq.mp (congrArg (fun y => (w, (1 : ℂ)) ∈ O3.modDom y R0.P.j) hc20) hL)).2
    -- Every u near wQ has lift in opModDomOv/opCompModDsrcV2, and every u near q has lift in opCompModDovV2!
    have hEvW0 : ∀ᶠ u in 𝓝 wQ, u ∈ Vt0_b ∧
        ((O3.modPatch R0.P.j).1 ≠ (O3.modPatch R.P.j).1 → u 0 ≠ 0) ∧
        ((O3.modPatch R0.P.j).2 ≠ (O3.modPatch R.P.j).2 → u 1 ≠ 0) ∧
        (![(p1p1Coord (O3.modPatch R0.P.j) (O3.modPatch R.P.j) (u 0, u 1)).1,
           (p1p1Coord (O3.modPatch R0.P.j) (O3.modPatch R.P.j) (u 0, u 1)).2] : H3ModQ) ∈ Vt ∧
        ((O2.modPatch R0.P.i).1 ≠ (O2.modPatch R.P.i).1 → R0.P.angle u 0 ≠ 0) ∧
        ((O2.modPatch R0.P.i).2 ≠ (O2.modPatch R.P.i).2 → R0.P.angle u 1 ≠ 0) ∧
        (![(p1p1Coord (O2.modPatch R0.P.i) (O2.modPatch R.P.i) (R0.P.angle u 0, R0.P.angle u 1)).1,
           (p1p1Coord (O2.modPatch R0.P.i) (O2.modPatch R.P.i) (R0.P.angle u 0, R0.P.angle u 1)).2] : H3ModQ) ∈ Vs := by
      have hContAng0 : ContinuousAt R0.P.angle wQ := (R0.P.spec.2.2.2.2.2.1 wQ (R0.in_parent hwWin)).continuousAt
      refine Filter.Eventually.and (hVt0bO.mem_nhds hwVt0b) ?_
      refine Filter.Eventually.and (if h : (O3.modPatch R0.P.j).1 = (O3.modPatch R.P.j).1 then Eventually.of_forall fun _ hne => (hne h).elim
        else Filter.Eventually.mono ((continuous_apply (0 : Fin 2)).continuousAt.preimage_mem_nhds ((isOpen_ne (x := (0 : ℂ))).mem_nhds (by simpa [wQ, hPW.2.2] using hPWInv.2.1 h))) fun _ hu _ => hu) ?_
      refine Filter.Eventually.and (if h : (O3.modPatch R0.P.j).2 = (O3.modPatch R.P.j).2 then Eventually.of_forall fun _ hne => (hne h).elim
        else Filter.Eventually.mono ((continuous_apply (1 : Fin 2)).continuousAt.preimage_mem_nhds ((isOpen_ne (x := (0 : ℂ))).mem_nhds (by simpa [wQ, hPW.2.2] using hPWInv.2.2 h))) fun _ hu _ => hu) ?_
      refine Filter.Eventually.and (hOpenPhiTInv.preimage_mem_nhds (hVtO.mem_nhds (by
        have h1 : (![(p1p1Coord (O3.modPatch R0.P.j) (O3.modPatch R.P.j) (wQ 0, wQ 1)).1, (p1p1Coord (O3.modPatch R0.P.j) (O3.modPatch R.P.j) (wQ 0, wQ 1)).2] : H3ModQ) = q := by funext k; fin_cases k <;> simp [wQ, ← hPW.2.2, hPWInv.1]
        rw [h1]; exact hqVt))) ?_
      refine Filter.Eventually.and (if h : (O2.modPatch R0.P.i).1 = (O2.modPatch R.P.i).1 then Eventually.of_forall fun _ hne => (hne h).elim
        else Filter.Eventually.mono (((continuous_apply (0 : Fin 2)).continuousAt.comp hContAng0).preimage_mem_nhds ((isOpen_ne (x := (0 : ℂ))).mem_nhds (by simpa [hPA.2.2] using hPAInv.2.1 h))) fun _ hu _ => hu) ?_
      refine Filter.Eventually.and (if h : (O2.modPatch R0.P.i).2 = (O2.modPatch R.P.i).2 then Eventually.of_forall fun _ hne => (hne h).elim
        else Filter.Eventually.mono (((continuous_apply (1 : Fin 2)).continuousAt.comp hContAng0).preimage_mem_nhds ((isOpen_ne (x := (0 : ℂ))).mem_nhds (by simpa [hPA.2.2] using hPAInv.2.2 h))) fun _ hu _ => hu) ?_
      exact (hOpenPhiSInv.comp hContAng0).preimage_mem_nhds (hVsO.mem_nhds (by
        have h1 : (![(p1p1Coord (O2.modPatch R0.P.i) (O2.modPatch R.P.i) (R0.P.angle wQ 0, R0.P.angle wQ 1)).1, (p1p1Coord (O2.modPatch R0.P.i) (O2.modPatch R.P.i) (R0.P.angle wQ 0, R0.P.angle wQ 1)).2] : H3ModQ) = R.P.angle q := by funext k; fin_cases k <;> simp [← hPA.2.2, hPAInv.1]
        dsimp only [Function.comp]; rw [h1]; exact hMap hqVt))
    rcases Metric.eventually_nhds_iff.mp hEvW0 with ⟨r0, hr0pos, hr0⟩
    let Vt0 : Set H3ModQ := Metric.ball wQ r0
    let Vs0 : Set H3ModQ := R0.P.source ∩ R0.P.angleInv ⁻¹' Vt0
    have hVs0O : IsOpen Vs0 :=
      ContinuousOn.isOpen_inter_preimage (f := R0.P.angleInv)
        (fun u hu => (R0.P.spec.2.2.2.2.2.2.1 u hu).continuousAt.continuousWithinAt)
        R0.P.spec.2.1 Metric.isOpen_ball
    have hVs0Sub : Vs0 ⊆ Vs0_b := fun u hu => by
      rw [← (R0.P.spec.2.2.2.2.2.2.2.2.1 u hu.1).2]; exact hMap0b (hr0 hu.2).1
    have hVt0Sub : Vt0 ⊆ Vt0_b := fun _ hu => (hr0 hu).1
    have hEvQ : ∀ᶠ u in 𝓝 q, u ∈ Vt ∧
        ((O3.modPatch R.P.j).1 ≠ (O3.modPatch R0.P.j).1 → u 0 ≠ 0) ∧
        ((O3.modPatch R.P.j).2 ≠ (O3.modPatch R0.P.j).2 → u 1 ≠ 0) ∧
        (![(p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) (u 0, u 1)).1,
           (p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) (u 0, u 1)).2] : H3ModQ) ∈ Vt0 ∧
        ((O2.modPatch R.P.i).1 ≠ (O2.modPatch R0.P.i).1 → R.P.angle u 0 ≠ 0) ∧
        ((O2.modPatch R.P.i).2 ≠ (O2.modPatch R0.P.i).2 → R.P.angle u 1 ≠ 0) ∧
        (![(p1p1Coord (O2.modPatch R.P.i) (O2.modPatch R0.P.i) (R.P.angle u 0, R.P.angle u 1)).1,
           (p1p1Coord (O2.modPatch R.P.i) (O2.modPatch R0.P.i) (R.P.angle u 0, R.P.angle u 1)).2] : H3ModQ) ∈ Vs0 := by
      have hContAng : ContinuousAt R.P.angle q := (R.P.spec.2.2.2.2.2.1 q (R.in_parent hq)).continuousAt
      refine Filter.Eventually.and (hVtO.mem_nhds hqVt) ?_
      refine Filter.Eventually.and (if h : (O3.modPatch R.P.j).1 = (O3.modPatch R0.P.j).1 then Eventually.of_forall fun _ hne => (hne h).elim
        else Filter.Eventually.mono ((continuous_apply (0 : Fin 2)).continuousAt.preimage_mem_nhds ((isOpen_ne (x := (0 : ℂ))).mem_nhds (hPW.1 h))) fun _ hu _ => hu) ?_
      refine Filter.Eventually.and (if h : (O3.modPatch R.P.j).2 = (O3.modPatch R0.P.j).2 then Eventually.of_forall fun _ hne => (hne h).elim
        else Filter.Eventually.mono ((continuous_apply (1 : Fin 2)).continuousAt.preimage_mem_nhds ((isOpen_ne (x := (0 : ℂ))).mem_nhds (hPW.2.1 h))) fun _ hu _ => hu) ?_
      refine Filter.Eventually.and (hOpenPhiT.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by
        have h1 : (![(p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) (q 0, q 1)).1, (p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) (q 0, q 1)).2] : H3ModQ) = wQ := by funext k; fin_cases k <;> simp [wQ, hPW.2.2]
        rw [h1]; exact Metric.mem_ball_self hr0pos))) ?_
      refine Filter.Eventually.and (if h : (O2.modPatch R.P.i).1 = (O2.modPatch R0.P.i).1 then Eventually.of_forall fun _ hne => (hne h).elim
        else Filter.Eventually.mono (((continuous_apply (0 : Fin 2)).continuousAt.comp hContAng).preimage_mem_nhds ((isOpen_ne (x := (0 : ℂ))).mem_nhds (hPA.1 h))) fun _ hu _ => hu) ?_
      refine Filter.Eventually.and (if h : (O2.modPatch R.P.i).2 = (O2.modPatch R0.P.i).2 then Eventually.of_forall fun _ hne => (hne h).elim
        else Filter.Eventually.mono (((continuous_apply (1 : Fin 2)).continuousAt.comp hContAng).preimage_mem_nhds ((isOpen_ne (x := (0 : ℂ))).mem_nhds (hPA.2.1 h))) fun _ hu _ => hu) ?_
      exact (hOpenPhiS.comp hContAng).preimage_mem_nhds (hVs0O.mem_nhds (by
        have hEq : ![R0.P.angle wQ 0, R0.P.angle wQ 1] = R0.P.angle wQ := by funext k; fin_cases k <;> rfl
        dsimp only [Function.comp]; rw [hPA.2.2, hEq]; exact ⟨hAngW0.1, Set.mem_preimage.mpr (by rw [hAngW0.2.1]; exact Metric.mem_ball_self hr0pos)⟩))
    rcases Metric.eventually_nhds_iff.mp hEvQ with ⟨r', hr'pos, hr'⟩
    let Vt' : Set H3ModQ := Metric.ball q r'
    let Vs' : Set H3ModQ := R.P.source ∩ R.P.angleInv ⁻¹' Vt'
    have hVs'O : IsOpen Vs' :=
      ContinuousOn.isOpen_inter_preimage (f := R.P.angleInv)
        (fun u hu => (R.P.spec.2.2.2.2.2.2.1 u hu).continuousAt.continuousWithinAt) R.P.spec.2.1 Metric.isOpen_ball
    have hVs'Sub : Vs' ⊆ Vs := fun u hu => by rw [← (R.P.spec.2.2.2.2.2.2.2.2.1 u hu.1).2]; exact hMap (hr' hu.2).1
    have hVt'Sub : Vt' ⊆ Vt := fun _ hu => (hr' hu).1
    -- Pick tiny Vt' around q inside Vt with opCompDov + O2.OOp + O3.OOp lift and define bijective Vt0, Vs0
    have hInO3_12 : AtlasInChart O3.OY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) R0.P.j :=
      (h2c1b_same_trans hA3 (hPW.2.2 ▸ hQ3Same) (h2c1b_in_coord hInT_R0)).1
    have hInO2_12 : AtlasInChart O2.OY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1)) R0.P.i :=
      (h2c1b_same_trans hA2 hQ2Same (h2c1b_in_coord hInS_R0)).1
    have hLiftDovQ : f1ContactToPhase (atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) R.P.j) 1 ∈
        opCompDov O2 O3 c2.affHom R.P.i R0.P.i R.P.j R0.P.j := by
      have hO3o := (hSky3.2.1 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1) 1 one_ne_zero).2.1 R.P.j R0.P.j hInT_R hInO3_12
      have hy1 : atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) R.P.j ∈ c2.affHom.Vtgt R.P.j :=
        Eq.mp (congrArg (fun y => atlasCoord O3.phiY (O3.Q y (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) R.P.j ∈ c2.affHom.Vtgt R.P.j) hc20)
          (hR2.2.2.2.1 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1) R.P.j
            (Eq.mpr (congrArg (fun y => AtlasInChart O3.OY (O3.Q y (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) R.P.j) hc20) hInT_R)).1
      have hSameT := h2c1b_same_trans hA3 (h2c1b_same_symm hA3 (h2c1b_in_coord hInT_R)) (h2c1b_in_coord hInO3_12)
      have hy2 : O3.phiY R.P.j R0.P.j (atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) R.P.j) ∈ c2.affHom.Vtgt R0.P.j := by
        rw [hSameT.2]
        exact Eq.mp (congrArg (fun y => atlasCoord O3.phiY (O3.Q y (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) R0.P.j ∈ c2.affHom.Vtgt R0.P.j) hc20)
          (hR2.2.2.2.1 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1) R0.P.j
            (Eq.mpr (congrArg (fun y => AtlasInChart O3.OY (O3.Q y (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) R0.P.j) hc20) hInO3_12)).1
      have hP2c1 : f1PhaseToContact (f1ContactToPhase (atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) R.P.j) 1) =
          atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) R.P.j := by
        funext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase]
      have hM1 : AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f
          (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1))
          (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) := by
        simpa [O2_pb, c2_pb, h4ReindexPointV1, Function.comp, hf0, h2pb0, hc20] using hAngQ.2.2
      rcases hAff2.2.2.2.2.2.2.2.1 _ _ hM1 with ⟨q1, hq1S, hq1V, hq1F⟩
      have hF1 := h2c1b_same_trans hA2 (hAff2.2.2.2.2.2.2.1.1 _ q1 hy1 hq1V (h2c1b_same_trans hA3 (h2c1b_same_symm hA3 (h2c1b_in_coord hInT_R)) hq1S)) hq1F
      have hF1i := h2c1b_same_trans hA2 hF1 (h2c1b_in_coord hInS_R)
      have hF2 := h2c1b_same_trans hA2 (hAff2.2.2.2.2.2.2.1.1 _ q1 (hSameT.2 ▸ hy2) hq1V (h2c1b_same_trans hA3 (h2c1b_same_symm hA3 (h2c1b_in_coord hInO3_12)) hq1S)) hq1F
      have hF2i := h2c1b_same_trans hA2 hF2 (h2c1b_in_coord hInO2_12)
      have hV1 : atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1)) R.P.i ∈ c2.affHom.Vsrc R.P.i := hR2.2.2.1 _ _ _ _ hInS_R
      have hV2 : atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1)) R0.P.i ∈ c2.affHom.Vsrc R0.P.i := hR2.2.2.1 _ _ _ _ hInO2_12
      have hInF1 : AtlasInChart O3.OY (c2.affHom.f (R.P.i, atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1)) R.P.i)) R.P.j := by
        rcases hM1 with ⟨p0, hp0S, hp0V, hp0F⟩
        exact (h2c1b_same_trans hA3 (hAff2.2.2.2.2.2.1.1 _ p0 hV1 hp0V (h2c1b_same_trans hA2 (h2c1b_same_symm hA2 (h2c1b_in_coord hInS_R)) hp0S)) (h2c1b_same_trans hA3 hp0F (h2c1b_in_coord hInT_R))).1
      have hInF2 : AtlasInChart O3.OY (c2.affHom.f (R0.P.i, atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1)) R0.P.i)) R0.P.j := by
        rcases hM1 with ⟨p0, hp0S, hp0V, hp0F⟩
        exact (h2c1b_same_trans hA3 (hAff2.2.2.2.2.2.1.1 _ p0 hV2 hp0V (h2c1b_same_trans hA2 (h2c1b_same_symm hA2 (h2c1b_in_coord hInO2_12)) hp0S)) (h2c1b_same_trans hA3 hp0F (h2c1b_in_coord hInO3_12))).1
      have hu1 := (hAff2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ hV1 hInF1).1
      have hu2 := (hAff2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ hV2 hInF2).1
      have hc3Nz : O3.cY R.P.j R0.P.j (atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) R.P.j) ≠ 0 := by
        intro h0; have hC := (h2c1b_cal hO3).1.2.1.1.2.2 R.P.j R0.P.j R.P.j _ hSameT.1 (hA3.2.2.2.2.1 _ _ hSameT.1)
        have h1 := (h2c1b_cal hO3).1.2.1.1.2.1 R.P.j _ ((hA3.2.1 _ _).2 hSameT.1)
        dsimp only [opToCalibratedAffine] at hC h1; rw [h0, mul_zero, h1] at hC; exact one_ne_zero hC.symm
      have hP2c2 : f1PhaseToContact (f1ContactSymplect (O3.phiY R.P.j R0.P.j) (O3.cY R.P.j R0.P.j)
          (f1ContactToPhase (atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) R.P.j) 1)) =
          atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) R0.P.j := by
        unfold f1ContactSymplect; rw [hP2c1, hSameT.2]
        have hGen : ∀ (y : P9Pt) (t : ℂ), t ≠ 0 → f1PhaseToContact (f1ContactToPhase y t) = y := fun y t ht => by
          funext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, ht]
        exact hGen _ _ (mul_ne_zero (inv_ne_zero hc3Nz) one_ne_zero)
      refine ⟨hO3o, by rw [hP2c1]; exact hy1, by rw [hP2c1]; exact hy2,
        by rw [hP2c1]; exact hF1i.1, by rw [hP2c1, hSameT.2]; exact hF2i.1, ?_, ?_⟩
      · have hF1e : atlasCoord O2.phiY (c2.affHom.fInv (R.P.j, atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) R.P.j)) R.P.i = atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1)) R.P.i := hF1i.2
        unfold opCompPhaseMap; dsimp only; rw [hP2c1, hF1e]; exact (hSky2.2.1 _ _ _ _ (mul_ne_zero hu1 one_ne_zero)).2.1 R.P.i R0.P.i hInS_R hInO2_12
      · have hF2e : atlasCoord O2.phiY (c2.affHom.fInv (R0.P.j, atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) R0.P.j)) R0.P.i = atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1)) R0.P.i := hF2i.2
        unfold opCompPhaseMap; dsimp only; rw [hP2c2, hF2e]; unfold f1ContactSymplect; rw [hP2c1]; exact (hSky2.2.1 _ _ _ _ (mul_ne_zero hu2 (mul_ne_zero (inv_ne_zero hc3Nz) one_ne_zero))).1 R0.P.i hInO2_12
    have hDovO : IsOpen (opCompDov O2 O3 c2.affHom R.P.i R0.P.i R.P.j R0.P.j) := (hR2.2.2.2.2.2.1 R.P.i R0.P.i R.P.j R0.P.j).1.2.1
    have hContLift3 : ContinuousAt (fun u : H3ModQ => f1ContactToPhase (atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (u 0, u 1)) R.P.j) 1) q := by
      have hQ := (h2c1b_sky0 hO3).choose_spec.2.2.1 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (0, (q 0, q 1)) ⟨mem_of_mem_nhds (h2c1b_sky0 hO3).choose_spec.1, trivial⟩
      rcases hQ with ⟨k, hkEv, hkDiff⟩
      have hS := h2c1b_same_trans hA3 (h2c1b_same_symm hA3 (h2c1b_in_coord hkEv.self_of_nhds)) (h2c1b_in_coord hInT_R)
      have hPairC : ContinuousAt (fun u : H3ModQ => ((0 : MPt), (u 0, u 1))) q :=
        continuousAt_const.prodMk ((continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt)
      have hCk : ContinuousAt (fun u : H3ModQ => atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (u 0, u 1)) k) q :=
        ContinuousAt.comp (g := fun y' : MPt × (ℂ × ℂ) => atlasCoord O3.phiY (O3.Q y'.1 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 y'.2) k)
          (f := fun u : H3ModQ => ((0 : MPt), (u 0, u 1))) hkDiff.continuousAt hPairC
      have hPhiC : ContinuousAt (O3.phiY k R.P.j) (atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1)) k) :=
        (hA3.2.2.2.1 k R.P.j).continuousOn.continuousAt ((hA3.2.1 k R.P.j).1.mem_nhds hS.1)
      have hCoordC : ContinuousAt (fun u : H3ModQ => atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (u 0, u 1)) R.P.j) q := by
        refine (ContinuousAt.comp (g := O3.phiY k R.P.j) (f := fun u : H3ModQ => atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (u 0, u 1)) k) hPhiC hCk).congr ?_
        filter_upwards [hPairC.preimage_mem_nhds hkEv, hCk.preimage_mem_nhds ((hA3.2.1 k R.P.j).1.mem_nhds hS.1)] with u hu1 hu2
        exact (hA3.2.2.2.2.2.2.1 _ k R.P.j _ hu1 hu2).2
      have hC2p : Continuous (fun y : P9Pt => f1ContactToPhase y 1) := by
        unfold f1ContactToPhase
        refine Continuous.prodMk (continuous_pi fun k => ?_) (continuous_pi fun k => ?_)
        · fin_cases k; exact continuous_apply 0; exact continuous_apply 1; exact continuous_apply 4
        · fin_cases k; exact continuous_const; exact continuous_const.mul (continuous_apply 2); exact continuous_const.mul (continuous_apply 3)
      exact hC2p.continuousAt.comp hCoordC
    have hContLift2 : ContinuousAt (fun u : H3ModQ => f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle u 0, R.P.angle u 1)) R.P.i) 1) q := by
      have hQ := (h2c1b_sky0 hO2).choose_spec.2.2.1 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (0, (R.P.angle q 0, R.P.angle q 1)) ⟨mem_of_mem_nhds (h2c1b_sky0 hO2).choose_spec.1, trivial⟩
      rcases hQ with ⟨k, hkEv, hkDiff⟩
      have hS := h2c1b_same_trans hA2 (h2c1b_same_symm hA2 (h2c1b_in_coord hkEv.self_of_nhds)) (h2c1b_in_coord hInS_R)
      have hContAng : ContinuousAt R.P.angle q := (R.P.spec.2.2.2.2.2.1 q (R.in_parent hq)).continuousAt
      have hPairC : ContinuousAt (fun u : H3ModQ => ((0 : MPt), (R.P.angle u 0, R.P.angle u 1))) q :=
        continuousAt_const.prodMk (((continuous_apply 0).continuousAt.comp hContAng).prodMk ((continuous_apply 1).continuousAt.comp hContAng))
      have hCk : ContinuousAt (fun u : H3ModQ => atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle u 0, R.P.angle u 1)) k) q :=
        ContinuousAt.comp (g := fun y' : MPt × (ℂ × ℂ) => atlasCoord O2.phiY (O2.Q y'.1 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 y'.2) k)
          (f := fun u : H3ModQ => ((0 : MPt), (R.P.angle u 0, R.P.angle u 1))) hkDiff.continuousAt hPairC
      have hPhiC : ContinuousAt (O2.phiY k R.P.i) (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1)) k) :=
        (hA2.2.2.2.1 k R.P.i).continuousOn.continuousAt ((hA2.2.1 k R.P.i).1.mem_nhds hS.1)
      have hCoordC : ContinuousAt (fun u : H3ModQ => atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle u 0, R.P.angle u 1)) R.P.i) q := by
        refine (ContinuousAt.comp (g := O2.phiY k R.P.i) (f := fun u : H3ModQ => atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle u 0, R.P.angle u 1)) k) hPhiC hCk).congr ?_
        filter_upwards [hPairC.preimage_mem_nhds hkEv, hCk.preimage_mem_nhds ((hA2.2.1 k R.P.i).1.mem_nhds hS.1)] with u hu1 hu2
        exact (hA2.2.2.2.2.2.2.1 _ k R.P.i _ hu1 hu2).2
      have hC2p : Continuous (fun y : P9Pt => f1ContactToPhase y 1) := by
        unfold f1ContactToPhase
        refine Continuous.prodMk (continuous_pi fun k => ?_) (continuous_pi fun k => ?_)
        · fin_cases k; exact continuous_apply 0; exact continuous_apply 1; exact continuous_apply 4
        · fin_cases k; exact continuous_const; exact continuous_const.mul (continuous_apply 2); exact continuous_const.mul (continuous_apply 3)
      exact hC2p.continuousAt.comp hCoordC
    have hO2oQ : f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1)) R.P.i) 1 ∈ O2.OOp R.P.i R0.P.i :=
      (hSky2.2.1 _ _ _ 1 one_ne_zero).2.1 R.P.i R0.P.i hInS_R hInO2_12
    have hEvQ2 : ∀ᶠ u in 𝓝 q, u ∈ Vt' ∧
        f1ContactToPhase (atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (u 0, u 1)) R.P.j) 1 ∈ opCompDov O2 O3 c2.affHom R.P.i R0.P.i R.P.j R0.P.j ∧
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle u 0, R.P.angle u 1)) R.P.i) 1 ∈ O2.OOp R.P.i R0.P.i :=
      Filter.Eventually.and (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr'pos))
        (Filter.Eventually.and (hContLift3.preimage_mem_nhds (hDovO.mem_nhds hLiftDovQ))
          (hContLift2.preimage_mem_nhds ((hO2.1.2.1 R.P.i R0.P.i).1.mem_nhds hO2oQ)))
    rcases Metric.eventually_nhds_iff.mp hEvQ2 with ⟨r'', hr''pos, hr''⟩
    let Vt1 : Set H3ModQ := Metric.ball q r''
    let Vs1 : Set H3ModQ := R.P.source ∩ R.P.angleInv ⁻¹' Vt1
    let Vt0' : Set H3ModQ := {u ∈ Vt0 | ((O3.modPatch R0.P.j).1 ≠ (O3.modPatch R.P.j).1 → u 0 ≠ 0) ∧
      ((O3.modPatch R0.P.j).2 ≠ (O3.modPatch R.P.j).2 → u 1 ≠ 0) ∧
      (![(p1p1Coord (O3.modPatch R0.P.j) (O3.modPatch R.P.j) (u 0, u 1)).1,
         (p1p1Coord (O3.modPatch R0.P.j) (O3.modPatch R.P.j) (u 0, u 1)).2] : H3ModQ) ∈ Vt1}
    let Vs0' : Set H3ModQ := R0.P.source ∩ R0.P.angleInv ⁻¹' Vt0'
    have hVt0'O : IsOpen Vt0' := by
      have hCont : ContinuousOn (fun u : H3ModQ => (![(p1p1Coord (O3.modPatch R0.P.j) (O3.modPatch R.P.j) (u 0, u 1)).1,
          (p1p1Coord (O3.modPatch R0.P.j) (O3.modPatch R.P.j) (u 0, u 1)).2] : H3ModQ)) Vt0 := fun u hu =>
        (h2c1b_p1p1Q_contAt (hr0 hu).2.1 (hr0 hu).2.2.1).continuousWithinAt
      have hEq : Vt0' = Vt0 ∩ (fun u : H3ModQ => (![(p1p1Coord (O3.modPatch R0.P.j) (O3.modPatch R.P.j) (u 0, u 1)).1,
          (p1p1Coord (O3.modPatch R0.P.j) (O3.modPatch R.P.j) (u 0, u 1)).2] : H3ModQ)) ⁻¹' Vt1 := by
        ext u; constructor; exact fun hu => ⟨hu.1, hu.2.2.2⟩; exact fun ⟨h1, h2⟩ => ⟨h1, (hr0 h1).2.1, (hr0 h1).2.2.1, h2⟩
      rw [hEq]; exact hCont.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
    have hVs1O : IsOpen Vs1 :=
      ContinuousOn.isOpen_inter_preimage (f := R.P.angleInv)
        (fun u hu => (R.P.spec.2.2.2.2.2.2.1 u hu).continuousAt.continuousWithinAt) R.P.spec.2.1 Metric.isOpen_ball
    have hVs0'O : IsOpen Vs0' :=
      ContinuousOn.isOpen_inter_preimage (f := R0.P.angleInv)
        (fun u hu => (R0.P.spec.2.2.2.2.2.2.1 u hu).continuousAt.continuousWithinAt) R0.P.spec.2.1 hVt0'O
    have hVs1Sub : Vs1 ⊆ Vs := fun u hu => hVs'Sub ⟨hu.1, (hr'' hu.2).1⟩
    have hVt1Sub : Vt1 ⊆ Vt := fun _ hu => hVt'Sub (hr'' hu).1
    have hVt0'Sub : Vt0' ⊆ Vt0 := fun _ hu => hu.1
    have hVs0'Sub : Vs0' ⊆ Vs0 := fun _ hu => ⟨hu.1, hu.2.1⟩
    have hAngMatch : ∀ u ∈ Vt1,
        p1p1Coord (O2.modPatch R.P.i) (O2.modPatch R0.P.i) (R.P.angle u 0, R.P.angle u 1) =
        (R0.P.angle ![(p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) (u 0, u 1)).1,
          (p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) (u 0, u 1)).2] 0,
         R0.P.angle ![(p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) (u 0, u 1)).1,
          (p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) (u 0, u 1)).2] 1) := by
      intro u hu; have hu' := hr' (hr'' hu).1
      let u0 : H3ModQ := ![(p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) (u 0, u 1)).1,
        (p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) (u 0, u 1)).2]
      have hM1 : AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f
          (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle u 0, R.P.angle u 1))
          (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (u 0, u 1)) := by
        simpa [O2_pb, c2_pb, h4ReindexPointV1, Function.comp, hf0, h2pb0, hc20] using (R.P.spec.2.2.2.2.2.2.2.1 u (R.in_parent (hVt (hVt1Sub hu)))).2.2
      have hM2 : AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f
          (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 (R0.P.angle u0 0, R0.P.angle u0 1))
          (O3.Q 0 (O3.modPatch R0.P.j).1 (O3.modPatch R0.P.j).2 (u0 0, u0 1)) := by
        simpa [hc20] using (R0.P.spec.2.2.2.2.2.2.2.1 u0 (R0.in_parent (hVt0bSub (hVt0Sub hu'.2.2.2.1)))).2.2
      rcases hAff2.2.2.2.2.2.2.2.1 _ _ hM1 with ⟨p1, hp1S, hp1V, hp1F⟩
      rcases hAff2.2.2.2.2.2.2.2.1 _ _ hM2 with ⟨p2, hp2S, hp2V, hp2F⟩
      have hS := hAff2.2.2.2.2.2.2.1.1 p1 p2 hp1V hp2V (h2c1b_same_trans hA3 (h2c1b_same_symm hA3 hp1S) (h2c1b_same_trans hA3 (h2c1b_Q_patch hO3 hu'.2.1 hu'.2.2.1) hp2S))
      exact (h2c1b_p1p1_of_same ((h2c1b_cal hO2).1.2.2.2.self_of_nhds.2.1.1 _ _ _ _ _ _ (h2c1b_same_trans hA2 (h2c1b_same_symm hA2 hp1F) (h2c1b_same_trans hA2 hS hp2F)))).2.2
    have hOvS : OpModOvPair O2 0 R.P.i R0.P.i (h1SymbolCone Vs0') (h1SymbolCone Vs1) := by
      refine ⟨h2c1b_cone_open hVs0'O, fun u hu => ⟨hu.2, fun c hc => ⟨hu.1, mul_ne_zero hc hu.2⟩⟩, fun u hu => ?_,
        h2c1b_cone_open hVs1O, fun u hu => ⟨hu.2, fun c hc => ⟨hu.1, mul_ne_zero hc hu.2⟩⟩, fun u hu => ?_, fun u hu => ?_⟩
      · have hU := hLs0b.2.2.2.2.2.1 ⟨hVs0Sub (hVs0'Sub hu.1), hu.2⟩
        have hAng : R0.P.angle (R0.P.angleInv ![u.1.1, u.1.2]) = ![u.1.1, u.1.2] := (R0.P.spec.2.2.2.2.2.2.2.2.1 _ hu.1.1).2
        have h0 := hr0 hu.1.2.1; have h1 := hAng ▸ h0.2.2.2.2.1; have h2 := hAng ▸ h0.2.2.2.2.2.1
        have hIn0 := (((h2c1b_mod0 hO2).2.1 R0.P.i u.1 u.2).mp hU).2
        have hInv := h2c1b_p1p1_inv h1 h2
        have hInV1 : (![(p1p1Coord (O2.modPatch R0.P.i) (O2.modPatch R.P.i) u.1).1, (p1p1Coord (O2.modPatch R0.P.i) (O2.modPatch R.P.i) u.1).2] : H3ModQ) ∈ Vs := by
          have hE := h0.2.2.2.2.2.2; rw [hAng] at hE; exact hE
        have hIn1 : AtlasInChart O2.OY (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 u.1) R.P.i := by
          have hD : (p1p1Coord (O2.modPatch R0.P.i) (O2.modPatch R.P.i) u.1, u.2) ∈ O2_pb.modDom 0 R.P.i :=
            Ls.2.2.2.2.2.1 ⟨hInV1, hu.2⟩
          simp only [O2_pb, h4ReindexPointV1, Function.comp, hf0] at hD
          exact (h2c1b_same_trans hA2 (h2c1b_Q_patch hO2 h1 h2) (h2c1b_in_coord (((h2c1b_mod0 hO2).2.1 R.P.i _ u.2).mp hD).2)).1
        exact ⟨hU, h1, h2, hIn0, hIn1, (hSky2.2.1 _ _ _ u.2 hu.2).2.1 R0.P.i R.P.i hIn0 hIn1,
          ((h2c1b_mod0 hO2).2.1 R.P.i _ u.2).mpr ⟨hu.2, (h2c1b_same_trans hA2 (h2c1b_same_symm hA2 (h2c1b_Q_patch hO2 h1 h2)) (h2c1b_in_coord hIn1)).1⟩⟩
      · have hU : u ∈ O2.modDom 0 R.P.i := by have h := Ls.2.2.2.2.2.1 ⟨hVs1Sub hu.1, hu.2⟩; simpa [O2_pb, h4ReindexPointV1, Function.comp, hf0] using h
        have hAng : R.P.angle (R.P.angleInv ![u.1.1, u.1.2]) = ![u.1.1, u.1.2] := (R.P.spec.2.2.2.2.2.2.2.2.1 _ hu.1.1).2
        have hu' := hr' (hr'' hu.1.2).1; have h1 := hAng ▸ hu'.2.2.2.2.1; have h2 := hAng ▸ hu'.2.2.2.2.2.1
        have hIn1 := (((h2c1b_mod0 hO2).2.1 R.P.i u.1 u.2).mp hU).2
        have hInV0 : (![(p1p1Coord (O2.modPatch R.P.i) (O2.modPatch R0.P.i) u.1).1, (p1p1Coord (O2.modPatch R.P.i) (O2.modPatch R0.P.i) u.1).2] : H3ModQ) ∈ Vs0 := by
          have hE := hu'.2.2.2.2.2.2; rw [hAng] at hE; exact hE
        have hIn0 : AtlasInChart O2.OY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 u.1) R0.P.i := by
          have hD0 : (p1p1Coord (O2.modPatch R.P.i) (O2.modPatch R0.P.i) u.1, u.2) ∈ O2.modDom 0 R0.P.i :=
            hLs0b.2.2.2.2.2.1 ⟨hVs0Sub hInV0, hu.2⟩
          exact (h2c1b_same_trans hA2 (h2c1b_Q_patch hO2 h1 h2) (h2c1b_in_coord (((h2c1b_mod0 hO2).2.1 R0.P.i _ u.2).mp hD0).2)).1
        exact ⟨hU, h1, h2, hIn1, hIn0, (hSky2.2.1 _ _ _ u.2 hu.2).2.1 R.P.i R0.P.i hIn1 hIn0,
          ((h2c1b_mod0 hO2).2.1 R0.P.i _ u.2).mpr ⟨hu.2, (h2c1b_same_trans hA2 (h2c1b_same_symm hA2 (h2c1b_Q_patch hO2 h1 h2)) (h2c1b_in_coord hIn0)).1⟩⟩
      · have hAng : R.P.angle (R.P.angleInv ![u.1.1, u.1.2]) = ![u.1.1, u.1.2] := (R.P.spec.2.2.2.2.2.2.2.2.1 _ hu.1.1).2
        have hM := hAngMatch _ hu.1.2; rw [hAng] at hM
        have hu' := hr' (hr'' hu.1.2).1
        have hInvT := h2c1b_p1p1_inv (z := (R.P.angleInv ![u.1.1, u.1.2] 0, R.P.angleInv ![u.1.1, u.1.2] 1)) hu'.2.1 hu'.2.2.1
        let t0 : H3ModQ := ![(p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) (R.P.angleInv ![u.1.1, u.1.2] 0, R.P.angleInv ![u.1.1, u.1.2] 1)).1,
          (p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) (R.P.angleInv ![u.1.1, u.1.2] 0, R.P.angleInv ![u.1.1, u.1.2] 1)).2]
        have ht0In : t0 ∈ Vt0' := ⟨hu'.2.2.2.1, hInvT.2.1, hInvT.2.2, by
          have hEq : ![R.P.angleInv ![u.1.1, u.1.2] 0, R.P.angleInv ![u.1.1, u.1.2] 1] = R.P.angleInv ![u.1.1, u.1.2] := by funext k; fin_cases k <;> rfl
          simpa [t0, hInvT.1, hEq] using hu.1.2⟩
        have hEqS : (![(p1p1Coord (O2.modPatch R.P.i) (O2.modPatch R0.P.i) u.1).1, (p1p1Coord (O2.modPatch R.P.i) (O2.modPatch R0.P.i) u.1).2] : H3ModQ) = R0.P.angle t0 := by
          dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hM
          funext k; fin_cases k <;> simp [t0, hM]
        refine ⟨by rw [hEqS]; exact ⟨(R0.P.spec.2.2.2.2.2.2.2.1 t0 (R0.in_parent (hVt0bSub (hVt0Sub ht0In.1)))).1,
          by show R0.P.angleInv (R0.P.angle t0) ∈ Vt0'; rw [(R0.P.spec.2.2.2.2.2.2.2.1 t0 (R0.in_parent (hVt0bSub (hVt0Sub ht0In.1)))).2.1]; exact ht0In⟩, hu.2⟩
    have hOvSInv : OpModOvPair O2 0 R0.P.i R.P.i (h1SymbolCone Vs1) (h1SymbolCone Vs0') :=
      ⟨hOvS.2.2.2.1, hOvS.2.2.2.2.1, hOvS.2.2.2.2.2.1, hOvS.1, hOvS.2.1, hOvS.2.2.1, fun u hu => by
        have hAng : R0.P.angle (R0.P.angleInv ![u.1.1, u.1.2]) = ![u.1.1, u.1.2] := (R0.P.spec.2.2.2.2.2.2.2.2.1 _ hu.1.1).2
        let t1 : H3ModQ := ![(p1p1Coord (O3.modPatch R0.P.j) (O3.modPatch R.P.j) (R0.P.angleInv ![u.1.1, u.1.2] 0, R0.P.angleInv ![u.1.1, u.1.2] 1)).1,
          (p1p1Coord (O3.modPatch R0.P.j) (O3.modPatch R.P.j) (R0.P.angleInv ![u.1.1, u.1.2] 0, R0.P.angleInv ![u.1.1, u.1.2] 1)).2]
        have ht1In : t1 ∈ Vt1 := hu.1.2.2.2.2
        have hInvT := h2c1b_p1p1_inv (z := (R0.P.angleInv ![u.1.1, u.1.2] 0, R0.P.angleInv ![u.1.1, u.1.2] 1)) hu.1.2.2.1 hu.1.2.2.2.1
        have hM := hAngMatch t1 ht1In
        have hT0eq : (![(p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) (t1 0, t1 1)).1, (p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) (t1 0, t1 1)).2] : H3ModQ) =
            R0.P.angleInv ![u.1.1, u.1.2] := by funext k; fin_cases k <;> simp [t1, hInvT.1]
        rw [hT0eq, hAng] at hM
        have hu1' := hr' (hr'' ht1In).1
        have hInvS := h2c1b_p1p1_inv (z := (R.P.angle t1 0, R.P.angle t1 1)) hu1'.2.2.2.2.1 hu1'.2.2.2.2.2.1
        have hS1eq : (![(p1p1Coord (O2.modPatch R0.P.i) (O2.modPatch R.P.i) u.1).1, (p1p1Coord (O2.modPatch R0.P.i) (O2.modPatch R.P.i) u.1).2] : H3ModQ) = R.P.angle t1 := by
          have h1 : p1p1Coord (O2.modPatch R0.P.i) (O2.modPatch R.P.i) u.1 = (R.P.angle t1 0, R.P.angle t1 1) := by
            have h0 : u.1 = p1p1Coord (O2.modPatch R.P.i) (O2.modPatch R0.P.i) (R.P.angle t1 0, R.P.angle t1 1) := hM.symm
            rw [h0, hInvS.1]
          funext k; fin_cases k <;> simp [h1]
        exact ⟨by rw [hS1eq]; exact ⟨(R.P.spec.2.2.2.2.2.2.2.1 t1 (R.in_parent (hVt (hVt1Sub ht1In)))).1,
          by show R.P.angleInv (R.P.angle t1) ∈ Vt1; rw [(R.P.spec.2.2.2.2.2.2.2.1 t1 (R.in_parent (hVt (hVt1Sub ht1In)))).2.1]; exact ht1In⟩, hu.2⟩⟩
    have hOvT : OpModOvPair O3 0 R.P.j R0.P.j (h1SymbolCone Vt0') (h1SymbolCone Vt1) := by
      refine ⟨h2c1b_cone_open hVt0'O, fun u hu => ⟨hu.2, fun c hc => ⟨hu.1, mul_ne_zero hc hu.2⟩⟩, fun u hu => ?_,
        h2c1b_cone_open Metric.isOpen_ball, fun u hu => ⟨hu.2, fun c hc => ⟨hu.1, mul_ne_zero hc hu.2⟩⟩, fun u hu => ?_, fun u hu => ?_⟩
      · have hU : u ∈ O3.modDom 0 R0.P.j :=
          Eq.mp (congrArg (fun y => u ∈ O3.modDom y R0.P.j) hc20) (hLt0b.2.2.2.2.2.1 ⟨hVt0Sub hu.1.1, hu.2⟩)
        have hIn0 := (((h2c1b_mod0 hO3).2.1 R0.P.j u.1 u.2).mp hU).2
        have hD1 : (p1p1Coord (O3.modPatch R0.P.j) (O3.modPatch R.P.j) u.1, u.2) ∈ O3.modDom 0 R.P.j :=
          Eq.mp (congrArg (fun y => (p1p1Coord (O3.modPatch R0.P.j) (O3.modPatch R.P.j) u.1, u.2) ∈ O3.modDom y R.P.j) h2pb0)
            (Lt.2.2.2.2.2.1 ⟨hVt1Sub hu.1.2.2.2, hu.2⟩)
        have hIn1 := (h2c1b_same_trans hA3 (h2c1b_Q_patch hO3 hu.1.2.1 hu.1.2.2.1) (h2c1b_in_coord (((h2c1b_mod0 hO3).2.1 R.P.j _ u.2).mp hD1).2)).1
        exact ⟨hU, hu.1.2.1, hu.1.2.2.1, hIn0, hIn1, (hSky3.2.1 _ _ _ u.2 hu.2).2.1 R0.P.j R.P.j hIn0 hIn1, hD1⟩
      · have hU : u ∈ O3.modDom 0 R.P.j :=
          Eq.mp (congrArg (fun y => u ∈ O3.modDom y R.P.j) h2pb0) (Lt.2.2.2.2.2.1 ⟨hVt1Sub hu.1, hu.2⟩)
        have hu' := hr' (hr'' hu.1).1; have hIn1 := (((h2c1b_mod0 hO3).2.1 R.P.j u.1 u.2).mp hU).2
        have hD0 : (p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) u.1, u.2) ∈ O3.modDom 0 R0.P.j :=
          Eq.mp (congrArg (fun y => (p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) u.1, u.2) ∈ O3.modDom y R0.P.j) hc20)
            (hLt0b.2.2.2.2.2.1 ⟨hVt0Sub hu'.2.2.2.1, hu.2⟩)
        have hIn0 := (h2c1b_same_trans hA3 (h2c1b_Q_patch hO3 hu'.2.1 hu'.2.2.1) (h2c1b_in_coord (((h2c1b_mod0 hO3).2.1 R0.P.j _ u.2).mp hD0).2)).1
        exact ⟨hU, hu'.2.1, hu'.2.2.1, hIn1, hIn0, (hSky3.2.1 _ _ _ u.2 hu.2).2.1 R.P.j R0.P.j hIn1 hIn0, hD0⟩
      · have hu' := hr' (hr'' hu.1).1; have hInv := h2c1b_p1p1_inv hu'.2.1 hu'.2.2.1
        exact ⟨⟨hu'.2.2.2.1, hInv.2.1, hInv.2.2, by simpa [hInv.1] using hu.1⟩, hu.2⟩
    -- Build v0 = invS v' on h1SymbolCone Vs0' and apply c2 Clause (5) + angular reads!
    rcases (h2c1b_mod0 hO2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R.P.i R0.P.i with ⟨invS, hInvS⟩
    have hv1 : opModIsAnalytic 0 (h1SymbolCone Vs1) v.val :=
      h2c1b_modAn_mono v.property (h2c1b_cone_open hVs1O) (fun u hu => ⟨hu.2, fun c hc => ⟨hu.1, mul_ne_zero hc hu.2⟩⟩) (fun u hu => ⟨hVs1Sub hu.1, hu.2⟩)
    have hInvProp := hInvS (h1SymbolCone Vs0') (h1SymbolCone Vs1) hOvS hOvSInv
    let v0 : OpModSec := invS v.val
    have hv0 : opModIsAnalytic 0 (h1SymbolCone Vs0') v0 := hInvProp.2.2.2.1 0 v.val hv1
    have hTauV0 : opModEqOn (h1SymbolCone Vs1) (O2.tauMod 0 R.P.i R0.P.i v0) v.val := hInvProp.2.2.2.2.2 0 v.val hv1
    have hPair1 : OpCompModPair O2 O3 c2.affHom R.P.i R.P.j (h1SymbolCone Vs1) (h1SymbolCone Vt1) :=
      (hPairEq R.P.i R.P.j _ _).mp ⟨h2c1b_cone_open hVs1O, fun u hu => ⟨hu.2, fun c hc => ⟨hu.1, mul_ne_zero hc hu.2⟩⟩,
        fun u hu => hPair.2.2.1 ⟨hVs1Sub hu.1, hu.2⟩,
        h2c1b_cone_open Metric.isOpen_ball, fun u hu => ⟨hu.2, fun c hc => ⟨hu.1, mul_ne_zero hc hu.2⟩⟩,
        fun u hu => hPair.2.2.2.2.2.1 ⟨hVt1Sub hu.1, hu.2⟩, fun u hu => by
          have hAng := R.P.spec.2.2.2.2.2.2.2.1 ![u.1.1, u.1.2] (R.in_parent (hVt (hVt1Sub hu.1)))
          have hEq : ![R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1] = R.P.angle ![u.1.1, u.1.2] := by funext k; fin_cases k <;> rfl
          exact ⟨(R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1),
            ⟨⟨by change ![R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1] ∈ R.P.source; rw [hEq]; exact hAng.1,
              Set.mem_preimage.mpr (by change R.P.angleInv ![R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1] ∈ Vt1; rw [hEq, hAng.2.1]; exact hu.1)⟩, hu.2⟩, hAng.2.2⟩⟩
    have hC5 := hR2.2.2.2.2.2.2.2.2.1 R.P.i R0.P.i R.P.j R0.P.j (h1SymbolCone Vs0') (h1SymbolCone Vt1)
      ⟨hOvS.1, hOvS.2.1⟩ (fun u hu => ⟨R0.P.spec.2.2.2.1 ⟨hu.1.1, hu.2⟩, hOvS.2.2.1 hu⟩)
      ⟨hOvT.2.2.2.1, hOvT.2.2.2.2.1⟩ (fun u hu => by
        have hD1 := hPair1.2.2.2.2.2.1 hu
        have hD2 : (p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) u.1, u.2) ∈ opCompModDtgtV2 O2 O3 c2.affHom R0.P.i R0.P.j :=
          R0.P.spec.2.2.2.2.1 ⟨R0.in_parent (hVt0bSub (hVt0Sub (hOvT.2.2.2.2.2.2 u hu).1.1)), hu.2⟩
        have hu' := hr' (hr'' hu.1).1
        have hDovC : f1ContactToPhase (atlasCoord O3.phiY (O3.Q (c2.affHom.base 0) (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 u.1) R.P.j) u.2 ∈
            opCompDov O2 O3 c2.affHom R.P.i R0.P.i R.P.j R0.P.j := by
          refine Eq.mpr (congrArg (fun y => f1ContactToPhase (atlasCoord O3.phiY (O3.Q y (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 u.1) R.P.j) u.2 ∈ opCompDov O2 O3 c2.affHom R.P.i R0.P.i R.P.j R0.P.j) hc20) ?_
          have h1 := (hr'' hu.1).2.1
          have hScale : f1ContactToPhase (atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 u.1) R.P.j) u.2 =
              ((f1ContactToPhase (atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 u.1) R.P.j) 1).1,
               u.2 • (f1ContactToPhase (atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 u.1) R.P.j) 1).2) := by
            ext k <;> (fin_cases k <;> simp [f1ContactToPhase])
          rw [hScale]; exact (hR2.2.2.2.2.2.1 R.P.i R0.P.i R.P.j R0.P.j).1.2.2.1 _ h1 u.2 hu.2
        exact ⟨⟨hD1.1, hu'.2.1, hu'.2.2.1, Eq.mpr (congrArg (fun y => AtlasInChart O3.OY (O3.Q y (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 u.1) R0.P.j) hc20) (hOvT.2.2.2.2.2.1 hu).2.2.2.2.1, hD2.1, hDovC⟩, hD1, hD2⟩)
      (fun u hu q1 hM1 => by
        have hAng := R.P.spec.2.2.2.2.2.2.2.1 ![u.1.1, u.1.2] (R.in_parent (hVt (hVt1Sub hu.1)))
        have hM2 : AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f
            (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1))
            (O3.Q (c2.affHom.base 0) (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 u.1) := by
          simpa [O2_pb, c2_pb, h4ReindexPointV1, Function.comp, hf0, h2pb0, hc20] using hAng.2.2
        rcases hAff2.2.2.2.2.2.2.2.1 _ _ hM1 with ⟨p1, hp1S, hp1V, hp1F⟩
        rcases hAff2.2.2.2.2.2.2.2.1 _ _ hM2 with ⟨p2, hp2S, hp2V, hp2F⟩
        have hS := hAff2.2.2.2.2.2.2.1.1 p1 p2 hp1V hp2V (h2c1b_same_trans hA3 (h2c1b_same_symm hA3 hp1S) hp2S)
        have hP := (h2c1b_cal hO2).1.2.2.2.self_of_nhds.2.1.1 _ _ _ _ _ _ (h2c1b_same_trans hA2 (h2c1b_same_symm hA2 hp1F) (h2c1b_same_trans hA2 hS hp2F))
        have hqEq : q1 = (R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1) := by
          rcases hP.1 with ⟨_, h1⟩ | ⟨hne, _⟩; rcases hP.2 with ⟨_, h2⟩ | ⟨hne, _⟩; exact Prod.ext h1 h2; exact (hne rfl).elim; exact (hne rfl).elim
        have hE : ![R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1] = R.P.angle ![u.1.1, u.1.2] := by funext k; fin_cases k <;> rfl
        rw [hqEq]; exact hOvS.2.2.2.2.2.2 ((R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1), u.2)
          ⟨⟨by change ![R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1] ∈ R.P.source; rw [hE]; exact hAng.1,
            Set.mem_preimage.mpr (by change R.P.angleInv ![R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1] ∈ Vt1; rw [hE, hAng.2.1]; exact hu.1)⟩, hu.2⟩) 0 v0 hv0
    have hTauEqF := ((hR2.2.2.2.2.2.2.2.1 R.P.i R.P.j).1 _ _ hPair1).1 0 _ _
      ((h2c1b_mod0 hO2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R.P.i R0.P.i _ _ hOvS |>.2.2.2 0 v0 hv0) hv1 hTauV0
    have hEqF : opModEqOn (h1SymbolCone Vt1) (c2.FMod R.P.i R.P.j v.val)
        (O3.modAct 0 R.P.j (c2.TOp R.P.i R0.P.i R.P.j R0.P.j) (O3.tauMod 0 R.P.j R0.P.j (c2.FMod R0.P.i R0.P.j v0))) := fun d u hu =>
      Eq.mp (congrArg (fun y => c2.FMod R.P.i R.P.j v.val d u.1 u.2 = O3.modAct y R.P.j (c2.TOp R.P.i R0.P.i R.P.j R0.P.j) (O3.tauMod y R.P.j R0.P.j (c2.FMod R0.P.i R0.P.j v0)) d u.1 u.2) hc20) ((hTauEqF d u hu).symm.trans (hC5 d u hu))
    -- Evaluate angular reads using hSlitM R0 hR0, C2.angular, C3.angular, and h2c1b_germ_unit_act!
    have hps1 : ps ∈ h1SymbolCone Vs1 := ⟨⟨(hVs hs.1).1, by
      have hEq : ![ps.1.1, ps.1.2] = R.P.angle q := by funext k; rw [hps]; fin_cases k <;> rfl
      change R.P.angleInv ![ps.1.1, ps.1.2] ∈ Vt1; rw [hEq, hAngQ.2.1]; exact Metric.mem_ball_self hr''pos⟩, hs.2⟩
    have hpt1 : pt ∈ h1SymbolCone Vt1 := ⟨by
      have hEq : ![pt.1.1, pt.1.2] = q := by funext k; rw [hpt]; fin_cases k <;> rfl
      change ![pt.1.1, pt.1.2] ∈ Vt1; rw [hEq]; exact Metric.mem_ball_self hr''pos, ht.2⟩
    let ps0 : (ℂ × ℂ) × ℂ := ((R0.P.angle wQ 0, R0.P.angle wQ 1), ps.2)
    let pt0 : (ℂ × ℂ) × ℂ := (w, pt.2)
    have hps0 : ps0 ∈ h1SymbolCone Vs0' := by
      have hEq : p1p1Coord (O2.modPatch R.P.i) (O2.modPatch R0.P.i) ps.1 = ps0.1 := by rw [hps]; exact hPA.2.2
      simpa [ps0, hEq] using hOvS.2.2.2.2.2.2 ps hps1
    have hpt0 : pt0 ∈ h1SymbolCone Vt0' := by
      have hEq : p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) pt.1 = pt0.1 := by rw [hpt]; exact hPW.2.2
      simpa [pt0, hEq] using hOvT.2.2.2.2.2.2 pt hpt1
    let Ut1 := Ut ∩ opCompDov O2 O3 c2.affHom R.P.i R0.P.i R.P.j R0.P.j
    have hLs1 : OpModDomLiftsInto O2 0 R.P.i Us (h1SymbolCone Vs1) :=
      ⟨Ls.1, Ls.2.1, Ls.2.2.1, hOvS.2.2.2.1, hOvS.2.2.2.2.1,
       fun u hu => by have h := Ls.2.2.2.2.2.1 ⟨hVs1Sub hu.1, hu.2⟩; simpa [O2_pb, h4ReindexPointV1, Function.comp, hf0] using h,
       fun u hu => by have h := Ls.2.2.2.2.2.2 u ⟨hVs1Sub hu.1, hu.2⟩; simpa [O2_pb, h4ReindexPointV1, Function.comp, hf0] using h⟩
    have hLt1 : OpModDomLiftsInto O3 0 R.P.j Ut1 (h1SymbolCone Vt1) :=
      ⟨Lt.1.inter hDovO, fun z hz s hs => ⟨Lt.2.1 z hz.1 s hs, (hR2.2.2.2.2.2.1 R.P.i R0.P.i R.P.j R0.P.j).1.2.2.1 z hz.2 s hs⟩,
       inter_subset_left.trans Lt.2.2.1, hOvT.2.2.2.1, hOvT.2.2.2.2.1,
       fun u hu => Eq.mp (congrArg (fun y => u ∈ O3.modDom y R.P.j) h2pb0) (Lt.2.2.2.2.2.1 ⟨hVt1Sub hu.1, hu.2⟩),
       fun u hu => by
         have h := Eq.mp (congrArg (fun y => AtlasInChart O3.OY (O3.Q y (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 u.1) R.P.j ∧
           f1ContactToPhase (atlasCoord O3.phiY (O3.Q y (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 u.1) R.P.j) u.2 ∈ Ut) h2pb0)
           (Lt.2.2.2.2.2.2 u ⟨hVt1Sub hu.1, hu.2⟩)
         refine ⟨h.1, h.2, ?_⟩
         have h1 := (hr'' hu.1).2.1
         have hScale : f1ContactToPhase (atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 u.1) R.P.j) u.2 =
             ((f1ContactToPhase (atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 u.1) R.P.j) 1).1,
              u.2 • (f1ContactToPhase (atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 u.1) R.P.j) 1).2) := by
           ext k <;> (fin_cases k <;> simp [f1ContactToPhase])
         rw [hScale]; exact (hR2.2.2.2.2.2.1 R.P.i R0.P.i R.P.j R0.P.j).1.2.2.1 _ h1 u.2 hu.2⟩
    have hLs0 : OpModDomLiftsInto O2 0 R0.P.i Us0 (h1SymbolCone Vs0') :=
      ⟨hLs0b.1, hLs0b.2.1, hLs0b.2.2.1, hOvS.1, hOvS.2.1,
       fun u hu => hLs0b.2.2.2.2.2.1 ⟨hVs0Sub (hVs0'Sub hu.1), hu.2⟩,
       fun u hu => hLs0b.2.2.2.2.2.2 u ⟨hVs0Sub (hVs0'Sub hu.1), hu.2⟩⟩
    have hLt0 : OpModDomLiftsInto O3 0 R0.P.j Ut0 (h1SymbolCone Vt0') :=
      ⟨hLt0b.1, hLt0b.2.1, hLt0b.2.2.1, hOvT.1, hOvT.2.1,
       fun u hu => Eq.mp (congrArg (fun y => u ∈ O3.modDom y R0.P.j) hc20) (hLt0b.2.2.2.2.2.1 ⟨hVt0Sub hu.1.1, hu.2⟩),
       fun u hu => Eq.mp (congrArg (fun y => AtlasInChart O3.OY (O3.Q y (O3.modPatch R0.P.j).1 (O3.modPatch R0.P.j).2 u.1) R0.P.j ∧
         f1ContactToPhase (atlasCoord O3.phiY (O3.Q y (O3.modPatch R0.P.j).1 (O3.modPatch R0.P.j).2 u.1) R0.P.j) u.2 ∈ Ut0) hc20)
         (hLt0b.2.2.2.2.2.2 u ⟨hVt0Sub hu.1.1, hu.2⟩)⟩
    rcases h2c1b_slit_mark_exists ps0.1 hs.2 with ⟨Is0, zs0, hzs0, hMarkS0⟩
    rcases h2c1b_slit_mark_exists pt0.1 ht.2 with ⟨It0, zt0, hzt0, hMarkT0⟩
    have hR0ev := (hSlitM R0 hR0).2 wQ hwWin Vs0' Vt0' hVs0'O (fun u hu => hVs0bSub (hVs0Sub (hVs0'Sub hu)))
      hVt0'O (fun u hu => hVt0bSub (hVt0Sub hu.1))
      (fun u hu => ⟨(R0.P.spec.2.2.2.2.2.2.2.1 u (R0.in_parent (hVt0bSub (hVt0Sub hu.1)))).1,
        by show R0.P.angleInv (R0.P.angle u) ∈ Vt0'; rw [(R0.P.spec.2.2.2.2.2.2.2.1 u (R0.in_parent (hVt0bSub (hVt0Sub hu.1)))).2.1]; exact hu⟩)
      (fun _ hu => hu.2) Us0 Ut0 hLs0 (Eq.mpr (congrArg (fun y => OpModDomLiftsInto O3 y R0.P.j Ut0 (h1SymbolCone Vt0')) hc20) hLt0) Is0 It0 zs0 zt0 hzs0 hzt0
      (by rw [hMarkS0]) (by rw [hMarkT0]; rfl) (by rw [hMarkS0]; exact hps0) (by rw [hMarkT0]; exact hpt0) ⟨v0, hv0⟩
    rcases hR0ev with ⟨hf0_an, hR0eq, _⟩
    -- Extract pure angular-read identity for R0 by canceling nonzero flat reads!
    have hX_R0 : (0 : MPt) ∈ C3.X R0.t := by have hG : ∀ (y : MPt) (hy : y = 0), y ∈ (hy.symm ▸ C3).X R0.t → (0 : MPt) ∈ C3.X R0.t := (by rintro _ rfl h; exact h); exact hG _ hc20 R0.target_base
    have hV_R0 : (hc20.symm ▸ C3).V R0.t = C3.V R0.t := by have hG : ∀ (y : MPt) (hy : y = 0), (hy.symm ▸ C3).V R0.t = C3.V R0.t := (by rintro _ rfl; rfl); exact hG _ hc20
    have hIdxT0 : C3.index R0.t = R0.P.j := by have hG : ∀ (y : MPt) (hy : y = 0), (hy.symm ▸ C3).index R0.t = C3.index R0.t := (by rintro _ rfl; rfl); rw [← hG _ hc20]; exact R0.target_index
    have hX_R : (0 : MPt) ∈ C3.X R.t := by have hG : ∀ (y : MPt) (hy : y = 0), y ∈ (hy.symm ▸ C3).X R.t → (0 : MPt) ∈ C3.X R.t := (by rintro _ rfl h; exact h); exact hG _ h2pb0 R.target_base
    have hV_R : (h2pb0.symm ▸ C3).V R.t = C3.V R.t := by have hG : ∀ (y : MPt) (hy : y = 0), (hy.symm ▸ C3).V R.t = C3.V R.t := (by rintro _ rfl; rfl); exact hG _ h2pb0
    have hIdxT : C3.index R.t = R.P.j := by have hG : ∀ (y : MPt) (hy : y = 0), (hy.symm ▸ C3).index R.t = C3.index R.t := (by rintro _ rfl; rfl); rw [← hG _ h2pb0]; exact R.target_index
    have hFlatS0_ne : h1ProjectiveFlatReadV1 (C2.flat 0) Is0 zs0 ≠ 0 :=
      div_ne_zero ((C2.flat_iso 0 ⟨R0.s, R0.source_base⟩).2.1 Is0 zs0 hzs0) (by rw [hFl2]; exact (h2c1b_locMod hO2).choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (mem_of_mem_nhds (h2c1b_locMod hO2).choose_spec.1))
    have hFlatT0_ne : h1ProjectiveFlatReadV1 (C3.flat 0) It0 zt0 ≠ 0 :=
      div_ne_zero ((C3.flat_iso 0 ⟨R0.t, hX_R0⟩).2.1 It0 zt0 hzt0) (by rw [hFl3]; exact (h2c1b_locMod hO3).choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (mem_of_mem_nhds (h2c1b_locMod hO3).choose_spec.1))
    have hIdxS : C2.index R.s = R.P.i := by rw [← hC2x_props.1]; exact R.source_index
    have hIdxS0 : C2.index R0.s = R0.P.i := R0.source_index
    have hAngR0 : h1GermAngularReadV1 (C3.line R0.t) 0 hX_R0 pt0 ⟨hV_R0 ▸ R0.in_target (hVt0bSub (hVt0Sub hpt0.1.1)), ht.2⟩
        (hIdxT0.symm ▸ Quot.mk _ ⟨Ut0, h1SymbolCone Vt0', hLt0, hpt0, ⟨c2.FMod R0.P.i R0.P.j v0, hf0_an⟩⟩) =
        ((O3.coneFrame 0 / O2.coneFrame 0) * R0.contactFactor wQ) *
        h1GermAngularReadV1 (C2.line R0.s) 0 R0.source_base ps0 ⟨(hVs0bSub (hVs0Sub (hVs0'Sub hps0.1))).2, hs.2⟩
          (hIdxS0.symm ▸ Quot.mk _ ⟨Us0, h1SymbolCone Vs0', hLs0, hps0, ⟨v0, hv0⟩⟩) := by
      have hCancel : ∀ (A B νs0 νt0 : ℂ), νs0 ≠ 0 → νt0 ≠ 0 → (A * νt0) * νs0 = B * (νs0 * νt0) → A = B := fun A B a b ha hb h =>
        mul_right_cancel₀ (mul_ne_zero ha hb) (by linear_combination h)
      have hSub : ∀ (y : MPt) (hy : y = 0)
          (hb : y ∈ (hy.symm ▸ C3).X R0.t) (hi : (hy.symm ▸ C3).index R0.t = R0.P.j)
          (ht' : h1RootOpMarkV1 It0 zt0 ∈ h1SymbolCone ((hy.symm ▸ C3).V R0.t))
          (h1 : h1GermSlitReadV1 (h4SingleRootSliceLineV1 (hy.symm ▸ C3) hb hi) y (mem_singleton _) ((hy.symm ▸ C3).flat y) It0 zt0 ht'
            (Quot.mk _ ⟨Ut0, h1SymbolCone Vt0', hy.symm ▸ hLt0, by rw [hMarkT0]; exact hpt0, ⟨c2.FMod R0.P.i R0.P.j v0, hf0_an⟩⟩) *
            h1ProjectiveFlatReadV1 (C2.flat 0) Is0 zs0 =
            ((O3.coneFrame y / O2.coneFrame 0) * ((c2.affHom.unit R0.P.i R0.P.j (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 (R0.P.angle wQ 0, R0.P.angle wQ 1)) R0.P.i))⁻¹ * O3.skyFrame y R0.P.j (wQ 0, wQ 1) / O2.skyFrame 0 R0.P.i (R0.P.angle wQ 0, R0.P.angle wQ 1))) *
            h1GermSlitReadV1 (h4SingleRootSliceLineV1 C2 R0.source_base R0.source_index) 0 (mem_singleton _) (C2.flat 0) Is0 zs0
              ⟨(hVs0bSub (hVs0Sub (hVs0'Sub (by rw [hMarkS0]; exact hps0.1)))).2, by rw [hMarkS0]; exact hs.2⟩
              (Quot.mk _ ⟨Us0, h1SymbolCone Vs0', hLs0, by rw [hMarkS0]; exact hps0, ⟨v0, hv0⟩⟩) *
            h1ProjectiveFlatReadV1 ((hy.symm ▸ C3).flat y) It0 zt0),
          h1GermAngularReadV1 (C3.line R0.t) 0 hX_R0 pt0 ⟨hV_R0 ▸ R0.in_target (hVt0bSub (hVt0Sub hpt0.1.1)), ht.2⟩
            (hIdxT0.symm ▸ Quot.mk _ ⟨Ut0, h1SymbolCone Vt0', hLt0, hpt0, ⟨c2.FMod R0.P.i R0.P.j v0, hf0_an⟩⟩) =
          ((O3.coneFrame 0 / O2.coneFrame 0) * ((c2.affHom.unit R0.P.i R0.P.j (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 (R0.P.angle wQ 0, R0.P.angle wQ 1)) R0.P.i))⁻¹ * O3.skyFrame 0 R0.P.j (wQ 0, wQ 1) / O2.skyFrame 0 R0.P.i (R0.P.angle wQ 0, R0.P.angle wQ 1))) *
          h1GermAngularReadV1 (C2.line R0.s) 0 R0.source_base ps0 ⟨(hVs0bSub (hVs0Sub (hVs0'Sub hps0.1))).2, hs.2⟩
            (hIdxS0.symm ▸ Quot.mk _ ⟨Us0, h1SymbolCone Vs0', hLs0, hps0, ⟨v0, hv0⟩⟩) := by
        rintro _ rfl hb hi ht' h1; unfold h1GermSlitReadV1 at h1; dsimp only at h1
        have hT0 := h2c1b_single_read C3 R0.t hb hi ht' ⟨Ut0, h1SymbolCone Vt0', hLt0, by rw [hMarkT0]; exact hpt0, ⟨c2.FMod R0.P.i R0.P.j v0, hf0_an⟩⟩
        have hS0 := h2c1b_single_read C2 R0.s R0.source_base R0.source_index (p := h1RootOpMarkV1 Is0 zs0)
          ⟨(hVs0bSub (hVs0Sub (hVs0'Sub (by rw [hMarkS0]; exact hps0.1)))).2, by rw [hMarkS0]; exact hs.2⟩
          ⟨Us0, h1SymbolCone Vs0', hLs0, by rw [hMarkS0]; exact hps0, ⟨v0, hv0⟩⟩
        have hC : h1GermAngularReadV1 (C3.line R0.t) 0 hb (h1RootOpMarkV1 It0 zt0) ht'
            (hi.symm ▸ Quot.mk _ ⟨Ut0, h1SymbolCone Vt0', hLt0, by rw [hMarkT0]; exact hpt0, ⟨c2.FMod R0.P.i R0.P.j v0, hf0_an⟩⟩) =
          ((O3.coneFrame 0 / O2.coneFrame 0) * ((c2.affHom.unit R0.P.i R0.P.j (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 (R0.P.angle wQ 0, R0.P.angle wQ 1)) R0.P.i))⁻¹ * O3.skyFrame 0 R0.P.j (wQ 0, wQ 1) / O2.skyFrame 0 R0.P.i (R0.P.angle wQ 0, R0.P.angle wQ 1))) *
          h1GermAngularReadV1 (C2.line R0.s) 0 R0.source_base (h1RootOpMarkV1 Is0 zs0)
            ⟨(hVs0bSub (hVs0Sub (hVs0'Sub (by rw [hMarkS0]; exact hps0.1)))).2, by rw [hMarkS0]; exact hs.2⟩
            (R0.source_index.symm ▸ Quot.mk _ ⟨Us0, h1SymbolCone Vs0', hLs0, by rw [hMarkS0]; exact hps0, ⟨v0, hv0⟩⟩) :=
          hCancel _ _ _ _ hFlatS0_ne hFlatT0_ne (by rw [← hT0, ← hS0]; linear_combination h1)
        have hSub2 : ∀ (pT pS : (ℂ × ℂ) × ℂ) (hpT : pT = pt0) (hpS : pS = ps0)
            (hpt' : pT ∈ h1SymbolCone (C3.V R0.t)) (hps' : pS ∈ h1SymbolCone (C2.V R0.s))
            (hpt'' : pT ∈ h1SymbolCone Vt0') (hps'' : pS ∈ h1SymbolCone Vs0'),
            h1GermAngularReadV1 (C3.line R0.t) 0 hb pT hpt' (hi.symm ▸ Quot.mk _ ⟨Ut0, h1SymbolCone Vt0', hLt0, hpt'', ⟨c2.FMod R0.P.i R0.P.j v0, hf0_an⟩⟩) =
            ((O3.coneFrame 0 / O2.coneFrame 0) * ((c2.affHom.unit R0.P.i R0.P.j (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 (R0.P.angle wQ 0, R0.P.angle wQ 1)) R0.P.i))⁻¹ * O3.skyFrame 0 R0.P.j (wQ 0, wQ 1) / O2.skyFrame 0 R0.P.i (R0.P.angle wQ 0, R0.P.angle wQ 1))) *
            h1GermAngularReadV1 (C2.line R0.s) 0 R0.source_base pS hps' (R0.source_index.symm ▸ Quot.mk _ ⟨Us0, h1SymbolCone Vs0', hLs0, hps'', ⟨v0, hv0⟩⟩) →
            h1GermAngularReadV1 (C3.line R0.t) 0 hX_R0 pt0 ⟨hV_R0 ▸ R0.in_target (hVt0bSub (hVt0Sub hpt0.1.1)), ht.2⟩ (hIdxT0.symm ▸ Quot.mk _ ⟨Ut0, h1SymbolCone Vt0', hLt0, hpt0, ⟨c2.FMod R0.P.i R0.P.j v0, hf0_an⟩⟩) =
            ((O3.coneFrame 0 / O2.coneFrame 0) * ((c2.affHom.unit R0.P.i R0.P.j (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 (R0.P.angle wQ 0, R0.P.angle wQ 1)) R0.P.i))⁻¹ * O3.skyFrame 0 R0.P.j (wQ 0, wQ 1) / O2.skyFrame 0 R0.P.i (R0.P.angle wQ 0, R0.P.angle wQ 1))) *
            h1GermAngularReadV1 (C2.line R0.s) 0 R0.source_base ps0 ⟨(hVs0bSub (hVs0Sub (hVs0'Sub hps0.1))).2, hs.2⟩ (hIdxS0.symm ▸ Quot.mk _ ⟨Us0, h1SymbolCone Vs0', hLs0, hps0, ⟨v0, hv0⟩⟩) := by
          rintro _ _ rfl rfl _ _ _ _ h; exact h
        exact hSub2 _ _ hMarkT0 hMarkS0 ht' _ _ _ hC
      simpa [H4RootedPhysicalSliceWindowV1.contactFactor, hc20] using hSub _ hc20 R0.target_base R0.target_index _ hR0eq
    -- Connect R's angular reads to R0's via C2.angular, C3.angular, and h2c1b_germ_unit_act
    have hTgtAnTau : opModIsAnalytic 0 (h1SymbolCone Vt1) (O3.tauMod 0 R.P.j R0.P.j (c2.FMod R0.P.i R0.P.j v0)) :=
      ((h2c1b_mod0 hO3).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R.P.j R0.P.j _ _ hOvT).2.2.2 0 _ hf0_an
    have hTgtAnAct : opModIsAnalytic 0 (h1SymbolCone Vt1) (O3.modAct 0 R.P.j (c2.TOp R.P.i R0.P.i R.P.j R0.P.j) (O3.tauMod 0 R.P.j R0.P.j (c2.FMod R0.P.i R0.P.j v0))) :=
      (h2c1b_mod0 hO3).2.2.2.2.2.1 R.P.j Ut1 (h1SymbolCone Vt1) 0 0 _ _ hLt1
        (let h := (hR2.2.2.2.2.2.1 R.P.i R0.P.i R.P.j R0.P.j).1; ⟨fun d hd z hz => h.1 d hd z hz.2, hLt1.1, hLt1.2.1,
          fun r => ⟨(h.2.2.2.1 r).1.mono inter_subset_right, fun z hz s hs => (h.2.2.2.1 r).2 z hz.2 s hs⟩,
          fun K hK hKsub => h.2.2.2.2 K hK (hKsub.trans inter_subset_right)⟩) hTgtAnTau
    have hTgtGermEq : (Quot.mk (H1RootGermRelV1 (O := O3) (x := 0) (i := R.P.j) (p := pt))
        ⟨Ut1, h1SymbolCone Vt1, hLt1, hpt1, ⟨c2.FMod R.P.i R.P.j v.val, h2c1b_modAn_mono hf hOvT.2.2.2.1 hOvT.2.2.2.2.1 (fun u hu => ⟨hVt1Sub hu.1, hu.2⟩)⟩⟩ : H1RootGermV1 O3 0 R.P.j pt) =
        Quot.mk _ ⟨Ut1, h1SymbolCone Vt1, hLt1, hpt1, ⟨O3.tauMod 0 R.P.j R0.P.j (c2.FMod R0.P.i R0.P.j v0), hTgtAnTau⟩⟩ := by
      have h1 : (Quot.mk (H1RootGermRelV1 (O := O3) (x := 0) (i := R.P.j) (p := pt))
          ⟨Ut1, h1SymbolCone Vt1, hLt1, hpt1, ⟨c2.FMod R.P.i R.P.j v.val, h2c1b_modAn_mono hf hOvT.2.2.2.1 hOvT.2.2.2.2.1 (fun u hu => ⟨hVt1Sub hu.1, hu.2⟩)⟩⟩ : H1RootGermV1 O3 0 R.P.j pt) =
          Quot.mk _ ⟨Ut1, h1SymbolCone Vt1, hLt1, hpt1, ⟨O3.modAct 0 R.P.j (c2.TOp R.P.i R0.P.i R.P.j R0.P.j) (O3.tauMod 0 R.P.j R0.P.j (c2.FMod R0.P.i R0.P.j v0)), hTgtAnAct⟩⟩ :=
        Quot.sound ⟨Ut1, h1SymbolCone Vt1, hLt1, hpt1, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
          ⟨c2.FMod R.P.i R.P.j v.val, _⟩, ⟨_, hTgtAnAct⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, Quot.sound (H1SymbolFiberRel.agree hEqF)⟩
      exact h1.trans (h2c1b_germ_unit_act hLt1 hpt1
        (let h := (hR2.2.2.2.2.2.1 R.P.i R0.P.i R.P.j R0.P.j).1; ⟨fun d hd z hz => h.1 d hd z hz.2, hLt1.1, hLt1.2.1,
          fun r => ⟨(h.2.2.2.1 r).1.mono inter_subset_right, fun z hz s hs => (h.2.2.2.1 r).2 z hz.2 s hs⟩,
          fun K hK hKsub => h.2.2.2.2 K hK (hKsub.trans inter_subset_right)⟩)
        (let h := (hR2.2.2.2.2.2.1 R.P.i R0.P.i R.P.j R0.P.j).2.1; ⟨fun d hd z hz => h.1 d hd z hz.2, fun z hz => h.2 z hz.2⟩)
        ⟨_, hTgtAnTau⟩ hTgtAnAct)
    have hSrcGermEq : (Quot.mk (H1RootGermRelV1 (O := O2) (x := 0) (i := R.P.i) (p := ps))
        ⟨Us, h1SymbolCone Vs1, hLs1, hps1, ⟨v.val, hv1⟩⟩ : H1RootGermV1 O2 0 R.P.i ps) =
        Quot.mk _ ⟨Us, h1SymbolCone Vs1, hLs1, hps1, ⟨O2.tauMod 0 R.P.i R0.P.i v0, ((h2c1b_mod0 hO2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R.P.i R0.P.i _ _ hOvS).2.2.2 0 v0 hv0⟩⟩ :=
      Quot.sound ⟨Us, h1SymbolCone Vs1, hLs1, hps1, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
        ⟨v.val, hv1⟩, ⟨_, _⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, Quot.sound (H1SymbolFiberRel.agree (fun d u hu => (hTauV0 d u hu).symm))⟩
    -- Compute cocycle product: O3.rootTrans * R0.contactFactor * (O2.rootTrans)⁻¹ = R.contactFactor
    have hSkyCoc3 := (h2c1b_mod0 hO3).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R.P.j R0.P.j pt (hOvT.2.2.2.2.2.1 hpt1)
    have hSkyCoc2 := (h2c1b_mod0 hO2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R.P.i R0.P.i ps (hOvS.2.2.2.2.2.1 hps1)
    dsimp only at hSkyCoc3 hSkyCoc2
    have hS2_ne : O2.skyFrame 0 R.P.i ps.1 ≠ 0 := ((h2c1b_mod0 hO2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R.P.i ps (hLs1.2.2.2.2.2.1 hps1)).2
    have hS20_ne : O2.skyFrame 0 R0.P.i ps0.1 ≠ 0 := ((h2c1b_mod0 hO2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R0.P.i ps0 (hLs0.2.2.2.2.2.1 hps0)).2
    have hM1 : AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 ps.1) (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 pt.1) := by
      rw [hps, hpt]; exact Eq.mp (congrArg₂ (fun y1 y2 => AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q y1 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 (R.P.angle q 0, R.P.angle q 1)) (O3.Q y2 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 (q 0, q 1))) hf0 h2pb0) hAngQ.2.2
    have hM2 : AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 ps0.1) (O3.Q 0 (O3.modPatch R0.P.j).1 (O3.modPatch R0.P.j).2 pt0.1) :=
      Eq.mp (congrArg (fun y => AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 ps0.1) (O3.Q y (O3.modPatch R0.P.j).1 (O3.modPatch R0.P.j).2 pt0.1)) hc20) hAngW0.2.2
    have hF1same := let ⟨p0, hp0S, hp0V, hp0F⟩ := hM1
      h2c1b_same_trans hA3 (hAff2.2.2.2.2.2.1.1 _ p0 (hR2.2.2.1 _ _ _ _ (by rw [hps]; exact hInS_R)) hp0V (h2c1b_same_trans hA2 (h2c1b_same_symm hA2 (h2c1b_in_coord (by rw [hps]; exact hInS_R))) hp0S)) (h2c1b_same_trans hA3 hp0F (h2c1b_in_coord (by rw [hpt]; exact hInT_R)))
    have hF2same := let ⟨p0, hp0S, hp0V, hp0F⟩ := hM2
      h2c1b_same_trans hA3 (hAff2.2.2.2.2.2.1.1 _ p0 (hR2.2.2.1 _ _ _ _ hInS_R0) hp0V (h2c1b_same_trans hA2 (h2c1b_same_symm hA2 (h2c1b_in_coord hInS_R0)) hp0S)) (h2c1b_same_trans hA3 hp0F (h2c1b_in_coord hInT_R0))
    have hUnitCoc := (hAff2.2.2.2.2.2.2.2.2.2.2.2.1 R.P.i R0.P.i R.P.j R0.P.j
      (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 ps.1) R.P.i)
      (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 ps0.1) R0.P.i)
      (hR2.2.2.1 _ _ _ _ (by rw [hps]; exact hInS_R)) (hR2.2.2.1 _ _ _ _ hInS_R0)
      (h2c1b_same_trans hA2 (h2c1b_same_symm hA2 (h2c1b_in_coord (by rw [hps]; exact hInS_R))) (h2c1b_same_trans hA2 (by rw [hps]; exact hQ2Same) (h2c1b_in_coord hInS_R0)))
      hF1same.1 hF2same.1).1
    have hFimg : atlasCoord O3.phiY (c2.affHom.f (R.P.i, atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 ps.1) R.P.i)) R.P.j = atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 pt.1) R.P.j := hF1same.2
    dsimp only [opToCalibratedAffine] at hUnitCoc; rw [hFimg] at hUnitCoc
    have hUnit0_ne : c2.affHom.unit R0.P.i R0.P.j (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 ps0.1) R0.P.i) ≠ 0 :=
      (hAff2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (hR2.2.2.1 _ _ _ _ hInS_R0) hF2same.1).1
    have hUnit_ne : c2.affHom.unit R.P.i R.P.j (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 ps.1) R.P.i) ≠ 0 :=
      (hAff2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (hR2.2.2.1 _ _ _ _ (by rw [hps]; exact hInS_R)) hF1same.1).1
    have hCfRel : O3.rootTrans R.P.j R0.P.j 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 pt.1 *
        ((c2.affHom.unit R0.P.i R0.P.j (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 ps0.1) R0.P.i))⁻¹ *
          O3.skyFrame 0 R0.P.j pt0.1 / O2.skyFrame 0 R0.P.i ps0.1) =
        ((c2.affHom.unit R.P.i R.P.j (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 ps.1) R.P.i))⁻¹ *
          O3.skyFrame 0 R.P.j pt.1 / O2.skyFrame 0 R.P.i ps.1) *
        O2.rootTrans R.P.i R0.P.i 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 ps.1 := by
      have hP1 : p1p1Coord (O3.modPatch R.P.j) (O3.modPatch R0.P.j) pt.1 = pt0.1 := by rw [hpt]; exact hPW.2.2
      have hP2 : p1p1Coord (O2.modPatch R.P.i) (O2.modPatch R0.P.i) ps.1 = ps0.1 := by rw [hps]; exact hPA.2.2
      rw [hP1] at hSkyCoc3; rw [hP2] at hSkyCoc2
      field_simp [hUnit0_ne, hUnit_ne, hS2_ne, hS20_ne]
      calc _ = (O3.cY R.P.j R0.P.j (atlasCoord O3.phiY (O3.Q 0 (O3.modPatch R.P.j).1 (O3.modPatch R.P.j).2 pt.1) R.P.j) *
              c2.affHom.unit R.P.i R.P.j (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 ps.1) R.P.i)) *
              O3.skyFrame 0 R.P.j pt.1 * O2.skyFrame 0 R.P.i ps.1 := by rw [← hSkyCoc3]; ring
        _ = (c2.affHom.unit R0.P.i R0.P.j (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 ps0.1) R0.P.i) *
              O2.cY R.P.i R0.P.i (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 ps.1) R.P.i)) *
              O3.skyFrame 0 R.P.j pt.1 * O2.skyFrame 0 R.P.i ps.1 := by rw [hUnitCoc]
        _ = _ := by
              have h := hSkyCoc2
              calc _ = c2.affHom.unit R0.P.i R0.P.j (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 ps0.1) R0.P.i) *
                    O3.skyFrame 0 R.P.j pt.1 * (O2.cY R.P.i R0.P.i (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 ps.1) R.P.i) * O2.skyFrame 0 R.P.i ps.1) := by ring
                _ = _ := by rw [h]; ring
    -- Combine angular reads on C2, C3 (identifying C2_pb with C2 via hf0 and (h2pb0.symm ▸ C3) with C3 via h2pb0)
    have hAngC3 : h1GermAngularReadV1 (C3.line R.t) 0 hX_R pt ⟨hV_R ▸ R.in_target (hVt ht.1), ht.2⟩
        (hIdxT.symm ▸ Quot.mk _ ⟨Ut1, h1SymbolCone Vt1, hLt1, hpt1, ⟨c2.FMod R.P.i R.P.j v.val, h2c1b_modAn_mono hf hOvT.2.2.2.1 hOvT.2.2.2.2.1 (fun u hu => ⟨hVt1Sub hu.1, hu.2⟩)⟩⟩) =
        ((O3.coneFrame 0 / O2.coneFrame 0) * ((c2.affHom.unit R.P.i R.P.j (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 ps.1) R.P.i))⁻¹ *
          O3.skyFrame 0 R.P.j pt.1 / O2.skyFrame 0 R.P.i ps.1)) *
        h1GermAngularReadV1 (C2.line R.s) 0 (by rw [← hC2x_props.2.1]; exact R.source_base)
          ps ⟨by rw [← hC2x_props.2.2.1]; exact (hVs hs.1).2, hs.2⟩
          (hIdxS.symm ▸ Quot.mk _ ⟨Us, h1SymbolCone Vs1, hLs1, hps1, ⟨v.val, hv1⟩⟩) := by
      have hT3 := h2c1b_angular_idx C3 R.t R0.t hX_R hX_R0 hIdxT hIdxT0 Ut1 Ut0 (h1SymbolCone Vt1) (h1SymbolCone Vt0')
        hOvT hLt1 hLt0
        (fun u hu => ⟨hV_R ▸ R.in_target (hVt (hVt1Sub hu.1)), hu.2⟩)
        (fun u hu => ⟨hV_R0 ▸ R0.in_target (hVt0bSub (hVt0Sub hu.1.1)), hu.2⟩)
        pt pt0 (by rw [hpt]; exact hPW.2.2) hpt1 hpt0 ⟨c2.FMod R0.P.i R0.P.j v0, hf0_an⟩ hTgtAnTau
      have hS2 := h2c1b_angular_idx C2 R.s R0.s (by rw [← hC2x_props.2.1]; exact R.source_base) R0.source_base hIdxS hIdxS0
        Us Us0 (h1SymbolCone Vs1) (h1SymbolCone Vs0')
        hOvS hLs1 hLs0
        (fun u hu => ⟨by rw [← hC2x_props.2.2.1]; exact (hVs (hVs1Sub hu.1)).2, hu.2⟩)
        (fun u hu => ⟨(hVs0bSub (hVs0Sub (hVs0'Sub hu.1))).2, hu.2⟩)
        ps ps0 (by rw [hps]; exact hPA.2.2) hps1 hps0 ⟨v0, hv0⟩ (((h2c1b_mod0 hO2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R.P.i R0.P.i _ _ hOvS).2.2.2 0 v0 hv0)
      have hReadT := (h2c1b_ang_eq_of_germ C3 R.t hX_R hIdxT _ hTgtGermEq).trans hT3
      have hReadS := (h2c1b_ang_eq_of_germ C2 R.s (by rw [← hC2x_props.2.1]; exact R.source_base) hIdxS _ hSrcGermEq).trans hS2
      have hCfR0 : R0.contactFactor wQ = (c2.affHom.unit R0.P.i R0.P.j (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 ps0.1) R0.P.i))⁻¹ * O3.skyFrame 0 R0.P.j pt0.1 / O2.skyFrame 0 R0.P.i ps0.1 :=
        congrArg (fun y => (c2.affHom.unit R0.P.i R0.P.j (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R0.P.i).1 (O2.modPatch R0.P.i).2 ps0.1) R0.P.i))⁻¹ * O3.skyFrame y R0.P.j pt0.1 / O2.skyFrame 0 R0.P.i ps0.1) hc20
      rw [hReadT, hAngR0, hReadS, hCfR0]
      have hE := congrArg (fun x => (O3.coneFrame 0 / O2.coneFrame 0) * x * h1GermAngularReadV1 (C2.line R0.s) 0 R0.source_base ps0 ⟨(hVs0bSub (hVs0Sub (hVs0'Sub hps0.1))).2, hs.2⟩ (hIdxS0.symm ▸ Quot.mk _ ⟨Us0, h1SymbolCone Vs0', hLs0, hps0, ⟨v0, hv0⟩⟩)) hCfRel
      linear_combination hE
    -- Finally cast C2_pb -> C2 (via hf0) and (h2pb0.symm ▸ C3) -> C3 (via h2pb0), multiply by νs and νt!
    have hLs_O2 : OpModDomLiftsInto O2 0 R.P.i Us (h1SymbolCone Vs) :=
      ⟨Ls.1, Ls.2.1, Ls.2.2.1, Ls.2.2.2.1, Ls.2.2.2.2.1,
       fun u hu => Eq.mp (congrArg (fun y => u ∈ O2.modDom y R.P.i) hf0) (Ls.2.2.2.2.2.1 hu),
       fun u hu => Eq.mp (congrArg (fun y => AtlasInChart O2.OY (O2.Q y (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 u.1) R.P.i ∧
         f1ContactToPhase (atlasCoord O2.phiY (O2.Q y (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 u.1) R.P.i) u.2 ∈ Us) hf0) (Ls.2.2.2.2.2.2 u hu)⟩
    have hRestrS : (Quot.mk (H1RootGermRelV1 (O := O2) (x := 0) (i := R.P.i) (p := ps))
        ⟨Us, h1SymbolCone Vs, hLs_O2, hs, v⟩ : H1RootGermV1 O2 0 R.P.i ps) =
        Quot.mk _ ⟨Us, h1SymbolCone Vs1, hLs1, hps1, ⟨v.val, hv1⟩⟩ :=
      Quot.sound ⟨Us, h1SymbolCone Vs1, hLs1, hps1, Subset.rfl, Subset.rfl, fun u hu => ⟨hVs1Sub hu.1, hu.2⟩, Subset.rfl,
        ⟨v.val, hv1⟩, ⟨v.val, hv1⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩
    have hRestrT : (Quot.mk (H1RootGermRelV1 (O := O3) (x := 0) (i := R.P.j) (p := pt))
        ⟨Ut, h1SymbolCone Vt, Eq.mp (congrArg (fun y => OpModDomLiftsInto O3 y R.P.j Ut (h1SymbolCone Vt)) h2pb0) Lt, ht, ⟨c2.FMod R.P.i R.P.j v.val, hf⟩⟩ : H1RootGermV1 O3 0 R.P.j pt) =
        Quot.mk _ ⟨Ut1, h1SymbolCone Vt1, hLt1, hpt1, ⟨c2.FMod R.P.i R.P.j v.val, h2c1b_modAn_mono hf hOvT.2.2.2.1 hOvT.2.2.2.2.1 (fun u hu => ⟨hVt1Sub hu.1, hu.2⟩)⟩⟩ :=
      Quot.sound ⟨Ut1, h1SymbolCone Vt1, hLt1, hpt1, inter_subset_left, Subset.rfl, fun u hu => ⟨hVt1Sub hu.1, hu.2⟩, Subset.rfl,
        ⟨c2.FMod R.P.i R.P.j v.val, _⟩, ⟨c2.FMod R.P.i R.P.j v.val, _⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩
    have hSlitEq :
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 (h2pb0.symm ▸ C3) R.target_base R.target_index) (c2_pb.affHom.base 0) (mem_singleton _)
          ((h2pb0.symm ▸ C3).flat (c2_pb.affHom.base 0)) It zt ⟨R.in_target (hVt ht.1), ht.2⟩ (Quot.mk _ ⟨Ut, _, Lt, ht, ⟨c2_pb.FMod R.P.i R.P.j v.val, hf⟩⟩) *
        h1ProjectiveFlatReadV1 (C2_pb.flat 0) Is zs =
        ((O3.coneFrame (c2_pb.affHom.base 0) / O2_pb.coneFrame 0) * R.contactFactor q) *
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 C2_pb R.source_base R.source_index) 0 (mem_singleton _)
          (C2_pb.flat 0) Is zs ⟨(hVs hs.1).2, hs.2⟩ (Quot.mk _ ⟨Us, _, Ls, hs, v⟩) *
        h1ProjectiveFlatReadV1 ((h2pb0.symm ▸ C3).flat (c2_pb.affHom.base 0)) It zt := by
      have hT_eq : h1GermAngularReadV1 (h4SingleRootSliceLineV1 (h2pb0.symm ▸ C3) R.target_base R.target_index) (c2_pb.affHom.base 0) (mem_singleton _) pt
            ⟨R.in_target (hVt ht.1), ht.2⟩ (Quot.mk _ ⟨Ut, _, Lt, ht, ⟨c2_pb.FMod R.P.i R.P.j v.val, hf⟩⟩) =
          h1GermAngularReadV1 (C3.line R.t) 0 hX_R pt ⟨hV_R ▸ R.in_target (hVt ht.1), ht.2⟩
            (hIdxT.symm ▸ Quot.mk _ ⟨Ut1, h1SymbolCone Vt1, hLt1, hpt1, ⟨c2.FMod R.P.i R.P.j v.val, h2c1b_modAn_mono hf hOvT.2.2.2.1 hOvT.2.2.2.2.1 (fun u hu => ⟨hVt1Sub hu.1, hu.2⟩)⟩⟩) := by
        have hG : ∀ (y : MPt) (hy : y = 0) (hb : y ∈ (hy.symm ▸ C3).X R.t) (hi : (hy.symm ▸ C3).index R.t = R.P.j)
            (hLt' : OpModDomLiftsInto O3 y R.P.j Ut (h1SymbolCone Vt)) (hpt' : pt ∈ h1SymbolCone ((hy.symm ▸ C3).V R.t)),
            h1GermAngularReadV1 (h4SingleRootSliceLineV1 (hy.symm ▸ C3) hb hi) y (mem_singleton _) pt hpt' (Quot.mk _ ⟨Ut, _, hLt', ht, ⟨c2.FMod R.P.i R.P.j v.val, hf⟩⟩) =
            h1GermAngularReadV1 (C3.line R.t) 0 hX_R pt ⟨hV_R ▸ R.in_target (hVt ht.1), ht.2⟩
              (hIdxT.symm ▸ Quot.mk _ ⟨Ut1, h1SymbolCone Vt1, hLt1, hpt1, ⟨c2.FMod R.P.i R.P.j v.val, h2c1b_modAn_mono hf hOvT.2.2.2.1 hOvT.2.2.2.2.1 (fun u hu => ⟨hVt1Sub hu.1, hu.2⟩)⟩⟩) := by
          rintro _ rfl hb hi hLt' hpt'; rw [h2c1b_single_read C3 R.t hb hi]; exact h2c1b_ang_eq_of_germ C3 R.t hX_R hIdxT _ hRestrT
        exact hG _ h2pb0 R.target_base R.target_index Lt ⟨R.in_target (hVt ht.1), ht.2⟩
      have hS_eq : h1GermAngularReadV1 (h4SingleRootSliceLineV1 C2_pb R.source_base R.source_index) 0 (mem_singleton _) ps
            ⟨(hVs hs.1).2, hs.2⟩ (Quot.mk _ ⟨Us, _, Ls, hs, v⟩) =
          h1GermAngularReadV1 (C2.line R.s) 0 (by rw [← hC2x_props.2.1]; exact R.source_base)
            ps ⟨by rw [← hC2x_props.2.2.1]; exact (hVs hs.1).2, hs.2⟩
            (hIdxS.symm ▸ Quot.mk _ ⟨Us, h1SymbolCone Vs1, hLs1, hps1, ⟨v.val, hv1⟩⟩) := by
        have hG2 : ∀ (y : MPt) (hy : y = 0)
            (A : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kM) (fun _ : MPt => O2) (fun _ => y)
              (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom y b))
            (hA : HEq A C2) (hb : 0 ∈ A.X R.s) {i : Fin m2} (hi : A.index R.s = i)
            (hLs' : OpModDomLiftsInto O2 y i Us (h1SymbolCone Vs))
            (hps' : ps ∈ h1SymbolCone (A.V R.s)) (hi' : i = R.P.i),
            h1GermAngularReadV1 (A.line R.s) 0 hb ps hps' (hi.symm ▸ Quot.mk _ ⟨Us, _, hLs', hs, v⟩) =
            h1GermAngularReadV1 (C2.line R.s) 0 (by rw [← hC2x_props.2.1]; exact R.source_base)
              ps ⟨by rw [← hC2x_props.2.2.1]; exact (hVs hs.1).2, hs.2⟩
              (hIdxS.symm ▸ Quot.mk _ ⟨Us, h1SymbolCone Vs1, hLs1, hps1, ⟨v.val, hv1⟩⟩) := by
          rintro _ rfl A hA hb _ hi hLs' hps' rfl; cases eq_of_heq hA
          exact h2c1b_ang_eq_of_germ C2 R.s (by rw [← hC2x_props.2.1]; exact R.source_base) hIdxS _ hRestrS
        have hDef : ∀ {i : Fin m2} (hi : C2x.index R.s = i) (hLs' : OpModDomLiftsInto O2_pb 0 i Us (h1SymbolCone Vs)),
            h1GermAngularReadV1 (C2_pb.line R.s) 0 R.source_base ps ⟨(hVs hs.1).2, hs.2⟩ (hi.symm ▸ Quot.mk _ ⟨Us, _, hLs', hs, v⟩) =
            h1GermAngularReadV1 (C2x.line R.s) 0 R.source_base ps ⟨(hVs hs.1).2, hs.2⟩ (hi.symm ▸ Quot.mk _ ⟨Us, _, hLs', hs, v⟩) := by
          rintro _ rfl _; rfl
        exact (h2c1b_single_read C2_pb R.s R.source_base R.source_index ⟨(hVs hs.1).2, hs.2⟩ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩).trans
          ((hDef R.source_index Ls).trans (hG2 (f 0) hf0 C2x hC2eq R.source_base R.source_index Ls ⟨(hVs hs.1).2, hs.2⟩ rfl))
      have hCf_eq : R.contactFactor q = (c2.affHom.unit R.P.i R.P.j (atlasCoord O2.phiY (O2.Q 0 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 ps.1) R.P.i))⁻¹ *
          O3.skyFrame 0 R.P.j pt.1 / O2.skyFrame 0 R.P.i ps.1 := by
        unfold H4RootedPhysicalSliceWindowV1.contactFactor; dsimp only [O2_pb, c2_pb, h2c1b2_c2pb, h4ReindexPointV1, Function.comp]
        rw [← hps, ← hpt]
        exact congrArg₂ (fun y1 y2 => (c2.affHom.unit R.P.i R.P.j (atlasCoord O2.phiY (O2.Q y1 (O2.modPatch R.P.i).1 (O2.modPatch R.P.i).2 ps.1) R.P.i))⁻¹ * O3.skyFrame y2 R.P.j pt.1 / O2.skyFrame y1 R.P.i ps.1) hf0 h2pb0
      have hCone_eq : O3.coneFrame (c2_pb.affHom.base 0) / O2_pb.coneFrame 0 = O3.coneFrame 0 / O2.coneFrame 0 :=
        congrArg₂ (fun y1 y2 => O3.coneFrame y2 / O2.coneFrame y1) hf0 h2pb0
      unfold h1GermSlitReadV1; rw [hT_eq, hS_eq, hCf_eq, hCone_eq, hAngC3]; ring
    refine ⟨hSlitEq, fun hSrc => ?_⟩
    have hFlatS_ne : h1ProjectiveFlatReadV1 (C2_pb.flat 0) Is zs ≠ 0 := by
      change h1ProjectiveFlatReadV1 (C2x.flat 0) Is zs ≠ 0; rw [hC2x_props.2.2.2.2.1]
      exact div_ne_zero ((C2.flat_iso 0 ⟨R.s, by rw [← hC2x_props.2.1]; exact R.source_base⟩).2.1 Is zs hzs)
        (by rw [hFl2]; exact (h2c1b_locMod hO2).choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (mem_of_mem_nhds (h2c1b_locMod hO2).choose_spec.1))
    have hC2 : (h4ReindexPointV1 O2 f).coneFrame 0 ≠ 0 := by change O2.coneFrame (f 0) ≠ 0; rw [hf0]; exact (h2c1b_locMod hO2).choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (mem_of_mem_nhds (h2c1b_locMod hO2).choose_spec.1)
    have hS2' : (h4ReindexPointV1 O2 f).skyFrame 0 R.P.i (h1RootOpMarkV1 Is zs).1 ≠ 0 := by change O2.skyFrame (f 0) R.P.i ps.1 ≠ 0; rw [hf0]; exact hS2_ne
    refine mul_right_cancel₀ hFlatS_ne ?_; rw [hSlitEq, hSrc]; unfold H4RootedPhysicalSliceWindowV1.contactFactor; dsimp only [O2_pb, c2_pb, C2_pb, h2c1b2_c2pb, h2c1b2_C2pb]; rw [← hps, ← hpt]; field_simp [hC2, hS2']

/-- Main theorem: zero-fixing recentering `O2 → h4ReindexPointV1 O2 f` for `c2 : O2 → O3`. -/
theorem S_j_6e_h2c1b2_recenter_c2_at_zero_v1_v1
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1) :
    T_j_6e_h2c1b2_recenter_c2_at_zero_v1 := by
  intro Lam m2 m3 kM kT O2 O3 f hfAn hf0 hfD c2 hc20 hc2s C2 C2x C3 hC2eq hO2 hO3 hO2pb hStd2 hStd3 hFl2 hFl3 hR2
  dsimp only
  let O2_pb := h4ReindexPointV1 O2 f
  let c2_pb := h2c1b2_c2pb f c2
  let C2_pb := h2c1b2_C2pb C2x
  have h2pb0 : c2_pb.affHom.base 0 = 0 := by change c2.affHom.base (f 0) = 0; rw [hf0, hc20]
  have hC2x_props : C2x.index = C2.index ∧ C2x.X = C2.X ∧ C2x.V = C2.V ∧ C2x.standard = C2.standard ∧ C2x.flat = C2.flat ∧
      h4RootSliceStandardAtV1 C2x ∧ C2x.flat (f 0) ((false, false), false) f1CalibratedConePt = O2.coneFrame (f 0) := by
    have hG : ∀ (y : MPt) (hy : y = 0) (A : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kM) (fun _ : MPt => O2) (fun _ => y) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom y b)), HEq A C2 →
        A.index = C2.index ∧ A.X = C2.X ∧ A.V = C2.V ∧ A.standard = C2.standard ∧ A.flat = C2.flat ∧ h4RootSliceStandardAtV1 A ∧ A.flat y ((false, false), false) f1CalibratedConePt = O2.coneFrame y := by
      rintro _ rfl A hA; cases eq_of_heq hA; exact ⟨rfl, rfl, rfl, rfl, rfl, hStd2, hFl2⟩
    exact hG (f 0) hf0 C2x hC2eq
  have hStd2pb : h4RootSliceStandardAtV1 C2_pb := fun a ha W hWO hW => by
    have h0 : 0 ∈ C2.X a := by rwa [← hC2x_props.2.1]
    have h1 := hStd2 a h0 W hWO (by simpa [C2_pb, h2c1b2_C2pb, hC2x_props.2.2.1] using hW)
    simpa [C2_pb, h2c1b2_C2pb, hC2x_props.2.2.2.1] using h1
  have hFl2pb : C2_pb.flat 0 ((false, false), false) f1CalibratedConePt = O2_pb.coneFrame 0 := by
    change C2x.flat 0 ((false, false), false) f1CalibratedConePt = O2.coneFrame (f 0)
    rw [hC2x_props.2.2.2.2.1, hf0]; exact hFl2
  have hAff2 : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O3) c2.affHom :=
    h2c1b_phys_to_aff hc20 (hc2s ▸ hR2.1)
  have hTendF : Tendsto f (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by simpa [hf0] using hfAn.continuousAt.tendsto
  have hAff2pb : IsCalibratedAffineComparison (opToCalibratedAffine O2_pb) (opToCalibratedAffine O3) c2_pb.affHom :=
    ⟨(hf0.symm ▸ hAff2.1).comp hfAn, h2pb0,
     by have hD := (hf0.symm ▸ hAff2.2.2.1).comp 0 hfD; rwa [ContinuousLinearMap.id_comp] at hD,
     ⟨hAff2.2.2.2.1.1, by rintro _ ⟨a, b, z, rfl⟩; exact hAff2.2.2.2.1.2 _ ⟨a, b, z, by change O2.Q (f 0) a b z = O2.Q 0 a b z; rw [hf0]⟩⟩,
     hAff2.2.2.2.2.1, hAff2.2.2.2.2.2.1, hAff2.2.2.2.2.2.2.1, hAff2.2.2.2.2.2.2.2.1, hAff2.2.2.2.2.2.2.2.2.1,
     hAff2.2.2.2.2.2.2.2.2.2.1, hAff2.2.2.2.2.2.2.2.2.2.2.1, hAff2.2.2.2.2.2.2.2.2.2.2.2.1,
     hTendF.eventually hAff2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hPhys2pb : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O2_pb) (opToCalibratedAffine O3) 1 (fun _ => 1) id id c2_pb.affHom c2_pb.spin := by
    change IsCalibratedAffinePhysicalArrow _ _ 1 (fun _ => 1) id id c2_pb.affHom c2.spin; rw [hc2s]; exact h2c1b_aff_to_phys hAff2pb
  have hSrcCov : ∀ a b z i, AtlasInChart O2_pb.OY (O2_pb.Q 0 a b z) i → atlasCoord O2_pb.phiY (O2_pb.Q 0 a b z) i ∈ c2_pb.affHom.Vsrc i := by
    intro a b z i hi; change atlasCoord O2.phiY (O2.Q (f 0) a b z) i ∈ c2.affHom.Vsrc i
    rw [hf0]; exact hR2.2.2.1 a b z i (by change AtlasInChart O2.OY (O2.Q (f 0) a b z) i at hi; rwa [hf0] at hi)
  have hTgtCov : ∀ a b z j, AtlasInChart O3.OY (O3.Q (c2_pb.affHom.base 0) a b z) j →
      atlasCoord O3.phiY (O3.Q (c2_pb.affHom.base 0) a b z) j ∈ c2_pb.affHom.Vtgt j ∧
      ∀ t' : ℂ, t' ≠ 0 → f1ContactToPhase (atlasCoord O3.phiY (O3.Q (c2_pb.affHom.base 0) a b z) j) t' ∈ O3.UOp j := by
    intro a b z j hj; rw [h2pb0]; rw [h2pb0] at hj; have h := hR2.2.2.2.1 a b z j (by rwa [hc20]); rwa [hc20] at h
  have hStd3c : h4RootSliceStandardAtV1 (h2pb0.symm ▸ C3) := by have hG : ∀ (y : MPt) (hy : y = 0), h4RootSliceStandardAtV1 (hy.symm ▸ C3) := (by rintro _ rfl; exact hStd3); exact hG _ h2pb0
  have hFl3c : (h2pb0.symm ▸ C3).flat (c2_pb.affHom.base 0) ((false, false), false) f1CalibratedConePt = O3.coneFrame (c2_pb.affHom.base 0) := by have hG : ∀ (y : MPt) (hy : y = 0), (hy.symm ▸ C3).flat y ((false, false), false) f1CalibratedConePt = O3.coneFrame y := (by rintro _ rfl; exact hFl3); exact hG _ h2pb0
  rcases hGluing O2_pb O3 c2_pb.affHom 1 c2_pb.kOp hO2pb hO3 (h2c1b_aff_to_phys hAff2pb)
    hR2.2.2.2.2.1 hAff2pb.1.continuousAt hAff2pb.2.2.2.2.2.2.2.2.2.2.2.2 (h2c1b_sky0 hO2pb)
    (by rw [h2pb0]; exact h2c1b_sky0 hO3) (h2c1b_id_cover hO2pb hSrcCov)
    (by rw [h2pb0]; exact h2c1b_id_cover hO3 (fun a b z j hj => by have h := (hTgtCov a b z j (by rwa [h2pb0])).1; rwa [h2pb0] at h))
    c2_pb.TOp hR2.2.2.2.2.2.1 C2_pb (h2pb0.symm ▸ C3) hStd2pb hStd3c (fun _ _ _ hq => hq.1.1)
    (fun _ j q hq => (fun (y : MPt) (_ : y = 0) (h : ((q.1, q.2), (1 : ℂ)) ∈ O3.modDom y j) => h) _ h2pb0 hq.1.1) hFl2pb hFl3c
    with ⟨cover_pb, _, _, hCovPb, _⟩
  have hDtgt0 : ∀ i j, opCompDtgt O2_pb O3 c2_pb.affHom i j = opCompDtgt O2 O3 c2.affHom i j := fun _ _ => rfl
  have hDov0 : ∀ i1 i2 j1 j2, opCompDov O2_pb O3 c2_pb.affHom i1 i2 j1 j2 = opCompDov O2 O3 c2.affHom i1 i2 j1 j2 := fun _ _ _ _ => rfl
  have hDsrcEq : ∀ i j, opCompModDsrc O2_pb O3 c2_pb.affHom i j = opCompModDsrc O2 O3 c2.affHom i j := fun i j => by
    ext pt; dsimp only [opCompModDsrc]; rw [hDtgt0]; dsimp only [O2_pb, c2_pb, h2c1b2_c2pb, h4ReindexPointV1, Function.comp]; rw [hf0]
  have hDtgtEq : ∀ i j, opCompModDtgt O2_pb O3 c2_pb.affHom i j = opCompModDtgt O2 O3 c2.affHom i j := fun i j => by
    ext pt; dsimp only [opCompModDtgt]; rw [hDtgt0]; dsimp only [O2_pb, c2_pb, h2c1b2_c2pb, h4ReindexPointV1, Function.comp]; rw [hf0, hc20]
  have hPairEq : ∀ i j Ws Wt, OpCompModPair O2_pb O3 c2_pb.affHom i j Ws Wt ↔ OpCompModPair O2 O3 c2.affHom i j Ws Wt := fun i j Ws Wt => by
    dsimp only [OpCompModPair, opCompModDsrcV2, opCompModDtgtV2]; rw [hDsrcEq, hDtgtEq]
    dsimp only [O2_pb, c2_pb, h2c1b2_c2pb, h4ReindexPointV1, Function.comp]; rw [hf0, hc20]
  have hBiEq : ∀ i j Ws Wt, OpCompModBiPair O2_pb O3 c2_pb.affHom i j Ws Wt ↔ OpCompModBiPair O2 O3 c2.affHom i j Ws Wt := fun i j Ws Wt => by
    dsimp only [OpCompModBiPair]; rw [hPairEq]; dsimp only [O2_pb, c2_pb, h2c1b2_c2pb, h4ReindexPointV1, Function.comp]; rw [hf0, hc20]
  have h45 :
      (∀ i j,
        (∀ Ws Wt, OpCompModPair O2_pb O3 c2_pb.affHom i j Ws Wt →
          (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 → opModEqOn Ws m1 m2 → opModEqOn Wt (c2_pb.FMod i j m1) (c2_pb.FMod i j m2)) ∧
          (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 → opModEqOn Wt (c2_pb.FMod i j (opModAdd m1 m2)) (opModAdd (c2_pb.FMod i j m1) (c2_pb.FMod i j m2))) ∧
          (∀ d (c : ℂ) v, opModIsAnalytic d Ws v → opModEqOn Wt (c2_pb.FMod i j (opModSmul c v)) (opModSmul c (c2_pb.FMod i j v))) ∧
          (∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (c2_pb.FMod i j v))) ∧
        (∃ inv : OpModSec → OpModSec, ∀ Ws Wt, OpCompModBiPair O2_pb O3 c2_pb.affHom i j Ws Wt →
          (∀ d m1 m2, opModIsAnalytic d Wt m1 → opModIsAnalytic d Wt m2 → opModEqOn Wt m1 m2 → opModEqOn Ws (inv m1) (inv m2)) ∧
          (∀ d m1 m2, opModIsAnalytic d Wt m1 → opModIsAnalytic d Wt m2 → opModEqOn Ws (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
          (∀ d (c : ℂ) v, opModIsAnalytic d Wt v → opModEqOn Ws (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
          (∀ d v, opModIsAnalytic d Wt v → opModIsAnalytic d Ws (inv v)) ∧
          (∀ d v, opModIsAnalytic d Ws v → opModEqOn Ws (inv (c2_pb.FMod i j v)) v) ∧
          (∀ d v, opModIsAnalytic d Wt v → opModEqOn Wt (c2_pb.FMod i j (inv v)) v)) ∧
        (∀ Us Ut Ws Wt, OpCompModPair O2_pb O3 c2_pb.affHom i j Ws Wt →
          OpModDomLiftsInto O2_pb 0 i Us Ws → OpModDomLiftsInto O3 (c2_pb.affHom.base 0) j Ut Wt →
          Ut ⊆ opCompDtgt O2_pb O3 c2_pb.affHom i j → MapsTo (opCompPhaseMap O2_pb c2_pb.affHom i j) Ut Us →
          ∀ m d P v, f1ZIsAnalytic m Us P → opModIsAnalytic d Ws v →
            opModEqOn Wt (c2_pb.FMod i j (O2_pb.modAct 0 i P v)) (O3.modAct (c2_pb.affHom.base 0) j (c2_pb.kOp i j P) (c2_pb.FMod i j v)))) ∧
      (∀ i1 i2 j1 j2 W_src W_ov,
        IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
        W_src ⊆ opCompModDsrcV2 O2_pb O3 c2_pb.affHom i2 j2 ∩ opModDomOv O2_pb 0 i2 i1 →
        IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
        W_ov ⊆ opCompModDovV2 O2_pb O3 c2_pb.affHom i1 i2 j1 j2 →
        (∀ pt' ∈ W_ov, ∀ q1 : ℂ × ℂ,
          AtlasMapsTo O2_pb.OY O2_pb.phiY O3.OY O3.phiY c2_pb.affHom.Vsrc c2_pb.affHom.f
            (O2_pb.Q 0 (O2_pb.modPatch i1).1 (O2_pb.modPatch i1).2 q1)
            (O3.Q (c2_pb.affHom.base 0) (O3.modPatch j1).1 (O3.modPatch j1).2 pt'.1) →
          (p1p1Coord (O2_pb.modPatch i1) (O2_pb.modPatch i2) q1, pt'.2) ∈ W_src) →
        ∀ d v, opModIsAnalytic d W_src v →
          opModEqOn W_ov (c2_pb.FMod i1 j1 (O2_pb.tauMod 0 i1 i2 v))
            (O3.modAct (c2_pb.affHom.base 0) j1 (c2_pb.TOp i1 i2 j1 j2) (O3.tauMod (c2_pb.affHom.base 0) j1 j2 (c2_pb.FMod i2 j2 v)))) := by
    refine ⟨fun i j => ⟨fun Ws Wt hP => (hR2.2.2.2.2.2.2.2.1 i j).1 Ws Wt ((hPairEq i j Ws Wt).mp hP),
      let ⟨inv, hInv⟩ := (hR2.2.2.2.2.2.2.2.1 i j).2.1
      ⟨inv, fun Ws Wt hB => hInv Ws Wt ((hBiEq i j Ws Wt).mp hB)⟩,
      fun Us Ut Ws Wt hP hLs hLt hUt hMap m d P v hP' hv => by
        have hLs' : OpModDomLiftsInto O2 0 i Us Ws := by dsimp only [OpModDomLiftsInto, O2_pb, h4ReindexPointV1, Function.comp] at hLs; rwa [hf0] at hLs
        have hLt' : OpModDomLiftsInto O3 (c2.affHom.base 0) j Ut Wt := by rw [hc20]; rwa [h2pb0] at hLt
        have h := (hR2.2.2.2.2.2.2.2.1 i j).2.2 Us Ut Ws Wt ((hPairEq i j Ws Wt).mp hP) hLs' hLt' hUt hMap m d P v hP' hv
        dsimp only [O2_pb, c2_pb, h2c1b2_c2pb, h4ReindexPointV1, Function.comp]; rw [hf0, hc20]; simpa [hc20] using h⟩,
      fun i1 i2 j1 j2 Ws Wo hWs hWsSub hWo hWoSub hMap d v hv => by
        have h1 : Ws ⊆ opCompModDsrcV2 O2 O3 c2.affHom i2 j2 ∩ opModDomOv O2 0 i2 i1 := by
          intro pt hpt; have h := hWsSub hpt
          refine ⟨by have h' := h.1; dsimp only [opCompModDsrcV2] at h' ⊢; rw [hDsrcEq, hDtgtEq] at h'
                     dsimp only [O2_pb, c2_pb, h2c1b2_c2pb, h4ReindexPointV1, Function.comp] at h'; rw [hf0, hc20] at h'; rw [hc20]; exact h',
                  by have h2 := h.2; dsimp only [opModDomOv, O2_pb, h4ReindexPointV1, Function.comp] at h2; rwa [hf0] at h2⟩
        have h2 : Wo ⊆ opCompModDovV2 O2 O3 c2.affHom i1 i2 j1 j2 := by
          intro pt hpt; have h := hWoSub hpt
          dsimp only [opCompModDovV2, opCompModDov, opCompModDtgtV2] at h ⊢
          simp only [hDsrcEq, hDtgtEq, hDov0] at h; dsimp only [O2_pb, c2_pb, h2c1b2_c2pb, h4ReindexPointV1, Function.comp] at h
          rw [hf0, hc20] at h; rw [hc20]; exact h
        have h3 : ∀ pt' ∈ Wo, ∀ q1 : ℂ × ℂ, AtlasMapsTo O2.OY O2.phiY O3.OY O3.phiY c2.affHom.Vsrc c2.affHom.f
            (O2.Q 0 (O2.modPatch i1).1 (O2.modPatch i1).2 q1) (O3.Q (c2.affHom.base 0) (O3.modPatch j1).1 (O3.modPatch j1).2 pt'.1) →
            (p1p1Coord (O2.modPatch i1) (O2.modPatch i2) q1, pt'.2) ∈ Ws := by
          intro pt' hpt' q1 hM; exact hMap pt' hpt' q1 (by dsimp only [O2_pb, c2_pb, h2c1b2_c2pb, h4ReindexPointV1, Function.comp]; rw [hf0, hc20]; simpa [hc20] using hM)
        have h := hR2.2.2.2.2.2.2.2.2.1 i1 i2 j1 j2 Ws Wo hWs h1 hWo h2 h3 d v hv
        dsimp only [O2_pb, c2_pb, h2c1b2_c2pb, h4ReindexPointV1, Function.comp]; rw [hf0, hc20]; simpa [hc20] using h⟩
  rcases hR2.2.2.2.2.2.2.2.2.2.1 with ⟨hF2, hhF2⟩
  rcases hR2.2.2.2.2.2.2.2.2.2.2 with ⟨cover_M, hCovM, hSlitM⟩
  refine ⟨C2_pb, hStd2pb, hFl2pb,
    fun a => ⟨rfl, rfl, iff_of_eq (congrArg (fun y => y ∈ C2x.X a) hf0.symm)⟩,
    fun a => congrArg (C2x.standard a) hf0.symm,
    congrArg C2x.flat hf0.symm,
    fun a q => ⟨congrArg (fun y => (C2x.line a).frame.line (y, q)) hf0.symm, congrArg (fun y => (C2x.line a).frame.relativeSquare (y, q)) hf0.symm⟩,
    fun a => congrArg (C2x.line a).frame.baseFrame hf0.symm,
    hPhys2pb, by rw [h2pb0]; exact h2c1b_mod0 hO3, hSrcCov, hTgtCov,
    hR2.2.2.2.2.1, hR2.2.2.2.2.2.1, hR2.2.2.2.2.2.2.1, h45.1, h45.2,
    ⟨fun x => hF2 (f x), hTendF.eventually hhF2⟩, cover_pb, hCovPb,
    fun R _ => h2c1b2_slit_win hf0 hc20 hC2eq hO2 hO3 hO2pb hFl2 hFl3 hR2 h2pb0 hC2x_props hAff2
      (fun i j Ws Wt hP => ((h45.1 i j).1 Ws Wt hP).2.2.2) hPairEq cover_M hCovM hSlitM R⟩

end ProjectiveTwistorEinsteinGerms.Cards

end

