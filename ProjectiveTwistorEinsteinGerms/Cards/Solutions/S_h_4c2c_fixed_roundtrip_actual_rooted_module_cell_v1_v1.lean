module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_actual_rooted_module_cell_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_nondiagonal_module_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_opposite_rooted_parents_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem h4c2_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change c * h3ModPiece (opModToH3Form d v) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt)
        rw [(hv.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hKc hKW
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
      change ‖c * opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c‖ * M * A ^ r * (r.factorial : ℝ)
      rw [norm_mul]
      calc ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖
          ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg c)
        _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩

private lemma h4c2_opModIsAnalytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (hv2 : opModIsAnalytic d W v2) :
    opModIsAnalytic d W (opModAdd v1 v2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, hv1.1 k hk pt hpt, hv2.1 k hk pt hpt],
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hv1.2.2.2.2.1 r).1 qt hqt).add ((hv2.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change h3ModPiece (opModToH3Form d v1) r (qt.1, s * qt.2) +
          h3ModPiece (opModToH3Form d v2) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (h3ModPiece (opModToH3Form d v1) r qt +
            h3ModPiece (opModToH3Form d v2) r qt)
        rw [(hv1.2.2.2.2.1 r).2 qt hqt s hs, (hv2.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M1, A1, hM1, hA1, hbd1⟩ := hv1.2.2.2.2.2 K hKc hKW
      obtain ⟨M2, A2, hM2, hA2, hbd2⟩ := hv2.2.2.2.2.2 K hKc hKW
      let A := max A1 A2
      refine ⟨M1 + M2, A, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r qt hqt => ?_⟩
      change ‖opModToH3Form d v1 r qt.1 qt.2 + opModToH3Form d v2 r qt.1 qt.2‖ ≤ _
      have h1 : M1 * A1 ^ r * (r.factorial : ℝ) ≤ M1 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA1.le (le_max_left _ _) r) hM1) (Nat.cast_nonneg _)
      have h2 : M2 * A2 ^ r * (r.factorial : ℝ) ≤ M2 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA2.le (le_max_right _ _) r) hM2) (Nat.cast_nonneg _)
      calc ‖opModToH3Form d v1 r qt.1 qt.2 + opModToH3Form d v2 r qt.1 qt.2‖
          ≤ ‖opModToH3Form d v1 r qt.1 qt.2‖ + ‖opModToH3Form d v2 r qt.1 qt.2‖ := norm_add_le _ _
        _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) :=
            add_le_add (hbd1 r qt hqt) (hbd2 r qt hqt)
        _ ≤ M1 * A ^ r * (r.factorial : ℝ) + M2 * A ^ r * (r.factorial : ℝ) := add_le_add h1 h2
        _ = (M1 + M2) * A ^ r * (r.factorial : ℝ) := by ring⟩




/-- At scale one each prescribed angular chart has its own retained slit
representative. The two opposite comparisons use these same representatives. -/

private theorem module_lift_smaller_phase
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U U' : Set F1PhasePt} {V V' : Set H3ModQ}
    (h : OpModDomLiftsInto O x i U (h1SymbolCone V)) (hV : V' ⊆ V)
    (hVo : IsOpen V') (hUo : IsOpen U') (hUc : f1IsConic U') (hU : U' ⊆ U)
    (hLift : ∀ pt ∈ h1SymbolCone V', h1SymbolSkyLift O x i pt ∈ U') :
    OpModDomLiftsInto O x i U' (h1SymbolCone V') := by
  have hsub : h1SymbolCone V' ⊆ h1SymbolCone V := fun _ hp => ⟨hV hp.1,hp.2⟩
  have hW : IsOpen (h1SymbolCone V') :=
    (hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)
  exact ⟨hUo,hUc,hU.trans h.2.2.1,hW,fun p hp => ⟨hp.2, fun c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩,
    hsub.trans h.2.2.2.2.2.1,fun p hp => ⟨(h.2.2.2.2.2.2 p (hsub hp)).1,hLift p hp⟩⟩

private lemma ar_atlasSame_refl {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p : ι × (Fin 5 → ℂ)} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma ar_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma ar_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have hcoc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (by rw [h₁.2]; exact h₂.1)
  exact ⟨hcoc.1, hcoc.2.symm.trans (by rw [h₁.2]; exact h₂.2)⟩

private lemma ar_atlasCoord_overlap {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p : ι × (Fin 5 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have hback : atlasCoord φ p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : φ i p.1 (atlasCoord φ p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord φ p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private lemma ar_atlasInChart_of_same {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} {i : ι}
    (hpq : AtlasSame O φ p q) (hi : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have hs := ar_atlasSame_symm hAt hpq
  have hcoc := hAt.2.2.2.2.2.2.1 q.1 p.1 i q.2 hs.1 (by rw [hs.2]; exact hi)
  exact ⟨hcoc.1, by unfold atlasCoord; rw [← hcoc.2, hs.2]⟩

private theorem same_output_from_atlas_maps {ι κ : Type}
    {U : ι → Set P9Pt} {V : κ → Set P9Pt}
    {O : ι → ι → Set P9Pt} {R : κ → κ → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} {ψ : κ → κ → P9Pt → P9Pt}
    {W : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hS : IsHoloAtlas 5 U O φ) (hT : IsHoloAtlas 5 V R ψ)
    (hF : IsAtlasMapOn O φ R ψ W f)
    {p : ι × P9Pt} {q r : κ × P9Pt}
    (hq : AtlasMapsTo O φ R ψ W f p q) (hr : AtlasMapsTo O φ R ψ W f p r) :
    AtlasSame R ψ q r := by
  obtain ⟨a,ha,haV,haF⟩ := hq
  obtain ⟨b,hb,hbV,hbF⟩ := hr
  exact ar_atlasSame_trans hT (ar_atlasSame_symm hT haF)
    (ar_atlasSame_trans hT (hF.1 a b haV hbV (ar_atlasSame_trans hS (ar_atlasSame_symm hS ha) hb)) hbF)

private lemma phase_one_continuous : Continuous (fun x : P9Pt => f1ContactToPhase x 1) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 4
  · fin_cases i
    · exact continuous_const
    · change Continuous (fun x : P9Pt => (1 : ℂ) * x 2)
      exact continuous_const.mul (continuous_apply 2)
    · change Continuous (fun x : P9Pt => (1 : ℂ) * x 3)
      exact continuous_const.mul (continuous_apply 3)

private lemma phase_of_one_mem {U : Set F1PhasePt} (hU : f1IsConic U)
    (x : P9Pt) {u : ℂ} (hu : u ≠ 0) (hx : f1ContactToPhase x 1 ∈ U) :
    f1ContactToPhase x u ∈ U := by
  have heq : ((f1ContactToPhase x 1).1, u • (f1ContactToPhase x 1).2) =
      f1ContactToPhase x u := by
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul]
  rw [← heq]
  exact hU _ hx u hu

private lemma same_sky_chart_relation {ι : Type} {U : ι → Set P9Pt}
    {A : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U A φ)
    {p : ι × P9Pt} {b i : ι} (hb : AtlasInChart A p b) (hi : AtlasInChart A p i) :
    atlasCoord φ p b ∈ A b i ∧ φ b i (atlasCoord φ p b) = atlasCoord φ p i := by
  have h1 := hAt.2.2.2.2.1 p.1 b hb
  have h2 := hAt.2.2.2.2.2.1 p.1 b p.2 hb
  have hc := hAt.2.2.2.2.2.2.1 b p.1 i (atlasCoord φ p b) h1
    (by dsimp only [atlasCoord]; rw [h2]; exact hi)
  exact ⟨hc.1, by dsimp only [atlasCoord] at hc ⊢; rw [h2] at hc; exact hc.2.symm⟩

private theorem marked_module_phase_window
    {ι : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι)
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (i : ι) (q₀ : H3ModQ) (N : Set H3ModQ) (W : Set F1PhasePt)
    (hNo : IsOpen N) (hN : q₀ ∈ N) (hWo : IsOpen W) (hWc : f1IsConic W) (hWU : W ⊆ O.UOp i)
    (hIn : AtlasInChart O.OY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 (q₀ 0,q₀ 1)) i)
    (hQ : h1SymbolSkyLift O 0 i ((q₀ 0,q₀ 1),(1 : ℂ)) ∈ W) :
    ∃ V : Set H3ModQ, IsOpen V ∧ q₀ ∈ V ∧ V ⊆ N ∧
      OpModDomLiftsInto O 0 i W (h1SymbolCone V) := by
  have hCal : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  obtain ⟨U,hU,hHol⟩ := hCal.1.2.2.1
  obtain ⟨U',hU',_,hMod,_⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let a := (O.modPatch i).1
  let b := (O.modPatch i).2
  let f := fun v : ℂ × ℂ => O.Q 0 a b v
  let g := fun v : H3ModQ => (v 0,v 1)
  have hg : Continuous g := (continuous_apply 0).prodMk (continuous_apply 1)
  obtain ⟨j,hDom,hDiff⟩ := hHol a b (0,g q₀) ⟨mem_of_mem_nhds hU,trivial⟩
  have hP : Continuous (fun v : H3ModQ => ((0 : MPt), g v)) := continuous_const.prodMk hg
  have hNear : ∀ᶠ v in 𝓝 q₀, AtlasInChart O.OY (f (g v)) j :=
    hP.continuousAt.tendsto.eventually hDom
  let r := fun v : H3ModQ => atlasCoord O.phiY (f (g v)) j
  have hRc : ContinuousAt r q₀ := by
    change ContinuousAt ((fun p : MPt × (ℂ × ℂ) => atlasCoord O.phiY (O.Q p.1 a b p.2) j) ∘
      (fun v : H3ModQ => ((0 : MPt), g v))) q₀
    have hF : ContinuousAt (fun p : MPt × (ℂ × ℂ) => atlasCoord O.phiY (O.Q p.1 a b p.2) j)
        (0,g q₀) := hDiff.continuousAt
    have hP' : Filter.Tendsto (fun v : H3ModQ => ((0 : MPt), g v)) (𝓝 q₀) (𝓝 (0,g q₀)) :=
      hP.continuousAt.tendsto
    exact hF.tendsto.comp hP' 
  have hJi : r q₀ ∈ O.OY j i := (same_sky_chart_relation hAt hDom.self_of_nhds hIn).1
  have hStep : ∀ᶠ v in 𝓝 q₀, AtlasInChart O.OY (f (g v)) i ∧
      atlasCoord O.phiY (f (g v)) i = O.phiY j i (r v) := by
    filter_upwards [hNear,hRc.tendsto.eventually ((hAt.2.1 j i).1.mem_nhds hJi)] with v hj hv
    obtain ⟨hIn',hEq⟩ := hAt.2.2.2.2.2.2.1 (f (g v)).1 j i (f (g v)).2 hj hv
    exact ⟨hIn',hEq.symm⟩
  have hTr : ContinuousAt (O.phiY j i) (r q₀) :=
    ((hAt.2.2.2.1 j i).continuousOn.continuousAt ((hAt.2.1 j i).1.mem_nhds hJi))
  have hCont : ContinuousAt (fun v => atlasCoord O.phiY (f (g v)) i) q₀ :=
    (hTr.comp hRc).congr (hStep.mono fun _ hv => hv.2.symm)
  have hPhase : ContinuousAt (fun v => f1ContactToPhase (atlasCoord O.phiY (f (g v)) i) 1) q₀ :=
    phase_one_continuous.continuousAt.comp hCont
  let good := {v | v ∈ N ∧ AtlasInChart O.OY (f (g v)) i ∧
    f1ContactToPhase (atlasCoord O.phiY (f (g v)) i) 1 ∈ W}
  have hG : good ∈ 𝓝 q₀ := by
    filter_upwards [hNo.mem_nhds hN,hStep,hPhase.tendsto.eventually (hWo.mem_nhds hQ)] with v hn hs hw
    exact ⟨hn,hs.1,hw⟩
  obtain ⟨V,hVG,hVo,hV⟩ := mem_nhds_iff.mp hG
  have hWV : IsOpen (h1SymbolCone V) :=
    (hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)
  have hVdom : ∀ p ∈ h1SymbolCone V, AtlasInChart O.OY (f p.1) i := by
    intro p hp
    have hh := hVG hp.1
    exact hh.2.1
  refine ⟨V,hVo,hV,fun v hv => (hVG hv).1,hWo,hWc,hWU,hWV,
    fun p hp => ⟨hp.2,fun c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩,?_,?_⟩
  · intro p hp
    exact ((hMod 0 (mem_of_mem_nhds hU')).2.1 i p.1 p.2).2 ⟨hp.2,hVdom p hp⟩
  · intro p hp
    have hh := hVG hp.1
    exact ⟨hVdom p hp,phase_of_one_mem hWc _ hp.2 hh.2.2⟩

private theorem realized_table_semilinear
    {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {T : ι → ι → κ → κ → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (hTable : h4HasSliceGluedModuleMapsV1 O1 O2 h k T Cs Ct)
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    {Vs Vt : Set H3ModQ} (hSo : IsOpen Vs) (hSs : Vs ⊆ R.P.source)
    (hTo : IsOpen Vt) (hTw : Vt ⊆ R.window)
    (hMap : Set.MapsTo R.P.angle Vt Vs) (hInv : Set.MapsTo R.P.angleInv Vs Vt)
    {Us Ut : Set F1PhasePt}
    (Ls : OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone Vs))
    (Lt : OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone Vt))
    (hUt : Ut ⊆ opCompDtgt O1 O2 h R.P.i R.P.j)
    (hPull : Set.MapsTo (opCompPhaseMap O1 h R.P.i R.P.j) Ut Us) :
    let F := Classical.choose (Classical.choose_spec hTable)
    h4IsOpModSemiOn Us (h1SymbolCone Vs) (h1SymbolCone Vt)
      (O1.modAct 0 R.P.i) (O2.modAct (h.base 0) R.P.j) (k R.P.i R.P.j) (F R.P.i R.P.j) := by
  intro F
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hActual,hAction,_⟩ := Classical.choose_spec (Classical.choose_spec hTable)
  have ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hForward,_,_,_,_,_⟩ := R.P.spec
  have ⟨hCon,hSum,hScale,_,_⟩ :=
    hForward Vs Vt hSo hSs hTo (fun _ hx => R.in_parent (hTw hx)) hMap
  let s := (O2.coneFrame (h.base 0) / O1.coneFrame 0) / R.eta R.center
  let A := F R.P.i R.P.j
  let B := R.P.forward
  have hReal d v (hv : opModIsAnalytic d (h1SymbolCone Vs) v) :
      opModEqOn (h1SymbolCone Vt) (A v) (opModSmul s (B v)) ∧
      opModIsAnalytic d (h1SymbolCone Vt) (A v) :=
    let t := (hActual R Vs Vt hSo hSs hTo hTw hMap hInv).1 d v hv
    ⟨t.1,t.2.1⟩
  refine ⟨?_,?_,?_,fun d v hv => (hReal d v hv).2,
    hAction R Vs Vt hSo hSs hTo hTw hMap Us Ut Ls Lt hUt hPull⟩
  · intro d v w hv hw he n p hp
    exact ((hReal d v hv).1 n p hp).trans
      ((congrArg (s * ·) (hCon d v w hv hw he n p hp)).trans ((hReal d w hw).1 n p hp).symm)
  · intro d v w hv hw n p hp
    have hg := (hReal d _ (h4c2_opModIsAnalytic_add hv hw)).1 n p hp
    have hv' := (hReal d _ hv).1 n p hp
    have hw' := (hReal d _ hw).1 n p hp
    have he := hSum d v w hv hw n p hp
    dsimp only [A,B,opModAdd,opModSmul] at hg hv' hw' he ⊢
    rw [hg,he,hv',hw',mul_add]
  · intro d c v hv n p hp
    have hg := (hReal d _ (h4c2_opModIsAnalytic_smul c hv)).1 n p hp
    have hv' := (hReal d _ hv).1 n p hp
    have he := hScale d c v hv n p hp
    dsimp only [A,B,opModSmul] at hg hv' he ⊢
    rw [hg,he,hv']
    ring

private lemma angular_vec {u : H3ModQ} : (![u 0,u 1] : H3ModQ) = u := by
  funext i
  fin_cases i <;> rfl

private lemma cone_mono {A B : Set H3ModQ} (h : A ⊆ B) : h1SymbolCone A ⊆ h1SymbolCone B :=
  fun _ hp => ⟨h hp.1,hp.2⟩

private lemma phase_lift_subwindow
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι} {U : Set F1PhasePt}
    {A B : Set H3ModQ} (h : OpModDomLiftsInto O x i U (h1SymbolCone A))
    (hB : IsOpen B) (hBA : B ⊆ A) : OpModDomLiftsInto O x i U (h1SymbolCone B) :=
  module_lift_smaller_phase h hBA hB h.1 h.2.1 Subset.rfl
    (fun z hz => (h.2.2.2.2.2.2 z (cone_mono hBA hz)).2)

private lemma same_module_patch_coord (a : P1P1Chart) (u : ℂ × ℂ) : p1p1Coord a a u = u := by
  apply Prod.ext <;> simp [p1p1Coord,p1FactorCoord]

private lemma mod_analytic_mono {d : ℤ} {B : Set H3ModQ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (h : opModIsAnalytic d W v) (hB : IsOpen B) (hBW : h1SymbolCone B ⊆ W) :
    opModIsAnalytic d (h1SymbolCone B) v := by
  have hsub : opModToH3Set (h1SymbolCone B) ⊆ opModToH3Set W := fun _ hp => hBW hp
  have hopen : IsOpen (opModToH3Set (h1SymbolCone B)) := by
    change IsOpen ({pt : H3ModPt | (![pt.1 0,pt.1 1] : H3ModQ) ∈ B ∧ pt.2 ≠ 0})
    simp only [angular_vec]
    change IsOpen ((Prod.fst : H3ModPt → H3ModQ) ⁻¹' B ∩ (Prod.snd : H3ModPt → ℂ) ⁻¹' {t | t ≠ 0})
    exact (hB.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  exact ⟨fun k hk pt hpt => h.1 k hk pt (hBW hpt),hopen,
    fun qt hqt c hc => ⟨hqt.1,mul_ne_zero hc hqt.2⟩,
    fun qt hqt => hqt.2,
    fun r => ⟨(h.2.2.2.2.1 r).1.mono hsub,fun qt hqt c hc => (h.2.2.2.2.1 r).2 qt (hsub hqt) c hc⟩,
    fun K hKc hKW => h.2.2.2.2.2 K hKc (hKW.trans hsub)⟩

/-- On one selected physical cell, take the same two glued forward representatives,
    the actual inverse at the fixed middle label, and the same diagonal unit. -/
private theorem rooted_module_cell_windows
    (hNonDiag : T_h_4c2c_fixed_roundtrip_nondiagonal_module_unit_v1)
    (hOpp : T_h_4c2c_fixed_roundtrip_opposite_rooted_parents_v1)
    {ι κ α β : Type} [Fintype α] [Fintype β] {Lam : ℂ}
    (O : IndependentOperatorTuple ι) (I : IndependentOperatorTuple κ)
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
    (k : ι → κ → F1ZSym → F1ZSym) (l : κ → ι → F1ZSym → F1ZSym)
    (T : ι → ι → κ → κ → F1ZSym) (G : κ → κ → ι → ι → F1ZSym)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hI : IsIndependentOperatorObjectV2 Lam I)
    (hh : h4c2cIsQuantizedOperatorArrow O I rho E phi psi h 1 k)
    (hg : h4c2cIsQuantizedOperatorArrow I O rho E phi psi g 1 l)
    (hT : h4c2cHasOperatorOverlapUnits O I h k T)
    (hC : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine I) h)
    (hD : IsCalibratedAffineComparison (opToCalibratedAffine I) (opToCalibratedAffine O) g)
    (hRT : CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
      (h4CompAffHom (opToCalibratedAffine I) h g) (idCalibratedAffineHom (opToCalibratedAffine O)))
    (h0 : h.base 0 = 0) (g0 : g.base 0 = 0)
    {keepO : MPt → ι → H3ModQ → Prop} {keepI : MPt → κ → H3ModQ → Prop}
    (NO : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) keepO)
    (NI : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => I) (fun _ => (0 : MPt)) keepI)
    (hTo : h4HasSliceGluedModuleMapsV1 O I h k T NO (h0.symm ▸ NI))
    (hFrom : h4HasSliceGluedModuleMapsV1 I O g l G NI (g0.symm ▸ NO))
    (hRevSelect : ∀ j i u, (u,(1 : ℂ)) ∈ h4ModTgtAtV1 I O g 0 j i →
      ∃ Q : H4FinitePhysicalParentV1 I O g l, Q.i = j ∧ Q.j = i ∧ Q.center = u)
    (W₀ : ι → Set P9Pt) (Z₀ : κ → Set P9Pt)
    (hW₀ : IsAtlasNbhd O.UY O.OY O.phiY W₀ {p | ∃ a b z, p = O.Q 0 a b z})
    (hZ₀ : IsAtlasNbhd I.UY I.OY I.phiY Z₀ {p | ∃ a b z, p = I.Q 0 a b z})
    (B A : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) NO (h0.symm ▸ NI))
    (hJ : A.P.j = B.P.j) (z : H3ModQ) (hzB : z ∈ B.window) (hzA : z ∈ A.window)
    (N : Set H3ModQ) (hN : IsOpen N) (hzN : A.P.angle z ∈ N)
    (V W : Set F1PhasePt) (hVo : IsOpen V) (hVc : f1IsConic V) (hWo : IsOpen W) (hWc : f1IsConic W)
    (hV3 : V ⊆ I.O3Op B.P.j B.P.j B.P.j) (hVov : V ⊆ opCompDov O I h B.P.i A.P.i B.P.j B.P.j)
    (hWd : W ⊆ opCompDtgt I O g B.P.j B.P.i) (hMap : MapsTo (opCompPhaseMap I g B.P.j B.P.i) W V)
    (hPW : h1SymbolSkyLift O 0 B.P.i (((B.P.angle z) 0,(B.P.angle z) 1),(1 : ℂ)) ∈ W)
    (hPV : h1SymbolSkyLift I 0 B.P.j ((z 0,z 1),(1 : ℂ)) ∈ V)
    (P : F1ZSym) (hP : f1ZIsAnalytic 0 W P)
    (hDiag : ∀ (N_s N_t : Set H3ModQ), IsOpen N_s → IsOpen N_t → B.P.angle z ∈ N_s → z ∈ N_t →
      ∃ V_s V_t : Set H3ModQ, IsOpen V_s ∧ IsOpen V_t ∧ B.P.angle z ∈ V_s ∧ z ∈ V_t ∧
        V_s ⊆ N_s ∧ V_t ⊆ N_t ∧ V_s ⊆ B.P.source ∧ V_t ⊆ B.window ∧
        MapsTo B.P.angle V_t V_s ∧ MapsTo B.P.angleInv V_s V_t ∧
        ∀ d v, opModIsAnalytic d (h1SymbolCone V_s) v → opModEqOn (h1SymbolCone V_s)
          ((Classical.choose (Classical.choose_spec hFrom)) B.P.j B.P.i
            ((Classical.choose (Classical.choose_spec hTo)) B.P.i B.P.j v)) (O.modAct 0 B.P.i P v)) :
    let F := Classical.choose (Classical.choose_spec hTo)
    let H := Classical.choose (Classical.choose_spec hFrom)
    let U := f1ZProd 0 0
      (l B.P.j B.P.i (f1ZProd 0 0 (f1ZAdjoint 0 (I.COp B.P.j B.P.j B.P.j))
        (f1ZAdjoint 0 (T B.P.i A.P.i B.P.j B.P.j)))) P
    ∃ V_b : Set H3ModQ, IsOpen V_b ∧ B.P.angle z ∈ V_b ∧ ∀ d v, opModIsAnalytic d (h1SymbolCone N) v →
      opModEqOn (h1SymbolCone V_b) (H B.P.j B.P.i (F A.P.i B.P.j v))
        (O.modAct 0 B.P.i U (O.tauMod 0 B.P.i A.P.i v)) := by
  intro F H U
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hFReal,_,hGlue⟩ := Classical.choose_spec (Classical.choose_spec hTo)
  have hAng : P1P1Same (I.modPatch B.P.j).1 (I.modPatch B.P.j).2 (z 0,z 1)
      (I.modPatch A.P.j).1 (I.modPatch A.P.j).2 (z 0,z 1) := by
    rw [hJ]
    exact ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨B_b,B_a,B_j,B_c,U_b,U_a,U_j,U_c,hBo,hAo,hJo,hCo,hLb,hLa,hLj,hLc,
    hb,ha,hj,hc,hBs,hAs,hJt,hCt,hAN,hJN,hOv,hJJ,hBA,hBI,hAA,hAI,_,hDes⟩ :=
    hGlue B A z hzB z hzA hAng N B.window hN Metric.isOpen_ball hzN hzB
  have hb0 : B.P.angle z ∈ B_b := by simpa only [angular_vec] using hb.1
  have hj0 : z ∈ B_j := by simpa only [angular_vec] using hj.1
  have hBU : W ⊆ O.UOp B.P.i := fun q hq => (hWd hq).1
  have hJU : V ⊆ I.UOp B.P.j :=
    hV3.trans ((hI.1.2.2.1 B.P.j B.P.j B.P.j).2.2.1.trans (hI.1.2.1 B.P.j B.P.j).2.2)
  have hbIn := (hLb.2.2.2.2.2.2 _ hb).1
  let atJ := fun x : MPt => AtlasInChart I.OY (I.Q x (I.modPatch B.P.j).1 (I.modPatch B.P.j).2 (z 0,z 1)) B.P.j
  have hjIn : atJ 0 := Eq.mp (congrArg atJ h0) ((hLj.2.2.2.2.2.2 _ hj).1)
  obtain ⟨Nb,hNbo,hNb,hNbB,hLw⟩ := marked_module_phase_window O hO B.P.i (B.P.angle z) B_b W
    hBo hb0 hWo hWc hBU hbIn hPW
  obtain ⟨Nj,hNjo,hNj,hNjB,hLv⟩ := marked_module_phase_window I hI B.P.j z B_j V
    hJo hj0 hVo hVc hJU hjIn hPV
  obtain ⟨C,hCi,hCj,_,_,_,C_b,C_j,hCbo,hCjo,hCb,hCj0,hCbX,hCjX,_,_,_,_,hAB,hBA',_⟩ :=
    hOpp O I h g k l hO hI hh hg hC hD hRT h0 g0 NO NI hRevSelect W₀ Z₀ hW₀ hZ₀ B z hzB
      Nb Nj hNbo hNjo hNb hNj
  obtain ⟨D_b,D_j,hDbo,hDjo,hDb,hDj,hDbC,hDjC,hDbS,hDjT,hAmap,hAinv,hInner⟩ :=
    hDiag C_b C_j hCbo hCjo hCb hCj0
  have hDbN : D_b ⊆ Nb := fun _ hx => (hCbX (hDbC hx)).2
  have hDjN : D_j ⊆ Nj := fun _ hx => (hCjX (hDjC hx)).2
  have hDbB : D_b ⊆ B_b := hDbN.trans hNbB
  have hDjB : D_j ⊆ B_j := hDjN.trans hNjB
  have hDOv : OpModOvPair O 0 B.P.i A.P.i (h1SymbolCone B_a) (h1SymbolCone D_b) :=
    ⟨hOv.1,hOv.2.1,hOv.2.2.1,
      (phase_lift_subwindow hLw hDbo hDbN).2.2.2.1,
      fun p hp => ⟨hp.2,fun c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩,
      (cone_mono hDbB).trans hOv.2.2.2.2.2.1,
      fun p hp => hOv.2.2.2.2.2.2 p (cone_mono hDbB hp)⟩
  have hJsub : B_j ⊆ B_c := by
    intro a ha
    have hq := hJJ.2.2.2.2.2.2 ((a 0,a 1),1)
      (show ((a 0,a 1),1) ∈ h1SymbolCone B_j from ⟨by simpa only [angular_vec] using ha,one_ne_zero⟩)
    rw [hJ,same_module_patch_coord] at hq
    simpa only [angular_vec] using hq.1
  have hFana d v (hv : opModIsAnalytic d (h1SymbolCone B_a) v) :
      opModIsAnalytic d (h1SymbolCone D_j) (F A.P.i B.P.j v) := by
    rw [← hJ]
    exact mod_analytic_mono ((hFReal A B_a B_c hAo hAs hCo hCt hAA hAI).1 d v hv).2.1
      hDjo (cone_mono (hDjB.trans hJsub))
  have hFanb d v (hv : opModIsAnalytic d (h1SymbolCone D_b) v) :
      opModIsAnalytic d (h1SymbolCone D_j) (F B.P.i B.P.j v) :=
    ((hFReal B D_b D_j hDbo hDbS hDjo hDjT hAmap hAinv).1 d v hv).2.1
  have hBtoC : MapsTo C.P.angle D_b D_j := by
    intro x hx
    rw [← hBA' (hDbC hx)]
    exact hAinv hx
  have hCtoB : MapsTo C.P.angleInv D_j D_b := by
    intro x hx
    rw [← hAB (hDjC hx)]
    exact hAmap hx
  have hLw' := phase_lift_subwindow hLw hDbo hDbN
  have hLv' := phase_lift_subwindow hLv hDjo hDjN
  have hS : h4IsOpModSemiOn V (h1SymbolCone D_j) (h1SymbolCone D_b) (I.modAct 0 B.P.j)
      (O.modAct 0 B.P.i) (l B.P.j B.P.i) (H B.P.j B.P.i) := by
    have hc : OpModDomLiftsInto I 0 C.P.i V (h1SymbolCone D_j) := by rw [hCi]; exact hLv'
    have hd : OpModDomLiftsInto O (g.base 0) C.P.j W (h1SymbolCone D_b) := by
      rw [hCj,g0]
      exact hLw'
    have hw : W ⊆ opCompDtgt I O g C.P.i C.P.j := by rwa [hCi,hCj]
    have hm : MapsTo (opCompPhaseMap I g C.P.i C.P.j) W V := by rwa [hCi,hCj]
    have he := realized_table_semilinear hFrom C hDjo (fun _ hx => (hCjX (hDjC hx)).1.2)
      hDbo (fun _ hx => (hCbX (hDbC hx)).1.2) hBtoC hCtoB hc hd hw hm
    simpa only [hCi,hCj,g0] using he
  refine ⟨D_b,hDbo,hDb,?_⟩
  intro d v hv
  have h := hNonDiag O I h g k l T F H hO hI hT A.P.i B.P.i B.P.j V W
    (h1SymbolCone B_a) (h1SymbolCone D_j) (h1SymbolCone D_b) P hDOv hLv' hLw' hV3 hVov hWd hMap
    (hg.2.2.2.2.2 B.P.j B.P.i) hP hFana hFanb hS.2.2.2.1 hS.1
    (fun d v hv' => by
      let law := fun x : MPt => opModEqOn (h1SymbolCone B_j) (F B.P.i B.P.j (O.tauMod 0 B.P.i A.P.i v))
        (I.modAct x B.P.j (T B.P.i A.P.i B.P.j A.P.j) (I.tauMod x B.P.j A.P.j (F A.P.i A.P.j v)))
      have he : law 0 := Eq.mp (congrArg law h0) (hDes d v hv')
      have e := fun n p hp => he n p (cone_mono hDjB hp)
      simpa only [law,hJ,opModEqOn] using e) hS.2.2.2.2 hInner
  exact h d v (mod_analytic_mono hv hAo (cone_mono hAN))

private lemma physical_source_angle
    {ι κ α β : Type} [Fintype α] [Fintype β] {Lam : ℂ}
    {O : IndependentOperatorTuple ι} {I : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => I) (fun _ => h.base 0) rt}
    (hO : IsCalibratedAffineObject Lam (opToCalibratedAffine O))
    (hI : IsCalibratedAffineObject Lam (opToCalibratedAffine I))
    (hc : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine I) h)
    (h0 : h.base 0 = 0)
    (A : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    (z : H3ModQ) (hz : z ∈ A.window) (u : ℂ × ℂ)
    (hAct : AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f
      (O.Q 0 (O.modPatch A.P.i).1 (O.modPatch A.P.i).2 u)
      (I.Q 0 (I.modPatch A.P.j).1 (I.modPatch A.P.j).2 (z 0,z 1))) :
    A.P.angle z = (![u.1,u.2] : H3ModQ) := by
  have hGraph := (A.P.spec.2.2.2.2.2.2.2.1 z (A.in_parent hz)).2.2
  rw [h0] at hGraph
  have hInv := hc.2.2.2.2.2.2.2.1 _ _ hGraph
  have hInv' := hc.2.2.2.2.2.2.2.1 _ _ hAct
  have hSame := same_output_from_atlas_maps hI.1.1 hO.1.1 hc.2.2.2.2.2.2.1 hInv hInv' 
  have hSky := hO.1.2.2.2.self_of_nhds
  have hEq := hSky.2.1.1 _ _ _ _ _ _ hSame
  funext i
  fin_cases i
  · exact hEq.1.elim And.right (fun hn => False.elim (hn.1 rfl))
  · exact hEq.2.elim And.right (fun hn => False.elim (hn.1 rfl))

theorem S_h_4c2c_fixed_roundtrip_actual_rooted_module_cell_v1_v1
    (hNonDiag : T_h_4c2c_fixed_roundtrip_nondiagonal_module_unit_v1)
    (hOpp : T_h_4c2c_fixed_roundtrip_opposite_rooted_parents_v1) :
    T_h_4c2c_fixed_roundtrip_actual_rooted_module_cell_v1 := by
  intro ι κ α β _ _ Lam O I rho E phi psi h g k l T G hO hI hh hg hT hC hD hRT h0 g0 rs rt NO NI
    hTo hFrom hRev W₀ Z₀ hW₀ hZ₀ i b j u v w src tgt hAu hBv hda hdb N ho hNu
    V W hVo hVc hWo hWc hV3 hVov hWd hm hw hv P hP hDiag F H U
  obtain ⟨_,_,hSelect,_,_,_,_,_,_,_,_,_,_⟩ := Classical.choose_spec (Classical.choose_spec hTo)
  let z : H3ModQ := ![w.1,w.2]
  obtain ⟨B,hBi,hBj,hBc⟩ := hSelect b j w hdb
  obtain ⟨A,hAi,hAj,hAc⟩ := hSelect i j w hda
  have hzB : z ∈ B.window := by
    change z ∈ Metric.ball B.center B.radius
    rw [hBc]
    exact Metric.mem_ball_self B.positive_radius
  have hzA : z ∈ A.window := by
    change z ∈ Metric.ball A.center A.radius
    rw [hAc]
    exact Metric.mem_ball_self A.positive_radius
  have hCO := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCI := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hzpair : (z 0,z 1) = w := Prod.ext rfl rfl
  have hAz := physical_source_angle hCO hCI hC h0 A z hzA u (by simpa only [hAi,hAj,src,tgt,hzpair] using hAu)
  have hBz := physical_source_angle hCO hCI hC h0 B z hzB v (by simpa only [hBi,hBj,src,tgt,hzpair] using hBv)
  have hJ : A.P.j = B.P.j := hAj.trans hBj.symm
  have hNb : A.P.angle z ∈ N := hAz.symm ▸ hNu
  have hW' : h1SymbolSkyLift O 0 B.P.i (((B.P.angle z) 0,(B.P.angle z) 1),(1 : ℂ)) ∈ W := by
    rw [hBi,hBz]
    exact hw
  have hV' : h1SymbolSkyLift I 0 B.P.j ((z 0,z 1),(1 : ℂ)) ∈ V := by
    rw [hBj]
    exact hv
  have hLocal := rooted_module_cell_windows hNonDiag hOpp O I h g k l T G hO hI hh hg hT hC hD hRT
    h0 g0 NO NI hTo hFrom hRev W₀ Z₀ hW₀ hZ₀ B A hJ z hzB hzA N ho hNb V W hVo hVc hWo hWc
    (by rwa [hBj]) (by rwa [hBi,hAi,hBj]) (by rwa [hBi,hBj]) (by rwa [hBi,hBj]) hW' hV' P hP
    (by simpa only [hBi,hBj] using hDiag B hBi hBj z hzB)
  simpa only [hBi,hAi,hBj,hBz] using hLocal

end ProjectiveTwistorEinsteinGerms.Cards

end
