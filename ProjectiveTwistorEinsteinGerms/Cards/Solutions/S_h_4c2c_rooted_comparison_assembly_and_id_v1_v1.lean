module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_comparison_assembly_and_id_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_slice_sheaf_module_maps_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_independent_sky_saturated_refinement_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma h4c2c_opModEqOn_refl {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} : opModEqOn W v v :=
  fun _ _ _ => rfl

private lemma h4c2c_isOpen_h1SymbolCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma h4c2c_contact_phase_recovers (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c2c_p1p1Coord_of_same {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 q1 a2 b2 q2) :
    (a1 ≠ a2 → q1.1 ≠ 0) ∧ (b1 ≠ b2 → q1.2 ≠ 0) ∧ p1p1Coord (a1, b1) (a2, b2) q1 = q2 := by
  refine ⟨fun hne => ?_, fun hne => ?_, Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.2 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.1 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]
  · rcases h.2 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]

private lemma h4c2c_p1p1Same_symm {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 q1 a2 b2 q2) : P1P1Same a2 b2 q2 a1 b1 q1 := by
  constructor
  · rcases h.1 with ⟨heq, hq⟩ | ⟨hne, hz, hq⟩
    · exact Or.inl ⟨heq.symm, hq.symm⟩
    · exact Or.inr ⟨hne.symm, by rw [hq]; exact inv_ne_zero hz, by rw [hq, inv_inv]⟩
  · rcases h.2 with ⟨heq, hq⟩ | ⟨hne, hz, hq⟩
    · exact Or.inl ⟨heq.symm, hq.symm⟩
    · exact Or.inr ⟨hne.symm, by rw [hq]; exact inv_ne_zero hz, by rw [hq, inv_inv]⟩

private lemma h4c2c_p1p1Same_p1p1Coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases heq : σ.1 = τ.1
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h1 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
  · by_cases heq : σ.2 = τ.2
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h2 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩

private lemma h4c2c_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4c2c_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h4c2c_atlasInChart_same {ι : Type} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) :
    AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨h, rfl⟩

private lemma h4c2c_fin2_eta (v : H3ModQ) : (![v 0, v 1] : H3ModQ) = v := by
  ext a; fin_cases a <;> rfl

private lemma h4c2c_holoLineBundle_ne_zero {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {c : ι → ι → P9Pt → ℂ}
    (hAt : IsHoloAtlas 5 U O phi) (hLB : IsHoloLineBundle U O phi c)
    {i j : ι} {y : P9Pt} (hy : y ∈ O i j) : c i j y ≠ 0 := by
  have h1 : c j i (phi i j y) * c i j y = c i i y :=
    hLB.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
  have h2 : c i i y = 1 := hLB.2.1 i y ((hAt.2.1 i j).2 hy)
  rw [h2] at h1
  exact right_ne_zero_of_mul_eq_one h1

private lemma h4c2c_calibrated_cone_mem :
    f1CalibratedConePt ∈ f1SkyConeSlitDom ((false, false), false) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    have h1 := congrArg Prod.fst h
    simp [f1CalibratedConePt] at h1
  · simp [f1CalibratedConePt]
  · simp [f1SkyConeSlot, f1CalibratedConePt, f1SlitPlane]

private lemma h4c2c_flat_read_ne_zero {g : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {flat : F1ConeCoverIdx → F1QuadricPt → ℂ}
    (hIso : f1IsConeLocalSystemIso g f1TrivialConeLocalSystem flat)
    {I : F1ConeCoverIdx} {z : F1QuadricPt} (hz : z ∈ f1SkyConeSlitDom I) :
    h1ProjectiveFlatReadV1 flat I z ≠ 0 :=
  div_ne_zero (hIso.2.1 I z hz)
    (hIso.2.1 ((false, false), false) f1CalibratedConePt h4c2c_calibrated_cone_mem)

private lemma h4c2c_lifts_mono {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W1 W2 : Set ((ℂ × ℂ) × ℂ)}
    (L : OpModDomLiftsInto O x i U W1) (h2o : IsOpen W2)
    (h2c : ∀ pt ∈ W2, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W2)
    (hsub : W2 ⊆ W1) :
    OpModDomLiftsInto O x i U W2 :=
  ⟨L.1, L.2.1, L.2.2.1, h2o, h2c, hsub.trans L.2.2.2.2.2.1, fun pt hpt => L.2.2.2.2.2.2 pt (hsub hpt)⟩

private lemma h4c2c_singleLine_angular_eq {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {x : MPt} {rt : MPt → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) rt)
    {a : α} (hx : x ∈ C.X a) {i : ι} (hi : C.index a = i)
    {p : (ℂ × ℂ) × ℂ} (hp : p ∈ h1SymbolCone (C.V a))
    (g : H1RootGermV1 O x i p) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 C hx hi) x (Set.mem_singleton _) p hp g =
      h1GermAngularReadV1 (C.line a) x hx p hp (hi ▸ g) := by
  subst hi
  rfl

private lemma h4c2c_window_exists_subpairs {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) :
    ∀ q ∈ R.window, ∃ (Vs Vt : Set H3ModQ) (Us Ut : Set F1PhasePt),
      IsOpen Vs ∧ IsOpen Vt ∧ R.P.angle q ∈ Vs ∧ q ∈ Vt ∧
      Vs ⊆ R.P.source ∩ Cs.V R.s ∧ Vt ⊆ R.window ∧
      Set.MapsTo R.P.angle Vt Vs ∧ Set.MapsTo R.P.angleInv Vs Vt ∧
      OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone Vs) ∧
      OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone Vt) := by
  intro q hq
  obtain ⟨Us, hLs⟩ := Cs.lift R.s 0 R.source_base
  obtain ⟨Ut, hLt⟩ := Ct.lift R.t (h.base 0) R.target_base
  have hLs' : OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone (Cs.V R.s)) := by
    simpa [R.source_index] using hLs
  have hLt' : OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone (Ct.V R.t)) := by
    simpa [R.target_index] using hLt
  rcases R.P.spec with ⟨_, hSrcOpen, _, _, _, _, hAngInvAn, hAng_spec, hAngInv_spec, _⟩
  let Vt : Set H3ModQ := R.window
  let Vs : Set H3ModQ := R.P.source ∩ R.P.angleInv ⁻¹' R.window
  have hVto : IsOpen Vt := Metric.isOpen_ball
  have hVso : IsOpen Vs := hAngInvAn.continuousOn.isOpen_inter_preimage hSrcOpen hVto
  have hVsSub : Vs ⊆ R.P.source ∩ Cs.V R.s := fun u hu => by
    have hInv := hAngInv_spec u hu.1
    refine ⟨hu.1, ?_⟩
    have h1 := R.in_source hu.2
    rwa [hInv.2] at h1
  have hqP : q ∈ Metric.ball ![R.P.center.1, R.P.center.2] R.P.radius := R.in_parent hq
  have hAngq := hAng_spec q hqP
  refine ⟨Vs, Vt, Us, Ut, hVso, hVto, ⟨hAngq.1, by simpa [hAngq.2.1] using hq⟩, hq,
    hVsSub, Subset.rfl,
    fun u hu => ⟨(hAng_spec u (R.in_parent hu)).1,
      by simpa [(hAng_spec u (R.in_parent hu)).2.1] using hu⟩,
    fun u hu => hu.2,
    h4c2c_lifts_mono hLs' (h4c2c_isOpen_h1SymbolCone hVso)
      (fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩)
      (fun pt hpt => ⟨(hVsSub hpt.1).2, hpt.2⟩),
    h4c2c_lifts_mono hLt' (h4c2c_isOpen_h1SymbolCone hVto)
      (fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩)
      (fun pt hpt => ⟨R.in_target hpt.1, hpt.2⟩)⟩

/-! ### 1. Unconditional Assembly from `h4HasSliceGluedModuleMapsV1` -/

private lemma h4c2c_clause1_assemble (hSheaf : T_h_4c2c_actual_slice_sheaf_module_maps_v1)
    {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    {k : ι → κ → F1ZSym → F1ZSym} {TOp : ι → ι → κ → κ → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hk : h4c2cIsQuantizedOperatorArrow O1 O2 rho E phi psi h A k)
    (hT : h4c2cHasOperatorOverlapUnits O1 O2 h k TOp)
    (hLoc1 : h4HasLocalSkyModuleDataV1 O1 0)
    (hLoc2 : h4HasLocalSkyModuleDataV1 O2 (h.base 0))
    (hhF : ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      ∀ᶠ x in 𝓝 (0 : MPt),
        O1.coneFrame x ≠ 0 ∧ O2.coneFrame (h.base x) ≠ 0 ∧
        f1IsConeLocalSystemIso (O2.coneLocSys (h.base x)) (O1.coneLocSys x) (hF x) ∧
        hF x ((false, false), false) f1CalibratedConePt * O1.coneFrame x =
          O2.coneFrame (h.base x))
    (M : h4HasSliceGluedModuleMapsV1 O1 O2 h k TOp Cs Ct) :
    let FMod := Classical.choose (Classical.choose_spec M)
    IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi ⟨h, A, k, TOp, FMod⟩ Cs Ct := by
  dsimp only
  let cover := Classical.choose M
  let FMod := Classical.choose (Classical.choose_spec M)
  let GMod := Classical.choose (Classical.choose_spec (Classical.choose_spec M))
  have hM := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec M))
  rcases hM with ⟨hCover, _, _, _, _, _, hSlitAll, _, _, hGlueAll, _⟩
  have hMod := hSheaf hk.1 hO1 hO2 hLoc1 hLoc2 M
  obtain ⟨W2, hW2_mem, _, _, hW2⟩ := hLoc2
  have hW2_at := hW2 (h.base 0) (mem_of_mem_nhds hW2_mem)
  refine ⟨hk.1, hW2_at.2.2, hk.2.1,
    fun ab1' ab2' z' j hIn => ⟨hk.2.2.1 ab1' ab2' z' j hIn,
      fun t' ht' => (hW2_at.2.1 ab1' ab2' z' t' ht').1 j hIn⟩,
    hk.2.2.2.2.2, hT.1, hT.2,
    fun i j => ⟨(hMod.1 i j).1, ⟨GMod i j, (hMod.1 i j).2.1⟩, (hMod.1 i j).2.2⟩,
    hMod.2, hhF, ⟨cover, hCover, ?_⟩⟩
  intro R _
  refine ⟨h4c2c_window_exists_subpairs R, ?_⟩
  intro q hq Vs Vt hVso hVs hVto hVt hMap hMapInv Us Ut Ls Lt Is It zs zt hzs hzt
    ps pt hps hpt hs ht v
  rcases R.P.spec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFwd_spec, _⟩
  have hFwdA : opModIsAnalytic 0 (h1SymbolCone Vt) (R.P.forward v.val) :=
    (hFwd_spec Vs Vt hVso (fun u hu => (hVs hu).1)
      hVto (hVt.trans R.in_parent) hMap).2.2.2.1 0 v.val v.property
  have hSlit := hSlitAll R q hq Vs Vt hVso hVs hVto
    (fun u hu => ⟨R.in_parent (hVt hu), R.in_target (hVt hu)⟩) hMap
    Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v hFwdA
  have hGlue := (hGlueAll R Vs Vt hVso (fun u hu => (hVs hu).1) hVto hVt
    hMap hMapInv).1 0 v.val v.property
  obtain ⟨hfR, hEq1, hEq2⟩ := hSlit
  refine ⟨hGlue.2.1, ?_⟩
  have hGerm : (Quot.mk (H1RootGermRelV1 (O := O2) (x := h.base 0) (i := R.P.j)
      (p := pt)) ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨FMod R.P.i R.P.j v.val, hGlue.2.1⟩⟩ :
      H1RootGermV1 O2 (h.base 0) R.P.j pt) =
    Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht,
      ⟨opModSmul (O2.coneFrame (h.base 0) / O1.coneFrame 0 / R.eta R.center) (R.P.forward v.val), hfR⟩⟩ :=
    Quot.sound ⟨Ut, h1SymbolCone Vt, Lt, ht, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
      ⟨_, hfR⟩, ⟨_, hfR⟩, hGlue.1, h4c2c_opModEqOn_refl, rfl⟩
  rw [hGerm]
  exact ⟨hEq1, hEq2⟩

/-! ### 2. Saturated Finite Refinement Identity Comparison & Central Spin -/

private lemma h4c2c_id_physical_arrow {Lam : ℂ} {ι κ : Type}
    (O : IndependentOperatorTuple ι) (R : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (spin : FullSpinGroup.Spin) (hSpin : FullSpinGroup.vectorMatrix spin = FullSpinGroup.vectorMatrix 1)
    (hR : IsIndependentOperatorObjectV2 Lam R)
    (hArrO : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O)
      rho E phi psi (idCalibratedAffineHom (opToCalibratedAffine O)) 1) :
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine R) (opToCalibratedAffine R)
      rho E phi psi (idCalibratedAffineHom (opToCalibratedAffine R)) spin := by
  have hCR : IsCalibratedAffineObject Lam (opToCalibratedAffine R) :=
    hR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt : IsHoloAtlas 5 R.UY R.OY R.phiY := hCR.1.1
  have hCon : IsHoloContact R.UY R.OY R.phiY R.alphaY R.cY := hCR.1.2.1
  have hTor : IsCalibratedAffineTorsor R.UY R.OY R.phiY R.cY R.u1Shift := hCR.2.2.2.1
  have hLift : IsCalibratedAffineSkyLift R.OY R.phiY R.cY R.Q R.u1Shift R.tau := hCR.2.2.2.2.1
  have hSky0 : IsSkyAt R.OY R.phiY R.alphaY R.cY R.Q 0 := hCR.1.2.2.2.self_of_nhds
  refine ⟨hArrO.1, hArrO.2.1, hArrO.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [idCalibratedAffineHom, hSpin] using hArrO.2.2.2.1
  · refine ⟨fun i => ⟨hAt.1 i, Subset.rfl⟩, fun p hp => ?_⟩
    rcases hp with ⟨ab1, ab2, z, rfl⟩
    have hIn : AtlasInChart R.OY (R.Q 0 ab1 ab2 z) (R.Q 0 ab1 ab2 z).1 :=
      (hSky0.1 ab1 ab2 z ab1 ab2 z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    exact ⟨R.Q 0 ab1 ab2 z, ⟨hIn, (hAt.2.2.1 _).2 _ ((hAt.2.1 _ _).2 hIn)⟩, (hAt.2.1 _ _).2 hIn⟩
  · refine ⟨fun i => ⟨hAt.1 i, Subset.rfl⟩, fun p hp => ?_⟩
    rcases hp with ⟨ab1, ab2, z, rfl⟩
    have hIn : AtlasInChart R.OY (R.Q 0 ab1 ab2 z) (R.Q 0 ab1 ab2 z).1 :=
      (hSky0.1 ab1 ab2 z ab1 ab2 z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    exact ⟨R.Q 0 ab1 ab2 z, ⟨hIn, (hAt.2.2.1 _).2 _ ((hAt.2.1 _ _).2 hIn)⟩, (hAt.2.1 _ _).2 hIn⟩
  · refine ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, ?_, ?_⟩⟩
    · exact Filter.Eventually.mono ((hAt.1 p.1).mem_nhds hp) fun y hy => by
        show y ∈ R.OY p.1 p.1; rw [(hAt.2.2.1 p.1).1]; exact hy
    · have hev : (fun y => atlasCoord R.phiY (p.1, y) p.1) =ᶠ[𝓝 p.2] id :=
        Filter.Eventually.mono ((hAt.1 p.1).mem_nhds hp) fun y hy => (hAt.2.2.1 p.1).2 y hy
      exact differentiableAt_id.congr_of_eventuallyEq hev
  · refine ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, ?_, ?_⟩⟩
    · exact Filter.Eventually.mono ((hAt.1 p.1).mem_nhds hp) fun y hy => by
        show y ∈ R.OY p.1 p.1; rw [(hAt.2.2.1 p.1).1]; exact hy
    · have hev : (fun y => atlasCoord R.phiY (p.1, y) p.1) =ᶠ[𝓝 p.2] id :=
        Filter.Eventually.mono ((hAt.1 p.1).mem_nhds hp) fun y hy => (hAt.2.2.1 p.1).2 y hy
      exact differentiableAt_id.congr_of_eventuallyEq hev
  · rintro _ _ ⟨p0, hp, hmem, hq⟩
    exact ⟨p0, h4c2c_atlasSame_symm hAt hq, hmem, h4c2c_atlasSame_symm hAt hp⟩
  · rintro _ _ ⟨p0, hq, hmem, hp⟩
    exact ⟨p0, h4c2c_atlasSame_symm hAt hp, hmem, h4c2c_atlasSame_symm hAt hq⟩
  · intro i j
    have hset : {y | y ∈ R.UY i ∧ AtlasInChart R.OY (i, y) j} = R.OY i j := by
      ext y; exact ⟨fun hy => hy.2, fun hy => ⟨(hAt.2.1 i j).2 hy, hy⟩⟩
    simpa [idCalibratedAffineHom, opToCalibratedAffine, hset] using ⟨hCon.1.1 i j, hTor.1 i j⟩
  · intro i y j _ hIn
    exact ⟨h4c2c_holoLineBundle_ne_zero hAt hCon.1 hIn,
      fun w => hCon.2.2.2.2 i j y hIn w⟩
  · intro i i2 j j2 y y2 _ _ hSame hIn1 hIn2
    have hO12 : y ∈ R.OY i i2 := hSame.1
    have hphi12 : R.phiY i i2 y = y2 := hSame.2
    have hIn1' : AtlasSame R.OY R.phiY (i, y) (j, R.phiY i j y) := ⟨hIn1, rfl⟩
    have hIn2' : AtlasSame R.OY R.phiY (i2, y2) (j2, R.phiY i2 j2 y2) := ⟨hIn2, rfl⟩
    have hO_jj2 : R.phiY i j y ∈ R.OY j j2 :=
      (h4c2c_atlasSame_trans hAt (h4c2c_atlasSame_symm hAt hIn1')
        (h4c2c_atlasSame_trans hAt hSame hIn2')).1
    have hc1 : R.cY i2 j2 y2 * R.cY i i2 y = R.cY i j2 y := by
      rw [← hphi12]; exact hCon.1.2.2 i i2 j2 y hO12 (by rwa [hphi12])
    have hc2 : R.cY j j2 (R.phiY i j y) * R.cY i j y = R.cY i j2 y :=
      hCon.1.2.2 i j j2 y hIn1 hO_jj2
    have ha1 : R.u1Shift i j2 y = R.u1Shift i2 j2 y2 + (R.cY i2 j2 y2)⁻¹ * R.u1Shift i i2 y := by
      rw [← hphi12]; exact hTor.2.2 i i2 j2 y hO12 (by rwa [hphi12])
    have ha2 : R.u1Shift i j2 y = R.u1Shift j j2 (R.phiY i j y) +
        (R.cY j j2 (R.phiY i j y))⁻¹ * R.u1Shift i j y :=
      hTor.2.2 i j j2 y hIn1 hO_jj2
    refine ⟨by simp [idCalibratedAffineHom, opToCalibratedAffine, atlasCoord]; rw [hc1, hc2], ?_⟩
    simp only [idCalibratedAffineHom, opToCalibratedAffine, atlasCoord, id_eq]
    linear_combination ha2 - ha1
  · filter_upwards [hCR.1.2.2.2, hLift] with x hSkyx hLiftx
    refine ⟨fun a z => (a, z), fun b z => (b, z), fun ab1 ab2 z => ?_⟩
    have hIn0 : AtlasInChart R.OY (R.Q x ab1 ab2 z) (R.Q x ab1 ab2 z).1 :=
      (hSkyx.1 ab1 ab2 z ab1 ab2 z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    refine ⟨⟨R.Q x ab1 ab2 z, ⟨hIn0, (hAt.2.2.1 _).2 _ ((hAt.2.1 _ _).2 hIn0)⟩,
        (hAt.2.1 _ _).2 hIn0, ⟨hIn0, (hAt.2.2.1 _).2 _ ((hAt.2.1 _ _).2 hIn0)⟩⟩, ?_⟩
    intro i j hInI _ _ _ hInJ
    exact hLiftx.2.2.2.1 ab1 ab2 z i j hInI hInJ

private lemma h4c2c_clause4 (hSat : T_h_4c2c_independent_sky_saturated_refinement_v1)
    (hH4a : T_h_4a_closed_star_and_contracts_v1)
    (Lam : ℂ) (ι : Type) [Fintype ι] (O : IndependentOperatorTuple ι)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hArr1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O)
      rho E phi psi (idCalibratedAffineHom (opToCalibratedAffine O)) 1) :
    ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι),
      IsIndependentOperatorObjectV2 Lam R ∧
      IsOpFiniteRefinementV2 O R ref ∧
      IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R 1) ∧
      IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R FullSpinGroup.central) ∧
      ¬ OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1) (h4IdOpComparison R FullSpinGroup.central) ∧
      ∀ {α : Type} [Fintype α] {rt : MPt → Fin n → H3ModQ → Prop}
        (CR : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => R) (fun _ => (0 : MPt)) rt)
        (spin : FullSpinGroup.Spin)
        (W : H4RootedPhysicalSliceWindowV1
          (h := (h4IdOpComparison R spin).affHom)
          (k := (h4IdOpComparison R spin).kOp) CR CR),
        h4GluedSliceWindowSlitMarkComparisonV1 W (h4IdOpComparison R spin).FMod := by
  have hAtO : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨n, R, ref, _, _, _, _, hR, hRef, _, _, _, _, _, _, _, _, hOOp, hO3Op, hO4Op, _, _, _, _, _⟩ :=
    hSat Lam ι O (fun i _ => O.UY i) hO fun i _ _ _ hIn =>
      ⟨hAtO.1 i, (hAtO.2.1 i _).2 (hAtO.2.2.2.2.1 _ i hIn)⟩
  have hAtR : IsHoloAtlas 5 R.UY R.OY R.phiY := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hConR : IsHoloContact R.UY R.OY R.phiY R.alphaY R.cY := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hO3_eq : ∀ a b c, R.O3Op a b c =
      {q ∈ f1ConicSector | f1PhaseToContact q ∈ R.OY a b ∧
        R.phiY a b (f1PhaseToContact q) ∈ R.OY b c ∧ f1PhaseToContact q ∈ R.OY a c} := by
    intro a b c
    rw [hO3Op a b c]
    ext q
    constructor
    · rintro ⟨hqs, hab, hac⟩
      have hba : R.phiY a b (f1PhaseToContact q) ∈ R.OY b a := hAtR.2.2.2.2.1 a b hab
      have hinv : R.phiY b a (R.phiY a b (f1PhaseToContact q)) = f1PhaseToContact q :=
        hAtR.2.2.2.2.2.1 a b _ hab
      have hbc : R.phiY a b (f1PhaseToContact q) ∈ R.OY b c :=
        (hAtR.2.2.2.2.2.2.1 b a c _ hba (by rwa [hinv])).1
      exact ⟨hqs, hab, hbc, hac⟩
    · rintro ⟨hqs, hab, _, hac⟩
      exact ⟨hqs, hab, hac⟩
  have hO4_eq : ∀ a b c d, R.O4Op a b c d =
      {q ∈ R.O3Op a b c | q ∈ R.O3Op a c d ∧ q ∈ R.O3Op a b d ∧
        f1ContactSymplect (R.phiY a b) (R.cY a b) q ∈ R.O3Op b c d} := by
    intro a b c d
    rw [hO4Op a b c d]
    ext q
    constructor
    · rintro ⟨hqs, ⟨hab, hac⟩, had⟩
      have hba : R.phiY a b (f1PhaseToContact q) ∈ R.OY b a := hAtR.2.2.2.2.1 a b hab
      have hinv : R.phiY b a (R.phiY a b (f1PhaseToContact q)) = f1PhaseToContact q :=
        hAtR.2.2.2.2.2.1 a b _ hab
      have hbc : R.phiY a b (f1PhaseToContact q) ∈ R.OY b c :=
        (hAtR.2.2.2.2.2.2.1 b a c _ hba (by rwa [hinv])).1
      have hbd : R.phiY a b (f1PhaseToContact q) ∈ R.OY b d :=
        (hAtR.2.2.2.2.2.2.1 b a d _ hba (by rwa [hinv])).1
      have hc_ne : R.cY a b (f1PhaseToContact q) ≠ 0 :=
        h4c2c_holoLineBundle_ne_zero hAtR hConR.1 hab
      have ht_ne : (R.cY a b (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 :=
        mul_ne_zero (inv_ne_zero hc_ne) hqs
      refine ⟨by rw [hO3Op]; exact ⟨hqs, hab, hac⟩,
        by rw [hO3Op]; exact ⟨hqs, hac, had⟩,
        by rw [hO3Op]; exact ⟨hqs, hab, had⟩,
        by rw [hO3Op]; refine ⟨ht_ne, ?_, ?_⟩
           · simpa [f1ContactSymplect, h4c2c_contact_phase_recovers _ ht_ne] using hbc
           · simpa [f1ContactSymplect, h4c2c_contact_phase_recovers _ ht_ne] using hbd⟩
    · rintro ⟨h1, h2, _, _⟩
      rw [hO3Op] at h1 h2
      exact ⟨h1.1, ⟨h1.2.1, h1.2.2⟩, h2.2.2⟩
  have hArrR1 := h4c2c_id_physical_arrow O R rho E phi psi 1 rfl hR hArr1
  have hArrRc := h4c2c_id_physical_arrow O R rho E phi psi FullSpinGroup.central
    (by rw [FullSpinGroup.vectorMatrix_central, FullSpinGroup.vectorMatrix_one]) hR hArr1
  have hId1 : IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R 1) :=
    hH4a.2.2.2.2.1 Lam (Fin n) R rho E phi psi 1 hR hArrR1 hOOp hO3_eq hO4_eq
  have hIdc : IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R FullSpinGroup.central) :=
    hH4a.2.2.2.2.1 Lam (Fin n) R rho E phi psi FullSpinGroup.central hR hArrRc hOOp hO3_eq hO4_eq
  have hNeq : ¬ OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1) (h4IdOpComparison R FullSpinGroup.central) := by
    rintro ⟨_, hGerm, _⟩
    exact FullSpinGroup.central_ne_one hGerm.2.symm
  refine ⟨n, R, ref, hR, hRef, hId1, hIdc, hNeq, ?_⟩
  intro α _ rt CR spin W
  obtain ⟨W_op, hW_op_mem, _, hW_op⟩ := hR.2.2.2.2.2.2.2.2.1
  have hSkyPhaseR := hW_op 0 (mem_of_mem_nhds hW_op_mem)
  obtain ⟨W_mod, hW_mod_mem, _, hW_mod, _, _, _, _, _, _, _, _, _, _, _, hConeFrame_ne, _⟩ :=
    hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hModR : OpIsLocallyStandardModuleAtV2 R 0 := hW_mod 0 (mem_of_mem_nhds hW_mod_mem)
  rcases hModR with ⟨_, hModR_dom, _, _, _, _, _, _, _, _, _, _, _, _, hModR_tau,
    _, _, _, _, _, hModR_sky, hModR_skyCoc⟩
  have hSkyR : IsSkyAt R.OY R.phiY R.alphaY R.cY R.Q 0 :=
    hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hCone0_ne : R.coneFrame 0 ≠ 0 := hConeFrame_ne 0 (mem_of_mem_nhds hW_mod_mem)
  refine ⟨h4c2c_window_exists_subpairs W, ?_⟩
  intro q hq Vs Vt hVso hVs hVto hVt hMap hMapInv Us Ut Ls Lt Is It zs zt hzs hzt
    ps pt hps hpt hs ht v
  set i := W.P.i
  set j := W.P.j
  set σ := R.modPatch i
  set τ := R.modPatch j
  rcases W.P.spec with ⟨_, _, _, _, _, _, _, hW_ang, hW_angInv, _⟩
  have hAngle_eq : ∀ u ∈ Vt,
      (τ.1 ≠ σ.1 → u 0 ≠ 0) ∧ (τ.2 ≠ σ.2 → u 1 ≠ 0) ∧
      p1p1Coord τ σ (u 0, u 1) = (W.P.angle u 0, W.P.angle u 1) := by
    intro u hu
    obtain ⟨r, hr_s, _, hr_m⟩ := (hW_ang u (W.in_parent (hVt hu))).2.2
    have hsame : AtlasSame R.OY R.phiY
        (R.Q 0 τ.1 τ.2 (u 0, u 1)) (R.Q 0 σ.1 σ.2 (W.P.angle u 0, W.P.angle u 1)) :=
      h4c2c_atlasSame_trans hAtR (h4c2c_atlasSame_symm hAtR hr_m) (h4c2c_atlasSame_symm hAtR hr_s)
    exact h4c2c_p1p1Coord_of_same (hSkyR.2.1.1 τ.1 τ.2 _ σ.1 σ.2 _ hsame)
  have hOv_ji : OpModOvPair R 0 j i (h1SymbolCone Vs) (h1SymbolCone Vt) := by
    refine ⟨h4c2c_isOpen_h1SymbolCone hVso,
      fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩, ?_,
      h4c2c_isOpen_h1SymbolCone hVto,
      fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩, ?_, ?_⟩
    · intro p hp
      set u := (![p.1.1, p.1.2] : H3ModQ)
      have huVs : u ∈ Vs := hp.1
      have hvt : W.P.angleInv u ∈ Vt := hMapInv huVs
      have hInv := (hW_angInv u (hVs huVs).1).2
      have hAng := hAngle_eq (W.P.angleInv u) hvt
      have hSame := h4c2c_p1p1Same_symm
        (h4c2c_p1p1Same_p1p1Coord (q := (W.P.angleInv u 0, W.P.angleInv u 1)) hAng.1 hAng.2.1)
      rw [hAng.2.2, hInv] at hSame
      have hSame' : P1P1Same σ.1 σ.2 p.1 τ.1 τ.2 (W.P.angleInv u 0, W.P.angleInv u 1) := by
        simpa [u] using hSame
      have hCoord := h4c2c_p1p1Coord_of_same hSame'
      have hInI : AtlasInChart R.OY (R.Q 0 σ.1 σ.2 p.1) i := (Ls.2.2.2.2.2.2 p hp).1
      have hInJ' : AtlasInChart R.OY (R.Q 0 τ.1 τ.2 (W.P.angleInv u 0, W.P.angleInv u 1)) j :=
        (Lt.2.2.2.2.2.2 ((W.P.angleInv u 0, W.P.angleInv u 1), p.2)
          ⟨by simpa [h4c2c_fin2_eta] using hvt, hp.2⟩).1
      have hInJ : AtlasInChart R.OY (R.Q 0 σ.1 σ.2 p.1) j :=
        (h4c2c_atlasSame_trans hAtR (hSkyR.1 σ.1 σ.2 _ τ.1 τ.2 _ hSame')
          (h4c2c_atlasInChart_same hInJ')).1
      exact ⟨(hModR_dom i p.1 p.2).mpr ⟨hp.2, hInI⟩, hCoord.1, hCoord.2.1, hInI, hInJ,
        (hSkyPhaseR σ.1 σ.2 p.1 p.2 hp.2).2.1 i j hInI hInJ,
        (hModR_dom j _ p.2).mpr ⟨hp.2, by rw [hCoord.2.2]; exact hInJ'⟩⟩
    · intro p hp
      have hAng := hAngle_eq (![p.1.1, p.1.2]) hp.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hAng
      have hSame := h4c2c_p1p1Same_p1p1Coord (q := p.1) hAng.1 hAng.2.1
      have hInJ : AtlasInChart R.OY (R.Q 0 τ.1 τ.2 p.1) j := (Lt.2.2.2.2.2.2 p hp).1
      have hInI' : AtlasInChart R.OY (R.Q 0 σ.1 σ.2 (p1p1Coord τ σ p.1)) i := by
        rw [hAng.2.2]
        exact (Ls.2.2.2.2.2.2 ((W.P.angle ![p.1.1, p.1.2] 0, W.P.angle ![p.1.1, p.1.2] 1), p.2)
          ⟨by simpa [h4c2c_fin2_eta] using hMap hp.1, hp.2⟩).1
      have hInI : AtlasInChart R.OY (R.Q 0 τ.1 τ.2 p.1) i :=
        (h4c2c_atlasSame_trans hAtR (hSkyR.1 τ.1 τ.2 _ σ.1 σ.2 _ hSame)
          (h4c2c_atlasInChart_same hInI')).1
      exact ⟨(hModR_dom j p.1 p.2).mpr ⟨hp.2, hInJ⟩, hAng.1, hAng.2.1, hInJ, hInI,
        (hSkyPhaseR τ.1 τ.2 p.1 p.2 hp.2).2.1 j i hInJ hInI,
        (hModR_dom i _ p.2).mpr ⟨hp.2, hInI'⟩⟩
    · intro p hp
      have hAng := hAngle_eq (![p.1.1, p.1.2]) hp.1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hAng
      refine ⟨?_, hp.2⟩
      change (![(p1p1Coord τ σ p.1).1, (p1p1Coord τ σ p.1).2] : H3ModQ) ∈ Vs
      rw [hAng.2.2]
      simpa [h4c2c_fin2_eta] using hMap hp.1
  have hf_ana : opModIsAnalytic 0 (h1SymbolCone Vt) (R.tauMod 0 j i v.val) :=
    (hModR_tau j i _ _ hOv_ji).2.2.2 0 v.val v.property
  refine ⟨hf_ana, ?_⟩
  have hAng_eq_q := hAngle_eq q (by
    have hq' : (![pt.1.1, pt.1.2] : H3ModQ) = q := by
      rw [hpt]; ext a; fin_cases a <;> rfl
    rw [← hq']; exact ht.1)
  have Lt0 : OpModDomLiftsInto R 0 j Ut (h1SymbolCone Vt) := Lt
  have hCR_ang :
      h1GermAngularReadV1 (CR.line W.t) 0 W.target_base pt
        ⟨W.in_target (hVt ht.1), ht.2⟩
        (W.target_index ▸ Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt0, ht, ⟨R.tauMod 0 j i v.val, hf_ana⟩⟩) =
      R.rootTrans j i 0 τ.1 τ.2 (q 0, q 1) *
        h1GermAngularReadV1 (CR.line W.s) 0 W.source_base ps
          ⟨(hVs hs.1).2, hs.2⟩
          (W.source_index ▸ Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩) := by
    have haux : ∀ (j0 i0 : Fin n) (hT : CR.index W.t = j0) (hS : CR.index W.s = i0)
        (hov : OpModOvPair R 0 j0 i0 (h1SymbolCone Vs) (h1SymbolCone Vt))
        (La : OpModDomLiftsInto R 0 j0 Ut (h1SymbolCone Vt))
        (Lb : OpModDomLiftsInto R 0 i0 Us (h1SymbolCone Vs))
        (hf0 : opModIsAnalytic 0 (h1SymbolCone Vt) (R.tauMod 0 j0 i0 v.val))
        (hpt0 : p1p1Coord (R.modPatch j0) (R.modPatch i0) pt.1 = ps.1),
        h1GermAngularReadV1 (CR.line W.t) 0 W.target_base pt
          ⟨W.in_target (hVt ht.1), ht.2⟩
          (hT ▸ Quot.mk _ ⟨Ut, h1SymbolCone Vt, La, ht, ⟨R.tauMod 0 j0 i0 v.val, hf0⟩⟩) =
        R.rootTrans j0 i0 0 (R.modPatch j0).1 (R.modPatch j0).2 pt.1 *
          h1GermAngularReadV1 (CR.line W.s) 0 W.source_base ps
            ⟨(hVs hs.1).2, hs.2⟩
            (hS ▸ Quot.mk _ ⟨Us, h1SymbolCone Vs, Lb, hs, v⟩) := by
      intro j0 i0 hT hS hov La Lb hf0 hpt0
      subst hT hS
      exact CR.angular W.t W.s 0 W.target_base W.source_base Ut Us
        (h1SymbolCone Vt) (h1SymbolCone Vs) hov La Lb
        (fun x hx => ⟨W.in_target (hVt hx.1), hx.2⟩)
        (fun x hx => ⟨(hVs hx.1).2, hx.2⟩)
        pt ps hpt0 ht hs ⟨W.in_target (hVt ht.1), ht.2⟩ ⟨(hVs hs.1).2, hs.2⟩ v hf0
    simpa [hpt, τ] using haux j i W.target_index W.source_index hOv_ji Lt0 Ls hf_ana
      (by simp [hpt, hps, τ, σ, hAng_eq_q.2.2])
  have hCF_eq : W.contactFactor q = R.rootTrans j i 0 τ.1 τ.2 (q 0, q 1) := by
    have hmem_ov : ((q 0, q 1), (1 : ℂ)) ∈ opModDomOv R 0 j i :=
      hOv_ji.2.2.2.2.2.1 ⟨by
        have hq' : (![pt.1.1, pt.1.2] : H3ModQ) = q := by
          rw [hpt]; ext a; fin_cases a <;> rfl
        have : (![(q 0, q 1).1, (q 0, q 1).2] : H3ModQ) = q := by ext a; fin_cases a <;> rfl
        rw [this, ← hq']; exact ht.1, one_ne_zero⟩
    have hSkyCoc := hModR_skyCoc j i _ hmem_ov
    set y_t := atlasCoord R.phiY (R.Q 0 τ.1 τ.2 (q 0, q 1)) j
    set y_s := atlasCoord R.phiY (R.Q 0 σ.1 σ.2 (W.P.angle q 0, W.P.angle q 1)) i
    have hInJ : AtlasInChart R.OY (R.Q 0 τ.1 τ.2 (q 0, q 1)) j :=
      ((hModR_dom j (q 0, q 1) 1).mp hmem_ov.1).2
    have hInI : AtlasInChart R.OY (R.Q 0 σ.1 σ.2 (W.P.angle q 0, W.P.angle q 1)) i :=
      (Ls.2.2.2.2.2.2 ps hs).1 |> fun h => by rwa [hps] at h
    have hSameQ : AtlasSame R.OY R.phiY (R.Q 0 τ.1 τ.2 (q 0, q 1))
        (R.Q 0 σ.1 σ.2 (W.P.angle q 0, W.P.angle q 1)) := by
      have := hSkyR.1 τ.1 τ.2 (q 0, q 1) σ.1 σ.2 (p1p1Coord τ σ (q 0, q 1))
        (h4c2c_p1p1Same_p1p1Coord hAng_eq_q.1 hAng_eq_q.2.1)
      rwa [hAng_eq_q.2.2] at this
    have hy_tr := h4c2c_atlasSame_trans hAtR
      (h4c2c_atlasSame_symm hAtR (h4c2c_atlasInChart_same hInJ))
      (h4c2c_atlasSame_trans hAtR hSameQ (h4c2c_atlasInChart_same hInI))
    have hc_prod : R.cY i j y_s * R.cY j i y_t = 1 := by
      have h1 := hConR.1.2.2 j i j y_t hy_tr.1 (hAtR.2.2.2.2.1 j i hy_tr.1)
      have h2 : R.cY j j y_t = 1 := hConR.1.2.1 j y_t ((hAtR.2.1 j i).2 hy_tr.1)
      rw [hy_tr.2, h2] at h1
      exact h1
    have hSk_i_ne : R.skyFrame 0 i (W.P.angle q 0, W.P.angle q 1) ≠ 0 :=
      (hModR_sky i ((W.P.angle q 0, W.P.angle q 1), 1)
        ((hModR_dom i _ 1).mpr ⟨one_ne_zero, hInI⟩)).2
    have hSkyCoc' : R.cY j i y_t * R.skyFrame 0 j (q 0, q 1) =
        R.rootTrans j i 0 τ.1 τ.2 (q 0, q 1) * R.skyFrame 0 i (W.P.angle q 0, W.P.angle q 1) := by
      simpa [y_t, τ, σ, hAng_eq_q.2.2] using hSkyCoc
    have hinv_c : (R.cY i j y_s)⁻¹ = R.cY j i y_t :=
      inv_eq_of_mul_eq_one_right hc_prod
    simp only [H4RootedPhysicalSliceWindowV1.contactFactor, h4IdOpComparison, idCalibratedAffineHom,
      opToCalibratedAffine]
    change (R.cY i j y_s)⁻¹ * R.skyFrame 0 j (q 0, q 1) /
        R.skyFrame 0 i (W.P.angle q 0, W.P.angle q 1) = R.rootTrans j i 0 τ.1 τ.2 (q 0, q 1)
    rw [hinv_c, hSkyCoc', mul_div_cancel_right₀ _ hSk_i_ne]
  have hSingleT :
      h1GermAngularReadV1 (h4SingleRootSliceLineV1 CR W.target_base W.target_index)
        0 (Set.mem_singleton _) pt ⟨W.in_target (hVt ht.1), ht.2⟩
        (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨R.tauMod 0 j i v.val, hf_ana⟩⟩) =
      h1GermAngularReadV1 (CR.line W.t) 0 W.target_base pt ⟨W.in_target (hVt ht.1), ht.2⟩
        (W.target_index ▸ Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt0, ht, ⟨R.tauMod 0 j i v.val, hf_ana⟩⟩) :=
    h4c2c_singleLine_angular_eq CR W.target_base W.target_index _ _
  have hSingleS :
      h1GermAngularReadV1 (h4SingleRootSliceLineV1 CR W.source_base W.source_index)
        0 (Set.mem_singleton _) ps ⟨(hVs hs.1).2, hs.2⟩
        (Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩) =
      h1GermAngularReadV1 (CR.line W.s) 0 W.source_base ps ⟨(hVs hs.1).2, hs.2⟩
        (W.source_index ▸ Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩) :=
    h4c2c_singleLine_angular_eq CR W.source_base W.source_index _ _
  have hSlit1 :
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 CR W.target_base W.target_index)
        0 (Set.mem_singleton _) (CR.flat 0) It zt ⟨W.in_target (hVt ht.1), ht.2⟩
        (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨R.tauMod 0 j i v.val, hf_ana⟩⟩) *
        h1ProjectiveFlatReadV1 (CR.flat 0) Is zs =
      ((R.coneFrame 0 / R.coneFrame 0) * W.contactFactor q) *
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 CR W.source_base W.source_index)
          0 (Set.mem_singleton _) (CR.flat 0) Is zs ⟨(hVs hs.1).2, hs.2⟩
          (Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩) *
        h1ProjectiveFlatReadV1 (CR.flat 0) It zt := by
    simp only [h1GermSlitReadV1, div_self hCone0_ne, one_mul]
    rw [hSingleT, hSingleS, hCR_ang, hCF_eq]
    ring
  refine ⟨hSlit1, ?_⟩
  intro hSrc
  have hνs_ne : h1ProjectiveFlatReadV1 (CR.flat 0) Is zs ≠ 0 :=
    h4c2c_flat_read_ne_zero (CR.flat_iso 0 ⟨W.s, W.source_base⟩) hzs
  have hSk_i_ne : R.skyFrame 0 i (W.P.angle q 0, W.P.angle q 1) ≠ 0 :=
    (hModR_sky i ((W.P.angle q 0, W.P.angle q 1), 1)
      ((hModR_dom i _ 1).mpr ⟨one_ne_zero, by
        have := (Ls.2.2.2.2.2.2 ps hs).1; rwa [hps] at this⟩)).2
  rw [hSrc] at hSlit1
  have h2 :
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 CR W.target_base W.target_index)
        0 (Set.mem_singleton _) (CR.flat 0) It zt ⟨W.in_target (hVt ht.1), ht.2⟩
        (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨R.tauMod 0 j i v.val, hf_ana⟩⟩) *
        h1ProjectiveFlatReadV1 (CR.flat 0) Is zs =
      ((R.cY i j (atlasCoord R.phiY
          (R.Q 0 (R.modPatch i).1 (R.modPatch i).2 ps.1) i))⁻¹ *
        (R.skyFrame 0 j pt.1 * R.coneFrame 0) *
        h1ProjectiveFlatReadV1 (CR.flat 0) It zt) *
        h1ProjectiveFlatReadV1 (CR.flat 0) Is zs := by
    rw [hSlit1]
    simp only [H4RootedPhysicalSliceWindowV1.contactFactor, h4IdOpComparison, idCalibratedAffineHom,
      opToCalibratedAffine, hps, hpt, div_self hCone0_ne, one_mul, id_eq]
    change (((R.cY i j (atlasCoord R.phiY (R.Q 0 σ.1 σ.2 (W.P.angle q 0, W.P.angle q 1)) i))⁻¹ *
        R.skyFrame 0 j (q 0, q 1) / R.skyFrame 0 i (W.P.angle q 0, W.P.angle q 1)) *
      (R.skyFrame 0 i (W.P.angle q 0, W.P.angle q 1) * R.coneFrame 0 *
        h1ProjectiveFlatReadV1 (CR.flat 0) Is zs) * h1ProjectiveFlatReadV1 (CR.flat 0) It zt) =
      ((R.cY i j (atlasCoord R.phiY (R.Q 0 σ.1 σ.2 (W.P.angle q 0, W.P.angle q 1)) i))⁻¹ *
        (R.skyFrame 0 j (q 0, q 1) * R.coneFrame 0) * h1ProjectiveFlatReadV1 (CR.flat 0) It zt) *
        h1ProjectiveFlatReadV1 (CR.flat 0) Is zs
    field_simp [hSk_i_ne]
  exact mul_right_cancel₀ hνs_ne h2

theorem S_h_4c2c_rooted_comparison_assembly_and_id_v1_v1
    (hH4a : T_h_4a_closed_star_and_contracts_v1)
    (hSheaf : T_h_4c2c_actual_slice_sheaf_module_maps_v1)
    (hSat : T_h_4c2c_independent_sky_saturated_refinement_v1) :
    T_h_4c2c_rooted_comparison_assembly_and_id_v1 :=
  ⟨fun hO1 hO2 hk hT hLoc1 hLoc2 hhF M =>
      h4c2c_clause1_assemble hSheaf hO1 hO2 hk hT hLoc1 hLoc2 hhF M,
    h4c2c_clause4 hSat hH4a⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
