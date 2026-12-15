module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_counit_on_designated_pairs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_unit_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_opposite_rooted_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_slit_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_model_module_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_all_designated_physical_hom_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1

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
private theorem slit_mark_at_scale_one
    (σ : P1P1Chart) (q : ℂ × ℂ) :
    let I : F1ConeCoverIdx := (σ,false)
    let z := f1SkyConeChartInv σ (q.1,q.2,1)
    z ∈ f1SkyConeSlitDom I ∧ h1RootOpMarkV1 I z = (q,1) := by
  intro I z
  have hSlot : f1SkyConeSlot σ z = 1 := by
    rcases σ with ⟨_ | _, _ | _⟩ <;> rfl
  have hNonzero : z ≠ 0 := by
    intro h0
    have he : f1SkyConeSlot σ 0 = 0 := by rcases σ with ⟨_ | _, _ | _⟩ <;> rfl
    rw [h0, he] at hSlot
    exact zero_ne_one hSlot
  have hQuadric : z.1 * z.2.2.2 = z.2.1 * z.2.2.1 := by
    rcases σ with ⟨_ | _, _ | _⟩ <;> simp [z,f1SkyConeChartInv] <;> ring
  refine ⟨⟨⟨hNonzero,hQuadric⟩,?_⟩,?_⟩
  · change f1SkyConeSlot σ z ∈ f1SlitPlane false
    rw [hSlot]
    norm_num [f1SlitPlane]
  · rcases σ with ⟨_ | _, _ | _⟩ <;>
      simp [I,z,f1SkyConeChartCoord,f1SkyConeChartInv,h1RootOpMarkV1,h1FrameConePointV1]

private theorem transport_compatible_module_lift
    {ι : Type} {O : IndependentOperatorTuple ι} {x y : MPt} {i j : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hxy : x = y) (hij : i = j) (h : OpModDomLiftsInto O y j U W) :
    OpModDomLiftsInto O x i U W := by
  subst x
  subst i
  exact h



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

private lemma ar_atlasHolAt_inChart {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {g : E → ι × (Fin 5 → ℂ)} {x₀ : E} {k i : ι}
    (hk : IsAtlasHolAt O φ g x₀ k) (hi : AtlasInChart O (g x₀) i) :
    IsAtlasHolAt O φ g x₀ i := by
  have hki := ar_atlasCoord_overlap hAt hk.1.self_of_nhds hi
  have hevO : ∀ᶠ x in 𝓝 x₀, atlasCoord φ (g x) k ∈ O k i :=
    hk.2.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki.1)
  refine ⟨?_, ?_⟩
  · filter_upwards [hk.1, hevO] with x h1 h2
    exact (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 h1 h2).1
  · have hEq : (fun x => atlasCoord φ (g x) i) =ᶠ[𝓝 x₀] fun x => φ k i (atlasCoord φ (g x) k) := by
      filter_upwards [hk.1, hevO] with x h1 h2
      exact (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 h1 h2).2.symm
    have hComp : DifferentiableAt ℂ (fun x => φ k i (atlasCoord φ (g x) k)) x₀ := by
      simpa only [Function.comp_def] using
        (((hAt.2.2.2.1 k i) _ hki.1).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki.1)).comp x₀ hk.2
    exact hComp.congr_of_eventuallyEq hEq

private theorem h4c2_f1PhaseToContact_contactToPhase_roundtrip (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c2_f1PhaseToContact_smul_roundtrip (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h4c2_f1ContactToPhase_smul_roundtrip (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private lemma h4c2_continuousOn_f1PhaseToContact_roundtrip :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  fin_cases i
  · change ContinuousAt (fun x : F1PhasePt => x.1 0) q
    exact ((continuous_apply 0).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.1 1) q
    exact ((continuous_apply 1).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.1 2) q
    exact ((continuous_apply 2).comp continuous_fst).continuousAt

private lemma h4c2_continuous_f1ContactToPhase_roundtrip :
    Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.1 0); exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 1); exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 4); exact (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.2); exact continuous_snd
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 2)
      exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 3)
      exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private theorem phase_contact_map_smul {ι κ : Type} {O : IndependentOperatorTuple ι}
    {h : CalibratedAffineHom ι κ} {i : ι} {j : κ} (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    opCompPhaseMap O h i j (q.1,c • q.2) =
      ((opCompPhaseMap O h i j q).1,c • (opCompPhaseMap O h i j q).2) := by
  simp only [opCompPhaseMap,h4c2_f1PhaseToContact_smul_roundtrip _ hc,
    h4c2_f1ContactToPhase_smul_roundtrip,Pi.smul_apply,smul_eq_mul]
  congr 1
  ring


/-- Continuity on the actual phase domain of a selected affine arrow.
Both calculations stay in its specified source and target charts. -/
private theorem selected_affine_phase_continuous
    {ι κ : Type} {Lam : ℂ} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hh : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    (hSrc : ∀ i j, ∀ q ∈ opCompDtgt O1 O2 h i j,
      atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i)
    (i : ι) (j : κ) :
    ContinuousOn (opCompPhaseMap O1 h i j) (opCompDtgt O1 O2 h i j) := by
  have hAt1 := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt2 := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hFwd := hh.2.2.2.2.2.1
  obtain ⟨_,_,_,_,hVt,_,hBack,_,hForward,hDiff,_⟩ := hh
  let A := opCompDtgt O1 O2 h i j
  let B := {y ∈ h.Vtgt j | AtlasInChart O1.OY (h.fInv (j,y)) i}
  let H := fun y => atlasCoord O1.phiY (h.fInv (j,y)) i
  have hPtc : ContinuousOn f1PhaseToContact A :=
    h4c2_continuousOn_f1PhaseToContact_roundtrip.mono fun q hq => (hO2.2.2.2.2.1 j).1 hq.1
  have hH : ContinuousOn H B := by
    intro y hy
    obtain ⟨i',hAn⟩ := hBack.2 (j,y) hy.1
    exact (ar_atlasHolAt_inChart hAt1 hAn hy.2).2.continuousAt.continuousWithinAt
  have hC := hH.comp hPtc (fun q hq => ⟨hq.2.1,hq.2.2.1⟩)
  have hImg : Set.MapsTo (fun q => H (f1PhaseToContact q)) A
      {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i,y)) j} := by
    intro q hq
    let z := f1PhaseToContact q
    let y := H z
    have hZ : z ∈ h.Vtgt j := hq.2.1
    have hY : y ∈ h.Vsrc i := hSrc i j q hq
    have hFI : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j,z) (i,y) :=
      ⟨(j,z),ar_atlasSame_refl hAt2 ((hVt.1 j).2 hZ),hZ,⟨hq.2.2.1,rfl⟩⟩
    obtain ⟨p,hP,hPV,hF⟩ := hForward _ _ hFI
    have hSame := hFwd.1 (i,y) p hY hPV hP
    exact ⟨hY,(ar_atlasSame_trans hAt2 hSame hF).1⟩
  have hMult := (hDiff i j).1.continuousOn.comp hC hImg
  have hTime : Continuous (fun q : F1PhasePt => q.2 0) := (continuous_apply 0).comp continuous_snd
  exact h4c2_continuous_f1ContactToPhase_roundtrip.continuousOn.comp
    (hC.prodMk (hMult.mul hTime.continuousOn)) (fun _ _ => Set.mem_univ _)


private lemma h4b2_exists_h3Tube_subset {U : Set F1PhasePt} (hOpen : IsOpen U) (hCon : f1IsConic U)
    {q0 : H3ModQ} (hMem : (![0, q0 0, q0 1], ![1, 0, 0]) ∈ U) :
    ∃ δ rZ rTh : ℝ, 0 < δ ∧ 0 < rZ ∧ 0 < rTh ∧ h3Tube (Metric.ball q0 δ) rZ rTh ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOpen _ hMem
  refine ⟨ε, ε, ε, hε, hε, hε, fun q hq => ?_⟩
  have hp0 : q.2 0 ≠ 0 := hq.1
  have hscale : ((q.2 0)⁻¹ • q.2) = ![1, q.2 1 / q.2 0, q.2 2 / q.2 0] := by
    ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, hp0]
  have hmem1 : (q.1, (q.2 0)⁻¹ • q.2) ∈ Metric.ball ((![0, q0 0, q0 1], ![1, 0, 0]) : F1PhasePt) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_pi_lt_iff hε]
      intro i; fin_cases i
      · simpa [dist_zero_right] using hq.2.2.1
      · have hq0 := Metric.mem_ball.mp hq.2.1
        rw [dist_pi_lt_iff hε] at hq0
        simpa [h3BaseQ] using hq0 0
      · have hq0 := Metric.mem_ball.mp hq.2.1
        rw [dist_pi_lt_iff hε] at hq0
        simpa [h3BaseQ] using hq0 1
    · rw [hscale, dist_pi_lt_iff hε]
      intro i; fin_cases i
      · simpa using hε
      · simpa [dist_zero_right] using hq.2.2.2.1
      · simpa [dist_zero_right] using hq.2.2.2.2
  have hU1 : (q.1, (q.2 0)⁻¹ • q.2) ∈ U := hball hmem1
  have hU2 := hCon _ hU1 (q.2 0) hp0
  simpa [smul_smul, mul_inv_cancel₀ hp0, one_smul] using hU2


/-- Restrict the chosen standardization without changing its operator
maps. The new physical parent is precisely the image of the small tube
as read through the original phase inverse. -/
private theorem common_local_standard_tube
    {V : Set H3ModQ} {rZ rTh : ℝ} {phase : F1PhasePt → F1PhasePt}
    (S : H1ChosenStraighteningPhaseInverseV1 V rZ rTh phase)
    {U T : Set F1PhasePt} {phi psi : F1PhasePt → F1PhasePt}
    (hTo : IsOpen T) (hTc : f1IsConic T)
    (hMpsi : Set.MapsTo psi U T)
    (hID : ∀ q ∈ U, phi (psi q) = q)
    (hPhiCont : ContinuousOn phi T)
    (hPhiScale : ∀ q ∈ T, ∀ c : ℂ, c ≠ 0 → phi (q.1,c • q.2) = ((phi q).1,c • (phi q).2))
    {D : Set F1PhasePt}
    (hDopen : IsOpen D) (hDconic : f1IsConic D) (hDsub : D ⊆ h3Tube V rZ rTh)
    (hMapStd : Set.MapsTo phase D U) :
    let U' := S.U ∩ S.inv ⁻¹' D
    let T' := T ∩ phi ⁻¹' U'
    IsOpen U' ∧ f1IsConic U' ∧ U' ⊆ U ∧
    IsOpen T' ∧ f1IsConic T' ∧ T' ⊆ T ∧
    Set.MapsTo phase D U' ∧ Set.MapsTo S.inv U' D ∧
    Set.MapsTo phi T' U' ∧ Set.MapsTo psi U' T' := by
  intro U' T'
  have hU'o : IsOpen U' := S.analytic.continuousOn.isOpen_inter_preimage S.open_U hDopen
  have hU'c : f1IsConic U' := by
    intro q hq c hc
    refine ⟨S.conic_U q hq.1 c hc,?_⟩
    change S.inv (q.1,c • q.2) ∈ D
    rw [S.homogeneous q hq.1 c hc]
    exact hDconic _ hq.2 c hc
  have hU'U : U' ⊆ U := by
    intro q hq
    rw [← S.right_inv q hq.1]
    exact hMapStd hq.2
  have hT'o : IsOpen T' := hPhiCont.isOpen_inter_preimage hTo hU'o
  have hT'c : f1IsConic T' := by
    intro q hq c hc
    refine ⟨hTc q hq.1 c hc,?_⟩
    change phi (q.1,c • q.2) ∈ U'
    rw [hPhiScale q hq.1 c hc]
    exact hU'c _ hq.2 c hc
  have hStdD : Set.MapsTo phase D U' := by
    intro p hp
    refine ⟨S.into_U (hDsub hp),?_⟩
    change S.inv (phase p) ∈ D
    rw [S.left_inv p (hDsub hp)]
    exact hp
  refine ⟨hU'o,hU'c,hU'U,hT'o,hT'c,Set.inter_subset_left,hStdD,
    fun _ hq => hq.2,fun _ hq => hq.2,?_⟩
  intro q hq
  refine ⟨hMpsi (hU'U hq),?_⟩
  change phi (psi q) ∈ U'
  rw [hID q (hU'U hq)]
  exact hq

private theorem h4c2_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} :=
    hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have h4 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} :=
    ((((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have h5 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh} :=
    ((((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ({q | q.2 0 ≠ 0} ∩ {q | h3BaseQ q ∈ V}) ∩
      ({q | ‖q.1 0‖ < rZ} ∩ ({q | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} ∩
        {q | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh})) := by
    ext q; simp [h3Tube]; tauto
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private theorem h4c2_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private theorem h4c2_axis_in_h3Tube {V : Set H3ModQ} {rZ rTh : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (ht : t ≠ 0) (hZ : 0 < rZ) (hTh : 0 < rTh) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube V rZ rTh := by
  simp [h3Tube,h1ChosenStraighteningAxisV1,ht,hZ,hTh,show ![q 0,q 1] = q by
    funext j; fin_cases j <;> rfl,h3BaseQ,hq]

/-- Use a scale-one anchor to shrink the actual standard tube to a ball
in any compatible angle window and any compatible physical cone. -/
private theorem restrict_standard_tube_at_root
    {V V₀ : Set H3ModQ} {rZ rTh : ℝ} {phase : F1PhasePt → F1PhasePt}
    {U : Set F1PhasePt}
    (hV : IsOpen V) (hV₀ : IsOpen V₀) (hU : IsOpen U) (hUc : f1IsConic U)
    (hZ : 0 < rZ) (hTh : 0 < rTh)
    (hPhase : ContinuousOn phase (h3Tube V rZ rTh))
    (hScale : ∀ q ∈ h3Tube V rZ rTh, ∀ c : ℂ, c ≠ 0 →
      phase (q.1,c • q.2) = ((phase q).1,c • (phase q).2))
    {q : H3ModQ} (hQ : q ∈ V ∩ V₀)
    (hCenter : phase (h1ChosenStraighteningAxisV1 q 1) ∈ U) :
    ∃ δ sZ sTh : ℝ, 0 < δ ∧ 0 < sZ ∧ sZ ≤ rZ ∧ 0 < sTh ∧ sTh ≤ rTh ∧
      Metric.ball q δ ⊆ V ∩ V₀ ∧ Set.MapsTo phase (h3Tube (Metric.ball q δ) sZ sTh) U := by
  let C := h3Tube (V ∩ V₀) rZ rTh
  let D := C ∩ phase ⁻¹' U
  have hCo := h4c2_isOpen_h3Tube (hV.inter hV₀) rZ rTh
  have hCc := h4c2_isConic_h3Tube (V ∩ V₀) rZ rTh
  have hCS : C ⊆ h3Tube V rZ rTh := fun _ hp =>
    ⟨hp.1,hp.2.1.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2⟩
  have hDo : IsOpen D := (hPhase.mono hCS).isOpen_inter_preimage hCo hU
  have hDc : f1IsConic D := by
    intro p hp c hc
    refine ⟨hCc p hp.1 c hc,?_⟩
    change phase (p.1,c • p.2) ∈ U
    rw [hScale p (hCS hp.1) c hc]
    exact hUc _ hp.2 c hc
  have hAnchor : h1ChosenStraighteningAxisV1 q 1 ∈ D :=
    ⟨h4c2_axis_in_h3Tube hQ one_ne_zero hZ hTh,hCenter⟩
  obtain ⟨δ,tZ,tTh,hδ,htZ,htTh,hN⟩ := h4b2_exists_h3Tube_subset hDo hDc hAnchor
  let sZ := min rZ tZ
  let sTh := min rTh tTh
  have hsZ : 0 < sZ := lt_min hZ htZ
  have hsTh : 0 < sTh := lt_min hTh htTh
  have hD : h3Tube (Metric.ball q δ) sZ sTh ⊆ D := fun _ hp =>
    hN ⟨hp.1,hp.2.1,lt_of_lt_of_le hp.2.2.1 (min_le_right _ _),
      lt_of_lt_of_le hp.2.2.2.1 (min_le_right _ _),lt_of_lt_of_le hp.2.2.2.2 (min_le_right _ _)⟩
  refine ⟨δ,sZ,sTh,hδ,hsZ,min_le_left _ _,hsTh,min_le_left _ _,?_,fun _ hp => (hD hp).2⟩
  intro y hy
  have hAxis := (hD (h4c2_axis_in_h3Tube hy one_ne_zero hsZ hsTh)).1.2.1
  simpa [h1ChosenStraighteningAxisV1,h3BaseQ,show ![y 0,y 1] = y by
    funext j; fin_cases j <;> rfl] using hAxis


/-- The marked module cone of each actual target parent carries its own
physical lift on the original full operator chart, at every nonzero scale. -/
private theorem actual_target_module_lift
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    (P : H4FinitePhysicalParentV1 O1 O2 h k)
    {V : Set H3ModQ} (hV : IsOpen V) (hSub : V ⊆ P.target)
    (hU : IsOpen (O2.UOp P.j)) (hC : f1IsConic (O2.UOp P.j)) :
    OpModDomLiftsInto O2 (h.base 0) P.j (O2.UOp P.j) (h1SymbolCone V) := by
  have hW : IsOpen (h1SymbolCone V) :=
    (hV.preimage (continuous_pi fun j => by
      fin_cases j
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)
  have hT := P.spec.2.2.2.2.1
  have hIn (z : (ℂ × ℂ) × ℂ) (hz : z ∈ h1SymbolCone V) :
      z ∈ h4ModTgtAtV1 O1 O2 h 0 P.i P.j :=
    hT ⟨hSub hz.1,hz.2⟩
  refine ⟨hU,hC,Set.Subset.rfl,hW,fun z hz => ⟨hz.2,fun c hc => ⟨hz.1,mul_ne_zero hc hz.2⟩⟩,
    fun z hz => (hIn z hz).1.1,?_⟩
  intro z hz
  exact ⟨(hIn z hz).1.2.1,(hIn z hz).1.2.2.1⟩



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

/-- Once a physical standard phase carries the model axis into a conic
neighbourhood, every actual nonzero lift over that same angle is in it. -/
private theorem model_axis_gives_physical_lifts
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {V : Set H3ModQ} {rZ rTh : ℝ} {phase : F1PhasePt → F1PhasePt} {U : Set F1PhasePt}
    (hC : f1IsConic U) (hZ : 0 < rZ) (hTh : 0 < rTh)
    (hMap : Set.MapsTo phase (h3Tube V rZ rTh) U)
    (hAxis :
      ∀ q ∈ V, ∃ t : ℂ, t ≠ 0 ∧
        phase (h1ChosenStraighteningAxisV1 q 1) =
          f1ContactToPhase (atlasCoord O.phiY
            (O.Q x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1)) i) t) :
    ∀ p ∈ h1SymbolCone V, h1SymbolSkyLift O x i p ∈ U := by
  intro p hp
  let q : H3ModQ := ![p.1.1,p.1.2]
  obtain ⟨t,ht,he⟩ := hAxis q hp.1
  let y := atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1)) i
  have h0 : f1ContactToPhase y t ∈ U :=
    he ▸ hMap (h4c2_axis_in_h3Tube (q := q) hp.1 one_ne_zero hZ hTh)
  have h1 := hC _ h0 (p.2 / t) (div_ne_zero hp.2 ht)
  change f1ContactToPhase y p.2 ∈ U
  simpa only [h4c2_f1ContactToPhase_smul_roundtrip,div_mul_cancel₀ _ ht] using h1


/-- The composite of two actual local module maps uses the same acting
operators on the common module windows. -/
private theorem compose_module_semi
    {Us Ut : Set F1PhasePt} {Ws Wt Wv : Set ((ℂ × ℂ) × ℂ)}
    {A B C : F1ZSym → OpModSec → OpModSec}
    {k l : F1ZSym → F1ZSym} {F G : OpModSec → OpModSec}
    (hk : ∀ m Q, f1ZIsAnalytic m Us Q → f1ZIsAnalytic m Ut (k Q))
    (hA : ∀ m d P v, f1ZIsAnalytic m Us P → opModIsAnalytic d Ws v →
      opModIsAnalytic (m+d) Ws (A P v))
    (hB : ∀ m d P v, f1ZIsAnalytic m Ut P → opModIsAnalytic d Wt v →
      opModIsAnalytic (m+d) Wt (B P v))
    (hPlusS : ∀ d v w, opModIsAnalytic d Ws v → opModIsAnalytic d Ws w →
      opModIsAnalytic d Ws (opModAdd v w))
    (hPlusT : ∀ d v w, opModIsAnalytic d Wt v → opModIsAnalytic d Wt w →
      opModIsAnalytic d Wt (opModAdd v w))
    (hF : h4IsOpModSemiOn Us Ws Wt A B k F)
    (hG : h4IsOpModSemiOn Ut Wt Wv B C l G) :
    h4IsOpModSemiOn Us Ws Wv A C (l ∘ k) (G ∘ F) := by
  obtain ⟨hFcon,hFadd,hFsmul,hFan,hFact⟩ := hF
  obtain ⟨hGcon,hGadd,hGsmul,hGan,hGact⟩ := hG
  refine ⟨fun d v w hv hw he =>
    hGcon d (F v) (F w) (hFan d v hv) (hFan d w hw) (hFcon d v w hv hw he),
    ?_,?_,fun d v hv => hGan d (F v) (hFan d v hv),?_⟩
  · intro d v w hv hw
    have hv' := hFan d v hv
    have hw' := hFan d w hw
    have he := hGcon d _ _ (hFan d _ (hPlusS d v w hv hw)) (hPlusT d _ _ hv' hw') (hFadd d v w hv hw)
    have hR := hGadd d (F v) (F w) hv' hw'
    exact fun n p hp => (he n p hp).trans (hR n p hp)
  · intro d a v hv
    have hv' := hFan d v hv
    have he := hGcon d _ _ (hFan d _ (h4c2_opModIsAnalytic_smul a hv))
      (h4c2_opModIsAnalytic_smul a hv') (hFsmul d a v hv)
    have hR := hGsmul d a (F v) hv'
    exact fun n p hp => (he n p hp).trans (hR n p hp)
  · intro m d P v hP hv
    have hP' := hk m P hP
    have hv' := hFan d v hv
    have he := hGcon (m+d) _ _ (hFan (m+d) _ (hA m d P v hP hv))
      (hB m d (k P) (F v) hP' hv') (hFact m d P v hP hv)
    have hR := hGact m d (k P) (F v) hP' hv'
    exact fun n p hp => (he n p hp).trans (hR n p hp)



/-- On the same chosen rooted windows, the glued table has the
linearity of its actual normalized local representative and the
semilinearity of its actual acting quantization. -/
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

private theorem chosen_module_at_mark {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleAtV2 O 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hMod,_⟩ := hO
  obtain ⟨W,hW,_,hStd,_⟩ := hMod
  exact hStd 0 (mem_of_mem_nhds hW)

private def rebase_same_standard
    {ι : Type} {O : IndependentOperatorTuple ι} {x y : MPt} {i j : ι}
    {V : Set H3ModQ} {phase phaseInv : F1PhasePt → F1PhasePt} {iso inv : OpModSec → OpModSec}
    (hx : x = y) (hi : i = j) (A : H1RetainedPhysicalStraighteningV1 O x i V phase phaseInv iso inv) :
    H1RetainedPhysicalStraighteningV1 O y j V phase phaseInv iso inv := by
  subst y
  subst j
  exact A

private theorem actual_designated_counit_one_side
    (hOpp : T_h_4c2c_fixed_roundtrip_opposite_rooted_parents_v1)
    (hSlit : T_h_4c2c_fixed_roundtrip_slit_composition_v1)
    (hModel : T_h_4c2c_fixed_roundtrip_model_module_counit_v1)
    (hB2 : T_h_4b2a_linear_and_sheaf_mod_v1)
    {ι κ α β : Type} [Fintype α] [Fintype β] {Lam : ℂ}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
    {k : ι → κ → F1ZSym → F1ZSym} {l : κ → ι → F1ZSym → F1ZSym}
    {T : ι → ι → κ → κ → F1ZSym} {T' : κ → κ → ι → ι → F1ZSym}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hQh : h4c2cIsQuantizedOperatorArrow O1 O2 rho E phi psi h 1 k)
    (hQg : h4c2cIsQuantizedOperatorArrow O2 O1 rho E phi psi g 1 l)
    (hh : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    (hg : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O1) g)
    (hComp : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O1)
      (h4CompAffHom (opToCalibratedAffine O2) h g) (idCalibratedAffineHom (opToCalibratedAffine O1)))
    (h0 : h.base 0 = 0) (g0 : g.base 0 = 0)
    {keep1 : MPt → ι → H3ModQ → Prop} {keep2 : MPt → κ → H3ModQ → Prop}
    (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) keep1)
    (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => (0 : MPt)) keep2)
    (hN1 : h4RootSliceStandardAtV1 N1)
    (hTo : h4HasSliceGluedModuleMapsV1 O1 O2 h k T N1 (h0.symm ▸ N2))
    (hFrom : h4HasSliceGluedModuleMapsV1 O2 O1 g l T' N2 (g0.symm ▸ N1))
    (hAllBack : ∀ j i u, (u,(1 : ℂ)) ∈ h4ModTgtAtV1 O2 O1 g 0 j i →
      ∃ Q : H4FinitePhysicalParentV1 O2 O1 g l, Q.i = j ∧ Q.j = i ∧ Q.center = u)
    {W : ι → Set P9Pt} {Z : κ → Set P9Pt}
    (hW : IsAtlasNbhd O1.UY O1.OY O1.phiY W {p | ∃ a b z, p = O1.Q 0 a b z})
    (hZ : IsAtlasNbhd O2.UY O2.OY O2.phiY Z {p | ∃ a b z, p = O2.Q 0 a b z})
    (P : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) N1 (h0.symm ▸ N2))
    {y : H3ModQ} (hy : y ∈ P.window)
    {Ns Nt : Set H3ModQ} (hNs : IsOpen Ns) (hNt : IsOpen Nt)
    (hNsV : P.P.angle y ∈ Ns) (hNtV : y ∈ Nt)
    {Us Ut : Set F1PhasePt} {Ps : F1ZSym}
    (hUs : Us = h4RoundtripPhaseSideV1 O1 O2 h g W P.P.i P.P.j ∩
      opCompPhaseMap O2 g P.P.j P.P.i ⁻¹' h4RoundtripPhaseSideV1 O2 O1 g h Z P.P.j P.P.i)
    (hUt : Ut = h4RoundtripPhaseSideV1 O2 O1 g h Z P.P.j P.P.i ∩
      opCompPhaseMap O1 h P.P.i P.P.j ⁻¹' h4RoundtripPhaseSideV1 O1 O2 h g W P.P.i P.P.j)
    (hUso : IsOpen Us) (hUsc : f1IsConic Us) (hUsg : Us ⊆ opCompDtgt O2 O1 g P.P.j P.P.i)
    (hUto : IsOpen Ut) (hUtc : f1IsConic Ut) (hUth : Ut ⊆ opCompDtgt O1 O2 h P.P.i P.P.j)
    (hPsi : Set.MapsTo (opCompPhaseMap O2 g P.P.j P.P.i) Us Ut)
    (hID : ∀ q ∈ Us, opCompPhaseMap O1 h P.P.i P.P.j (opCompPhaseMap O2 g P.P.j P.P.i q) = q)
    (hPs : h4IsRoundtripUnitOnV1 Us (l P.P.j P.P.i ∘ k P.P.i P.P.j) Ps) :
    let FTo := Classical.choose (Classical.choose_spec hTo)
    let FFrom := Classical.choose (Classical.choose_spec hFrom)
    ∃ Vs Vt : Set H3ModQ,
      IsOpen Vs ∧ IsOpen Vt ∧ P.P.angle y ∈ Vs ∧ y ∈ Vt ∧ Vs ⊆ Ns ∧ Vt ⊆ Nt ∧
      Vs ⊆ P.P.source ∧ Vt ⊆ P.window ∧
      Set.MapsTo P.P.angle Vt Vs ∧ Set.MapsTo P.P.angleInv Vs Vt ∧
      ∀ d v, opModIsAnalytic d (h1SymbolCone Vs) v →
        opModEqOn (h1SymbolCone Vs)
          (FFrom P.P.j P.P.i (FTo P.P.i P.P.j v)) (O1.modAct 0 P.P.i Ps v) := by
  intro FTo FFrom
  obtain ⟨Q,hQi,hQj,hQc,hQs,hQt,V0s,V0t,hS0o,hT0o,hu0,hy0,hS0,hT0,
    hA0,hB0,hC0,hD0,hEQ,hEI,hRel⟩ :=
    hOpp O1 O2 h g k l hO1 hO2 hQh hQg hh hg hComp h0 g0 N1 N2 hAllBack W Z hW hZ
      P y hy Ns Nt hNs hNt hNsV hNtV
  have ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨S⟩,_⟩ := Q.P.spec
  let A := rebase_same_standard g0 hQj S
  let u := P.P.angle y
  let Φ := opCompPhaseMap O1 h P.P.i P.P.j
  let Ψ := opCompPhaseMap O2 g P.P.j P.P.i
  obtain ⟨hAng,_,_,hrZ,hrTh,_,hPhaseAna,_,hPhaseScale,_,hAxis,_⟩ := (show
    H1ChosenStraighteningV1 O1 0 P.P.i A.center A.angular A.rZ A.rTheta Q.P.phi2 A.straight Q.P.iso2 Q.P.iso2Inv
    from A.chosen)
  have huAng : u ∈ A.angular := A.contains (Q.in_parent (hS0 hu0).1.2)
  have axPhase (z : H3ModQ) (hz : z ∈ A.angular) :
      ∃ t : ℂ, t ≠ 0 ∧
        Q.P.phi2 (h1ChosenStraighteningAxisV1 z 1) =
          f1ContactToPhase (atlasCoord O1.phiY
            (O1.Q 0 (O1.modPatch P.P.i).1 (O1.modPatch P.P.i).2 (z 0,z 1)) P.P.i) t := by
    have hp : h1ChosenStraighteningAxisV1 z 1 ∈
        h3Tube A.angular A.rZ A.rTheta ∩ h3Lambda0Set :=
      ⟨h4c2_axis_in_h3Tube hz one_ne_zero hrZ hrTh,by
        simp [h1ChosenStraighteningAxisV1,h3Lambda0Set]⟩
    simpa [h1ChosenStraighteningAxisV1,h3BaseQ] using hAxis _ hp
  obtain ⟨a,ha,he⟩ := axPhase u huAng
  have hUanchor : Q.P.phi2 (h1ChosenStraighteningAxisV1 u 1) ∈ Us := by
    rw [he,hUs]
    exact ((hRel y hy0).2.2.2 a ha).1
  obtain ⟨δ,sZ,sTh,hδ,hz,hz_le,hθ,hθ_le,hBall,hCrop⟩ :=
    restrict_standard_tube_at_root hAng hS0o hUso hUsc hrZ hrTh hPhaseAna.continuousOn
      hPhaseScale ⟨huAng,hu0⟩ hUanchor
  let Vs := Metric.ball u δ
  let Vt := V0t ∩ P.P.angle ⁻¹' Vs
  let D := h3Tube Vs sZ sTh
  let U := A.phasePair.U ∩ A.phasePair.inv ⁻¹' D
  let V := Ut ∩ Φ ⁻¹' U
  have hVD : D ⊆ h3Tube A.angular A.rZ A.rTheta := fun _ hq =>
    ⟨hq.1,(hBall hq.2.1).1,lt_of_lt_of_le hq.2.2.1 hz_le,
      lt_of_lt_of_le hq.2.2.2.1 hθ_le,lt_of_lt_of_le hq.2.2.2.2 hθ_le⟩
  have hDo : IsOpen D := h4c2_isOpen_h3Tube Metric.isOpen_ball _ _
  have hDc : f1IsConic D := h4c2_isConic_h3Tube _ _ _
  have hCont := (selected_affine_phase_continuous hO1 hO2 hh hQh.2.2.2.2.1 P.P.i P.P.j).mono hUth
  obtain ⟨hUo,hUc,hUsub,hVo,hVc,hVsub,hPh,hPinv,hPhiU,hPsiV⟩ :=
    common_local_standard_tube A.phasePair hUto hUtc hPsi hID hCont
      (fun q _ c hc => phase_contact_map_smul q hc) hDo hDc hVD hCrop
  have hVS : Vs ⊆ V0s := fun _ hx => (hBall hx).2
  have hVT : Vt ⊆ V0t := Set.inter_subset_left
  have hPCont : ContinuousOn P.P.angle P.P.target := P.P.spec.2.2.2.2.2.1.continuousOn
  have hVtOpen : IsOpen Vt :=
    (hPCont.mono fun q hq => P.in_parent (hT0 hq).1.1).isOpen_inter_preimage hT0o Metric.isOpen_ball
  have huS : u ∈ Vs := Metric.mem_ball_self hδ
  have hyT : y ∈ Vt := ⟨hy0,huS⟩
  have hPa : Set.MapsTo P.P.angle Vt Vs := fun _ hq => hq.2
  have hPb : Set.MapsTo P.P.angleInv Vs Vt := by
    intro q hq
    refine ⟨hB0 (hVS hq),?_⟩
    change P.P.angle (P.P.angleInv q) ∈ Vs
    rw [(P.P.spec.2.2.2.2.2.2.2.2.1 q (hS0 (hVS hq)).1.1).2]
    exact hq
  have hQa : Set.MapsTo Q.P.angle Vs Vt := fun q hq => hEI (hVS hq) ▸ hPb hq
  have hQb : Set.MapsTo Q.P.angleInv Vt Vs := fun q hq => hEQ (hVT hq) ▸ hPa hq
  have hLs0' := actual_target_module_lift Q.P Metric.isOpen_ball
    (fun q hq => Q.in_parent (hS0 (hVS hq)).1.2)
    (hO1.1.1 Q.P.j).1 (hO1.1.1 Q.P.j).2
  have hLs0 : OpModDomLiftsInto O1 0 P.P.i (O1.UOp P.P.i) (h1SymbolCone Vs) := by
    simpa only [g0,hQj] using hLs0'
  have hLt0' := actual_target_module_lift P.P hVtOpen
    (fun q hq => P.in_parent (hT0 (hVT hq)).1.1)
    (hO2.1.1 P.P.j).1 (hO2.1.1 P.P.j).2
  have hLt0 := transport_compatible_module_lift h0.symm rfl hLt0'
  have hUChart : U ⊆ O1.UOp P.P.i := fun q hq => (hUsg (hUsub hq)).1
  have hVChart : V ⊆ O2.UOp P.P.j := fun q hq => (hUth (hVsub hq)).1
  have hSL := model_axis_gives_physical_lifts hUc hz hθ hPh
    (fun z hz => axPhase z (hBall hz).1)
  have hLs := module_lift_smaller_phase hLs0 Set.Subset.rfl Metric.isOpen_ball hUo hUc hUChart hSL
  have hLt : OpModDomLiftsInto O2 0 P.P.j V (h1SymbolCone Vt) := by
    apply module_lift_smaller_phase hLt0 Set.Subset.rfl hVtOpen hVo hVc hVChart
    intro p hp
    let z : H3ModQ := ![p.1.1,p.1.2]
    let w := P.P.angle z
    let xs := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch P.P.i).1 (O1.modPatch P.P.i).2 (w 0,w 1)) P.P.i
    let xt := atlasCoord O2.phiY (O2.Q 0 (O2.modPatch P.P.j).1 (O2.modPatch P.P.j).2 p.1) P.P.j
    have hRn := hRel z (hVT hp.1)
    let c := h.unit P.P.i P.P.j xs
    have hcn : c ≠ 0 := hRn.1
    have ht : c * p.2 ≠ 0 := mul_ne_zero hcn hp.2
    have hRt := hRn.2.2.2 (c * p.2) ht
    have hEval : Φ (f1ContactToPhase xt p.2) =
        f1ContactToPhase xs (c * p.2) := by
      simpa [Φ,xs,xt,z,w,c,← mul_assoc,inv_mul_cancel₀ hcn,one_mul] using hRt.2.2.1
    have hTphase : f1ContactToPhase xt p.2 ∈ Ut := by
      rw [hUt]
      simpa [Φ,xs,xt,z,w,c,← mul_assoc,inv_mul_cancel₀ hcn,one_mul] using hRt.2.1
    have hSphase : f1ContactToPhase xs (c * p.2) ∈ U :=
      hSL ((w 0,w 1),c*p.2) ⟨by
        have e : (![w 0,w 1] : H3ModQ) = w := by funext j; fin_cases j <;> rfl
        rw [e]
        exact hPa hp.1,ht⟩
    change f1ContactToPhase xt p.2 ∈ V
    refine ⟨hTphase,?_⟩
    change Φ (f1ContactToPhase xt p.2) ∈ U
    rw [hEval]
    exact hSphase
  have hPSource : Vs ⊆ P.P.source := fun _ hq => (hS0 (hVS hq)).1.1
  have hPTarget : Vt ⊆ P.window := fun _ hq => (hT0 (hVT hq)).1.1
  have hQSource : Vt ⊆ Q.P.source := fun _ hq => (hT0 (hVT hq)).1.2
  have hQTarget : Vs ⊆ Q.window := fun _ hq => (hS0 (hVS hq)).1.2
  have hUgood := hUsub.trans hUsg
  have hVgood := hVsub.trans hUth
  have hLsBack := transport_compatible_module_lift g0 hQj hLs
  have hLtBack := transport_compatible_module_lift rfl hQi hLt
  have hLtP := transport_compatible_module_lift h0 rfl hLt
  have hFwd0 := realized_table_semilinear hTo P Metric.isOpen_ball hPSource hVtOpen hPTarget
    hPa hPb hLs hLtP hVgood hPhiU
  have hBwd0 := realized_table_semilinear hFrom Q hVtOpen hQSource Metric.isOpen_ball hQTarget
    hQa hQb hLtBack hLsBack
    (show U ⊆ opCompDtgt O2 O1 g Q.P.i Q.P.j by simpa only [hQi,hQj] using hUgood)
    (show Set.MapsTo (opCompPhaseMap O2 g Q.P.i Q.P.j) U V by simpa only [hQi,hQj] using hPsiV)
  have hFwd : h4IsOpModSemiOn U (h1SymbolCone Vs) (h1SymbolCone Vt)
      (O1.modAct 0 P.P.i) (O2.modAct 0 P.P.j) (k P.P.i P.P.j) (FTo P.P.i P.P.j) := by
    simpa only [h0] using hFwd0
  have hBwd : h4IsOpModSemiOn V (h1SymbolCone Vt) (h1SymbolCone Vs)
      (O2.modAct 0 P.P.j) (O1.modAct 0 P.P.i) (l P.P.j P.P.i) (FFrom P.P.j P.P.i) := by
    simpa only [g0,hQi,hQj] using hBwd0
  have hStd1 := chosen_module_at_mark hO1
  have hStd2 := chosen_module_at_mark hO2
  have hF := hQh.2.2.2.2.2 P.P.i P.P.j U V hUo hUc hUChart hVo hVc hVgood hPhiU
  have hG := hQg.2.2.2.2.2 P.P.j P.P.i V U hVo hVc hVChart hUo hUc hUgood hPsiV
  let K := FFrom P.P.j P.P.i ∘ FTo P.P.i P.P.j
  let ψ := l P.P.j P.P.i ∘ k P.P.i P.P.j
  have hKan (m : ℤ) (v : F1ZSym) (hv : f1ZIsAnalytic m U v) :
      f1ZIsAnalytic m V (k P.P.i P.P.j v) := (hF.2.2.2.2.1 m v hv).1
  have hΨan (m : ℤ) (v : F1ZSym) (hv : f1ZIsAnalytic m U v) :
      f1ZIsAnalytic m U (ψ v) := (hG.2.2.2.2.1 m _ (hKan m v hv)).1
  have hK := compose_module_semi hKan
    (fun m d v f hv hf => hStd1.2.2.2.2.2.1 P.P.i U _ m d v f hLs hv hf)
    (fun m d v f hv hf => hStd2.2.2.2.2.2.1 P.P.j V _ m d v f hLt hv hf)
    (fun _ _ _ => h4c2_opModIsAnalytic_add) (fun _ _ _ => h4c2_opModIsAnalytic_add) hFwd hBwd
  have hOppAngle : Q.P.angle u = y :=
    (hEI hu0).symm.trans (P.P.spec.2.2.2.2.2.2.2.1 y (P.in_parent hy)).2.1
  have hNominal := hRel y hy0
  let I : F1ConeCoverIdx := (O1.modPatch P.P.i,false)
  let z := f1SkyConeChartInv I.1 (u 0,u 1,1)
  have hzMark : h1RootOpMarkV1 I z = ((u 0,u 1),1) := (slit_mark_at_scale_one I.1 (u 0,u 1)).2
  have hzSlit : z ∈ f1SkyConeSlitDom I := (slit_mark_at_scale_one I.1 (u 0,u 1)).1
  have hVec : (![u 0,u 1] : H3ModQ) = u := by funext i; fin_cases i <;> rfl
  have hp : h1RootOpMarkV1 I z ∈ h1SymbolCone Vs := by rw [hzMark]; exact ⟨hVec.symm ▸ huS,one_ne_zero⟩
  have ha : h1RootOpMarkV1 I z ∈ h1SymbolCone (N1.V P.s) := by
    rw [hzMark]
    exact ⟨hVec.symm ▸ P.in_source hy,one_ne_zero⟩
  have hRef : f1CalibratedConePt ∈ f1SkyConeSlitDom ((false,false),false) := by
    norm_num [f1SkyConeSlitDom,f1SkyConeSet,f1CalibratedConePt,f1SkyConeSlot,f1SlitPlane]
  obtain ⟨_,_,_,hFlat,_,_⟩ := Classical.choose_spec (Classical.choose_spec hTo)
  have hν : h1ProjectiveFlatReadV1 (N1.flat 0) I z ≠ 0 :=
    div_ne_zero (hFlat.2.1 I z hzSlit) (hFlat.2.1 _ _ hRef)
  have hSlitEq := hSlit h0 g0 N1 N2 hTo hFrom hStd1 hStd2 P Q hQi hQj hQs hQt Vs Vt
    Metric.isOpen_ball hVtOpen (fun q hq => ⟨hPSource hq,hQTarget hq⟩)
    (fun q hq => ⟨hPTarget hq,hQSource hq⟩) hPa hPb hQa hQb U V hLs hLt y hyT
    hOppAngle hNominal.1 (by rw [hQi,hQj]; exact hNominal.2.1) hp ha
  simp only [hQi,hQj] at hSlitEq
  let C := h4SingleRootSliceLineV1 N1 P.source_base P.source_index
  obtain ⟨_,_,_,_,_,_,hMono,_⟩ := hB2.2.2.2.2
  obtain ⟨hP,hPAdj,hFirst,hJP,hPJ,_,hAction,_⟩ := hPs
  have hPA := hMono 0 Us U Ps hUo hUc hUsub hP
  have hJA := hMono 0 Us U _ hUo hUc hUsub hPAdj
  have hExact := hModel O1 0 P.P.i C (Set.mem_singleton _) (N1.open_angle P.s)
    (hN1 P.s P.source_base) A.chosen A.phasePair A.operatorPair A.lift hStd1 Metric.isOpen_ball
    (convex_ball u δ).isPreconnected ⟨u,huS⟩ (fun _ hq => (hBall hq).1)
    hz hz_le hθ hθ_le hDo hDc U hLs Set.inter_subset_left hPh hPinv K ψ Ps hK hΨan hPA
    ⟨hPA.1,fun q hq => hFirst.2 q (hUsub hq)⟩ hJA
    (fun d q hq => hJP d q (hUsub hq)) (fun d q hq => hPJ d q (hUsub hq))
    (hAction U hUo hUc hUsub) (N1.flat 0) I z hp ha hν hSlitEq
  exact ⟨Vs,Vt,Metric.isOpen_ball,hVtOpen,huS,hyT,fun _ hq => (hS0 (hVS hq)).2,
    fun _ hq => (hT0 (hVT hq)).2,hPSource,hPTarget,hPa,hPb,hExact⟩

private theorem covered_by_guarded_module_charts
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {U : ι → Set P9Pt}
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hGuard : ∀ a b z i, AtlasInChart O.OY (O.Q x a b z) i →
      atlasCoord O.phiY (O.Q x a b z) i ∈ U i) :
    h4c2c_chartsCoverSky O x id U := by
  intro a b z
  obtain ⟨i,ha,hb,hi⟩ := hStd.2.2.2.1 a b z
  exact ⟨i,ha,hb,hi,hGuard _ _ _ _ hi⟩

private theorem physical_pairs_of_same_quantizer
    (hFinite : T_h_4c2c_all_designated_physical_hom_parents_v1)
    (hLocal : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1)
    {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {T : ι → ι → κ → κ → F1ZSym}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hQ : h4c2cIsQuantizedOperatorArrow O1 O2 rho E phi psi h 1 k)
    (hT : h4c2cHasOperatorOverlapUnits O1 O2 h k T)
    (h0 : h.base 0 = 0) :
    ∀ i j q, (q,(1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h 0 i j →
      ∃ P : H4FinitePhysicalParentV1 O1 O2 h k, P.i = i ∧ P.j = j ∧ P.center = q := by
  obtain ⟨hPhysical,hSrc,hTgt,_,_,hk⟩ := hQ
  have ⟨hAn,_,_,_,_,_,_,_,_,_,_,_,_,hGraph⟩ := hPhysical
  have hLoc1 := (hLocal.1 O1 hO1).self_of_nhds
  have hLoc2 : h4HasLocalSkyModuleDataV1 O2 (h.base 0) :=
    h0.symm ▸ (hLocal.1 O2 hO2).self_of_nhds
  have hStd2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0) := h0.symm ▸ chosen_module_at_mark hO2
  exact (hFinite O1 O2 h 1 k hO1 hO2 hPhysical hk hAn.continuousAt hGraph hLoc1 hLoc2
    (covered_by_guarded_module_charts (chosen_module_at_mark hO1) hSrc)
    (covered_by_guarded_module_charts hStd2 hTgt) T hT.1).1

theorem S_h_4c2c_fixed_roundtrip_counit_on_designated_pairs_v1_v1
    (hTransport : T_h_4c2c_fixed_roundtrip_unit_transport_v1)
    (hOpp : T_h_4c2c_fixed_roundtrip_opposite_rooted_parents_v1)
    (hSlit : T_h_4c2c_fixed_roundtrip_slit_composition_v1)
    (hModel : T_h_4c2c_fixed_roundtrip_model_module_counit_v1)
    (hB2 : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hFinite : T_h_4c2c_all_designated_physical_hom_parents_v1)
    (hLocal : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1) :
    T_h_4c2c_fixed_roundtrip_counit_on_designated_pairs_v1 := by
  intro ι κ α β _ _ Lam O1 O2 rho E phi psi h g k l T T' C D hO1 hO2 hQh hQg hTOp hT'Op hh hg hCompS hCompT
    h0 g0 keep1 keep2 N1 N2 N2t N1t hN1 hN2 hTo hFrom FTo FFrom
  have hk := hQh.2.2.2.2.2
  have hl := hQg.2.2.2.2.2
  have hAllTo := physical_pairs_of_same_quantizer hFinite hLocal hO1 hO2 hQh hTOp h0
  have hAllFrom := physical_pairs_of_same_quantizer hFinite hLocal hO2 hO1 hQg hT'Op g0
  obtain ⟨W,Z,hW,hZ,hU⟩ := hTransport O1 O2 h g k l hO1 hO2 hh hg hCompS hCompT hk hl
  refine ⟨W,Z,hW,hZ,?_⟩
  intro i j
  obtain ⟨Us,Ut,Ps,Pt,hUs,hUt,hUso,hUsc,hUsg,hUto,hUtc,hUth,hPsi,hPhi,hIdS,hIdT,hPs,hPt,hTransfer⟩ := hU i j
  refine ⟨Us,Ut,Ps,Pt,hUs,hUt,hUso,hUsc,hUsg,hUto,hUtc,hUth,hPsi,hPhi,hIdS,hIdT,hPs,hPt,hTransfer,?_,?_⟩
  · intro P hi hj y hy Ns Nt hNs hNt hu hv
    subst i
    subst j
    exact actual_designated_counit_one_side hOpp hSlit hModel hB2 hO1 hO2 hQh hQg hh hg hCompS
      h0 g0 N1 N2 hN1 hTo hFrom hAllFrom hW hZ P hy hNs hNt hu hv hUs hUt hUso hUsc hUsg
      hUto hUtc hUth hPsi hIdS hPs
  · intro Q hj hi y hy Nt Ns hNt hNs hu hv
    subst i
    subst j
    exact actual_designated_counit_one_side hOpp hSlit hModel hB2 hO2 hO1 hQg hQh hg hh hCompT
      g0 h0 N2 N1 hN2 hFrom hTo hAllTo hZ hW Q hy hNt hNs hu hv hUt hUs hUto hUtc hUth
      hUso hUsc hUsg hPhi hIdT hPt

end ProjectiveTwistorEinsteinGerms.Cards

end
