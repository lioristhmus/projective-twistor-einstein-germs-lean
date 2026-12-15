module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_straight_cell_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2b_universal_intertwiner_uniform_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_invert_chosen_straight_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Part A: Tube, conic, constant-family, and local module-analyticity helpers -/

private lemma s33b1b1_fin2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q := by
  ext i; fin_cases i <;> rfl

private lemma s33b1b1_tube_open {V : Set H3ModQ} {rZ rTh : ℝ} (hV : IsOpen V) :
    IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have h2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} :=
    hV.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
      · exact (continuous_apply (2 : Fin 3)).comp continuous_fst)
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
    isOpen_Iio.preimage (((continuous_apply (0 : Fin 3)).comp continuous_fst).norm)
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh} :=
    isOpen_iff_mem_nhds.mpr fun pt ⟨hp0, hlt⟩ => by
      have hdiv : ContinuousAt (fun x : F1PhasePt => ‖x.2 1 / x.2 0‖) pt :=
        (((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousAt.div
          ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hp0).norm
      exact Filter.inter_mem (h1.mem_nhds hp0) (hdiv.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
  have h5 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTh} :=
    isOpen_iff_mem_nhds.mpr fun pt ⟨hp0, hlt⟩ => by
      have hdiv : ContinuousAt (fun x : F1PhasePt => ‖x.2 2 / x.2 0‖) pt :=
        (((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousAt.div
          ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hp0).norm
      exact Filter.inter_mem (h1.mem_nhds hp0) (hdiv.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
  have hEq : h3Tube V rZ rTh =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V}) ∩
      ({pt | ‖pt.1 0‖ < rZ} ∩
        ({pt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh} ∩
         {pt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTh})) := by
    ext pt; constructor
    · rintro ⟨a, b, c, d, e⟩; exact ⟨⟨a, b⟩, ⟨c, ⟨a, d⟩, ⟨a, e⟩⟩⟩
    · rintro ⟨⟨a, b⟩, ⟨c, ⟨_, d⟩, ⟨_, e⟩⟩⟩; exact ⟨a, b, c, d, e⟩
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma s33b1b1_tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := by
  rintro pt ⟨hp0, hq, hz, h1, h2⟩ c hc
  refine ⟨mul_ne_zero hc hp0, hq, hz, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h2

private lemma s33b1b1_tube_mono {V1 V2 : Set H3ModQ} {rZ1 rTh1 rZ2 rTh2 : ℝ}
    (hV : V1 ⊆ V2) (hZ : rZ1 ≤ rZ2) (hTh : rTh1 ≤ rTh2) :
    h3Tube V1 rZ1 rTh1 ⊆ h3Tube V2 rZ2 rTh2 := fun _ ⟨hp0, hq, hz, h1, h2⟩ =>
  ⟨hp0, hV hq, lt_of_lt_of_le hz hZ, lt_of_lt_of_le h1 hTh, lt_of_lt_of_le h2 hTh⟩

private lemma s33b1b1_tube_axis_mem {V : Set H3ModQ} {rZ rTh : ℝ}
    {q : H3ModQ} {t : ℂ} (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (ht : t ≠ 0) :
    ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh := by
  refine ⟨ht, ?_, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩
  have : h3BaseQ (![0, q 0, q 1], ![t, 0, 0]) = q := by ext i; fin_cases i <;> rfl
  simpa [this] using hq

private lemma s33b1b1_axis_in_lambda0 (q : H3ModQ) (t : ℂ) (ht : t ≠ 0) :
    ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) ∈ h3Lambda0Set :=
  ⟨rfl, rfl, rfl, ht⟩

private lemma s33b1b1_contactToPhase_smul (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) :=
  Prod.ext rfl (by ext i; fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private lemma s33b1b1_shrink_tube_mapsTo {U : Set F1PhasePt} {Φ : F1PhasePt → F1PhasePt}
    {V : Set H3ModQ} {rZ rTh : ℝ} {q : H3ModQ}
    (hUo : IsOpen U) (hUc : f1IsConic U) (hVo : IsOpen V) (hq : q ∈ V)
    (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hCont : ContinuousAt Φ (![0, q 0, q 1], ![1, 0, 0]))
    (hHom : ∀ pt ∈ h3Tube V rZ rTh, ∀ c : ℂ, c ≠ 0 → Φ (pt.1, c • pt.2) = ((Φ pt).1, c • (Φ pt).2))
    (hMem : Φ (![0, q 0, q 1], ![1, 0, 0]) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball q δ ⊆ V ∧ δ ≤ rZ ∧ δ ≤ rTh ∧
      Set.MapsTo Φ (h3Tube (Metric.ball q δ) δ δ) U := by
  have hNhds : Φ ⁻¹' U ∈ 𝓝 ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt) :=
    hCont.preimage_mem_nhds (hUo.mem_nhds hMem)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
  obtain ⟨ρ, hρ, hVball⟩ := Metric.isOpen_iff.mp hVo q hq
  let δ := min (min ε ρ) (min rZ rTh)
  have hδ : 0 < δ := lt_min (lt_min hε hρ) (lt_min hrZ hrTh)
  have hδ_ε : δ ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_ρ : δ ≤ ρ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_Z : δ ≤ rZ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_Th : δ ≤ rTh := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨δ, hδ, (Metric.ball_subset_ball hδ_ρ).trans hVball, hδ_Z, hδ_Th, ?_⟩
  intro pt ⟨hp0, hqb, hz, h1, h2⟩
  have hptV : pt ∈ h3Tube V rZ rTh :=
    s33b1b1_tube_mono ((Metric.ball_subset_ball hδ_ρ).trans hVball) hδ_Z hδ_Th ⟨hp0, hqb, hz, h1, h2⟩
  let pt1 : F1PhasePt := (pt.1, (pt.2 0)⁻¹ • pt.2)
  have hpt1_ball : pt1 ∈ Metric.ball ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_pi_lt_iff hε]; intro i; fin_cases i
      · simpa [pt1, dist_eq_norm] using lt_of_lt_of_le hz hδ_ε
      · have hq0 : dist (pt.1 1) (q 0) < δ :=
          lt_of_le_of_lt (dist_le_pi_dist (h3BaseQ pt) q 0) (Metric.mem_ball.mp hqb)
        simpa [pt1] using lt_of_lt_of_le hq0 hδ_ε
      · have hq1 : dist (pt.1 2) (q 1) < δ :=
          lt_of_le_of_lt (dist_le_pi_dist (h3BaseQ pt) q 1) (Metric.mem_ball.mp hqb)
        simpa [pt1] using lt_of_lt_of_le hq1 hδ_ε
    · rw [dist_pi_lt_iff hε]; intro i; fin_cases i
      · simpa [pt1, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hp0] using hε
      · simpa [pt1, Pi.smul_apply, smul_eq_mul, dist_eq_norm, div_eq_inv_mul] using lt_of_lt_of_le h1 hδ_ε
      · simpa [pt1, Pi.smul_apply, smul_eq_mul, dist_eq_norm, div_eq_inv_mul] using lt_of_lt_of_le h2 hδ_ε
  have hpt1_mem : Φ pt1 ∈ U := hBall hpt1_ball
  have hpt1_tube : pt1 ∈ h3Tube V rZ rTh := s33b1b1_tube_conic V rZ rTh pt hptV (pt.2 0)⁻¹ (inv_ne_zero hp0)
  have hEq : (pt1.1, pt.2 0 • pt1.2) = pt :=
    Prod.ext rfl (by ext i; simp [pt1, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hp0])
  have hΦ : Φ pt = ((Φ pt1).1, pt.2 0 • (Φ pt1).2) := by
    have := hHom pt1 hpt1_tube (pt.2 0) hp0; rwa [hEq] at this
  rw [hΦ]; exact hUc (Φ pt1) hpt1_mem (pt.2 0) hp0

private lemma s33b1b1_sheaf_mono {D1 D1' D2 D2' : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (h : f1IsSheafLocalOpMap D1 D2 φ Φ) (h1 : D1' ⊆ D1) (h2 : D2' ⊆ D2) :
    f1IsSheafLocalOpMap D1' D2' φ Φ :=
  fun V1 V2 hV1o hV1c hV1 hV2o hV2c hV2 hMap =>
    h V1 V2 hV1o hV1c (hV1.trans h1) hV2o hV2c (hV2.trans h2) hMap

private lemma s33b1b1_const_family_of_an {m : ℤ} {V : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m V P) :
    h2FamilyIsAnalytic m (Set.univ : Set (Fin 0 → ℂ)) V (fun _ => P) := by
  refine ⟨⟨isOpen_univ, hP.2.1, hP.2.2.1, fun _ _ => hP.1, fun r =>
    ⟨(hP.2.2.2.1 r).1.comp analyticOnNhd_snd (fun _ hx => hx.2), fun _ _ => (hP.2.2.2.1 r).2⟩⟩, ?_⟩
  intro S K _ _ hKc hKV
  obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hKc hKV
  exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩

private lemma s33b1b1_an_of_const_family {m : ℤ} {V : Set F1PhasePt} {P : (Fin 0 → ℂ) → F1ZSym}
    (hP : h2FamilyIsAnalytic m (Set.univ : Set (Fin 0 → ℂ)) V P) :
    f1ZIsAnalytic m V (P 0) := by
  refine ⟨hP.1.2.2.2.1 0 trivial, hP.1.2.1, hP.1.2.2.1, fun r =>
    ⟨fun x hx => ((hP.1.2.2.2.2 r).1 (0, x) ⟨trivial, hx⟩).comp (f := fun z : F1PhasePt => ((0 : Fin 0 → ℂ), z))
        (analyticAt_const.prod analyticAt_id),
      (hP.1.2.2.2.2 r).2 0 trivial⟩, ?_⟩
  intro K hKc hKV
  obtain ⟨M, A, _, _, hG⟩ := hP.2 {0} K isCompact_singleton (subset_univ _) hKc hKV
  exact ⟨M, A, hG 0 rfl⟩

private lemma s33b1b1_symbolCone_toH3 (V : Set H3ModQ) :
    opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
  ext ⟨q, t⟩; simp [opModToH3Set, h1SymbolCone, h3ConeDom, s33b1b1_fin2_eta]

private lemma s33b1b1_h3ConeDom_open {V : Set H3ModQ} (hV : IsOpen V) :
    IsOpen (h3ConeDom V) :=
  (hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)

private lemma s33b1b1_opMod_local {d : ℤ} {V : Set H3ModQ} {v : OpModSec}
    (hVo : IsOpen V)
    (hLoc : ∀ q ∈ V, ∃ (U : Set H3ModQ) (u : OpModSec),
      IsOpen U ∧ q ∈ U ∧ U ⊆ V ∧ opModIsAnalytic d (h1SymbolCone U) u ∧
      opModEqOn (h1SymbolCone U) v u) :
    opModIsAnalytic d (h1SymbolCone V) v := by
  refine ⟨fun k hk pt ⟨hptV, ht⟩ => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨U, u, _, hqU, _, hu, hEq⟩ := hLoc ![pt.1.1, pt.1.2] hptV
    rw [hEq k pt ⟨hqU, ht⟩]; exact hu.1 k hk pt ⟨hqU, ht⟩
  · rw [s33b1b1_symbolCone_toH3]; exact s33b1b1_h3ConeDom_open hVo
  · rw [s33b1b1_symbolCone_toH3]; exact fun _ ⟨hq, ht⟩ _ hc => ⟨hq, mul_ne_zero hc ht⟩
  · rw [s33b1b1_symbolCone_toH3]; exact fun _ h => h.2
  · intro r; rw [s33b1b1_symbolCone_toH3]
    refine ⟨fun qt ⟨hq, ht⟩ => ?_, fun qt ⟨hq, ht⟩ c hc => ?_⟩
    · obtain ⟨U, u, hUo, hqU, _, hu, hEq⟩ := hLoc qt.1 hq
      have hAn := (hu.2.2.2.2.1 r).1 qt (by rw [s33b1b1_symbolCone_toH3]; exact ⟨hqU, ht⟩)
      refine hAn.congr ?_
      filter_upwards [(s33b1b1_h3ConeDom_open hUo).mem_nhds ⟨hqU, ht⟩] with x ⟨hxU, hxt⟩
      exact (hEq (d - r) ((x.1 0, x.1 1), x.2) ⟨by simpa [s33b1b1_fin2_eta] using hxU, hxt⟩).symm
    · obtain ⟨U, u, _, hqU, _, hu, hEq⟩ := hLoc qt.1 hq
      have h1 : opModToH3Form d v r qt.1 (c * qt.2) = opModToH3Form d u r qt.1 (c * qt.2) :=
        hEq (d - r) ((qt.1 0, qt.1 1), c * qt.2) ⟨by simpa [s33b1b1_fin2_eta] using hqU, mul_ne_zero hc ht⟩
      have h2 : opModToH3Form d v r qt.1 qt.2 = opModToH3Form d u r qt.1 qt.2 :=
        hEq (d - r) ((qt.1 0, qt.1 1), qt.2) ⟨by simpa [s33b1b1_fin2_eta] using hqU, ht⟩
      change opModToH3Form d v r qt.1 (c * qt.2) = c ^ (d - r) * opModToH3Form d v r qt.1 qt.2
      rw [h1, h2]
      exact (hu.2.2.2.2.1 r).2 qt (by rw [s33b1b1_symbolCone_toH3]; exact ⟨hqU, ht⟩) c hc
  · rw [s33b1b1_symbolCone_toH3]
    intro K hKc hKV
    have hCov : ∀ qt ∈ K, ∃ (δ : ℝ) (M A : ℝ),
        0 < δ ∧ 0 ≤ M ∧ 0 < A ∧
        ∀ r : ℕ, ∀ x ∈ Metric.ball qt δ, ‖opModToH3Form d v r x.1 x.2‖ ≤ M * A ^ r * (r.factorial : ℝ) := by
      intro qt hqt
      obtain ⟨U, u, hUo, hqU, _, hu, hEq⟩ := hLoc qt.1 (hKV hqt).1
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp (s33b1b1_h3ConeDom_open hUo) qt ⟨hqU, (hKV hqt).2⟩
      have hSub : Metric.closedBall qt (ε / 2) ⊆ opModToH3Set (h1SymbolCone U) := by
        rw [s33b1b1_symbolCone_toH3]
        exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans hBall
      obtain ⟨M, A, hM, hA, hG⟩ := hu.2.2.2.2.2 _ (isCompact_closedBall qt (ε / 2)) hSub
      refine ⟨ε / 2, M, A, half_pos hε, hM, hA, fun r x hx => ?_⟩
      have hxC : x ∈ opModToH3Set (h1SymbolCone U) := hSub (Metric.ball_subset_closedBall hx)
      have hVeq : opModToH3Form d v r x.1 x.2 = opModToH3Form d u r x.1 x.2 := hEq (d - r) _ hxC
      rw [hVeq]; exact hG r x (Metric.ball_subset_closedBall hx)
    choose δ M A hδ hM hA hB using fun qt : K => hCov qt.1 qt.2
    obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun qt : K => Metric.ball qt.1 (δ qt))
      (fun _ => Metric.isOpen_ball) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ ⟨x, hx⟩)⟩)
    let Mtot : ℝ := ∑ j ∈ s, M j
    let Atot : ℝ := 1 + ∑ j ∈ s, A j
    have hMtot : 0 ≤ Mtot := Finset.sum_nonneg fun j _ => hM j
    have hAtot_pos : 0 < Atot := by
      have : 0 ≤ ∑ j ∈ s, A j := Finset.sum_nonneg fun j _ => le_of_lt (hA j)
      linarith
    refine ⟨Mtot, Atot, hMtot, hAtot_pos, fun r x hx => ?_⟩
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (hs hx)
    have hMj : M j ≤ Mtot := Finset.single_le_sum (fun i _ => hM i) hj
    have hAj : A j ≤ Atot := by
      have : A j ≤ ∑ i ∈ s, A i := Finset.single_le_sum (fun i _ => le_of_lt (hA i)) hj
      linarith
    have hPow : (A j) ^ r ≤ Atot ^ r := pow_le_pow_left₀ (le_of_lt (hA j)) hAj r
    have hMul : M j * (A j) ^ r ≤ Mtot * Atot ^ r :=
      mul_le_mul hMj hPow (pow_nonneg (le_of_lt (hA j)) r) hMtot
    exact le_trans (hB j r x hxj) (mul_le_mul_of_nonneg_right hMul (Nat.cast_nonneg _))

/-! ### Part B: Main proof of `T_h_4c2d_lorentz_family_sky_straight_cell_v1` -/

/-- Proof theorem for S3 Helper S3.3b1b1. -/
theorem S_h_4c2d_lorentz_family_sky_straight_cell_v1_v1
    (hB2b : T_h_4b2b_universal_intertwiner_uniform_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hInvSt : T_h_4c2b_invert_chosen_straight_v1) :
    T_h_4c2d_lorentz_family_sky_straight_cell_v1 := by
  intro ι O x i hUOp hStd q_c V_c rZ_c rTh_c phi_c st_c iso_c isoInv_c hBase
    V_mod rZ rTh U_st phi_st phiInv_st straight straightInv
    hVmo hVmSub hrZ hrTh hUsto hUstc hUstSub
    hPhiStAn hPhiInvStAn hPhiStMaps hPhiStLeft hPhiStHom hPhiInvStHom
    hPhiStSymp hPhiStLam hStSheaf hStInvSheaf hStLeft hStRight q hq
  -- 1. Invert `hBase` around `q ∈ V_mod ⊆ V_c`.
  have hBaseQ : H1ChosenStraighteningV1 O x i (q 0, q 1) V_c rZ_c rTh_c phi_c st_c iso_c isoInv_c :=
    ⟨hBase.1, hBase.2.1, by simpa [s33b1b1_fin2_eta] using hVmSub hq, hBase.2.2.2⟩
  obtain ⟨Vc', rZc', rThc', Uc, phiInv_c, stInv_c, _, hrZc'_le, hrThc'_le,
    hVc'o, _, hqVc', hrZc', hrThc', _, hUco, hUcc, hUcSub, _,
    hPhiCAn, hPhiInvCAn, hPhiCMaps, _, hPhiCLeft, hPhiCRight,
    hPhiCHom, hPhiInvCHom, hPhiCSymp, hPhiCLam,
    hStCSheaf, hStInvCSheaf, hStCLeft, hStCRight, _⟩ :=
    hInvSt hUOp hStd i (q 0, q 1) V_c rZ_c rTh_c phi_c st_c iso_c isoInv_c hBaseQ
  have hqVc : q ∈ Vc' := by simpa [s33b1b1_fin2_eta] using hqVc'
  -- 2. Shrink tubes around `q` for `phi_c(Ts) ⊆ U_st`, `phi_st(Tt) ⊆ Uc`, and `Φ(Tt) ⊆ Ts`.
  let qAxis : F1PhasePt := (![0, q 0, q 1], ![1, 0, 0])
  have hqAxis_st : qAxis ∈ h3Tube V_mod rZ rTh := s33b1b1_tube_axis_mem hq hrZ hrTh one_ne_zero
  have hqAxis_c : qAxis ∈ h3Tube Vc' rZc' rThc' := s33b1b1_tube_axis_mem hqVc hrZc' hrThc' one_ne_zero
  obtain ⟨t1, ht1, hst1⟩ := hPhiStLam qAxis ⟨hqAxis_st, s33b1b1_axis_in_lambda0 q 1 one_ne_zero⟩
  obtain ⟨t2, ht2, hc2⟩ := hPhiCLam qAxis ⟨hqAxis_c, s33b1b1_axis_in_lambda0 q 1 one_ne_zero⟩
  have hbqAxis : (h3BaseQ qAxis 0, h3BaseQ qAxis 1) = (q 0, q 1) := rfl
  rw [hbqAxis] at hst1 hc2
  have hq_st_in_Uc : phi_st qAxis ∈ Uc := by
    have hSc : phi_st qAxis = ((phi_c qAxis).1, (t1 / t2) • (phi_c qAxis).2) := by
      rw [hst1, hc2]; simpa [div_mul_cancel₀ _ ht2] using
        s33b1b1_contactToPhase_smul (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 (q 0, q 1)) i) t2 (t1 / t2)
    rw [hSc]; exact hUcc _ (hPhiCMaps hqAxis_c) _ (div_ne_zero ht1 ht2)
  have hq_c_in_Ust : phi_c qAxis ∈ U_st := by
    have hSc : phi_c qAxis = ((phi_st qAxis).1, (t2 / t1) • (phi_st qAxis).2) := by
      rw [hst1, hc2]; simpa [div_mul_cancel₀ _ ht1] using
        s33b1b1_contactToPhase_smul (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 (q 0, q 1)) i) t1 (t2 / t1)
    rw [hSc]; exact hUstc _ (hPhiStMaps hqAxis_st) _ (div_ne_zero ht2 ht1)
  obtain ⟨δs, hδs, hBsSub, hδsZ, hδsTh, hPhiC_to_Ust⟩ :=
    s33b1b1_shrink_tube_mapsTo hUsto hUstc (hVmo.inter hVc'o) ⟨hq, hqVc⟩
      (lt_min hrZ hrZc') (lt_min hrTh hrThc')
      (hPhiCAn qAxis hqAxis_c).continuousAt
      (fun pt hpt c hc => hPhiCHom pt (s33b1b1_tube_mono Set.inter_subset_right (min_le_right _ _) (min_le_right _ _) hpt) c hc)
      hq_c_in_Ust
  let Vs := Metric.ball q δs
  have hVso : IsOpen Vs := Metric.isOpen_ball
  have hVsp : IsPreconnected Vs := (convex_ball q δs).isPreconnected
  have hVsVm : Vs ⊆ V_mod := hBsSub.trans Set.inter_subset_left
  have hVsVc : Vs ⊆ Vc' := hBsSub.trans Set.inter_subset_right
  have hδsZc : δs ≤ rZc' := le_trans hδsZ (min_le_right _ _)
  have hδsThc : δs ≤ rThc' := le_trans hδsTh (min_le_right _ _)
  have hδsZm : δs ≤ rZ := le_trans hδsZ (min_le_left _ _)
  have hδsThm : δs ≤ rTh := le_trans hδsTh (min_le_left _ _)
  let Ts := h3Tube Vs δs δs
  have hTso : IsOpen Ts := s33b1b1_tube_open hVso
  have hTsc : f1IsConic Ts := s33b1b1_tube_conic Vs δs δs
  let Φ : F1PhasePt → F1PhasePt := fun pt => phiInv_c (phi_st pt)
  let ΦInv : F1PhasePt → F1PhasePt := fun pt => phiInv_st (phi_c pt)
  let ψ : F1ZSym → F1ZSym := fun P => straight (stInv_c P)
  let ψInv : F1ZSym → F1ZSym := fun Q => st_c (straightInv Q)
  obtain ⟨δt1, hδt1, hBt1Sub, hδt1Z, hδt1Th, hPhiSt_to_Uc⟩ :=
    s33b1b1_shrink_tube_mapsTo hUco hUcc hVso (Metric.mem_ball_self hδs) hδs hδs
      (hPhiStAn qAxis hqAxis_st).continuousAt
      (fun pt hpt c hc => hPhiStHom pt (s33b1b1_tube_mono hVsVm hδsZm hδsThm hpt) c hc)
      hq_st_in_Uc
  have hΦCont_q : ContinuousAt Φ qAxis :=
    (hPhiInvCAn (phi_st qAxis) hq_st_in_Uc).continuousAt.comp (hPhiStAn qAxis hqAxis_st).continuousAt
  have hΦMem_q : Φ qAxis ∈ Ts := by
    have hSc : phi_st qAxis = ((phi_c qAxis).1, (t1 / t2) • (phi_c qAxis).2) := by
      rw [hst1, hc2]; simpa [div_mul_cancel₀ _ ht2] using
        s33b1b1_contactToPhase_smul (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 (q 0, q 1)) i) t2 (t1 / t2)
    have hAx : Φ qAxis = (![0, q 0, q 1], ![t1 / t2, 0, 0]) := by
      dsimp only [Φ]
      rw [hSc, hPhiInvCHom _ (hPhiCMaps hqAxis_c) _ (div_ne_zero ht1 ht2), hPhiCLeft _ hqAxis_c]
      exact Prod.ext rfl (by ext j; fin_cases j <;> simp [qAxis, Pi.smul_apply, smul_eq_mul])
    rw [hAx]; exact s33b1b1_tube_axis_mem (Metric.mem_ball_self hδs) hδs hδs (div_ne_zero ht1 ht2)
  have hΦHom_t1 : ∀ pt ∈ h3Tube (Metric.ball q δt1) δt1 δt1, ∀ c : ℂ, c ≠ 0 →
      Φ (pt.1, c • pt.2) = ((Φ pt).1, c • (Φ pt).2) := fun pt hpt c hc => by
    have hptVm : pt ∈ h3Tube V_mod rZ rTh :=
      s33b1b1_tube_mono (hBt1Sub.trans hVsVm) (hδt1Z.trans hδsZm) (hδt1Th.trans hδsThm) hpt
    dsimp only [Φ]; rw [hPhiStHom pt hptVm c hc, hPhiInvCHom _ (hPhiSt_to_Uc hpt) c hc]
  obtain ⟨δt, hδt, hBtSub, hδtZ, hδtTh, hΦ_maps⟩ :=
    s33b1b1_shrink_tube_mapsTo hTso hTsc Metric.isOpen_ball (Metric.mem_ball_self hδt1) hδt1 hδt1
      hΦCont_q hΦHom_t1 hΦMem_q
  let Vt := Metric.ball q δt
  let Tt := h3Tube Vt δt δt
  have hVto : IsOpen Vt := Metric.isOpen_ball
  have hVtp : IsPreconnected Vt := (convex_ball q δt).isPreconnected
  have hVtSubVs : Vt ⊆ Vs := hBtSub.trans hBt1Sub
  have hTtSubT1 : Tt ⊆ h3Tube (Metric.ball q δt1) δt1 δt1 := s33b1b1_tube_mono hBtSub hδtZ hδtTh
  have hTtSubVm : Tt ⊆ h3Tube V_mod rZ rTh :=
    s33b1b1_tube_mono (hVtSubVs.trans hVsVm) (hδtZ.trans (hδt1Z.trans hδsZm)) (hδtTh.trans (hδt1Th.trans hδsThm))
  have hTsSubVc : Ts ⊆ h3Tube Vc' rZc' rThc' := s33b1b1_tube_mono hVsVc hδsZc hδsThc
  have hΦSt_Tt_Uc : Set.MapsTo phi_st Tt Uc := fun _ h => hPhiSt_to_Uc (hTtSubT1 h)
  -- 3. Analyticity, axis law, symplecticity, sheaf-locality, and inverses for `(Φ, ΦInv, ψ, ψInv)`.
  have hΦAn : AnalyticOnNhd ℂ Φ Tt := hPhiInvCAn.comp (hPhiStAn.mono hTtSubVm) hΦSt_Tt_Uc
  have hΦInvAn : AnalyticOnNhd ℂ ΦInv Ts := hPhiInvStAn.comp (hPhiCAn.mono hTsSubVc) hPhiC_to_Ust
  let lam : H3ModQ → ℂ := fun w => (Φ (![0, w 0, w 1], ![1, 0, 0])).2 0
  have hAxisInTt : ∀ w ∈ Vt, ((![0, w 0, w 1], ![1, 0, 0]) : F1PhasePt) ∈ Tt := fun w hw =>
    s33b1b1_tube_axis_mem hw hδt hδt one_ne_zero
  have hAxisFnAn : AnalyticOnNhd ℂ (fun w : H3ModQ => ((![0, w 0, w 1], ![1, 0, 0]) : F1PhasePt)) Vt := by
    have h1 : AnalyticOnNhd ℂ (fun w : H3ModQ => (![0, w 0, w 1] : Fin 3 → ℂ)) Vt := fun w _ => by
      have hL : AnalyticAt ℂ (fun u : H3ModQ => (fun j : Fin 3 => match j with | 0 => (0 : ℂ) | 1 => u 0 | 2 => u 1)) w :=
        AnalyticAt.pi fun j => by
          fin_cases j
          · exact analyticAt_const
          · exact (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ => ℂ) (0 : Fin 2)).analyticAt w
          · exact (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ => ℂ) (1 : Fin 2)).analyticAt w
      have hEq : (fun u : H3ModQ => (![0, u 0, u 1] : Fin 3 → ℂ)) =
          fun u j => match j with | 0 => (0 : ℂ) | 1 => u 0 | 2 => u 1 := by
        ext u j; fin_cases j <;> rfl
      rwa [hEq]
    exact fun w hw => (h1 w hw).prod analyticAt_const
  have hLamAn : AnalyticOnNhd ℂ lam Vt := fun w hw =>
    (((ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => ℂ) (0 : Fin 3)).comp
      (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).analyticAt _).comp
      ((hΦAn _ (hAxisInTt w hw)).comp (f := fun u : H3ModQ => ((![0, u 0, u 1], ![1, 0, 0]) : F1PhasePt)) (hAxisFnAn w hw))
  have hAxisLaw : ∀ w ∈ Vt, lam w ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
      Φ (![0, w 0, w 1], ![t, 0, 0]) = (![0, w 0, w 1], ![lam w * t, 0, 0]) ∧
      ΦInv (![0, w 0, w 1], ![t, 0, 0]) = (![0, w 0, w 1], ![(lam w)⁻¹ * t, 0, 0]) := by
    intro w hw
    have hwTt : (![0, w 0, w 1], ![1, 0, 0]) ∈ Tt := hAxisInTt w hw
    have hwTs : (![0, w 0, w 1], ![1, 0, 0]) ∈ Ts := s33b1b1_tube_axis_mem (hVtSubVs hw) hδs hδs one_ne_zero
    obtain ⟨ta, hta, hsta⟩ := hPhiStLam _ ⟨hTtSubVm hwTt, s33b1b1_axis_in_lambda0 w 1 one_ne_zero⟩
    obtain ⟨tb, htb, hcb⟩ := hPhiCLam _ ⟨hTsSubVc hwTs, s33b1b1_axis_in_lambda0 w 1 one_ne_zero⟩
    have hbw : (h3BaseQ (![0, w 0, w 1], ![1, 0, 0]) 0, h3BaseQ (![0, w 0, w 1], ![1, 0, 0]) 1) = (w 0, w 1) := rfl
    rw [hbw] at hsta hcb
    have hSc1 : phi_st (![0, w 0, w 1], ![1, 0, 0]) =
        ((phi_c (![0, w 0, w 1], ![1, 0, 0])).1, (ta / tb) • (phi_c (![0, w 0, w 1], ![1, 0, 0])).2) := by
      rw [hsta, hcb]; simpa [div_mul_cancel₀ _ htb] using
        s33b1b1_contactToPhase_smul (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 (w 0, w 1)) i) tb (ta / tb)
    have hSc2 : phi_c (![0, w 0, w 1], ![1, 0, 0]) =
        ((phi_st (![0, w 0, w 1], ![1, 0, 0])).1, (tb / ta) • (phi_st (![0, w 0, w 1], ![1, 0, 0])).2) := by
      rw [hsta, hcb]; simpa [div_mul_cancel₀ _ hta] using
        s33b1b1_contactToPhase_smul (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 (w 0, w 1)) i) ta (tb / ta)
    have hΦ1 : Φ (![0, w 0, w 1], ![1, 0, 0]) = (![0, w 0, w 1], ![ta / tb, 0, 0]) := by
      dsimp only [Φ]
      rw [hSc1, hPhiInvCHom _ (hPhiCMaps (hTsSubVc hwTs)) _ (div_ne_zero hta htb), hPhiCLeft _ (hTsSubVc hwTs)]
      exact Prod.ext rfl (by ext j; fin_cases j <;> simp [Pi.smul_apply, smul_eq_mul])
    have hΦInv1 : ΦInv (![0, w 0, w 1], ![1, 0, 0]) = (![0, w 0, w 1], ![tb / ta, 0, 0]) := by
      dsimp only [ΦInv]
      rw [hSc2, hPhiInvStHom _ (hPhiStMaps (hTtSubVm hwTt)) _ (div_ne_zero htb hta), hPhiStLeft _ (hTtSubVm hwTt)]
      exact Prod.ext rfl (by ext j; fin_cases j <;> simp [Pi.smul_apply, smul_eq_mul])
    have hLamEq : lam w = ta / tb := by simp [lam, hΦ1]
    refine ⟨by rw [hLamEq]; exact div_ne_zero hta htb, fun t ht => ?_⟩
    have hSct : ((![0, w 0, w 1], ![t, 0, 0]) : F1PhasePt) =
        ((![0, w 0, w 1], ![1, 0, 0]).1, t • (![0, w 0, w 1], ![1, 0, 0]).2) :=
      Prod.ext rfl (by ext j; fin_cases j <;> simp [Pi.smul_apply, smul_eq_mul])
    constructor
    · rw [hSct, hΦHom_t1 _ (hTtSubT1 hwTt) t ht, hΦ1, hLamEq]
      exact Prod.ext rfl (by ext j; fin_cases j <;> simp [Pi.smul_apply, smul_eq_mul, mul_comm])
    · have hΦInvHom : ΦInv ((![0, w 0, w 1], ![1, 0, 0]).1, t • (![0, w 0, w 1], ![1, 0, 0]).2) =
          ((ΦInv (![0, w 0, w 1], ![1, 0, 0])).1, t • (ΦInv (![0, w 0, w 1], ![1, 0, 0])).2) := by
        dsimp only [ΦInv]
        rw [hPhiCHom _ (hTsSubVc hwTs) t ht, hPhiInvStHom _ (hPhiC_to_Ust hwTs) t ht]
      rw [hSct, hΦInvHom, hΦInv1, hLamEq, inv_div]
      exact Prod.ext rfl (by ext j; fin_cases j <;> simp [Pi.smul_apply, smul_eq_mul, mul_comm])
  have hΦSymp : ∀ pt ∈ Tt, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (Φ pt).2 a * (fderiv ℂ Φ pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a := by
    intro pt hpt v
    have hComp : (phi_c ∘ Φ) =ᶠ[𝓝 pt] phi_st := by
      filter_upwards [(s33b1b1_tube_open hVto).mem_nhds hpt] with z hz
      exact hPhiCRight _ (hΦSt_Tt_Uc hz)
    have hFderiv : fderiv ℂ phi_c (Φ pt) (fderiv ℂ Φ pt v) = fderiv ℂ phi_st pt v := by
      have hd1 : DifferentiableAt ℂ phi_c (Φ pt) := (hPhiCAn _ (hTsSubVc (hΦ_maps hpt))).differentiableAt
      have hd2 : DifferentiableAt ℂ Φ pt := (hΦAn _ hpt).differentiableAt
      have hc := fderiv_comp pt hd1 hd2
      have := congr_arg (fun L : F1PhasePt →L[ℂ] F1PhasePt => L v) (hComp.fderiv_eq.symm.trans hc)
      simpa using this.symm
    have h1 := hPhiCSymp (Φ pt) (hTsSubVc (hΦ_maps hpt)) (fderiv ℂ Φ pt v)
    rw [hFderiv, hPhiCRight _ (hΦSt_Tt_Uc hpt)] at h1
    exact h1.symm.trans (hPhiStSymp pt (hTtSubVm hpt) v)
  have hΨSheaf : f1IsSheafLocalOpMap Ts Tt ψ Φ := by
    let D2 := Uc ∩ phiInv_c ⁻¹' Ts
    have hD2o : IsOpen D2 := hPhiInvCAn.continuousOn.isOpen_inter_preimage hUco hTso
    have hD2c : f1IsConic D2 := fun z ⟨hzU, hzT⟩ c hc =>
      ⟨hUcc z hzU c hc, by rw [Set.mem_preimage, hPhiInvCHom z hzU c hc]; exact hTsc _ hzT c hc⟩
    exact hB2a.2.2.2.2.1 Ts D2 Tt stInv_c straight phiInv_c phi_st hD2o hD2c
      (hPhiInvCAn.continuousOn.mono Set.inter_subset_left)
      (fun z hz c hc => hPhiInvCHom z hz.1 c hc)
      (fun pt hpt => ⟨hΦSt_Tt_Uc hpt, hΦ_maps hpt⟩)
      (s33b1b1_sheaf_mono hStInvCSheaf hTsSubVc Set.inter_subset_left)
      (s33b1b1_sheaf_mono hStSheaf (Set.inter_subset_left.trans hUcSub) hTtSubVm)
  have hΨInvSheaf : f1IsSheafLocalOpMap Tt Ts ψInv ΦInv := by
    intro V1 V2 hV1o hV1c hV1 hV2o hV2c hV2 hMap
    let D2 := (U_st ∩ Uc) ∩ phiInv_st ⁻¹' V1
    have hD2o : IsOpen D2 := (hPhiInvStAn.mono Set.inter_subset_left).continuousOn.isOpen_inter_preimage (hUsto.inter hUco) hV1o
    have hD2c : f1IsConic D2 := fun z ⟨⟨hz1, hz2⟩, hzV⟩ c hc =>
      ⟨⟨hUstc z hz1 c hc, hUcc z hz2 c hc⟩, by rw [Set.mem_preimage, hPhiInvStHom z hz1 c hc]; exact hV1c _ hzV c hc⟩
    have hComp := hB2a.2.2.2.2.1 V1 D2 V2 straightInv st_c phiInv_st phi_c hD2o hD2c
      (hPhiInvStAn.continuousOn.mono (Set.inter_subset_left.trans Set.inter_subset_left))
      (fun z hz c hc => hPhiInvStHom z hz.1.1 c hc)
      (fun pt hpt => ⟨⟨hPhiC_to_Ust (hV2 hpt), hPhiCMaps (hTsSubVc (hV2 hpt))⟩, hMap hpt⟩)
      (s33b1b1_sheaf_mono hStInvSheaf (hV1.trans hTtSubVm) (Set.inter_subset_left.trans Set.inter_subset_left))
      (s33b1b1_sheaf_mono hStCSheaf (Set.inter_subset_left.trans Set.inter_subset_right) (hV2.trans hTsSubVc))
    exact hComp V1 V2 hV1o hV1c Subset.rfl hV2o hV2c Subset.rfl hMap
  have hΨInvPair : ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ Ts →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ Tt →
      Set.MapsTo Φ V2 V1 → Set.MapsTo ΦInv V1 V2 →
      (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (ψInv (ψ P)) P) ∧
      (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (ψ (ψInv Q)) Q) := by
    intro V1 V2 hV1o hV1c hV1 hV2o hV2c hV2 hM1 hM2
    let W1 := Uc ∩ phiInv_c ⁻¹' V1
    let W2 := U_st ∩ phiInv_st ⁻¹' V2
    have hW1o : IsOpen W1 := hPhiInvCAn.continuousOn.isOpen_inter_preimage hUco hV1o
    have hW1c : f1IsConic W1 := fun z ⟨hzU, hzV⟩ c hc =>
      ⟨hUcc z hzU c hc, by rw [Set.mem_preimage, hPhiInvCHom z hzU c hc]; exact hV1c _ hzV c hc⟩
    have hW2o : IsOpen W2 := hPhiInvStAn.continuousOn.isOpen_inter_preimage hUsto hV2o
    have hW2c : f1IsConic W2 := fun z ⟨hzU, hzV⟩ c hc =>
      ⟨hUstc z hzU c hc, by rw [Set.mem_preimage, hPhiInvStHom z hzU c hc]; exact hV2c _ hzV c hc⟩
    have hW12o : IsOpen (W1 ∩ W2) := hW1o.inter hW2o
    have hW12c : f1IsConic (W1 ∩ W2) := fun z hz c hc => ⟨hW1c z hz.1 c hc, hW2c z hz.2 c hc⟩
    have hW12_Ust : W1 ∩ W2 ⊆ U_st := Set.inter_subset_right.trans Set.inter_subset_left
    have hW12_Uc : W1 ∩ W2 ⊆ Uc := Set.inter_subset_left.trans Set.inter_subset_left
    have hPhiC_V1_W12 : Set.MapsTo phi_c V1 (W1 ∩ W2) := fun pt hpt =>
      ⟨⟨hPhiCMaps (hTsSubVc (hV1 hpt)), by rw [Set.mem_preimage, hPhiCLeft pt (hTsSubVc (hV1 hpt))]; exact hpt⟩,
       ⟨hPhiC_to_Ust (hV1 hpt), hM2 hpt⟩⟩
    have hPhiSt_V2_W12 : Set.MapsTo phi_st V2 (W1 ∩ W2) := fun pt hpt =>
      ⟨⟨hΦSt_Tt_Uc (hV2 hpt), hM1 hpt⟩,
       ⟨hPhiStMaps (hTtSubVm (hV2 hpt)), by rw [Set.mem_preimage, hPhiStLeft pt (hTtSubVm (hV2 hpt))]; exact hpt⟩⟩
    constructor
    · intro m P hP
      have hAn1 : f1ZIsAnalytic m (W1 ∩ W2) (stInv_c P) :=
        ((hStInvCSheaf V1 (W1 ∩ W2) hV1o hV1c (hV1.trans hTsSubVc) hW12o hW12c hW12_Uc
          (fun z hz => hz.1.2)).2.2.2.2.1 m P hP).1
      have hEq1 : f1ZEqOn (W1 ∩ W2) (straightInv (straight (stInv_c P))) (stInv_c P) :=
        hStLeft (W1 ∩ W2) hW12o hW12c hW12_Ust m (stInv_c P) hAn1
      have hEq2 : f1ZEqOn V1 (st_c (straightInv (straight (stInv_c P)))) (st_c (stInv_c P)) :=
        (hStCSheaf (W1 ∩ W2) V1 hW12o hW12c hW12_Uc hV1o hV1c (hV1.trans hTsSubVc)
          hPhiC_V1_W12).1 _ _ hEq1
      exact fun d y hy => (hEq2 d y hy).trans (hStCRight V1 hV1o hV1c (hV1.trans hTsSubVc) m P hP d y hy)
    · intro m Q hQ
      have hAn1 : f1ZIsAnalytic m (W1 ∩ W2) (straightInv Q) :=
        ((hStInvSheaf V2 (W1 ∩ W2) hV2o hV2c (hV2.trans hTtSubVm) hW12o hW12c hW12_Ust
          (fun z hz => hz.2.2)).2.2.2.2.1 m Q hQ).1
      have hEq1 : f1ZEqOn (W1 ∩ W2) (stInv_c (st_c (straightInv Q))) (straightInv Q) :=
        hStCLeft (W1 ∩ W2) hW12o hW12c hW12_Uc m (straightInv Q) hAn1
      have hEq2 : f1ZEqOn V2 (straight (stInv_c (st_c (straightInv Q)))) (straight (straightInv Q)) :=
        (hStSheaf (W1 ∩ W2) V2 hW12o hW12c (hW12_Uc.trans hUcSub) hV2o hV2c (hV2.trans hTtSubVm)
          hPhiSt_V2_W12).1 _ _ hEq1
      exact fun d y hy => (hEq2 d y hy).trans (hStRight V2 hV2o hV2c (hV2.trans hTtSubVm) m Q hQ d y hy)
  -- 4. Call `T_h_4b2b_universal_intertwiner_uniform_v1` with `E_μ := Fin 0 → ℂ`, `χ := id`, `J := 1`.
  have hDet1 : ∀ w : H3ModQ,
      (1 : ℂ) ^ 2 =
        fderiv ℂ (fun u : H3ModQ => u 0) w ![1, 0] * fderiv ℂ (fun u : H3ModQ => u 1) w ![0, 1] -
        fderiv ℂ (fun u : H3ModQ => u 0) w ![0, 1] * fderiv ℂ (fun u : H3ModQ => u 1) w ![1, 0] := by
    intro w
    have h0 : fderiv ℂ (fun u : H3ModQ => u 0) w = ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ => ℂ) (0 : Fin 2) :=
      (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ => ℂ) (0 : Fin 2)).hasFDerivAt.fderiv
    have h1 : fderiv ℂ (fun u : H3ModQ => u 1) w = ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ => ℂ) (1 : Fin 2) :=
      (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ => ℂ) (1 : Fin 2)).hasFDerivAt.fderiv
    rw [h0, h1]; norm_num
  obtain ⟨Ω', Vt', Vs', rZ', rTh', τf, τInvf, _, h0Ω', _,
    hVt'o, _, hqVt', hVt'Sub, hVs'o, _, hqVs', hVs'Sub,
    hrZ', hrZ'_le, hrTh', hrTh'_le, _, _, hMod⟩ :=
    hB2b (Fin 0 → ℂ) Set.univ 0 Vs Vt q δs δs δt δt
      (fun _ => Φ) (fun _ => ΦInv) (fun _ => id) (fun _ => id) (fun _ => lam) (fun _ _ => 1)
      (fun _ => ψ) (fun _ => ψInv)
      isOpen_univ trivial hVso hVsp hVto hVtp (Metric.mem_ball_self hδt) hδs hδs hδt hδt
      (hΦAn.comp analyticOnNhd_snd (fun _ hx => hx.2))
      (hΦInvAn.comp analyticOnNhd_snd (fun _ hx => hx.2))
      analyticOnNhd_snd analyticOnNhd_snd
      (hLamAn.comp analyticOnNhd_snd (fun _ hx => hx.2)) analyticOnNhd_const
      (fun _ _ w hw => ⟨hVtSubVs hw, rfl, (hAxisLaw w hw).1, one_ne_zero, hDet1 w⟩)
      (fun _ _ => ⟨hΦ_maps,
        fun pt hpt => by dsimp only [Φ, ΦInv]; rw [hPhiCRight _ (hΦSt_Tt_Uc hpt), hPhiStLeft _ (hTtSubVm hpt)],
        fun pt hpt c hc => hΦHom_t1 pt (hTtSubT1 hpt) c hc,
        hΦSymp, fun w hw t ht => ((hAxisLaw w hw).2 t ht).1⟩)
      (fun _ _ => hΨSheaf) (fun _ _ => hΨInvSheaf) (fun _ _ => hΨInvPair)
      (fun V1 V2 m P hV1o hV1c hV1 hV2o hV2c hV2 hMap hP => by
        have h1 := ((hΨSheaf V1 V2 hV1o hV1c hV1 hV2o hV2c hV2 (hMap 0 trivial)).2.2.2.2.1 m (P 0)
          (s33b1b1_an_of_const_family hP)).1
        have hEq : (fun μ : Fin 0 → ℂ => ψ (P μ)) = fun _ => ψ (P 0) :=
          funext fun μ => congr_arg (fun a => ψ (P a)) (Subsingleton.elim μ 0)
        rw [hEq]; exact s33b1b1_const_family_of_an h1)
      (fun V1 V2 m Q hV1o hV1c hV1 hV2o hV2c hV2 hMap hQ => by
        have h1 := ((hΨInvSheaf V2 V1 hV2o hV2c hV2 hV1o hV1c hV1 (hMap 0 trivial)).2.2.2.2.1 m (Q 0)
          (s33b1b1_an_of_const_family hQ)).1
        have hEq : (fun μ : Fin 0 → ℂ => ψInv (Q μ)) = fun _ => ψInv (Q 0) :=
          funext fun μ => congr_arg (fun a => ψInv (Q a)) (Subsingleton.elim μ 0)
        rw [hEq]; exact s33b1b1_const_family_of_an h1)
  -- 5. Assemble the common open ball `Wq ⊆ Vt' ∩ Vs'` and local linearity on every open `V1 ⊆ Wq`.
  obtain ⟨ρq, hρq, hBallq⟩ := Metric.isOpen_iff.mp (hVt'o.inter hVs'o) q ⟨hqVt', hqVs'⟩
  let Wq := Metric.ball q ρq
  let rZq := min rZ' δs
  let rThq := min rTh' δs
  have hWqVt' : Wq ⊆ Vt' := hBallq.trans Set.inter_subset_left
  have hWqVs' : Wq ⊆ Vs' := hBallq.trans Set.inter_subset_right
  have hWqVt : Wq ⊆ Vt := hWqVt'.trans hVt'Sub
  have hWqVm : Wq ⊆ V_mod := hWqVt.trans (hVtSubVs.trans hVsVm)
  have hrZq : 0 < rZq := lt_min hrZ' hδs
  have hrThq : 0 < rThq := lt_min hrTh' hδs
  have hrZq_le : rZq ≤ rZ := le_trans (min_le_right _ _) hδsZm
  have hrThq_le : rThq ≤ rTh := le_trans (min_le_right _ _) hδsThm
  have hTwq_Tt : h3Tube Wq rZq rThq ⊆ Tt :=
    s33b1b1_tube_mono hWqVt ((min_le_left _ _).trans hrZ'_le) ((min_le_left _ _).trans hrTh'_le)
  have hTwq_Ts : h3Tube Wq rZq rThq ⊆ Ts :=
    s33b1b1_tube_mono (hWqVs'.trans hVs'Sub) (min_le_right _ _) (min_le_right _ _)
  have hMod0 := hMod.1 0 h0Ω'
  have hSemi : ∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
      IsOpen V1 → V1 ⊆ Wq → IsOpen V2 → V2 ⊆ Wq →
      0 < rZ1 → rZ1 ≤ rZq → 0 < rTh1 → rTh1 ≤ rThq →
      0 < rZ2 → rZ2 ≤ rZq → 0 < rTh2 → rTh2 ≤ rThq →
      V2 ⊆ V1 → Set.MapsTo Φ (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
      h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2)
        h4GermStdModAct h4GermStdModAct ψ (τf 0) :=
    fun V1 V2 rZ1 rTh1 rZ2 rTh2 h1o h1s h2o h2s hz1 hz1l ht1 ht1l hz2 hz2l ht2 ht2l h21 hMap =>
      hMod0.2.1 V1 V2 rZ1 rTh1 rZ2 rTh2 h1o (h1s.trans hWqVs') h2o (h2s.trans hWqVt')
        hz1 (hz1l.trans (min_le_right _ _)) ht1 (ht1l.trans (min_le_right _ _))
        hz2 (hz2l.trans (min_le_left _ _)) ht2 (ht2l.trans (min_le_left _ _)) h21 hMap
  have hSemiInv : ∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
      IsOpen V1 → V1 ⊆ Wq → IsOpen V2 → V2 ⊆ Wq →
      0 < rZ1 → rZ1 ≤ rZq → 0 < rTh1 → rTh1 ≤ rThq →
      0 < rZ2 → rZ2 ≤ rZq → 0 < rTh2 → rTh2 ≤ rThq →
      V1 ⊆ V2 → Set.MapsTo ΦInv (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
      h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1)
        h4GermStdModAct h4GermStdModAct ψInv (τInvf 0) :=
    fun V1 V2 rZ1 rTh1 rZ2 rTh2 h1o h1s h2o h2s hz1 hz1l ht1 ht1l hz2 hz2l ht2 ht2l h12 hMap =>
      hMod0.2.2.1 V1 V2 rZ1 rTh1 rZ2 rTh2 h1o (h1s.trans hWqVs') h2o (h2s.trans hWqVt')
        hz1 (hz1l.trans (min_le_right _ _)) ht1 (ht1l.trans (min_le_right _ _))
        hz2 (hz2l.trans (min_le_left _ _)) ht2 (ht2l.trans (min_le_left _ _)) h12 hMap
  have hLinAll : ∀ V1 : Set H3ModQ, IsOpen V1 → V1 ⊆ Wq →
      (∀ d m1 m2, opModIsAnalytic d (h1SymbolCone V1) m1 → opModIsAnalytic d (h1SymbolCone V1) m2 →
        opModEqOn (h1SymbolCone V1) m1 m2 →
        opModEqOn (h1SymbolCone V1) (τf 0 m1) (τf 0 m2) ∧ opModEqOn (h1SymbolCone V1) (τInvf 0 m1) (τInvf 0 m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d (h1SymbolCone V1) m1 → opModIsAnalytic d (h1SymbolCone V1) m2 →
        opModEqOn (h1SymbolCone V1) (τf 0 (opModAdd m1 m2)) (opModAdd (τf 0 m1) (τf 0 m2)) ∧
        opModEqOn (h1SymbolCone V1) (τInvf 0 (opModAdd m1 m2)) (opModAdd (τInvf 0 m1) (τInvf 0 m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d (h1SymbolCone V1) v →
        opModEqOn (h1SymbolCone V1) (τf 0 (opModSmul c v)) (opModSmul c (τf 0 v)) ∧
        opModEqOn (h1SymbolCone V1) (τInvf 0 (opModSmul c v)) (opModSmul c (τInvf 0 v))) ∧
      (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v →
        opModIsAnalytic d (h1SymbolCone V1) (τf 0 v) ∧ opModIsAnalytic d (h1SymbolCone V1) (τInvf 0 v)) ∧
      (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v →
        opModEqOn (h1SymbolCone V1) (τInvf 0 (τf 0 v)) v ∧ opModEqOn (h1SymbolCone V1) (τf 0 (τInvf 0 v)) v) := by
    intro V1 h1o h1s
    have hLocF : ∀ w ∈ V1, ∃ δ : ℝ, 0 < δ ∧ Metric.ball w δ ⊆ V1 ∧
        h4IsOpModSemiOn (h3Tube V1 rZq rThq) (h1SymbolCone V1) (h1SymbolCone (Metric.ball w δ))
          h4GermStdModAct h4GermStdModAct ψ (τf 0) := by
      intro w hw
      have hAx := hAxisLaw w (hWqVt (h1s hw))
      have hMem : Φ (![0, w 0, w 1], ![1, 0, 0]) ∈ h3Tube V1 rZq rThq := by
        rw [(hAx.2 1 one_ne_zero).1, mul_one]; exact s33b1b1_tube_axis_mem hw hrZq hrThq hAx.1
      have hCont : ContinuousAt Φ (![0, w 0, w 1], ![1, 0, 0]) :=
        (hΦAn _ (hTwq_Tt (s33b1b1_tube_axis_mem (h1s hw) hrZq hrThq one_ne_zero))).continuousAt
      obtain ⟨δ, hδ, hBSub, hδZ, hδTh, hMap⟩ := s33b1b1_shrink_tube_mapsTo (s33b1b1_tube_open h1o)
        (s33b1b1_tube_conic V1 rZq rThq) h1o hw hrZq hrThq hCont
        (fun pt hpt c hc => hΦHom_t1 pt (hTtSubT1 (hTwq_Tt (s33b1b1_tube_mono h1s (le_refl _) (le_refl _) hpt))) c hc)
        hMem
      exact ⟨δ, hδ, hBSub, hSemi V1 (Metric.ball w δ) rZq rThq δ δ h1o h1s Metric.isOpen_ball
        (hBSub.trans h1s) hrZq (le_refl _) hrThq (le_refl _) hδ hδZ hδ hδTh hBSub hMap⟩
    have hLocI : ∀ w ∈ V1, ∃ δ : ℝ, 0 < δ ∧ Metric.ball w δ ⊆ V1 ∧
        h4IsOpModSemiOn (h3Tube V1 rZq rThq) (h1SymbolCone V1) (h1SymbolCone (Metric.ball w δ))
          h4GermStdModAct h4GermStdModAct ψInv (τInvf 0) := by
      intro w hw
      have hAx := hAxisLaw w (hWqVt (h1s hw))
      have hMem : ΦInv (![0, w 0, w 1], ![1, 0, 0]) ∈ h3Tube V1 rZq rThq := by
        rw [(hAx.2 1 one_ne_zero).2, mul_one]; exact s33b1b1_tube_axis_mem hw hrZq hrThq (inv_ne_zero hAx.1)
      have hCont : ContinuousAt ΦInv (![0, w 0, w 1], ![1, 0, 0]) :=
        (hΦInvAn _ (hTwq_Ts (s33b1b1_tube_axis_mem (h1s hw) hrZq hrThq one_ne_zero))).continuousAt
      obtain ⟨δ, hδ, hBSub, hδZ, hδTh, hMap⟩ := s33b1b1_shrink_tube_mapsTo (s33b1b1_tube_open h1o)
        (s33b1b1_tube_conic V1 rZq rThq) h1o hw hrZq hrThq hCont
        (fun pt hpt c hc => by
          have h1 : pt ∈ Ts := hTwq_Ts (s33b1b1_tube_mono h1s (le_refl _) (le_refl _) hpt)
          dsimp only [ΦInv]; rw [hPhiCHom pt (hTsSubVc h1) c hc, hPhiInvStHom _ (hPhiC_to_Ust h1) c hc])
        hMem
      exact ⟨δ, hδ, hBSub, hSemiInv (Metric.ball w δ) V1 δ δ rZq rThq Metric.isOpen_ball
        (hBSub.trans h1s) h1o h1s hδ hδZ hδ hδTh hrZq (le_refl _) hrThq (le_refl _) hBSub hMap⟩
    have hInvV1 := hMod0.2.2.2 V1 V1 h1o (h1s.trans hWqVs') h1o (h1s.trans hWqVt') (fun _ h => h) (fun _ h => h)
    refine ⟨fun d m1 m2 h1 h2 hEq => ⟨fun k pt ⟨hqV, ht⟩ => ?_, fun k pt ⟨hqV, ht⟩ => ?_⟩,
      fun d m1 m2 h1 h2 => ⟨fun k pt ⟨hqV, ht⟩ => ?_, fun k pt ⟨hqV, ht⟩ => ?_⟩,
      fun d c v hv => ⟨fun k pt ⟨hqV, ht⟩ => ?_, fun k pt ⟨hqV, ht⟩ => ?_⟩,
      fun d v hv => ⟨s33b1b1_opMod_local h1o fun w hw => ?_, s33b1b1_opMod_local h1o fun w hw => ?_⟩,
      fun d v hv => ⟨hInvV1.1 d v hv, hInvV1.2 d v hv⟩⟩
    · obtain ⟨δ, hδ, _, hS⟩ := hLocF ![pt.1.1, pt.1.2] hqV; exact hS.1 d m1 m2 h1 h2 hEq k pt ⟨Metric.mem_ball_self hδ, ht⟩
    · obtain ⟨δ, hδ, _, hS⟩ := hLocI ![pt.1.1, pt.1.2] hqV; exact hS.1 d m1 m2 h1 h2 hEq k pt ⟨Metric.mem_ball_self hδ, ht⟩
    · obtain ⟨δ, hδ, _, hS⟩ := hLocF ![pt.1.1, pt.1.2] hqV; exact hS.2.1 d m1 m2 h1 h2 k pt ⟨Metric.mem_ball_self hδ, ht⟩
    · obtain ⟨δ, hδ, _, hS⟩ := hLocI ![pt.1.1, pt.1.2] hqV; exact hS.2.1 d m1 m2 h1 h2 k pt ⟨Metric.mem_ball_self hδ, ht⟩
    · obtain ⟨δ, hδ, _, hS⟩ := hLocF ![pt.1.1, pt.1.2] hqV; exact hS.2.2.1 d c v hv k pt ⟨Metric.mem_ball_self hδ, ht⟩
    · obtain ⟨δ, hδ, _, hS⟩ := hLocI ![pt.1.1, pt.1.2] hqV; exact hS.2.2.1 d c v hv k pt ⟨Metric.mem_ball_self hδ, ht⟩
    · obtain ⟨δ, hδ, hBSub, hS⟩ := hLocF w hw
      exact ⟨Metric.ball w δ, τf 0 v, Metric.isOpen_ball, Metric.mem_ball_self hδ, hBSub, hS.2.2.2.1 d v hv, fun _ _ _ => rfl⟩
    · obtain ⟨δ, hδ, hBSub, hS⟩ := hLocI w hw
      exact ⟨Metric.ball w δ, τInvf 0 v, Metric.isOpen_ball, Metric.mem_ball_self hδ, hBSub, hS.2.2.2.1 d v hv, fun _ _ _ => rfl⟩
  exact ⟨Wq, rZq, rThq, Uc, phiInv_c, stInv_c, τf 0, τInvf 0,
    Metric.isOpen_ball, Metric.mem_ball_self hρq, hWqVm,
    hrZq, hrZq_le, le_trans (min_le_right _ _) (hδsZc.trans hrZc'_le),
    hrThq, hrThq_le, le_trans (min_le_right _ _) (hδsThc.trans hrThc'_le),
    hUco, hUcc, hUcSub,
    hPhiCAn.mono (hTwq_Ts.trans hTsSubVc), hPhiInvCAn,
    fun pt hpt c hc => hPhiCHom pt (hTsSubVc (hTwq_Ts hpt)) c hc, hPhiInvCHom,
    fun _ h => hPhiCMaps (hTsSubVc (hTwq_Ts h)),
    fun _ h => hPhiC_to_Ust (hTwq_Ts h),
    fun _ h => hΦSt_Tt_Uc (hTwq_Tt h),
    fun _ h => hPhiCLeft _ (hTsSubVc (hTwq_Ts h)), hPhiCRight,
    s33b1b1_sheaf_mono hStInvCSheaf (hTwq_Ts.trans hTsSubVc) Subset.rfl,
    hStCLeft, fun V2 h1 h2 h3 => hStCRight V2 h1 h2 (h3.trans (hTwq_Ts.trans hTsSubVc)),
    fun pt ⟨hqw, ht⟩ => hMod0.1 pt ⟨hWqVt' hqw, ht⟩,
    fun w hw => ⟨lam w, (hAxisLaw w (hWqVt hw)).1, (hAxisLaw w (hWqVt hw)).2⟩,
    hSemi, hSemiInv, hLinAll,
    s33b1b1_sheaf_mono hΨSheaf hTwq_Ts hTwq_Tt,
    fun V1 V2 h1o h1c h1s h2o h2c h2s hM1 hM2 =>
      hΨInvPair V1 V2 h1o h1c (h1s.trans hTwq_Ts) h2o h2c (h2s.trans hTwq_Tt) hM1 hM2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
