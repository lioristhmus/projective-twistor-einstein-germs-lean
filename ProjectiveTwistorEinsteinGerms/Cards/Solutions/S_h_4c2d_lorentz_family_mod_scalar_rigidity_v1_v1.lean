module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_faithfulness_and_mod_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_scalar_rigidity_v1

/-!
# Proof of S3.4a1m1 (`S_h_4c2d_lorentz_family_mod_scalar_rigidity_v1_v1`)

Proves `T_h_4c2d_lorentz_family_mod_scalar_rigidity_v1`:
- Section 1: Basic `h3Tube`, `h1SymbolCone`, and `opModIsAnalytic` helpers (monotonicity,
  congruence, add/smul closure, zero-principal-symbol drop shift, and local conic tube pullback).
- Section 2: Clause (1) — Local `End(ℳ_0) = ℂ` scalar rigidity via `T_h_4c2b` (1a)/(1b) and
  `T_h_4b2a` (1).2.2.
- Section 3: Clauses (2a)–(2d) — `H1RootGermV1` invariance under `f1FirstUnitClass`,
  `ℂ`-homogeneity of `h1GermAngularReadV1`, `νs * νt`-cancelled angular-read extraction from
  `h4GluedSliceWindowSlitMarkComparisonV1`, and `h4SingleRootSliceLineV1` evaluation formula.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Tube, Cone, and `opModIsAnalytic` Primitives -/

private lemma s34a1m1_vec2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun l => by fin_cases l <;> rfl

private lemma s34a1m1_h1SymbolCone_open {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) := by
  have h1 : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) := by
    refine continuous_pi fun l => ?_
    fin_cases l
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
  exact (hVo.preimage h1).inter (isOpen_ne.preimage continuous_snd)

private lemma s34a1m1_h1SymbolCone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩

private lemma s34a1m1_h3Tube_open {V : Set H3ModQ} {rZ rTh : ℝ} (hVo : IsOpen V) :
    IsOpen (h3Tube V rZ rTh) := by
  have hp0 : Continuous (fun z : F1PhasePt => z.2 0) := (continuous_apply 0).comp continuous_snd
  have hbase : Continuous h3BaseQ := by
    refine continuous_pi fun l => ?_
    fin_cases l
    · exact (continuous_apply 1).comp continuous_fst
    · exact (continuous_apply 2).comp continuous_fst
  have hy0 : Continuous (fun z : F1PhasePt => ‖z.1 0‖) :=
    continuous_norm.comp ((continuous_apply 0).comp continuous_fst)
  have h1 : IsOpen {z : F1PhasePt | z.2 0 ≠ 0} := isOpen_ne.preimage hp0
  have h2 : IsOpen {z : F1PhasePt | h3BaseQ z ∈ V} := hVo.preimage hbase
  have h3 : IsOpen {z : F1PhasePt | ‖z.1 0‖ < rZ} := isOpen_Iio.preimage hy0
  have hth : ∀ k : Fin 3, ContinuousOn (fun z : F1PhasePt => ‖z.2 k / z.2 0‖)
      {z : F1PhasePt | z.2 0 ≠ 0} := fun k =>
    continuous_norm.comp_continuousOn
      (((continuous_apply k).comp continuous_snd).continuousOn.div hp0.continuousOn fun _ hz => hz)
  have h4 : IsOpen {z : F1PhasePt | z.2 0 ≠ 0 ∧ ‖z.2 1 / z.2 0‖ < rTh} :=
    (hth 1).isOpen_inter_preimage h1 isOpen_Iio
  have h5 : IsOpen {z : F1PhasePt | z.2 0 ≠ 0 ∧ ‖z.2 2 / z.2 0‖ < rTh} :=
    (hth 2).isOpen_inter_preimage h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh =
      ((({z : F1PhasePt | z.2 0 ≠ 0} ∩ {z | h3BaseQ z ∈ V}) ∩ {z | ‖z.1 0‖ < rZ}) ∩
        {z | z.2 0 ≠ 0 ∧ ‖z.2 1 / z.2 0‖ < rTh}) ∩
        {z | z.2 0 ≠ 0 ∧ ‖z.2 2 / z.2 0‖ < rTh} := by
    ext z; simp only [h3Tube, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [hEq]
  exact (((h1.inter h2).inter h3).inter h4).inter h5

private lemma s34a1m1_h3Tube_conic {V : Set H3ModQ} {rZ rTh : ℝ} :
    f1IsConic (h3Tube V rZ rTh) := by
  intro z hz c hc
  refine ⟨mul_ne_zero hc hz.1, hz.2.1, hz.2.2.1, ?_, ?_⟩
  · change ‖(c * z.2 1) / (c * z.2 0)‖ < rTh
    rw [mul_div_mul_left _ _ hc]; exact hz.2.2.2.1
  · change ‖(c * z.2 2) / (c * z.2 0)‖ < rTh
    rw [mul_div_mul_left _ _ hc]; exact hz.2.2.2.2

private lemma s34a1m1_h3Tube_mono {V1 V2 : Set H3ModQ} {rZ1 rZ2 rTh1 rTh2 : ℝ}
    (hV : V1 ⊆ V2) (hrZ : rZ1 ≤ rZ2) (hrTh : rTh1 ≤ rTh2) :
    h3Tube V1 rZ1 rTh1 ⊆ h3Tube V2 rZ2 rTh2 := fun _ hz =>
  ⟨hz.1, hV hz.2.1, lt_of_lt_of_le hz.2.2.1 hrZ,
   lt_of_lt_of_le hz.2.2.2.1 hrTh, lt_of_lt_of_le hz.2.2.2.2 hrTh⟩

private lemma s34a1m1_axis_mem_h3Tube {V : Set H3ModQ} {rZ rTh : ℝ} {q : H3ModQ}
    (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) :
    h1SymbolAxis q ∈ h3Tube V rZ rTh := by
  refine ⟨one_ne_zero, ?_, ?_, ?_, ?_⟩
  · have hqEq : h3BaseQ (h1SymbolAxis q) = q := funext fun l => by fin_cases l <;> rfl
    rwa [hqEq]
  · simp [h1SymbolAxis, hrZ]
  · simp [h1SymbolAxis, hrTh]
  · simp [h1SymbolAxis, hrTh]

private lemma s34a1m1_conic_mapsTo_tube {V : Set H3ModQ} {rZ rTh : ℝ}
    (hVo : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    {q : H3ModQ} (hq : q ∈ V)
    {G : Set F1PhasePt} (hGo : IsOpen G) (hGc : f1IsConic G)
    {f : F1PhasePt → F1PhasePt}
    (hf_cont : ContinuousAt f (h1SymbolAxis q))
    (hf_conic : ∀ z ∈ h3Tube V rZ rTh, ∀ c : ℂ, c ≠ 0 → f (z.1, c • z.2) = ((f z).1, c • (f z).2))
    (hf_mem : f (h1SymbolAxis q) ∈ G) :
    ∃ (V' : Set H3ModQ) (rZ' rTh' : ℝ),
      IsOpen V' ∧ q ∈ V' ∧ V' ⊆ V ∧ 0 < rZ' ∧ rZ' ≤ rZ ∧ 0 < rTh' ∧ rTh' ≤ rTh ∧
      Set.MapsTo f (h3Tube V' rZ' rTh') G := by
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hf_cont.preimage_mem_nhds (hGo.mem_nhds hf_mem))
  obtain ⟨δ0, hδ0, hVball⟩ := Metric.isOpen_iff.mp hVo q hq
  let δ := min δ0 ε
  have hδ : 0 < δ := lt_min hδ0 hε
  let rZ' := min rZ (ε / 2)
  let rTh' := min rTh (ε / 2)
  have hrZ' : 0 < rZ' := lt_min hrZ (half_pos hε)
  have hrTh' : 0 < rTh' := lt_min hrTh (half_pos hε)
  refine ⟨Metric.ball q δ, rZ', rTh', Metric.isOpen_ball, Metric.mem_ball_self hδ,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hVball,
    hrZ', min_le_left _ _, hrTh', min_le_left _ _, fun z hz => ?_⟩
  have hc : z.2 0 ≠ 0 := hz.1
  let z0 : F1PhasePt := (z.1, (z.2 0)⁻¹ • z.2)
  have hz_sub : z ∈ h3Tube V rZ rTh :=
    s34a1m1_h3Tube_mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hVball)
      (min_le_left _ _) (min_le_left _ _) hz
  have hz0_in : z0 ∈ h3Tube V rZ rTh := s34a1m1_h3Tube_conic z hz_sub _ (inv_ne_zero hc)
  have hz0_ball : z0 ∈ Metric.ball (h1SymbolAxis q) ε := by
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [dist_pi_lt_iff hε]
      intro l
      fin_cases l
      · change dist (z.1 0) 0 < ε
        rw [dist_zero_right]
        exact lt_of_lt_of_le hz.2.2.1 (le_trans (min_le_right _ _) (half_lt_self hε).le)
      · have h1 := dist_le_pi_dist (h3BaseQ z) q 0
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le (Metric.mem_ball.mp hz.2.1) (min_le_right _ _))
      · have h2 := dist_le_pi_dist (h3BaseQ z) q 1
        exact lt_of_le_of_lt h2 (lt_of_lt_of_le (Metric.mem_ball.mp hz.2.1) (min_le_right _ _))
    · rw [dist_pi_lt_iff hε]
      intro l
      fin_cases l
      · change dist ((z.2 0)⁻¹ * z.2 0) 1 < ε
        rw [inv_mul_cancel₀ hc, dist_self]; exact hε
      · change dist ((z.2 0)⁻¹ * z.2 1) 0 < ε
        rw [dist_zero_right, ← div_eq_inv_mul]
        exact lt_of_lt_of_le hz.2.2.2.1 (le_trans (min_le_right _ _) (half_lt_self hε).le)
      · change dist ((z.2 0)⁻¹ * z.2 2) 0 < ε
        rw [dist_zero_right, ← div_eq_inv_mul]
        exact lt_of_lt_of_le hz.2.2.2.2 (le_trans (min_le_right _ _) (half_lt_self hε).le)
  have hfz0 : f z0 ∈ G := hBall hz0_ball
  have hz_eq : z = (z0.1, z.2 0 • z0.2) :=
    Prod.ext rfl (by simp [z0, smul_smul, mul_inv_cancel₀ hc])
  rw [hz_eq, hf_conic z0 hz0_in (z.2 0) hc]
  exact hGc (f z0) hfz0 (z.2 0) hc

private lemma s34a1m1_opModToH3Set_open {W : Set ((ℂ × ℂ) × ℂ)} (hWo : IsOpen W) :
    IsOpen (opModToH3Set W) := by
  have hCont : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
    (((continuous_apply 0).comp continuous_fst).prodMk
      ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  exact hWo.preimage hCont

private lemma s34a1m1_opModEqOn_symm {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h : opModEqOn W m1 m2) : opModEqOn W m2 m1 :=
  fun d pt hpt => (h d pt hpt).symm

private lemma s34a1m1_opModEqOn_trans {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 m3 : OpModSec}
    (h12 : opModEqOn W m1 m2) (h23 : opModEqOn W m2 m3) : opModEqOn W m1 m3 :=
  fun d pt hpt => (h12 d pt hpt).trans (h23 d pt hpt)

private lemma s34a1m1_opModIsAnalytic_mono {d : ℤ} {W W' : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hW'o : IsOpen W')
    (hW'c : ∀ pt ∈ W', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W')
    (hSub : W' ⊆ W) (hv : opModIsAnalytic d W v) : opModIsAnalytic d W' v := by
  have hH3Sub : opModToH3Set W' ⊆ opModToH3Set W := fun _ h => hSub h
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hSub hpt),
    s34a1m1_opModToH3Set_open hW'o, fun qt hqt c hc => (hW'c _ hqt).2 c hc,
    fun qt hqt => (hW'c _ hqt).1, fun r =>
      ⟨(hv.2.2.2.2.1 r).1.mono hH3Sub, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hH3Sub hqt) c hc⟩,
    fun K hK hKW' => hv.2.2.2.2.2 K hK (hKW'.trans hH3Sub)⟩

private lemma s34a1m1_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (hm1 : opModIsAnalytic d W m1) (hEq : opModEqOn W m1 m2) : opModIsAnalytic d W m2 := by
  refine ⟨fun k hk pt hpt => (hEq k pt hpt).symm.trans (hm1.1 k hk pt hpt),
    hm1.2.1, hm1.2.2.1, hm1.2.2.2.1, fun r => ?_, fun K hK hKW => ?_⟩
  · refine ⟨fun qt hqt => ((hm1.2.2.2.2.1 r).1 qt hqt).congr
      (Filter.eventually_of_mem (hm1.2.1.mem_nhds hqt) fun x hx => (hEq (d - r) _ hx)), fun qt hqt c hc => ?_⟩
    change m2 (d - r) (qt.1 0, qt.1 1) (c * qt.2) = c ^ (d - r) * m2 (d - r) (qt.1 0, qt.1 1) qt.2
    rw [← hEq (d - r) ((qt.1 0, qt.1 1), c * qt.2) (hm1.2.2.1 qt hqt c hc),
      ← hEq (d - r) ((qt.1 0, qt.1 1), qt.2) hqt]
    exact (hm1.2.2.2.2.1 r).2 qt hqt c hc
  · obtain ⟨M, A, hM, hA, hB⟩ := hm1.2.2.2.2.2 K hK hKW
    exact ⟨M, A, hM, hA, fun r qt hqt => by
      change ‖m2 (d - r) (qt.1 0, qt.1 1) qt.2‖ ≤ _
      rw [← hEq (d - r) _ (hKW hqt)]
      exact hB r qt hqt⟩

private lemma s34a1m1_opModIsAnalytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (hm1 : opModIsAnalytic d W m1) (hm2 : opModIsAnalytic d W m2) :
    opModIsAnalytic d W (opModAdd m1 m2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, hm1.1 k hk pt hpt, hm2.1 k hk pt hpt],
    hm1.2.1, hm1.2.2.1, hm1.2.2.2.1, fun r => ?_, fun K hK hKW => ?_⟩
  · refine ⟨(hm1.2.2.2.2.1 r).1.add (hm2.2.2.2.2.1 r).1, fun qt hqt c hc => ?_⟩
    change m1 (d - r) (qt.1 0, qt.1 1) (c * qt.2) + m2 (d - r) (qt.1 0, qt.1 1) (c * qt.2) =
      c ^ (d - r) * (m1 (d - r) (qt.1 0, qt.1 1) qt.2 + m2 (d - r) (qt.1 0, qt.1 1) qt.2)
    have h1 := (hm1.2.2.2.2.1 r).2 qt hqt c hc
    have h2 := (hm2.2.2.2.2.1 r).2 qt hqt c hc
    dsimp only [h3ModPiece, opModToH3Form] at h1 h2
    rw [h1, h2]; ring
  · obtain ⟨M1, A1, hM1, hA1, hB1⟩ := hm1.2.2.2.2.2 K hK hKW
    obtain ⟨M2, A2, hM2, hA2, hB2⟩ := hm2.2.2.2.2.2 K hK hKW
    refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _),
      fun r qt hqt => ?_⟩
    have h1 := hB1 r qt hqt
    have h2 := hB2 r qt hqt
    have hPow1 : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ hA1.le (le_max_left _ _) r
    have hPow2 : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ hA2.le (le_max_right _ _) r
    have hFac : (0 : ℝ) ≤ (r.factorial : ℝ) := Nat.cast_nonneg _
    calc ‖opModToH3Form d (opModAdd m1 m2) r qt.1 qt.2‖
        ≤ ‖opModToH3Form d m1 r qt.1 qt.2‖ + ‖opModToH3Form d m2 r qt.1 qt.2‖ := norm_add_le _ _
      _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add h1 h2
      _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow1 hM1) hFac)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow2 hM2) hFac)
      _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring

private lemma s34a1m1_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {c : ℂ} {v : OpModSec}
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1, fun r => ?_, fun K hK hKW => ?_⟩
  · refine ⟨analyticOnNhd_const.mul (hv.2.2.2.2.1 r).1, fun qt hqt s hs => ?_⟩
    change c * v (d - r) (qt.1 0, qt.1 1) (s * qt.2) = s ^ (d - r) * (c * v (d - r) (qt.1 0, qt.1 1) qt.2)
    have h1 := (hv.2.2.2.2.1 r).2 qt hqt s hs
    dsimp only [h3ModPiece, opModToH3Form] at h1
    rw [h1]; ring
  · obtain ⟨M, A, hM, hA, hB⟩ := hv.2.2.2.2.2 K hK hKW
    refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
    calc ‖opModToH3Form d (opModSmul c v) r qt.1 qt.2‖
        = ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖ := norm_mul c _
      _ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hB r qt hqt) (norm_nonneg c)
      _ = (‖c‖ * M) * A ^ r * (r.factorial : ℝ) := by ring

private lemma s34a1m1_opModIsAnalytic_zero_drop {W : Set ((ℂ × ℂ) × ℂ)} {w : OpModSec}
    (hw : opModIsAnalytic 0 W w) (h0 : ∀ pt ∈ W, opModPrincipal 0 w pt.1 pt.2 = 0) :
    opModIsAnalytic (-1) W w := by
  have hpow : ∀ r : ℕ, (r + 1 : ℝ) ≤ (2 : ℝ) ^ r := fun r => by
    induction r with
    | zero => norm_num
    | succ n ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.one_le_two_pow
      rw [pow_succ]; push_cast; linarith
  refine ⟨fun k hk pt hpt => ?_, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun r => ?_, fun K hK hKW => ?_⟩
  · by_cases hk0 : k = 0
    · subst hk0; exact h0 pt hpt
    · exact hw.1 k (by omega) pt hpt
  · have hEq : h3ModPiece (opModToH3Form (-1) w) r = h3ModPiece (opModToH3Form 0 w) (r + 1) := by
      funext qt; dsimp [h3ModPiece, opModToH3Form]; congr 1; omega
    have hDeg : (-1 : ℤ) - (r : ℤ) = (0 : ℤ) - ((r + 1 : ℕ) : ℤ) := by omega
    rw [hEq, hDeg]
    exact hw.2.2.2.2.1 (r + 1)
  · obtain ⟨M, A, hM, hA, hB⟩ := hw.2.2.2.2.2 K hK hKW
    refine ⟨M * A, 2 * A, mul_nonneg hM hA.le, by positivity, fun r qt hqt => ?_⟩
    have hEq : opModToH3Form (-1) w r qt.1 qt.2 = opModToH3Form 0 w (r + 1) qt.1 qt.2 := by
      dsimp [opModToH3Form]; congr 1; omega
    rw [hEq]
    calc ‖opModToH3Form 0 w (r + 1) qt.1 qt.2‖
        ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := hB (r + 1) qt hqt
      _ = M * A ^ (r + 1) * ((r + 1 : ℝ) * (r.factorial : ℝ)) := by
          rw [Nat.factorial_succ]; push_cast; ring
      _ ≤ M * A ^ (r + 1) * ((2 : ℝ) ^ r * (r.factorial : ℝ)) := by
          have hMA : 0 ≤ M * A ^ (r + 1) := mul_nonneg hM (pow_nonneg hA.le _)
          have hFac : (0 : ℝ) ≤ (r.factorial : ℝ) := Nat.cast_nonneg _
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hpow r) hFac) hMA
      _ = (M * A) * (2 * A) ^ r * (r.factorial : ℝ) := by rw [mul_pow, pow_succ]; ring

/-! ### Section 2: Clause (1) — Local `End(ℳ_0) = ℂ` Scalar Rigidity -/

private lemma s34a1m1_scalar_rigidity
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2b : T_h_4c2b_faithfulness_and_mod_gluing_v1)
    {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (i : ι) (j : κ)
    (V_s V_t : Set H3ModQ) (q_t0 : H3ModQ)
    (angle angleInv : H3ModQ → H3ModQ)
    (U1_dom U2_dom : Set F1PhasePt)
    (Φ : F1PhasePt → F1PhasePt) (psi_op : F1ZSym → F1ZSym)
    (L R LInv : OpModSec → OpModSec)
    (hSec1 : ∀ a, O1.UOp a ⊆ f1ConicSector)
    (hSec2 : ∀ b, O2.UOp b ⊆ f1ConicSector)
    (hMod1 : OpIsLocallyStandardModuleAtV2 O1 0)
    (hMod2 : OpIsLocallyStandardModuleAtV2 O2 0)
    (hVso : IsOpen V_s) (hVto : IsOpen V_t) (hqt0 : q_t0 ∈ V_t)
    (hAng_c : ContinuousOn angle V_t) (hAngInv_c : ContinuousOn angleInv V_s)
    (hAng_LR : ∀ q ∈ V_t, angle q ∈ V_s ∧ angleInv (angle q) = q)
    (hAng_RL : ∀ q ∈ V_s, angleInv q ∈ V_t ∧ angle (angleInv q) = q)
    (hWs_dom : h1SymbolCone V_s ⊆ O1.modDom 0 i)
    (hWt_dom : h1SymbolCone V_t ⊆ O2.modDom 0 j)
    (hLift1 : OpModDomLiftsInto O1 0 i U1_dom (h1SymbolCone V_s))
    (hLift2 : OpModDomLiftsInto O2 0 j U2_dom (h1SymbolCone V_t))
    (hΦ_c : ContinuousOn Φ U2_dom)
    (hΦ_conic : ∀ z ∈ U2_dom, ∀ c : ℂ, c ≠ 0 → Φ (z.1, c • z.2) = ((Φ z).1, c • (Φ z).2))
    (_hΦ_map : Set.MapsTo Φ U2_dom U1_dom)
    (hΦ_sky : ∀ q ∈ V_t, ∀ t : ℂ, t ≠ 0 → ∃ t' : ℂ, t' ≠ 0 ∧
      Φ (h1SymbolSkyLift O2 0 j ((q 0, q 1), t)) =
        h1SymbolSkyLift O1 0 i ((angle q 0, angle q 1), t'))
    (hpsi_sl : f1IsSheafLocalOpMap U1_dom U2_dom psi_op Φ)
    (hLR_alg : ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s → IsOpen V2 → V2 ⊆ V_t →
      Set.MapsTo angle V2 V1 → Set.MapsTo angleInv V1 V2 →
      let W1 := h1SymbolCone V1
      let W2 := h1SymbolCone V2
      (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
        opModEqOn W1 m1 m2 →
        opModEqOn W2 (L m1) (L m2) ∧ opModEqOn W2 (R m1) (R m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
        opModEqOn W2 (L (opModAdd m1 m2)) (opModAdd (L m1) (L m2)) ∧
        opModEqOn W2 (R (opModAdd m1 m2)) (opModAdd (R m1) (R m2))) ∧
      (∀ d (c : ℂ) u, opModIsAnalytic d W1 u →
        opModEqOn W2 (L (opModSmul c u)) (opModSmul c (L u)) ∧
        opModEqOn W2 (R (opModSmul c u)) (opModSmul c (R u))) ∧
      (∀ d u, opModIsAnalytic d W1 u →
        opModIsAnalytic d W2 (L u) ∧ opModIsAnalytic d W2 (R u)) ∧
      (∀ d m1 m2, opModIsAnalytic d W2 m1 → opModIsAnalytic d W2 m2 →
        opModEqOn W2 m1 m2 → opModEqOn W1 (LInv m1) (LInv m2)) ∧
      (∀ d (c : ℂ) w, opModIsAnalytic d W2 w →
        opModEqOn W1 (LInv (opModSmul c w)) (opModSmul c (LInv w))) ∧
      (∀ d w, opModIsAnalytic d W2 w →
        opModIsAnalytic d W1 (LInv w) ∧ opModEqOn W2 (L (LInv w)) w) ∧
      (∀ d u, opModIsAnalytic d W1 u → opModEqOn W1 (LInv (L u)) u))
    (hLR_int : ∀ (U1' U2' : Set F1PhasePt) (V1' V2' : Set H3ModQ),
      U1' ⊆ U1_dom → U2' ⊆ U2_dom →
      IsOpen V1' → V1' ⊆ V_s → IsOpen V2' → V2' ⊆ V_t →
      Set.MapsTo angle V2' V1' → Set.MapsTo angleInv V1' V2' →
      OpModDomLiftsInto O1 0 i U1' (h1SymbolCone V1') →
      OpModDomLiftsInto O2 0 j U2' (h1SymbolCone V2') →
      Set.MapsTo Φ U2' U1' →
      ∀ m d A u, f1ZIsAnalytic m U1' A → opModIsAnalytic d (h1SymbolCone V1') u →
        opModEqOn (h1SymbolCone V2') (L (O1.modAct 0 i A u)) (O2.modAct 0 j (psi_op A) (L u)) ∧
        opModEqOn (h1SymbolCone V2') (R (O1.modAct 0 i A u)) (O2.modAct 0 j (psi_op A) (R u))) :
    ∃ (V_t' : Set H3ModQ) (c : ℂ),
      IsOpen V_t' ∧ q_t0 ∈ V_t' ∧ V_t' ⊆ V_t ∧
      IsOpen (angle '' V_t') ∧ angle '' V_t' ⊆ V_s ∧
      ∀ d u, opModIsAnalytic d (h1SymbolCone (angle '' V_t')) u →
        opModEqOn (h1SymbolCone V_t') (R u) (opModSmul c (L u)) := by
  let q_s0 : H3ModQ := angle q_t0
  have hqs0_in : q_s0 ∈ V_s := (hAng_LR q_t0 hqt0).1
  have hqs0_dom : ((q_s0 0, q_s0 1), (1 : ℂ)) ∈ O1.modDom 0 i :=
    hWs_dom ⟨by rwa [s34a1m1_vec2_eta], one_ne_zero⟩
  have hqt0_dom : ((q_t0 0, q_t0 1), (1 : ℂ)) ∈ O2.modDom 0 j :=
    hWt_dom ⟨by rwa [s34a1m1_vec2_eta], one_ne_zero⟩
  obtain ⟨V_s0, rZ_s, rTh_s, U_s0, phi_s, phiInv_s, str_s, strInv_s, iso_s, isoInv_s,
    hVs0_o, _, hqs0_Vs0, hrZ_s, hrTh_s, _, hUs0_o, hUs0_c, hUs0_sub, _,
    hphis_an, hphiInvs_an, hphis_map, _, hphis_left, hphis_right,
    hphis_conic, hphiInvs_conic, _, hphis_axis, _, hstrInvs_sl, _, hstr_right, hisos_all⟩ :=
    hC2b.1.1 ι O1 0 i (q_s0 0, q_s0 1) hSec1 hMod1 hqs0_dom
  obtain ⟨V_t0, rZ_t, rTh_t, U_t0, phi_t, _, str_t, _, iso_t, isoInv_t,
    hVt0_o, _, hqt0_Vt0, hrZ_t, hrTh_t, _, hUt0_o, hUt0_c, hUt0_sub, hLift_t0,
    hphit_an, _, hphit_map, _, _, _, hphit_conic, _, _, hphit_axis,
    hstrt_sl, _, _, _, hisot_all⟩ :=
    hC2b.1.1 κ O2 0 j (q_t0 0, q_t0 1) hSec2 hMod2 hqt0_dom
  rw [s34a1m1_vec2_eta] at hqs0_Vs0 hqt0_Vt0
  -- Choose a small open ball `V_t' ⊆ V_t ∩ V_t0` mapping into `V_s ∩ V_s0`.
  have hPre_o : IsOpen {q ∈ V_t | angle q ∈ V_s ∩ V_s0} :=
    hAng_c.isOpen_inter_preimage hVto (hVso.inter hVs0_o)
  have hTarget_o : IsOpen ((V_t ∩ V_t0) ∩ {q ∈ V_t | angle q ∈ V_s ∩ V_s0}) :=
    (hVto.inter hVt0_o).inter hPre_o
  have hqt0_T : q_t0 ∈ (V_t ∩ V_t0) ∩ {q ∈ V_t | angle q ∈ V_s ∩ V_s0} :=
    ⟨⟨hqt0, hqt0_Vt0⟩, ⟨hqt0, hqs0_in, hqs0_Vs0⟩⟩
  obtain ⟨δ, hδ, hBall_sub⟩ := Metric.isOpen_iff.mp hTarget_o q_t0 hqt0_T
  let V_t' : Set H3ModQ := Metric.ball q_t0 δ
  have hVt'_o : IsOpen V_t' := Metric.isOpen_ball
  have hqt0_Vt' : q_t0 ∈ V_t' := Metric.mem_ball_self hδ
  have hVt'_sub : V_t' ⊆ V_t := fun q hq => (hBall_sub hq).1.1
  have hVt'_sub0 : V_t' ⊆ V_t0 := fun q hq => (hBall_sub hq).1.2
  have hImg_props : ∀ (V2 : Set H3ModQ), IsOpen V2 → V2 ⊆ V_t' →
      IsOpen (angle '' V2) ∧ angle '' V2 ⊆ V_s ∧ angle '' V2 ⊆ V_s0 ∧
      Set.MapsTo angle V2 (angle '' V2) ∧ Set.MapsTo angleInv (angle '' V2) V2 := by
    intro V2 hV2o hV2sub
    have hEq : angle '' V2 = {q ∈ V_s | angleInv q ∈ V2} := by
      ext q; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(hAng_LR w (hVt'_sub (hV2sub hw))).1, by rwa [(hAng_LR w (hVt'_sub (hV2sub hw))).2]⟩
      · rintro ⟨hqVs, hqV2⟩
        exact ⟨angleInv q, hqV2, (hAng_RL q hqVs).2⟩
    refine ⟨hEq ▸ hAngInv_c.isOpen_inter_preimage hVso hV2o,
      by rintro _ ⟨w, hw, rfl⟩; exact (hBall_sub (hV2sub hw)).2.2.1,
      by rintro _ ⟨w, hw, rfl⟩; exact (hBall_sub (hV2sub hw)).2.2.2,
      fun w hw => ⟨w, hw, rfl⟩,
      by rintro _ ⟨w, hw, rfl⟩; rwa [(hAng_LR w (hVt'_sub (hV2sub hw))).2]⟩
  let V_s' : Set H3ModQ := angle '' V_t'
  obtain ⟨hVs'_o, hVs'_sub, hVs'_sub0, hMap_ang, hMap_angInv⟩ := hImg_props V_t' hVt'_o subset_rfl
  have hVs'_pc : IsPreconnected V_s' :=
    (convex_ball q_t0 δ).isPreconnected.image angle (hAng_c.mono hVt'_sub)
  have hVs'_ne : V_s'.Nonempty := ⟨angle q_t0, q_t0, hqt0_Vt', rfl⟩
  let W_s' : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V_s'
  let W_t' : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V_t'
  have hIsoS' := hisos_all V_s' hVs'_o hVs'_sub0
  have hIsoT' := hisot_all V_t' hVt'_o hVt'_sub0
  have hLR' := hLR_alg V_s' V_t' hVs'_o hVs'_sub hVt'_o hVt'_sub hMap_ang hMap_angInv
  let F1 : OpModSec → OpModSec := fun w => iso_t (L (isoInv_s w))
  let F2 : OpModSec → OpModSec := fun w => iso_t (R (isoInv_s w))
  let F1Inv : OpModSec → OpModSec := fun w => iso_s (LInv (isoInv_t w))
  let psi : F1ZSym → F1ZSym := fun Q => str_t (psi_op (strInv_s Q))
  -- Build open conic `U_s' := (phi_s '' T_s') ∩ U1_dom` and `U_2 := {z ∈ U_t0 ∩ U2_dom | Φ z ∈ U_s'}`.
  let T_s' : Set F1PhasePt := h3Tube V_s' rZ_s rTh_s
  have hTs'_o : IsOpen T_s' := s34a1m1_h3Tube_open hVs'_o
  have hTs'_c : f1IsConic T_s' := s34a1m1_h3Tube_conic
  have hTs'_sub : T_s' ⊆ h3Tube V_s0 rZ_s rTh_s := s34a1m1_h3Tube_mono hVs'_sub0 le_rfl le_rfl
  have hIm_eq : phi_s '' T_s' = U_s0 ∩ phiInv_s ⁻¹' T_s' := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hphis_map (hTs'_sub hw), by show phiInv_s (phi_s w) ∈ T_s'; rwa [hphis_left w (hTs'_sub hw)]⟩
    · rintro ⟨hzU, hzT⟩
      exact ⟨phiInv_s z, hzT, hphis_right z hzU⟩
  let U_s' : Set F1PhasePt := (phi_s '' T_s') ∩ U1_dom
  have hUs'_o : IsOpen U_s' :=
    (hIm_eq.symm ▸ hphiInvs_an.continuousOn.isOpen_inter_preimage hUs0_o hTs'_o).inter hLift1.1
  have hUs'_c : f1IsConic U_s' := fun z hz c hc => by
    refine ⟨?_, hLift1.2.1 z hz.2 c hc⟩
    have hz1 : z ∈ U_s0 ∩ phiInv_s ⁻¹' T_s' := hIm_eq ▸ hz.1
    rw [hIm_eq]
    refine ⟨hUs0_c z hz1.1 c hc, ?_⟩
    change phiInv_s (z.1, c • z.2) ∈ T_s'
    rw [hphiInvs_conic z hz1.1 c hc]
    exact hTs'_c _ hz1.2 c hc
  have hUs'_sub0 : U_s' ⊆ U_s0 := fun _ h => (hIm_eq ▸ h.1).1
  have hUs'_sub1 : U_s' ⊆ U1_dom := fun _ h => h.2
  have hphiInvs_map' : Set.MapsTo phiInv_s U_s' T_s' := fun _ h => (hIm_eq ▸ h.1).2
  have hLift_Us' : ∀ (V1 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s' →
      OpModDomLiftsInto O1 0 i U_s' (h1SymbolCone V1) := fun V1 hV1o hV1sub => by
    refine ⟨hUs'_o, hUs'_c, hUs'_sub0.trans hUs0_sub, s34a1m1_h1SymbolCone_open hV1o,
      s34a1m1_h1SymbolCone_conic,
      fun pt hpt => hWs_dom ⟨hVs'_sub (hV1sub hpt.1), hpt.2⟩, fun pt hpt => ?_⟩
    have hL1 := hLift1.2.2.2.2.2.2 pt ⟨hVs'_sub (hV1sub hpt.1), hpt.2⟩
    refine ⟨hL1.1, ?_, hL1.2⟩
    let q : H3ModQ := ![pt.1.1, pt.1.2]
    have hAx_in : h1SymbolAxis q ∈ T_s' := s34a1m1_axis_mem_h3Tube (hV1sub hpt.1) hrZ_s hrTh_s
    obtain ⟨t', ht', hAx_eq⟩ := hphis_axis (h1SymbolAxis q) ⟨hTs'_sub hAx_in, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    have hq2_eq : (h3BaseQ (h1SymbolAxis q) 0, h3BaseQ (h1SymbolAxis q) 1) = pt.1 := rfl
    rw [hq2_eq] at hAx_eq
    refine ⟨_, hTs'_c _ hAx_in _ (div_ne_zero hpt.2 ht'), ?_⟩
    rw [hphis_conic _ (hTs'_sub hAx_in) _ (div_ne_zero hpt.2 ht'), hAx_eq]
    refine Prod.ext rfl (funext fun l => ?_)
    fin_cases l
    · change pt.2 / t' * t' = pt.2; exact div_mul_cancel₀ pt.2 ht'
    · change pt.2 / t' * (t' * _) = pt.2 * _; rw [← mul_assoc, div_mul_cancel₀ pt.2 ht']
    · change pt.2 / t' * (t' * _) = pt.2 * _; rw [← mul_assoc, div_mul_cancel₀ pt.2 ht']
  let U_2 : Set F1PhasePt := {z ∈ U_t0 ∩ U2_dom | Φ z ∈ U_s'}
  have hU2_o : IsOpen U_2 :=
    (hΦ_c.mono fun _ h => h.2).isOpen_inter_preimage (hUt0_o.inter hLift2.1) hUs'_o
  have hU2_c : f1IsConic U_2 := fun z hz c hc => by
    refine ⟨⟨hUt0_c z hz.1.1 c hc, hLift2.2.1 z hz.1.2 c hc⟩, ?_⟩
    rw [hΦ_conic z hz.1.2 c hc]
    exact hUs'_c (Φ z) hz.2 c hc
  have hLift_U2 : ∀ (V2 : Set H3ModQ), IsOpen V2 → V2 ⊆ V_t' →
      OpModDomLiftsInto O2 0 j U_2 (h1SymbolCone V2) := fun V2 hV2o hV2sub => by
    refine ⟨hU2_o, hU2_c, fun _ h => hUt0_sub h.1.1, s34a1m1_h1SymbolCone_open hV2o,
      s34a1m1_h1SymbolCone_conic,
      fun pt hpt => hWt_dom ⟨hVt'_sub (hV2sub hpt.1), hpt.2⟩, fun pt hpt => ?_⟩
    have hL2 := hLift2.2.2.2.2.2.2 pt ⟨hVt'_sub (hV2sub hpt.1), hpt.2⟩
    have hLt0 := hLift_t0.2.2.2.2.2.2 pt ⟨hVt'_sub0 (hV2sub hpt.1), hpt.2⟩
    refine ⟨hL2.1, ⟨hLt0.2, hL2.2⟩, ?_⟩
    let q : H3ModQ := ![pt.1.1, pt.1.2]
    obtain ⟨t', ht', hΦ_pt⟩ := hΦ_sky q (hVt'_sub (hV2sub hpt.1)) pt.2 hpt.2
    change Φ (h1SymbolSkyLift O2 0 j ((q 0, q 1), pt.2)) ∈ U_s'
    rw [hΦ_pt]
    have hpt_s : ((angle q 0, angle q 1), t') ∈ h1SymbolCone V_s' :=
      ⟨by rw [s34a1m1_vec2_eta]; exact ⟨q, hV2sub hpt.1, rfl⟩, ht'⟩
    exact ((hLift_Us' V_s' hVs'_o subset_rfl).2.2.2.2.2.2 _ hpt_s).2
  -- Shared `h4IsOpModSemiOn` verification for `F1` (via `L`) and `F2` (via `R`).
  have hSemi_gen : ∀ (M : OpModSec → OpModSec),
      (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s → IsOpen V2 → V2 ⊆ V_t →
        Set.MapsTo angle V2 V1 → Set.MapsTo angleInv V1 V2 →
        let W1 := h1SymbolCone V1
        let W2 := h1SymbolCone V2
        (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
          opModEqOn W1 m1 m2 → opModEqOn W2 (M m1) (M m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
          opModEqOn W2 (M (opModAdd m1 m2)) (opModAdd (M m1) (M m2))) ∧
        (∀ d (c : ℂ) u, opModIsAnalytic d W1 u →
          opModEqOn W2 (M (opModSmul c u)) (opModSmul c (M u))) ∧
        (∀ d u, opModIsAnalytic d W1 u → opModIsAnalytic d W2 (M u))) →
      (∀ (U1' U2' : Set F1PhasePt) (V1' V2' : Set H3ModQ),
        U1' ⊆ U1_dom → U2' ⊆ U2_dom →
        IsOpen V1' → V1' ⊆ V_s → IsOpen V2' → V2' ⊆ V_t →
        Set.MapsTo angle V2' V1' → Set.MapsTo angleInv V1' V2' →
        OpModDomLiftsInto O1 0 i U1' (h1SymbolCone V1') →
        OpModDomLiftsInto O2 0 j U2' (h1SymbolCone V2') →
        Set.MapsTo Φ U2' U1' →
        ∀ m d A u, f1ZIsAnalytic m U1' A → opModIsAnalytic d (h1SymbolCone V1') u →
          opModEqOn (h1SymbolCone V2') (M (O1.modAct 0 i A u)) (O2.modAct 0 j (psi_op A) (M u))) →
      h4IsOpModSemiOn T_s' W_s' W_t' h4GermStdModAct h4GermStdModAct psi
        (fun w => iso_t (M (isoInv_s w))) := by
    intro M hM_alg hM_int
    have hM' := hM_alg V_s' V_t' hVs'_o hVs'_sub hVt'_o hVt'_sub hMap_ang hMap_angInv
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro d m1 m2 hm1 hm2 hEq
      have h1 := (hIsoS'.2.2.2.1 d m1 hm1).2
      have h2 := (hIsoS'.2.2.2.1 d m2 hm2).2
      exact (hIsoT'.1 d _ _ (hM'.2.2.2 d _ h1) (hM'.2.2.2 d _ h2)
        (hM'.1 d _ _ h1 h2 (hIsoS'.1 d m1 m2 hm1 hm2 hEq).2)).1
    · intro d m1 m2 hm1 hm2
      have h1 := (hIsoS'.2.2.2.1 d m1 hm1).2
      have h2 := (hIsoS'.2.2.2.1 d m2 hm2).2
      have hAdd12 : opModIsAnalytic d W_s' (opModAdd m1 m2) := s34a1m1_opModIsAnalytic_add hm1 hm2
      have hAddS : opModIsAnalytic d W_s' (opModAdd (isoInv_s m1) (isoInv_s m2)) :=
        s34a1m1_opModIsAnalytic_add h1 h2
      have hStep1 : opModEqOn W_t' (M (isoInv_s (opModAdd m1 m2)))
          (opModAdd (M (isoInv_s m1)) (M (isoInv_s m2))) :=
        s34a1m1_opModEqOn_trans
          (hM'.1 d _ _ (hIsoS'.2.2.2.1 d _ hAdd12).2 hAddS (hIsoS'.2.1 d m1 m2 hm1 hm2).2)
          (hM'.2.1 d _ _ h1 h2)
      have hM1 := hM'.2.2.2 d _ h1
      have hM2 := hM'.2.2.2 d _ h2
      exact s34a1m1_opModEqOn_trans
        (hIsoT'.1 d _ _ (hM'.2.2.2 d _ (hIsoS'.2.2.2.1 d _ hAdd12).2)
          (s34a1m1_opModIsAnalytic_add hM1 hM2) hStep1).1
        (hIsoT'.2.1 d _ _ hM1 hM2).1
    · intro d c v hv
      have hv_inv := (hIsoS'.2.2.2.1 d v hv).2
      have hcv : opModIsAnalytic d W_s' (opModSmul c v) := s34a1m1_opModIsAnalytic_smul hv
      have hStep1 : opModEqOn W_t' (M (isoInv_s (opModSmul c v))) (opModSmul c (M (isoInv_s v))) :=
        s34a1m1_opModEqOn_trans
          (hM'.1 d _ _ (hIsoS'.2.2.2.1 d _ hcv).2 (s34a1m1_opModIsAnalytic_smul hv_inv)
            (hIsoS'.2.2.1 d c v hv).2)
          (hM'.2.2.1 d c _ hv_inv)
      have hMv := hM'.2.2.2 d _ hv_inv
      exact s34a1m1_opModEqOn_trans
        (hIsoT'.1 d _ _ (hM'.2.2.2 d _ (hIsoS'.2.2.2.1 d _ hcv).2)
          (s34a1m1_opModIsAnalytic_smul hMv) hStep1).1
        (hIsoT'.2.2.1 d c _ hMv).1
    · intro d v hv
      exact (hIsoT'.2.2.2.1 d _ (hM'.2.2.2 d _ (hIsoS'.2.2.2.1 d v hv).2)).1
    · intro m d P v hP hv k pt hpt
      let q : H3ModQ := ![pt.1.1, pt.1.2]
      have hq_Vt' : q ∈ V_t' := hpt.1
      let q_s : H3ModQ := angle q
      have hqs_Vs' : q_s ∈ V_s' := ⟨q, hq_Vt', rfl⟩
      -- Step A: Shrink around `q_s` so `phi_s(h3Tube V1_a rZ1 rTh1) ⊆ U_s'`.
      have hPhis_ax_mem : phi_s (h1SymbolAxis q_s) ∈ U_s' := by
        have hAx := s34a1m1_axis_mem_h3Tube hqs_Vs' hrZ_s hrTh_s
        obtain ⟨t', ht', hEq⟩ := hphis_axis (h1SymbolAxis q_s) ⟨hTs'_sub hAx, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
        have hq2 : (h3BaseQ (h1SymbolAxis q_s) 0, h3BaseQ (h1SymbolAxis q_s) 1) = (q_s 0, q_s 1) := rfl
        rw [hq2] at hEq
        have hpt_s : ((q_s 0, q_s 1), t') ∈ W_s' := ⟨by rwa [s34a1m1_vec2_eta], ht'⟩
        have hL := ((hLift_Us' V_s' hVs'_o subset_rfl).2.2.2.2.2.2 _ hpt_s).2
        rwa [hEq]
      obtain ⟨V1_a, rZ1, rTh1, hV1a_o, hqs_V1a, hV1a_sub, hrZ1, hrZ1_le, hrTh1, hrTh1_le, hPhis_map1⟩ :=
        s34a1m1_conic_mapsTo_tube hVs'_o hrZ_s hrTh_s hqs_Vs' hUs'_o hUs'_c
          (hphis_an.continuousOn.continuousAt
            ((s34a1m1_h3Tube_open hVs0_o).mem_nhds (s34a1m1_axis_mem_h3Tube (hVs'_sub0 hqs_Vs') hrZ_s hrTh_s)))
          (fun z hz c hc => hphis_conic z (hTs'_sub hz) c hc) hPhis_ax_mem
      -- Step B: Shrink around `q` so `phi_t(h3Tube V2_a rZ2 rTh2) ⊆ U_2` and `angle(V2) ⊆ V1_a`.
      have hPhit_ax_mem : phi_t (h1SymbolAxis q) ∈ U_2 := by
        have hAx := s34a1m1_axis_mem_h3Tube (hVt'_sub0 hq_Vt') hrZ_t hrTh_t
        obtain ⟨t', ht', hEq⟩ := hphit_axis (h1SymbolAxis q) ⟨hAx, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
        have hq2 : (h3BaseQ (h1SymbolAxis q) 0, h3BaseQ (h1SymbolAxis q) 1) = (q 0, q 1) := rfl
        rw [hq2] at hEq
        have hpt_t : ((q 0, q 1), t') ∈ W_t' := ⟨by rwa [s34a1m1_vec2_eta], ht'⟩
        have hL := ((hLift_U2 V_t' hVt'_o subset_rfl).2.2.2.2.2.2 _ hpt_t).2
        rwa [hEq]
      obtain ⟨V2_a, rZ2, rTh2, hV2a_o, hq_V2a, hV2a_sub, hrZ2, hrZ2_le, hrTh2, hrTh2_le, hPhit_map2⟩ :=
        s34a1m1_conic_mapsTo_tube hVt'_o hrZ_t hrTh_t hq_Vt' hU2_o hU2_c
          (hphit_an.continuousOn.continuousAt
            ((s34a1m1_h3Tube_open hVt0_o).mem_nhds (s34a1m1_axis_mem_h3Tube (hVt'_sub0 hq_Vt') hrZ_t hrTh_t)))
          (fun z hz c hc => hphit_conic z (s34a1m1_h3Tube_mono hVt'_sub0 le_rfl le_rfl hz) c hc)
          hPhit_ax_mem
      let V2_loc : Set H3ModQ := {w ∈ V2_a | angle w ∈ V1_a}
      have hV2l_o : IsOpen V2_loc :=
        (hAng_c.mono (hV2a_sub.trans hVt'_sub)).isOpen_inter_preimage hV2a_o hV1a_o
      have hq_V2l : q ∈ V2_loc := ⟨hq_V2a, hqs_V1a⟩
      have hV2l_sub' : V2_loc ⊆ V_t' := fun _ h => hV2a_sub h.1
      let V1_loc : Set H3ModQ := angle '' V2_loc
      obtain ⟨hV1l_o, hV1l_subVs, hV1l_sub0, hMap_loc, hMapInv_loc⟩ := hImg_props V2_loc hV2l_o hV2l_sub'
      have hV1l_sub1a : V1_loc ⊆ V1_a := by rintro _ ⟨w, hw, rfl⟩; exact hw.2
      have hV1l_sub' : V1_loc ⊆ V_s' := hV1l_sub1a.trans hV1a_sub
      let W1_loc : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V1_loc
      let W2_loc : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V2_loc
      have hpt_W2l : pt ∈ W2_loc := ⟨hq_V2l, hpt.2⟩
      -- Step C: Analyticity of `strInv_s P` on `U_s'` and `psi_op (strInv_s P)` on `U_2`.
      have hStrInvP : f1ZIsAnalytic m U_s' (strInv_s P) :=
        ((hstrInvs_sl T_s' U_s' hTs'_o hTs'_c hTs'_sub hUs'_o hUs'_c hUs'_sub0 hphiInvs_map').2.2.2.2.1
          m P hP).1
      have hPsiOpP : f1ZIsAnalytic m U_2 (psi_op (strInv_s P)) :=
        ((hpsi_sl U_s' U_2 hUs'_o hUs'_c hUs'_sub1 hU2_o hU2_c (fun _ h => h.1.2)
          (fun _ h => h.2)).2.2.2.2.1 m _ hStrInvP).1
      have hPhit_map2l : Set.MapsTo phi_t (h3Tube V2_loc rZ2 rTh2) U_2 :=
        fun z hz => hPhit_map2 (s34a1m1_h3Tube_mono (fun _ h => h.1) le_rfl le_rfl hz)
      have hPsiP_an : f1ZIsAnalytic m (h3Tube V2_loc rZ2 rTh2) (psi P) :=
        ((hstrt_sl U_2 (h3Tube V2_loc rZ2 rTh2) hU2_o hU2_c (fun _ h => h.1.1)
          (s34a1m1_h3Tube_open hV2l_o) s34a1m1_h3Tube_conic
          (s34a1m1_h3Tube_mono (hV2l_sub'.trans hVt'_sub0) hrZ2_le hrTh2_le)
          hPhit_map2l).2.2.2.2.1 m _ hPsiOpP).1
      -- Step D: Chain the 4 module equalities on `(W1_loc, W2_loc)`.
      have hIsoS_loc := hisos_all V1_loc hV1l_o hV1l_sub0
      have hIsoT_loc := hisot_all V2_loc hV2l_o (hV2l_sub'.trans hVt'_sub0)
      have hM_loc := hM_alg V1_loc V2_loc hV1l_o hV1l_subVs hV2l_o (hV2l_sub'.trans hVt'_sub)
        hMap_loc hMapInv_loc
      have hv_loc : opModIsAnalytic d W1_loc v :=
        s34a1m1_opModIsAnalytic_mono (W := W_s') (s34a1m1_h1SymbolCone_open hV1l_o) s34a1m1_h1SymbolCone_conic
          (fun _ h => ⟨hV1l_sub' h.1, h.2⟩) hv
      have hv_inv_loc : opModIsAnalytic d W1_loc (isoInv_s v) := (hIsoS_loc.2.2.2.1 d v hv_loc).2
      have hP_loc : f1ZIsAnalytic m (h3Tube V1_loc rZ1 rTh1) P :=
        hB2a.2.2.2.2.2.2.2.2.2.2.1 m T_s' (h3Tube V1_loc rZ1 rTh1) P
          (s34a1m1_h3Tube_open hV1l_o) s34a1m1_h3Tube_conic
          (s34a1m1_h3Tube_mono hV1l_sub' hrZ1_le hrTh1_le) hP
      have hGerm_src : opModEqOn W1_loc (h4GermStdModAct P v) (opStdModAct m d P v) :=
        hB2a.1.2.2 V1_loc rZ1 rTh1 W1_loc m d P v hV1l_o hrZ1 hrTh1
          (s34a1m1_h1SymbolCone_open hV1l_o) (fun _ h => ⟨h.2, h.1⟩) hP_loc hv_loc
      have hAct1_an : opModIsAnalytic (m + d) W1_loc (O1.modAct 0 i (strInv_s P) (isoInv_s v)) :=
        hMod1.2.2.2.2.2.1 i U_s' W1_loc m d _ _ (hLift_Us' V1_loc hV1l_o hV1l_sub') hStrInvP hv_inv_loc
      have hIsoAct1 : opModEqOn W1_loc (iso_s (O1.modAct 0 i (strInv_s P) (isoInv_s v)))
          (opStdModAct m d (str_s (strInv_s P)) (iso_s (isoInv_s v))) :=
        hIsoS_loc.2.2.2.2.2 U_s' rZ1 rTh1 hrZ1 hrZ1_le hrTh1 hrTh1_le hUs'_o hUs'_c hUs'_sub0
          (fun z hz => hPhis_map1 (s34a1m1_h3Tube_mono hV1l_sub1a le_rfl le_rfl hz))
          m d (strInv_s P) (isoInv_s v) hStrInvP hv_inv_loc
      have hStrRight : f1ZEqOn (h3Tube V1_loc rZ1 rTh1) (str_s (strInv_s P)) P :=
        hstr_right (h3Tube V1_loc rZ1 rTh1) (s34a1m1_h3Tube_open hV1l_o) s34a1m1_h3Tube_conic
          (s34a1m1_h3Tube_mono hV1l_sub0 hrZ1_le hrTh1_le) m P hP_loc
      have hStrP_an : f1ZIsAnalytic m (h3Tube V1_loc rZ1 rTh1) (str_s (strInv_s P)) :=
        hB2a.2.2.2.2.2.2.2.2.2.2.2.1 m (h3Tube V1_loc rZ1 rTh1) P (str_s (strInv_s P)) hP_loc
          (fun d' z hz => (hStrRight d' z hz).symm)
      have hStd_eq : opModEqOn W1_loc (opStdModAct m d (str_s (strInv_s P)) (iso_s (isoInv_s v)))
          (h4GermStdModAct P v) := by
        have hU1_an := hB2a.2.2.1 (h3Tube V1_loc rZ1 rTh1) W1_loc
          (s34a1m1_h3Tube_open hV1l_o) s34a1m1_h3Tube_conic
          (s34a1m1_h1SymbolCone_open hV1l_o) s34a1m1_h1SymbolCone_conic
          (fun x hx => by
            have hSc := s34a1m1_h3Tube_conic _ (s34a1m1_axis_mem_h3Tube hx.1 hrZ1 hrTh1) x.2 hx.2
            convert hSc using 1; refine Prod.ext rfl (funext fun l => by fin_cases l <;> simp [h1SymbolAxis]))
        exact s34a1m1_opModEqOn_trans
          (s34a1m1_opModEqOn_symm
            (hB2a.1.2.2 V1_loc rZ1 rTh1 W1_loc m d _ _ hV1l_o hrZ1 hrTh1
              (s34a1m1_h1SymbolCone_open hV1l_o) (fun _ h => ⟨h.2, h.1⟩) hStrP_an
              (hIsoS_loc.2.2.2.1 d _ hv_inv_loc).1))
          (hU1_an.1 m d _ _ _ _ hStrP_an hP_loc (hIsoS_loc.2.2.2.1 d _ hv_inv_loc).1 hv_loc
            hStrRight (hIsoS_loc.2.2.2.2.1 d v hv_loc).2)
      have hGerm_an : opModIsAnalytic (m + d) W1_loc (h4GermStdModAct P v) :=
        s34a1m1_opModIsAnalytic_congr (hIsoS_loc.2.2.2.1 (m + d) _ hAct1_an).1
          (s34a1m1_opModEqOn_trans hIsoAct1 hStd_eq)
      have hStep1 : opModEqOn W1_loc (isoInv_s (h4GermStdModAct P v))
          (O1.modAct 0 i (strInv_s P) (isoInv_s v)) :=
        s34a1m1_opModEqOn_trans
          (hIsoS_loc.1 (m + d) _ _ hGerm_an (hIsoS_loc.2.2.2.1 (m + d) _ hAct1_an).1
            (s34a1m1_opModEqOn_symm (s34a1m1_opModEqOn_trans hIsoAct1 hStd_eq))).2
          (hIsoS_loc.2.2.2.2.1 (m + d) _ hAct1_an).1
      have hStep2 : opModEqOn W2_loc (M (isoInv_s (h4GermStdModAct P v)))
          (O2.modAct 0 j (psi_op (strInv_s P)) (M (isoInv_s v))) :=
        s34a1m1_opModEqOn_trans
          (hM_loc.1 (m + d) _ _ (hIsoS_loc.2.2.2.1 (m + d) _ hGerm_an).2 hAct1_an hStep1)
          (hM_int U_s' U_2 V1_loc V2_loc hUs'_sub1 (fun _ h => h.1.2)
            hV1l_o hV1l_subVs hV2l_o (hV2l_sub'.trans hVt'_sub) hMap_loc hMapInv_loc
            (hLift_Us' V1_loc hV1l_o hV1l_sub') (hLift_U2 V2_loc hV2l_o hV2l_sub')
            (fun _ h => h.2) m d (strInv_s P) (isoInv_s v) hStrInvP hv_inv_loc)
      have hMv_loc : opModIsAnalytic d W2_loc (M (isoInv_s v)) := hM_loc.2.2.2 d _ hv_inv_loc
      have hAct2_an : opModIsAnalytic (m + d) W2_loc
          (O2.modAct 0 j (psi_op (strInv_s P)) (M (isoInv_s v))) :=
        hMod2.2.2.2.2.2.1 j U_2 W2_loc m d _ _ (hLift_U2 V2_loc hV2l_o hV2l_sub') hPsiOpP hMv_loc
      have hStep3 : opModEqOn W2_loc (iso_t (M (isoInv_s (h4GermStdModAct P v))))
          (opStdModAct m d (psi P) (iso_t (M (isoInv_s v)))) :=
        s34a1m1_opModEqOn_trans
          (hIsoT_loc.1 (m + d) _ _ (hM_loc.2.2.2 (m + d) _ (hIsoS_loc.2.2.2.1 (m + d) _ hGerm_an).2)
            hAct2_an hStep2).1
          (hIsoT_loc.2.2.2.2.2 U_2 rZ2 rTh2 hrZ2 hrZ2_le hrTh2 hrTh2_le hU2_o hU2_c
            (fun _ h => h.1.1) hPhit_map2l m d (psi_op (strInv_s P)) (M (isoInv_s v)) hPsiOpP hMv_loc)
      have hStep4 : opModEqOn W2_loc (opStdModAct m d (psi P) (iso_t (M (isoInv_s v))))
          (h4GermStdModAct (psi P) (iso_t (M (isoInv_s v)))) :=
        s34a1m1_opModEqOn_symm
          (hB2a.1.2.2 V2_loc rZ2 rTh2 W2_loc m d (psi P) (iso_t (M (isoInv_s v)))
            hV2l_o hrZ2 hrTh2 (s34a1m1_h1SymbolCone_open hV2l_o) (fun _ h => ⟨h.2, h.1⟩)
            hPsiP_an (hIsoT_loc.2.2.2.1 d _ hMv_loc).1)
      exact (s34a1m1_opModEqOn_trans hStep3 hStep4) k pt hpt_W2l
  have hSemi1 : h4IsOpModSemiOn T_s' W_s' W_t' h4GermStdModAct h4GermStdModAct psi F1 :=
    hSemi_gen L
      (fun V1 V2 h1 h2 h3 h4 h5 h6 =>
        have h := hLR_alg V1 V2 h1 h2 h3 h4 h5 h6
        ⟨fun d m1 m2 a b c => (h.1 d m1 m2 a b c).1,
         fun d m1 m2 a b => (h.2.1 d m1 m2 a b).1,
         fun d c u a => (h.2.2.1 d c u a).1,
         fun d u a => (h.2.2.2.1 d u a).1⟩)
      (fun U1' U2' V1' V2' a b c d e f g h i' j' k' m d' A u hA hu =>
        (hLR_int U1' U2' V1' V2' a b c d e f g h i' j' k' m d' A u hA hu).1)
  have hSemi2 : h4IsOpModSemiOn T_s' W_s' W_t' h4GermStdModAct h4GermStdModAct psi F2 :=
    hSemi_gen R
      (fun V1 V2 h1 h2 h3 h4 h5 h6 =>
        have h := hLR_alg V1 V2 h1 h2 h3 h4 h5 h6
        ⟨fun d m1 m2 a b c => (h.1 d m1 m2 a b c).2,
         fun d m1 m2 a b => (h.2.1 d m1 m2 a b).2,
         fun d c u a => (h.2.2.1 d c u a).2,
         fun d u a => (h.2.2.2.1 d u a).2⟩)
      (fun U1' U2' V1' V2' a b c d e f g h i' j' k' m d' A u hA hu =>
        (hLR_int U1' U2' V1' V2' a b c d e f g h i' j' k' m d' A u hA hu).2)
  -- Check `F1Inv` laws on `(W_s', W_t')`.
  have hF1Inv_left : ∀ d v, opModIsAnalytic d W_s' v → opModEqOn W_s' (F1Inv (F1 v)) v := by
    intro d v hv
    have hv_inv := (hIsoS'.2.2.2.1 d v hv).2
    have hLv := (hLR'.2.2.2.1 d _ hv_inv).1
    have h1 := (hIsoT'.2.2.2.2.1 d _ hLv).1
    have h2 := hLR'.2.2.2.2.1 d _ _ (hIsoT'.2.2.2.1 d _ (hIsoT'.2.2.2.1 d _ hLv).1).2 hLv h1
    have h3 := s34a1m1_opModEqOn_trans h2 (hLR'.2.2.2.2.2.2.2 d _ hv_inv)
    have h4 := (hIsoS'.1 d _ _ (hLR'.2.2.2.2.2.2.1 d _ (hIsoT'.2.2.2.1 d _ (hIsoT'.2.2.2.1 d _ hLv).1).2).1
      hv_inv h3).1
    exact s34a1m1_opModEqOn_trans h4 (hIsoS'.2.2.2.2.1 d v hv).2
  have hF1Inv_right : ∀ d w, opModIsAnalytic d W_t' w →
      opModIsAnalytic d W_s' (F1Inv w) ∧ opModEqOn W_t' (F1 (F1Inv w)) w := by
    intro d w hw
    have hw_inv := (hIsoT'.2.2.2.1 d w hw).2
    have hLw := (hLR'.2.2.2.2.2.2.1 d _ hw_inv).1
    refine ⟨(hIsoS'.2.2.2.1 d _ hLw).1, ?_⟩
    have h1 := (hIsoS'.2.2.2.2.1 d _ hLw).1
    have h2 := (hLR'.1 d _ _ (hIsoS'.2.2.2.1 d _ (hIsoS'.2.2.2.1 d _ hLw).1).2 hLw h1).1
    have h3 := s34a1m1_opModEqOn_trans h2 (hLR'.2.2.2.2.2.2.1 d _ hw_inv).2
    have h4 := (hIsoT'.1 d _ _ (hLR'.2.2.2.1 d _ (hIsoS'.2.2.2.1 d _ (hIsoS'.2.2.2.1 d _ hLw).1).2).1
      hw_inv h3).1
    exact s34a1m1_opModEqOn_trans h4 (hIsoT'.2.2.2.2.1 d w hw).2
  have hF1Inv_congr : ∀ d m1 m2, opModIsAnalytic d W_t' m1 → opModIsAnalytic d W_t' m2 →
      opModEqOn W_t' m1 m2 → opModEqOn W_s' (F1Inv m1) (F1Inv m2) := by
    intro d m1 m2 hm1 hm2 hEq
    have h1 := (hIsoT'.2.2.2.1 d m1 hm1).2
    have h2 := (hIsoT'.2.2.2.1 d m2 hm2).2
    exact (hIsoS'.1 d _ _ (hLR'.2.2.2.2.2.2.1 d _ h1).1 (hLR'.2.2.2.2.2.2.1 d _ h2).1
      (hLR'.2.2.2.2.1 d _ _ h1 h2 (hIsoT'.1 d m1 m2 hm1 hm2 hEq).2)).1
  have hF1Inv_smul : ∀ d (c : ℂ) w, opModIsAnalytic d W_t' w →
      opModEqOn W_s' (F1Inv (opModSmul c w)) (opModSmul c (F1Inv w)) := by
    intro d c w hw
    have hw_inv := (hIsoT'.2.2.2.1 d w hw).2
    have hcw := s34a1m1_opModIsAnalytic_smul (c := c) hw
    have hStep1 : opModEqOn W_s' (LInv (isoInv_t (opModSmul c w))) (opModSmul c (LInv (isoInv_t w))) :=
      s34a1m1_opModEqOn_trans
        (hLR'.2.2.2.2.1 d _ _ (hIsoT'.2.2.2.1 d _ hcw).2 (s34a1m1_opModIsAnalytic_smul hw_inv)
          (hIsoT'.2.2.1 d c w hw).2)
        (hLR'.2.2.2.2.2.1 d c _ hw_inv)
    have hLw := (hLR'.2.2.2.2.2.2.1 d _ hw_inv).1
    exact s34a1m1_opModEqOn_trans
      (hIsoS'.1 d _ _ (hLR'.2.2.2.2.2.2.1 d _ (hIsoT'.2.2.2.1 d _ hcw).2).1
        (s34a1m1_opModIsAnalytic_smul hLw) hStep1).1
      (hIsoS'.2.2.1 d c _ hLw).1
  -- Nonvanishing of `opModPrincipal 0 (F1 opModGen0)` on `W_t'` via drop shift.
  have hGen0_an : opModIsAnalytic 0 W_s' opModGen0 :=
    hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 W_s' (s34a1m1_h1SymbolCone_open hVs'_o)
      s34a1m1_h1SymbolCone_conic
  have hNonvan : ∃ pt0 ∈ W_t', opModPrincipal 0 (F1 opModGen0) pt0.1 pt0.2 ≠ 0 := by
    by_contra hAll0
    have hZero : ∀ pt ∈ W_t', opModPrincipal 0 (F1 opModGen0) pt.1 pt.2 = 0 := fun pt hpt =>
      by_contra fun hne => hAll0 ⟨pt, hpt, hne⟩
    have hNeg1_F1 : opModIsAnalytic (-1) W_t' (F1 opModGen0) :=
      s34a1m1_opModIsAnalytic_zero_drop (hSemi1.2.2.2.1 0 opModGen0 hGen0_an) hZero
    have hNeg1_gen : opModIsAnalytic (-1) W_s' opModGen0 :=
      s34a1m1_opModIsAnalytic_congr (hF1Inv_right (-1) (F1 opModGen0) hNeg1_F1).1
        (hF1Inv_left 0 opModGen0 hGen0_an)
    have hPts : ((q_s0 0, q_s0 1), (1 : ℂ)) ∈ W_s' :=
      ⟨by rw [s34a1m1_vec2_eta]; exact ⟨q_t0, hqt0_Vt', rfl⟩, one_ne_zero⟩
    have h0 := hNeg1_gen.1 0 (by omega) _ hPts
    simp [opModGen0] at h0
  -- Invoke `T_h_4c2b` Clause (1b) (`End(ℳ_0) = ℂ`).
  obtain ⟨c, hc_eq⟩ := hC2b.1.2.1 V_s' V_t' rZ_s rTh_s psi F1 F2 F1Inv
    hVs'_o hVs'_pc hVs'_ne hVt'_o hrZ_s hrTh_s
    hSemi1 hSemi2 hF1Inv_left hF1Inv_right hF1Inv_congr hF1Inv_smul hNonvan
  -- Descend `F2 = c • F1` back to `R = c • L` via `iso_s` and `isoInv_t`.
  refine ⟨V_t', c, hVt'_o, hqt0_Vt', hVt'_sub, hVs'_o, hVs'_sub, fun d u hu => ?_⟩
  have hIsoU := (hIsoS'.2.2.2.1 d u hu).1
  have hF_eq : opModEqOn W_t' (F2 (iso_s u)) (opModSmul c (F1 (iso_s u))) := hc_eq d (iso_s u) hIsoU
  have hInvU := (hIsoS'.2.2.2.2.1 d u hu).1
  have hInvU_an := (hIsoS'.2.2.2.1 d _ hIsoU).2
  have hRu_an := (hLR'.2.2.2.1 d u hu).2
  have hLu_an := (hLR'.2.2.2.1 d u hu).1
  have hF2_eq : opModEqOn W_t' (F2 (iso_s u)) (iso_t (R u)) :=
    (hIsoT'.1 d _ _ (hLR'.2.2.2.1 d _ hInvU_an).2 hRu_an (hLR'.1 d _ _ hInvU_an hu hInvU).2).1
  have hF1_eq : opModEqOn W_t' (F1 (iso_s u)) (iso_t (L u)) :=
    (hIsoT'.1 d _ _ (hLR'.2.2.2.1 d _ hInvU_an).1 hLu_an (hLR'.1 d _ _ hInvU_an hu hInvU).1).1
  have hIso_eq : opModEqOn W_t' (iso_t (R u)) (opModSmul c (iso_t (L u))) :=
    s34a1m1_opModEqOn_trans (s34a1m1_opModEqOn_symm hF2_eq)
      (s34a1m1_opModEqOn_trans hF_eq fun k pt hpt => congrArg (c * ·) (hF1_eq k pt hpt))
  have hIsoT_Ru := (hIsoT'.2.2.2.1 d _ hRu_an).1
  have hIsoT_Lu := (hIsoT'.2.2.2.1 d _ hLu_an).1
  exact s34a1m1_opModEqOn_trans (s34a1m1_opModEqOn_symm (hIsoT'.2.2.2.2.1 d _ hRu_an).1)
    (s34a1m1_opModEqOn_trans
      (hIsoT'.1 d _ _ hIsoT_Ru (s34a1m1_opModIsAnalytic_smul hIsoT_Lu) hIso_eq).2
      (s34a1m1_opModEqOn_trans (hIsoT'.2.2.1 d c _ hIsoT_Lu).2
        fun k pt hpt => congrArg (c * ·) ((hIsoT'.2.2.2.2.1 d _ hLu_an).1 k pt hpt)))

/-! ### Section 3: Clauses (2a)–(2d) — Root-Germ & Slit-Read Cancellation Primitives -/

private lemma s34a1m1_rootGerm_firstUnit {ι : Type} (O : IndependentOperatorTuple ι)
    (x : MPt) (i : ι) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (p : (ℂ × ℂ) × ℂ)
    (L : OpModDomLiftsInto O x i U W) (hp : p ∈ W)
    (P : F1ZSym) (v : H1SymbolSection W) (hv' : opModIsAnalytic 0 W (O.modAct x i P v.val))
    (hP : f1ZIsAnalytic 0 U P) (hFU : f1FirstUnitClass U P) :
    (Quot.mk (H1RootGermRelV1 (O := O) (x := x) (i := i) (p := p))
        ⟨U, W, L, hp, ⟨O.modAct x i P v.val, hv'⟩⟩ : H1RootGermV1 O x i p) =
      Quot.mk _ ⟨U, W, L, hp, v⟩ := by
  apply Quot.sound
  refine ⟨U, W, L, hp, subset_rfl, subset_rfl, subset_rfl, subset_rfl,
    ⟨O.modAct x i P v.val, hv'⟩, v, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  apply Quot.sound
  have hZero_an : opModIsAnalytic 0 W (fun _ _ _ => 0) := by
    have h0 := s34a1m1_opModIsAnalytic_smul (c := 0) v.property
    exact s34a1m1_opModIsAnalytic_congr h0 fun _ _ _ => zero_mul _
  have hPrin : f1Principal 0 P (h1SymbolSkyLift O x i p) = 1 :=
    hFU.2 (h1SymbolSkyLift O x i p) (L.2.2.2.2.2.2 p hp).2
  exact H1SymbolFiberRel.balance P hP v ⟨fun _ _ _ => 0, hZero_an⟩
    (fun d pt _ => by simp [opModAdd])
    (fun d pt _ => by simp [opModAdd, opModSmul, hPrin])

private lemma s34a1m1_angularRead_smul {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {retained : MPt → ι → H3ModQ → Prop} {x : MPt}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) retained)
    (hStd : h4RootSliceStandardAtV1 C)
    (a : α) (hx : x ∈ C.X a) (V' : Set H3ModQ) (hV'o : IsOpen V') (hV'sub : V' ⊆ C.V a)
    (U : Set F1PhasePt) (L : OpModDomLiftsInto O x (C.index a) U (h1SymbolCone V'))
    (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V')
    (c : ℂ) (v : H1SymbolSection (h1SymbolCone V'))
    (hcv : opModIsAnalytic 0 (h1SymbolCone V') (opModSmul c v.val)) :
    h1GermAngularReadV1 (C.line a) x hx p ⟨hV'sub hp.1, hp.2⟩
        (Quot.mk _ ⟨U, h1SymbolCone V', L, hp, ⟨opModSmul c v.val, hcv⟩⟩) =
      c * h1GermAngularReadV1 (C.line a) x hx p ⟨hV'sub hp.1, hp.2⟩
        (Quot.mk _ ⟨U, h1SymbolCone V', L, hp, v⟩) := by
  have hConeSub : h1SymbolCone V' ⊆ h1SymbolCone (C.V a) := fun _ h => ⟨hV'sub h.1, h.2⟩
  dsimp only [h1GermAngularReadV1]
  rw [(C.line a).model_reads x hx p ⟨hV'sub hp.1, hp.2⟩ _ hConeSub,
    (C.line a).model_reads x hx p ⟨hV'sub hp.1, hp.2⟩ _ hConeSub]
  have hSmul : opModEqOn (h1SymbolCone V') (C.standard a x (opModSmul c v.val))
      (opModSmul c (C.standard a x v.val)) :=
    (hStd a hx V' hV'o hV'sub).2 c v.val v.property
  have hP0 : opModPrincipal 0 (C.standard a x (opModSmul c v.val)) p.1 p.2 =
      c * opModPrincipal 0 (C.standard a x v.val) p.1 p.2 := hSmul 0 p hp
  rw [hP0, ← smul_eq_mul, map_smul, smul_eq_mul]

private lemma s34a1m1_singleRootSlice_read {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {retained : MPt → ι → H3ModQ → Prop} {x : MPt}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) retained)
    {a : α} (hx : x ∈ A.X a) {i : ι} (hi : A.index a = i)
    (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (A.V a))
    (v : H1RootGermRepV1 O x i p) (hvW : v.W ⊆ h1SymbolCone (A.V a)) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 A hx hi) x (Set.mem_singleton _) p hp
        (Quot.mk _ v) =
      (A.line a).frame.line (x, h1ProjectiveAngleV1 p) 1 *
        opModPrincipal 0 (A.standard a x v.rep.val) p.1 p.2 := by
  subst hi
  dsimp only [h1GermAngularReadV1]
  rw [(h4SingleRootSliceLineV1 A hx rfl).model_reads x (Set.mem_singleton _) p hp v hvW]
  have hLin : ∀ z : ℂ, (A.line a).frame.line (x, h1ProjectiveAngleV1 p) z =
      (A.line a).frame.line (x, h1ProjectiveAngleV1 p) 1 * z := fun z => by
    conv_lhs => rw [← mul_one z, ← smul_eq_mul]
    rw [map_smul, smul_eq_mul, mul_comm]
  exact hLin _

private lemma s34a1m1_slitMark_angularRead {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    (FMod : ι → κ → OpModSec → OpModSec)
    (hGlued : h4GluedSliceWindowSlitMarkComparisonV1 R FMod)
    (q : H3ModQ) (hqW : q ∈ R.window) (Vs Vt : Set H3ModQ)
    (hVso : IsOpen Vs) (hVs : Vs ⊆ R.P.source ∩ Cs.V R.s)
    (hVto : IsOpen Vt) (hVt : Vt ⊆ R.window)
    (hMap : Set.MapsTo R.P.angle Vt Vs) (hMapInv : Set.MapsTo R.P.angleInv Vs Vt)
    (hqVt : q ∈ Vt) (Us Ut : Set F1PhasePt)
    (Ls : OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone Vs))
    (Lt : OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone Vt))
    (v : H1SymbolSection (h1SymbolCone Vs)) :
    let ps : (ℂ × ℂ) × ℂ := ((R.P.angle q 0, R.P.angle q 1), 1)
    let pt : (ℂ × ℂ) × ℂ := ((q 0, q 1), 1)
    let hs : ps ∈ h1SymbolCone Vs :=
      ⟨by convert hMap hqVt using 1; ext l; fin_cases l <;> rfl, one_ne_zero⟩
    let ht : pt ∈ h1SymbolCone Vt :=
      ⟨by convert hqVt using 1; ext l; fin_cases l <;> rfl, one_ne_zero⟩
    let hs' : ps ∈ h1SymbolCone (Cs.V R.s) := ⟨(hVs hs.1).2, hs.2⟩
    let ht' : pt ∈ h1SymbolCone (Ct.V R.t) := ⟨R.in_target (hVt ht.1), ht.2⟩
    ∃ hf : opModIsAnalytic 0 (h1SymbolCone Vt) (FMod R.P.i R.P.j v.val),
      h1GermAngularReadV1 (h4SingleRootSliceLineV1 Ct R.target_base R.target_index)
          (h.base 0) (Set.mem_singleton _) pt ht'
          (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨FMod R.P.i R.P.j v.val, hf⟩⟩) =
        ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * R.contactFactor q) *
          h1GermAngularReadV1 (h4SingleRootSliceLineV1 Cs R.source_base R.source_index)
            0 (Set.mem_singleton _) ps hs'
            (Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩) := by
  let I : F1ConeCoverIdx := ((false, false), false)
  let zs : F1QuadricPt := (1, R.P.angle q 1, R.P.angle q 0, R.P.angle q 0 * R.P.angle q 1)
  let zt : F1QuadricPt := (1, q 1, q 0, q 0 * q 1)
  have hQuad_in : ∀ (a b : ℂ), ((1, b, a, a * b) : F1QuadricPt) ∈ f1SkyConeSlitDom I := fun a b => by
    refine ⟨⟨?_, by ring⟩, ?_⟩
    · intro h0
      have : (1 : ℂ) = 0 := congrArg Prod.fst h0
      exact one_ne_zero this
    · simp [I, f1SkyConeSlot, f1SlitPlane]
  have hzs : zs ∈ f1SkyConeSlitDom I := hQuad_in (R.P.angle q 0) (R.P.angle q 1)
  have hzt : zt ∈ f1SkyConeSlitDom I := hQuad_in (q 0) (q 1)
  have hCal : f1CalibratedConePt ∈ f1SkyConeSlitDom I := by
    simpa [f1CalibratedConePt] using hQuad_in 0 0
  have hMark_s : h1RootOpMarkV1 I zs = ((R.P.angle q 0, R.P.angle q 1), 1) := by
    simp [I, zs, h1RootOpMarkV1, h1FrameConePointV1, f1SkyConeChartCoord]
  have hMark_t : h1RootOpMarkV1 I zt = ((q 0, q 1), 1) := by
    simp [I, zt, h1RootOpMarkV1, h1FrameConePointV1, f1SkyConeChartCoord]
  have hs_m : h1RootOpMarkV1 I zs ∈ h1SymbolCone Vs := by
    rw [hMark_s]; exact ⟨by rw [s34a1m1_vec2_eta]; exact hMap hqVt, one_ne_zero⟩
  have ht_m : h1RootOpMarkV1 I zt ∈ h1SymbolCone Vt := by
    rw [hMark_t]; exact ⟨by rw [s34a1m1_vec2_eta]; exact hqVt, one_ne_zero⟩
  obtain ⟨hf, hSlitEq, _⟩ := hGlued.2 q hqW Vs Vt hVso hVs hVto hVt hMap hMapInv
    Us Ut Ls Lt I I zs zt hzs hzt (by rw [hMark_s]) (by rw [hMark_t]) hs_m ht_m v
  have hFlatS := Cs.flat_iso 0 ⟨R.s, R.source_base⟩
  have hFlatT := Ct.flat_iso (h.base 0) ⟨R.t, R.target_base⟩
  have hνs_ne : h1ProjectiveFlatReadV1 (Cs.flat 0) I zs ≠ 0 :=
    div_ne_zero (hFlatS.2.1 I zs hzs) (hFlatS.2.1 I f1CalibratedConePt hCal)
  have hνt_ne : h1ProjectiveFlatReadV1 (Ct.flat (h.base 0)) I zt ≠ 0 :=
    div_ne_zero (hFlatT.2.1 I zt hzt) (hFlatT.2.1 I f1CalibratedConePt hCal)
  refine ⟨hf, ?_⟩
  have hCancel :
      h1GermAngularReadV1 (h4SingleRootSliceLineV1 Ct R.target_base R.target_index)
          (h.base 0) (Set.mem_singleton _) (h1RootOpMarkV1 I zt) ⟨R.in_target (hVt ht_m.1), ht_m.2⟩
          (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht_m, ⟨FMod R.P.i R.P.j v.val, hf⟩⟩) =
        ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * R.contactFactor q) *
          h1GermAngularReadV1 (h4SingleRootSliceLineV1 Cs R.source_base R.source_index)
            0 (Set.mem_singleton _) (h1RootOpMarkV1 I zs) ⟨(hVs hs_m.1).2, hs_m.2⟩
            (Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs_m, v⟩) := by
    apply mul_right_cancel₀ (mul_ne_zero hνt_ne hνs_ne)
    dsimp only [h1GermSlitReadV1] at hSlitEq
    calc _ * (h1ProjectiveFlatReadV1 (Ct.flat (h.base 0)) I zt *
              h1ProjectiveFlatReadV1 (Cs.flat 0) I zs)
        = (h1GermAngularReadV1 (h4SingleRootSliceLineV1 Ct R.target_base R.target_index)
              (h.base 0) (Set.mem_singleton _) (h1RootOpMarkV1 I zt)
              ⟨R.in_target (hVt ht_m.1), ht_m.2⟩
              (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht_m, ⟨FMod R.P.i R.P.j v.val, hf⟩⟩) *
            h1ProjectiveFlatReadV1 (Ct.flat (h.base 0)) I zt) *
            h1ProjectiveFlatReadV1 (Cs.flat 0) I zs := by ring
      _ = ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * R.contactFactor q) *
            (h1GermAngularReadV1 (h4SingleRootSliceLineV1 Cs R.source_base R.source_index)
              0 (Set.mem_singleton _) (h1RootOpMarkV1 I zs) ⟨(hVs hs_m.1).2, hs_m.2⟩
              (Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs_m, v⟩) *
            h1ProjectiveFlatReadV1 (Cs.flat 0) I zs) *
            h1ProjectiveFlatReadV1 (Ct.flat (h.base 0)) I zt := hSlitEq
      _ = _ := by ring
  have h1 := s34a1m1_singleRootSlice_read Ct R.target_base R.target_index (h1RootOpMarkV1 I zt)
    ⟨R.in_target (hVt ht_m.1), ht_m.2⟩
    ⟨Ut, h1SymbolCone Vt, Lt, ht_m, ⟨FMod R.P.i R.P.j v.val, hf⟩⟩
    (fun _ h => ⟨R.in_target (hVt h.1), h.2⟩)
  have h2 := s34a1m1_singleRootSlice_read Cs R.source_base R.source_index (h1RootOpMarkV1 I zs)
    ⟨(hVs hs_m.1).2, hs_m.2⟩
    ⟨Us, h1SymbolCone Vs, Ls, hs_m, v⟩
    (fun _ h => ⟨(hVs h.1).2, h.2⟩)
  have h3 := s34a1m1_singleRootSlice_read Ct R.target_base R.target_index ((q 0, q 1), 1)
    ⟨R.in_target (hVt (by convert hqVt using 1; ext l; fin_cases l <;> rfl)), one_ne_zero⟩
    ⟨Ut, h1SymbolCone Vt, Lt, ⟨by convert hqVt using 1; ext l; fin_cases l <;> rfl, one_ne_zero⟩,
      ⟨FMod R.P.i R.P.j v.val, hf⟩⟩
    (fun _ h => ⟨R.in_target (hVt h.1), h.2⟩)
  have h4 := s34a1m1_singleRootSlice_read Cs R.source_base R.source_index
    ((R.P.angle q 0, R.P.angle q 1), 1)
    ⟨(hVs (by convert hMap hqVt using 1; ext l; fin_cases l <;> rfl)).2, one_ne_zero⟩
    ⟨Us, h1SymbolCone Vs, Ls,
      ⟨by convert hMap hqVt using 1; ext l; fin_cases l <;> rfl, one_ne_zero⟩, v⟩
    (fun _ h => ⟨(hVs h.1).2, h.2⟩)
  have hMid := h1.symm.trans (hCancel.trans (congrArg _ h2))
  simp only [hMark_s, hMark_t] at hMid
  exact h3.trans (hMid.trans (congrArg _ h4.symm))

/-! ### Section 4: Top-Level Theorem Assembly -/

theorem S_h_4c2d_lorentz_family_mod_scalar_rigidity_v1_v1
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2b : T_h_4c2b_faithfulness_and_mod_gluing_v1) :
    T_h_4c2d_lorentz_family_mod_scalar_rigidity_v1 :=
  ⟨fun O1 O2 i j V_s V_t q_t0 angle angleInv U1_dom U2_dom Φ psi_op L R LInv
      hSec1 hSec2 hMod1 hMod2 hVso hVto hqt0 hAng_c hAngInv_c hAng_LR hAng_RL
      hWs_dom hWt_dom hLift1 hLift2 hΦ_c hΦ_conic hΦ_map hΦ_sky hpsi_sl hLR_alg hLR_int =>
    s34a1m1_scalar_rigidity hB2a hC2b O1 O2 i j V_s V_t q_t0 angle angleInv U1_dom U2_dom
      Φ psi_op L R LInv hSec1 hSec2 hMod1 hMod2 hVso hVto hqt0 hAng_c hAngInv_c hAng_LR hAng_RL
      hWs_dom hWt_dom hLift1 hLift2 hΦ_c hΦ_conic hΦ_map hΦ_sky hpsi_sl hLR_alg hLR_int,
   fun O x i U W p L hp P v hv' hP hFU =>
    s34a1m1_rootGerm_firstUnit O x i U W p L hp P v hv' hP hFU,
   fun C hStd a hx V' hV'o hV'sub U L p hp c v hcv =>
    s34a1m1_angularRead_smul C hStd a hx V' hV'o hV'sub U L p hp c v hcv,
   fun R FMod hGlued q hqW Vs Vt hVso hVs hVto hVt hMap hMapInv hqVt Us Ut Ls Lt v =>
    s34a1m1_slitMark_angularRead R FMod hGlued q hqW Vs Vt hVso hVs hVto hVt hMap hMapInv hqVt Us Ut Ls Lt v,
   fun A _ hx _ hi p hp v hvW =>
    s34a1m1_singleRootSlice_read A hx hi p hp v hvW⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
