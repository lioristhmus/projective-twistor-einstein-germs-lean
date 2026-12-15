module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_straight_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_straight_cell_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Part A: Compact shared helpers (tube, conic, local analyticity, principal symbol) -/

private lemma s33b1b_fin2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q := by
  ext i; fin_cases i <;> rfl

private lemma s33b1b_tube_open {V : Set H3ModQ} {rZ rTh : ℝ} (hV : IsOpen V) : IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have h2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
    · exact (continuous_apply (2 : Fin 3)).comp continuous_fst)
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} := isOpen_Iio.preimage (((continuous_apply (0 : Fin 3)).comp continuous_fst).norm)
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh} := isOpen_iff_mem_nhds.mpr fun pt ⟨hp0, hlt⟩ =>
    Filter.inter_mem (h1.mem_nhds hp0) ((show ContinuousAt (fun x : F1PhasePt => ‖x.2 1 / x.2 0‖) pt from
      (((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hp0).norm).preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
  have h5 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTh} := isOpen_iff_mem_nhds.mpr fun pt ⟨hp0, hlt⟩ =>
    Filter.inter_mem (h1.mem_nhds hp0) ((show ContinuousAt (fun x : F1PhasePt => ‖x.2 2 / x.2 0‖) pt from
      (((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hp0).norm).preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
  have hEq : h3Tube V rZ rTh = ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V}) ∩
      ({pt | ‖pt.1 0‖ < rZ} ∩ ({pt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh} ∩ {pt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTh})) := by
    ext pt; exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨a, b⟩, ⟨c, ⟨a, d⟩, ⟨a, e⟩⟩⟩, fun ⟨⟨a, b⟩, ⟨c, ⟨_, d⟩, ⟨_, e⟩⟩⟩ => ⟨a, b, c, d, e⟩⟩
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma s33b1b_tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) : f1IsConic (h3Tube V rZ rTh) :=
  fun _ ⟨hp0, hq, hz, h1, h2⟩ c hc => ⟨mul_ne_zero hc hp0, hq, hz,
    by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h1,
    by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h2⟩

private lemma s33b1b_tube_mono {V1 V2 : Set H3ModQ} {rZ1 rTh1 rZ2 rTh2 : ℝ} (hV : V1 ⊆ V2) (hZ : rZ1 ≤ rZ2) (hTh : rTh1 ≤ rTh2) :
    h3Tube V1 rZ1 rTh1 ⊆ h3Tube V2 rZ2 rTh2 := fun _ ⟨a, b, c, d, e⟩ => ⟨a, hV b, lt_of_lt_of_le c hZ, lt_of_lt_of_le d hTh, lt_of_lt_of_le e hTh⟩

private lemma s33b1b_tube_axis_mem {V : Set H3ModQ} {rZ rTh : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (ht : t ≠ 0) : ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh :=
  ⟨ht, by have : h3BaseQ (![0, q 0, q 1], ![t, 0, 0]) = q := by ext i; fin_cases i <;> rfl
          simpa [this] using hq, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩

private lemma s33b1b_contactToPhase_smul (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) :=
  Prod.ext rfl (by ext i; fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private lemma s33b1b_shrink_tube_mapsTo {U : Set F1PhasePt} {Φ : F1PhasePt → F1PhasePt} {V : Set H3ModQ} {rZ rTh : ℝ} {q : H3ModQ}
    (hUo : IsOpen U) (hUc : f1IsConic U) (hVo : IsOpen V) (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hCont : ContinuousAt Φ (![0, q 0, q 1], ![1, 0, 0]))
    (hHom : ∀ pt ∈ h3Tube V rZ rTh, ∀ c : ℂ, c ≠ 0 → Φ (pt.1, c • pt.2) = ((Φ pt).1, c • (Φ pt).2))
    (hMem : Φ (![0, q 0, q 1], ![1, 0, 0]) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball q δ ⊆ V ∧ δ ≤ rZ ∧ δ ≤ rTh ∧ Set.MapsTo Φ (h3Tube (Metric.ball q δ) δ δ) U := by
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hCont.preimage_mem_nhds (hUo.mem_nhds hMem))
  obtain ⟨ρ, hρ, hVball⟩ := Metric.isOpen_iff.mp hVo q hq
  let δ := min (min ε ρ) (min rZ rTh)
  have hδ : 0 < δ := lt_min (lt_min hε hρ) (lt_min hrZ hrTh)
  have hδε : δ ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδρ : δ ≤ ρ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδZ : δ ≤ rZ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδT : δ ≤ rTh := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨δ, hδ, (Metric.ball_subset_ball hδρ).trans hVball, hδZ, hδT, fun pt ⟨hp0, hqb, hz, h1, h2⟩ => ?_⟩
  let pt1 : F1PhasePt := (pt.1, (pt.2 0)⁻¹ • pt.2)
  have hpt1_ball : pt1 ∈ Metric.ball ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨(dist_pi_lt_iff hε).mpr fun i => by fin_cases i <;> [simpa [pt1, dist_eq_norm] using lt_of_lt_of_le hz hδε; exact lt_of_lt_of_le (lt_of_le_of_lt (dist_le_pi_dist (h3BaseQ pt) q 0) (Metric.mem_ball.mp hqb)) hδε; exact lt_of_lt_of_le (lt_of_le_of_lt (dist_le_pi_dist (h3BaseQ pt) q 1) (Metric.mem_ball.mp hqb)) hδε],
      (dist_pi_lt_iff hε).mpr fun i => by fin_cases i <;> [simpa [pt1, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hp0] using hε; simpa [pt1, Pi.smul_apply, smul_eq_mul, dist_eq_norm, div_eq_inv_mul] using lt_of_lt_of_le h1 hδε; simpa [pt1, Pi.smul_apply, smul_eq_mul, dist_eq_norm, div_eq_inv_mul] using lt_of_lt_of_le h2 hδε]⟩
  have hEq : (pt1.1, pt.2 0 • pt1.2) = pt := Prod.ext rfl (by ext i; simp [pt1, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hp0])
  have hΦ : Φ pt = ((Φ pt1).1, pt.2 0 • (Φ pt1).2) := by
    have := hHom pt1 (s33b1b_tube_conic V rZ rTh pt (s33b1b_tube_mono ((Metric.ball_subset_ball hδρ).trans hVball) hδZ hδT ⟨hp0, hqb, hz, h1, h2⟩) (pt.2 0)⁻¹ (inv_ne_zero hp0)) (pt.2 0) hp0
    rwa [hEq] at this
  rw [hΦ]; exact hUc (Φ pt1) (hBall hpt1_ball) (pt.2 0) hp0

private lemma s33b1b_sym_mono {m : ℤ} {U1 U2 : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U2 P) (hSub : U1 ⊆ U2) (h1o : IsOpen U1) (h1c : f1IsConic U1) :
    f1ZIsAnalytic m U1 P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), h1o, h1c,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
    fun K hKc hKU => hP.2.2.2.2 K hKc (hKU.trans hSub)⟩

private lemma s33b1b_sym_congr_an {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hEq : f1ZEqOn U Q P) : f1ZIsAnalytic m U Q := by
  refine ⟨fun d hd q hq => by rw [hEq d q hq]; exact hP.1 d hd q hq,
    hP.2.1, hP.2.2.1, fun r => ?_, fun K hKc hKU => ?_⟩
  · refine ⟨fun q hq => ((hP.2.2.2.1 r).1 q hq).congr
      (Filter.eventuallyEq_of_mem (hP.2.1.mem_nhds hq) fun y hy => (hEq (m - r) y hy).symm),
      fun q hq c hc => by
        change Q (m - r) q.1 (c • q.2) = c ^ (m - r) * Q (m - r) q.1 q.2
        rw [hEq (m - r) (q.1, c • q.2) (hP.2.2.1 q hq c hc), hEq (m - r) q hq]
        exact (hP.2.2.2.1 r).2 q hq c hc⟩
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hKc hKU
    exact ⟨M, A, hM, hA, fun r q hq => by
      change ‖Q (m - r) q.1 q.2‖ ≤ _; rw [hEq (m - r) q (hKU hq)]; exact hG r q hq⟩

private lemma s33b1b_symbolCone_open {V : Set H3ModQ} (hV : IsOpen V) :
    IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma s33b1b_symbolCone_conic (V : Set H3ModQ) :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ ⟨hV, ht⟩ => ⟨ht, fun _ hc => ⟨hV, mul_ne_zero hc ht⟩⟩

private lemma s33b1b_symbolCone_toH3 (V : Set H3ModQ) :
    opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
  ext ⟨q, t⟩; simp [opModToH3Set, h1SymbolCone, h3ConeDom, s33b1b_fin2_eta]

private lemma s33b1b_h3ConeDom_open {V : Set H3ModQ} (hV : IsOpen V) :
    IsOpen (h3ConeDom V) :=
  (hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)

private lemma s33b1b_opMod_mono {d : ℤ} {V1 V2 : Set H3ModQ} {v : OpModSec}
    (hv : opModIsAnalytic d (h1SymbolCone V2) v) (hSub : V1 ⊆ V2) (hV1o : IsOpen V1) :
    opModIsAnalytic d (h1SymbolCone V1) v := by
  have hSubW : h1SymbolCone V1 ⊆ h1SymbolCone V2 := fun _ ⟨h1, h2⟩ => ⟨hSub h1, h2⟩
  have hSubH : opModToH3Set (h1SymbolCone V1) ⊆ opModToH3Set (h1SymbolCone V2) := fun _ h => hSubW h
  refine ⟨fun k hk x hx => hv.1 k hk x (hSubW hx),
    by rw [s33b1b_symbolCone_toH3]; exact s33b1b_h3ConeDom_open hV1o,
    fun qt hqt c hc => (s33b1b_symbolCone_conic V1 _ hqt).2 c hc,
    fun qt hqt => (s33b1b_symbolCone_conic V1 _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSubH,
      fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSubH hqt) c hc⟩,
    fun K hKc hKW => hv.2.2.2.2.2 K hKc (hKW.trans hSubH)⟩

private lemma s33b1b_opMod_local {d : ℤ} {V : Set H3ModQ} {v : OpModSec}
    (hVo : IsOpen V)
    (hLoc : ∀ q ∈ V, ∃ (U : Set H3ModQ) (u : OpModSec),
      IsOpen U ∧ q ∈ U ∧ U ⊆ V ∧ opModIsAnalytic d (h1SymbolCone U) u ∧
      opModEqOn (h1SymbolCone U) v u) :
    opModIsAnalytic d (h1SymbolCone V) v := by
  refine ⟨fun k hk pt ⟨hptV, ht⟩ => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨U, u, _, hqU, _, hu, hEq⟩ := hLoc ![pt.1.1, pt.1.2] hptV
    rw [hEq k pt ⟨hqU, ht⟩]; exact hu.1 k hk pt ⟨hqU, ht⟩
  · rw [s33b1b_symbolCone_toH3]; exact s33b1b_h3ConeDom_open hVo
  · rw [s33b1b_symbolCone_toH3]; exact fun _ ⟨hq, ht⟩ _ hc => ⟨hq, mul_ne_zero hc ht⟩
  · rw [s33b1b_symbolCone_toH3]; exact fun _ h => h.2
  · intro r; rw [s33b1b_symbolCone_toH3]
    refine ⟨fun qt ⟨hq, ht⟩ => ?_, fun qt ⟨hq, ht⟩ c hc => ?_⟩
    · obtain ⟨U, u, hUo, hqU, _, hu, hEq⟩ := hLoc qt.1 hq
      have hAn := (hu.2.2.2.2.1 r).1 qt (by rw [s33b1b_symbolCone_toH3]; exact ⟨hqU, ht⟩)
      refine hAn.congr ?_
      filter_upwards [(s33b1b_h3ConeDom_open hUo).mem_nhds ⟨hqU, ht⟩] with x ⟨hxU, hxt⟩
      exact (hEq (d - r) ((x.1 0, x.1 1), x.2) ⟨by simpa [s33b1b_fin2_eta] using hxU, hxt⟩).symm
    · obtain ⟨U, u, _, hqU, _, hu, hEq⟩ := hLoc qt.1 hq
      have h1 : opModToH3Form d v r qt.1 (c * qt.2) = opModToH3Form d u r qt.1 (c * qt.2) :=
        hEq (d - r) ((qt.1 0, qt.1 1), c * qt.2) ⟨by simpa [s33b1b_fin2_eta] using hqU, mul_ne_zero hc ht⟩
      have h2 : opModToH3Form d v r qt.1 qt.2 = opModToH3Form d u r qt.1 qt.2 :=
        hEq (d - r) ((qt.1 0, qt.1 1), qt.2) ⟨by simpa [s33b1b_fin2_eta] using hqU, ht⟩
      change opModToH3Form d v r qt.1 (c * qt.2) = c ^ (d - r) * opModToH3Form d v r qt.1 qt.2
      rw [h1, h2]; exact (hu.2.2.2.2.1 r).2 qt (by rw [s33b1b_symbolCone_toH3]; exact ⟨hqU, ht⟩) c hc
  · rw [s33b1b_symbolCone_toH3]
    intro K hKc hKV
    have hCov : ∀ qt ∈ K, ∃ (δ M A : ℝ), 0 < δ ∧ 0 ≤ M ∧ 0 < A ∧
        ∀ r : ℕ, ∀ x ∈ Metric.ball qt δ, ‖opModToH3Form d v r x.1 x.2‖ ≤ M * A ^ r * (r.factorial : ℝ) := by
      intro qt hqt
      obtain ⟨U, u, hUo, hqU, _, hu, hEq⟩ := hLoc qt.1 (hKV hqt).1
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp (s33b1b_h3ConeDom_open hUo) qt ⟨hqU, (hKV hqt).2⟩
      have hSub : Metric.closedBall qt (ε / 2) ⊆ opModToH3Set (h1SymbolCone U) := by
        rw [s33b1b_symbolCone_toH3]; exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans hBall
      obtain ⟨M, A, hM, hA, hG⟩ := hu.2.2.2.2.2 _ (isCompact_closedBall qt (ε / 2)) hSub
      refine ⟨ε / 2, M, A, half_pos hε, hM, hA, fun r x hx => ?_⟩
      have hVeq : opModToH3Form d v r x.1 x.2 = opModToH3Form d u r x.1 x.2 :=
        hEq (d - r) _ (hSub (Metric.ball_subset_closedBall hx))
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
    exact le_trans (hB j r x hxj) (mul_le_mul_of_nonneg_right
      (mul_le_mul hMj hPow (pow_nonneg (le_of_lt (hA j)) r) hMtot) (Nat.cast_nonneg _))

private lemma s33b1b_opMod_neg1_of_vanish {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hv : opModIsAnalytic 0 W v) (h0 : ∀ pt ∈ W, v 0 pt.1 pt.2 = 0) :
    opModIsAnalytic (-1) W v := by
  have hShift : ∀ r : ℕ, opModToH3Form (-1) v r = opModToH3Form 0 v (r + 1) := fun r => by
    ext q t; simp only [opModToH3Form]; congr 1; omega
  have hExp : ∀ r : ℕ, ((-1 : ℤ) - (r : ℤ)) = (0 : ℤ) - ((r + 1 : ℕ) : ℤ) := fun r => by omega
  refine ⟨fun k hk pt hpt => if hk0 : k = 0 then hk0 ▸ h0 pt hpt else hv.1 k (by omega) pt hpt,
    hv.2.1, hv.2.2.1, hv.2.2.2.1, fun r => ?_, fun K hKc hKW => ?_⟩
  · have hEq : h3ModPiece (opModToH3Form (-1) v) r = h3ModPiece (opModToH3Form 0 v) (r + 1) := by
      ext qt; exact congr_fun (congr_fun (hShift r) qt.1) qt.2
    rw [hEq, hExp r]; exact hv.2.2.2.2.1 (r + 1)
  · obtain ⟨M, A, hM, hA, hG⟩ := hv.2.2.2.2.2 K hKc hKW
    refine ⟨M * A, 2 * A, mul_nonneg hM (le_of_lt hA), by linarith, fun r qt hqt => ?_⟩
    rw [hShift r]
    have hNat : (r + 1 : ℝ) ≤ (2 : ℝ) ^ r := by
      induction r with
      | zero => norm_num
      | succ n ih =>
        push_cast at ih ⊢; rw [pow_succ]; have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); linarith
    have hEq : M * A ^ (r + 1) * ((r + 1).factorial : ℝ) =
        (M * A) * (A ^ r * (r + 1 : ℝ)) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]; ring
    have h1 := hG (r + 1) qt hqt; rw [hEq] at h1
    have h2 : A ^ r * (r + 1 : ℝ) ≤ (2 * A) ^ r := by rw [mul_pow]; nlinarith [pow_nonneg (le_of_lt hA) r]
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (mul_nonneg hM (le_of_lt hA))) (Nat.cast_nonneg _))

private lemma s33b1b_opMod_add_smul_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec} {c : ℂ}
    (hu : opModIsAnalytic d W u) (hv : opModIsAnalytic d W v) :
    opModIsAnalytic d W (opModAdd u (opModSmul c v)) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, opModSmul, hu.1 k hk pt hpt, hv.1 k hk pt hpt],
    hu.2.1, hu.2.2.1, hu.2.2.2.1, fun r => ?_, fun K hKc hKW => ?_⟩
  · refine ⟨(hu.2.2.2.2.1 r).1.add (analyticOnNhd_const.mul (hv.2.2.2.2.1 r).1),
      fun qt hqt a ha => by
        change h3ModPiece (opModToH3Form d u) r (qt.1, a * qt.2) + c * h3ModPiece (opModToH3Form d v) r (qt.1, a * qt.2) =
          a ^ (d - r) * (h3ModPiece (opModToH3Form d u) r qt + c * h3ModPiece (opModToH3Form d v) r qt)
        rw [(hu.2.2.2.2.1 r).2 qt hqt a ha, (hv.2.2.2.2.1 r).2 qt hqt a ha]; ring⟩
  · obtain ⟨Mu, Au, hMu, hAu, hGu⟩ := hu.2.2.2.2.2 K hKc hKW
    obtain ⟨Mv, Av, hMv, hAv, hGv⟩ := hv.2.2.2.2.2 K hKc hKW
    let A := max Au Av; have hA : 0 < A := lt_of_lt_of_le hAu (le_max_left _ _)
    refine ⟨Mu + ‖c‖ * Mv, A, by positivity, hA, fun r qt hqt => ?_⟩
    change ‖opModToH3Form d u r qt.1 qt.2 + c * opModToH3Form d v r qt.1 qt.2‖ ≤ _
    have hAuA : Au ^ r ≤ A ^ r := pow_le_pow_left₀ (le_of_lt hAu) (le_max_left _ _) r
    have hAvA : Av ^ r ≤ A ^ r := pow_le_pow_left₀ (le_of_lt hAv) (le_max_right _ _) r
    calc ‖opModToH3Form d u r qt.1 qt.2 + c * opModToH3Form d v r qt.1 qt.2‖
        ≤ ‖opModToH3Form d u r qt.1 qt.2‖ + ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖ :=
          le_trans (norm_add_le _ _) (by rw [norm_mul])
      _ ≤ Mu * A ^ r * r.factorial + ‖c‖ * (Mv * A ^ r * r.factorial) :=
          add_le_add (le_trans (hGu r qt hqt) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAuA hMu) (Nat.cast_nonneg _)))
            (mul_le_mul_of_nonneg_left (le_trans (hGv r qt hqt)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAvA hMv) (Nat.cast_nonneg _))) (norm_nonneg c))
      _ = (Mu + ‖c‖ * Mv) * A ^ r * r.factorial := by ring

private lemma s33b1b_opMod_add_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec}
    (hu : opModIsAnalytic d W u) (hv : opModIsAnalytic d W v) :
    opModIsAnalytic d W (opModAdd u v) := by
  have h := s33b1b_opMod_add_smul_an (c := 1) hu hv
  have hEq : opModAdd u (opModSmul 1 v) = opModAdd u v := by ext k q t; simp [opModAdd, opModSmul]
  rwa [hEq] at h

private lemma s33b1b_opMod_smul_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  have h := s33b1b_opMod_add_smul_an (c := c) (s33b1b_opMod_add_smul_an (c := -1) hv hv) hv
  have hEq : opModAdd (opModAdd v (opModSmul (-1) v)) (opModSmul c v) = opModSmul c v := by
    ext k q t; simp [opModAdd, opModSmul]
  rwa [hEq] at h

private lemma s33b1b_opModGen0_an {V : Set H3ModQ} (hVo : IsOpen V) :
    opModIsAnalytic 0 (h1SymbolCone V) opModGen0 := by
  refine ⟨fun k hk _ _ => by simp [opModGen0, ne_of_gt hk],
    by rw [s33b1b_symbolCone_toH3]; exact s33b1b_h3ConeDom_open hVo,
    fun qt hqt c hc => (s33b1b_symbolCone_conic V _ hqt).2 c hc,
    fun qt hqt => (s33b1b_symbolCone_conic V _ hqt).1, fun r => ?_, fun K _ _ => ?_⟩
  · cases r with
    | zero =>
      have hEq : h3ModPiece (opModToH3Form 0 opModGen0) 0 = fun _ => 1 := by
        ext qt; simp [h3ModPiece, opModToH3Form, opModGen0]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
    | succ k =>
      have hEq : h3ModPiece (opModToH3Form 0 opModGen0) (k + 1) = fun _ => 0 := by
        ext qt; simp [h3ModPiece, opModToH3Form, opModGen0]; omega
      rw [hEq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · refine ⟨1, 1, zero_le_one, zero_lt_one, fun r qt _ => ?_⟩
    cases r with
    | zero => simp [opModToH3Form, opModGen0]
    | succ k =>
      have h0 : opModToH3Form 0 opModGen0 (k + 1) qt.1 qt.2 = 0 := by simp [opModToH3Form, opModGen0]; omega
      rw [h0, norm_zero]; positivity

private lemma s33b1b_constFunc_sym_an {V : Set H3ModQ} {rZ rTh : ℝ} {f : H3ModQ → ℂ}
    (hVo : IsOpen V) (hf : AnalyticOnNhd ℂ f V) :
    f1ZIsAnalytic 0 (h3Tube V rZ rTh) (f1OfDrop 0 (f1DropQ0 fun z => f (h3BaseQ z))) := by
  let U := h3Tube V rZ rTh
  let P := f1OfDrop 0 (f1DropQ0 fun z => f (h3BaseQ z))
  let Lbase : F1PhasePt →L[ℂ] H3ModQ := ContinuousLinearMap.pi fun j =>
    match j with
    | 0 => (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => ℂ) (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))
    | 1 => (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => ℂ) (2 : Fin 3)).comp
        (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))
  have hBaseEq : h3BaseQ = Lbase := by ext z j; fin_cases j <;> rfl
  have hBaseAn : AnalyticOnNhd ℂ h3BaseQ U := fun pt _ => by rw [hBaseEq]; exact Lbase.analyticAt pt
  refine ⟨fun d hd _ _ => by simp [f1OfDrop, not_le.mpr hd],
    s33b1b_tube_open hVo, s33b1b_tube_conic V rZ rTh, fun r => ?_, fun K hKc hKU => ?_⟩
  · cases r with
    | zero =>
      have hEq : f1Piece (f1ToDrop 0 P) 0 = fun z => f (h3BaseQ z) := by
        ext z; simp [f1Piece, f1ToDrop, P, f1OfDrop, f1DropQ0]
      rw [hEq]; exact ⟨hf.comp hBaseAn (fun _ h => h.2.1), fun _ _ _ _ => by simp [h3BaseQ]⟩
    | succ k =>
      have hEq : f1Piece (f1ToDrop 0 P) (k + 1) = fun _ => 0 := by
        ext z; simp [f1Piece, f1ToDrop, P, f1OfDrop, f1DropQ0]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
      ((hf.comp hBaseAn (fun _ h => h.2.1)).continuousOn.mono hKU)
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
    cases r with
    | zero =>
      have hEq : f1ToDrop 0 P 0 q.1 q.2 = f (h3BaseQ q) := by simp [f1ToDrop, P, f1OfDrop, f1DropQ0]
      have hB : ‖f (h3BaseQ q)‖ ≤ max M 0 := le_trans (hM q hq) (le_max_left M 0)
      rw [hEq]; simpa using hB
    | succ k =>
      have hEq : f1ToDrop 0 P (k + 1) q.1 q.2 = 0 := by simp [f1ToDrop, P, f1OfDrop, f1DropQ0]
      rw [hEq, norm_zero]; positivity

/-! ### Part B: Packaging a local cell and proving overlap agreement on any open `Vov ⊆ Wq₁ ∩ Wq₂` -/

private structure S33b1bCell {ι : Type} (O : IndependentOperatorTuple ι) (i : ι)
    (V_mod : Set H3ModQ) (rZ rTh rZ_c rTh_c : ℝ) (U_st : Set F1PhasePt)
    (phi_st phiInv_st : F1PhasePt → F1PhasePt) (straight straightInv : F1ZSym → F1ZSym)
    (phi_c : F1PhasePt → F1PhasePt) (st_c : F1ZSym → F1ZSym) (q : H3ModQ) where
  Wq : Set H3ModQ
  rZq : ℝ
  rThq : ℝ
  Uq : Set F1PhasePt
  phiInv_c : F1PhasePt → F1PhasePt
  stInv_c : F1ZSym → F1ZSym
  τ : OpModSec → OpModSec
  τInv : OpModSec → OpModSec
  hWqo : IsOpen Wq
  hqWq : q ∈ Wq
  hWqSub : Wq ⊆ V_mod
  hrZq : 0 < rZq
  hrZq_le : rZq ≤ rZ
  hrZq_c : rZq ≤ rZ_c
  hrThq : 0 < rThq
  hrThq_le : rThq ≤ rTh
  hrThq_c : rThq ≤ rTh_c
  hUqo : IsOpen Uq
  hUqc : f1IsConic Uq
  hUqSub : Uq ⊆ O.UOp i
  hPhiCAn : AnalyticOnNhd ℂ phi_c (h3Tube Wq rZq rThq)
  hPhiInvCAn : AnalyticOnNhd ℂ phiInv_c Uq
  hPhiCHom : ∀ pt ∈ h3Tube Wq rZq rThq, ∀ c : ℂ, c ≠ 0 →
    phi_c (pt.1, c • pt.2) = ((phi_c pt).1, c • (phi_c pt).2)
  hPhiInvCHom : ∀ z ∈ Uq, ∀ c : ℂ, c ≠ 0 →
    phiInv_c (z.1, c • z.2) = ((phiInv_c z).1, c • (phiInv_c z).2)
  hPhiCMaps : Set.MapsTo phi_c (h3Tube Wq rZq rThq) Uq
  hPhiCMapsUst : Set.MapsTo phi_c (h3Tube Wq rZq rThq) U_st
  hPhiStMaps : Set.MapsTo phi_st (h3Tube Wq rZq rThq) Uq
  hPhiCLeft : ∀ pt ∈ h3Tube Wq rZq rThq, phiInv_c (phi_c pt) = pt
  hPhiCRight : ∀ z ∈ Uq, phi_c (phiInv_c z) = z
  hStInvCSheaf : f1IsSheafLocalOpMap (h3Tube Wq rZq rThq) Uq stInv_c phiInv_c
  hStCLeft : ∀ V1, IsOpen V1 → f1IsConic V1 → V1 ⊆ Uq →
    ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (stInv_c (st_c P)) P
  hStCRight : ∀ V2, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube Wq rZq rThq →
    ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (st_c (stInv_c Q)) Q
  hPrinc1 : ∀ pt ∈ h1SymbolCone Wq, opModPrincipal 0 (τ opModGen0) pt.1 pt.2 = 1
  hAxis : ∀ w ∈ Wq, ∃ lam : ℂ, lam ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
    phiInv_c (phi_st (![0, w 0, w 1], ![t, 0, 0])) = (![0, w 0, w 1], ![lam * t, 0, 0]) ∧
    phiInv_st (phi_c (![0, w 0, w 1], ![t, 0, 0])) = (![0, w 0, w 1], ![lam⁻¹ * t, 0, 0])
  hSemi : ∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
    IsOpen V1 → V1 ⊆ Wq → IsOpen V2 → V2 ⊆ Wq →
    0 < rZ1 → rZ1 ≤ rZq → 0 < rTh1 → rTh1 ≤ rThq →
    0 < rZ2 → rZ2 ≤ rZq → 0 < rTh2 → rTh2 ≤ rThq →
    V2 ⊆ V1 → Set.MapsTo (fun pt => phiInv_c (phi_st pt)) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
    h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2)
      h4GermStdModAct h4GermStdModAct (fun P => straight (stInv_c P)) τ
  hSemiInv : ∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
    IsOpen V1 → V1 ⊆ Wq → IsOpen V2 → V2 ⊆ Wq →
    0 < rZ1 → rZ1 ≤ rZq → 0 < rTh1 → rTh1 ≤ rThq →
    0 < rZ2 → rZ2 ≤ rZq → 0 < rTh2 → rTh2 ≤ rThq →
    V1 ⊆ V2 → Set.MapsTo (fun pt => phiInv_st (phi_c pt)) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
    h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1)
      h4GermStdModAct h4GermStdModAct (fun Q => st_c (straightInv Q)) τInv
  hLin : ∀ V1 : Set H3ModQ, IsOpen V1 → V1 ⊆ Wq →
    (∀ d m1 m2, opModIsAnalytic d (h1SymbolCone V1) m1 → opModIsAnalytic d (h1SymbolCone V1) m2 →
      opModEqOn (h1SymbolCone V1) m1 m2 →
      opModEqOn (h1SymbolCone V1) (τ m1) (τ m2) ∧ opModEqOn (h1SymbolCone V1) (τInv m1) (τInv m2)) ∧
    (∀ d m1 m2, opModIsAnalytic d (h1SymbolCone V1) m1 → opModIsAnalytic d (h1SymbolCone V1) m2 →
      opModEqOn (h1SymbolCone V1) (τ (opModAdd m1 m2)) (opModAdd (τ m1) (τ m2)) ∧
      opModEqOn (h1SymbolCone V1) (τInv (opModAdd m1 m2)) (opModAdd (τInv m1) (τInv m2))) ∧
    (∀ d (c : ℂ) v, opModIsAnalytic d (h1SymbolCone V1) v →
      opModEqOn (h1SymbolCone V1) (τ (opModSmul c v)) (opModSmul c (τ v)) ∧
      opModEqOn (h1SymbolCone V1) (τInv (opModSmul c v)) (opModSmul c (τInv v))) ∧
    (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v →
      opModIsAnalytic d (h1SymbolCone V1) (τ v) ∧ opModIsAnalytic d (h1SymbolCone V1) (τInv v)) ∧
    (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v →
      opModEqOn (h1SymbolCone V1) (τInv (τ v)) v ∧ opModEqOn (h1SymbolCone V1) (τ (τInv v)) v)
  hPsiSheaf : f1IsSheafLocalOpMap (h3Tube Wq rZq rThq) (h3Tube Wq rZq rThq)
    (fun P => straight (stInv_c P)) (fun pt => phiInv_c (phi_st pt))
  hPsiInvPair : ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube Wq rZq rThq →
    IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube Wq rZq rThq →
    Set.MapsTo (fun pt => phiInv_c (phi_st pt)) V2 V1 →
    Set.MapsTo (fun pt => phiInv_st (phi_c pt)) V1 V2 →
    (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (st_c (straightInv (straight (stInv_c P)))) P) ∧
    (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight (stInv_c (st_c (straightInv Q)))) Q)

private lemma s33b1b_cells_agree
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {ι : Type} {O : IndependentOperatorTuple ι} {i : ι}
    {V_mod : Set H3ModQ} {rZ rTh rZ_c rTh_c : ℝ} {U_st : Set F1PhasePt}
    {phi_st phiInv_st : F1PhasePt → F1PhasePt} {straight straightInv : F1ZSym → F1ZSym}
    {phi_c : F1PhasePt → F1PhasePt} {st_c : F1ZSym → F1ZSym}
    (hPhiStAn : AnalyticOnNhd ℂ phi_st (h3Tube V_mod rZ rTh))
    (hPhiInvStAn : AnalyticOnNhd ℂ phiInv_st U_st)
    (hPhiStRight : ∀ z ∈ U_st, phi_st (phiInv_st z) = z)
    (hPhiStHom : ∀ q ∈ h3Tube V_mod rZ rTh, ∀ c : ℂ, c ≠ 0 →
      phi_st (q.1, c • q.2) = ((phi_st q).1, c • (phi_st q).2))
    (hPhiInvStHom : ∀ z ∈ U_st, ∀ c : ℂ, c ≠ 0 →
      phiInv_st (z.1, c • z.2) = ((phiInv_st z).1, c • (phiInv_st z).2))
    (hStSheaf : f1IsSheafLocalOpMap (O.UOp i) (h3Tube V_mod rZ rTh) straight phi_st)
    {q1 q2 : H3ModQ}
    (C1 : S33b1bCell O i V_mod rZ rTh rZ_c rTh_c U_st phi_st phiInv_st straight straightInv phi_c st_c q1)
    (C2 : S33b1bCell O i V_mod rZ rTh rZ_c rTh_c U_st phi_st phiInv_st straight straightInv phi_c st_c q2)
    {Vov : Set H3ModQ} (hVovo : IsOpen Vov) (hVovSub : Vov ⊆ C1.Wq ∩ C2.Wq) :
    let W := h1SymbolCone Vov
    (∀ d v, opModIsAnalytic d W v → opModEqOn W (C2.τ v) (C1.τ v)) ∧
    (∀ d w, opModIsAnalytic d W w → opModEqOn W (C2.τInv w) (C1.τInv w)) := by
  let W := h1SymbolCone Vov
  have hVov1 : Vov ⊆ C1.Wq := hVovSub.trans Set.inter_subset_left
  have hVov2 : Vov ⊆ C2.Wq := hVovSub.trans Set.inter_subset_right
  let T : OpModSec → OpModSec := fun v => C1.τInv (C2.τ v)
  have hTSemi : ∀ (V : Set H3ModQ) (rZ0 rTh0 : ℝ), IsOpen V → 0 < rZ0 → 0 < rTh0 →
      h1SymbolCone V ⊆ W →
      h4IsOpModSemiOn (h3Tube V rZ0 rTh0) (h1SymbolCone V) (h1SymbolCone V)
        h4GermStdModAct h4GermStdModAct id T := by
    intro V rZ0 rTh0 hVo hrZ0 hrTh0 hSubW
    have hVV : V ⊆ Vov := fun w hw => by
      have h : ((w 0, w 1), (1 : ℂ)) ∈ W := hSubW ⟨by simpa [s33b1b_fin2_eta] using hw, one_ne_zero⟩
      simpa [s33b1b_fin2_eta] using h.1
    have hV1 : V ⊆ C1.Wq := hVV.trans hVov1
    have hV2 : V ⊆ C2.Wq := hVV.trans hVov2
    have hL1V := C1.hLin V hVo hV1
    have hL2V := C2.hLin V hVo hV2
    refine ⟨fun d m1 m2 h1 h2 hEq =>
        (hL1V.1 d _ _ ((hL2V.2.2.2.1 d m1 h1).1) ((hL2V.2.2.2.1 d m2 h2).1) ((hL2V.1 d m1 m2 h1 h2 hEq).1)).2,
      fun d m1 m2 h1 h2 => by
        have hAdd := s33b1b_opMod_add_an ((hL2V.2.2.2.1 d m1 h1).1) ((hL2V.2.2.2.1 d m2 h2).1)
        have hE1 := (hL1V.1 d _ _ ((hL2V.2.2.2.1 d _ (s33b1b_opMod_add_an h1 h2)).1) hAdd
          ((hL2V.2.1 d m1 m2 h1 h2).1)).2
        have hE2 := (hL1V.2.1 d _ _ ((hL2V.2.2.2.1 d m1 h1).1) ((hL2V.2.2.2.1 d m2 h2).1)).2
        exact fun k pt hpt => (hE1 k pt hpt).trans (hE2 k pt hpt),
      fun d c v hv => by
        have hSm := s33b1b_opMod_smul_an c ((hL2V.2.2.2.1 d v hv).1)
        have hE1 := (hL1V.1 d _ _ ((hL2V.2.2.2.1 d _ (s33b1b_opMod_smul_an c hv)).1) hSm
          ((hL2V.2.2.1 d c v hv).1)).2
        have hE2 := (hL1V.2.2.1 d c _ ((hL2V.2.2.2.1 d v hv).1)).2
        exact fun k pt hpt => (hE1 k pt hpt).trans (hE2 k pt hpt),
      fun d v hv => (hL1V.2.2.2.1 d _ ((hL2V.2.2.2.1 d v hv).1)).2,
      fun m d P v hP hv k pt ⟨hqV, ht⟩ => ?_⟩
    let w : H3ModQ := ![pt.1.1, pt.1.2]
    let rZm := min (min rZ0 C1.rZq) C2.rZq
    let rThm := min (min rTh0 C1.rThq) C2.rThq
    have hrZm : 0 < rZm := lt_min (lt_min hrZ0 C1.hrZq) C2.hrZq
    have hrThm : 0 < rThm := lt_min (lt_min hrTh0 C1.hrThq) C2.hrThq
    obtain ⟨lam1, hlam1, hAx1⟩ := C1.hAxis w (hV1 hqV)
    have hMem1 : C1.phiInv_c (phi_st (![0, w 0, w 1], ![1, 0, 0])) ∈ h3Tube V rZm rThm := by
      rw [(hAx1 1 one_ne_zero).1, mul_one]; exact s33b1b_tube_axis_mem hqV hrZm hrThm hlam1
    have hCont1 : ContinuousAt (fun z => C1.phiInv_c (phi_st z)) (![0, w 0, w 1], ![1, 0, 0]) :=
      (C1.hPhiInvCAn _ (C1.hPhiStMaps (s33b1b_tube_axis_mem (hV1 hqV) C1.hrZq C1.hrThq one_ne_zero))).continuousAt.comp
        (hPhiStAn _ (s33b1b_tube_axis_mem (C1.hWqSub (hV1 hqV)) (lt_of_lt_of_le C1.hrZq C1.hrZq_le)
          (lt_of_lt_of_le C1.hrThq C1.hrThq_le) one_ne_zero)).continuousAt
    obtain ⟨r1, hr1, hB1Sub, hr1Z, hr1Th, hMap1⟩ := s33b1b_shrink_tube_mapsTo (s33b1b_tube_open hVo)
      (s33b1b_tube_conic V rZm rThm) hVo hqV hrZm hrThm hCont1
      (fun z hz c hc => by
        have h1 : z ∈ h3Tube C1.Wq C1.rZq C1.rThq :=
          s33b1b_tube_mono hV1 ((min_le_left _ _).trans (min_le_right _ _))
            ((min_le_left _ _).trans (min_le_right _ _)) hz
        rw [hPhiStHom z (s33b1b_tube_mono C1.hWqSub C1.hrZq_le C1.hrThq_le h1) c hc,
          C1.hPhiInvCHom _ (C1.hPhiStMaps h1) c hc])
      hMem1
    let B1 := Metric.ball w r1
    have hB1_C1 : h3Tube B1 r1 r1 ⊆ h3Tube C1.Wq C1.rZq C1.rThq :=
      s33b1b_tube_mono (hB1Sub.trans hV1)
        (hr1Z.trans ((min_le_left _ _).trans (min_le_right _ _)))
        (hr1Th.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hB1_C2 : h3Tube B1 r1 r1 ⊆ h3Tube C2.Wq C2.rZq C2.rThq :=
      s33b1b_tube_mono (hB1Sub.trans hV2) (hr1Z.trans (min_le_right _ _)) (hr1Th.trans (min_le_right _ _))
    have hB1_Vm : h3Tube B1 r1 r1 ⊆ h3Tube V_mod rZ rTh :=
      hB1_C1.trans (s33b1b_tube_mono C1.hWqSub C1.hrZq_le C1.hrThq_le)
    have hPhiEq : ∀ z ∈ h3Tube B1 r1 r1, C2.phiInv_c (phi_st z) = C1.phiInv_c (phi_st z) := fun z hz => by
      have h1C2 : C1.phiInv_c (phi_st z) ∈ h3Tube C2.Wq C2.rZq C2.rThq :=
        s33b1b_tube_mono hV2 (min_le_right _ _) (min_le_right _ _) (hMap1 hz)
      calc C2.phiInv_c (phi_st z) = C2.phiInv_c (phi_c (C1.phiInv_c (phi_st z))) := by
            rw [C1.hPhiCRight _ (C1.hPhiStMaps (hB1_C1 hz))]
        _ = C1.phiInv_c (phi_st z) := C2.hPhiCLeft _ h1C2
    have hMap2 : Set.MapsTo (fun z => C2.phiInv_c (phi_st z)) (h3Tube B1 r1 r1) (h3Tube V rZm rThm) :=
      fun z hz => by dsimp only; rw [hPhiEq z hz]; exact hMap1 hz
    have hMemInv : phiInv_st (phi_c (![0, w 0, w 1], ![1, 0, 0])) ∈ h3Tube B1 r1 r1 := by
      rw [(hAx1 1 one_ne_zero).2, mul_one]
      exact s33b1b_tube_axis_mem (Metric.mem_ball_self hr1) hr1 hr1 (inv_ne_zero hlam1)
    have hContInv : ContinuousAt (fun z => phiInv_st (phi_c z)) (![0, w 0, w 1], ![1, 0, 0]) :=
      (hPhiInvStAn _ (C1.hPhiCMapsUst (s33b1b_tube_axis_mem (hV1 hqV) C1.hrZq C1.hrThq one_ne_zero))).continuousAt.comp
        (C1.hPhiCAn _ (s33b1b_tube_axis_mem (hV1 hqV) C1.hrZq C1.hrThq one_ne_zero)).continuousAt
    obtain ⟨r2, hr2, hB2Sub, hr2Z, hr2Th, hMapInv⟩ := s33b1b_shrink_tube_mapsTo
      (s33b1b_tube_open Metric.isOpen_ball) (s33b1b_tube_conic B1 r1 r1) Metric.isOpen_ball
      (Metric.mem_ball_self hr1) hr1 hr1 hContInv
      (fun z hz c hc => by
        rw [C1.hPhiCHom z (hB1_C1 hz) c hc, hPhiInvStHom _ (C1.hPhiCMapsUst (hB1_C1 hz)) c hc])
      hMemInv
    let B2 := Metric.ball w r2
    let Vsrc := h3Tube V rZm rThm
    have hVsrc1 : Vsrc ⊆ h3Tube C1.Wq C1.rZq C1.rThq :=
      s33b1b_tube_mono hV1 ((min_le_left _ _).trans (min_le_right _ _))
        ((min_le_left _ _).trans (min_le_right _ _))
    have hVsrc2 : Vsrc ⊆ h3Tube C2.Wq C2.rZq C2.rThq :=
      s33b1b_tube_mono hV2 (min_le_right _ _) (min_le_right _ _)
    have hPsub : f1ZIsAnalytic m Vsrc P :=
      s33b1b_sym_mono hP (s33b1b_tube_mono Subset.rfl ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_left _ _).trans (min_le_left _ _))) (s33b1b_tube_open hVo) (s33b1b_tube_conic V rZm rThm)
    let Um := (C1.Uq ∩ C1.phiInv_c ⁻¹' Vsrc) ∩ (C2.Uq ∩ C2.phiInv_c ⁻¹' Vsrc)
    have hUmo : IsOpen Um :=
      (C1.hPhiInvCAn.continuousOn.isOpen_inter_preimage C1.hUqo (s33b1b_tube_open hVo)).inter
        (C2.hPhiInvCAn.continuousOn.isOpen_inter_preimage C2.hUqo (s33b1b_tube_open hVo))
    have hUmc : f1IsConic Um := fun z ⟨⟨hz1, hp1⟩, ⟨hz2, hp2⟩⟩ c hc =>
      ⟨⟨C1.hUqc z hz1 c hc, by rw [Set.mem_preimage, C1.hPhiInvCHom z hz1 c hc]; exact s33b1b_tube_conic V rZm rThm _ hp1 c hc⟩,
       ⟨C2.hUqc z hz2 c hc, by rw [Set.mem_preimage, C2.hPhiInvCHom z hz2 c hc]; exact s33b1b_tube_conic V rZm rThm _ hp2 c hc⟩⟩
    have hP1 : f1ZIsAnalytic m Um (C1.stInv_c P) :=
      ((C1.hStInvCSheaf Vsrc Um (s33b1b_tube_open hVo) (s33b1b_tube_conic V rZm rThm) hVsrc1
        hUmo hUmc (Set.inter_subset_left.trans Set.inter_subset_left) (fun z hz => hz.1.2)).2.2.2.2.1 m P hPsub).1
    have hRight1 : f1ZEqOn Vsrc (st_c (C1.stInv_c P)) P :=
      C1.hStCRight Vsrc (s33b1b_tube_open hVo) (s33b1b_tube_conic V rZm rThm) hVsrc1 m P hPsub
    have hUmEq : f1ZEqOn Um (C2.stInv_c P) (C1.stInv_c P) := fun a z hz =>
      ((C2.hStInvCSheaf Vsrc Um (s33b1b_tube_open hVo) (s33b1b_tube_conic V rZm rThm) hVsrc2
          hUmo hUmc (Set.inter_subset_right.trans Set.inter_subset_left) (fun z hz => hz.2.2)).1
        _ _ hRight1 a z hz).symm.trans
        (C2.hStCLeft Um hUmo hUmc (Set.inter_subset_right.trans Set.inter_subset_left) m _ hP1 a z hz)
    have hStMap : Set.MapsTo phi_st (h3Tube B1 r1 r1) Um := fun z hz =>
      ⟨⟨C1.hPhiStMaps (hB1_C1 hz), hMap1 hz⟩, ⟨C2.hPhiStMaps (hB1_C2 hz), hMap2 hz⟩⟩
    have hPsiEq : f1ZEqOn (h3Tube B1 r1 r1) (straight (C2.stInv_c P)) (straight (C1.stInv_c P)) :=
      (hStSheaf Um (h3Tube B1 r1 r1) hUmo hUmc
        ((Set.inter_subset_left.trans Set.inter_subset_left).trans C1.hUqSub)
        (s33b1b_tube_open Metric.isOpen_ball) (s33b1b_tube_conic B1 r1 r1) hB1_Vm hStMap).1 _ _ hUmEq
    have hPsi1An : f1ZIsAnalytic m (h3Tube B1 r1 r1) (straight (C1.stInv_c P)) :=
      ((C1.hPsiSheaf Vsrc (h3Tube B1 r1 r1) (s33b1b_tube_open hVo) (s33b1b_tube_conic V rZm rThm) hVsrc1
        (s33b1b_tube_open Metric.isOpen_ball) (s33b1b_tube_conic B1 r1 r1) hB1_C1 hMap1).2.2.2.2.1 m P hPsub).1
    let V1_inv := h3Tube B2 r2 r2
    let V2_inv := h3Tube B1 r1 r1 ∩ (fun z => C1.phiInv_c (phi_st z)) ⁻¹' V1_inv
    have hContPhi1 : ContinuousOn (fun z => C1.phiInv_c (phi_st z)) (h3Tube B1 r1 r1) :=
      C1.hPhiInvCAn.continuousOn.comp (hPhiStAn.continuousOn.mono hB1_Vm) (fun z hz => C1.hPhiStMaps (hB1_C1 hz))
    have hV2_invo : IsOpen V2_inv :=
      hContPhi1.isOpen_inter_preimage (s33b1b_tube_open Metric.isOpen_ball) (s33b1b_tube_open Metric.isOpen_ball)
    have hV2_invc : f1IsConic V2_inv := fun z ⟨hz1, hz2⟩ c hc => by
      refine ⟨s33b1b_tube_conic B1 r1 r1 z hz1 c hc, ?_⟩
      change C1.phiInv_c (phi_st (z.1, c • z.2)) ∈ V1_inv
      rw [hPhiStHom z (hB1_Vm hz1) c hc, C1.hPhiInvCHom _ (C1.hPhiStMaps (hB1_C1 hz1)) c hc]
      exact s33b1b_tube_conic B2 r2 r2 _ hz2 c hc
    have hB2_B1 : V1_inv ⊆ h3Tube B1 r1 r1 := s33b1b_tube_mono hB2Sub hr2Z hr2Th
    have hM_inv : Set.MapsTo (fun z => phiInv_st (phi_c z)) V1_inv V2_inv := fun z hz => by
      refine ⟨hMapInv hz, ?_⟩
      change C1.phiInv_c (phi_st (phiInv_st (phi_c z))) ∈ V1_inv
      rw [hPhiStRight _ (C1.hPhiCMapsUst (hB1_C1 (hB2_B1 hz))), C1.hPhiCLeft z (hB1_C1 (hB2_B1 hz))]
      exact hz
    have hP_B2 : f1ZIsAnalytic m V1_inv P :=
      s33b1b_sym_mono hPsub (s33b1b_tube_mono (hB2Sub.trans hB1Sub) (hr2Z.trans hr1Z) (hr2Th.trans hr1Th))
        (s33b1b_tube_open Metric.isOpen_ball) (s33b1b_tube_conic B2 r2 r2)
    have hPsiInvEq : f1ZEqOn V1_inv (st_c (straightInv (straight (C1.stInv_c P)))) P :=
      (C1.hPsiInvPair V1_inv V2_inv (s33b1b_tube_open Metric.isOpen_ball) (s33b1b_tube_conic B2 r2 r2)
        (hB2_B1.trans hB1_C1) hV2_invo hV2_invc (Set.inter_subset_left.trans hB1_C1) (fun _ h => h.2) hM_inv).1
        m P hP_B2
    have hS2 := C2.hSemi V B1 rZm rThm r1 r1 hVo hV2 Metric.isOpen_ball (hB1Sub.trans hV2)
      hrZm (min_le_right _ _) hrThm (min_le_right _ _)
      hr1 (hr1Z.trans (min_le_right _ _)) hr1 (hr1Th.trans (min_le_right _ _)) hB1Sub hMap2
    have hS1 := C1.hSemiInv B2 B1 r2 r2 r1 r1 Metric.isOpen_ball (hB2Sub.trans (hB1Sub.trans hV1))
      Metric.isOpen_ball (hB1Sub.trans hV1)
      hr2 (hr2Z.trans (hr1Z.trans ((min_le_left _ _).trans (min_le_right _ _))))
      hr2 (hr2Th.trans (hr1Th.trans ((min_le_left _ _).trans (min_le_right _ _))))
      hr1 (hr1Z.trans ((min_le_left _ _).trans (min_le_right _ _)))
      hr1 (hr1Th.trans ((min_le_left _ _).trans (min_le_right _ _))) hB2Sub hMapInv
    have hAlgB1 := hB2a.2.2.1 (h3Tube B1 r1 r1) (h1SymbolCone B1)
      (s33b1b_tube_open Metric.isOpen_ball) (s33b1b_tube_conic B1 r1 r1)
      (s33b1b_symbolCone_open Metric.isOpen_ball) (s33b1b_symbolCone_conic B1)
      (fun x hx => s33b1b_tube_axis_mem hx.1 hr1 hr1 hx.2)
    have hAlgB2 := hB2a.2.2.1 V1_inv (h1SymbolCone B2)
      (s33b1b_tube_open Metric.isOpen_ball) (s33b1b_tube_conic B2 r2 r2)
      (s33b1b_symbolCone_open Metric.isOpen_ball) (s33b1b_symbolCone_conic B2)
      (fun x hx => s33b1b_tube_axis_mem hx.1 hr2 hr2 hx.2)
    have hAlgV := hB2a.2.2.1 Vsrc (h1SymbolCone V)
      (s33b1b_tube_open hVo) (s33b1b_tube_conic V rZm rThm)
      (s33b1b_symbolCone_open hVo) (s33b1b_symbolCone_conic V)
      (fun x hx => s33b1b_tube_axis_mem hx.1 hrZm hrThm hx.2)
    have hC2v : opModIsAnalytic d (h1SymbolCone B1) (C2.τ v) := hS2.2.2.2.1 d v hv
    have hE_ab : opModEqOn (h1SymbolCone B1) (C2.τ (h4GermStdModAct P v))
        (h4GermStdModAct (straight (C1.stInv_c P)) (C2.τ v)) := fun a x hx =>
      (hS2.2.2.2.2 m d P v hPsub hv a x hx).trans
        (hAlgB1.1 m d _ _ _ _ (s33b1b_sym_congr_an hPsi1An hPsiEq) hPsi1An hC2v hC2v hPsiEq (fun _ _ _ => rfl) a x hx)
    have hTv : opModIsAnalytic d (h1SymbolCone B2) (C1.τInv (C2.τ v)) := hS1.2.2.2.1 d _ hC2v
    have hptB2 : pt ∈ h1SymbolCone B2 := ⟨Metric.mem_ball_self hr2, ht⟩
    exact ((hS1.1 (m + d) _ _ (hS2.2.2.2.1 (m + d) _ (hAlgV.2.1 m d P v hPsub hv))
        (hAlgB1.2.1 m d _ _ hPsi1An hC2v) hE_ab k pt hptB2).trans
      (hS1.2.2.2.2 m d _ _ hPsi1An hC2v k pt hptB2)).trans
      (hAlgB2.1 m d _ _ _ _ (s33b1b_sym_congr_an hP_B2 hPsiInvEq) hP_B2 hTv hTv hPsiInvEq (fun _ _ _ => rfl) k pt hptB2)
  have hL1ov := C1.hLin Vov hVovo hVov1
  have hL2ov := C2.hLin Vov hVovo hVov2
  have hTPrinc1 : ∀ pt ∈ W, opModPrincipal 0 (T opModGen0) pt.1 pt.2 = 1 := by
    intro pt hpt
    have hGen := s33b1b_opModGen0_an hVovo
    have h1 := (hL1ov.2.2.2.1 0 opModGen0 hGen).1
    have h2 := (hL2ov.2.2.2.1 0 opModGen0 hGen).1
    let diff := opModAdd (C2.τ opModGen0) (opModSmul (-1) (C1.τ opModGen0))
    have hDiffNeg1 : opModIsAnalytic (-1) W diff :=
      s33b1b_opMod_neg1_of_vanish (s33b1b_opMod_add_smul_an h2 h1) fun x hx => by
        change C2.τ opModGen0 0 x.1 x.2 + (-1) * C1.τ opModGen0 0 x.1 x.2 = 0
        have e1 : C1.τ opModGen0 0 x.1 x.2 = 1 := C1.hPrinc1 x ⟨hVov1 hx.1, hx.2⟩
        have e2 : C2.τ opModGen0 0 x.1 x.2 = 1 := C2.hPrinc1 x ⟨hVov2 hx.1, hx.2⟩
        rw [e1, e2]; ring
    have hZero : C1.τInv diff 0 pt.1 pt.2 = 0 := ((hL1ov.2.2.2.1 (-1) diff hDiffNeg1).2).1 0 (by omega) pt hpt
    have hLinDiff : C1.τInv diff 0 pt.1 pt.2 =
        C1.τInv (C2.τ opModGen0) 0 pt.1 pt.2 + (-1) * C1.τInv (C1.τ opModGen0) 0 pt.1 pt.2 :=
      ((hL1ov.2.1 0 _ _ h2 (s33b1b_opMod_smul_an (-1) h1)).2 0 pt hpt).trans
        (by simp only [opModAdd, opModSmul, (hL1ov.2.2.1 0 (-1) _ h1).2 0 pt hpt])
    have hInv1 : C1.τInv (C1.τ opModGen0) 0 pt.1 pt.2 = 1 := (hL1ov.2.2.2.2 0 opModGen0 hGen).1 0 pt hpt
    change C1.τInv (C2.τ opModGen0) 0 pt.1 pt.2 = 1
    rw [hLinDiff, hInv1] at hZero; linear_combination hZero
  have hTid : ∀ d v, opModIsAnalytic d W v → opModEqOn W (T v) v :=
    hB2a.2.2.2.1.2 W T (s33b1b_symbolCone_open hVovo) (s33b1b_symbolCone_conic Vov) hTSemi hTPrinc1
  have hFwd : ∀ d v, opModIsAnalytic d W v → opModEqOn W (C2.τ v) (C1.τ v) := fun d v hv => fun k pt hpt =>
    ((hL1ov.2.2.2.2 d (C2.τ v) ((hL2ov.2.2.2.1 d v hv).1)).2 k pt hpt).symm.trans
      ((hL1ov.1 d (T v) v ((hL1ov.2.2.2.1 d _ ((hL2ov.2.2.2.1 d v hv).1)).2) hv (hTid d v hv)).1 k pt hpt)
  refine ⟨hFwd, fun d w hw => fun k pt hpt => ?_⟩
  have h1 := (hL2ov.1 d _ _ ((hL2ov.2.2.2.1 d _ ((hL1ov.2.2.2.1 d w hw).2)).1) hw
    (fun a x hx => (hFwd d (C1.τInv w) ((hL1ov.2.2.2.1 d w hw).2) a x hx).trans
      ((hL1ov.2.2.2.2 d w hw).2 a x hx))).2 k pt hpt
  exact h1.symm.trans ((hL2ov.2.2.2.2 d (C1.τInv w) ((hL1ov.2.2.2.1 d w hw).2)).1 k pt hpt)

/-! ### Part C: Global sheaf-glued `(iso, isoInv)` and exact order-0 principal-symbol match -/

private lemma s33b1b_part1
    (hCell : T_h_4c2d_lorentz_family_sky_straight_cell_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    (hUOp : ∀ j, O.UOp j ⊆ f1ConicSector) (hStd : OpIsLocallyStandardModuleAtV2 O x)
    {q_c : ℂ × ℂ} {V_c : Set H3ModQ} {rZ_c rTh_c : ℝ}
    {phi_c : F1PhasePt → F1PhasePt} {st_c : F1ZSym → F1ZSym} {iso_c isoInv_c : OpModSec → OpModSec}
    (hBase : H1ChosenStraighteningV1 O x i q_c V_c rZ_c rTh_c phi_c st_c iso_c isoInv_c)
    {q0 : ℂ × ℂ} {V_mod : Set H3ModQ} {rZ rTh : ℝ} {U_st : Set F1PhasePt}
    {phi_st phiInv_st : F1PhasePt → F1PhasePt} {straight straightInv : F1ZSym → F1ZSym}
    (hVmo : IsOpen V_mod) (hVmp : IsPreconnected V_mod) (hq0 : (![q0.1, q0.2] : H3ModQ) ∈ V_mod)
    (hVmSub : V_mod ⊆ V_c) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hUsto : IsOpen U_st) (hUstc : f1IsConic U_st) (hUstSub : U_st ⊆ O.UOp i)
    (hPhiStAn : AnalyticOnNhd ℂ phi_st (h3Tube V_mod rZ rTh))
    (hPhiInvStAn : AnalyticOnNhd ℂ phiInv_st U_st)
    (hPhiStMaps : Set.MapsTo phi_st (h3Tube V_mod rZ rTh) U_st)
    (hPhiStLeft : ∀ q ∈ h3Tube V_mod rZ rTh, phiInv_st (phi_st q) = q)
    (hPhiStRight : ∀ z ∈ U_st, phi_st (phiInv_st z) = z)
    (hPhiStHom : ∀ q ∈ h3Tube V_mod rZ rTh, ∀ c : ℂ, c ≠ 0 →
      phi_st (q.1, c • q.2) = ((phi_st q).1, c • (phi_st q).2))
    (hPhiInvStHom : ∀ z ∈ U_st, ∀ c : ℂ, c ≠ 0 →
      phiInv_st (z.1, c • z.2) = ((phiInv_st z).1, c • (phiInv_st z).2))
    (hPhiStSymp : ∀ q ∈ h3Tube V_mod rZ rTh, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (phi_st q).2 a * (fderiv ℂ phi_st q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a)
    (hPhiStLam : ∀ q ∈ h3Tube V_mod rZ rTh ∩ h3Lambda0Set,
      let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
      ∃ t' : ℂ, t' ≠ 0 ∧
        phi_st q = f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q2) i) t')
    (hStSheaf : f1IsSheafLocalOpMap (O.UOp i) (h3Tube V_mod rZ rTh) straight phi_st)
    (hStInvSheaf : f1IsSheafLocalOpMap (h3Tube V_mod rZ rTh) U_st straightInv phiInv_st)
    (hStLeft : ∀ V1, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_st →
      ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv (straight P)) P)
    (hStRight : ∀ V2, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_mod rZ rTh →
      ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight (straightInv Q)) Q) :
    ∃ iso isoInv : OpModSec → OpModSec,
      H1ChosenStraighteningV1 O x i q0 V_mod rZ rTh phi_st straight iso isoInv ∧
      (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ V_mod →
        ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
          ∀ pt ∈ h1SymbolCone V',
            opModPrincipal 0 (iso v) pt.1 pt.2 = opModPrincipal 0 (iso_c v) pt.1 pt.2) ∧
      (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ V_mod →
        ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
          ∀ pt ∈ h1SymbolCone V',
            opModPrincipal 0 (iso_c (isoInv w)) pt.1 pt.2 = opModPrincipal 0 w pt.1 pt.2) := by
  have hCellEx : ∀ q : V_mod,
      Nonempty (S33b1bCell O i V_mod rZ rTh rZ_c rTh_c U_st phi_st phiInv_st straight straightInv phi_c st_c q.1) := by
    intro q
    obtain ⟨Wq, rZq, rThq, Uq, phiInv_c, stInv_c, τ, τInv,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ :=
      hCell O x i hUOp hStd q_c V_c rZ_c rTh_c phi_c st_c iso_c isoInv_c hBase
        V_mod rZ rTh U_st phi_st phiInv_st straight straightInv
        hVmo hVmSub hrZ hrTh hUsto hUstc hUstSub hPhiStAn hPhiInvStAn hPhiStMaps hPhiStLeft
        hPhiStHom hPhiInvStHom hPhiStSymp hPhiStLam hStSheaf hStInvSheaf hStLeft hStRight q.1 q.2
    exact ⟨⟨Wq, rZq, rThq, Uq, phiInv_c, stInv_c, τ, τInv,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩⟩
  let cell : ∀ q : V_mod, S33b1bCell O i V_mod rZ rTh rZ_c rTh_c U_st phi_st phiInv_st straight straightInv phi_c st_c q.1 :=
    fun q => Classical.choice (hCellEx q)
  let M : OpModSec → OpModSec := fun v k pt t =>
    if h : (![pt.1, pt.2] : H3ModQ) ∈ V_mod then (cell ⟨![pt.1, pt.2], h⟩).τ v k pt t else 0
  let MInv : OpModSec → OpModSec := fun w k pt t =>
    if h : (![pt.1, pt.2] : H3ModQ) ∈ V_mod then (cell ⟨![pt.1, pt.2], h⟩).τInv w k pt t else 0
  have hModDom_eq : ∀ V' : Set H3ModQ, V' ⊆ V_mod →
      {pt ∈ O.modDom x i | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'} = h1SymbolCone V' := fun V' hV' => by
    ext ⟨q, t⟩; constructor
    · rintro ⟨hmd, hq⟩; exact ⟨hq, (hStd.2.1 i q t).mp hmd |>.1⟩
    · rintro ⟨hq, ht⟩; exact ⟨hBase.2.2.2.2.2.1 ![q.1, q.2] (hVmSub (hV' hq)) t ht, hq⟩
  -- Local agreement of global `M, MInv` with `(cell q).τ, (cell q).τInv` on `V' ∩ (cell q).Wq`.
  have hM_loc : ∀ (V' : Set H3ModQ), IsOpen V' → V' ⊆ V_mod → ∀ (q : V_mod),
      let U := V' ∩ (cell q).Wq
      (∀ d v, opModIsAnalytic d (h1SymbolCone V') v → opModEqOn (h1SymbolCone U) (M v) ((cell q).τ v)) ∧
      (∀ d w, opModIsAnalytic d (h1SymbolCone V') w → opModEqOn (h1SymbolCone U) (MInv w) ((cell q).τInv w)) := by
    intro V' hV'o hV'Sub q
    have hAgrPt : ∀ {pt : (ℂ × ℂ) × ℂ} (hptV' : (![pt.1.1, pt.1.2] : H3ModQ) ∈ V') (hptWq : (![pt.1.1, pt.1.2] : H3ModQ) ∈ (cell q).Wq) (ht : pt.2 ≠ 0),
        let p : V_mod := ⟨![pt.1.1, pt.1.2], hV'Sub hptV'⟩
        (∀ d v, opModIsAnalytic d (h1SymbolCone V') v → ∀ k, M v k pt.1 pt.2 = (cell q).τ v k pt.1 pt.2) ∧
        (∀ d w, opModIsAnalytic d (h1SymbolCone V') w → ∀ k, MInv w k pt.1 pt.2 = (cell q).τInv w k pt.1 pt.2) := by
      intro pt hptV' hptWq ht
      let p : V_mod := ⟨![pt.1.1, pt.1.2], hV'Sub hptV'⟩
      have hU := hV'o.inter ((cell q).hWqo.inter (cell p).hWqo)
      have hAgr := s33b1b_cells_agree hB2a hPhiStAn hPhiInvStAn hPhiStRight hPhiStHom hPhiInvStHom hStSheaf (cell q) (cell p) hU Set.inter_subset_right
      exact ⟨fun d v hv k => by dsimp only [M]; split_ifs with h; exact hAgr.1 d v (s33b1b_opMod_mono hv Set.inter_subset_left hU) k pt ⟨⟨hptV', ⟨hptWq, (cell p).hqWq⟩⟩, ht⟩; exact absurd (hV'Sub hptV') h,
        fun d w hw k => by dsimp only [MInv]; split_ifs with h; exact hAgr.2 d w (s33b1b_opMod_mono hw Set.inter_subset_left hU) k pt ⟨⟨hptV', ⟨hptWq, (cell p).hqWq⟩⟩, ht⟩; exact absurd (hV'Sub hptV') h⟩
    exact ⟨fun d v hv k pt ⟨⟨h1, h2⟩, ht⟩ => (hAgrPt h1 h2 ht).1 d v hv k,
      fun d w hw k pt ⟨⟨h1, h2⟩, ht⟩ => (hAgrPt h1 h2 ht).2 d w hw k⟩
  -- Global analyticity, linearity, and two-sided inverses for `(M, MInv)` on every open `V' ⊆ V_mod`.
  have hM_props : ∀ (V' : Set H3ModQ), IsOpen V' → V' ⊆ V_mod →
      (∀ d m1 m2, opModIsAnalytic d (h1SymbolCone V') m1 → opModIsAnalytic d (h1SymbolCone V') m2 → opModEqOn (h1SymbolCone V') m1 m2 →
        opModEqOn (h1SymbolCone V') (M m1) (M m2) ∧ opModEqOn (h1SymbolCone V') (MInv m1) (MInv m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d (h1SymbolCone V') m1 → opModIsAnalytic d (h1SymbolCone V') m2 →
        opModEqOn (h1SymbolCone V') (M (opModAdd m1 m2)) (opModAdd (M m1) (M m2)) ∧
        opModEqOn (h1SymbolCone V') (MInv (opModAdd m1 m2)) (opModAdd (MInv m1) (MInv m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d (h1SymbolCone V') v →
        opModEqOn (h1SymbolCone V') (M (opModSmul c v)) (opModSmul c (M v)) ∧
        opModEqOn (h1SymbolCone V') (MInv (opModSmul c v)) (opModSmul c (MInv v))) ∧
      (∀ d v, opModIsAnalytic d (h1SymbolCone V') v → opModIsAnalytic d (h1SymbolCone V') (M v) ∧ opModIsAnalytic d (h1SymbolCone V') (MInv v)) ∧
      (∀ d v, opModIsAnalytic d (h1SymbolCone V') v → opModEqOn (h1SymbolCone V') (MInv (M v)) v ∧ opModEqOn (h1SymbolCone V') (M (MInv v)) v) := by
    intro V' hV'o hV'Sub
    have hAn : ∀ d v, opModIsAnalytic d (h1SymbolCone V') v → opModIsAnalytic d (h1SymbolCone V') (M v) ∧ opModIsAnalytic d (h1SymbolCone V') (MInv v) := fun d v hv =>
      ⟨s33b1b_opMod_local hV'o fun q hq => let qp : V_mod := ⟨q, hV'Sub hq⟩; let hUo := hV'o.inter (cell qp).hWqo
         ⟨V' ∩ (cell qp).Wq, (cell qp).τ v, hUo, ⟨hq, (cell qp).hqWq⟩, Set.inter_subset_left,
          ((cell qp).hLin _ hUo Set.inter_subset_right |>.2.2.2.1 d v (s33b1b_opMod_mono hv Set.inter_subset_left hUo)).1,
          (hM_loc V' hV'o hV'Sub qp).1 d v hv⟩,
       s33b1b_opMod_local hV'o fun q hq => let qp : V_mod := ⟨q, hV'Sub hq⟩; let hUo := hV'o.inter (cell qp).hWqo
         ⟨V' ∩ (cell qp).Wq, (cell qp).τInv v, hUo, ⟨hq, (cell qp).hqWq⟩, Set.inter_subset_left,
          ((cell qp).hLin _ hUo Set.inter_subset_right |>.2.2.2.1 d v (s33b1b_opMod_mono hv Set.inter_subset_left hUo)).2,
          (hM_loc V' hV'o hV'Sub qp).2 d v hv⟩⟩
    refine ⟨fun d m1 m2 h1 h2 hEq => ⟨fun k pt ⟨hq, ht⟩ => by
        let p : V_mod := ⟨![pt.1.1, pt.1.2], hV'Sub hq⟩; have hUo := hV'o.inter (cell p).hWqo; have hpU : pt ∈ h1SymbolCone (V' ∩ (cell p).Wq) := ⟨⟨hq, (cell p).hqWq⟩, ht⟩
        exact ((hM_loc V' hV'o hV'Sub p).1 d m1 h1 k pt hpU).trans ((((cell p).hLin _ hUo Set.inter_subset_right).1 d m1 m2 (s33b1b_opMod_mono h1 Set.inter_subset_left hUo) (s33b1b_opMod_mono h2 Set.inter_subset_left hUo) (fun a x hx => hEq a x ⟨hx.1.1, hx.2⟩)).1 k pt hpU |>.trans ((hM_loc V' hV'o hV'Sub p).1 d m2 h2 k pt hpU).symm),
      fun k pt ⟨hq, ht⟩ => by
        let p : V_mod := ⟨![pt.1.1, pt.1.2], hV'Sub hq⟩; have hUo := hV'o.inter (cell p).hWqo; have hpU : pt ∈ h1SymbolCone (V' ∩ (cell p).Wq) := ⟨⟨hq, (cell p).hqWq⟩, ht⟩
        exact ((hM_loc V' hV'o hV'Sub p).2 d m1 h1 k pt hpU).trans ((((cell p).hLin _ hUo Set.inter_subset_right).1 d m1 m2 (s33b1b_opMod_mono h1 Set.inter_subset_left hUo) (s33b1b_opMod_mono h2 Set.inter_subset_left hUo) (fun a x hx => hEq a x ⟨hx.1.1, hx.2⟩)).2 k pt hpU |>.trans ((hM_loc V' hV'o hV'Sub p).2 d m2 h2 k pt hpU).symm)⟩,
      fun d m1 m2 h1 h2 => ⟨fun k pt ⟨hq, ht⟩ => by
        let p : V_mod := ⟨![pt.1.1, pt.1.2], hV'Sub hq⟩; have hUo := hV'o.inter (cell p).hWqo; have hpU : pt ∈ h1SymbolCone (V' ∩ (cell p).Wq) := ⟨⟨hq, (cell p).hqWq⟩, ht⟩
        exact (((hM_loc V' hV'o hV'Sub p).1 d _ (s33b1b_opMod_add_an h1 h2) k pt hpU).trans ((((cell p).hLin _ hUo Set.inter_subset_right).2.1 d m1 m2 (s33b1b_opMod_mono h1 Set.inter_subset_left hUo) (s33b1b_opMod_mono h2 Set.inter_subset_left hUo)).1 k pt hpU)).trans (by simp only [opModAdd, (hM_loc V' hV'o hV'Sub p).1 d m1 h1 k pt hpU, (hM_loc V' hV'o hV'Sub p).1 d m2 h2 k pt hpU]),
      fun k pt ⟨hq, ht⟩ => by
        let p : V_mod := ⟨![pt.1.1, pt.1.2], hV'Sub hq⟩; have hUo := hV'o.inter (cell p).hWqo; have hpU : pt ∈ h1SymbolCone (V' ∩ (cell p).Wq) := ⟨⟨hq, (cell p).hqWq⟩, ht⟩
        exact (((hM_loc V' hV'o hV'Sub p).2 d _ (s33b1b_opMod_add_an h1 h2) k pt hpU).trans ((((cell p).hLin _ hUo Set.inter_subset_right).2.1 d m1 m2 (s33b1b_opMod_mono h1 Set.inter_subset_left hUo) (s33b1b_opMod_mono h2 Set.inter_subset_left hUo)).2 k pt hpU)).trans (by simp only [opModAdd, (hM_loc V' hV'o hV'Sub p).2 d m1 h1 k pt hpU, (hM_loc V' hV'o hV'Sub p).2 d m2 h2 k pt hpU])⟩,
      fun d c v hv => ⟨fun k pt ⟨hq, ht⟩ => by
        let p : V_mod := ⟨![pt.1.1, pt.1.2], hV'Sub hq⟩; have hUo := hV'o.inter (cell p).hWqo; have hpU : pt ∈ h1SymbolCone (V' ∩ (cell p).Wq) := ⟨⟨hq, (cell p).hqWq⟩, ht⟩
        exact (((hM_loc V' hV'o hV'Sub p).1 d _ (s33b1b_opMod_smul_an c hv) k pt hpU).trans ((((cell p).hLin _ hUo Set.inter_subset_right).2.2.1 d c v (s33b1b_opMod_mono hv Set.inter_subset_left hUo)).1 k pt hpU)).trans (by simp only [opModSmul, (hM_loc V' hV'o hV'Sub p).1 d v hv k pt hpU]),
      fun k pt ⟨hq, ht⟩ => by
        let p : V_mod := ⟨![pt.1.1, pt.1.2], hV'Sub hq⟩; have hUo := hV'o.inter (cell p).hWqo; have hpU : pt ∈ h1SymbolCone (V' ∩ (cell p).Wq) := ⟨⟨hq, (cell p).hqWq⟩, ht⟩
        exact (((hM_loc V' hV'o hV'Sub p).2 d _ (s33b1b_opMod_smul_an c hv) k pt hpU).trans ((((cell p).hLin _ hUo Set.inter_subset_right).2.2.1 d c v (s33b1b_opMod_mono hv Set.inter_subset_left hUo)).2 k pt hpU)).trans (by simp only [opModSmul, (hM_loc V' hV'o hV'Sub p).2 d v hv k pt hpU])⟩,
      hAn, fun d v hv => ⟨fun k pt ⟨hq, ht⟩ => by
        let p : V_mod := ⟨![pt.1.1, pt.1.2], hV'Sub hq⟩; have hUo := hV'o.inter (cell p).hWqo; have hpU : pt ∈ h1SymbolCone (V' ∩ (cell p).Wq) := ⟨⟨hq, (cell p).hqWq⟩, ht⟩
        exact (((hM_loc V' hV'o hV'Sub p).2 d (M v) (hAn d v hv).1 k pt hpU).trans ((((cell p).hLin _ hUo Set.inter_subset_right).1 d (M v) ((cell p).τ v) (s33b1b_opMod_mono (hAn d v hv).1 Set.inter_subset_left hUo) (((cell p).hLin _ hUo Set.inter_subset_right).2.2.2.1 d v (s33b1b_opMod_mono hv Set.inter_subset_left hUo)).1 ((hM_loc V' hV'o hV'Sub p).1 d v hv)).2 k pt hpU)).trans ((((cell p).hLin _ hUo Set.inter_subset_right).2.2.2.2 d v (s33b1b_opMod_mono hv Set.inter_subset_left hUo)).1 k pt hpU),
      fun k pt ⟨hq, ht⟩ => by
        let p : V_mod := ⟨![pt.1.1, pt.1.2], hV'Sub hq⟩; have hUo := hV'o.inter (cell p).hWqo; have hpU : pt ∈ h1SymbolCone (V' ∩ (cell p).Wq) := ⟨⟨hq, (cell p).hqWq⟩, ht⟩
        exact (((hM_loc V' hV'o hV'Sub p).1 d (MInv v) (hAn d v hv).2 k pt hpU).trans ((((cell p).hLin _ hUo Set.inter_subset_right).1 d (MInv v) ((cell p).τInv v) (s33b1b_opMod_mono (hAn d v hv).2 Set.inter_subset_left hUo) (((cell p).hLin _ hUo Set.inter_subset_right).2.2.2.1 d v (s33b1b_opMod_mono hv Set.inter_subset_left hUo)).2 ((hM_loc V' hV'o hV'Sub p).2 d v hv)).1 k pt hpU)).trans ((((cell p).hLin _ hUo Set.inter_subset_right).2.2.2.2 d v (s33b1b_opMod_mono hv Set.inter_subset_left hUo)).2 k pt hpU)⟩⟩
  -- Exact order-0 principal-symbol invariance of `M`: `opModPrincipal 0 (M u) = opModPrincipal 0 u`!
  have hM_princ0 : ∀ (V' : Set H3ModQ), IsOpen V' → V' ⊆ V_mod →
      ∀ u : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') u →
        ∀ pt ∈ h1SymbolCone V', opModPrincipal 0 (M u) pt.1 pt.2 = opModPrincipal 0 u pt.1 pt.2 := by
    intro V' hV'o hV'Sub u hu pt ⟨hqV', ht⟩
    let w : H3ModQ := ![pt.1.1, pt.1.2]
    let p : V_mod := ⟨w, hV'Sub hqV'⟩
    let C := cell p
    let U := V' ∩ C.Wq
    have hUo : IsOpen U := hV'o.inter C.hWqo
    have hwU : w ∈ U := ⟨hqV', C.hqWq⟩
    obtain ⟨lam, hlam, hAx⟩ := C.hAxis w C.hqWq
    have hMem : C.phiInv_c (phi_st (![0, w 0, w 1], ![1, 0, 0])) ∈ h3Tube U C.rZq C.rThq := by
      rw [(hAx 1 one_ne_zero).1, mul_one]; exact s33b1b_tube_axis_mem hwU C.hrZq C.hrThq hlam
    have hCont : ContinuousAt (fun z => C.phiInv_c (phi_st z)) (![0, w 0, w 1], ![1, 0, 0]) :=
      (C.hPhiInvCAn _ (C.hPhiStMaps (s33b1b_tube_axis_mem C.hqWq C.hrZq C.hrThq one_ne_zero))).continuousAt.comp
        (hPhiStAn _ (s33b1b_tube_axis_mem p.2 hrZ hrTh one_ne_zero)).continuousAt
    obtain ⟨δ, hδ, hBSub, hδZ, hδTh, hMap⟩ := s33b1b_shrink_tube_mapsTo (s33b1b_tube_open hUo)
      (s33b1b_tube_conic U C.rZq C.rThq) hUo hwU C.hrZq C.hrThq hCont
      (fun z hz c hc => by
        have h1 : z ∈ h3Tube C.Wq C.rZq C.rThq := s33b1b_tube_mono Set.inter_subset_right (le_refl _) (le_refl _) hz
        rw [hPhiStHom z (s33b1b_tube_mono C.hWqSub C.hrZq_le C.hrThq_le h1) c hc, C.hPhiInvCHom _ (C.hPhiStMaps h1) c hc])
      hMem
    let B := Metric.ball w δ
    let f : H3ModQ → ℂ := fun q => u 0 (q 0, q 1) 1
    have hfAn : AnalyticOnNhd ℂ f U := by
      have h0 := (hu.2.2.2.2.1 0).1
      intro q hq
      have hqDom : (q, (1 : ℂ)) ∈ opModToH3Set (h1SymbolCone V') := by
        rw [s33b1b_symbolCone_toH3]; exact ⟨hq.1, one_ne_zero⟩
      have hc := (h0 (q, (1 : ℂ)) hqDom).comp (f := fun z : H3ModQ => (z, (1 : ℂ)))
        (analyticAt_id.prod analyticAt_const)
      have hEq : (h3ModPiece (opModToH3Form 0 u) 0 ∘ fun z : H3ModQ => (z, (1 : ℂ))) = f := by
        ext z; simp [f, h3ModPiece, opModToH3Form]
      rwa [hEq] at hc
    let Pf : F1ZSym := f1OfDrop 0 (f1DropQ0 fun z => f (h3BaseQ z))
    have hPfAn : f1ZIsAnalytic 0 (h3Tube U C.rZq C.rThq) Pf := s33b1b_constFunc_sym_an hUo hfAn
    let u' : OpModSec := h4GermStdModAct Pf opModGen0
    have hAlgU := hB2a.2.2.1 (h3Tube U C.rZq C.rThq) (h1SymbolCone U)
      (s33b1b_tube_open hUo) (s33b1b_tube_conic U C.rZq C.rThq)
      (s33b1b_symbolCone_open hUo) (s33b1b_symbolCone_conic U)
      (fun z hz => s33b1b_tube_axis_mem hz.1 C.hrZq C.hrThq hz.2)
    have hAlgB := hB2a.2.2.1 (h3Tube B δ δ) (h1SymbolCone B)
      (s33b1b_tube_open Metric.isOpen_ball) (s33b1b_tube_conic B δ δ)
      (s33b1b_symbolCone_open Metric.isOpen_ball) (s33b1b_symbolCone_conic B)
      (fun z hz => s33b1b_tube_axis_mem hz.1 hδ hδ hz.2)
    have hu'An : opModIsAnalytic 0 (h1SymbolCone U) u' := hAlgU.2.1 0 0 Pf opModGen0 hPfAn (s33b1b_opModGen0_an hUo)
    have huU : opModIsAnalytic 0 (h1SymbolCone U) u := s33b1b_opMod_mono hu Set.inter_subset_left hUo
    have huPrinc : ∀ z ∈ h1SymbolCone U, u 0 z.1 z.2 = f ![z.1.1, z.1.2] := fun z ⟨hzU, hzt⟩ => by
      have hHom := (hu.2.2.2.2.1 0).2 (![z.1.1, z.1.2], 1) (by rw [s33b1b_symbolCone_toH3]; exact ⟨hzU.1, one_ne_zero⟩) z.2 hzt
      simpa [f, h3ModPiece, opModToH3Form] using hHom
    let rem := opModAdd u (opModSmul (-1) u')
    have hRemNeg1 : opModIsAnalytic (-1) (h1SymbolCone U) rem :=
      s33b1b_opMod_neg1_of_vanish (s33b1b_opMod_add_smul_an huU hu'An) fun z hz => by
        change u 0 z.1 z.2 + (-1) * opModPrincipal 0 (h4GermStdModAct Pf opModGen0) z.1 z.2 = 0
        rw [hAlgU.2.2.2.2.2.2.2.2 Pf opModGen0 hPfAn (s33b1b_opModGen0_an hUo) z hz, huPrinc z hz]
        have hPf0 : f1Principal 0 Pf (![0, z.1.1, z.1.2], ![z.2, 0, 0]) = f ![z.1.1, z.1.2] := by
          simp [Pf, f1Principal, f1OfDrop, f1DropQ0, h3BaseQ]
        have hG0 : opModPrincipal 0 opModGen0 z.1 z.2 = 1 := rfl
        rw [hPf0, hG0]; ring
    have hSemi := C.hSemi U B C.rZq C.rThq δ δ hUo Set.inter_subset_right Metric.isOpen_ball
      (hBSub.trans Set.inter_subset_right) C.hrZq (le_refl _) C.hrThq (le_refl _) hδ hδZ hδ hδTh hBSub hMap
    have hptB : pt ∈ h1SymbolCone B := ⟨Metric.mem_ball_self hδ, ht⟩
    have hRemZero : C.τ rem 0 pt.1 pt.2 = 0 := (hSemi.2.2.2.1 (-1) rem hRemNeg1).1 0 (by omega) pt hptB
    have hLinRem : C.τ rem 0 pt.1 pt.2 = C.τ u 0 pt.1 pt.2 + (-1) * C.τ u' 0 pt.1 pt.2 :=
      (hSemi.2.1 0 u (opModSmul (-1) u') huU (s33b1b_opMod_smul_an (-1) hu'An) 0 pt hptB).trans
        (by simp only [opModAdd, opModSmul, hSemi.2.2.1 0 (-1) u' hu'An 0 pt hptB])
    have hPsiPfAn : f1ZIsAnalytic 0 (h3Tube B δ δ) (straight (C.stInv_c Pf)) :=
      ((C.hPsiSheaf (h3Tube U C.rZq C.rThq) (h3Tube B δ δ) (s33b1b_tube_open hUo) (s33b1b_tube_conic U C.rZq C.rThq)
        (s33b1b_tube_mono Set.inter_subset_right (le_refl _) (le_refl _))
        (s33b1b_tube_open Metric.isOpen_ball) (s33b1b_tube_conic B δ δ)
        (s33b1b_tube_mono (hBSub.trans Set.inter_subset_right) hδZ hδTh) hMap).2.2.2.2.1 0 Pf hPfAn).1
    have hPsiPf0 : f1Principal 0 (straight (C.stInv_c Pf)) (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) = f w := by
      have hLoc := C.hPsiSheaf (h3Tube U C.rZq C.rThq) (h3Tube B δ δ) (s33b1b_tube_open hUo)
        (s33b1b_tube_conic U C.rZq C.rThq) (s33b1b_tube_mono Set.inter_subset_right (le_refl _) (le_refl _))
        (s33b1b_tube_open Metric.isOpen_ball) (s33b1b_tube_conic B δ δ)
        (s33b1b_tube_mono (hBSub.trans Set.inter_subset_right) hδZ hδTh) hMap
      have hPr := (hLoc.2.2.2.2.1 0 Pf hPfAn).2 (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0])
        (s33b1b_tube_axis_mem (Metric.mem_ball_self hδ) hδ hδ ht)
      rw [hPr]; change f1Principal 0 Pf (C.phiInv_c (phi_st (![0, w 0, w 1], ![pt.2, 0, 0]))) = f w
      rw [(hAx pt.2 ht).1]; simp [Pf, f1Principal, f1OfDrop, f1DropQ0, h3BaseQ, w]
    have hTauU' : C.τ u' 0 pt.1 pt.2 = f w := by
      have h1 := hSemi.2.2.2.2 0 0 Pf opModGen0 hPfAn (s33b1b_opModGen0_an hUo) 0 pt hptB
      have h2 := hAlgB.2.2.2.2.2.2.2.2 _ _ hPsiPfAn (hSemi.2.2.2.1 0 opModGen0 (s33b1b_opModGen0_an hUo)) pt hptB
      have h3 : opModPrincipal 0 (C.τ opModGen0) pt.1 pt.2 = 1 := C.hPrinc1 pt ⟨C.hqWq, ht⟩
      have h1' : opModPrincipal 0 (C.τ u') pt.1 pt.2 =
          opModPrincipal 0 (h4GermStdModAct (straight (C.stInv_c Pf)) (C.τ opModGen0)) pt.1 pt.2 := h1
      change opModPrincipal 0 (C.τ u') pt.1 pt.2 = f w
      rw [h1', h2, hPsiPf0, h3, mul_one]
    have hMu : M u 0 pt.1 pt.2 = C.τ u 0 pt.1 pt.2 := (hM_loc V' hV'o hV'Sub p).1 0 u hu 0 pt ⟨hwU, ht⟩
    change M u 0 pt.1 pt.2 = u 0 pt.1 pt.2
    rw [hMu, huPrinc pt ⟨hwU, ht⟩]
    rw [hLinRem, hTauU'] at hRemZero
    linear_combination hRemZero
  -- Define `iso := M ∘ iso_c`, `isoInv := isoInv_c ∘ MInv`!
  let iso : OpModSec → OpModSec := fun v => M (iso_c v)
  let isoInv : OpModSec → OpModSec := fun w => isoInv_c (MInv w)
  have hBaseMods := hBase.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨iso, isoInv, ⟨hVmo, hVmp, hq0, hrZ, hrTh, fun q hq t ht => hBase.2.2.2.2.2.1 q (hVmSub hq) t ht,
    hPhiStAn, fun _ h => hUstSub (hPhiStMaps h), hPhiStHom, hPhiStSymp, hPhiStLam, hStSheaf, ?_⟩, ?_, ?_⟩
  · intro V' hV'o hV'Sub
    rw [hModDom_eq V' hV'Sub]
    have hBM := hBaseMods V' hV'o (hV'Sub.trans hVmSub)
    have hEqC : {pt ∈ O.modDom x i | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'} = h1SymbolCone V' := hModDom_eq V' hV'Sub
    rw [hEqC] at hBM
    have hMp := hM_props V' hV'o hV'Sub
    refine ⟨fun d m1 m2 h1 h2 hEq => ⟨(hMp.1 d _ _ (hBM.2.2.2.1 d m1 h1).1 (hBM.2.2.2.1 d m2 h2).1 (hBM.1 d m1 m2 h1 h2 hEq).1).1,
        (hBM.1 d _ _ (hMp.2.2.2.1 d m1 h1).2 (hMp.2.2.2.1 d m2 h2).2 (hMp.1 d m1 m2 h1 h2 hEq).2).2⟩,
      fun d m1 m2 h1 h2 => ⟨fun k pt hpt =>
          ((hMp.1 d _ _ (hBM.2.2.2.1 d _ (s33b1b_opMod_add_an h1 h2)).1
            (s33b1b_opMod_add_an (hBM.2.2.2.1 d m1 h1).1 (hBM.2.2.2.1 d m2 h2).1)
            (hBM.2.1 d m1 m2 h1 h2).1).1 k pt hpt).trans
          ((hMp.2.1 d _ _ (hBM.2.2.2.1 d m1 h1).1 (hBM.2.2.2.1 d m2 h2).1).1 k pt hpt),
        fun k pt hpt =>
          ((hBM.1 d _ _ (hMp.2.2.2.1 d _ (s33b1b_opMod_add_an h1 h2)).2
            (s33b1b_opMod_add_an (hMp.2.2.2.1 d m1 h1).2 (hMp.2.2.2.1 d m2 h2).2)
            (hMp.2.1 d m1 m2 h1 h2).2).2 k pt hpt).trans
          ((hBM.2.1 d _ _ (hMp.2.2.2.1 d m1 h1).2 (hMp.2.2.2.1 d m2 h2).2).2 k pt hpt)⟩,
      fun d c v hv => ⟨fun k pt hpt =>
          ((hMp.1 d _ _ (hBM.2.2.2.1 d _ (s33b1b_opMod_smul_an c hv)).1
            (s33b1b_opMod_smul_an c (hBM.2.2.2.1 d v hv).1) (hBM.2.2.1 d c v hv).1).1 k pt hpt).trans
          ((hMp.2.2.1 d c _ (hBM.2.2.2.1 d v hv).1).1 k pt hpt),
        fun k pt hpt =>
          ((hBM.1 d _ _ (hMp.2.2.2.1 d _ (s33b1b_opMod_smul_an c hv)).2
            (s33b1b_opMod_smul_an c (hMp.2.2.2.1 d v hv).2) (hMp.2.2.1 d c v hv).2).2 k pt hpt).trans
          ((hBM.2.2.1 d c _ (hMp.2.2.2.1 d v hv).2).2 k pt hpt)⟩,
      fun d v hv => ⟨(hMp.2.2.2.1 d _ (hBM.2.2.2.1 d v hv).1).1, (hBM.2.2.2.1 d _ (hMp.2.2.2.1 d v hv).2).2⟩,
      fun d v hv => ⟨fun k pt hpt =>
          ((hBM.1 d _ _ (hMp.2.2.2.1 d _ (hMp.2.2.2.1 d _ (hBM.2.2.2.1 d v hv).1).1).2
            (hBM.2.2.2.1 d v hv).1 (hMp.2.2.2.2 d _ (hBM.2.2.2.1 d v hv).1).1).2 k pt hpt).trans
          ((hBM.2.2.2.2.1 d v hv).1 k pt hpt),
        fun k pt hpt =>
          ((hMp.1 d _ _ (hBM.2.2.2.1 d _ (hBM.2.2.2.1 d _ (hMp.2.2.2.1 d v hv).2).2).1
            (hMp.2.2.2.1 d v hv).2 (hBM.2.2.2.2.1 d _ (hMp.2.2.2.1 d v hv).2).2).1 k pt hpt).trans
          ((hMp.2.2.2.2 d v hv).2 k pt hpt)⟩,
      fun U' rZ' rTh' hrZ' hrZ'le hrTh' hrTh'le hU'o hU'c hU'Sub hPhiStU' m d P v hP hv k pt ⟨hqV', ht⟩ => ?_⟩
    -- Prove `iso (O.modAct x i P v) = opStdModAct m d (straight P) (iso v)` at `pt`!
    let w : H3ModQ := ![pt.1.1, pt.1.2]
    let p : V_mod := ⟨w, hV'Sub hqV'⟩
    let C := cell p
    let U := V' ∩ C.Wq
    have hUo : IsOpen U := hV'o.inter C.hWqo
    have hwU : w ∈ U := ⟨hqV', C.hqWq⟩
    obtain ⟨lam, hlam, hAx⟩ := C.hAxis w C.hqWq
    -- Shrink `B1 ⊆ U` with `r1 ≤ min C.rZq rZ'` so `phi_c(h3Tube B1 r1 r1) ⊆ U' ∩ C.Uq`.
    have hPhiC_mem : phi_c (![0, w 0, w 1], ![1, 0, 0]) ∈ U' ∩ C.Uq := by
      have hstMem : phi_st (![0, w 0, w 1], ![1, 0, 0]) ∈ U' :=
        hPhiStU' (s33b1b_tube_axis_mem hqV' hrZ' hrTh' one_ne_zero)
      have h1 : phi_c (![0, w 0, w 1], ![1, 0, 0]) =
          ((phi_st (![0, w 0, w 1], ![1, 0, 0])).1, lam⁻¹ • (phi_st (![0, w 0, w 1], ![1, 0, 0])).2) := by
        have hEq := (hAx 1 one_ne_zero).2; rw [mul_one] at hEq
        have h2 := congr_arg phi_st hEq
        rw [hPhiStRight _ (C.hPhiCMapsUst (s33b1b_tube_axis_mem C.hqWq C.hrZq C.hrThq one_ne_zero))] at h2
        have hSc : ((![0, w 0, w 1], ![lam⁻¹, 0, 0]) : F1PhasePt) =
            ((![0, w 0, w 1], ![1, 0, 0]).1, lam⁻¹ • (![0, w 0, w 1], ![1, 0, 0]).2) :=
          Prod.ext rfl (by ext j; fin_cases j <;> simp [Pi.smul_apply, smul_eq_mul])
        rw [hSc, hPhiStHom _ (s33b1b_tube_axis_mem p.2 hrZ hrTh one_ne_zero) lam⁻¹ (inv_ne_zero hlam)] at h2
        exact h2
      exact ⟨by rw [h1]; exact hU'c _ hstMem _ (inv_ne_zero hlam),
        C.hPhiCMaps (s33b1b_tube_axis_mem C.hqWq C.hrZq C.hrThq one_ne_zero)⟩
    obtain ⟨r1, hr1, hB1Sub, hr1Z, hr1Th, hPhiC_B1⟩ := s33b1b_shrink_tube_mapsTo (hU'o.inter C.hUqo)
      (fun z hz c hc => ⟨hU'c z hz.1 c hc, C.hUqc z hz.2 c hc⟩) hUo hwU
      (lt_min C.hrZq hrZ') (lt_min C.hrThq hrTh')
      (C.hPhiCAn _ (s33b1b_tube_axis_mem C.hqWq C.hrZq C.hrThq one_ne_zero)).continuousAt
      (fun z hz c hc => C.hPhiCHom z (s33b1b_tube_mono Set.inter_subset_right (min_le_left _ _) (min_le_left _ _) hz) c hc)
      hPhiC_mem
    let B1 := Metric.ball w r1
    have hMem2 : C.phiInv_c (phi_st (![0, w 0, w 1], ![1, 0, 0])) ∈ h3Tube B1 r1 r1 := by
      rw [(hAx 1 one_ne_zero).1, mul_one]; exact s33b1b_tube_axis_mem (Metric.mem_ball_self hr1) hr1 hr1 hlam
    have hCont2 : ContinuousAt (fun z => C.phiInv_c (phi_st z)) (![0, w 0, w 1], ![1, 0, 0]) :=
      (C.hPhiInvCAn _ (C.hPhiStMaps (s33b1b_tube_axis_mem C.hqWq C.hrZq C.hrThq one_ne_zero))).continuousAt.comp
        (hPhiStAn _ (s33b1b_tube_axis_mem p.2 hrZ hrTh one_ne_zero)).continuousAt
    obtain ⟨r2, hr2, hB2Sub, hr2Z, hr2Th, hMap2⟩ := s33b1b_shrink_tube_mapsTo
      (s33b1b_tube_open Metric.isOpen_ball) (s33b1b_tube_conic B1 r1 r1) Metric.isOpen_ball
      (Metric.mem_ball_self hr1) hr1 hr1 hCont2
      (fun z hz c hc => by
        have h1 : z ∈ h3Tube C.Wq C.rZq C.rThq :=
          s33b1b_tube_mono (hB1Sub.trans Set.inter_subset_right) (hr1Z.trans (min_le_left _ _)) (hr1Th.trans (min_le_left _ _)) hz
        rw [hPhiStHom z (s33b1b_tube_mono C.hWqSub C.hrZq_le C.hrThq_le h1) c hc, C.hPhiInvCHom _ (C.hPhiStMaps h1) c hc])
      hMem2
    let B2 := Metric.ball w r2
    have hB1V' : B1 ⊆ V' := hB1Sub.trans Set.inter_subset_left
    have hB1Wq : B1 ⊆ C.Wq := hB1Sub.trans Set.inter_subset_right
    have hB2V' : B2 ⊆ V' := hB2Sub.trans hB1V'
    have hB2Wq : B2 ⊆ C.Wq := hB2Sub.trans hB1Wq
    have hB1Base := hBaseMods B1 Metric.isOpen_ball (hB1V'.trans (hV'Sub.trans hVmSub))
    rw [hModDom_eq B1 (hB1V'.trans hV'Sub)] at hB1Base
    have hP_U' : f1ZIsAnalytic m (U' ∩ C.Uq) P :=
      s33b1b_sym_mono hP Set.inter_subset_left (hU'o.inter C.hUqo) (fun z hz c hc => ⟨hU'c z hz.1 c hc, C.hUqc z hz.2 c hc⟩)
    have hvB1 : opModIsAnalytic d (h1SymbolCone B1) v := s33b1b_opMod_mono hv hB1V' Metric.isOpen_ball
    have hIsoC_act : opModEqOn (h1SymbolCone B1) (iso_c (O.modAct x i P v))
        (opStdModAct m d (st_c P) (iso_c v)) :=
      hB1Base.2.2.2.2.2 (U' ∩ C.Uq) r1 r1 hr1 (hr1Z.trans ((min_le_left _ _).trans C.hrZq_c))
        hr1 (hr1Th.trans ((min_le_left _ _).trans C.hrThq_c))
        (hU'o.inter C.hUqo) (fun z hz c hc => ⟨hU'c z hz.1 c hc, C.hUqc z hz.2 c hc⟩)
        (Set.inter_subset_left.trans hU'Sub) hPhiC_B1 m d P v hP_U' hvB1
    have hStcP_an : f1ZIsAnalytic m (h3Tube B1 r1 r1) (st_c P) :=
      ((hBase.2.2.2.2.2.2.2.2.2.2.2.1 (U' ∩ C.Uq) (h3Tube B1 r1 r1) (hU'o.inter C.hUqo)
        (fun z hz c hc => ⟨hU'c z hz.1 c hc, C.hUqc z hz.2 c hc⟩) (Set.inter_subset_left.trans hU'Sub)
        (s33b1b_tube_open Metric.isOpen_ball) (s33b1b_tube_conic B1 r1 r1)
        (s33b1b_tube_mono (hB1V'.trans (hV'Sub.trans hVmSub)) (hr1Z.trans ((min_le_left _ _).trans C.hrZq_c))
          (hr1Th.trans ((min_le_left _ _).trans C.hrThq_c))) hPhiC_B1).2.2.2.2.1 m P hP_U').1
    have hGermB1 : opModEqOn (h1SymbolCone B1) (h4GermStdModAct (st_c P) (iso_c v))
        (opStdModAct m d (st_c P) (iso_c v)) :=
      hB2a.1.2.2 B1 r1 r1 (h1SymbolCone B1) m d (st_c P) (iso_c v) Metric.isOpen_ball hr1 hr1
        (s33b1b_symbolCone_open Metric.isOpen_ball) (fun z hz => ⟨hz.2, hz.1⟩) hStcP_an (hB1Base.2.2.2.1 d v hvB1).1
    have hSemi := C.hSemi B1 B2 r1 r1 r2 r2 Metric.isOpen_ball hB1Wq Metric.isOpen_ball hB2Wq
      hr1 (hr1Z.trans (min_le_left _ _)) hr1 (hr1Th.trans (min_le_left _ _))
      hr2 (hr2Z.trans (hr1Z.trans (min_le_left _ _))) hr2 (hr2Th.trans (hr1Th.trans (min_le_left _ _))) hB2Sub hMap2
    have hAlgB1 := hB2a.2.2.1 (h3Tube B1 r1 r1) (h1SymbolCone B1)
      (s33b1b_tube_open Metric.isOpen_ball) (s33b1b_tube_conic B1 r1 r1)
      (s33b1b_symbolCone_open Metric.isOpen_ball) (s33b1b_symbolCone_conic B1)
      (fun z hz => s33b1b_tube_axis_mem hz.1 hr1 hr1 hz.2)
    have hAlgB2 := hB2a.2.2.1 (h3Tube B2 r2 r2) (h1SymbolCone B2)
      (s33b1b_tube_open Metric.isOpen_ball) (s33b1b_tube_conic B2 r2 r2)
      (s33b1b_symbolCone_open Metric.isOpen_ball) (s33b1b_symbolCone_conic B2)
      (fun z hz => s33b1b_tube_axis_mem hz.1 hr2 hr2 hz.2)
    -- `straight (C.stInv_c (st_c P)) = straight P` on `h3Tube B2 r2 r2`!
    have hB2_V' : h3Tube B2 r2 r2 ⊆ h3Tube V' rZ' rTh' :=
      s33b1b_tube_mono hB2V' (hr2Z.trans (hr1Z.trans (min_le_right _ _))) (hr2Th.trans (hr1Th.trans (min_le_right _ _)))
    have hB2_C : h3Tube B2 r2 r2 ⊆ h3Tube C.Wq C.rZq C.rThq :=
      s33b1b_tube_mono hB2Wq (hr2Z.trans (hr1Z.trans (min_le_left _ _))) (hr2Th.trans (hr1Th.trans (min_le_left _ _)))
    have hStInvP_eq : f1ZEqOn (U' ∩ C.Uq) (C.stInv_c (st_c P)) P :=
      C.hStCLeft (U' ∩ C.Uq) (hU'o.inter C.hUqo) (fun z hz c hc => ⟨hU'c z hz.1 c hc, C.hUqc z hz.2 c hc⟩)
        Set.inter_subset_right m P hP_U'
    have hSt_eq : f1ZEqOn (h3Tube B2 r2 r2) (straight (C.stInv_c (st_c P))) (straight P) :=
      (hStSheaf (U' ∩ C.Uq) (h3Tube B2 r2 r2) (hU'o.inter C.hUqo)
        (fun z hz c hc => ⟨hU'c z hz.1 c hc, C.hUqc z hz.2 c hc⟩) (Set.inter_subset_left.trans hU'Sub)
        (s33b1b_tube_open Metric.isOpen_ball) (s33b1b_tube_conic B2 r2 r2)
        (hB2_C.trans (s33b1b_tube_mono C.hWqSub C.hrZq_le C.hrThq_le))
        (fun z hz => ⟨hPhiStU' (hB2_V' hz), C.hPhiStMaps (hB2_C hz)⟩)).1 _ _ hStInvP_eq
    have hStP_an : f1ZIsAnalytic m (h3Tube B2 r2 r2) (straight P) :=
      ((hStSheaf U' (h3Tube B2 r2 r2) hU'o hU'c hU'Sub (s33b1b_tube_open Metric.isOpen_ball)
        (s33b1b_tube_conic B2 r2 r2) (hB2_C.trans (s33b1b_tube_mono C.hWqSub C.hrZq_le C.hrThq_le))
        (fun z hz => hPhiStU' (hB2_V' hz))).2.2.2.2.1 m P hP).1
    have hptB2 : pt ∈ h1SymbolCone B2 := ⟨Metric.mem_ball_self hr2, ht⟩
    have hActAn : opModIsAnalytic (m + d) (h1SymbolCone B1) (iso_c (O.modAct x i P v)) := by
      -- Since `iso_c (O.modAct x i P v) = h4GermStdModAct (st_c P) (iso_c v)` on `h1SymbolCone B1`!
      exact s33b1b_opMod_local Metric.isOpen_ball fun q hq => ⟨B1, h4GermStdModAct (st_c P) (iso_c v),
        Metric.isOpen_ball, hq, Subset.rfl, hAlgB1.2.1 m d _ _ hStcP_an (hB1Base.2.2.2.1 d v hvB1).1,
        fun a z hz => (hIsoC_act a z hz).trans (hGermB1 a z hz).symm⟩
    have hE1 : iso (O.modAct x i P v) k pt.1 pt.2 = C.τ (iso_c (O.modAct x i P v)) k pt.1 pt.2 :=
      (hM_loc B1 Metric.isOpen_ball (hB1V'.trans hV'Sub) p).1 (m + d) _ hActAn k pt ⟨⟨Metric.mem_ball_self hr1, C.hqWq⟩, ht⟩
    have hE2 : C.τ (iso_c (O.modAct x i P v)) k pt.1 pt.2 = C.τ (h4GermStdModAct (st_c P) (iso_c v)) k pt.1 pt.2 :=
      hSemi.1 (m + d) _ _ hActAn (hAlgB1.2.1 m d _ _ hStcP_an (hB1Base.2.2.2.1 d v hvB1).1)
        (fun a z hz => (hIsoC_act a z hz).trans (hGermB1 a z hz).symm) k pt hptB2
    have hE3 : C.τ (h4GermStdModAct (st_c P) (iso_c v)) k pt.1 pt.2 =
        h4GermStdModAct (straight (C.stInv_c (st_c P))) (C.τ (iso_c v)) k pt.1 pt.2 :=
      hSemi.2.2.2.2 m d (st_c P) (iso_c v) hStcP_an (hB1Base.2.2.2.1 d v hvB1).1 k pt hptB2
    have hE4 : h4GermStdModAct (straight (C.stInv_c (st_c P))) (C.τ (iso_c v)) k pt.1 pt.2 =
        h4GermStdModAct (straight P) (iso v) k pt.1 pt.2 :=
      hAlgB2.1 m d _ _ _ _ (s33b1b_sym_congr_an hStP_an hSt_eq) hStP_an
        (hSemi.2.2.2.1 d _ (hB1Base.2.2.2.1 d v hvB1).1)
        (s33b1b_opMod_mono (hMp.2.2.2.1 d _ (hBM.2.2.2.1 d v hv).1).1 hB2V' Metric.isOpen_ball)
        hSt_eq (fun a z hz => ((hM_loc V' hV'o hV'Sub p).1 d _ (hBM.2.2.2.1 d v hv).1 a z ⟨⟨hB2V' hz.1, hB2Wq hz.1⟩, hz.2⟩).symm) k pt hptB2
    have hE5 : h4GermStdModAct (straight P) (iso v) k pt.1 pt.2 = opStdModAct m d (straight P) (iso v) k pt.1 pt.2 :=
      hB2a.1.2.2 B2 r2 r2 (h1SymbolCone B2) m d (straight P) (iso v) Metric.isOpen_ball hr2 hr2
        (s33b1b_symbolCone_open Metric.isOpen_ball) (fun z hz => ⟨hz.2, hz.1⟩) hStP_an
        (s33b1b_opMod_mono (hMp.2.2.2.1 d _ (hBM.2.2.2.1 d v hv).1).1 hB2V' Metric.isOpen_ball) k pt hptB2
    exact (((hE1.trans hE2).trans hE3).trans hE4).trans hE5
  · intro V' hV'o hV'Sub v hv pt hpt
    have hBM := hBaseMods V' hV'o (hV'Sub.trans hVmSub)
    rw [hModDom_eq V' hV'Sub] at hBM
    exact hM_princ0 V' hV'o hV'Sub (iso_c v) (hBM.2.2.2.1 0 v hv).1 pt hpt
  · intro V' hV'o hV'Sub w hw pt hpt
    have hBM := hBaseMods V' hV'o (hV'Sub.trans hVmSub)
    rw [hModDom_eq V' hV'Sub] at hBM
    have hMp := hM_props V' hV'o hV'Sub
    have hMiv := (hMp.2.2.2.1 0 w hw).2
    have h1 : iso_c (isoInv w) 0 pt.1 pt.2 = MInv w 0 pt.1 pt.2 := (hBM.2.2.2.2.1 0 (MInv w) hMiv).2 0 pt hpt
    have h2 : M (MInv w) 0 pt.1 pt.2 = w 0 pt.1 pt.2 := (hMp.2.2.2.2 0 w hw).2 0 pt hpt
    have h3 : M (MInv w) 0 pt.1 pt.2 = MInv w 0 pt.1 pt.2 := hM_princ0 V' hV'o hV'Sub (MInv w) hMiv pt hpt
    exact h1.trans (h3.symm.trans h2)

/-! ### Part D: Refinement transfer (Part 2) and main theorem -/

private lemma s33b1b_part2
    {ι κ : Type} [Fintype κ] {Lam : ℂ}
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hR : IsIndependentOperatorObjectV2 Lam R)
    (hRef : IsOpFiniteRefinementV2 O R ref)
    (a : κ) (q0 : ℂ × ℂ) (V : Set H3ModQ) (rZ rTh : ℝ)
    (phi_st : F1PhasePt → F1PhasePt) (straight : F1ZSym → F1ZSym)
    (iso isoInv : OpModSec → OpModSec)
    (hSt : H1ChosenStraighteningV1 O 0 (ref a) q0 V rZ rTh phi_st straight iso isoInv)
    (hPhiMaps : Set.MapsTo phi_st (h3Tube V rZ rTh) (R.UOp a))
    (hModDom : ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ R.modDom 0 a) :
    H1ChosenStraighteningV1 R 0 a q0 V rZ rTh phi_st straight iso isoInv := by
  have hRef0_Q := hRef.2.2.2.2.1.self_of_nhds
  have hRef0_M := hRef.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds
  have hAtlasO : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hModPatch : R.modPatch a = O.modPatch (ref a) := (hRef.1 a).1
  have hCoordEq : ∀ q : ℂ × ℂ, AtlasInChart R.OY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 q) a →
      atlasCoord R.phiY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 q) a =
        atlasCoord O.phiY (O.Q 0 (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 q) (ref a) := by
    intro q hIn
    have hSame := ((hRef0_Q (R.modPatch a).1 (R.modPatch a).2 q).2 a hIn).1
    have hBack := hAtlasO.2.2.2.2.2.1 (ref a) (O.Q 0 (R.modPatch a).1 (R.modPatch a).2 q).1
      (atlasCoord R.phiY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 q) a) hSame.1
    rw [hModPatch] at hSame hBack ⊢; exact (hSame.2 ▸ hBack).symm
  obtain ⟨W_R, hWR, _, hR_at, _⟩ := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR_std : OpIsLocallyStandardModuleAtV2 R 0 := hR_at 0 (mem_of_mem_nhds hWR)
  obtain ⟨W_O, hWO, _, hO_at, _⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hO_std : OpIsLocallyStandardModuleAtV2 O 0 := hO_at 0 (mem_of_mem_nhds hWO)
  refine ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hModDom,
    hSt.2.2.2.2.2.2.1, hPhiMaps, hSt.2.2.2.2.2.2.2.2.1, hSt.2.2.2.2.2.2.2.2.2.1, ?_,
    fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
      hSt.2.2.2.2.2.2.2.2.2.2.2.1 V1 V2 h1o h1c (h1s.trans (hRef.1 a).2.2) h2o h2c h2s hM, ?_⟩
  · intro q ⟨hqT, hqL⟩
    obtain ⟨t', ht', hEq⟩ := hSt.2.2.2.2.2.2.2.2.2.2.1 q ⟨hqT, hqL⟩
    have hIn : AtlasInChart R.OY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 (h3BaseQ q 0, h3BaseQ q 1)) a :=
      ((hR_std.2.1 a (h3BaseQ q 0, h3BaseQ q 1) 1).mp (hModDom (h3BaseQ q) hqT.2.1 1 one_ne_zero)).2
    exact ⟨t', ht', hEq.trans (by rw [hCoordEq _ hIn])⟩
  · intro V' hV'o hV'Sub
    have hEqR : {pt ∈ R.modDom 0 a | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'} = h1SymbolCone V' := by
      ext ⟨q, t⟩; constructor
      · rintro ⟨hmd, hq⟩; exact ⟨hq, ((hR_std.2.1 a q t).mp hmd).1⟩
      · rintro ⟨hq, ht⟩; exact ⟨hModDom ![q.1, q.2] (hV'Sub hq) t ht, hq⟩
    have hEqO : {pt ∈ O.modDom 0 (ref a) | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'} = h1SymbolCone V' := by
      ext ⟨q, t⟩; constructor
      · rintro ⟨hmd, hq⟩; exact ⟨hq, ((hO_std.2.1 (ref a) q t).mp hmd).1⟩
      · rintro ⟨hq, ht⟩; exact ⟨hSt.2.2.2.2.2.1 ![q.1, q.2] (hV'Sub hq) t ht, hq⟩
    have hOM := hSt.2.2.2.2.2.2.2.2.2.2.2.2 V' hV'o hV'Sub
    rw [hEqR]; rw [hEqO] at hOM
    refine ⟨hOM.1, hOM.2.1, hOM.2.2.1, hOM.2.2.2.1, hOM.2.2.2.2.1, ?_⟩
    intro U' rZ' rTh' hrZ' hrZ'le hrTh' hrTh'le hU'o hU'c hU'Sub hMap m d P v hP hv
    have hLift : OpModDomLiftsInto R 0 a U' (h1SymbolCone V') := by
      refine ⟨hU'o, hU'c, hU'Sub, s33b1b_symbolCone_open hV'o, s33b1b_symbolCone_conic V',
        fun pt ⟨hq, ht⟩ => hModDom ![pt.1.1, pt.1.2] (hV'Sub hq) pt.2 ht, fun pt ⟨hq, ht⟩ => ?_⟩
      have hIn : AtlasInChart R.OY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 pt.1) a :=
        ((hR_std.2.1 a pt.1 pt.2).mp (hModDom ![pt.1.1, pt.1.2] (hV'Sub hq) pt.2 ht)).2
      refine ⟨hIn, ?_⟩
      have hAx : (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) ∈ h3Tube V' rZ' rTh' := s33b1b_tube_axis_mem hq hrZ' hrTh' ht
      obtain ⟨t', ht', hPh⟩ := hSt.2.2.2.2.2.2.2.2.2.2.1 _
        ⟨s33b1b_tube_mono hV'Sub hrZ'le hrTh'le hAx, ⟨rfl, rfl, rfl, ht⟩⟩
      have hInU' : f1ContactToPhase (atlasCoord R.phiY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 pt.1) a) t' ∈ U' := by
        have h1 : phi_st (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) ∈ U' := hMap hAx
        have hBaseQ : (h3BaseQ (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) 0, h3BaseQ (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) 1) = pt.1 := rfl
        rw [hPh, hBaseQ, ← hCoordEq pt.1 hIn] at h1; exact h1
      have hSc := s33b1b_contactToPhase_smul (atlasCoord R.phiY (R.Q 0 (R.modPatch a).1 (R.modPatch a).2 pt.1) a) t' (pt.2 / t')
      rw [div_mul_cancel₀ _ ht'] at hSc; rw [hSc]; exact hU'c _ hInU' _ (div_ne_zero ht ht')
    have hActEq := hRef0_M.2.1 a U' (h1SymbolCone V') m d P v hLift hP hv
    have hActAnR := hR_std.2.2.2.2.2.1 a U' (h1SymbolCone V') m d P v hLift hP hv
    have hActAnO : opModIsAnalytic (m + d) (h1SymbolCone V') (O.modAct 0 (ref a) P v) := by
      have hLiftO : OpModDomLiftsInto O 0 (ref a) U' (h1SymbolCone V') := by
        refine ⟨hU'o, hU'c, hU'Sub.trans (hRef.1 a).2.2, s33b1b_symbolCone_open hV'o, s33b1b_symbolCone_conic V',
          fun pt ⟨hq, ht⟩ => hSt.2.2.2.2.2.1 ![pt.1.1, pt.1.2] (hV'Sub hq) pt.2 ht, fun pt hpt => ?_⟩
        have hInR := (hLift.2.2.2.2.2.2 pt hpt).1
        have hInO := ((hO_std.2.1 (ref a) pt.1 pt.2).mp (hSt.2.2.2.2.2.1 ![pt.1.1, pt.1.2] (hV'Sub hpt.1) pt.2 hpt.2)).2
        exact ⟨hInO, by rw [← hCoordEq pt.1 hInR]; exact (hLift.2.2.2.2.2.2 pt hpt).2⟩
      exact hO_std.2.2.2.2.2.1 (ref a) U' (h1SymbolCone V') m d P v hLiftO hP hv
    have hIsoEq := (hOM.1 (m + d) _ _ hActAnR hActAnO hActEq).1
    have hStAct := hOM.2.2.2.2.2 U' rZ' rTh' hrZ' hrZ'le hrTh' hrTh'le hU'o hU'c (hU'Sub.trans (hRef.1 a).2.2) hMap m d P v hP hv
    exact fun k pt hpt => (hIsoEq k pt hpt).trans (hStAct k pt hpt)

/-- Proof theorem for S3 Helper S3.3b1b. -/
theorem S_h_4c2d_lorentz_family_sky_straight_mod_v1_v1
    (hCell : T_h_4c2d_lorentz_family_sky_straight_cell_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4c2d_lorentz_family_sky_straight_mod_v1 :=
  ⟨fun O x i hUOp hStd _ _ _ _ _ _ _ _ hBase _ _ _ _ _ _ _ _ _
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 _ h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 =>
      s33b1b_part1 hCell hB2a O x i hUOp hStd hBase h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
        h14 h15 h16 h17 h18 h19 h20 h21 h22 h23,
   fun _ _ _ _ hO hR hRef a q0 V rZ rTh phi_st straight iso isoInv hSt hMap hMD =>
      s33b1b_part2 hO hR hRef a q0 V rZ rTh phi_st straight iso isoInv hSt hMap hMD⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
