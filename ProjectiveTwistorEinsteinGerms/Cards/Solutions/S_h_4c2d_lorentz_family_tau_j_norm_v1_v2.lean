module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_tau_j_norm_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_hom_standard_moving_uniform_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

/-!
# Proof of S3 Helper S3.3b2a2a (`S_h_4c2d_lorentz_family_tau_j_norm_v1_v1`)

Normalized standard-coordinate `τ_J p v := opModSmul (mark p / J p q₀_tgt) (A p v)`, universal
Gevrey regularity via `T_h_4c2b_hom_standard_moving_uniform_v1`, and universal exact matching
against any sheaf-locally `ψ_std`-semilinear map `B` via `T_h_4b2a_linear_and_sheaf_mod_v1` Clause (2)
on `V_img := χ p '' V2`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Part A: Basic Openness, Conicity, Scalar-Multiplication, and Local-Gluing Helpers -/

private lemma s33b2a2a_vec2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun i => by fin_cases i <;> rfl

private lemma s33b2a2a_h1SymbolCone_open {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) := by
  have h1 : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun i => by fin_cases i <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst]
  exact (hVo.preimage h1).inter (isOpen_ne (x := (0 : ℂ)).preimage continuous_snd)

private lemma s33b2a2a_h1SymbolCone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩

private lemma s33b2a2a_opModToH3Set_h1SymbolCone (V : Set H3ModQ) :
    opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
  ext qt; simp [opModToH3Set, h1SymbolCone, h3ConeDom, s33b2a2a_vec2_eta]

private lemma s33b2a2a_h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hp0 : Continuous (fun q : F1PhasePt => q.2 0) := (continuous_apply 0).comp continuous_snd
  have hy0 : Continuous (fun q : F1PhasePt => q.1 0) := (continuous_apply 0).comp continuous_fst
  have hBase : Continuous (fun q : F1PhasePt => h3BaseQ q) :=
    continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
  have hOp0 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} := isOpen_ne (x := (0 : ℂ)).preimage hp0
  have hOp1 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} := hVo.preimage hBase
  have hOp2 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} := isOpen_Iio.preimage (continuous_norm.comp hy0)
  have hOp3 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh ∧ ‖q.2 2 / q.2 0‖ < rTh} := by
    have hTh1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 1 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
      (((continuous_apply 1).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
    have hTh2 : ContinuousOn (fun q : F1PhasePt => ‖q.2 2 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
      (((continuous_apply 2).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
    have hA := hTh1.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh))
    have hB := hTh2.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh))
    convert hA.inter hB using 1; ext q; simp [and_left_comm, and_assoc]
  convert (hOp1.inter hOp2).inter hOp3 using 1; ext q; simp [h3Tube, and_left_comm, and_assoc]

private lemma s33b2a2a_h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := by
  intro q hq c hc
  refine ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.2

private lemma s33b2a2a_h3Tube_lam0_mem {V : Set H3ModQ} {rZ rTh : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (ht : t ≠ 0) :
    ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh := by
  refine ⟨by simpa using ht, ?_, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩
  have hB : h3BaseQ ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) = q :=
    funext fun j => by fin_cases j <;> rfl
  simpa [hB] using hq

private lemma s33b2a2a_opModIsAnalytic_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hW1o : IsOpen W1)
    (hW1c : ∀ pt ∈ W1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W1)
    (hSub : W1 ⊆ W2) (hv : opModIsAnalytic d W2 v) :
    opModIsAnalytic d W1 v := by
  have hSubH : opModToH3Set W1 ⊆ opModToH3Set W2 := fun _ h => hSub h
  have hContTo : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
    (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hSub hpt),
    hW1o.preimage hContTo,
    fun qt hqt c hc => (hW1c _ hqt).2 c hc,
    fun qt hqt => (hW1c _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSubH, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSubH hqt) c hc⟩,
    fun K hKc hK => hv.2.2.2.2.2 K hKc (hK.trans hSubH)⟩

private lemma s33b2a2a_opModSmul_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} (c0 : ℂ) {v : OpModSec}
    (hv : opModIsAnalytic d W v) :
    opModIsAnalytic d W (opModSmul c0 v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1, fun r => ?_, fun K hKc hK => ?_⟩
  · refine ⟨?_, fun qt hqt c hc => ?_⟩
    · exact fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt)
    · have hH := (hv.2.2.2.2.1 r).2 qt hqt c hc
      change c0 * h3ModPiece (opModToH3Form d v) r (qt.1, c * qt.2) =
        c ^ (d - (r : ℤ)) * (c0 * h3ModPiece (opModToH3Form d v) r qt)
      rw [hH]; ring
  · obtain ⟨M, A, hM, hA, hG⟩ := hv.2.2.2.2.2 K hKc hK
    refine ⟨‖c0‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun r qt hqt => ?_⟩
    change ‖c0 * opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c0‖ * M * A ^ r * (r.factorial : ℝ)
    rw [norm_mul, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hG r qt hqt) (norm_nonneg _)

private lemma s33b2a2a_opModIsAnalytic_local {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hLoc : ∀ pt ∈ W, ∃ W0 : Set ((ℂ × ℂ) × ℂ),
      IsOpen W0 ∧ (∀ x ∈ W0, x.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (x.1, c * x.2) ∈ W0) ∧
      pt ∈ W0 ∧ W0 ⊆ W ∧ opModIsAnalytic d W0 v) :
    opModIsAnalytic d W v := by
  have hContTo : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
    (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  refine ⟨fun k hk pt hpt => by obtain ⟨W0, _, _, hpt0, _, hv0⟩ := hLoc pt hpt; exact hv0.1 k hk pt hpt0,
    hWo.preimage hContTo,
    fun qt hqt c hc => (hWc _ hqt).2 c hc,
    fun qt hqt => (hWc _ hqt).1,
    fun r => ⟨fun qt hqt => by
        obtain ⟨W0, _, _, hpt0, _, hv0⟩ := hLoc ((qt.1 0, qt.1 1), qt.2) hqt
        exact (hv0.2.2.2.2.1 r).1 qt hpt0,
      fun qt hqt c hc => by
        obtain ⟨W0, _, _, hpt0, _, hv0⟩ := hLoc ((qt.1 0, qt.1 1), qt.2) hqt
        exact (hv0.2.2.2.2.1 r).2 qt hpt0 c hc⟩,
    fun K hKc hK => ?_⟩
  have hCov : ∀ qt : H3ModPt, qt ∈ K → ∃ ρ : ℝ, 0 < ρ ∧ ∃ M A : ℝ,
      h3ModHasGevrey (Metric.closedBall qt ρ) (opModToH3Form d v) M A := by
    intro qt hqt
    obtain ⟨W0, hW0o, _, hpt0, _, hv0⟩ := hLoc ((qt.1 0, qt.1 1), qt.2) (hK hqt)
    obtain ⟨ρ0, hρ0, hBall⟩ := Metric.mem_nhds_iff.mp ((hW0o.preimage hContTo).mem_nhds hpt0)
    have hSubC : Metric.closedBall qt (ρ0 / 2) ⊆ opModToH3Set W0 :=
      (Metric.closedBall_subset_ball (half_lt_self hρ0)).trans hBall
    obtain ⟨M, A, hG⟩ := hv0.2.2.2.2.2 _ (isCompact_closedBall qt (ρ0 / 2)) hSubC
    exact ⟨ρ0 / 2, half_pos hρ0, M, A, hG⟩
  choose ρ hρ M A hG using fun x : K => hCov x.1 x.2
  have hOpenCov : K ⊆ ⋃ x : K, Metric.ball x.1 (ρ x) := fun qt hqt =>
    Set.mem_iUnion.mpr ⟨⟨qt, hqt⟩, Metric.mem_ball_self (hρ ⟨qt, hqt⟩)⟩
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun x : K => Metric.ball x.1 (ρ x))
    (fun _ => Metric.isOpen_ball) hOpenCov
  let M_tot : ℝ := ∑ x ∈ s, M x
  let A_tot : ℝ := 1 + ∑ x ∈ s, A x
  have hM_nn : 0 ≤ M_tot := Finset.sum_nonneg fun x _ => (hG x).1
  have hA_pos : 0 < A_tot := by
    have : 0 ≤ ∑ x ∈ s, A x := Finset.sum_nonneg fun x _ => le_of_lt (hG x).2.1
    linarith
  refine ⟨M_tot, A_tot, hM_nn, hA_pos, fun r qt hqt => ?_⟩
  obtain ⟨x, hxS, hqtB⟩ := Set.mem_iUnion₂.mp (hs hqt)
  have hBound := (hG x).2.2 r qt (Metric.ball_subset_closedBall hqtB)
  have hMle : M x ≤ M_tot := Finset.single_le_sum (fun y _ => (hG y).1) hxS
  have hAle : A x ≤ A_tot := by
    have h1 : A x ≤ ∑ y ∈ s, A y := Finset.single_le_sum (fun y _ => le_of_lt (hG y).2.1) hxS
    linarith
  have hPow : A x ^ r ≤ A_tot ^ r := pow_le_pow_left₀ (le_of_lt (hG x).2.1) hAle r
  have hFac : (0 : ℝ) ≤ (r.factorial : ℝ) := Nat.cast_nonneg _
  exact hBound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hMle hPow (pow_nonneg (le_of_lt (hG x).2.1) r) hM_nn) hFac)

private lemma s33b2a2a_germStdModAct_smul
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (c0 : ℂ) (Q : F1ZSym) {v : OpModSec} (hv : opModIsAnalytic d W v) :
    opModEqOn W (h4GermStdModAct Q (opModSmul c0 v)) (opModSmul c0 (h4GermStdModAct Q v)) := by
  intro k pt hpt
  rcases pt with ⟨q, t⟩
  by_cases hP : ∃ m : ℤ, ∃ (V : Set H3ModQ) (rZ rTh : ℝ),
      0 < rZ ∧ 0 < rTh ∧ IsOpen V ∧ (![q.1, q.2] : H3ModQ) ∈ V ∧
      f1ZIsAnalytic m (h3Tube V rZ rTh) Q
  · obtain ⟨m, V, rZ, rTh, hrZ, hrTh, hVo, hqV, hQa⟩ := hP
    let W0 : Set ((ℂ × ℂ) × ℂ) := W ∩ h1SymbolCone V
    have hW0o : IsOpen W0 := hWo.inter (s33b2a2a_h1SymbolCone_open hVo)
    have hW0c : ∀ pt ∈ W0, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W0 :=
      fun pt h => ⟨(hWc pt h.1).1, fun c hc => ⟨(hWc pt h.1).2 c hc, (s33b2a2a_h1SymbolCone_conic pt h.2).2 c hc⟩⟩
    have hLift : ∀ pt ∈ W0, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh :=
      fun pt h => s33b2a2a_h3Tube_lam0_mem h.2.1 hrZ hrTh h.2.2
    have hLaw := (hB2a.2.2.1 (h3Tube V rZ rTh) W0 (s33b2a2a_h3Tube_open hVo rZ rTh)
      (s33b2a2a_h3Tube_conic V rZ rTh) hW0o hW0c hLift).2.2.2.2.2.2.2.1 m d c0 Q v hQa
      (s33b2a2a_opModIsAnalytic_mono hW0o hW0c Set.inter_subset_left hv)
    exact hLaw k (q, t) ⟨hpt, hqV, (hWc (q, t) hpt).1⟩
  · simp only [h4GermStdModAct, opModSmul]; rw [dite_eq_right_of_eq_false (eq_false hP), dite_eq_right_of_eq_false (eq_false hP), mul_zero]

private lemma s33b2a2a_semi_smul
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U_src : Set F1PhasePt} {W_src W_tgt : Set ((ℂ × ℂ) × ℂ)}
    (hWto : IsOpen W_tgt)
    (hWtc : ∀ pt ∈ W_tgt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_tgt)
    {ψ : F1ZSym → F1ZSym} {F : OpModSec → OpModSec} (c0 : ℂ)
    (hF : h4IsOpModSemiOn U_src W_src W_tgt h4GermStdModAct h4GermStdModAct ψ F) :
    h4IsOpModSemiOn U_src W_src W_tgt h4GermStdModAct h4GermStdModAct ψ (fun v => opModSmul c0 (F v)) := by
  refine ⟨fun d m1 m2 h1 h2 hEq k pt hpt => by simp [opModSmul, hF.1 d m1 m2 h1 h2 hEq k pt hpt],
    fun d m1 m2 h1 h2 k pt hpt => by
      simp only [opModSmul, opModAdd, hF.2.1 d m1 m2 h1 h2 k pt hpt]; ring,
    fun d c v hv k pt hpt => by
      simp only [opModSmul, hF.2.2.1 d c v hv k pt hpt]; ring,
    fun d v hv => s33b2a2a_opModSmul_analytic c0 (hF.2.2.2.1 d v hv),
    fun m d P v hP hv k pt hpt => ?_⟩
  have h1 := hF.2.2.2.2 m d P v hP hv k pt hpt
  have h2 := s33b2a2a_germStdModAct_smul hB2a hWto hWtc c0 (ψ P) (hF.2.2.2.1 d v hv) k pt hpt
  simp only [opModSmul] at h2 ⊢
  rw [h1, ← h2]

/-! ### Part B: Open-Map Property of `χ p` and Pointwise Tube/Semilinearity Gluing -/

private lemma s33b2a2a_chi_open_map {V_t' V2 : Set H3ModQ} {χ : H3ModQ → H3ModQ} {J : H3ModQ → ℂ}
    (hV2o : IsOpen V2) (hV2Sub : V2 ⊆ V_t')
    (hχAn : AnalyticOnNhd ℂ χ V_t')
    (hDet : ∀ q ∈ V_t', J q ≠ 0 ∧ (J q) ^ 2 =
      fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
      fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0]) :
    IsOpen (χ '' V2) := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨q, hqV2, rfl⟩
  have hqVt : q ∈ V_t' := hV2Sub hqV2
  have hAnAt : AnalyticAt ℂ χ q := hχAn q hqVt
  have hStrict : HasStrictFDerivAt χ (fderiv ℂ χ q) q := hAnAt.hasStrictFDerivAt
  let L : H3ModQ →L[ℂ] H3ModQ := fderiv ℂ χ q
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => L (Pi.single j 1) i
  have hCoord : ∀ (i : Fin 2) (v : H3ModQ), fderiv ℂ (fun w => χ w i) q v = L v i := fun i v =>
    congrArg (fun A : H3ModQ →L[ℂ] ℂ => A v)
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).hasFDerivAt.comp q
        hAnAt.differentiableAt.hasFDerivAt).fderiv)
  have he0 : (![1, 0] : H3ModQ) = Pi.single 0 1 := funext fun j => by fin_cases j <;> simp
  have he1 : (![0, 1] : H3ModQ) = Pi.single 1 1 := funext fun j => by fin_cases j <;> simp
  have hMdet : M.det ≠ 0 := by
    have hEq : M.det = (J q) ^ 2 := by
      rw [(hDet q hqVt).2]
      simp only [hCoord, he0, he1, M, Matrix.det_fin_two, Matrix.of_apply]
    rw [hEq]; exact pow_ne_zero 2 (hDet q hqVt).1
  let Llin : H3ModQ →ₗ[ℂ] H3ModQ := L.toLinearMap
  have hLinEq : ∀ v : H3ModQ, L v = M.mulVec v := fun v => by
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := funext fun l => by fin_cases l <;> simp
    ext i
    conv_lhs => rw [hv]
    simp [map_add, map_smul, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  let Linv : H3ModQ →L[ℂ] H3ModQ := (Matrix.toLin' M⁻¹).toContinuousLinearMap
  have hL_left : Linv.comp L = ContinuousLinearMap.id ℂ H3ModQ := by
    ext v i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Linv,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, hLinEq v, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMdet), Matrix.one_mulVec]
  have hL_right : L.comp Linv = ContinuousLinearMap.id ℂ H3ModQ := by
    ext v i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Linv,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, hLinEq _, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMdet), Matrix.one_mulVec]
  let Leq : H3ModQ ≃L[ℂ] H3ModQ := ContinuousLinearEquiv.equivOfInverse L Linv
    (fun v => congrArg (fun A : H3ModQ →L[ℂ] H3ModQ => A v) hL_left)
    (fun v => congrArg (fun A : H3ModQ →L[ℂ] H3ModQ => A v) hL_right)
  have hStrictEq : HasStrictFDerivAt χ (Leq : H3ModQ →L[ℂ] H3ModQ) q := hStrict
  let e := hStrictEq.toOpenPartialHomeomorph χ
  have hqS : q ∈ e.source := hStrictEq.mem_toOpenPartialHomeomorph_source
  have huT : χ q ∈ e.target := e.map_source hqS
  let N : Set H3ModQ := e.target ∩ e.symm ⁻¹' (e.source ∩ V2)
  have hNo : IsOpen N := e.continuousOn_symm.isOpen_inter_preimage e.open_target (e.open_source.inter hV2o)
  have huN : χ q ∈ N := ⟨huT, by
    change e.symm (e q) ∈ e.source ∩ V2
    rw [e.left_inv hqS]; exact ⟨hqS, hqV2⟩⟩
  refine Filter.mem_of_superset (hNo.mem_nhds huN) (fun w hw => ?_)
  exact ⟨e.symm w, hw.2.2, e.right_inv hw.1⟩

private lemma s33b2a2a_tube_local_shrink'
    {V_big V_tgt V_src : Set H3ModQ} {rZ_big rTh_big rZ_s rTh_s : ℝ}
    {Φ : F1PhasePt → F1PhasePt} {q u : H3ModQ} {lam0 : ℂ}
    (hVbo : IsOpen V_big) (hVto : IsOpen V_tgt) (hVso : IsOpen V_src)
    (hqT : q ∈ V_tgt) (hVtSub : V_tgt ⊆ V_big) (huS : u ∈ V_src)
    (hrZb : 0 < rZ_big) (hrThb : 0 < rTh_big) (hrZs : 0 < rZ_s) (hrThs : 0 < rTh_s)
    (hlam : lam0 ≠ 0)
    (hCont : ContinuousOn Φ (h3Tube V_big rZ_big rTh_big))
    (hHom : ∀ pt ∈ h3Tube V_big rZ_big rTh_big, ∀ c : ℂ, c ≠ 0 →
      Φ (pt.1, c • pt.2) = ((Φ pt).1, c • (Φ pt).2))
    (hAt : Φ (![0, q 0, q 1], ![1, 0, 0]) = (![0, u 0, u 1], ![lam0, 0, 0])) :
    ∃ (ρ rZ_loc rTh_loc : ℝ), 0 < ρ ∧ 0 < rZ_loc ∧ rZ_loc ≤ rZ_big ∧ 0 < rTh_loc ∧ rTh_loc ≤ rTh_big ∧
      Metric.ball q ρ ⊆ V_tgt ∧
      Set.MapsTo Φ (h3Tube (Metric.ball q ρ) rZ_loc rTh_loc) (h3Tube V_src rZ_s rTh_s) := by
  let pt0 : F1PhasePt := (![0, q 0, q 1], ![1, 0, 0])
  have hpt0_mem : pt0 ∈ h3Tube V_big rZ_big rTh_big :=
    s33b2a2a_h3Tube_lam0_mem (hVtSub hqT) hrZb hrThb one_ne_zero
  have hImg_mem : Φ pt0 ∈ h3Tube V_src rZ_s rTh_s := by
    rw [hAt]; exact s33b2a2a_h3Tube_lam0_mem huS hrZs hrThs hlam
  have hPreOpen : IsOpen (h3Tube V_big rZ_big rTh_big ∩ Φ ⁻¹' h3Tube V_src rZ_s rTh_s) :=
    hCont.isOpen_inter_preimage (s33b2a2a_h3Tube_open hVbo rZ_big rTh_big) (s33b2a2a_h3Tube_open hVso rZ_s rTh_s)
  obtain ⟨ε, hε, hBallε⟩ := Metric.mem_nhds_iff.mp (hPreOpen.mem_nhds ⟨hpt0_mem, hImg_mem⟩)
  obtain ⟨ρ0, hρ0, hBallVt⟩ := Metric.mem_nhds_iff.mp (hVto.mem_nhds hqT)
  let ρ : ℝ := min ρ0 ε
  let rZ_loc : ℝ := min rZ_big ε
  let rTh_loc : ℝ := min rTh_big ε
  refine ⟨ρ, rZ_loc, rTh_loc, lt_min hρ0 hε, lt_min hrZb hε, min_le_left _ _, lt_min hrThb hε, min_le_left _ _,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hBallVt, fun pt hpt => ?_⟩
  let c : ℂ := (pt.2 0)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hpt.1
  let pt1 : F1PhasePt := (pt.1, c • pt.2)
  have hDist : dist pt1 pt0 < ε := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_pi_lt_iff hε]
      intro j; fin_cases j
      · simpa [pt1, pt0, dist_eq_norm] using lt_of_lt_of_le hpt.2.2.1 (min_le_right _ _)
      · have hqD := Metric.mem_ball.mp hpt.2.1
        have hq0 : dist (pt.1 1) (q 0) < ρ := by
          have := dist_le_pi_dist (h3BaseQ pt) q 0
          exact lt_of_le_of_lt this hqD
        exact lt_of_lt_of_le hq0 (min_le_right _ _)
      · have hqD := Metric.mem_ball.mp hpt.2.1
        have hq1 : dist (pt.1 2) (q 1) < ρ := by
          have := dist_le_pi_dist (h3BaseQ pt) q 1
          exact lt_of_le_of_lt this hqD
        exact lt_of_lt_of_le hq1 (min_le_right _ _)
    · rw [dist_pi_lt_iff hε]
      intro j; fin_cases j
      · simp [pt1, pt0, c, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hpt.1, hε]
      · have h1 : ‖c * pt.2 1‖ < ε := by
          rw [show c * pt.2 1 = pt.2 1 / pt.2 0 by simp [c, div_eq_inv_mul]]
          exact lt_of_lt_of_le hpt.2.2.2.1 (min_le_right _ _)
        simpa [pt1, pt0, dist_eq_norm, Pi.smul_apply, smul_eq_mul] using h1
      · have h2 : ‖c * pt.2 2‖ < ε := by
          rw [show c * pt.2 2 = pt.2 2 / pt.2 0 by simp [c, div_eq_inv_mul]]
          exact lt_of_lt_of_le hpt.2.2.2.2 (min_le_right _ _)
        simpa [pt1, pt0, dist_eq_norm, Pi.smul_apply, smul_eq_mul] using h2
  have h1 := hBallε hDist
  have hEq : Φ pt = ((Φ pt1).1, pt.2 0 • (Φ pt1).2) := by
    have hSc : pt = (pt1.1, pt.2 0 • pt1.2) := by
      ext j <;> simp [pt1, c, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hpt.1]
    conv_lhs => rw [hSc]
    exact hHom pt1 h1.1 (pt.2 0) hpt.1
  rw [hEq]
  exact s33b2a2a_h3Tube_conic V_src rZ_s rTh_s (Φ pt1) h1.2 (pt.2 0) hpt.1

private lemma s33b2a2a_semi_glue_fwd
    {V_t' V_s V_t : Set H3ModQ} {rZ_t' rTh_t' rZ1 rTh1 : ℝ}
    {Φ : F1PhasePt → F1PhasePt} {χ : H3ModQ → H3ModQ} {lam : H3ModQ → ℂ}
    {ψ : F1ZSym → F1ZSym} {F : OpModSec → OpModSec}
    (hVt'o : IsOpen V_t') (hVso : IsOpen V_s) (hVto : IsOpen V_t) (hVtSub : V_t ⊆ V_t')
    (hrZt' : 0 < rZ_t') (hrTht' : 0 < rTh_t') (hrZ1 : 0 < rZ1) (hrTh1 : 0 < rTh1)
    (hMapχ : Set.MapsTo χ V_t V_s)
    (hLam : ∀ q ∈ V_t', lam q ≠ 0 ∧ Φ (![0, q 0, q 1], ![1, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q, 0, 0]))
    (hCont : ContinuousOn Φ (h3Tube V_t' rZ_t' rTh_t'))
    (hHom : ∀ pt ∈ h3Tube V_t' rZ_t' rTh_t', ∀ c : ℂ, c ≠ 0 →
      Φ (pt.1, c • pt.2) = ((Φ pt).1, c • (Φ pt).2))
    (hLocSemi : ∀ (V2' : Set H3ModQ) (rZ2' rTh2' : ℝ),
      IsOpen V2' → V2' ⊆ V_t → 0 < rZ2' → rZ2' ≤ rZ_t' → 0 < rTh2' → rTh2' ≤ rTh_t' →
      Set.MapsTo Φ (h3Tube V2' rZ2' rTh2') (h3Tube V_s rZ1 rTh1) →
      h4IsOpModSemiOn (h3Tube V_s rZ1 rTh1) (h1SymbolCone V_s) (h1SymbolCone V2')
        h4GermStdModAct h4GermStdModAct ψ F) :
    h4IsOpModSemiOn (h3Tube V_s rZ1 rTh1) (h1SymbolCone V_s) (h1SymbolCone V_t)
      h4GermStdModAct h4GermStdModAct ψ F := by
  have hAt : ∀ q ∈ V_t, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball q ρ ⊆ V_t ∧
      h4IsOpModSemiOn (h3Tube V_s rZ1 rTh1) (h1SymbolCone V_s) (h1SymbolCone (Metric.ball q ρ))
        h4GermStdModAct h4GermStdModAct ψ F := fun q hq => by
    obtain ⟨ρ, rZ_l, rTh_l, hρ, hrZl, hrZl_le, hrThl, hrThl_le, hBSub, hMaps⟩ :=
      s33b2a2a_tube_local_shrink' hVt'o hVto hVso hq hVtSub (hMapχ hq) hrZt' hrTht' hrZ1 hrTh1
        (hLam q (hVtSub hq)).1 hCont hHom (hLam q (hVtSub hq)).2
    exact ⟨ρ, hρ, hBSub, hLocSemi (Metric.ball q ρ) rZ_l rTh_l Metric.isOpen_ball hBSub hrZl hrZl_le hrThl hrThl_le hMaps⟩
  refine ⟨fun d m1 m2 h1 h2 hEq k pt hpt => ?_,
    fun d m1 m2 h1 h2 k pt hpt => ?_,
    fun d c v hv k pt hpt => ?_,
    fun d v hv => ?_,
    fun m d P v hP hv k pt hpt => ?_⟩
  · obtain ⟨ρ, hρ, _, hS⟩ := hAt ![pt.1.1, pt.1.2] hpt.1
    exact hS.1 d m1 m2 h1 h2 hEq k pt ⟨Metric.mem_ball_self hρ, hpt.2⟩
  · obtain ⟨ρ, hρ, _, hS⟩ := hAt ![pt.1.1, pt.1.2] hpt.1
    exact hS.2.1 d m1 m2 h1 h2 k pt ⟨Metric.mem_ball_self hρ, hpt.2⟩
  · obtain ⟨ρ, hρ, _, hS⟩ := hAt ![pt.1.1, pt.1.2] hpt.1
    exact hS.2.2.1 d c v hv k pt ⟨Metric.mem_ball_self hρ, hpt.2⟩
  · refine s33b2a2a_opModIsAnalytic_local (s33b2a2a_h1SymbolCone_open hVto) s33b2a2a_h1SymbolCone_conic fun pt hpt => ?_
    obtain ⟨ρ, hρ, hBSub, hS⟩ := hAt ![pt.1.1, pt.1.2] hpt.1
    exact ⟨h1SymbolCone (Metric.ball ![pt.1.1, pt.1.2] ρ), s33b2a2a_h1SymbolCone_open Metric.isOpen_ball,
      s33b2a2a_h1SymbolCone_conic, ⟨Metric.mem_ball_self hρ, hpt.2⟩,
      fun x hx => ⟨hBSub hx.1, hx.2⟩, hS.2.2.2.1 d v hv⟩
  · obtain ⟨ρ, hρ, _, hS⟩ := hAt ![pt.1.1, pt.1.2] hpt.1
    exact hS.2.2.2.2 m d P v hP hv k pt ⟨Metric.mem_ball_self hρ, hpt.2⟩

/-! ### Part C: Main Proof of `T_h_4c2d_lorentz_family_tau_j_norm_v1` -/

/-- Proof theorem for S3 Helper S3.3b2a2a. -/
theorem S_h_4c2d_lorentz_family_tau_j_norm_v1_v2
    (hMov : T_h_4c2b_hom_standard_moving_uniform_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4c2d_lorentz_family_tau_j_norm_v1 := by
  intro k Ω' V_t' V_s' q₀_tgt rZ_t' rTh_t' rZ_s' rTh_s' Φ_std Φ_stdInv χ χInv lam J ψ_std ψ_stdInv A AInv mark
    hΩ'o hVt'o hq0Vt' hVs'o hrZt' hrTht' hrZs' hrThs' hPhiStdAn hPhiStdInvAn hχAn hχInvAn hJAn hMarkAn hMarkNe
    hχProps hPhiProps hPsiStdFam hAProps hAJoint
  dsimp only
  let c : H1PassiveParameterV1 k → ℂ := fun p => mark p / J p q₀_tgt
  let τ_J : H1PassiveParameterV1 k → OpModSec → OpModSec := fun p v => opModSmul (c p) (A p v)
  have hcAn : AnalyticOnNhd ℂ c Ω' := fun p hp =>
    (hMarkAn p hp).div ((hJAn (p, q₀_tgt) ⟨hp, hq0Vt'⟩).comp (f := fun x : H1PassiveParameterV1 k => (x, q₀_tgt))
      (analyticAt_id.prod analyticAt_const)) (hχProps p hp q₀_tgt hq0Vt').2.2.2.1
  have hcNe : ∀ p ∈ Ω', c p ≠ 0 := fun p hp => div_ne_zero (hMarkNe p hp) (hχProps p hp q₀_tgt hq0Vt').2.2.2.1
  have hTauJoint0 : h4JointModuleFamilyV1 Ω' V_t' 0 (fun p => τ_J p opModGen0) := by
    refine ⟨fun p hp => s33b2a2a_opModSmul_analytic (c p) (hAJoint.1 p hp),
      fun r x hx => ((hcAn x.1 hx.1).comp (f := Prod.fst) analyticAt_fst).mul (hAJoint.2.1 r x hx),
      fun K W hKc hK hWc hW => ?_⟩
    obtain ⟨M, A0, hM, hA0, hG⟩ := hAJoint.2.2 K W hKc hK hWc hW
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hcAn.continuousOn.mono hK)
    let C' : ℝ := max C 0
    have hC'_nn : 0 ≤ C' := le_max_right _ _
    refine ⟨C' * M, A0, mul_nonneg hC'_nn hM, hA0, fun p hp => ⟨mul_nonneg hC'_nn hM, hA0, fun r qt hqt => ?_⟩⟩
    change ‖c p * opModToH3Form 0 (A p opModGen0) r qt.1 qt.2‖ ≤ C' * M * A0 ^ r * (r.factorial : ℝ)
    rw [norm_mul, mul_assoc, mul_assoc]
    have hcp : ‖c p‖ ≤ C' := (hC p hp).trans (le_max_left _ _)
    exact (mul_le_mul hcp (by simpa [mul_assoc] using (hG p hp).2.2 r qt hqt)
      (norm_nonneg _) hC'_nn).trans_eq (by ring)
  have hTauPrinc : ∀ p ∈ Ω', ∀ pt ∈ h1SymbolCone V_t',
      opModPrincipal 0 (τ_J p opModGen0) pt.1 pt.2 = c p * J p ![pt.1.1, pt.1.2] := fun p hp pt hpt => by
    simp only [τ_J, opModPrincipal, opModSmul]
    exact congrArg (c p * ·) ((hAProps p hp).1 pt hpt)
  have hTauMark : ∀ p ∈ Ω', opModPrincipal 0 (τ_J p opModGen0) (q₀_tgt 0, q₀_tgt 1) 1 = mark p := fun p hp => by
    have hMem : ((q₀_tgt 0, q₀_tgt 1), (1 : ℂ)) ∈ h1SymbolCone V_t' := ⟨by simpa [s33b2a2a_vec2_eta] using hq0Vt', one_ne_zero⟩
    rw [hTauPrinc p hp _ hMem, s33b2a2a_vec2_eta]
    exact div_mul_cancel₀ (mark p) (hχProps p hp q₀_tgt hq0Vt').2.2.2.1
  refine ⟨hcAn, hcNe, hTauJoint0, hTauPrinc, hTauMark, ?_, ?_⟩
  · -- Clause (3): universal `ψ_std`-semilinearity and `h4JointModuleFamilyV1` preservation via `T_h_4c2b`
    intro Ω'' V1 V2 rZ1 rTh1 rZ2 rTh2 hΩ''o hΩ''sub hV1o hV1sub hV2o hV2sub
      hrZ1 hrZ1_le hrTh1 hrTh1_le hrZ2 hrZ2_le hrTh2 hrTh2_le hMaps
    have hSemi : ∀ p ∈ Ω'', h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2)
        h4GermStdModAct h4GermStdModAct (ψ_std p) (τ_J p) := fun p hp =>
      s33b2a2a_semi_smul hB2a (s33b2a2a_h1SymbolCone_open hV2o) s33b2a2a_h1SymbolCone_conic (c p)
        ((hAProps p (hΩ''sub hp)).2.1 V1 V2 rZ1 rTh1 rZ2 rTh2 hV1o hV1sub hV2o hV2sub
          hrZ1 hrZ1_le hrTh1 hrTh1_le hrZ2 hrZ2_le hrTh2 hrTh2_le (hMaps p hp).1 (hMaps p hp).2)
    refine ⟨hSemi, fun d w hw => ?_⟩
    have hSubTube1 : h3Tube V1 rZ1 rTh1 ⊆ h3Tube V_s' rZ_s' rTh_s' := fun q hq =>
      ⟨hq.1, hV1sub hq.2.1, lt_of_lt_of_le hq.2.2.1 hrZ1_le,
       lt_of_lt_of_le hq.2.2.2.1 hrTh1_le, lt_of_lt_of_le hq.2.2.2.2 hrTh1_le⟩
    have hSubTube2 : h3Tube V2 rZ2 rTh2 ⊆ h3Tube V_t' rZ_t' rTh_t' := fun q hq =>
      ⟨hq.1, hV2sub hq.2.1, lt_of_lt_of_le hq.2.2.1 hrZ2_le,
       lt_of_lt_of_le hq.2.2.2.1 hrTh2_le, lt_of_lt_of_le hq.2.2.2.2 hrTh2_le⟩
    have hSubCone2 : h3ConeDom V2 ⊆ h3ConeDom V_t' := fun qt hqt => ⟨hV2sub hqt.1, hqt.2⟩
    have hM := hMov (H1PassiveParameterV1 k) Ω'' V1 V2 rZ1 rTh1 rZ2 rTh2 ψ_std τ_J d w
      hΩ''o hV1o hV2o hrZ1 hrTh1 hrZ2 hrTh2 hSemi
      (fun m Q hQ => hPsiStdFam Ω'' (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) m Q
        hΩ''o hΩ''sub (s33b2a2a_h3Tube_open hV1o rZ1 rTh1) (s33b2a2a_h3Tube_conic V1 rZ1 rTh1) hSubTube1
        (s33b2a2a_h3Tube_open hV2o rZ2 rTh2) (s33b2a2a_h3Tube_conic V2 rZ2 rTh2) hSubTube2
        (fun p hp => (hMaps p hp).2) hQ)
      hw.1 hw.2.1 hw.2.2
      (fun r => (hTauJoint0.2.1 r).mono (Set.prod_mono hΩ''sub hSubCone2))
      (fun K W hKc hK hWc hW => hTauJoint0.2.2 K W hKc (hK.trans hΩ''sub) hWc (hW.trans hSubCone2))
    exact ⟨fun p hp => (hSemi p hp).2.2.2.1 d (w p) (hw.1 p hp), hM.2.2.1, hM.2.2.2⟩
  · -- Clause (4): universal exact matching via `T_h_4b2a` Clause (2) on `V_img := χ p '' V2`
    intro p hp V1 V2 rZ1 rTh1 rZ2 rTh2 B hV1o hV1sub hV2o hV2pre hq0V2 hV2sub
      hrZ1 hrZ1_le hrTh1 hrTh1_le hrZ2 hrZ2_le hrTh2 hrTh2_le hMapχ hMapΦ hBSemi hBMark d v hv
    let V_img : Set H3ModQ := χ p '' V2
    have hχAnP : AnalyticOnNhd ℂ (χ p) V_t' := fun q hq =>
      (hχAn (p, q) ⟨hp, hq⟩).comp (f := fun w : H3ModQ => (p, w)) (analyticAt_const.prod analyticAt_id)
    have hVimgO : IsOpen V_img :=
      s33b2a2a_chi_open_map hV2o hV2sub hχAnP
        (fun q hq => ⟨(hχProps p hp q hq).2.2.2.1, (hχProps p hp q hq).2.2.2.2.1⟩)
    have hVimgPre : IsPreconnected V_img := hV2pre.image (χ p) (hχAnP.continuousOn.mono hV2sub)
    have hVimgNe : V_img.Nonempty := ⟨χ p q₀_tgt, q₀_tgt, hq0V2, rfl⟩
    have hVimgSub1 : V_img ⊆ V1 := Set.image_subset_iff.mpr hMapχ
    have hVimgSubS : V_img ⊆ V_s' := hVimgSub1.trans hV1sub
    have hMapFwd : Set.MapsTo (χ p) V2 V_img := fun q hq => ⟨q, hq, rfl⟩
    have hMapInv : Set.MapsTo (χInv p) V_img V2 := by
      rintro _ ⟨q, hq, rfl⟩
      rw [(hχProps p hp q (hV2sub hq)).2.1]; exact hq
    have hPhiContP : ContinuousOn (Φ_std p) (h3Tube V_t' rZ_t' rTh_t') :=
      hPhiStdAn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun pt hpt => ⟨hp, hpt⟩)
    have hLamP : ∀ q ∈ V_t', lam p q ≠ 0 ∧
        Φ_std p (![0, q 0, q 1], ![1, 0, 0]) = (![0, χ p q 0, χ p q 1], ![lam p q, 0, 0]) := fun q hq =>
      ⟨(hχProps p hp q hq).2.2.1, by simpa using (hχProps p hp q hq).2.2.2.2.2 1 one_ne_zero⟩
    -- Glue `A p` (hence `τ_J p`) and `B` onto `(V_img, V2, rZ1, rTh1)`
    have hASemiImg : h4IsOpModSemiOn (h3Tube V_img rZ1 rTh1) (h1SymbolCone V_img) (h1SymbolCone V2)
        h4GermStdModAct h4GermStdModAct (ψ_std p) (A p) :=
      s33b2a2a_semi_glue_fwd hVt'o hVimgO hV2o hV2sub hrZt' hrTht' hrZ1 hrTh1 hMapFwd hLamP
        hPhiContP (hPhiProps p hp).2.2.1
        (fun V2' rZ2' rTh2' hV2'o hV2'sub hrZ2' hrZ2'_le hrTh2' hrTh2'_le hMapsLoc =>
          (hAProps p hp).2.1 V_img V2' rZ1 rTh1 rZ2' rTh2' hVimgO hVimgSubS hV2'o (hV2'sub.trans hV2sub)
            hrZ1 hrZ1_le hrTh1 hrTh1_le hrZ2' hrZ2'_le hrTh2' hrTh2'_le
            (fun q hq => hMapFwd (hV2'sub hq)) hMapsLoc)
    have hTauSemiImg : h4IsOpModSemiOn (h3Tube V_img rZ1 rTh1) (h1SymbolCone V_img) (h1SymbolCone V2)
        h4GermStdModAct h4GermStdModAct (ψ_std p) (τ_J p) :=
      s33b2a2a_semi_smul hB2a (s33b2a2a_h1SymbolCone_open hV2o) s33b2a2a_h1SymbolCone_conic (c p) hASemiImg
    have hBSemiImg : h4IsOpModSemiOn (h3Tube V_img rZ1 rTh1) (h1SymbolCone V_img) (h1SymbolCone V2)
        h4GermStdModAct h4GermStdModAct (ψ_std p) B := by
      have hSubTube : ∀ rZ2' rTh2', rZ2' ≤ rZ2 → rTh2' ≤ rTh2 →
          h3Tube V2 rZ2' rTh2' ⊆ h3Tube V_t' rZ_t' rTh_t' := fun rZ2' rTh2' hr1 hr2 pt hpt =>
        ⟨hpt.1, hV2sub hpt.2.1, lt_of_lt_of_le hpt.2.2.1 (hr1.trans hrZ2_le),
         lt_of_lt_of_le hpt.2.2.2.1 (hr2.trans hrTh2_le), lt_of_lt_of_le hpt.2.2.2.2 (hr2.trans hrTh2_le)⟩
      exact s33b2a2a_semi_glue_fwd hV2o hVimgO hV2o Subset.rfl hrZ2 hrTh2 hrZ1 hrTh1 hMapFwd
        (fun q hq => hLamP q (hV2sub hq))
        (hPhiContP.mono (hSubTube rZ2 rTh2 le_rfl le_rfl))
        (fun pt hpt => (hPhiProps p hp).2.2.1 pt (hSubTube rZ2 rTh2 le_rfl le_rfl hpt))
        (fun V2' rZ2' rTh2' hV2'o hV2'sub hrZ2' hrZ2'_le hrTh2' hrTh2'_le hMapsLoc =>
          hBSemi V_img V2' rZ1 rTh1 rZ2' rTh2' hVimgO hVimgSub1 hV2'o hV2'sub
            hrZ1 le_rfl hrTh1 le_rfl hrZ2' hrZ2'_le hrTh2' hrTh2'_le
            (fun q hq => hMapFwd (hV2'sub hq)) hMapsLoc)
    -- Glue `AInv p` onto `(V2, V_img, rZ2, rTh2)` using local tube shrinking on `Φ_stdInv p`!
    have hAInvSemiImg : h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V_img)
        h4GermStdModAct h4GermStdModAct (ψ_stdInv p) (AInv p) := by
      have hAtInv : ∀ u ∈ V_img, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball u ρ ⊆ V_img ∧
          h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone (Metric.ball u ρ))
            h4GermStdModAct h4GermStdModAct (ψ_stdInv p) (AInv p) := by
        rintro u ⟨q, hqV2, rfl⟩
        have hqVt' := hV2sub hqV2
        have hLamNe := (hχProps p hp q hqVt').2.2.1
        have hInvAt : Φ_stdInv p (![0, χ p q 0, χ p q 1], ![1, 0, 0]) = (![0, q 0, q 1], ![(lam p q)⁻¹, 0, 0]) := by
          have hFwd := (hχProps p hp q hqVt').2.2.2.2.2 (lam p q)⁻¹ (inv_ne_zero hLamNe)
          rw [mul_inv_cancel₀ hLamNe] at hFwd
          have hMemT : ((![0, q 0, q 1], ![(lam p q)⁻¹, 0, 0]) : F1PhasePt) ∈ h3Tube V_t' rZ_t' rTh_t' :=
            s33b2a2a_h3Tube_lam0_mem hqVt' hrZt' hrTht' (inv_ne_zero hLamNe)
          rw [← hFwd]; exact (hPhiProps p hp).2.1 _ hMemT
        have hContInv : ContinuousOn (Φ_stdInv p) (h3Tube V_s' rZ_s' rTh_s') :=
          hPhiStdInvAn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨hp, hz⟩)
        let U_good : Set F1PhasePt := h3Tube V_s' rZ_s' rTh_s' ∩ Φ_stdInv p ⁻¹' h3Tube V2 rZ2 rTh2
        have hUgoodO : IsOpen U_good :=
          hContInv.isOpen_inter_preimage (s33b2a2a_h3Tube_open hVs'o rZ_s' rTh_s') (s33b2a2a_h3Tube_open hV2o rZ2 rTh2)
        have hz0Mem : ((![0, χ p q 0, χ p q 1], ![1, 0, 0]) : F1PhasePt) ∈ U_good :=
          ⟨s33b2a2a_h3Tube_lam0_mem (hVimgSubS ⟨q, hqV2, rfl⟩) hrZs' hrThs' one_ne_zero, by
            rw [Set.mem_preimage, hInvAt]
            exact s33b2a2a_h3Tube_lam0_mem hqV2 hrZ2 hrTh2 (inv_ne_zero hLamNe)⟩
        obtain ⟨ε, hε, hBallε⟩ := Metric.mem_nhds_iff.mp (hUgoodO.mem_nhds hz0Mem)
        obtain ⟨ρ0, hρ0, hBallImg⟩ := Metric.mem_nhds_iff.mp (hVimgO.mem_nhds ⟨q, hqV2, rfl⟩)
        let ρ : ℝ := min ρ0 ε
        let rZ_l : ℝ := min rZ_s' ε
        let rTh_l : ℝ := min rTh_s' ε
        have hBSub : Metric.ball (χ p q) ρ ⊆ V_img := (Metric.ball_subset_ball (min_le_left _ _)).trans hBallImg
        have hMapsLoc : Set.MapsTo (Φ_stdInv p) (h3Tube (Metric.ball (χ p q) ρ) rZ_l rTh_l) (h3Tube V2 rZ2 rTh2) := by
          intro z hz
          let d0 : ℂ := (z.2 0)⁻¹
          let z1 : F1PhasePt := (z.1, d0 • z.2)
          have hDist : dist z1 (![0, χ p q 0, χ p q 1], ![1, 0, 0]) < ε := by
            rw [Prod.dist_eq, max_lt_iff]
            refine ⟨?_, ?_⟩
            · rw [dist_pi_lt_iff hε]; intro j; fin_cases j
              · simpa [z1, dist_eq_norm] using lt_of_lt_of_le hz.2.2.1 (min_le_right _ _)
              · exact lt_of_lt_of_le (lt_of_le_of_lt (dist_le_pi_dist (h3BaseQ z) (χ p q) 0) (Metric.mem_ball.mp hz.2.1)) (min_le_right _ _)
              · exact lt_of_lt_of_le (lt_of_le_of_lt (dist_le_pi_dist (h3BaseQ z) (χ p q) 1) (Metric.mem_ball.mp hz.2.1)) (min_le_right _ _)
            · rw [dist_pi_lt_iff hε]; intro j; fin_cases j
              · simp [z1, d0, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hz.1, hε]
              · have h1 : ‖d0 * z.2 1‖ < ε := by
                  rw [show d0 * z.2 1 = z.2 1 / z.2 0 by simp [d0, div_eq_inv_mul]]
                  exact lt_of_lt_of_le hz.2.2.2.1 (min_le_right _ _)
                simpa [z1, dist_eq_norm, Pi.smul_apply, smul_eq_mul] using h1
              · have h2 : ‖d0 * z.2 2‖ < ε := by
                  rw [show d0 * z.2 2 = z.2 2 / z.2 0 by simp [d0, div_eq_inv_mul]]
                  exact lt_of_lt_of_le hz.2.2.2.2 (min_le_right _ _)
                simpa [z1, dist_eq_norm, Pi.smul_apply, smul_eq_mul] using h2
          have h1 := hBallε hDist
          have hImg1_big : Φ_stdInv p z1 ∈ h3Tube V_t' rZ_t' rTh_t' :=
            ⟨h1.2.1, hV2sub h1.2.2.1, lt_of_lt_of_le h1.2.2.2.1 hrZ2_le,
             lt_of_lt_of_le h1.2.2.2.2.1 hrTh2_le, lt_of_lt_of_le h1.2.2.2.2.2 hrTh2_le⟩
          have hScMem : ((Φ_stdInv p z1).1, z.2 0 • (Φ_stdInv p z1).2) ∈ h3Tube V_t' rZ_t' rTh_t' :=
            s33b2a2a_h3Tube_conic V_t' rZ_t' rTh_t' _ hImg1_big (z.2 0) hz.1
          have hFwdSc : Φ_std p ((Φ_stdInv p z1).1, z.2 0 • (Φ_stdInv p z1).2) = z := by
            rw [(hPhiProps p hp).2.2.1 _ hImg1_big (z.2 0) hz.1, (hPhiProps p hp).2.2.2 z1 h1.1]
            ext j <;> simp [z1, d0, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hz.1]
          have hInvSc : Φ_stdInv p z = ((Φ_stdInv p z1).1, z.2 0 • (Φ_stdInv p z1).2) := by
            conv_lhs => rw [← hFwdSc]
            exact (hPhiProps p hp).2.1 _ hScMem
          rw [hInvSc]
          exact s33b2a2a_h3Tube_conic V2 rZ2 rTh2 _ h1.2 (z.2 0) hz.1
        exact ⟨ρ, lt_min hρ0 hε, hBSub,
          (hAProps p hp).2.2.1 (Metric.ball (χ p q) ρ) V2 rZ_l rTh_l rZ2 rTh2 Metric.isOpen_ball
            (hBSub.trans hVimgSubS) hV2o hV2sub (lt_min hrZs' hε) (min_le_left _ _) (lt_min hrThs' hε) (min_le_left _ _)
            hrZ2 hrZ2_le hrTh2 hrTh2_le (fun w hw => hMapInv (hBSub hw)) hMapsLoc⟩
      refine ⟨fun d m1 m2 h1 h2 hEq k pt hpt => by
          obtain ⟨ρ, hρ, _, hS⟩ := hAtInv ![pt.1.1, pt.1.2] hpt.1
          exact hS.1 d m1 m2 h1 h2 hEq k pt ⟨Metric.mem_ball_self hρ, hpt.2⟩,
        fun d m1 m2 h1 h2 k pt hpt => by
          obtain ⟨ρ, hρ, _, hS⟩ := hAtInv ![pt.1.1, pt.1.2] hpt.1
          exact hS.2.1 d m1 m2 h1 h2 k pt ⟨Metric.mem_ball_self hρ, hpt.2⟩,
        fun d c0 w hw k pt hpt => by
          obtain ⟨ρ, hρ, _, hS⟩ := hAtInv ![pt.1.1, pt.1.2] hpt.1
          exact hS.2.2.1 d c0 w hw k pt ⟨Metric.mem_ball_self hρ, hpt.2⟩,
        fun d w hw => s33b2a2a_opModIsAnalytic_local (s33b2a2a_h1SymbolCone_open hVimgO) s33b2a2a_h1SymbolCone_conic fun pt hpt => by
          obtain ⟨ρ, hρ, hBSub, hS⟩ := hAtInv ![pt.1.1, pt.1.2] hpt.1
          exact ⟨h1SymbolCone (Metric.ball ![pt.1.1, pt.1.2] ρ), s33b2a2a_h1SymbolCone_open Metric.isOpen_ball,
            s33b2a2a_h1SymbolCone_conic, ⟨Metric.mem_ball_self hρ, hpt.2⟩,
            fun x hx => ⟨hBSub hx.1, hx.2⟩, hS.2.2.2.1 d w hw⟩,
        fun m d P w hP hw k pt hpt => by
          obtain ⟨ρ, hρ, _, hS⟩ := hAtInv ![pt.1.1, pt.1.2] hpt.1
          exact hS.2.2.2.2 m d P w hP hw k pt ⟨Metric.mem_ball_self hρ, hpt.2⟩⟩
    let τInv : OpModSec → OpModSec := fun w => AInv p (opModSmul (c p)⁻¹ w)
    have hMut := (hAProps p hp).2.2.2 V_img V2 hVimgO hVimgSubS hV2o hV2sub hMapFwd hMapInv
    have hUnique := hB2a.2.1 V_img V2 rZ1 rTh1 (ψ_std p) (τ_J p) B τInv
      hVimgO hVimgPre hVimgNe hV2o hrZ1 hrTh1 hTauSemiImg hBSemiImg
      (fun d0 u hu => by
        intro k pt hpt
        have h1 := hAInvSemiImg.2.2.1 d0 (c p)⁻¹ (τ_J p u) (hTauSemiImg.2.2.2.1 d0 u hu) k pt hpt
        have h2 := hAInvSemiImg.2.2.1 d0 (c p) (A p u) (hASemiImg.2.2.2.1 d0 u hu) k pt hpt
        have h3 := hMut.1 d0 u hu k pt hpt
        dsimp only [τInv, τ_J] at h1 ⊢
        rw [h1]
        simp only [opModSmul] at h2 ⊢
        rw [h2, h3, inv_mul_cancel_left₀ (hcNe p hp)])
      (fun d0 w hw => ⟨hAInvSemiImg.2.2.2.1 d0 _ (s33b2a2a_opModSmul_analytic (c p)⁻¹ hw), by
        intro k pt hpt
        have h1 := hMut.2 d0 (opModSmul (c p)⁻¹ w) (s33b2a2a_opModSmul_analytic (c p)⁻¹ hw) k pt hpt
        dsimp only [τ_J, τInv, opModSmul] at h1 ⊢
        rw [h1, mul_inv_cancel_left₀ (hcNe p hp)]⟩)
      (fun d0 m1 m2 h1 h2 hEq => hAInvSemiImg.1 d0 _ _ (s33b2a2a_opModSmul_analytic (c p)⁻¹ h1)
        (s33b2a2a_opModSmul_analytic (c p)⁻¹ h2) (fun k pt hpt => by simp [opModSmul, hEq k pt hpt]))
      (fun d0 c0 w hw => by
        intro k pt hpt
        have h1 := hAInvSemiImg.2.2.1 d0 c0 (opModSmul (c p)⁻¹ w) (s33b2a2a_opModSmul_analytic (c p)⁻¹ hw) k pt hpt
        have h2 := hAInvSemiImg.1 d0 (opModSmul (c p)⁻¹ (opModSmul c0 w)) (opModSmul c0 (opModSmul (c p)⁻¹ w))
          (s33b2a2a_opModSmul_analytic _ (s33b2a2a_opModSmul_analytic _ hw))
          (s33b2a2a_opModSmul_analytic _ (s33b2a2a_opModSmul_analytic _ hw))
          (fun k' pt' _ => by simp only [opModSmul]; ring) k pt hpt
        exact h2.trans h1)
      ⟨((q₀_tgt 0, q₀_tgt 1), 1), ⟨by simpa [s33b2a2a_vec2_eta] using hq0V2, one_ne_zero⟩,
        by rw [hTauMark p hp]; exact hMarkNe p hp, by rw [hTauMark p hp, hBMark]⟩
    have hvImg : opModIsAnalytic d (h1SymbolCone V_img) v :=
      s33b2a2a_opModIsAnalytic_mono (s33b2a2a_h1SymbolCone_open hVimgO) s33b2a2a_h1SymbolCone_conic
        (show h1SymbolCone V_img ⊆ h1SymbolCone V1 from fun x hx => ⟨hVimgSub1 hx.1, hx.2⟩) hv
    exact hUnique d v hvImg

end ProjectiveTwistorEinsteinGerms.Cards

end
