module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_light_stage_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_stage_ray_wire_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_partial_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

/-!
# Proof of `T_5_ft14_light_stage_readout_v1` (Section 5, v1)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Metric Matrix Filter
open scoped Topology

private theorem ft14sa_jetLift_zero (M : ℕ) (a : JetAlgebra M) : jetLift M a 0 = residue M a := by
  show (coefficientPolynomial M a).eval 0 = residue M a
  conv_rhs => rw [← coefficientPolynomial_represents M a]
  rw [residue_mk]

private theorem ft14sa_residue_jetTrunc (M : ℕ) (f : ℂ → ℂ) : residue M (jetTrunc M f) = f 0 := by
  unfold jetTrunc jetTruncPoly
  rw [residue_mk, Polynomial.eval_finsetSum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range M,
      (Polynomial.C (ampTaylorCoeff f (k + 1)) * Polynomial.X ^ (k + 1)).eval 0 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (Nat.succ_ne_zero k), mul_zero]
  rw [hrest, zero_add]
  simp [ampTaylorCoeff]

private theorem ft14sa_jetTrunc_congr (M : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    jetTrunc M f = jetTrunc M g := by
  have hc : ∀ n, ampTaylorCoeff f n = ampTaylorCoeff g n := by
    intro n
    show ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n f 0 (fun _ => 1) =
      ((n.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ n g 0 (fun _ => 1)
    rw [(h.iteratedFDeriv ℂ n).eq_of_nhds]
  unfold jetTrunc jetTruncPoly
  simp only [hc]

private theorem ft14sa_jetTrunc_zero (h_hom : T_6_jet_trunc_ring_hom) (M : ℕ) :
    jetTrunc M (fun _ : ℂ => (0 : ℂ)) = 0 := by
  rw [(h_hom M (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) analyticAt_const
    analyticAt_const).2.2 0, map_zero]

private theorem ft14sa_residue_logAction (M : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra M)
    (w : P9Pt) : residue M (generationLogAction M h f w) = 0 := by
  unfold generationLogAction
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [map_mul, map_pow, residue_parameter, zero_pow (by omega), mul_zero]

private theorem ft14sa_residue_pointFromLog (M : ℕ) (h : ℕ → P9Pt → ℂ) (i j : K5Chart)
    (z : P9Pt) (q : Fin 5) :
    residue M (generationPointFromLog M h i j z q) = k5Transition i j z q := by
  unfold generationPointFromLog
  rw [map_sum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range M,
      residue M (algebraMap ℂ (JetAlgebra M) (((-1 : ℂ) ^ (k + 1)) / ((k + 1).factorial : ℂ)) *
        ((generationLogAction M h)^[k + 1]) (fun w => algebraMap ℂ _ (w q))
          (k5Transition i j z)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_mul, Function.iterate_succ_apply', ft14sa_residue_logAction, mul_zero]
  rw [hrest, zero_add, Function.iterate_zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, map_one, one_mul]
  simpa using (residue M).commutes (k5Transition i j z q)

private theorem ft14sa_stage_point_residue (h_coc : T_5_flat_charts_cocycle)
    {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r : ℝ} (hP : IsGenerationPresentation P)
    (hfin : IsFiniteContactStage C)
    (hind : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog (N + 1) (C.logCoeff i j) i j z q)
    (hdir : 1 < r) (hann : FT4OverlapInAnnulus C r) :
    (∀ i j, ∀ z ∈ C.overlap i j, z ∈ k5Overlap i j) ∧
    ∀ i j, ∀ z ∈ C.overlap i j, ft4PolyTransition C.point 0 i j z = k5Transition i j z := by
  have hov : ∀ i j, ∀ z ∈ C.overlap i j, z ∈ k5Overlap i j := by
    intro i j z hz
    obtain ⟨a2, a4⟩ := hann i j z hz
    have hr0 : (0 : ℝ) < r⁻¹ := inv_pos.2 (by linarith)
    exact ⟨fun hne1 => norm_pos_iff.1 (hr0.trans (a4 hne1)),
      fun hne2 => norm_pos_iff.1 (hr0.trans (a2 hne2))⟩
  refine ⟨hov, fun i j z hz => ?_⟩
  obtain ⟨-, hopen, hdiag, -, -, hinv, -⟩ := hfin
  have hres_eq : ∀ u : P9Pt, ft4PolyTransition C.point 0 i j u =
      fun q => residue (N + 1) (C.point i j u q) :=
    fun u => funext fun q => ft14sa_jetLift_zero (N + 1) _
  rw [hres_eq z]
  by_cases hij : i = j
  · subst hij
    funext q
    have hzq : z ∈ C.chart i := (hopen i i).2 hz
    rw [(hdiag i).2 z hzq q]
    have htr : k5Transition i i z = z := by
      unfold k5Transition
      simp
    rw [htr]
    simpa using (residue (N + 1)).commutes (z q)
  · by_cases hpi : P.independent i j
    · funext q
      rw [hind i j hpi z hz q]
      exact ft14sa_residue_pointFromLog (N + 1) (C.logCoeff i j) i j z q
    · have hpji : P.independent j i := (hP.2.2.1 j i (Ne.symm hij)).2 hpi
      let w : P9Pt := fun q => residue (N + 1) (C.point i j z q)
      obtain ⟨hw_ov, hcomp⟩ := hinv i j z hz
      have hji : k5Transition j i w = z := by
        funext q
        have hcq := congrArg (residue (N + 1)) (hcomp q)
        have hL : residue (N + 1) (generationPointComp (N + 1) (C.point j i)
            (C.point i j) z q) = k5Transition j i w q := by
          unfold generationPointComp
          rw [ft14sa_residue_jetTrunc]
          have hw' : (fun s => jetLift (N + 1) (C.point i j z s) 0) = w :=
            funext fun s => ft14sa_jetLift_zero (N + 1) _
          rw [hw', ft14sa_jetLift_zero, hind j i hpji w hw_ov q]
          exact ft14sa_residue_pointFromLog (N + 1) (C.logCoeff j i) j i w q
        have hR : residue (N + 1) (algebraMap ℂ (JetAlgebra (N + 1)) (z q)) = z q := by
          simpa using (residue (N + 1)).commutes (z q)
        exact hL.symm.trans (hcq.trans hR)
      have hcoc := (h_coc.2.1 j i w (hov j i w hw_ov)).2
      rw [hji] at hcoc
      exact hcoc.symm

private theorem ft14sa_jetLift_eq_sum (h_jcb : T_5_jet_coeff_basic)
    (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  exact (h_jcb M).2.2.1 a k hk

private theorem ft14sa_polyLift_analyticAt_any
    (h_osg : T_holo_osgood) (h_jcb : T_5_jet_coeff_basic)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {M : ℕ} (f : E → JetAlgebra M)
    (hf : JetHolomorphicOn M f U) (ε₀ : ℂ) {z : E} (hz : z ∈ U) :
    AnalyticAt ℂ (fun p : ℂ × E => jetLift M (f p.2) p.1) (ε₀, z) := by
  have e : (fun p : ℂ × E => jetLift M (f p.2) p.1) =
      fun p => ∑ l ∈ Finset.range (M + 1), jetCoeff M (f p.2) l * p.1 ^ l :=
    funext fun p => ft14sa_jetLift_eq_sum h_jcb M (f p.2) p.1
  rw [e]
  refine Finset.analyticAt_fun_sum (f := fun l (p : ℂ × E) => jetCoeff M (f p.2) l * p.1 ^ l)
    (Finset.range (M + 1)) fun l _ => ?_
  have hc : AnalyticAt ℂ (fun w : E => jetCoeff M (f w) l) z :=
    h_osg E U (fun w => jetCoeff M (f w) l) hU (hf l) z hz
  have h1 : AnalyticAt ℂ (fun p : ℂ × E => jetCoeff M (f p.2) l) (ε₀, z) :=
    AnalyticAt.comp (g := fun w : E => jetCoeff M (f w) l) (f := fun p : ℂ × E => p.2) hc
      analyticAt_snd
  have h2 : AnalyticAt ℂ (fun p : ℂ × E => p.1 ^ l) (ε₀, z) := analyticAt_fst.pow l
  exact h1.mul h2

private theorem ft14sa_polyLift_diffOn
    (h_osg : T_holo_osgood) (h_jcb : T_5_jet_coeff_basic)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {M : ℕ} (f : E → JetAlgebra M)
    (hf : JetHolomorphicOn M f U) :
    DifferentiableOn ℂ (fun p : ℂ × E => jetLift M (f p.2) p.1) (Set.univ ×ˢ U) :=
  fun p hp =>
    (ft14sa_polyLift_analyticAt_any h_osg h_jcb hU f hf p.1 hp.2).differentiableAt.differentiableWithinAt

private theorem ft14sa_partial_eq {P E : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : P × E → ℂ) (q : P × E) (hG : DifferentiableAt ℂ G q) (w : E) :
    fderiv ℂ (fun y => G (q.1, y)) q.2 w = fderiv ℂ G q (0, w) := by
  have h : HasFDerivAt (fun y => G (q.1, y))
      ((fderiv ℂ G q).comp (ContinuousLinearMap.inr ℂ P E)) q.2 :=
    hG.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
  rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

private theorem ft14sa_cov_diff (h_part : T_holo_partial_differentiable)
    {P E : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (G : P × E → ℂ) {D : Set (P × E)} (hD : IsOpen D) (hG : DifferentiableOn ℂ G D) (w : E) :
    DifferentiableOn ℂ (fun q : P × E => fderiv ℂ (fun y => G (q.1, y)) q.2 w) D :=
  (h_part (P × E) D G ((0 : P), w) hD hG).congr fun q hq =>
    ft14sa_partial_eq G q (hG.differentiableAt (hD.mem_nhds hq)) w

private theorem ft14sa_grid_norm_le_one (j : Fin 9) :
    ‖(![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun m => by
    fin_cases j <;> fin_cases m <;> norm_num [nineDirectionGrid]

private theorem ft14sa_nineCovectors_analyticAt
    (h_osg : T_holo_osgood) (h_part : T_holo_partial_differentiable) (h_jcb : T_5_jet_coeff_basic)
    {M : ℕ} (g : MPt → K5Dir → JetAlgebra M)
    {r_pt r_dir : ℝ} (hdir : 1 < r_dir)
    (hg : JetHolomorphicOn M (fun p : MPt × K5Dir => g p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    {y : MPt} (hy : y ∈ ball (0 : MPt) r_pt) (j : Fin 9) (i : Fin 4) :
    AnalyticAt ℂ (fun b : ℂ × MPt =>
      nineSpinEntries (nineGraphCovectors (fun x q => jetLift M (g x q) b.1) b.2 j) i) (0, y) := by
  let qj : K5Dir := ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]
  have hqj : qj ∈ ball (0 : K5Dir) r_dir :=
    mem_ball_zero_iff.2 ((ft14sa_grid_norm_le_one j).trans_lt hdir)
  have hG : DifferentiableOn ℂ (fun b : ℂ × MPt => jetLift M (g b.2 qj) b.1)
      (Set.univ ×ˢ ball (0 : MPt) r_pt) := by
    have hfull := ft14sa_polyLift_diffOn h_osg h_jcb (isOpen_ball.prod isOpen_ball)
      (fun p : MPt × K5Dir => g p.1 p.2) hg
    exact hfull.comp
      (differentiable_fst.prodMk (differentiable_snd.prodMk (differentiable_const qj))).differentiableOn
      fun b hb => Set.mk_mem_prod (Set.mem_univ _) (Set.mk_mem_prod hb.2 hqj)
  have hD : IsOpen ((Set.univ : Set ℂ) ×ˢ ball (0 : MPt) r_pt) := isOpen_univ.prod isOpen_ball
  have hcov : ∀ a : Index, AnalyticAt ℂ
      (fun b : ℂ × MPt => fderiv ℂ (fun x => jetLift M (g x qj) b.1) b.2 (Pi.single a 1)) (0, y) :=
    fun a => h_osg (ℂ × MPt) _ _ hD (ft14sa_cov_diff h_part _ hD hG (Pi.single a 1)) (0, y)
      (Set.mk_mem_prod (Set.mem_univ _) hy)
  fin_cases i
  · exact hcov (0, 0)
  · exact hcov (1, 0)
  · exact hcov (0, 1)
  · exact hcov (1, 1)

private theorem ft14sa_fderiv_flat (i : K5Chart) (q : K5Dir) (x : MPt) :
    fderiv ℂ (fun y => ft2FlatScalar i y q) x = ft2ScalarCLM i q := by
  have e : (fun y => ft2FlatScalar i y q) = ⇑(ft2ScalarCLM i q) :=
    funext fun y => by simp [ft2ScalarCLM, ft2FlatScalar]
  rw [e]
  exact (ft2ScalarCLM i q).fderiv

private theorem ft14sa_flat_covectors (x : MPt) (j : Fin 9) (i : Fin 4) :
    nineSpinEntries (nineGraphCovectors (ft2FlatScalar (false, false)) x j) i =
      algebraMap ℚ ℂ (nineFlatCovectors j i) := by
  have hspin : ∀ u : ℂ × ℂ, nineSpinEntries (fun b =>
      fderiv ℂ (fun y => ft2FlatScalar (false, false) y ![u.1, u.2]) x (Pi.single b 1)) =
      ![1, u.1, u.2, u.1 * u.2] := by
    intro u
    simp only [ft14sa_fderiv_flat]
    funext l
    fin_cases l <;> simp [nineSpinEntries, ft2ScalarCLM, p1Hat, p1Other]
  refine (congrFun (hspin (nineDirectionGrid j)) i).trans ?_
  fin_cases j <;> fin_cases i <;> simp [nineDirectionGrid, nineFlatCovectors]

private theorem ft14sa_fderiv_shift {h : MPt → ℂ} {x y : MPt} (hh : DifferentiableAt ℂ h (x + y)) :
    fderiv ℂ (fun x' => h (x' + y)) x = fderiv ℂ h (x + y) := by
  have h1 : HasFDerivAt (fun x' : MPt => x' + y) (ContinuousLinearMap.id ℂ MPt) x :=
    (hasFDerivAt_id x).add_const y
  have h2 := hh.hasFDerivAt.comp x h1
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h2.fderiv

private theorem ft14sa_unpack_transpose (u : Fin 10 → ℂ) : (trialUnpack u)ᵀ = trialUnpack u := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

private theorem ft14sa_aux_transpose (f : ℂ → MPt → K5Dir → ℂ) (ε : ℂ) (x : MPt) :
    (trialMetricOfGraph f ε x)ᵀ = trialMetricOfGraph f ε x := by
  show ((trialUnpack (trialNineDirectionCoefficients f (ε, x)))⁻¹)ᵀ =
    (trialUnpack (trialNineDirectionCoefficients f (ε, x)))⁻¹
  rw [Matrix.transpose_nonsing_inv, ft14sa_unpack_transpose]

private theorem ft14sa_metric_det : FixedTangent.metric.det ≠ 0 := by
  have h := congrArg Matrix.det metric_mul_self
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem ft14sa_nine_at_point
    (h_tm : T_5_moser_trial_metric_v1)
    (h_osg : T_holo_osgood) (h_part : T_holo_partial_differentiable)
    (h_jcb : T_5_jet_coeff_basic) (h_hom : T_6_jet_trunc_ring_hom)
    {M : ℕ} (g : MPt → K5Dir → JetAlgebra M)
    {r_pt r_dir : ℝ} (hdir : 1 < r_dir)
    (hg : JetHolomorphicOn M (fun p : MPt × K5Dir => g p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (hflat : ∀ y ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue M (g y q) = ft2FlatScalar (false, false) y q)
    {y : MPt} (hy : y ∈ ball (0 : MPt) r_pt) :
    let f : ℂ → MPt → K5Dir → ℂ := fun ε x q => jetLift M (g x q) ε
    trialMetricOfGraph f 0 y = FixedTangent.metric ∧
    (∀ a b : Index, AnalyticAt ℂ (fun q : ℂ × MPt => trialMetricOfGraph f q.1 q.2 a b) (0, y)) ∧
    jetTrunc M (fun ε => ∑ a : Index, ∑ b : Index,
        FixedTangent.metric a b * (trialMetricOfGraph f ε y)⁻¹ a b) =
      jetTrunc M (fun _ => (4 : ℂ)) ∧
    ∀ (u v : ℂ), u ∈ ({-1, 0, 1} : Set ℂ) → v ∈ ({-1, 0, 1} : Set ℂ) →
      jetTrunc M (fun ε =>
        dotProduct (fun b => fderiv ℂ (fun x => f ε x ![u, v]) y (Pi.single b 1))
          ((trialMetricOfGraph f ε y)⁻¹.mulVec
            (fun b => fderiv ℂ (fun x => f ε x ![u, v]) y (Pi.single b 1)))) = 0 := by
  intro f
  have hdiff_q : ∀ ε : ℂ, ∀ q : K5Dir, q ∈ ball (0 : K5Dir) r_dir →
      ∀ x ∈ ball (0 : MPt) r_pt, DifferentiableAt ℂ (fun x' => f ε x' q) x := by
    intro ε q hq x hx
    have hA := ft14sa_polyLift_analyticAt_any h_osg h_jcb (isOpen_ball.prod isOpen_ball)
      (fun p : MPt × K5Dir => g p.1 p.2) hg ε (Set.mk_mem_prod hx hq)
    exact DifferentiableAt.comp (g := fun p : ℂ × MPt × K5Dir => jetLift M (g p.2.1 p.2.2) p.1)
      (f := fun x' : MPt => (ε, x', q)) x hA.differentiableAt
      ((differentiableAt_const ε).prodMk (differentiableAt_id.prodMk (differentiableAt_const q)))
  have hdiff_g : ∀ ε : ℂ, ∀ j : Fin 9, ∀ x ∈ ball (0 : MPt) r_pt,
      DifferentiableAt ℂ (fun x' => f ε x' ![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2]) x := fun ε j x hx =>
    hdiff_q ε _ (mem_ball_zero_iff.2 ((ft14sa_grid_norm_le_one j).trans_lt hdir)) x hx
  let fy : ℂ → MPt → K5Dir → ℂ := fun ε x q => f ε (x + y) q
  have hshift_eq : ∀ ε : ℂ, ∀ x : MPt, x + y ∈ ball (0 : MPt) r_pt →
      trialMetricOfGraph fy ε x = trialMetricOfGraph f ε (x + y) := by
    intro ε x hxy
    have hsys : trialNineDirectionSystem fy (ε, x) = trialNineDirectionSystem f (ε, x + y) := by
      unfold trialNineDirectionSystem
      congr 1
      funext j
      congr 1
      funext a
      show fderiv ℂ (fun x' => f ε (x' + y) ![(nineDirectionGrid (K := ℂ) j).1,
          (nineDirectionGrid (K := ℂ) j).2]) x (Pi.single a 1) =
        fderiv ℂ (fun x' => f ε x' ![(nineDirectionGrid (K := ℂ) j).1,
          (nineDirectionGrid (K := ℂ) j).2]) (x + y) (Pi.single a 1)
      rw [ft14sa_fderiv_shift (hdiff_g ε j (x + y) hxy)]
    unfold trialMetricOfGraph trialNineDirectionCoefficients
    rw [hsys]
  have hcov_shift : ∀ ε : ℂ, ∀ x : MPt, x + y ∈ ball (0 : MPt) r_pt → ∀ j i,
      nineSpinEntries (nineGraphCovectors (fy ε) x j) i =
        nineSpinEntries (nineGraphCovectors (f ε) (x + y) j) i := by
    intro ε x hxy j i
    congr 1
    funext a
    show fderiv ℂ (fun x' => f ε (x' + y) ![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2]) x (Pi.single a 1) =
      fderiv ℂ (fun x' => f ε x' ![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2]) (x + y) (Pi.single a 1)
    rw [ft14sa_fderiv_shift (hdiff_g ε j (x + y) hxy)]
  have hhol_y : ∀ j i, AnalyticAt ℂ (fun b : ℂ × MPt =>
      nineSpinEntries (nineGraphCovectors (fy b.1) b.2 j) i) (0, 0) := by
    intro j i
    have hA0 := ft14sa_nineCovectors_analyticAt h_osg h_part h_jcb g hdir hg hy j i
    have hcomp : AnalyticAt ℂ (fun b : ℂ × MPt =>
        nineSpinEntries (nineGraphCovectors (f b.1) (b.2 + y) j) i) (0, 0) :=
      AnalyticAt.comp (g := fun b : ℂ × MPt => nineSpinEntries (nineGraphCovectors (f b.1) b.2 j) i)
        (f := fun b : ℂ × MPt => (b.1, b.2 + y))
        (by simpa only [zero_add] using hA0)
        (analyticAt_fst.prod (analyticAt_snd.add analyticAt_const))
    have hev : (fun b : ℂ × MPt => nineSpinEntries (nineGraphCovectors (f b.1) (b.2 + y) j) i)
        =ᶠ[𝓝 ((0 : ℂ), (0 : MPt))]
        fun b : ℂ × MPt => nineSpinEntries (nineGraphCovectors (fy b.1) b.2 j) i := by
      have hopen : IsOpen {b : ℂ × MPt | b.2 + y ∈ ball (0 : MPt) r_pt} :=
        isOpen_ball.preimage (continuous_snd.add continuous_const)
      have hmem : ((0 : ℂ), (0 : MPt)) ∈ {b : ℂ × MPt | b.2 + y ∈ ball (0 : MPt) r_pt} := by
        show (0 : MPt) + y ∈ ball (0 : MPt) r_pt
        rwa [zero_add]
      exact Filter.eventually_of_mem (hopen.mem_nhds hmem) fun b hb => (hcov_shift b.1 b.2 hb j i).symm
    exact hcomp.congr hev
  have hflat_y : ∀ j i, nineSpinEntries (nineGraphCovectors (fy 0) 0 j) i =
      algebraMap ℚ ℂ (nineFlatCovectors j i) := by
    intro j i
    rw [hcov_shift 0 0 (by simpa only [zero_add] using hy) j i, zero_add]
    have hxq : (fun x' => f 0 x' ![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2]) =ᶠ[𝓝 y]
        fun x' => ft2FlatScalar (false, false) x' ![(nineDirectionGrid (K := ℂ) j).1,
          (nineDirectionGrid (K := ℂ) j).2] := by
      filter_upwards [isOpen_ball.mem_nhds hy] with x' hx'
      show jetLift M (g x' _) 0 = _
      rw [ft14sa_jetLift_zero, hflat x' hx']
    have heq_cov : nineGraphCovectors (f 0) y j =
        nineGraphCovectors (ft2FlatScalar (false, false)) y j := by
      funext a
      show fderiv ℂ (fun x' => f 0 x' _) y (Pi.single a 1) =
        fderiv ℂ (fun x' => ft2FlatScalar (false, false) x' _) y (Pi.single a 1)
      rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hxq]
    rw [heq_cov]
    exact ft14sa_flat_covectors y j i
  obtain ⟨hval, hAy, r_loc, hr_loc, hNine_loc⟩ := h_tm fy hhol_y hflat_y
  have hshift0 : ∀ ε : ℂ, trialMetricOfGraph fy ε 0 = trialMetricOfGraph f ε y := by
    intro ε
    have h := hshift_eq ε 0 (by simpa only [zero_add] using hy)
    rwa [zero_add] at h
  refine ⟨(hshift0 0).symm.trans hval, fun a b => ?_, ?_, fun u v hu hv => ?_⟩
  · have hcomp : AnalyticAt ℂ (fun q : ℂ × MPt => trialMetricOfGraph fy q.1 (q.2 - y) a b) (0, y) :=
      AnalyticAt.comp (g := fun q : ℂ × MPt => trialMetricOfGraph fy q.1 q.2 a b)
        (f := fun q : ℂ × MPt => (q.1, q.2 - y))
        (by simpa only [sub_self] using hAy a b)
        (analyticAt_fst.prod (analyticAt_snd.sub analyticAt_const))
    have hev : (fun q : ℂ × MPt => trialMetricOfGraph fy q.1 (q.2 - y) a b) =ᶠ[𝓝 ((0 : ℂ), y)]
        fun q : ℂ × MPt => trialMetricOfGraph f q.1 q.2 a b := by
      have hopen : IsOpen ((Set.univ : Set ℂ) ×ˢ ball (0 : MPt) r_pt) :=
        isOpen_univ.prod isOpen_ball
      refine Filter.eventually_of_mem (hopen.mem_nhds (Set.mk_mem_prod (Set.mem_univ _) hy))
        fun q hq => ?_
      have hq' := hshift_eq q.1 (q.2 - y) (by simpa only [sub_add_cancel] using hq.2)
      rw [sub_add_cancel] at hq'
      exact congrFun (congrFun hq' a) b
    exact hcomp.congr hev
  · refine ft14sa_jetTrunc_congr M (hNine_loc.mono fun ε hε => ?_)
    have htr := (hε 0 (mem_ball_self hr_loc)).2.1
    rw [hshift0 ε] at htr
    exact htr
  · have hnorm1 : ∀ w : ℂ, w ∈ ({-1, 0, 1} : Set ℂ) → ‖w‖ ≤ 1 := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;> norm_num
    have huv_ball : (![u, v] : K5Dir) ∈ ball (0 : K5Dir) r_dir :=
      mem_ball_zero_iff.2 ((pi_norm_lt_iff (by linarith)).2 fun m => by
        fin_cases m
        · exact (hnorm1 u hu).trans_lt hdir
        · exact (hnorm1 v hv).trans_lt hdir)
    rw [← ft14sa_jetTrunc_zero h_hom M]
    refine ft14sa_jetTrunc_congr M (hNine_loc.mono fun ε hε => ?_)
    have hnull := (hε 0 (mem_ball_self hr_loc)).2.2 u v hu hv
    rw [hshift0 ε] at hnull
    have hfd : (fun b : Index => fderiv ℂ (fun x => fy ε x ![u, v]) 0 (Pi.single b 1)) =
        fun b : Index => fderiv ℂ (fun x => f ε x ![u, v]) y (Pi.single b 1) := by
      funext b
      have hs := ft14sa_fderiv_shift (x := (0 : MPt)) (y := y)
        (hdiff_q ε ![u, v] huv_ball (0 + y) (by simpa only [zero_add] using hy))
      rw [zero_add] at hs
      exact congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single b 1)) hs
    rw [hfd] at hnull
    exact hnull

private theorem ft14sa_auxMetric_ball_regular
    (h_tm : T_5_moser_trial_metric_v1)
    (h_osg : T_holo_osgood) (h_part : T_holo_partial_differentiable)
    (h_jcb : T_5_jet_coeff_basic) (h_hom : T_6_jet_trunc_ring_hom)
    {M : ℕ} (g : MPt → K5Dir → JetAlgebra M)
    {r_pt r_dir r0 : ℝ} (hdir : 1 < r_dir) (hr0_pos : 0 < r0) (hr0_lt : r0 < r_pt)
    (hg : JetHolomorphicOn M (fun p : MPt × K5Dir => g p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir))
    (hflat : ∀ y ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue M (g y q) = ft2FlatScalar (false, false) y q) :
    let f : ℂ → MPt → K5Dir → ℂ := fun ε x q => jetLift M (g x q) ε
    ∃ R0 : ℝ, 0 < R0 ∧
      (∀ a b : Index, DifferentiableOn ℂ (fun q : ℂ × MPt => trialMetricOfGraph f q.1 q.2 a b)
        (ball (0 : ℂ) R0 ×ˢ ball (0 : MPt) r0)) ∧
      (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball (0 : MPt) r0, (trialMetricOfGraph f q.1 q.2).det ≠ 0) ∧
      (∀ q ∈ ball (0 : ℂ) R0 ×ˢ ball (0 : MPt) r0,
        (trialMetricOfGraph f q.1 q.2)ᵀ = trialMetricOfGraph f q.1 q.2) ∧
      ∀ y ∈ ball (0 : MPt) r0, trialMetricOfGraph f 0 y = FixedTangent.metric := by
  intro f
  have hloc : ∀ y ∈ closedBall (0 : MPt) r0, ∃ δ : ℝ, 0 < δ ∧
      ∀ q ∈ ball (0 : ℂ) δ ×ˢ ball y δ,
        (∀ a b : Index, DifferentiableAt ℂ (fun p : ℂ × MPt => trialMetricOfGraph f p.1 p.2 a b) q) ∧
        (trialMetricOfGraph f q.1 q.2).det ≠ 0 := by
    intro y hy
    have hy_ball : y ∈ ball (0 : MPt) r_pt := closedBall_subset_ball hr0_lt hy
    obtain ⟨hval, hAy, -, -⟩ := ft14sa_nine_at_point h_tm h_osg h_part h_jcb h_hom g hdir hg hflat hy_ball
    have hAev : ∀ᶠ q in 𝓝 ((0 : ℂ), y), ∀ a b : Index,
        DifferentiableAt ℂ (fun p : ℂ × MPt => trialMetricOfGraph f p.1 p.2 a b) q :=
      eventually_all.2 fun a => eventually_all.2 fun b =>
        (hAy a b).eventually_analyticAt.mono fun q hq => hq.differentiableAt
    have hdet0 : (trialMetricOfGraph f 0 y).det ≠ 0 := by
      rw [hval]
      exact ft14sa_metric_det
    have hdet_ev : ∀ᶠ q in 𝓝 ((0 : ℂ), y), (trialMetricOfGraph f q.1 q.2).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det (fun p : ℂ × MPt => trialMetricOfGraph f p.1 p.2)
        hAy).continuousAt.eventually_ne hdet0
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hAev.and hdet_ev)
    refine ⟨δ, hδ, fun q hq => hball ?_⟩
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (mem_ball.1 hq.1) (mem_ball.1 hq.2)
  choose δ hδ using fun y : MPt =>
    show ∃ δ : ℝ, y ∈ closedBall (0 : MPt) r0 → 0 < δ ∧
        ∀ q ∈ ball (0 : ℂ) δ ×ˢ ball y δ,
          (∀ a b : Index, DifferentiableAt ℂ (fun p : ℂ × MPt => trialMetricOfGraph f p.1 p.2 a b) q) ∧
          (trialMetricOfGraph f q.1 q.2).det ≠ 0 by
      by_cases hy : y ∈ closedBall (0 : MPt) r0
      · obtain ⟨d, hd, hp⟩ := hloc y hy
        exact ⟨d, fun _ => ⟨hd, hp⟩⟩
      · exact ⟨1, fun h => absurd h hy⟩
  obtain ⟨t, ht_cov⟩ := (isCompact_closedBall (0 : MPt) r0).elim_finite_subcover
    (fun y : closedBall (0 : MPt) r0 => ball y.1 (δ y.1)) (fun _ => isOpen_ball) (fun y hy =>
      Set.mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hδ y hy).1⟩)
  have ht_ne : t.Nonempty := by
    have h0mem : (0 : MPt) ∈ closedBall (0 : MPt) r0 := mem_closedBall_self hr0_pos.le
    obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (ht_cov h0mem)
    obtain ⟨hyt, -⟩ := Set.mem_iUnion.1 hy
    exact ⟨y, hyt⟩
  refine ⟨t.inf' ht_ne (fun y => δ y.1),
    (Finset.lt_inf'_iff ht_ne).2 fun y _ => (hδ y.1 y.2).1,
    ?_, ?_, fun q _ => ft14sa_aux_transpose f q.1 q.2,
    fun y hy => (ft14sa_nine_at_point h_tm h_osg h_part h_jcb h_hom g hdir hg hflat
      (ball_subset_ball hr0_lt.le hy)).1⟩
  · intro a b q hq
    have hq_cl : q.2 ∈ closedBall (0 : MPt) r0 := ball_subset_closedBall hq.2
    obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (ht_cov hq_cl)
    obtain ⟨hyt, hqy⟩ := Set.mem_iUnion.1 hy
    have hle : t.inf' ht_ne (fun y => δ y.1) ≤ δ y.1 := Finset.inf'_le (fun y => δ y.1) hyt
    exact ((hδ y.1 y.2).2 q
      (Set.mk_mem_prod (ball_subset_ball hle hq.1) hqy)).1 a b |>.differentiableWithinAt
  · intro q hq
    have hq_cl : q.2 ∈ closedBall (0 : MPt) r0 := ball_subset_closedBall hq.2
    obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (ht_cov hq_cl)
    obtain ⟨hyt, hqy⟩ := Set.mem_iUnion.1 hy
    have hle : t.inf' ht_ne (fun y => δ y.1) ≤ δ y.1 := Finset.inf'_le (fun y => δ y.1) hyt
    exact ((hδ y.1 y.2).2 q
      (Set.mk_mem_prod (ball_subset_ball hle hq.1) hqy)).2

private theorem ft14sa_sign_norm (i : K5Chart) : ‖ft2Sign i‖ = 1 := by
  unfold ft2Sign
  split_ifs <;> simp

private theorem ft14sa_rayBase_norm_le {δ R' : ℝ} (hδ : 0 < δ) (hR' : 0 ≤ R')
    (i : K5Chart) {z : P9Pt} (hz : z ∈ k5Tube δ R') :
    ‖ft2RayBase i z‖ ≤ (1 + R') * δ := by
  obtain ⟨h0, h1, h3, -, h4⟩ := hz
  have hbound : 0 ≤ (1 + R') * δ := by positivity
  refine (pi_norm_le_iff_of_nonneg hbound).2 fun u => ?_
  have hc0 : ‖z 0 + z 4 * z 3‖ ≤ (1 + R') * δ := by
    calc ‖z 0 + z 4 * z 3‖ ≤ ‖z 0‖ + ‖z 4 * z 3‖ := norm_add_le _ _
      _ = ‖z 0‖ + ‖z 4‖ * ‖z 3‖ := by rw [norm_mul]
      _ ≤ δ + R' * δ := add_le_add h0.le (mul_le_mul h4.le h3.le (norm_nonneg _) hR')
      _ = (1 + R') * δ := by ring
  have hc1 : ‖z 1‖ ≤ (1 + R') * δ := by nlinarith
  have hc2 : ‖-z 3‖ ≤ (1 + R') * δ := by rw [norm_neg]; nlinarith
  have hc3 : ‖(0 : ℂ)‖ ≤ (1 + R') * δ := by rw [norm_zero]; exact hbound
  unfold ft2RayBase ft2Coord
  split_ifs <;> assumption

private theorem ft14sa_rayDir_norm_le {δ R' : ℝ} (hR' : 1 ≤ R')
    (i : K5Chart) {z : P9Pt} (hz : z ∈ k5Tube δ R') :
    ‖ft2RayDir i z‖ ≤ R' ^ 2 := by
  obtain ⟨-, -, -, h2, h4⟩ := hz
  have hR'0 : 0 ≤ R' := by linarith
  have hbound : 0 ≤ R' ^ 2 := by positivity
  unfold ft2RayDir
  rw [norm_smul, ft14sa_sign_norm, one_mul]
  refine (pi_norm_le_iff_of_nonneg hbound).2 fun u => ?_
  have hc0 : ‖z 2 * z 4‖ ≤ R' ^ 2 := by
    rw [norm_mul, sq]
    exact mul_le_mul h2.le h4.le (norm_nonneg _) hR'0
  have hc1 : ‖-z 4‖ ≤ R' ^ 2 := by rw [norm_neg]; nlinarith
  have hc2 : ‖-z 2‖ ≤ R' ^ 2 := by rw [norm_neg]; nlinarith
  have hc3 : ‖(1 : ℂ)‖ ≤ R' ^ 2 := by rw [norm_one]; nlinarith
  unfold ft2Coord
  split_ifs <;> assumption

private theorem ft14_stageChartFit_of_tube_proof (h_coc : T_5_flat_charts_cocycle)
    {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir δ R' : ℝ}
    (hP : IsGenerationPresentation P) (hfin : IsFiniteContactStage C)
    (hind : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog (N + 1) (C.logCoeff i j) i j z q)
    (hdir : 1 < r_dir) (hann : FT4OverlapInAnnulus C r_dir)
    (hδ : 0 < δ) (hR' : 1 < R') (hR'le : R' ≤ r_dir)
    (htube : ∀ i, C.chart i ⊆ k5Tube δ R')
    (hfit : (1 + R') * δ + 2 * ((2 + R') * δ) * R' ^ 2 < r_pt) :
    FT14LightStageChartFit C r_pt r_dir ((2 + R') * δ) := by
  have hρ0 : 0 < (2 + R') * δ := by positivity
  refine ⟨hρ0, fun i z hz => ?_, fun i j z hz => ?_⟩
  · have hzt := htube i hz
    refine ⟨lt_of_lt_of_le hzt.2.2.2.1 hR'le, lt_of_lt_of_le hzt.2.2.2.2 hR'le, ?_⟩
    have hb := ft14sa_rayBase_norm_le hδ (by linarith) i hzt
    have hd := ft14sa_rayDir_norm_le hR'.le i hzt
    have hmul : 2 * ((2 + R') * δ) * ‖ft2RayDir i z‖ ≤ 2 * ((2 + R') * δ) * R' ^ 2 :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    linarith
  · have hφ0 := (ft14sa_stage_point_residue h_coc C hP hfin hind hdir hann).2 i j z hz
    have hw_ov : k5Transition i j z ∈ C.overlap j i := by
      have hres : (fun q => residue (N + 1) (C.point i j z q)) = k5Transition i j z := by
        rw [← hφ0]
        funext q
        exact (ft14sa_jetLift_zero (N + 1) _).symm
      rw [← hres]
      exact (hfin.2.2.2.2.2.1 i j z hz).1
    have hwt : k5Transition i j z ∈ k5Tube δ R' := htube j ((hfin.2.1 j i).2 hw_ov)
    have hhit_eq : ft2HitTime i j z =
        ft2Sign i * ft2RayBase j (k5Transition i j z) (p1Other i.2, p1Other i.1) := by
      unfold ft2HitTime ft2RayPoint
      simp only [zero_smul, add_zero]
    rw [hhit_eq, norm_mul, ft14sa_sign_norm, one_mul]
    have hle := (norm_le_pi_norm (ft2RayBase j (k5Transition i j z))
      (p1Other i.2, p1Other i.1)).trans (ft14sa_rayBase_norm_le hδ (by linarith) j hwt)
    linarith

private theorem ft14_lightStageReadoutSpec_proof
    (h_wire : T_5_ft14_stage_ray_wire_v1)
    (h_tm : T_5_moser_trial_metric_v1)
    (h_osg : T_holo_osgood) (h_part : T_holo_partial_differentiable)
    (h_jcb : T_5_jet_coeff_basic) (h_hom : T_6_jet_trunc_ring_hom) :
    FT14LightStageReadoutSpec := by
  intro N P C r_pt r_dir ρ₀ d B hP hGraph hDen hBun
  obtain ⟨hfin, hind, hr_pt, hdir, hlaw, hann, hhol, hflat, heik, hfit⟩ := hGraph
  let fNorth : ℂ → MPt → K5Dir → ℂ := fun e => ft4GraphLift C.graph e (false, false)
  refine h_wire C (trialMetricOfGraph fNorth) (ft5RawOfAux fNorth d) d B.c B.G B.H B.I B.Y B.T
    hP hfin hind hr_pt hdir hlaw hann hhol hflat heik hfit hDen hBun ?_ ?_ ?_ ?_
  · intro r0 hr0_pos hr0_lt
    exact ft14sa_auxMetric_ball_regular h_tm h_osg h_part h_jcb h_hom (C.graph (false, false))
      hdir hr0_pos hr0_lt (hhol (false, false)) (hflat (false, false))
  · intro x hx
    obtain ⟨hval, hAuxA, htr, hnull⟩ := ft14sa_nine_at_point h_tm h_osg h_part h_jcb h_hom
      (C.graph (false, false)) hdir (hhol (false, false)) (hflat (false, false)) hx
    obtain ⟨hdA, hd0, -⟩ := hDen x hx
    have hdet : (trialMetricOfGraph fNorth 0 x).det ≠ 0 := by
      have hval' : trialMetricOfGraph fNorth 0 x = FixedTangent.metric := hval
      rw [hval']
      exact ft14sa_metric_det
    have hRawA : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => ft5RawOfAux fNorth d p.1 p.2 a b)
        (0, x) := by
      intro a b
      show AnalyticAt ℂ (fun p : ℂ × MPt => ((d p.1 p.2 ^ 2)⁻¹ : ℂ) *
        trialMetricOfGraph fNorth p.1 p.2 a b) (0, x)
      exact ((hdA.pow 2).inv (pow_ne_zero 2 hd0)).mul (hAuxA a b)
    have hDenSq : ∀ a b : Index, jetTrunc (N + 1) (fun ε => trialMetricOfGraph fNorth ε x a b) =
        jetTrunc (N + 1) (fun ε => d ε x ^ 2 * ft5RawOfAux fNorth d ε x a b) := by
      intro a b
      have hdε : AnalyticAt ℂ (fun ε => d ε x) 0 :=
        AnalyticAt.comp (g := fun p : ℂ × MPt => d p.1 p.2) (f := fun ε : ℂ => (ε, x)) hdA
          (analyticAt_id.prod analyticAt_const)
      refine ft14sa_jetTrunc_congr (N + 1) ?_
      filter_upwards [hdε.continuousAt.eventually_ne hd0] with ε hε
      show trialMetricOfGraph fNorth ε x a b =
        d ε x ^ 2 * (((d ε x ^ 2)⁻¹ : ℂ) * trialMetricOfGraph fNorth ε x a b)
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hε), one_mul]
    exact ⟨hdet, hAuxA, hRawA, htr, hnull, hDenSq⟩
  · intro ε x a b
    show ((d ε x ^ 2)⁻¹ : ℂ) * trialMetricOfGraph fNorth ε x a b =
      ((d ε x ^ 2)⁻¹ : ℂ) * trialMetricOfGraph fNorth ε x b a
    have hsym := congrFun (congrFun (ft14sa_aux_transpose fNorth ε x) b) a
    rw [Matrix.transpose_apply] at hsym
    rw [hsym]
  · intro x hx hd1
    have haux0 : trialMetricOfGraph fNorth 0 x = FixedTangent.metric :=
      (ft14sa_nine_at_point h_tm h_osg h_part h_jcb h_hom (C.graph (false, false)) hdir
        (hhol (false, false)) (hflat (false, false)) hx).1
    show ((d 0 x ^ 2)⁻¹ : ℂ) • trialMetricOfGraph fNorth 0 x = FixedTangent.metric
    rw [hd1, inv_one, one_smul, haux0]

theorem S_5_ft14_light_stage_readout_v1_v1
    (h_wire : T_5_ft14_stage_ray_wire_v1)
    (h_tm : T_5_moser_trial_metric_v1)
    (h_osg : T_holo_osgood)
    (h_part : T_holo_partial_differentiable)
    (h_jcb : T_5_jet_coeff_basic)
    (h_coc : T_5_flat_charts_cocycle)
    (h_hom : T_6_jet_trunc_ring_hom) :
    T_5_ft14_light_stage_readout_v1 :=
  ⟨ft14_lightStageReadoutSpec_proof h_wire h_tm h_osg h_part h_jcb h_hom,
   ft14_stageChartFit_of_tube_proof h_coc⟩

end ProjectiveTwistorEinsteinGerms.Cards
