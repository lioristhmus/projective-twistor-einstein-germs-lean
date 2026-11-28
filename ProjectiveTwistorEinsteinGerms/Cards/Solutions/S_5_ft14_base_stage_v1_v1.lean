module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_base_stage_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_flat_transition_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_5_trial_raw_record_bound

/-!
# Proof of `T_5_ft14_base_stage_v1` (Section 5, v1)
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric
open scoped Topology

private class BaseStageHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_flat_charts_cocycle [BaseStageHyp T_5_flat_charts_cocycle] : T_5_flat_charts_cocycle := BaseStageHyp.out
private abbrev C_5_flat_charts_contact [BaseStageHyp T_5_flat_charts_contact] : T_5_flat_charts_contact := BaseStageHyp.out
private abbrev C_5_jet_coeff_basic [BaseStageHyp T_5_jet_coeff_basic] : T_5_jet_coeff_basic := BaseStageHyp.out
private abbrev C_5_1_flat_transition_analytic_at [BaseStageHyp T_5_1_flat_transition_analytic_at] : T_5_1_flat_transition_analytic_at := BaseStageHyp.out
private abbrev C_c_5_trial_raw_record_bound [BaseStageHyp T_c_5_trial_raw_record_bound] : T_c_5_trial_raw_record_bound := BaseStageHyp.out

private theorem ft2_jet0 (f : ℂ → ℂ) : jetTrunc 0 f = algebraMap ℂ (JetAlgebra 0) (f 0) := by
  unfold jetTrunc jetTruncPoly ampTaylorCoeff
  simp [AdjoinRoot.algebraMap_eq]


private theorem ft2_param0 : parameter 0 = 0 := by
  have h := parameter_pow_succ 0
  rwa [zero_add, pow_one] at h



private theorem ft2_metric_det : FixedTangent.metric.det ≠ 0 := by
  have h := congrArg Matrix.det metric_mul_self
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h


private theorem ft2_metric_inv : FixedTangent.metric⁻¹ = FixedTangent.metric :=
  Matrix.inv_eq_right_inv metric_mul_self


private theorem ft2_connection_flat (inv : MetricField) (x : MPt) (b c m : Index) :
    connection (fun _ => FixedTangent.metric) inv x b c m = 0 := by
  simp [connection, metricFirst, CoordinateCurvature.lowerConnection, coordPartial]
  exact congrFun (Matrix.mulVec_zero (inv x)) m


private theorem ft2_curvature_flat (inv : MetricField) (x : MPt) (a b c d : Index) :
    curvature (fun _ => FixedTangent.metric) inv x a b c d = 0 := by
  simp [curvature, raisedCurvature, ft2_connection_flat, coordPartial]


private theorem ft2_ricci_flat (x : MPt) (a b : Index) :
    generationRicci (fun _ => FixedTangent.metric) x a b = 0 := by
  simp [generationRicci, WaveMetricGeometry.ricci, ft2_curvature_flat]


private theorem ft2_record_flat [BaseStageHyp T_c_5_trial_raw_record_bound] (r a₁ j : ℕ) :
    residuePlusComp r (germPlusRecord 0 (fun _ => FixedTangent.metric) r) a₁ j = 0 ∧
      residueMinusComp r (germMinusRecord 0 (fun _ => FixedTangent.metric) r) a₁ j = 0 := by
  have h := C_c_5_trial_raw_record_bound (fun _ => FixedTangent.metric) 0 1 0 0 0 one_pos
    le_rfl le_rfl (by simp) (fun _ _ _ _ => analyticAt_const) (fun _ _ => ft2_metric_det)
    (fun _ _ _ => by
      rw [ActualFullRiemannJets.riemannJet_zero]
      simp [ActualFullRiemannJets.riemannField, ft2_curvature_flat])
    (fun _ _ _ _ _ => by rw [ft2_connection_flat]; simp) r a₁ j
  norm_num at h
  exact h



private theorem ft2FlatScalar_jet (i : K5Chart) (x : MPt) (q : K5Dir) :
    let a := x (p1Hat i.2, p1Hat i.1)
    let b := x (p1Other i.2, p1Hat i.1)
    let c := x (p1Hat i.2, p1Other i.1)
    let d := x (p1Other i.2, p1Other i.1)
    k5Jet1 (ft2FlatScalar i x) q = ![a + q 1 * c, b + q 1 * d, q 0, -(c + q 0 * d), q 1] := by
  intro a b c d
  let π₀ := (ContinuousLinearMap.proj 0 : K5Dir →L[ℂ] ℂ)
  let π₁ := (ContinuousLinearMap.proj 1 : K5Dir →L[ℂ] ℂ)
  have h := (((hasFDerivAt_const (𝕜 := ℂ) a q).add (π₀.hasFDerivAt.mul_const b)).add
    (π₁.hasFDerivAt.mul_const c)).add ((π₀.hasFDerivAt.mul π₁.hasFDerivAt).mul_const d)
  unfold k5Jet1
  change _ = _
  have eqd : fderiv ℂ (ft2FlatScalar i x) q = _ := h.fderiv
  rw [eqd]
  funext l
  fin_cases l <;> simp [ft2FlatScalar, π₀, π₁, a, b, c, d] <;> ring


private theorem ft2FlatScalar_jet' (i : K5Chart) (x : MPt) (q : K5Dir) :
    k5Jet1 (ft2FlatScalar i x) q =
      ![x (p1Hat i.2, p1Hat i.1) + q 1 * x (p1Hat i.2, p1Other i.1),
        x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1), q 0,
        -(x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1)), q 1] :=
  ft2FlatScalar_jet i x q


private theorem ft2_change (i j : K5Chart) (x : MPt) (q : K5Dir)
    (valid : k5Jet1 (ft2FlatScalar i x) q ∈ k5Overlap i j) :
    k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) =
      k5Jet1 (ft2FlatScalar j x) ![if i.2 = j.2 then q 0 else (q 0)⁻¹,
        if i.1 = j.1 then q 1 else (q 1)⁻¹] := by
  obtain ⟨i1, i2⟩ := i
  obtain ⟨j1, j2⟩ := j
  obtain ⟨h₁, h₀⟩ := valid
  rw [ft2FlatScalar_jet, ft2FlatScalar_jet]
  cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;>
    simp_all [k5Jet1, k5Transition, k5FlipPi, k5FlipKappa, p1Hat, p1Other]
  all_goals repeat' apply And.intro
  all_goals field_simp [*]
  all_goals ring


private theorem ft2_graph_action (i j : K5Chart) (x : MPt) (q : K5Dir)
    (h : k5Jet1 (ft2FlatScalar i x) q ∈ k5Overlap i j) :
    k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) =
      k5Jet1 (ft2FlatScalar j x) (k5DirProj (k5Transition i j) (ft2FlatScalar i x) q) := by
  simp only [k5DirProj]
  rw [ft2_change i j x q h]
  rfl


private theorem ft2Coord_hh (i : K5Chart) (a b c d : ℂ) :
    ft2Coord i a b c d (p1Hat i.2, p1Hat i.1) = a := by
  simp [ft2Coord]


private theorem ft2Coord_oh (i : K5Chart) (a b c d : ℂ) :
    ft2Coord i a b c d (p1Other i.2, p1Hat i.1) = b := by
  rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2Coord, p1Hat, p1Other]


private theorem ft2Coord_ho (i : K5Chart) (a b c d : ℂ) :
    ft2Coord i a b c d (p1Hat i.2, p1Other i.1) = c := by
  rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2Coord, p1Hat, p1Other]


private theorem ft2Coord_oo (i : K5Chart) (a b c d : ℂ) :
    ft2Coord i a b c d (p1Other i.2, p1Other i.1) = d := by
  rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2Coord, p1Hat, p1Other]


private theorem ft2Coord_eta (i : K5Chart) (x : MPt) :
    ft2Coord i (x (p1Hat i.2, p1Hat i.1)) (x (p1Other i.2, p1Hat i.1))
      (x (p1Hat i.2, p1Other i.1)) (x (p1Other i.2, p1Other i.1)) = x := by
  funext u
  obtain ⟨α, β⟩ := u
  rcases i with ⟨_ | _, _ | _⟩ <;> fin_cases α <;> fin_cases β <;> simp [ft2Coord, p1Hat, p1Other]


private theorem ft2Sign_mul_self (i : K5Chart) : ft2Sign i * ft2Sign i = 1 := by
  unfold ft2Sign
  split_ifs <;> norm_num


private theorem ft2RayPoint_coord (i : K5Chart) (z : P9Pt) (t : ℂ) :
    ft2RayPoint i z t = ft2Coord i (z 0 + z 4 * z 3 + t * (ft2Sign i * (z 2 * z 4)))
      (z 1 + t * (ft2Sign i * -z 4)) (-z 3 + t * (ft2Sign i * -z 2)) (0 + t * (ft2Sign i * 1)) := by
  funext u
  simp only [ft2RayPoint, ft2RayBase, ft2RayDir, ft2Coord, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  split_ifs <;> ring


private theorem ft2_incidence (i : K5Chart) (z : P9Pt) (t : ℂ) :
    k5Jet1 (ft2FlatScalar i (ft2RayPoint i z t)) ![z 2, z 4] = z := by
  rw [ft2FlatScalar_jet', ft2RayPoint_coord, ft2Coord_hh, ft2Coord_oh, ft2Coord_ho, ft2Coord_oo]
  funext m
  fin_cases m <;> simp <;> ring


private theorem ft2_line (i : K5Chart) (x : MPt) (q : K5Dir) :
    x = ft2RayPoint i (k5Jet1 (ft2FlatScalar i x) q)
      (ft2Sign i * x (p1Other i.2, p1Other i.1)) := by
  have hs := ft2Sign_mul_self i
  have e0 : k5Jet1 (ft2FlatScalar i x) q 0 =
      x (p1Hat i.2, p1Hat i.1) + q 1 * x (p1Hat i.2, p1Other i.1) := by
    rw [ft2FlatScalar_jet']; rfl
  have e1 : k5Jet1 (ft2FlatScalar i x) q 1 =
      x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1) := by
    rw [ft2FlatScalar_jet']; rfl
  have e2 : k5Jet1 (ft2FlatScalar i x) q 2 = q 0 := by
    rw [ft2FlatScalar_jet']; rfl
  have e3 : k5Jet1 (ft2FlatScalar i x) q 3 =
      -(x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1)) := by
    rw [ft2FlatScalar_jet']; rfl
  have e4 : k5Jet1 (ft2FlatScalar i x) q 4 = q 1 := by
    rw [ft2FlatScalar_jet']; rfl
  rw [ft2RayPoint_coord, e0, e1, e2, e3, e4]
  conv_lhs => rw [← ft2Coord_eta i x]
  congr 1
  · linear_combination (-(q 0 * q 1 * x (p1Other i.2, p1Other i.1))) * hs
  · linear_combination (q 1 * x (p1Other i.2, p1Other i.1)) * hs
  · linear_combination (q 0 * x (p1Other i.2, p1Other i.1)) * hs
  · linear_combination (-x (p1Other i.2, p1Other i.1)) * hs


private theorem ft2_overlap_open (i j : K5Chart) : IsOpen (k5Overlap i j) := by
  have part (p : Prop) (v : Fin 5) : IsOpen {z : P9Pt | p → z v ≠ 0} := by
    by_cases h : p
    · simpa only [h, true_implies] using
        (isOpen_ne_fun (continuous_apply v) continuous_const : IsOpen {z : P9Pt | z v ≠ 0})
    · simp [h]
  exact (part (i.1 ≠ j.1) 4).inter (part (i.2 ≠ j.2) 2)


private theorem ft2_hit [BaseStageHyp T_5_flat_charts_cocycle] (i j : K5Chart) (z : P9Pt) (hz : z ∈ k5Overlap i j) :
    ft2RayPoint i z (ft2HitTime i j z) = ft2RayPoint j (k5Transition i j z) 0 := by
  obtain ⟨mem, inv⟩ := C_5_flat_charts_cocycle.2.1 i j z hz
  have hinc := ft2_incidence j (k5Transition i j z) 0
  have hc := ft2_change j i (ft2RayPoint j (k5Transition i j z) 0)
    ![k5Transition i j z 2, k5Transition i j z 4] (by rw [hinc]; exact mem)
  rw [hinc, inv] at hc
  obtain ⟨Q, hQ⟩ : ∃ Q : K5Dir,
      z = k5Jet1 (ft2FlatScalar i (ft2RayPoint j (k5Transition i j z) 0)) Q := ⟨_, hc⟩
  have hl := ft2_line i (ft2RayPoint j (k5Transition i j z) 0) Q
  rw [← hQ] at hl
  exact hl.symm


private theorem ft2ScalarCLM_apply (i : K5Chart) (q : K5Dir) (v : MPt) :
    ft2ScalarCLM i q v = ft2FlatScalar i v q := by
  simp [ft2ScalarCLM, ft2FlatScalar]


private theorem ft2_fderiv_scalar (i : K5Chart) (q : K5Dir) (x : MPt) :
    fderiv ℂ (fun y => ft2FlatScalar i y q) x = ft2ScalarCLM i q := by
  have e : (fun y => ft2FlatScalar i y q) = ⇑(ft2ScalarCLM i q) :=
    funext fun y => (ft2ScalarCLM_apply i q y).symm
  rw [e]
  exact (ft2ScalarCLM i q).fderiv


private theorem ft2_ray_deriv (i : K5Chart) (z : P9Pt) (t : ℂ) :
    deriv (ft2RayPoint i z) t = ft2RayDir i z := by
  have h := ((hasDerivAt_id' t).smul_const (ft2RayDir i z)).const_add (ft2RayBase i z)
  rw [one_smul] at h
  exact h.deriv


private theorem ft2_ray_equation (i : K5Chart) (z : P9Pt) (v : MPt) :
    metricPair FixedTangent.metric (ft2RayDir i z) v = ft2FlatScalar i v ![z 2, z 4] := by
  rcases i with ⟨_ | _, _ | _⟩ <;>
    simp [metricPair, ft2RayDir, ft2Coord, ft2Sign, ft2FlatScalar, dotProduct, Matrix.mulVec,
      Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, epsilonLower, p1Hat,
      p1Other] <;> ring


private theorem ft2_nine_null (x : MPt) (u v : ℂ) :
    dotProduct (fun b => fderiv ℂ (fun y => ft2FlatScalar (false, false) y ![u, v]) x
        (Pi.single b 1))
      (((FixedTangent.metric)⁻¹).mulVec (fun b =>
        fderiv ℂ (fun y => ft2FlatScalar (false, false) y ![u, v]) x (Pi.single b 1))) = 0 := by
  rw [ft2_metric_inv, ft2_fderiv_scalar]
  simp [ft2ScalarCLM_apply, ft2FlatScalar, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
    Fin.sum_univ_two, FixedTangent.metric, epsilonLower, p1Hat, p1Other, Pi.single_apply]
  ring


private theorem ft2_nine_trace :
    (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * ((FixedTangent.metric)⁻¹) a b) = 4 := by
  rw [ft2_metric_inv]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, epsilonLower]



private theorem ft2Fund_det (t : ℂ) : (ft2Fund t).det = 1 := by
  simp [ft2Fund, Matrix.det_fin_two_of]


private theorem ft2_fund_analytic (q r : Fin 2) (w : ℂ × ℂ) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => ft2Fund v.2 q r) w := by
  fin_cases q <;> fin_cases r
  · exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ × ℂ => (1 : ℂ)) w)
  · exact (analyticAt_snd : AnalyticAt ℂ (fun v : ℂ × ℂ => v.2) w)
  · exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ × ℂ => (0 : ℂ)) w)
  · exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ × ℂ => (1 : ℂ)) w)


private theorem ft2_optical (κ : ℂ → ℂ) (hκ : ∀ t, κ t = 0) :
    IsOpticalFundamentalOn Set.univ κ (fun t => ft2Fund t) := by
  refine ⟨isOpen_univ, Set.mem_univ 0, ?_, fun t _ j => ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [ft2Fund]
  · fin_cases j
    · refine ⟨hasDerivAt_const t (1 : ℂ), ?_⟩
      rw [hκ t, zero_mul, neg_zero]
      exact hasDerivAt_const t (0 : ℂ)
    · refine ⟨hasDerivAt_id t, ?_⟩
      rw [hκ t, zero_mul, neg_zero]
      exact hasDerivAt_const t (1 : ℂ)


private theorem ft2_pair_Y : bundleForm (1 : Matrix (Fin 6) (Fin 6) ℂ) ft2I ft2Y = 1 := by
  simp [bundleForm, ft2I, ft2Y, dotProduct, Fin.sum_univ_six]


private theorem ft2_pair_T : bundleForm (1 : Matrix (Fin 6) (Fin 6) ℂ) ft2I ft2T = 0 := by
  simp [bundleForm, ft2I, ft2T, dotProduct, Fin.sum_univ_six]


private theorem ft2_pair_I : bundleForm (1 : Matrix (Fin 6) (Fin 6) ℂ) ft2I ft2I = 0 := by
  simp [bundleForm, ft2I, dotProduct, Fin.sum_univ_six]


private theorem ft2_pair_line (t : ℂ) :
    bundleForm (1 : Matrix (Fin 6) (Fin 6) ℂ) ft2I (ft2Y + t • ft2T) = 1 := by
  simp [bundleForm, ft2I, ft2Y, ft2T, dotProduct, Fin.sum_univ_six]


private theorem ft2_shear_Y (τ : ℂ) : (ft2Shear τ).mulVec (ft2Y + τ • ft2T) = ft2Y := by
  funext a
  fin_cases a <;> simp [ft2Shear, ft2Y, ft2T, Matrix.mulVec, dotProduct, Fin.sum_univ_six]


private theorem ft2_shear_T (τ : ℂ) : (ft2Shear τ).mulVec ft2T = ft2T := by
  funext a
  fin_cases a <;> simp [ft2Shear, ft2T, Matrix.mulVec, dotProduct, Fin.sum_univ_six]


private theorem ft2_deriv_line (t : ℂ) : deriv (fun s : ℂ => ft2Y + s • ft2T) t = ft2T := by
  have h := ((hasDerivAt_id' t).smul_const ft2T).const_add ft2Y
  rw [one_smul] at h
  exact h.deriv



private theorem ft2_state (ε : ℂ) (i : K5Chart) (z : P9Pt) :
    finiteSourceState ft2Lift ε i z = ![1, 0] := by
  funext q
  fin_cases q <;> simp [finiteSourceState, opticalCauchyJet, ft2Lift, Function.comp_def]


private theorem ft2_offset (ε : ℂ) (i : K5Chart) (z : P9Pt) (t : ℂ) :
    sourceReadoutAffineOffset ft2Readout ε i z t = t := by
  simp [sourceReadoutAffineOffset, generationAffineDisplacement, sourceRayDensity, ft2Readout,
    ft2Lift, ft2Fund]


private theorem ft2_position (ε : ℂ) (i : K5Chart) (z : P9Pt) (t : ℂ) :
    sourceReadoutPosition ft2Readout ε i z t = ft2Y + t • ft2T := by
  change ft2Y + sourceReadoutAffineOffset ft2Readout ε i z t • ft2T = _
  rw [ft2_offset]


private theorem ft2_aux_fun (ε : ℂ) (i : K5Chart) (z : P9Pt) :
    (fun t => sourceRayDensity ft2Lift ε i z t • sourceReadoutPosition ft2Readout ε i z t) =
      fun t => ft2Y + t • ft2T := by
  funext t
  rw [ft2_position]
  exact one_smul ℂ _


private theorem ft2_contact [BaseStageHyp T_5_flat_charts_cocycle] [BaseStageHyp T_5_flat_charts_contact] [BaseStageHyp T_5_jet_coeff_basic] : IsFiniteContactStage ft2BaseStage := by
  have h0 (i j : K5Chart) (z : P9Pt) :
      (fun q => residue 0 (ft2BaseStage.point i j z q)) = k5Transition i j z :=
    funext fun d => (residue 0).commutes _
  have lift (c e : ℂ) : jetLift 0 (algebraMap ℂ (JetAlgebra 0) c) e = c := by
    have eq : coefficientPolynomial 0 (algebraMap ℂ (JetAlgebra 0) c) = Polynomial.C c := by
      ext m
      change jetCoeff 0 (algebraMap ℂ _ c) m = _
      rw [(C_5_jet_coeff_basic 0).2.2.2.1]
      simp [Polynomial.coeff_C]
    change (coefficientPolynomial 0 _).eval e = c
    rw [eq, Polynomial.eval_C]
  have comp (i j l : K5Chart) (z : P9Pt) (d : Fin 5) :
      generationPointComp 0 (ft2BaseStage.point j l) (ft2BaseStage.point i j) z d =
        algebraMap ℂ _ (k5Transition j l (k5Transition i j z) d) := by
    change jetTrunc 0 (fun e => jetLift 0 (algebraMap ℂ _
      (k5Transition j l (fun s => jetLift 0 (algebraMap ℂ _ (k5Transition i j z s)) e) d)) e) = _
    simp only [lift, ft2_jet0]
  refine ⟨⟨1, 2, by norm_num, by norm_num, fun _ => Set.subset_univ _⟩,
    fun i j => ⟨ft2_overlap_open i j, Set.subset_univ _⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, fun z _ d => congrArg (algebraMap ℂ (JetAlgebra 0))
      (congrFun (C_5_flat_charts_cocycle.1 i z).2.1 d)⟩
    ext z
    simp [ft2BaseStage, k5Overlap]
  · intro i j z _ _ hz _
    exact hz
  · intro i j d m
    change DifferentiableOn ℂ (fun z => jetCoeff 0 (algebraMap ℂ _ (k5Transition i j z d)) m) _
    simp only [(C_5_jet_coeff_basic 0).2.2.2.1]
    by_cases hm : m = 0
    · simp only [hm, ite_true]
      intro z hz
      exact ((differentiableAt_apply d _).comp z
        (C_5_flat_charts_contact.1 i j z hz).1).differentiableWithinAt
    · simpa only [ite_eq_right hm] using differentiableOn_const (0 : ℂ)
  · intro i j z hz
    obtain ⟨mem, inv⟩ := C_5_flat_charts_cocycle.2.1 i j z hz
    refine ⟨?_, fun d => (comp i j i z d).trans (congrArg (algebraMap ℂ _) (congrFun inv d))⟩
    rw [h0]
    exact mem
  · intro i j l z hz hm
    rw [h0] at hm
    obtain ⟨mem, eq, _⟩ := C_5_flat_charts_cocycle.2.2.1 i j l z hz hm
    exact ⟨mem, fun d => (comp i j l z d).trans (congrArg (algebraMap ℂ _) (congrFun eq d))⟩


private theorem ft2_incidence_readout [BaseStageHyp T_5_flat_charts_cocycle] :
    IsRawIncidenceOpticalReadout ft2BaseStage 1 2 ft2Lift (fun _ _ => Set.univ) := by
  refine ⟨fun _ _ _ _ _ => ?_, fun x _ => ⟨?_, ?_, fun u v _ _ => ?_⟩,
    fun i j x _ q _ hq m => ?_, fun _ _ => ⟨?_, fun _ _ => ?_⟩, fun _ _ _ q => ?_,
    fun i j z hz => ⟨Set.mem_univ _, isPreconnected_univ, fun t _ m => ?_, fun t _ v => ?_,
      fun b => ?_, ?_⟩⟩
  · rw [ft2_jet0]
    rfl
  · exact ft2_metric_det
  · rw [ft2_jet0, ft2_jet0]
    exact congrArg (algebraMap ℂ (JetAlgebra 0)) ft2_nine_trace
  · rw [ft2_jet0]
    rw [show (0 : JetAlgebra 0) = algebraMap ℂ (JetAlgebra 0) 0 from (map_zero _).symm]
    exact congrArg (algebraMap ℂ (JetAlgebra 0)) (ft2_nine_null x u v)
  · rw [ft2_jet0, ft2_jet0]
    exact congrArg (algebraMap ℂ (JetAlgebra 0))
      (congrFun (ft2_graph_action i j x q hq) m)
  · rw [ft2_jet0]
    show (1 : JetAlgebra 0) = algebraMap ℂ (JetAlgebra 0) 1
    rw [map_one]
  · rw [ft2_jet0, ft2_jet0]
    simp [ft2Lift]
  · rw [ft2_jet0, ft2_state]
    fin_cases q <;> simp [ft2BaseStage]
  · rw [ft2_jet0, ft2_jet0]
    exact congrArg (algebraMap ℂ (JetAlgebra 0)) (congrFun (ft2_incidence i z t) m)
  · rw [ft2_jet0, ft2_jet0]
    congr 1
    show metricPair FixedTangent.metric (deriv (ft2RayPoint i z) t) v =
      fderiv ℂ (fun y => ft2FlatScalar i y ![z 2, z 4]) (ft2RayPoint i z t) v
    rw [ft2_ray_deriv, ft2_fderiv_scalar, ft2ScalarCLM_apply, ft2_ray_equation]
  · rw [ft2_jet0, ft2_jet0]
    exact congrArg (algebraMap ℂ (JetAlgebra 0)) (congrFun (ft2_hit i j z hz) b)
  · exact Filter.Eventually.of_forall fun _ => ft2_optical _ (fun _ => by
      simp [ft2Lift, ft2_ricci_flat])


private theorem ft2_source_readout [BaseStageHyp T_5_flat_charts_cocycle] [BaseStageHyp T_5_1_flat_transition_analytic_at] : IsSourceStageReadout ft2BaseStage ft2Readout := by
  refine ⟨one_pos, (by norm_num : (1 : ℝ) < 2), ft2_incidence_readout,
    fun x _ => ⟨(analyticAt_const : AnalyticAt ℂ (fun _ : ℂ × MPt => (1 : ℂ)) (0, x)),
      fun a b => (analyticAt_const :
        AnalyticAt ℂ (fun _ : ℂ × MPt => FixedTangent.metric a b) (0, x))⟩,
    fun i j z hz q => ?_⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · have hT : AnalyticAt ℂ (k5Transition i j) z :=
      C_5_1_flat_transition_analytic_at i j (ft2_overlap_open i j) subset_rfl z hz
    have hq : AnalyticAt ℂ (fun w : P9Pt => w q) (k5Transition i j z) :=
      (ContinuousLinearMap.proj q : P9Pt →L[ℂ] ℂ).analyticAt _
    have hc : AnalyticAt ℂ (fun w : P9Pt => k5Transition i j w q) z :=
      AnalyticAt.comp (g := fun w : P9Pt => w q) (f := k5Transition i j) hq hT
    have hs : AnalyticAt ℂ (fun p : ℂ × P9Pt => p.2) (0, z) := analyticAt_snd
    exact AnalyticAt.comp (g := fun w : P9Pt => k5Transition i j w q)
      (f := fun p : ℂ × P9Pt => p.2) hc hs
  · rw [ft2_jet0]
    rfl


private theorem ft2_finite_optical [BaseStageHyp T_5_flat_charts_cocycle] :
    IsRawFiniteOpticalReadout ft2BaseStage 1 2 ft2Lift (fun _ _ => Set.univ) := by
  refine ⟨ft2_incidence_readout, ?_, fun i j z _ q => ?_⟩
  · rw [ft2_jet0]
    simp [ft2Lift]
  · rw [ft2_jet0]
    have hd : finiteSourceOpticalDefect ft2Lift 0 i j z = 0 := by
      show finiteSourceState ft2Lift 0 j (k5Transition i j z) -
        (!![1, 0; 0, (1 : ℂ)] * ft2Fund (ft2HitTime i j z)).mulVec
          (finiteSourceState ft2Lift 0 i z) = 0
      rw [ft2_state, ft2_state]
      funext m
      fin_cases m <;> simp [ft2Fund]
    rw [hd]
    exact map_zero _


private theorem ft2_tractor (Λ : ℂ) : IsSourceSelectedTractor Λ ft2BaseStage ft2Readout := by
  intro i z _
  dsimp only
  refine ⟨isOpen_univ, isPreconnected_univ, Set.mem_univ 0, ?_, ?_, ?_, ?_, ?_, ?_,
    fun t _ => ⟨?_, fun q r => ft2_fund_analytic q r (0, t), ?_, ?_, fun q => ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [ft2_jet0, ft2_offset, map_zero]
  · rw [ft2_jet0]
    show algebraMap ℂ (JetAlgebra 0) (bundleForm (1 : Matrix (Fin 6) (Fin 6) ℂ) ft2I ft2Y) = 1
    rw [ft2_pair_Y, map_one]
  · rw [ft2_jet0]
    show algebraMap ℂ (JetAlgebra 0) (bundleForm (1 : Matrix (Fin 6) (Fin 6) ℂ) ft2I ft2T) = 0
    rw [ft2_pair_T, map_zero]
  · rw [ft2_jet0, ft2_jet0]
    show algebraMap ℂ (JetAlgebra 0) (bundleForm (1 : Matrix (Fin 6) (Fin 6) ℂ) ft2I ft2I) =
      algebraMap ℂ (JetAlgebra 0) (-(0 * Λ) / 3)
    rw [ft2_pair_I]
    simp
  · rw [ft2_jet0]
    show (1 : JetAlgebra 0) = algebraMap ℂ (JetAlgebra 0)
      (bundleForm (1 : Matrix (Fin 6) (Fin 6) ℂ) ft2I
        (sourceRayDensity ft2Lift 0 i z 0 • sourceReadoutPosition ft2Readout 0 i z 0))
    rw [show sourceRayDensity ft2Lift 0 i z 0 • sourceReadoutPosition ft2Readout 0 i z 0 =
      ft2Y + (0 : ℂ) • ft2T from congrFun (ft2_aux_fun 0 i z) 0, ft2_pair_line, map_one]
  · rw [ft2_jet0]
    show (0 : JetAlgebra 0) = algebraMap ℂ (JetAlgebra 0)
      (bundleForm (1 : Matrix (Fin 6) (Fin 6) ℂ) ft2I (deriv (fun t =>
        sourceRayDensity ft2Lift 0 i z t • sourceReadoutPosition ft2Readout 0 i z t) 0))
    rw [ft2_aux_fun, ft2_deriv_line, ft2_pair_T, map_zero]
  · exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ × ℂ => (1 : ℂ)) (0, t))
  · exact one_ne_zero
  · rw [ft2_jet0]
    show algebraMap ℂ (JetAlgebra 0) (ft2Fund t).det = 1
    rw [ft2Fund_det, map_one]
  · rw [ft2_jet0, ft2_jet0]
    congr 1
    show (ft2Fund t).mulVec (finiteSourceState ft2Lift 0 i z) q =
      opticalCauchyJet (fun _ : ℂ => (1 : ℂ)) t q
    rw [ft2_state]
    fin_cases q <;> simp [ft2Fund, opticalCauchyJet, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [ft2_jet0, ft2_jet0]
    congr 1
    show deriv (sourceReadoutAffineOffset ft2Readout 0 i z) t = ((1 : ℂ))⁻¹ ^ 2
    rw [show sourceReadoutAffineOffset ft2Readout 0 i z = id from funext (ft2_offset 0 i z),
      deriv_id]
    norm_num
  · rw [ft2_jet0, ft2_jet0]
    congr 1
    show bundleForm (1 : Matrix (Fin 6) (Fin 6) ℂ) ft2I
      (sourceRayDensity ft2Lift 0 i z t • sourceReadoutPosition ft2Readout 0 i z t) = (1 : ℂ)
    rw [show sourceRayDensity ft2Lift 0 i z t • sourceReadoutPosition ft2Readout 0 i z t =
      ft2Y + t • ft2T from congrFun (ft2_aux_fun 0 i z) t, ft2_pair_line]
  · rw [ft2_jet0, ft2_jet0]
    congr 1
    show bundleForm (1 : Matrix (Fin 6) (Fin 6) ℂ) ft2I (deriv (fun t =>
        sourceRayDensity ft2Lift 0 i z t • sourceReadoutPosition ft2Readout 0 i z t) t) =
      deriv (fun _ : ℂ => (1 : ℂ)) t
    rw [ft2_aux_fun, ft2_deriv_line, ft2_pair_T, deriv_const]
  · rw [ft2_jet0]
    show algebraMap ℂ (JetAlgebra 0) (bundleForm (1 : Matrix (Fin 6) (Fin 6) ℂ) ft2I
      (deriv (sourceReadoutPosition ft2Readout 0 i z) t)) = 0
    rw [show sourceReadoutPosition ft2Readout 0 i z = fun t => ft2Y + t • ft2T from
      funext (ft2_position 0 i z), ft2_deriv_line, ft2_pair_T, map_zero]


private theorem ft2_affine : IsSourceAffineOverlap ft2BaseStage ft2Readout := by
  intro i j z _
  dsimp only
  refine ⟨?_, fun q => ⟨?_, ?_⟩⟩
  · rw [ft2_jet0, ft2_jet0]
    congr 1
  · rw [ft2_jet0, ft2_jet0]
    congr 1
    show (ft2Shear (ft2HitTime i j z)).mulVec
      (sourceReadoutPosition ft2Readout 0 i z (ft2HitTime i j z)) q = ft2Y q
    rw [ft2_position, ft2_shear_Y]
  · rw [ft2_jet0, ft2_jet0]
    congr 1
    show (ft2Shear (ft2HitTime i j z)).mulVec ft2T q = ((1 : ℂ))⁻¹ * ft2T q
    rw [ft2_shear_T, inv_one, one_mul]


private theorem ft2_corrected [BaseStageHyp T_5_flat_charts_cocycle] [BaseStageHyp T_5_1_flat_transition_analytic_at] [BaseStageHyp T_c_5_trial_raw_record_bound] (Λ : ℂ) (a : OriginalInputRep) :
    IsCorrectedSourceStage Λ a ft2BaseStage ft2Readout := by
  refine ⟨ft2_source_readout, ft2_finite_optical, ft2_tractor Λ, ft2_affine, rfl,
    fun x _ b c => ?_, fun r a₁ j => ⟨?_, ?_⟩⟩
  · rw [ft2_jet0, ft2_jet0]
    show algebraMap ℂ (JetAlgebra 0) (generationRicci (fun _ => FixedTangent.metric) x b c) =
      algebraMap ℂ (JetAlgebra 0) ((0 * Λ) * FixedTangent.metric b c)
    rw [ft2_ricci_flat]
    simp
  · simp only [ft2_jet0, ft2_param0, zero_mul]
    show algebraMap ℂ (JetAlgebra 0)
      (residuePlusComp r (germPlusRecord 0 (fun _ => FixedTangent.metric) r) a₁ j) = 0
    rw [(ft2_record_flat r a₁ j).1, map_zero]
  · simp only [ft2_jet0, ft2_param0, zero_mul]
    show algebraMap ℂ (JetAlgebra 0)
      (residueMinusComp r (germMinusRecord 0 (fun _ => FixedTangent.metric) r) a₁ j) = 0
    rw [(ft2_record_flat r a₁ j).2, map_zero]


private theorem ft2_genIdeal_zero {d : ℕ} (S : Finset (Fin d)) (W : Set (Fin d → ℂ)) (n : ℕ) :
    (0 : (Fin d → ℂ) → ℂ) ∈ k5GenIdeal S W n := by
  induction n with
  | zero =>
    show AnalyticOnNhd ℂ (0 : (Fin d → ℂ) → ℂ) W
    exact fun _ _ => analyticAt_const
  | succ n ih =>
    show ∃ f : Fin d → (Fin d → ℂ) → ℂ, (∀ i ∈ S, f i ∈ k5GenIdeal S W n) ∧
      Set.EqOn 0 (fun x => ∑ i ∈ S, x i * f i x) W
    exact ⟨0, fun _ _ => ih, fun _ _ => by simp⟩


private theorem ft2_zero_gauge (U : Set P9Pt) (hU : IsOpen U) : (0 : P9Pt → ℂ) ∈ k5CubicGauge U := by
  show ∀ x ∈ U, ∃ W : Set P9Pt, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
    (0 : P9Pt → ℂ) ∈ k5GenIdeal k5NormalIdx W 3
  exact fun _ hx => ⟨U, hU, hx, subset_rfl, ft2_genIdeal_zero _ _ 3⟩


private theorem ft2_pointFromLog (h : ℕ → P9Pt → ℂ) (i j : K5Chart) (z : P9Pt) (q : Fin 5) :
    generationPointFromLog 0 h i j z q = algebraMap ℂ (JetAlgebra 0) (k5Transition i j z q) := by
  simp [generationPointFromLog]


private theorem ft2_base_stage [BaseStageHyp T_5_flat_charts_cocycle] [BaseStageHyp T_5_flat_charts_contact] [BaseStageHyp T_5_jet_coeff_basic] [BaseStageHyp T_5_1_flat_transition_analytic_at] [BaseStageHyp T_c_5_trial_raw_record_bound] {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (p : GenerationParam k) : IsSec5BaseStage P a p ft2BaseStage ft2Readout :=
  ⟨⟨ft2_corrected (a.label p) (a.input p), ft2_contact,
    fun i j _ z _ q => (ft2_pointFromLog _ i j z q).symm,
    fun i j _ => ft2_zero_gauge _ (ft2_overlap_open j i)⟩,
    fun _ _ _ _ _ => rfl, fun _ => rfl⟩


private theorem ft2_base_marked :
    (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a₁ b₁ : Index,
      ft2Readout.lift.rawMetric q.1 q.2 a₁ b₁ = ft2Readout.lift.rawMetric q.1 q.2 b₁ a₁) ∧
    ∀ a₁ b₁ : Index, jetTrunc 0 (fun ε => ft2Readout.lift.rawMetric ε 0 a₁ b₁) =
      metricOver (JetAlgebra 0) a₁ b₁ :=
  ⟨Filter.Eventually.of_forall fun _ a₁ b₁ => metric_symmetric a₁ b₁, fun _ _ => by
    rw [ft2_jet0]
    rfl⟩


private theorem ft14b_k5Overlap_open (i j : K5Chart) : IsOpen (k5Overlap i j) := by
  have part (p : Prop) (v : Fin 5) : IsOpen {z : P9Pt | p → z v ≠ 0} := by
    by_cases h : p
    · simpa only [h, true_implies] using
        (isOpen_ne_fun (continuous_apply v) continuous_const : IsOpen {z : P9Pt | z v ≠ 0})
    · simp [h]
  exact (part (i.1 ≠ j.1) 4).inter (part (i.2 ≠ j.2) 2)


private theorem ft14b_flatScalar_analytic (i : K5Chart) (p : ℂ × MPt × K5Dir) :
    AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => ft2FlatScalar i v.2.1 v.2.2) p := by
  have hx : ∀ u : Index, AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => v.2.1 u) p := fun u =>
    AnalyticAt.comp (g := fun x : MPt => x u) (f := fun v : ℂ × MPt × K5Dir => v.2.1)
      ((ContinuousLinearMap.proj u : MPt →L[ℂ] ℂ).analyticAt p.2.1)
      (analyticAt_fst.comp analyticAt_snd)
  have hq : ∀ m : Fin 2, AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => v.2.2 m) p := fun m =>
    AnalyticAt.comp (g := fun q : K5Dir => q m) (f := fun v : ℂ × MPt × K5Dir => v.2.2)
      ((ContinuousLinearMap.proj m : K5Dir →L[ℂ] ℂ).analyticAt p.2.2)
      (analyticAt_snd.comp analyticAt_snd)
  unfold ft2FlatScalar
  exact (((hx _).add ((hq 0).mul (hx _))).add ((hq 1).mul (hx _))).add
    (((hq 0).mul (hq 1)).mul (hx _))


private theorem ft14b_coord_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (i : K5Chart) {a b c d : E → ℂ} {p : E}
    (ha : AnalyticAt ℂ a p) (hb : AnalyticAt ℂ b p)
    (hc : AnalyticAt ℂ c p) (hd : AnalyticAt ℂ d p) (u : Index) :
    AnalyticAt ℂ (fun v => ft2Coord i (a v) (b v) (c v) (d v) u) p := by
  unfold ft2Coord
  split_ifs <;> assumption


private theorem ft14b_rayBase_analytic (i : K5Chart) (u : Index) (z : P9Pt) :
    AnalyticAt ℂ (fun w : P9Pt => ft2RayBase i w u) z := by
  have hz : ∀ m : Fin 5, AnalyticAt ℂ (fun w : P9Pt => w m) z := fun m =>
    (ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt z
  unfold ft2RayBase
  exact ft14b_coord_analytic i ((hz 0).add ((hz 4).mul (hz 3))) (hz 1) (hz 3).neg
    analyticAt_const u


private theorem ft14b_rayDir_analytic (i : K5Chart) (u : Index) (z : P9Pt) :
    AnalyticAt ℂ (fun w : P9Pt => ft2RayDir i w u) z := by
  have hz : ∀ m : Fin 5, AnalyticAt ℂ (fun w : P9Pt => w m) z := fun m =>
    (ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt z
  have h1 : AnalyticAt ℂ (fun w : P9Pt => ft2Coord i (w 2 * w 4) (-w 4) (-w 2) 1 u) z :=
    ft14b_coord_analytic i ((hz 2).mul (hz 4)) (hz 4).neg (hz 2).neg analyticAt_const u
  have heq : (fun w : P9Pt => ft2RayDir i w u) =
      fun w : P9Pt => ft2Sign i * ft2Coord i (w 2 * w 4) (-w 4) (-w 2) 1 u := by
    funext w
    simp only [ft2RayDir, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact (analyticAt_const : AnalyticAt ℂ (fun _ : P9Pt => ft2Sign i) z).mul h1


private theorem ft14b_hitTime_analytic [BaseStageHyp T_5_1_flat_transition_analytic_at] (i j : K5Chart) {z : P9Pt} (hz : z ∈ k5Overlap i j) :
    AnalyticAt ℂ (fun w : P9Pt => ft2HitTime i j w) z := by
  have htr : AnalyticAt ℂ (k5Transition i j) z :=
    C_5_1_flat_transition_analytic_at i j (ft14b_k5Overlap_open i j) subset_rfl z hz
  have hbase : AnalyticAt ℂ (fun w : P9Pt => ft2RayBase j (k5Transition i j w)
      (p1Other i.2, p1Other i.1)) z :=
    AnalyticAt.comp (g := fun w : P9Pt => ft2RayBase j w (p1Other i.2, p1Other i.1))
      (f := k5Transition i j) (ft14b_rayBase_analytic j _ _) htr
  have heq : (fun w : P9Pt => ft2HitTime i j w) =
      fun w => ft2Sign i * ft2RayBase j (k5Transition i j w) (p1Other i.2, p1Other i.1) := by
    funext w
    unfold ft2HitTime ft2RayPoint
    simp only [zero_smul, add_zero]
  rw [heq]
  exact analyticAt_const.mul hbase


private theorem ft2_base_analytic [BaseStageHyp T_5_1_flat_transition_analytic_at] : IsAnalyticSourceReadout ft2BaseStage ft2Readout := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x _ q _
    exact ft14b_flatScalar_analytic i (0, x, q)
  · intro i j x _ q _ _
    exact ft14b_flatScalar_analytic j _
  · intro x _ a b
    exact analyticAt_const
  · intro i z _ t _
    refine ⟨fun b => ?_, analyticAt_const, fun q r => ?_, ft14b_flatScalar_analytic i _,
      fun _ _ => analyticAt_const⟩
    · show AnalyticAt ℂ (fun v : ℂ × ℂ => ft2RayBase i z b + v.2 * ft2RayDir i z b) (0, t)
      exact analyticAt_const.add (analyticAt_snd.mul analyticAt_const)
    · fin_cases q <;> fin_cases r
      · exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ × ℂ => (1 : ℂ)) (0, t))
      · exact (analyticAt_snd : AnalyticAt ℂ (fun v : ℂ × ℂ => v.2) (0, t))
      · exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ × ℂ => (0 : ℂ)) (0, t))
      · exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ × ℂ => (1 : ℂ)) (0, t))
  · intro i z _
    refine ⟨fun b => ?_, analyticAt_const⟩
    have hbase : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => ft2RayBase i v.2.1 b) (0, z, 0) :=
      AnalyticAt.comp (g := fun w : P9Pt => ft2RayBase i w b)
        (f := fun v : ℂ × P9Pt × ℂ => v.2.1) (ft14b_rayBase_analytic i b z)
        (analyticAt_fst.comp analyticAt_snd)
    have hdir : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => ft2RayDir i v.2.1 b) (0, z, 0) :=
      AnalyticAt.comp (g := fun w : P9Pt => ft2RayDir i w b)
        (f := fun v : ℂ × P9Pt × ℂ => v.2.1) (ft14b_rayDir_analytic i b z)
        (analyticAt_fst.comp analyticAt_snd)
    have ht : AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => v.2.2) (0, z, 0) :=
      analyticAt_snd.comp analyticAt_snd
    show AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ =>
        ft2RayBase i v.2.1 b + v.2.2 * ft2RayDir i v.2.1 b) (0, z, 0)
    exact hbase.add (ht.mul hdir)
  · intro i j z hz
    refine ⟨analyticAt_const, analyticAt_const, fun q r => ?_⟩
    show AnalyticAt ℂ (fun v : ℂ × P9Pt => ft2Shear (ft2HitTime i j v.2) q r) (0, z)
    have hhit : AnalyticAt ℂ (fun v : ℂ × P9Pt => ft2HitTime i j v.2) (0, z) :=
      AnalyticAt.comp (g := fun w : P9Pt => ft2HitTime i j w)
        (f := fun v : ℂ × P9Pt => v.2) (ft14b_hitTime_analytic i j hz) analyticAt_snd
    unfold ft2Shear
    by_cases hqr : q = 2 ∧ r = 0
    · have e : (fun v : ℂ × P9Pt => (Matrix.of fun a b =>
          (if a = b then (1 : ℂ) else 0) - (if a = 2 ∧ b = 0 then ft2HitTime i j v.2 else 0)) q r) =
          fun v => (if q = r then (1 : ℂ) else 0) - ft2HitTime i j v.2 := by
        funext v
        simp [hqr]
      rw [e]
      exact analyticAt_const.sub hhit
    · have e : (fun v : ℂ × P9Pt => (Matrix.of fun a b =>
          (if a = b then (1 : ℂ) else 0) - (if a = 2 ∧ b = 0 then ft2HitTime i j v.2 else 0)) q r) =
          fun _ => (if q = r then (1 : ℂ) else 0) - 0 := by
        funext v
        simp [hqr]
      rw [e]
      exact analyticAt_const
  · intro i z _ q
    exact ⟨fun _ => analyticAt_const, analyticAt_const, analyticAt_const, analyticAt_const⟩


private theorem sec5_transcript_exists_of_family_steps_out {k : ℕ} (P : GenerationPresentation)
    (hP : IsGenerationPresentation P) (a : GenerationInput k)
    (J : (N : ℕ) → (GenerationParam k → GenerationStage N × SourceStageReadout) → Prop)
    (Q : (N : ℕ) → GenerationParam k → GenerationStage N → SourceStageReadout →
      Sec5StepOutput N → Prop)
    (base : ∃ S : GenerationParam k → GenerationStage 0 × SourceStageReadout,
      (∀ p ∈ a.base, IsSec5BaseStage P a p (S p).1 (S p).2) ∧ J 0 S)
    (step : ∀ (N : ℕ) (S : GenerationParam k → GenerationStage N × SourceStageReadout),
      (∀ p ∈ a.base, IsSec5StageInvariant P a p (S p).1 (S p).2) → J N S →
      ∃ O : GenerationParam k → Sec5StepOutput N,
        (∀ p ∈ a.base, IsSec5Step P a p (S p).1 (O p) ∧ Q N p (S p).1 (S p).2 (O p)) ∧
        J (N + 1) (fun p => ((O p).next, (O p).nextReadout))) :
    ∃ E : Sec5ExecutionTranscript k,
      HasSec5ExecutionTranscript P a E ∧ HasSec5TranscriptSupplementCore P a E ∧
      (∀ N, J N (fun p => (E.stage N p, E.readout N p))) ∧
      ∀ p ∈ a.base, ∀ N, ∃ O : Sec5StepOutput N, Q N p (E.stage N p) (E.readout N p) O ∧
        O.next = E.stage (N + 1) p ∧ O.nextReadout = E.readout (N + 1) p ∧
        O.zeroLift = E.zeroLift N p ∧ O.trial = E.trial N p ∧
        O.trialReadout = E.trialReadout N p ∧ O.beforeConstant = E.beforeConstant N p ∧
        O.beforeConstantReadout = E.beforeConstantReadout N p := by
  classical
  obtain ⟨S0, hS0, hJ0⟩ := base
  have step' : ∀ (N : ℕ) (S : GenerationParam k → GenerationStage N × SourceStageReadout),
      ∃ O : GenerationParam k → Sec5StepOutput N,
        (∀ p ∈ a.base, IsSec5StageInvariant P a p (S p).1 (S p).2) → J N S →
        (∀ p ∈ a.base, IsSec5Step P a p (S p).1 (O p) ∧ Q N p (S p).1 (S p).2 (O p)) ∧
        J (N + 1) (fun p => ((O p).next, (O p).nextReadout)) := by
    intro N S
    by_cases h : (∀ p ∈ a.base, IsSec5StageInvariant P a p (S p).1 (S p).2) ∧ J N S
    · obtain ⟨O, hO⟩ := step N S h.1 h.2
      exact ⟨O, fun _ _ => hO⟩
    · exact ⟨fun _ => sec5JunkOutput N, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
  choose s hs using step'
  let chain : (N : ℕ) → GenerationParam k → GenerationStage N × SourceStageReadout :=
    fun N => Nat.rec (motive := fun N => GenerationParam k → GenerationStage N × SourceStageReadout)
      S0 (fun N S => fun p => ((s N S p).next, (s N S p).nextReadout)) N
  have inv : ∀ N, (∀ p ∈ a.base, IsSec5StageInvariant P a p (chain N p).1 (chain N p).2) ∧
      J N (chain N) := by
    intro N
    induction N with
    | zero => exact ⟨fun p hp => (hS0 p hp).1, hJ0⟩
    | succ N ih =>
      obtain ⟨hst, hJ⟩ := hs N (chain N) ih.1 ih.2
      exact ⟨fun p hp => (hst p hp).1.1, hJ⟩
  have stp : ∀ N, ∀ p ∈ a.base, IsSec5Step P a p (chain N p).1 (s N (chain N) p) ∧
      Q N p (chain N p).1 (chain N p).2 (s N (chain N) p) :=
    fun N => (hs N (chain N) (inv N).1 (inv N).2).1
  let E : Sec5ExecutionTranscript k :=
    { stage := fun N p => (chain N p).1
      readout := fun N p => (chain N p).2
      zeroLift := fun N p => (s N (chain N) p).zeroLift
      trial := fun N p => (s N (chain N) p).trial
      trialReadout := fun N p => (s N (chain N) p).trialReadout
      beforeConstant := fun N p => (s N (chain N) p).beforeConstant
      beforeConstantReadout := fun N p => (s N (chain N) p).beforeConstantReadout }
  refine ⟨E, ⟨⟨hP.1, hP.2.1, hP.2.2.1, ?_⟩, ?_⟩, ⟨?_, ?_⟩, fun N => (inv N).2, ?_⟩
  · intro p hp
    obtain ⟨_, _, hExtras0⟩ := (stp 0 p hp).1
    obtain ⟨_, _, _, hN0⟩ := hExtras0.2
    obtain ⟨_, hPlus, hMinus⟩ := hN0 rfl
    exact ⟨fun N => ((inv N).1 p hp).2.1, (hS0 p hp).2.1, (hS0 p hp).2.2, hPlus, hMinus,
      fun N => ((inv N).1 p hp).2.2.1, fun N => ((inv N).1 p hp).2.2.2,
      fun N => (stp N p hp).1.2.2.1⟩
  · intro p hp N
    exact ⟨((inv N).1 p hp).1, ((inv (N + 1)).1 p hp).1, (stp N p hp).1.2.1⟩
  · intro p hp N
    obtain ⟨_, hA, hB, hC, _⟩ := (stp N p hp).1.2.2
    exact ⟨hA, hB, hC⟩
  · intro p hp i j hij
    exact ((((stp 0 p hp).1.2.2.2.2.2.2 rfl).1 i j hij))
  · intro p hp N
    exact ⟨s N (chain N) p, (stp N p hp).2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


private theorem isSec5Step_of_parts {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {p : GenerationParam k} {N : ℕ} {previous : GenerationStage N} {O : Sec5StepOutput N}
    (h1 : Sec5StepRepair P a p previous O) (hR : Sec5StepTrialReadout previous O)
    (h3 : Sec5StepTrialCurvature O) (h4 : Sec5StepCorrectedAtlas P a p previous O)
    (h5 : Sec5StepBeforeConstant previous O) (h6 : Sec5StepConstantCorrection a p O)
    (h7 : Sec5StepCauchy previous O) :
    IsSec5Step P a p previous O ∧ IsSec5ReadoutMarked (N + 1) O.nextReadout := by
  obtain ⟨h1a, h1b, h1c, h1d, h1e, h1f, h1g, h1h, h1i, h1j, h1k⟩ := h1
  obtain ⟨hRa, hRb, hRc, hRd, hRe⟩ := hR
  obtain ⟨h3a, h3b, h3c, h3d⟩ := h3
  obtain ⟨h4a, h4b, h4c, h4d, h4e, h4f⟩ := h4
  obtain ⟨h5a, h5b, h5c, h5d, h5e, h5f, h5g⟩ := h5
  obtain ⟨h6a, h6b, h6c, h6d⟩ := h6
  obtain ⟨h7a, h7b⟩ := h7
  exact ⟨⟨⟨h6b, h4c, h4d, h4e⟩,
    ⟨h1a, h1b, hRa, h1c, h1d, h1e, h1f, h1g, fun i => ⟨h1h i, h7a i⟩, hRb, h3a, h3b, h4a,
      h5a, h5b, h5c, h5d, h5e, h5f, h5g, h6a⟩,
    ⟨h1i, h1j, h4b, h7b, h3c, h3d, h6c⟩, hRc, hRd, hRe,
      fun h0 => ⟨h1k h0, (h4f h0).1, (h4f h0).2⟩⟩, h6d⟩


private theorem ft3_step_of_core_parts {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {p : GenerationParam k} {N : ℕ} {previous : GenerationStage N} {O : Sec5StepOutput N}
    (h1 : Sec5StepRepair P a p previous O) (hR : Sec5StepTrialReadout previous O)
    (h3 : Sec5StepTrialCurvature O) (h4 : Sec5StepCorrectedAtlas P a p previous O)
    (h5 : Sec5StepBeforeConstantCore previous O) (h6 : Sec5StepConstantCorrectionCore a p O) :
    IsSec5Step P a p previous (ft3FillStoredFields previous O) ∧
      IsSec5ReadoutMarked (N + 1) (ft3FillStoredFields previous O).nextReadout := by
  obtain ⟨h5a, h5b, h5c, h5d, h5f, h5g⟩ := h5
  obtain ⟨h6b, h6c, h6d⟩ := h6
  exact isSec5Step_of_parts (O := ft3FillStoredFields previous O) h1 hR h3 h4
    ⟨h5a, h5b, h5c, h5d, rfl, h5f, h5g⟩ ⟨rfl, h6b, h6c, h6d⟩
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩


private theorem ft3_core_parts_of_reduced {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {p : GenerationParam k} {N : ℕ} {previous : GenerationStage N} {O : Sec5StepOutput N}
    (h1 : Sec5StepRepair P a p previous O) (hR : Sec5StepTrialReadout previous O)
    (h3 : Sec5StepTrialCurvatureCore O) (h4 : Sec5StepCorrectedAtlasCore P a p previous O)
    (h5 : Sec5StepBeforeConstantCore previous O) (h6 : Sec5StepConstantCorrectionCore a p O) :
    Sec5StepRepair P a p previous (ft3FillOpticalClass O) ∧
      Sec5StepTrialReadout previous (ft3FillOpticalClass O) ∧
      Sec5StepTrialCurvature (ft3FillOpticalClass O) ∧
      Sec5StepCorrectedAtlas P a p previous (ft3FillOpticalClass O) ∧
      Sec5StepBeforeConstantCore previous (ft3FillOpticalClass O) ∧
      Sec5StepConstantCorrectionCore a p (ft3FillOpticalClass O) := by
  obtain ⟨h3a, h3b, h3d⟩ := h3
  exact ⟨h1, hR, ⟨h3a, h3b, fun _ _ => rfl, h3d⟩, h4, h5, h6⟩


private theorem trial_coefficient_record_read (g : ℂ → MetricField) (n r i j : ℕ) :
    residuePlusComp r (trialCoefficientRecord g n r).1 i j = trialPlusCoefficient g n r i j ∧
    residueMinusComp r (trialCoefficientRecord g n r).2 i j = trialMinusCoefficient g n r i j := by
  constructor
  · by_cases h : i ≤ r+4 ∧ j ≤ r
    · simpa only [residuePlusComp,h,and_self,↓reduceDIte,trialCoefficientRecord] using
        Spinor.mixedComponent_inverse ℂ (r+4) r (fun ij => trialPlusCoefficient g n r ij.1 ij.2)
          ⟨i,Nat.lt_succ_of_le h.1⟩ ⟨j,Nat.lt_succ_of_le h.2⟩
    · simp [residuePlusComp,trialPlusCoefficient,h,ampTaylorCoeff]
  · by_cases h : i ≤ r ∧ j ≤ r+4
    · simpa only [residueMinusComp,h,and_self,↓reduceDIte,trialCoefficientRecord] using
        Spinor.mixedComponent_inverse ℂ r (r+4) (fun ij => trialMinusCoefficient g n r ij.1 ij.2)
          ⟨i,Nat.lt_succ_of_le h.1⟩ ⟨j,Nat.lt_succ_of_le h.2⟩
    · simp [residueMinusComp,trialMinusCoefficient,h,ampTaylorCoeff]


private theorem ft3_trialCurvature_of_readout (hS : FT3TrialSchoutenSupply) {N : ℕ}
    {previous : GenerationStage N} {O : Sec5StepOutput N} (hR : Sec5StepTrialReadout previous O) :
    Sec5StepTrialCurvatureCore (ft3FillTrialCurvature O) := by
  obtain ⟨source, _, hjet, hsym, hflat⟩ := hR
  have h := hS N O.trial O.trialReadout source hjet hsym hflat
  exact ⟨fun r a₁ b₁ v => (h (r + 2) (by omega)).1 a₁ b₁ v,
    fun r a₁ j => trial_coefficient_record_read _ (N + 1) (r + 2 - 2) a₁ j,
    fun m hm => (h m hm).2⟩



@[expose] public section

theorem S_5_ft14_base_stage_v1_v1
    (h_coc : T_5_flat_charts_cocycle)
    (h_con : T_5_flat_charts_contact)
    (h_jcb : T_5_jet_coeff_basic)
    (h_fta : T_5_1_flat_transition_analytic_at)
    (h_rec : T_c_5_trial_raw_record_bound) :
    T_5_ft14_base_stage_v1 := by
  have : BaseStageHyp T_5_flat_charts_cocycle := ⟨h_coc⟩
  have : BaseStageHyp T_5_flat_charts_contact := ⟨h_con⟩
  have : BaseStageHyp T_5_jet_coeff_basic := ⟨h_jcb⟩
  have : BaseStageHyp T_5_1_flat_transition_analytic_at := ⟨h_fta⟩
  have : BaseStageHyp T_c_5_trial_raw_record_bound := ⟨h_rec⟩
  exact ⟨fun P a p => ft2_base_stage P a p,
         ft2_base_marked,
         ft2_base_analytic,
         sec5_transcript_exists_of_family_steps_out,
         ft3_step_of_core_parts,
         ft3_core_parts_of_reduced,
         ft3_trialCurvature_of_readout⟩

end

end ProjectiveTwistorEinsteinGerms.Cards
