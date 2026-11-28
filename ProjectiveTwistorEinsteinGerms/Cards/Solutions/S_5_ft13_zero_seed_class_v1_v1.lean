module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_zero_seed_class_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_correction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_5_trial_raw_record_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_linearized_curvature_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_contact_coboundary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_contact_to_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_seed_primitives_v1
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Set Filter
open ActualMetricCovariantSlotCommutator
open scoped Topology BigOperators

private class FT13ZeroSeedCtx : Prop where
  u1 : T_5_flat_charts_cocycle
  u2 : T_5_flat_charts_contact
  u3 : T_5_ideal_calculus
  u4 : T_5_jet_coeff_basic
  u5 : T_5_jet_lift
  u6 : T_5_symbol_correction
  u7 : T_6_amp_coeff_spatial_deriv
  u8 : T_6_jet_coeff_trunc_formula
  u9 : T_6_jet_trunc_lift
  u10 : T_6_jet_trunc_residue
  u11 : T_6_jet_trunc_ring_hom
  u12 : T_6_jet_trunc_truncate
  u13 : T_c_5_trial_raw_record_bound
  u14 : T_holo_osgood
  u15 : T_5_ft14_step_jet_calculus_v1
  u16 : T_5_ft13_linearized_curvature_v1
  u17 : T_5_ft13_contact_coboundary_v1
  u18 : T_5_ft13_contact_to_metric_v1
  u19 : T_5_ft13_seed_primitives_v1

private abbrev C_5_flat_charts_cocycle [h : FT13ZeroSeedCtx] : T_5_flat_charts_cocycle := h.u1
private abbrev C_5_flat_charts_contact [h : FT13ZeroSeedCtx] : T_5_flat_charts_contact := h.u2
private abbrev C_5_ideal_calculus [h : FT13ZeroSeedCtx] : T_5_ideal_calculus := h.u3
private abbrev C_5_jet_coeff_basic [h : FT13ZeroSeedCtx] : T_5_jet_coeff_basic := h.u4
private abbrev C_5_jet_lift [h : FT13ZeroSeedCtx] : T_5_jet_lift := h.u5
private abbrev C_5_symbol_correction [h : FT13ZeroSeedCtx] : T_5_symbol_correction := h.u6
private abbrev C_6_amp_coeff_spatial_deriv [h : FT13ZeroSeedCtx] : T_6_amp_coeff_spatial_deriv := h.u7
private abbrev C_6_jet_coeff_trunc_formula [h : FT13ZeroSeedCtx] : T_6_jet_coeff_trunc_formula := h.u8
private abbrev C_6_jet_trunc_lift [h : FT13ZeroSeedCtx] : T_6_jet_trunc_lift := h.u9
private abbrev C_6_jet_trunc_residue [h : FT13ZeroSeedCtx] : T_6_jet_trunc_residue := h.u10
private abbrev C_6_jet_trunc_ring_hom [h : FT13ZeroSeedCtx] : T_6_jet_trunc_ring_hom := h.u11
private abbrev C_6_jet_trunc_truncate [h : FT13ZeroSeedCtx] : T_6_jet_trunc_truncate := h.u12
private abbrev C_c_5_trial_raw_record_bound [h : FT13ZeroSeedCtx] : T_c_5_trial_raw_record_bound := h.u13
private abbrev C_holo_osgood [h : FT13ZeroSeedCtx] : T_holo_osgood := h.u14
private abbrev ft14_auxMetric_zero_eq_flat [h : FT13ZeroSeedCtx] {N : ℕ} {P : GenerationPresentation} := h.u15.2.2.2.2.2.2.1 (N := N) (P := P)
private abbrev ft13_linearized_curvature_shift [h : FT13ZeroSeedCtx] {U : Set MPt} := h.u16.1 (U := U)
private abbrev ft13_linearized_record_shift [h : FT13ZeroSeedCtx] {U : Set MPt} := h.u16.2.2.2.2.2.1 (U := U)
private abbrev ft13_contact_shift_coboundary [h : FT13ZeroSeedCtx] : T_5_ft13_contact_coboundary_v1 := h.u17
private abbrev ft13_homTaylorPoly_spec [h : FT13ZeroSeedCtx] {f : MPt → ℂ} := h.u18.1 (f := f)
private abbrev ft13_contact_to_metric_of_primitives [h : FT13ZeroSeedCtx] {N m : ℕ} := h.u18.2.1 (N := N) (m := m)
private abbrev ft13_seed_primitives_of_originalInput [h : FT13ZeroSeedCtx] : T_5_ft13_seed_primitives_v1 := h.u19


/-! ## Part 1: Elementary `JetAlgebra 0`/`1` and flat stage helpers -/

private theorem zsc_jetLift_zero [FT13ZeroSeedCtx] (M : ℕ) (a : JetAlgebra M) : jetLift M a 0 = residue M a := by
  have h := C_6_jet_trunc_residue M (jetLift M a)
  rw [C_6_jet_trunc_lift M a] at h
  exact h.symm

private theorem zsc_jetTrunc_const [FT13ZeroSeedCtx] (M : ℕ) (c : ℂ) :
    jetTrunc M (fun _ => c) = algebraMap ℂ (JetAlgebra M) c :=
  (C_6_jet_trunc_ring_hom M (fun _ => c) (fun _ => 0) analyticAt_const analyticAt_const).2.2 c

private theorem zsc_jetTrunc_zero [FT13ZeroSeedCtx] (M : ℕ) :
    jetTrunc M (fun _ => (0 : ℂ)) = 0 := by
  simpa only [map_zero] using zsc_jetTrunc_const M 0

private theorem zsc_jetTrunc_mul [FT13ZeroSeedCtx] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε * g ε) = jetTrunc M f * jetTrunc M g :=
  (C_6_jet_trunc_ring_hom M f g hf hg).2.1

private theorem zsc_jetTrunc_sub [FT13ZeroSeedCtx] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε - g ε) = jetTrunc M f - jetTrunc M g := by
  have hneg : jetTrunc M (fun ε => -g ε) = -jetTrunc M g := by
    have heq : (fun ε => -g ε) = fun ε => (-1 : ℂ) * g ε := funext fun _ => by ring
    rw [heq, zsc_jetTrunc_mul M analyticAt_const hg, zsc_jetTrunc_const, map_neg, map_one,
      neg_one_mul]
  have heq : (fun ε => f ε - g ε) = fun ε => f ε + -g ε := funext fun _ => sub_eq_add_neg _ _
  rw [heq, (C_6_jet_trunc_ring_hom M f (fun ε => -g ε) hf hg.fun_neg).1, hneg, sub_eq_add_neg]

private theorem zsc_hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E} {g : ℂ → F} {f' : E} {g' : F} {t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (f s, g s)) (f', g') t := by
  convert (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt using 1
  apply Prod.ext <;> simp

private theorem zsc_jetCoeff_zero_eq_residue [FT13ZeroSeedCtx] (M : ℕ) (a : JetAlgebra M) :
    jetCoeff M a 0 = residue M a := by
  have h1 := C_6_jet_coeff_trunc_formula M (jetLift M a) 0
  rw [C_6_jet_trunc_lift M a] at h1
  simp only [Nat.zero_le, ↓reduceIte] at h1
  rw [h1]
  simpa [ampTaylorCoeff] using zsc_jetLift_zero M a

private theorem zsc_jetAlgebra_zero_eq [FT13ZeroSeedCtx] {a b : JetAlgebra 0} (h : residue 0 a = residue 0 b) :
    a = b := by
  apply (C_5_jet_coeff_basic 0).2.2.2.2.2
  intro k hk
  have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
  subst hk0
  rw [zsc_jetCoeff_zero_eq_residue, zsc_jetCoeff_zero_eq_residue, h]

private theorem zsc_jetLift_eq_sum [FT13ZeroSeedCtx] (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun k hk => (C_5_jet_coeff_basic M).2.2.1 a k hk

private theorem zsc_jetLift_algebraMap [FT13ZeroSeedCtx] (M : ℕ) (c ε : ℂ) :
    jetLift M (algebraMap ℂ (JetAlgebra M) c) ε = c := by
  rw [zsc_jetLift_eq_sum M, Finset.sum_eq_single 0]
  · rw [(C_5_jet_coeff_basic M).2.2.2.1 c 0]; simp
  · intro l _ hl
    rw [(C_5_jet_coeff_basic M).2.2.2.1 c l]; simp [hl]
  · intro hm; exact absurd (Finset.mem_range.2 (Nat.succ_pos M)) hm

private theorem zsc_p9ContactField_proj (H : P9Pt → ℂ) (d : Fin 5) (w : P9Pt) :
    p9ContactField H (fun u : P9Pt => u d) w = p81ContactVector H w d := by
  have hpd : ∀ m : Fin 5, p9D m (fun u : P9Pt => u d) w = if m = d then 1 else 0 := fun m => by
    unfold p9D
    have hclm : (fun u : P9Pt => u d) = ⇑(ContinuousLinearMap.proj (R := ℂ) d : P9Pt →L[ℂ] ℂ) := rfl
    rw [hclm, ContinuousLinearMap.fderiv]
    simp [Pi.single_apply, eq_comm]
  unfold p9ContactField p81ContactVector
  simp only [hpd]
  fin_cases d <;> simp

private theorem zsc_pointFromLog_one_shift [FT13ZeroSeedCtx] (h : ℕ → P9Pt → ℂ) (i j : K5Chart) (z : P9Pt) (d : Fin 5) :
    generationPointFromLog 1 h i j z d - algebraMap ℂ (JetAlgebra 1) (k5Transition i j z d) =
      -(p81ContactVector (h 1) (k5Transition i j z) d) • highestGenerator 0 := by
  unfold generationPointFromLog
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_mul,
    Function.iterate_zero, id_eq, pow_one, Nat.factorial_one, Function.iterate_one, add_sub_cancel_left]
  unfold generationLogAction
  rw [Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  have hpow2 : parameter 1 ^ (0 + 1 + 1) = 0 := parameter_pow_succ 1
  rw [hpow2, mul_zero, add_zero]
  have hc0 : (fun w : P9Pt => jetCoeff 1 (algebraMap ℂ (JetAlgebra 1) (w d)) 0) = fun w => w d :=
    funext fun w => by rw [(C_5_jet_coeff_basic 1).2.2.2.1 (w d) 0]; simp
  rw [hc0, zsc_p9ContactField_proj (h 1) d (k5Transition i j z)]
  have hhg : highestGenerator 0 = parameter 1 ^ (0 + 1 + 0) := by
    unfold highestGenerator; simp
  rw [hhg, Algebra.smul_def, map_neg, map_neg, map_one]
  ring

private theorem zsc_flatScalar_jet (i : K5Chart) (x : MPt) (q : K5Dir) :
    k5Jet1 (ft2FlatScalar i x) q =
      ![x (p1Hat i.2, p1Hat i.1) + q 1 * x (p1Hat i.2, p1Other i.1),
        x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1), q 0,
        -(x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1)), q 1] := by
  let π₀ := (ContinuousLinearMap.proj (R := ℂ) 0 : K5Dir →L[ℂ] ℂ)
  let π₁ := (ContinuousLinearMap.proj (R := ℂ) 1 : K5Dir →L[ℂ] ℂ)
  have hda := (((hasFDerivAt_const (𝕜 := ℂ) (x (p1Hat i.2, p1Hat i.1)) q).fun_add
    (π₀.hasFDerivAt.mul_const (x (p1Other i.2, p1Hat i.1)))).fun_add
    (π₁.hasFDerivAt.mul_const (x (p1Hat i.2, p1Other i.1)))).fun_add
    ((π₀.hasFDerivAt.fun_mul π₁.hasFDerivAt).mul_const (x (p1Other i.2, p1Other i.1)))
  have heq : fderiv ℂ (ft2FlatScalar i x) q = _ := hda.fderiv
  funext d; unfold k5Jet1; rw [heq]
  fin_cases d <;> simp [ft2FlatScalar, π₀, π₁] <;> ring

private theorem zsc_flat_change (i j : K5Chart) (x : MPt) (q : K5Dir)
    (valid : k5Jet1 (ft2FlatScalar i x) q ∈ k5Overlap i j) :
    k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) =
      k5Jet1 (ft2FlatScalar j x)
        ![if i.2 = j.2 then q 0 else (q 0)⁻¹, if i.1 = j.1 then q 1 else (q 1)⁻¹] := by
  obtain ⟨i1, i2⟩ := i
  obtain ⟨j1, j2⟩ := j
  obtain ⟨h1, h0⟩ := valid
  rw [zsc_flatScalar_jet, zsc_flatScalar_jet]
  cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;>
    simp_all [k5Jet1, k5Transition, k5FlipPi, k5FlipKappa, p1Hat, p1Other]
  all_goals repeat' apply And.intro
  all_goals field_simp [*]
  all_goals ring

private theorem zsc_ampTaylorCoeff_const_mul [FT13ZeroSeedCtx] (c : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (d : ℕ) :
    ampTaylorCoeff (fun t => c * f t) d = c * ampTaylorCoeff f d := by
  have h1 := C_6_jet_coeff_trunc_formula d (fun t => c * f t) d
  rw [zsc_jetTrunc_mul d analyticAt_const hf, zsc_jetTrunc_const, ← Algebra.smul_def,
    (C_5_jet_coeff_basic d).2.1, C_6_jet_coeff_trunc_formula] at h1
  simp only [le_rfl, ↓reduceIte] at h1
  exact h1.symm

private theorem zsc_ampTaylorCoeff_sub [FT13ZeroSeedCtx] {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (d : ℕ) :
    ampTaylorCoeff (fun t => f t - g t) d = ampTaylorCoeff f d - ampTaylorCoeff g d := by
  have h1 := C_6_jet_coeff_trunc_formula d (fun t => f t - g t) d
  rw [zsc_jetTrunc_sub d hf hg, sub_eq_add_neg, (C_5_jet_coeff_basic d).1] at h1
  have hneg : jetCoeff d (-jetTrunc d g) d = -jetCoeff d (jetTrunc d g) d := by
    have h := (C_5_jet_coeff_basic d).2.1 (-1 : ℂ) (jetTrunc d g) d
    simpa only [neg_one_smul, neg_one_mul] using h
  rw [hneg, C_6_jet_coeff_trunc_formula, C_6_jet_coeff_trunc_formula] at h1
  simp only [le_rfl, ↓reduceIte] at h1
  rw [← sub_eq_add_neg] at h1
  exact h1.symm

private theorem zsc_eventually_smul {P : MPt → Prop} (hP : ∀ᶠ y in 𝓝 (0 : MPt), P y) (x : MPt) :
    ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), P (t • x) := by
  have hc : Continuous (fun t : ℂ => t • x) := continuous_id.smul continuous_const
  exact hc.continuousAt.eventually (by change ∀ᶠ y in 𝓝 ((0 : ℂ) • x), P y; rw [zero_smul]; exact hP)

private theorem zsc_ampTaylorCoeff_swap [FT13ZeroSeedCtx] {F : ℂ × MPt → ℂ} (hF : AnalyticAt ℂ F (0, 0))
    (v : MPt) (m : ℕ) :
    ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t : ℂ => F (ε, t • v)) m) 1 =
      ampTaylorCoeff (fun t : ℂ => ampTaylorCoeff (fun ε => F (ε, t • v)) 1) m := by
  let G : ℂ × ℂ → ℂ := fun p => F (p.1, p.2 • v)
  have hG_ana : AnalyticAt ℂ G (0, 0) :=
    AnalyticAt.comp (g := F) (f := fun p : ℂ × ℂ => (p.1, p.2 • v)) (by simpa using hF)
      (analyticAt_fst.prod (analyticAt_snd.fun_smul analyticAt_const))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hG_ana.eventually_analyticAt
  have hG_on : AnalyticOnNhd ℂ G (ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ) := fun p hp => by
    rw [ball_prod_same] at hp; exact hball hp
  have hsd := (C_6_amp_coeff_spatial_deriv ℂ (ball (0 : ℂ) ρ) ρ G isOpen_ball hρ hG_on).2
    1 m 0 (mem_ball_self hρ) (fun _ => (1 : ℂ))
  have hiter_ana : AnalyticAt ℂ (fun ε : ℂ => iteratedFDeriv ℂ m (fun t => G (ε, t)) 0 (fun _ => 1)) 0 := by
    have h1 : ∀ ε ∈ ball (0 : ℂ) ρ,
        iteratedFDeriv ℂ m (fun t => G (ε, t)) 0 (fun _ => 1) =
          (m.factorial : ℂ) * ampTaylorCoeff (fun t => G (ε, t)) m := fun ε _ => by
      show _ = (m.factorial : ℂ) * (((m.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ m (fun t => G (ε, t)) 0 (fun _ => 1))
      have hf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hf, one_mul]
    have hG_swap : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => G (p.2, p.1)) (ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ) :=
      fun p hp => AnalyticAt.comp (g := G) (f := fun q : ℂ × ℂ => (q.2, q.1))
        (hG_on (p.2, p.1) ⟨hp.2, hp.1⟩) (analyticAt_snd.prod analyticAt_fst)
    have ha_t : AnalyticAt ℂ (fun ε => ampTaylorCoeff (fun t => G (ε, t)) m) 0 :=
      (C_6_amp_coeff_spatial_deriv ℂ (ball (0 : ℂ) ρ) ρ (fun p : ℂ × ℂ => G (p.2, p.1))
        isOpen_ball hρ hG_swap).1 m 0 (mem_ball_self hρ)
    exact (analyticAt_const.fun_mul ha_t).congr
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ)) fun ε hε => (h1 ε hε).symm)
  have hL : ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t : ℂ => G (ε, t)) m) 1 =
      ((m.factorial : ℂ))⁻¹ * ampTaylorCoeff (fun ε => iteratedFDeriv ℂ m (fun t => G (ε, t)) 0 (fun _ => 1)) 1 := by
    rw [← zsc_ampTaylorCoeff_const_mul ((m.factorial : ℂ))⁻¹ hiter_ana 1]
    rfl
  have hR : ampTaylorCoeff (fun t : ℂ => ampTaylorCoeff (fun ε => G (ε, t)) 1) m =
      ((m.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ m (fun t => ampTaylorCoeff (fun ε => G (ε, t)) 1) 0 (fun _ => 1) :=
    rfl
  rw [hL, hR, hsd]

private theorem zsc_flat_connection_zero (y : MPt) (p₁ q₁ m₁ : Index) :
    connection (fun _ => FixedTangent.metric)
      (ordinaryMetricInverse (fun _ => FixedTangent.metric)) y p₁ q₁ m₁ = 0 := by
  have hmf : ∀ a d e, metricFirst (fun _ => FixedTangent.metric) y a d e = 0 := fun a d e => by
    unfold metricFirst coordPartial; simp
  simp only [connection, Matrix.mulVec, dotProduct, lowerConnection, hmf, add_zero, sub_self,
    zero_div, mul_zero, Finset.sum_const_zero]

private theorem zsc_flat_curvature_zero (y : MPt) (a₁ b₁ c₁ d₁ : Index) :
    curvature (fun _ => FixedTangent.metric)
      (ordinaryMetricInverse (fun _ => FixedTangent.metric)) y a₁ b₁ c₁ d₁ = 0 := by
  unfold curvature raisedCurvature
  simp only [zsc_flat_connection_zero, coordPartial, deriv_const, sub_self, mul_zero,
    Finset.sum_const_zero, add_zero]

private theorem zsc_flat_traceFreeSchouten_zero (y : MPt) (b c : Index) :
    generationTraceFreeSchouten (fun _ => FixedTangent.metric) y b c = 0 := by
  have hric0 : ∀ i j, generationRicci (fun _ => FixedTangent.metric) y i j = 0 := fun i j => by
    unfold generationRicci WaveMetricGeometry.ricci
    simp only [zsc_flat_curvature_zero, mul_zero, Finset.sum_const_zero]
  unfold generationTraceFreeSchouten generationEinsteinTrace
  simp only [hric0, mul_zero, Finset.sum_const_zero, zero_div, zero_mul, sub_self]

private theorem zsc_traceFreeSchouten_joint_analyticAt {g : ℂ → MetricField}
    (hg : ∀ a b, AnalyticAt ℂ (fun p' : ℂ × MPt => g p'.1 p'.2 a b) (0, 0))
    (hdet0 : (g 0 0).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun p' : ℂ × MPt => generationTraceFreeSchouten (g p'.1) p'.2 b c) (0, 0) := by
  have hinv : ∀ p₁ q₁, AnalyticAt ℂ (fun p' : ℂ × MPt => ordinaryMetricInverse (g p'.1) p'.2 p₁ q₁) (0, 0) :=
    fun p₁ q₁ => AnalyticMatrixInverse.analyticAt_inverse_component (fun p' : ℂ × MPt => g p'.1 p'.2) hg hdet0 p₁ q₁
  have hcp : ∀ (F : ℂ × MPt → ℂ), AnalyticAt ℂ F (0, 0) → ∀ a₁ : Index,
      AnalyticAt ℂ (fun p' : ℂ × MPt => coordPartial a₁ (fun y => F (p'.1, y)) p'.2) (0, 0) :=
    fun F hFa a₁ => by
      have hlin : AnalyticAt ℂ (fun p' : ℂ × MPt => fderiv ℂ F p' ((0 : ℂ), Pi.single a₁ (1 : ℂ))) (0, 0) := by
        let ev : ((ℂ × MPt) →L[ℂ] ℂ) →L[ℂ] ℂ :=
          ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), Pi.single a₁ (1 : ℂ))
        exact (ev.analyticAt (fderiv ℂ F (0, 0))).comp hFa.fderiv
      refine hlin.congr (hFa.eventually_analyticAt.mono fun p' hp' => ?_)
      have hsh : HasDerivAt (fun t : ℂ => (p'.1, shift p'.2 a₁ t)) ((0 : ℂ), Pi.single a₁ 1) 0 := by
        have h1 : shift p'.2 a₁ = fun t => p'.2 + t • Pi.single a₁ (1 : ℂ) := by
          funext t s
          by_cases hs : s = a₁
          · subst hs; simp [shift]
          · simp [shift, hs]
        rw [h1]
        exact zsc_hasDerivAt_prodMk (hasDerivAt_const 0 p'.1)
          (by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a₁ (1 : ℂ) : MPt)).const_add p'.2)
      have h0 : (p'.1, shift p'.2 a₁ 0) = p' := by simp [shift_zero]
      exact (hp'.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hsh h0.symm).deriv.symm
  have hdiv_c : ∀ {F : ℂ × MPt → ℂ}, AnalyticAt ℂ F (0, 0) → ∀ k : ℂ,
      AnalyticAt ℂ (fun p' : ℂ × MPt => F p' / k) (0, 0) := fun hFa k => by
    simpa only [div_eq_mul_inv] using hFa.fun_mul analyticAt_const
  have hconn : ∀ p₁ q₁ m₁, AnalyticAt ℂ (fun p' : ℂ × MPt =>
      connection (g p'.1) (ordinaryMetricInverse (g p'.1)) p'.2 p₁ q₁ m₁) (0, 0) :=
    fun p₁ q₁ m₁ => by
      simp only [connection, Matrix.mulVec, dotProduct, lowerConnection, metricFirst]
      exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        (hinv m₁ n).fun_mul (hdiv_c (((hcp _ (hg q₁ n) p₁).fun_add (hcp _ (hg p₁ n) q₁)).fun_sub
          (hcp _ (hg p₁ q₁) n)) 2)
  have hRic_a : ∀ i j, AnalyticAt ℂ (fun p' : ℂ × MPt => generationRicci (g p'.1) p'.2 i j) (0, 0) :=
    fun i j => by
      unfold generationRicci WaveMetricGeometry.ricci curvature raisedCurvature
      exact Finset.analyticAt_fun_sum Finset.univ fun a₁ _ =>
        Finset.analyticAt_fun_sum Finset.univ fun d₁ _ =>
          (hinv a₁ d₁).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun e₁ _ =>
            (hg d₁ e₁).fun_mul (((hcp _ (hconn i j e₁) a₁).fun_sub (hcp _ (hconn a₁ j e₁) i)).fun_add
              (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
                ((hconn a₁ n e₁).fun_mul (hconn i j n)).fun_sub
                  ((hconn i n e₁).fun_mul (hconn a₁ j n)))))
  have hTr_a : AnalyticAt ℂ (fun p' : ℂ × MPt => generationEinsteinTrace (g p'.1) p'.2) (0, 0) := by
    unfold generationEinsteinTrace
    exact hdiv_c (Finset.analyticAt_fun_sum Finset.univ fun i _ =>
      Finset.analyticAt_fun_sum Finset.univ fun j _ => (hinv i j).fun_mul (hRic_a i j)) 4
  unfold generationTraceFreeSchouten
  exact hdiv_c ((hRic_a b c).fun_sub (hTr_a.fun_mul (hg b c))) 2

/-! ## Part 2: Main theorem (discharges `FT14ZeroSeedClassSpec`) -/

/-- **M4 (`FT14ZeroSeedClassSpec`)**: at stage `N = 0` (`D_trial = 0`), the order-1 seed trial
metric has vanishing combined optical + free-record discrepancy in `D5C (m + 2)` for every `m`. -/
private theorem ft13_zero_seed_class [FT13ZeroSeedCtx] {k : ℕ} (P : GenerationPresentation) (R_guard : ℝ)
    (a : GenerationInput k) (hP : IsGenerationPresentation P) (hRep0 : P.repair 0 = 0)
    (hIn : IsGenerationInput a) :
    ∀ p ∈ a.base, ∀ (C : GenerationStage 0) (R : SourceStageReadout),
      IsFT14MoserStageInvariant P a p C R →
      ∀ (δ r : ℝ) (zeroLift trial : GenerationStage 1)
        (r_pt_t r_dir_t ρ₀_t : ℝ) (T : SourceStageReadout),
        0 < δ → 1 < r → r < R_guard →
        trial.chart = (fun _ => k5Tube δ r) →
        trial.overlap = supplementTubeOverlap δ r →
        (∀ i j m, trial.logCoeff i j m ∈ k5CubicGauge (trial.overlap j i)) →
        Sec5StepRepair P a p C
          ⟨{ trial with trialDefect := 0 }, sec5JunkReadout, zeroLift, trial,
            sec5JunkReadout, sec5JunkStage 1, sec5JunkReadout⟩ →
        FT14LightStageGraphHyp P trial r_pt_t r_dir_t ρ₀_t →
        (∀ x ∈ ball (0 : MPt) r_pt_t, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir_t,
          restriction 0 (trial.graph i x q) = C.graph i x q) →
        (∀ x ∈ ball (0 : MPt) r_pt_t, ∀ a₁ b₁ : Bool,
          trial.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
            algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) →
        let g_trial := ft5RawOfAux (fun e => ft4GraphLift trial.graph e (false, false))
          (ft4LiftedDensity C)
        FT14CanonicalReadoutData { trial with density := fun x => jetCoeffLift 0 (C.density x) }
          r_pt_t r_dir_t ρ₀_t (ft4LiftedDensity C) ft14LightConstBundle T →
        (∀ m, 2 ≤ m →
          ft3TrialSchoutenReadout 0 g_trial m (ft3TrialSchoutenOf 0 g_trial m) ∧
          d5SymbolD m (Submodule.Quotient.mk (ft3TrialSchoutenOf 0 g_trial m) : D5Q m) = 0) →
        ∀ m : ℕ,
          -d5L (m + 2) (Submodule.Quotient.mk (ft3TrialSchoutenOf 0 g_trial (m + 2)) : D5Q (m + 2)) +
            d5Iota (m + 2)
              ((generationPlus (a.input p) m, generationMinus (a.input p) m) -
                trialCoefficientRecord g_trial 1 m) = 0 := by
  intro p hp C R hInv δ r zeroLift trial r_pt_t r_dir_t ρ₀_t T
    hδ hr1 _hrG hTrCh hTrOv hTrCG hRep hGraph_t _hRestr_t _hNorm4_t g_trial hT_can hSchRead m
  have hFin_trial : IsFiniteContactStage trial := hGraph_t.1
  have hrpt : 0 < r_pt_t := hGraph_t.2.2.1
  have hrdir : 1 < r_dir_t := hGraph_t.2.2.2.1
  have hLaw_trial : FT4FiveCoordinateLaw trial trial.graph (ball (0 : MPt) r_pt_t) r_dir_t :=
    hGraph_t.2.2.2.2.1
  have hG_trial_hol := hGraph_t.2.2.2.2.2.2.1
  have hRes_trial := hGraph_t.2.2.2.2.2.2.2.1
  have hEik_trial := hGraph_t.2.2.2.2.2.2.2.2.1
  -- 1. Seed logarithms on the two independent edges `(true, false) → (false, false)` and `(false, true) → (false, false)`
  have hSeed_plus : ∀ w ∈ trial.overlap (false, false) (true, false),
      trial.logCoeff (true, false) (false, false) 1 w = generationInitialPlus (a.input p) w := by
    intro w hw
    have h1 := (hRep.2.2.2.2.2.1 (true, false) (false, false) hP.1 w hw).1
    change trial.logCoeff (true, false) (false, false) 1 w =
      zeroLift.logCoeff (true, false) (false, false) 1 w -
        P.repair 0 (true, false) (false, false) w at h1
    rw [h1, hRep0]
    simp only [Pi.zero_apply, sub_zero]
    exact (hRep.1.2.2.1 rfl).1 w hw
  have hSeed_minus : ∀ w ∈ trial.overlap (false, false) (false, true),
      trial.logCoeff (false, true) (false, false) 1 w = generationInitialMinus (a.input p) w := by
    intro w hw
    have h1 := (hRep.2.2.2.2.2.1 (false, true) (false, false) hP.2.1 w hw).1
    change trial.logCoeff (false, true) (false, false) 1 w =
      zeroLift.logCoeff (false, true) (false, false) 1 w -
        P.repair 0 (false, true) (false, false) w at h1
    rw [h1, hRep0]
    simp only [Pi.zero_apply, sub_zero]
    exact (hRep.1.2.2.1 rfl).2 w hw
  -- 2. On a small ball `ball 0 r₀ ⊆ ball 0 r_pt_t`, `C.density x = 1`, so `ft4LiftedDensity C ε x = 1`
  --    and `g_trial ε x = A_trial ε x`.
  obtain ⟨r₀', hr₀'_pos, hr₀'_den⟩ := Metric.mem_nhds_iff.mp hInv.2.2.1
  let r₀ : ℝ := min r₀' r_pt_t
  have hr₀ : 0 < r₀ := lt_min hr₀'_pos hrpt
  have hr₀_le_pt : r₀ ≤ r_pt_t := min_le_right _ _
  have hDen1 : ∀ x ∈ ball (0 : MPt) r₀, ∀ ε : ℂ, ft4LiftedDensity C ε x = 1 := by
    intro x hx ε
    have hC1 : C.density x = 1 := zsc_jetAlgebra_zero_eq
      ((hr₀'_den (ball_subset_ball (min_le_left _ _) hx)).trans (map_one (residue 0)).symm)
    have hL1 : jetCoeffLift 0 (C.density x) = 1 := by
      rw [hC1]
      apply (C_5_jet_coeff_basic 1).2.2.2.2.2
      intro k _
      rw [(C_5_jet_lift 0).2.1 1 k, show (1 : JetAlgebra 0) = algebraMap ℂ _ 1 from (map_one _).symm,
        show (1 : JetAlgebra 1) = algebraMap ℂ _ 1 from (map_one _).symm,
        (C_5_jet_coeff_basic 0).2.2.2.1 1 k, (C_5_jet_coeff_basic 1).2.2.2.1 1 k]
    change jetLift 1 (jetCoeffLift 0 (C.density x)) ε = 1
    rw [hL1]
    simpa only [map_one] using zsc_jetLift_algebraMap 1 1 ε
  let A_trial := trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false))
  have hg_eq_A : ∀ x ∈ ball (0 : MPt) r₀, ∀ ε : ℂ, g_trial ε x = A_trial ε x := by
    intro x hx ε
    show ((ft4LiftedDensity C ε x ^ 2)⁻¹ : ℂ) • A_trial ε x = A_trial ε x
    rw [hDen1 x hx ε]
    simp
  -- 3. Construct the flat stage `flat1 : GenerationStage 1` sharing `trial.chart` and `trial.overlap`
  let flat1 : GenerationStage 1 :=
    { trial with
      logCoeff := fun _ _ _ _ => 0
      point := fun i j z d => algebraMap ℂ (JetAlgebra 1) (k5Transition i j z d)
      graph := fun i x q => algebraMap ℂ (JetAlgebra 1) (ft2FlatScalar i x q)
      density := fun _ => 1 }
  have hFlat_ov_k5 : ∀ i j, ∀ z ∈ flat1.overlap i j, z ∈ k5Overlap i j := fun i j z hz => by
    change z ∈ trial.overlap i j at hz
    rw [hTrOv] at hz
    exact hz.2.1
  have hFin_flat : IsFiniteContactStage flat1 := by
    refine ⟨hFin_trial.1, hFin_trial.2.1, ?_, hFin_trial.2.2.2.1, ?_, ?_, ?_⟩
    · intro i
      refine ⟨(hFin_trial.2.2.1 i).1, fun z _ q => ?_⟩
      change algebraMap ℂ (JetAlgebra 1) (k5Transition i i z q) = algebraMap ℂ (JetAlgebra 1) (z q)
      rw [(C_5_flat_charts_cocycle.1 i z).2.1]
    · intro i j q l z hz
      by_cases hl : l = 0
      · subst hl
        have heq : (fun w => jetCoeff 1 (flat1.point i j w q) 0) = fun w => k5Transition i j w q :=
          funext fun w => by
            change jetCoeff 1 (algebraMap ℂ (JetAlgebra 1) (k5Transition i j w q)) 0 = _
            rw [(C_5_jet_coeff_basic 1).2.2.2.1]; simp
        rw [heq]
        exact (differentiableAt_pi.1 (C_5_flat_charts_contact.1 i j z (hFlat_ov_k5 i j z hz)).1 q).differentiableWithinAt
      · have heq : (fun w => jetCoeff 1 (flat1.point i j w q) l) = fun _ => (0 : ℂ) :=
          funext fun w => by
            change jetCoeff 1 (algebraMap ℂ (JetAlgebra 1) (k5Transition i j w q)) l = 0
            rw [(C_5_jet_coeff_basic 1).2.2.2.1]; simp [hl]
        rw [heq]
        exact differentiableWithinAt_const 0
    · intro i j z hz
      have hres : (fun q => residue 1 (flat1.point i j z q)) = k5Transition i j z :=
        funext fun q => by
          change residue 1 (algebraMap ℂ (JetAlgebra 1) (k5Transition i j z q)) = _
          exact AlgHom.commutes (residue 1) (k5Transition i j z q)
      have hz_s : z ∈ supplementTubeOverlap δ r i j := by
        change z ∈ trial.overlap i j at hz; rwa [hTrOv] at hz
      have hback := C_5_flat_charts_cocycle.2.1 i j z hz_s.2.1
      refine ⟨?_, fun q => ?_⟩
      · rw [hres]
        change k5Transition i j z ∈ trial.overlap j i
        rw [hTrOv]
        exact ⟨hz_s.2.2, hback.1, hback.2.symm ▸ hz_s.1⟩
      · unfold generationPointComp
        have hfun : (fun ε => jetLift 1 (flat1.point j i (fun s => jetLift 1 (flat1.point i j z s) ε) q) ε) =
            fun _ => z q := funext fun ε => by
          have hs : (fun s => jetLift 1 (flat1.point i j z s) ε) = k5Transition i j z :=
            funext fun s => zsc_jetLift_algebraMap 1 (k5Transition i j z s) ε
          rw [hs]
          change jetLift 1 (algebraMap ℂ (JetAlgebra 1) (k5Transition j i (k5Transition i j z) q)) ε = z q
          rw [zsc_jetLift_algebraMap, hback.2]
        rw [hfun, zsc_jetTrunc_const]
    · intro i j l z hz_ij hres_jl
      have hres : (fun q => residue 1 (flat1.point i j z q)) = k5Transition i j z :=
        funext fun q => AlgHom.commutes (residue 1) (k5Transition i j z q)
      rw [hres] at hres_jl
      have hz_s : z ∈ supplementTubeOverlap δ r i j := by
        change z ∈ trial.overlap i j at hz_ij; rwa [hTrOv] at hz_ij
      have hw_s : k5Transition i j z ∈ supplementTubeOverlap δ r j l := by
        change k5Transition i j z ∈ trial.overlap j l at hres_jl; rwa [hTrOv] at hres_jl
      have hcoc := C_5_flat_charts_cocycle.2.2.1 i j l z hz_s.2.1 hw_s.2.1
      refine ⟨?_, fun q => ?_⟩
      · change z ∈ trial.overlap i l
        rw [hTrOv]
        exact ⟨hz_s.1, hcoc.1, hcoc.2.1 ▸ hw_s.2.2⟩
      · unfold generationPointComp
        have hfun : (fun ε => jetLift 1 (flat1.point j l (fun s => jetLift 1 (flat1.point i j z s) ε) q) ε) =
            fun _ => k5Transition i l z q := funext fun ε => by
          have hs : (fun s => jetLift 1 (flat1.point i j z s) ε) = k5Transition i j z :=
            funext fun s => zsc_jetLift_algebraMap 1 (k5Transition i j z s) ε
          rw [hs]
          change jetLift 1 (algebraMap ℂ (JetAlgebra 1) (k5Transition j l (k5Transition i j z) q)) ε = _
          rw [zsc_jetLift_algebraMap, hcoc.2.1]
        rw [hfun, zsc_jetTrunc_const]
  have hLaw_flat : FT4FiveCoordinateLaw flat1 flat1.graph (ball (0 : MPt) r_pt_t) r_dir_t := by
    intro x _hx σ τ p hp d
    have hpt : ∀ ε, ft4PolyTransition flat1.point ε σ.swap τ.swap = k5Transition σ.swap τ.swap :=
      fun ε => funext fun w => funext fun s => zsc_jetLift_algebraMap 1 (k5Transition σ.swap τ.swap w s) ε
    have hgr : ∀ ε ch, ft4GraphLift flat1.graph ε ch x = ft2FlatScalar ch x :=
      fun ε ch => funext fun q => zsc_jetLift_algebraMap 1 (ft2FlatScalar ch x q) ε
    have hvalid : k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] ∈ k5Overlap σ.swap τ.swap := by
      have hrdir0 : 0 < r_dir_t := zero_lt_one.trans hrdir
      have hz2 : k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] 2 = p.1 := rfl
      have hz4 : k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] 4 = p.2 := rfl
      exact ⟨fun h1 => by
          rw [hz4]
          exact norm_ne_zero_iff.mp ((inv_pos.mpr hrdir0).trans (hp.2.2 (by simpa [Prod.swap] using h1))).ne',
        fun h2 => by
          rw [hz2]
          exact norm_ne_zero_iff.mp ((inv_pos.mpr hrdir0).trans (hp.1.2 (by simpa [Prod.swap] using h2))).ne'⟩
    have heq_f : (fun ε => ft4PolyTransition flat1.point ε σ.swap τ.swap
          (k5Jet1 (ft4GraphLift flat1.graph ε σ.swap x) ![p.1, p.2]) d) =
        fun ε => k5Jet1 (ft4GraphLift flat1.graph ε τ.swap x)
          (k5DirProj (ft4PolyTransition flat1.point ε σ.swap τ.swap)
            (ft4GraphLift flat1.graph ε σ.swap x) ![p.1, p.2]) d := funext fun ε => by
      rw [hpt ε, hgr ε σ.swap, hgr ε τ.swap]
      have hc := zsc_flat_change σ.swap τ.swap x ![p.1, p.2] hvalid
      have hd : k5DirProj (k5Transition σ.swap τ.swap) (ft2FlatScalar σ.swap x) ![p.1, p.2] =
          ![if σ.swap.2 = τ.swap.2 then p.1 else p.1⁻¹, if σ.swap.1 = τ.swap.1 then p.2 else p.2⁻¹] := by
        simp only [k5DirProj]
        rw [hc]
        rfl
      rw [hd]
      exact congrFun hc d
    rw [heq_f]
  have hG_flat_hol : ∀ i, JetHolomorphicOn 1 (fun p : MPt × K5Dir => flat1.graph i p.1 p.2)
      (ball (0 : MPt) r_pt_t ×ˢ ball (0 : K5Dir) r_dir_t) := by
    intro i l
    by_cases hl : l = 0
    · subst hl
      have heq : (fun p : MPt × K5Dir => jetCoeff 1 (flat1.graph i p.1 p.2) 0) =
          fun p => ft2FlatScalar i p.1 p.2 := funext fun p => by
        change jetCoeff 1 (algebraMap ℂ (JetAlgebra 1) (ft2FlatScalar i p.1 p.2)) 0 = _
        rw [(C_5_jet_coeff_basic 1).2.2.2.1]; simp
      rw [heq]
      intro p _
      have hprM : ∀ u : Index, DifferentiableAt ℂ (fun q : MPt × K5Dir => q.1 u) p := fun u =>
        ((ContinuousLinearMap.proj (R := ℂ) u : MPt →L[ℂ] ℂ).differentiableAt.comp p differentiableAt_fst)
      have hprD : ∀ s : Fin 2, DifferentiableAt ℂ (fun q : MPt × K5Dir => q.2 s) p := fun s =>
        ((ContinuousLinearMap.proj (R := ℂ) s : K5Dir →L[ℂ] ℂ).differentiableAt.comp p differentiableAt_snd)
      unfold ft2FlatScalar
      exact ((((hprM _).add ((hprD 0).mul (hprM _))).add ((hprD 1).mul (hprM _))).add
        (((hprD 0).mul (hprD 1)).mul (hprM _))).differentiableWithinAt
    · have heq : (fun p : MPt × K5Dir => jetCoeff 1 (flat1.graph i p.1 p.2) l) = fun _ => (0 : ℂ) :=
        funext fun p => by
          change jetCoeff 1 (algebraMap ℂ (JetAlgebra 1) (ft2FlatScalar i p.1 p.2)) l = 0
          rw [(C_5_jet_coeff_basic 1).2.2.2.1]; simp [hl]
      rw [heq]; exact differentiableOn_const 0
  have hRes_flat : ∀ i, ∀ x ∈ ball (0 : MPt) r_pt_t, ∀ q : K5Dir,
      residue 1 (flat1.graph i x q) = ft2FlatScalar i x q := fun i x _ q =>
    AlgHom.commutes (residue 1) (ft2FlatScalar i x q)
  have hRestr_G : ∀ x ∈ ball (0 : MPt) r_pt_t, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir_t,
      restriction 0 (trial.graph i x q) = restriction 0 (flat1.graph i x q) := fun x hx i q _ => by
    apply zsc_jetAlgebra_zero_eq
    have h1 : residue 0 (restriction 0 (trial.graph i x q)) = residue 1 (trial.graph i x q) := by
      have htr := C_6_jet_trunc_truncate 0 1 (Nat.zero_le 1) (jetLift 1 (trial.graph i x q))
      rw [C_6_jet_trunc_lift 1] at htr
      change residue 0 (truncate (Nat.zero_le 1) (trial.graph i x q)) = _
      rw [htr, C_6_jet_trunc_residue, zsc_jetLift_zero]
    have h2 : residue 0 (restriction 0 (flat1.graph i x q)) = residue 1 (flat1.graph i x q) := by
      have htr := C_6_jet_trunc_truncate 0 1 (Nat.zero_le 1) (jetLift 1 (flat1.graph i x q))
      rw [C_6_jet_trunc_lift 1] at htr
      change residue 0 (truncate (Nat.zero_le 1) (flat1.graph i x q)) = _
      rw [htr, C_6_jet_trunc_residue, zsc_jetLift_zero]
    rw [h1, h2, hRes_trial i x hx q, hRes_flat i x hx q]
  -- Auxiliary metric of `flat1` equals `FixedTangent.metric` everywhere on `ball 0 r_pt_t`!
  let A_flat := trialMetricOfGraph (fun e => ft4GraphLift flat1.graph e (false, false))
  have hA_flat_eq : ∀ ε : ℂ, ∀ y ∈ ball (0 : MPt) r_pt_t, A_flat ε y = FixedTangent.metric := by
    intro ε y hy
    have hsys_eq : trialNineDirectionSystem (fun e => ft4GraphLift flat1.graph e (false, false)) (ε, y) =
        trialNineDirectionSystem (fun e => ft4GraphLift trial.graph e (false, false)) (0, y) := by
      unfold trialNineDirectionSystem
      congr 1; funext j; congr 1; funext c
      let qj : K5Dir := ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]
      change fderiv ℂ (fun x => ft4GraphLift flat1.graph ε (false, false) x qj) y (Pi.single c 1) =
        fderiv ℂ (fun x => ft4GraphLift trial.graph 0 (false, false) x qj) y (Pi.single c 1)
      have hev : (fun x => ft4GraphLift flat1.graph ε (false, false) x qj) =ᶠ[𝓝 y]
          fun x => ft4GraphLift trial.graph 0 (false, false) x qj :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun x hx => by
          change jetLift 1 (algebraMap ℂ (JetAlgebra 1) (ft2FlatScalar (false, false) x qj)) ε =
            jetLift 1 (trial.graph (false, false) x qj) 0
          rw [zsc_jetLift_algebraMap, zsc_jetLift_zero, hRes_trial (false, false) x hx qj]
      rw [hev.fderiv_eq (𝕜 := ℂ)]
    have hT_aux : T.lift.auxMetric 0 y = FixedTangent.metric :=
      ft14_auxMetric_zero_eq_flat { trial with density := fun x => jetCoeffLift 0 (C.density x) }
        (ft4LiftedDensity C) ft14LightConstBundle T hGraph_t hT_can hy
    have hT_aux_def : T.lift.auxMetric 0 y =
        trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) 0 y := by
      rw [hT_can.2.2.2.2.2.1]
    have hA_eq : A_flat ε y = trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) 0 y := by
      unfold A_flat trialMetricOfGraph trialNineDirectionCoefficients
      rw [hsys_eq]
    rw [hA_eq, ← hT_aux_def, hT_aux]
  have hEik_flat : ∀ y ∈ ball (0 : MPt) r_pt_t, ∀ q ∈ ball (0 : K5Dir) r_dir_t,
      jetTrunc 1 (fun ε => ft14LightStageEik
        (fun p : MPt × K5Dir => ft4GraphLift flat1.graph ε (false, false) p.1 p.2)
        (trialMetricOfGraph (fun e => ft4GraphLift flat1.graph e (false, false)) ε y)⁻¹ y q) = 0 := by
    intro y hy q _hq
    have hη_inv : FixedTangent.metric⁻¹ = FixedTangent.metric :=
      Matrix.inv_eq_right_inv FixedTangent.metric_mul_self
    have hfun : (fun ε => ft14LightStageEik
          (fun p : MPt × K5Dir => ft4GraphLift flat1.graph ε (false, false) p.1 p.2)
          (trialMetricOfGraph (fun e => ft4GraphLift flat1.graph e (false, false)) ε y)⁻¹ y q) =
        fun _ => (0 : ℂ) := funext fun ε => by
      have hgr : (fun y' => ft4GraphLift flat1.graph ε (false, false) y' q) =
          ⇑(ft2ScalarCLM (false, false) q) := funext fun y' => by
        change jetLift 1 (algebraMap ℂ (JetAlgebra 1) (ft2FlatScalar (false, false) y' q)) ε = _
        rw [zsc_jetLift_algebraMap]; simp [ft2ScalarCLM, ft2FlatScalar]
      unfold ft14LightStageEik
      change ∑ a : Index, fderiv ℂ (fun y' => ft4GraphLift flat1.graph ε (false, false) y' q) y (Pi.single a 1) *
        ∑ b : Index, (A_flat ε y)⁻¹ a b *
          fderiv ℂ (fun y' => ft4GraphLift flat1.graph ε (false, false) y' q) y (Pi.single b 1) = 0
      rw [hgr, ContinuousLinearMap.fderiv, hA_flat_eq ε y hy, hη_inv]
      simp [Fintype.sum_prod_type, FixedTangent.metric, epsilonLower, ft2ScalarCLM,
        p1Hat, p1Other]
      ring
    rw [hfun, zsc_jetTrunc_zero]
  -- 4. Obtain seed primitives from `ft13_seed_primitives_of_originalInput` (M4 Core)
  obtain ⟨h_seed, u00, u10, u01, h_seed_iota, hu_hom, hu_hol, hu_ray, hglue_pos, hglue_neg⟩ :=
    ft13_seed_primitives_of_originalInput (hIn.2.2.2.2.1 p hp) m
  let r₁ : ℝ := min (min r_dir_t r) 2
  have hr₁ : 1 < r₁ := lt_min (lt_min hrdir hr1) (by norm_num)
  have hr₁0 : 0 < r₁ := zero_lt_one.trans hr₁
  have hr₁_dir : r₁ ≤ r_dir_t := (min_le_left _ _).trans (min_le_left _ _)
  have hr₁_r : r₁ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hr₁_2 : r₁ ≤ 2 := min_le_right _ _
  have hinv_r1 : ∀ w : ℂ, r₁⁻¹ < ‖w‖ → ‖w‖ < r₁ →
      r₁⁻¹ < ‖w⁻¹‖ ∧ ‖w⁻¹‖ < r₁ ∧ (2 : ℝ)⁻¹ < ‖w‖ ∧ ‖w‖ < 2 := fun w hw1 hw2 =>
    ⟨by rw [norm_inv]; exact (inv_lt_inv₀ hr₁0 ((inv_pos.mpr hr₁0).trans hw1)).2 hw2,
     by rw [norm_inv, ← inv_inv r₁]; exact (inv_lt_inv₀ ((inv_pos.mpr hr₁0).trans hw1) (inv_pos.mpr hr₁0)).2 hw1,
     (inv_anti₀ hr₁0 hr₁_2).trans_lt hw1, hw2.trans_le hr₁_2⟩
  -- Common helper for the two seed edges via `ft13_contact_shift_coboundary`
  have hLog_ana : ∀ i j, AnalyticOnNhd ℂ (trial.logCoeff i j 1) (trial.overlap j i) := fun i j => by
    have hcalc := C_5_ideal_calculus 5 k5NormalIdx (trial.overlap j i) (hFin_trial.2.1 j i).1
    exact (hcalc.1 _).mp (hcalc.2.1 0 _ (hcalc.2.1 1 _ (hcalc.2.1 2 _ (hTrCG i j 1))))
  have hFlat_coeff1 : ∀ ch x q, jetCoeff 1 (flat1.graph ch x q) 1 = 0 := fun ch x q => by
    change jetCoeff 1 (algebraMap ℂ (JetAlgebra 1) (ft2FlatScalar ch x q)) 1 = 0
    rw [(C_5_jet_coeff_basic 1).2.2.2.1]; simp
  have hRes_pt_flat : ∀ i j, ∀ z ∈ flat1.overlap i j,
      (fun d => residue 1 (flat1.point i j z d)) = k5Transition i j z := fun i j z _ =>
    funext fun d => AlgHom.commutes (residue 1) (k5Transition i j z d)
  have hedge_cob : ∀ (σ : P1P1Chart), (σ = (false, true) ∨ σ = (true, false)) →
      ∀ (x : MPt) (p_ang : ℂ × ℂ), p_ang ∈ p1p1Overlap r₁ σ (false, false) →
        let i := σ.swap
        let q : K5Dir := ![p_ang.1, p_ang.2]
        let q' : K5Dir := ![(p1p1Coord σ (false, false) p_ang).1, (p1p1Coord σ (false, false) p_ang).2]
        k5Multiplier i (false, false) ![0, 0, p_ang.1, 0, p_ang.2] *
            ampTaylorCoeff (fun t : ℂ =>
              jetCoeff 1 (trial.graph i (t • x) q) 1 - jetCoeff 1 (flat1.graph i (t • x) q) 1) (m + 3) -
          ampTaylorCoeff (fun t : ℂ =>
            jetCoeff 1 (trial.graph (false, false) (t • x) q') 1 -
              jetCoeff 1 (flat1.graph (false, false) (t • x) q') 1) (m + 3) =
        ampTaylorCoeff (fun t : ℂ =>
          trial.logCoeff i (false, false) 1
            (k5Jet1 (ft2FlatScalar (false, false) (t • x)) q')) (m + 3) := by
    intro σ hσ x p_ang hp_ang i q q'
    have hInd : P.independent i (false, false) := by
      rcases hσ with rfl | rfl <;> [exact hP.1; exact hP.2.1]
    have hp_dir : p_ang ∈ p1p1Overlap r_dir_t σ (false, false) :=
      ⟨⟨hp_ang.1.1.trans_le hr₁_dir, fun hc => (inv_anti₀ hr₁0 hr₁_dir).trans_lt (hp_ang.1.2 hc)⟩,
       ⟨hp_ang.2.1.trans_le hr₁_dir, fun hc => (inv_anti₀ hr₁0 hr₁_dir).trans_lt (hp_ang.2.2 hc)⟩⟩
    have hq'_norm : ‖q' 0‖ < r₁ ∧ ‖q' 1‖ < r₁ := by
      constructor
      · rcases hσ with rfl | rfl
        · simpa [q', p1p1Coord, p1FactorCoord] using hp_ang.1.1
        · have hq0 : q' 0 = p_ang.1⁻¹ := by simp [q', p1p1Coord, p1FactorCoord]
          rw [hq0]; exact (hinv_r1 p_ang.1 (hp_ang.1.2 (by decide)) hp_ang.1.1).2.1
      · rcases hσ with rfl | rfl
        · have hq1 : q' 1 = p_ang.2⁻¹ := by simp [q', p1p1Coord, p1FactorCoord]
          rw [hq1]; exact (hinv_r1 p_ang.2 (hp_ang.2.2 (by decide)) hp_ang.2.1).2.1
        · simpa [q', p1p1Coord, p1FactorCoord] using hp_ang.2.1
    have hz_k5 : ∀ t : ℂ, k5Jet1 (ft2FlatScalar i (t • x)) q ∈ k5Overlap i (false, false) := fun t => by
      have hz2 : k5Jet1 (ft2FlatScalar i (t • x)) q 2 = p_ang.1 := rfl
      have hz4 : k5Jet1 (ft2FlatScalar i (t • x)) q 4 = p_ang.2 := rfl
      exact ⟨fun hc => norm_ne_zero_iff.mp
          ((inv_pos.mpr hr₁0).trans (hp_ang.2.2 (by simpa [i, Prod.swap] using hc))).ne',
        fun hc => norm_ne_zero_iff.mp
          ((inv_pos.mpr hr₁0).trans (hp_ang.1.2 (by simpa [i, Prod.swap] using hc))).ne'⟩
    have hz_cont : Continuous (fun t : ℂ => k5Jet1 (ft2FlatScalar i (t • x)) q) := by
      have hjet_eq : ∀ t : ℂ, k5Jet1 (ft2FlatScalar i (t • x)) q =
          ![t * (x (p1Hat i.2, p1Hat i.1) + q 1 * x (p1Hat i.2, p1Other i.1)),
            t * (x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1)), q 0,
            -(t * (x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1))), q 1] := fun t => by
        rw [zsc_flatScalar_jet]; funext d; fin_cases d <;> simp <;> ring
      simp_rw [hjet_eq]; refine continuous_pi fun d => ?_; fin_cases d <;> fun_prop
    have hz0_eq : k5Jet1 (ft2FlatScalar i ((0 : ℂ) • x)) q = ![0, 0, p_ang.1, 0, p_ang.2] := by
      rw [zero_smul, zsc_flatScalar_jet]; funext d; fin_cases d <;> simp [q]
    have hw0_eq : k5Transition i (false, false) ![0, 0, p_ang.1, 0, p_ang.2] = ![0, 0, q' 0, 0, q' 1] := by
      rcases hσ with rfl | rfl <;> funext d <;> fin_cases d <;>
        simp [i, q', k5Transition, k5FlipPi, k5FlipKappa, p1p1Coord, p1FactorCoord]
    have htr_eq_q' : ∀ t : ℂ, k5Transition i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q) =
        k5Jet1 (ft2FlatScalar (false, false) (t • x)) q' := fun t => by
      exact zsc_flat_change i (false, false) (t • x) q (hz_k5 t)
    have htr_cont : ContinuousAt (fun t : ℂ => k5Transition i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q)) (0 : ℂ) :=
      ContinuousAt.comp (g := k5Transition i (false, false))
        (f := fun t : ℂ => k5Jet1 (ft2FlatScalar i (t • x)) q)
        (C_5_flat_charts_contact.1 i (false, false) _ (hz_k5 0)).1.continuousAt
        (hz_cont.continuousAt (x := (0 : ℂ)))
    have hz0_ov : (![0, 0, p_ang.1, 0, p_ang.2] : P9Pt) ∈ trial.overlap i (false, false) := by
      rw [hTrOv]
      refine ⟨⟨by simpa using hδ, by simpa using hδ, by simpa using hδ,
        hp_ang.1.1.trans_le hr₁_r, hp_ang.2.1.trans_le hr₁_r⟩, hz0_eq ▸ hz_k5 0, ?_⟩
      rw [hw0_eq]
      exact ⟨by simpa using hδ, by simpa using hδ, by simpa using hδ,
        hq'_norm.1.trans_le hr₁_r, hq'_norm.2.trans_le hr₁_r⟩
    have hw0_ov : (![0, 0, q' 0, 0, q' 1] : P9Pt) ∈ trial.overlap (false, false) i := by
      have hback := C_5_flat_charts_cocycle.2.1 i (false, false) _ (hz_k5 0)
      rw [hz0_eq] at hback
      rw [hTrOv]
      refine ⟨⟨by simpa using hδ, by simpa using hδ, by simpa using hδ,
        hq'_norm.1.trans_le hr₁_r, hq'_norm.2.trans_le hr₁_r⟩, hw0_eq ▸ hback.1, ?_⟩
      rw [← hw0_eq, hback.2]
      exact ⟨by simpa using hδ, by simpa using hδ, by simpa using hδ,
        hp_ang.1.1.trans_le hr₁_r, hp_ang.2.1.trans_le hr₁_r⟩
    have hz0_ov' : k5Jet1 (ft2FlatScalar i ((0 : ℂ) • x)) q ∈ trial.overlap i (false, false) := by
      rw [hz0_eq]; exact hz0_ov
    have hw0_ov' : k5Transition i (false, false) (k5Jet1 (ft2FlatScalar i ((0 : ℂ) • x)) q) ∈ trial.overlap (false, false) i := by
      rw [hz0_eq, hw0_eq]; exact hw0_ov
    have ht_dom : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ),
        t • x ∈ ball (0 : MPt) r_pt_t ∧
        k5Jet1 (ft2FlatScalar i (t • x)) q ∈ trial.overlap i (false, false) ∧
        k5Transition i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q) ∈ trial.overlap (false, false) i :=
      (zsc_eventually_smul (isOpen_ball.mem_nhds (mem_ball_self hrpt)) x).and
        ((hz_cont.continuousAt.eventually ((hFin_trial.2.1 i (false, false)).1.mem_nhds hz0_ov')).and
          (htr_cont.eventually ((hFin_trial.2.1 (false, false) i).1.mem_nhds hw0_ov')))
    have hshift_edge : ∀ z ∈ trial.overlap i (false, false), ∀ d : Fin 5,
        trial.point i (false, false) z d - flat1.point i (false, false) z d =
          -(p81ContactVector (trial.logCoeff i (false, false) 1) (k5Transition i (false, false) z) d) •
            highestGenerator 0 := fun z hz d => by
      rw [hGraph_t.2.1 i (false, false) hInd z hz d]
      exact zsc_pointFromLog_one_shift (trial.logCoeff i (false, false)) i (false, false) z d
    have hev_cob : (fun t : ℂ =>
        k5Multiplier i (false, false) ![0, 0, p_ang.1, 0, p_ang.2] *
            (jetCoeff 1 (trial.graph i (t • x) q) 1 - jetCoeff 1 (flat1.graph i (t • x) q) 1) -
          (jetCoeff 1 (trial.graph (false, false) (t • x) q') 1 -
            jetCoeff 1 (flat1.graph (false, false) (t • x) q') 1)) =ᶠ[𝓝 (0 : ℂ)]
        fun t : ℂ => trial.logCoeff i (false, false) 1 (k5Jet1 (ft2FlatScalar (false, false) (t • x)) q') := by
      filter_upwards [ht_dom] with t ⟨htx, htz, htw⟩
      have hmul_c : k5Multiplier i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q) =
          k5Multiplier i (false, false) ![0, 0, p_ang.1, 0, p_ang.2] := rfl
      have hcob := ft13_contact_shift_coboundary flat1 trial hrpt hrdir
        hFin_flat hFin_trial hLaw_flat hLaw_trial hG_flat_hol hG_trial_hol hRes_flat hRes_trial
        hRestr_G hRes_pt_flat (fun _ _ => Subset.rfl) htx σ (false, false)
        (trial.logCoeff i (false, false) 1) hshift_edge (hLog_ana i (false, false))
        hp_dir htz (hz_k5 t) htw
      change k5Multiplier i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q) *
            (jetCoeff 1 (trial.graph i (t • x) q) 1 - jetCoeff 1 (flat1.graph i (t • x) q) 1) -
          (jetCoeff 1 (trial.graph (false, false) (t • x) q') 1 -
            jetCoeff 1 (flat1.graph (false, false) (t • x) q') 1) =
        trial.logCoeff i (false, false) 1 (k5Transition i (false, false) (k5Jet1 (ft2FlatScalar i (t • x)) q)) at hcob
      rwa [hmul_c, htr_eq_q' t] at hcob
    have hana_i : AnalyticAt ℂ (fun t : ℂ =>
        jetCoeff 1 (trial.graph i (t • x) q) 1 - jetCoeff 1 (flat1.graph i (t • x) q) 1) 0 := by
      have hq_in : q ∈ ball (0 : K5Dir) r_dir_t := by
        rw [mem_ball_zero_iff]
        exact (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun s => by fin_cases s <;> [exact hp_dir.1.1; exact hp_dir.2.1]
      have h1 : AnalyticAt ℂ (fun t : ℂ => jetCoeff 1 (trial.graph i (t • x) q) 1) 0 :=
        AnalyticAt.comp (g := fun p' : MPt × K5Dir => jetCoeff 1 (trial.graph i p'.1 p'.2) 1)
          (f := fun t : ℂ => (t • x, q))
          (by rw [zero_smul]
              exact C_holo_osgood (MPt × K5Dir) _ _ (isOpen_ball.prod isOpen_ball) (hG_trial_hol i 1)
                (0, q) ⟨mem_ball_self hrpt, hq_in⟩)
          ((analyticAt_id.fun_smul analyticAt_const).prod analyticAt_const)
      simp_rw [hFlat_coeff1]
      exact h1.fun_sub analyticAt_const
    have hana_j : AnalyticAt ℂ (fun t : ℂ =>
        jetCoeff 1 (trial.graph (false, false) (t • x) q') 1 -
          jetCoeff 1 (flat1.graph (false, false) (t • x) q') 1) 0 := by
      have hq'_in : q' ∈ ball (0 : K5Dir) r_dir_t := by
        rw [mem_ball_zero_iff]
        exact (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun s => by
          fin_cases s <;> [exact hq'_norm.1.trans_le hr₁_dir; exact hq'_norm.2.trans_le hr₁_dir]
      have h1 : AnalyticAt ℂ (fun t : ℂ => jetCoeff 1 (trial.graph (false, false) (t • x) q') 1) 0 :=
        AnalyticAt.comp (g := fun p' : MPt × K5Dir => jetCoeff 1 (trial.graph (false, false) p'.1 p'.2) 1)
          (f := fun t : ℂ => (t • x, q'))
          (by rw [zero_smul]
              exact C_holo_osgood (MPt × K5Dir) _ _ (isOpen_ball.prod isOpen_ball)
                (hG_trial_hol (false, false) 1) (0, q') ⟨mem_ball_self hrpt, hq'_in⟩)
          ((analyticAt_id.fun_smul analyticAt_const).prod analyticAt_const)
      simp_rw [hFlat_coeff1]
      exact h1.fun_sub analyticAt_const
    have hcongr : ampTaylorCoeff (fun t : ℂ =>
        k5Multiplier i (false, false) ![0, 0, p_ang.1, 0, p_ang.2] *
            (jetCoeff 1 (trial.graph i (t • x) q) 1 - jetCoeff 1 (flat1.graph i (t • x) q) 1) -
          (jetCoeff 1 (trial.graph (false, false) (t • x) q') 1 -
            jetCoeff 1 (flat1.graph (false, false) (t • x) q') 1)) (m + 3) =
        ampTaylorCoeff (fun t : ℂ =>
          trial.logCoeff i (false, false) 1 (k5Jet1 (ft2FlatScalar (false, false) (t • x)) q')) (m + 3) := by
      show (((m + 3).factorial : ℂ))⁻¹ • iteratedFDeriv ℂ (m + 3) _ 0 (fun _ => 1) = _
      rw [(hev_cob.iteratedFDeriv ℂ (m + 3)).eq_of_nhds]; rfl
    rw [zsc_ampTaylorCoeff_sub (analyticAt_const.fun_mul hana_i) hana_j (m + 3),
      zsc_ampTaylorCoeff_const_mul _ hana_i (m + 3)] at hcongr
    exact hcongr
  -- Helper: `k5Jet1 (ft2FlatScalar (false, false) (t • x)) ![ϱ, ζ]` matches `ft13_seed_primitives_of_originalInput`
  have hjet00 : ∀ (x : MPt) (ϱ ζ t : ℂ),
      k5Jet1 (ft2FlatScalar (false, false) (t • x)) ![ϱ, ζ] =
        ![t * (x (0, 0) + ζ * x (0, 1)), t * (x (1, 0) + ζ * x (1, 1)), ϱ,
          -(t * (x (0, 1) + ϱ * x (1, 1))), ζ] := fun x ϱ ζ t => by
    rw [zsc_flatScalar_jet]; funext d; fin_cases d <;> simp [p1Hat, p1Other] <;> ring
  have hjet00_cont : ∀ (x : MPt) (ϱ ζ : ℂ),
      Continuous (fun t : ℂ => k5Jet1 (ft2FlatScalar (false, false) (t • x)) ![ϱ, ζ]) := fun x ϱ ζ => by
    simp_rw [hjet00]; refine continuous_pi fun d => ?_; fin_cases d <;> fun_prop
  -- 5. Apply `ft13_contact_to_metric_of_primitives` to `(flat1, trial, h_seed, u00, u10, u01)`!
  obtain ⟨hmem, hcls⟩ := ft13_contact_to_metric_of_primitives flat1 trial hrpt hrdir hr₁ hr₁_dir
    hG_flat_hol hG_trial_hol (hRes_flat (false, false)) (hRes_trial (false, false))
    (fun x hx q hq => hRestr_G x hx (false, false) q hq) hEik_flat (hEik_trial (false, false))
    h_seed u00 u10 u01
    (fun q _ => hu_hom q)
    (fun e => ⟨(hu_hol e).1.mono (subset_univ _), (hu_hol e).2.1.mono (subset_univ _),
      (hu_hol e).2.2.mono (subset_univ _)⟩)
    (fun q _ => by
      have hk_eq : ft2RayDir (false, false) ![0, 0, q 0, 0, q 1] =
          (fun u => if u = (0, 0) then q 0 * q 1 else
            if u = (1, 0) then -q 1 else if u = (0, 1) then -q 0 else 1) := by
        funext ⟨u1, u2⟩; fin_cases u1 <;> fin_cases u2 <;>
          simp [ft2RayDir, ft2Sign, ft2Coord, p1Hat, p1Other]
      change wRayD (ft2RayDir (false, false) ![0, 0, q 0, 0, q 1]) (u00 q) = _
      rw [hk_eq]
      exact hu_ray q)
    (fun x ϱ ζ hϱ hζ1 hζ2 => by
      obtain ⟨hi1, hi2, h2a, h2b⟩ := hinv_r1 ζ hζ1 hζ2
      have hcob := hedge_cob (false, true) (Or.inl rfl) x (ϱ, ζ⁻¹)
        ⟨⟨hϱ, fun f => absurd rfl f⟩, ⟨hi2, fun _ => hi1⟩⟩
      have hq'_eq : (![(p1p1Coord (false, true) (false, false) (ϱ, ζ⁻¹)).1,
            (p1p1Coord (false, true) (false, false) (ϱ, ζ⁻¹)).2] : K5Dir) = ![ϱ, ζ] := by
        funext s; fin_cases s <;> simp [p1p1Coord, p1FactorCoord]
      have hmul_eq : k5Multiplier (true, false) (false, false) ![0, 0, ϱ, 0, ζ⁻¹] = ζ := by
        simp [k5Multiplier]
      dsimp only [Prod.swap] at hcob
      rw [hq'_eq, hmul_eq] at hcob
      have hseed_ev : (fun t : ℂ => trial.logCoeff (true, false) (false, false) 1
            (k5Jet1 (ft2FlatScalar (false, false) (t • x)) ![ϱ, ζ])) =ᶠ[𝓝 (0 : ℂ)]
          fun t : ℂ => generationInitialPlus (a.input p)
            ![t * (x (0, 0) + ζ * x (0, 1)), t * (x (1, 0) + ζ * x (1, 1)), ϱ,
              -(t * (x (0, 1) + ϱ * x (1, 1))), ζ] := by
        have hw0_in : (![0, 0, ϱ, 0, ζ] : P9Pt) ∈ trial.overlap (false, false) (true, false) := by
          rw [hTrOv]
          refine ⟨⟨by simpa using hδ, by simpa using hδ, by simpa using hδ,
              hϱ.trans_le hr₁_r, hζ2.trans_le hr₁_r⟩,
            ⟨fun _ => norm_ne_zero_iff.mp ((inv_pos.mpr hr₁0).trans hζ1).ne', fun h => absurd rfl h⟩,
            ⟨by simp [k5Transition, k5FlipPi, hδ], by simp [k5Transition, k5FlipPi, hδ],
              by simp [k5Transition, k5FlipPi, hδ],
              by simpa [k5Transition, k5FlipPi] using hϱ.trans_le hr₁_r,
              by simpa [k5Transition, k5FlipPi] using hi2.trans_le hr₁_r⟩⟩
        have h0_eq : k5Jet1 (ft2FlatScalar (false, false) ((0 : ℂ) • x)) ![ϱ, ζ] = ![0, 0, ϱ, 0, ζ] := by
          rw [hjet00]; funext d; fin_cases d <;> simp
        have hw0_in' : k5Jet1 (ft2FlatScalar (false, false) ((0 : ℂ) • x)) ![ϱ, ζ] ∈
            trial.overlap (false, false) (true, false) := by rw [h0_eq]; exact hw0_in
        filter_upwards [(hjet00_cont x ϱ ζ).continuousAt.eventually
          ((hFin_trial.2.1 (false, false) (true, false)).1.mem_nhds hw0_in')] with t ht
        rw [hSeed_plus _ ht, hjet00]
      have hrhs : ampTaylorCoeff (fun t : ℂ => trial.logCoeff (true, false) (false, false) 1
            (k5Jet1 (ft2FlatScalar (false, false) (t • x)) ![ϱ, ζ])) (m + 3) =
          ζ * MvPolynomial.eval x (u10 ![ϱ, ζ⁻¹]) - MvPolynomial.eval x (u00 ![ϱ, ζ]) := by
        rw [hglue_pos x ϱ ζ h2a h2b]
        show (((m + 3).factorial : ℂ))⁻¹ • iteratedFDeriv ℂ (m + 3) _ 0 (fun _ => 1) = _
        rw [(hseed_ev.iteratedFDeriv ℂ (m + 3)).eq_of_nhds]; rfl
      change ζ * ampTaylorCoeff _ (m + 3) - ampTaylorCoeff _ (m + 3) = _ at hcob
      rw [hrhs] at hcob
      linear_combination hcob)
    (fun x ϱ ζ hϱ1 hϱ2 hζ => by
      obtain ⟨hi1, hi2, h2a, h2b⟩ := hinv_r1 ϱ hϱ1 hϱ2
      have hcob := hedge_cob (true, false) (Or.inr rfl) x (ϱ⁻¹, ζ)
        ⟨⟨hi2, fun _ => hi1⟩, ⟨hζ, fun f => absurd rfl f⟩⟩
      have hq'_eq : (![(p1p1Coord (true, false) (false, false) (ϱ⁻¹, ζ)).1,
            (p1p1Coord (true, false) (false, false) (ϱ⁻¹, ζ)).2] : K5Dir) = ![ϱ, ζ] := by
        funext s; fin_cases s <;> simp [p1p1Coord, p1FactorCoord]
      have hmul_eq : k5Multiplier (false, true) (false, false) ![0, 0, ϱ⁻¹, 0, ζ] = ϱ := by
        simp [k5Multiplier]
      dsimp only [Prod.swap] at hcob
      rw [hq'_eq, hmul_eq] at hcob
      have hseed_ev : (fun t : ℂ => trial.logCoeff (false, true) (false, false) 1
            (k5Jet1 (ft2FlatScalar (false, false) (t • x)) ![ϱ, ζ])) =ᶠ[𝓝 (0 : ℂ)]
          fun t : ℂ => generationInitialMinus (a.input p)
            ![t * (x (0, 0) + ζ * x (0, 1)), t * (x (1, 0) + ζ * x (1, 1)), ϱ,
              -(t * (x (0, 1) + ϱ * x (1, 1))), ζ] := by
        have hw0_in : (![0, 0, ϱ, 0, ζ] : P9Pt) ∈ trial.overlap (false, false) (false, true) := by
          rw [hTrOv]
          refine ⟨⟨by simpa using hδ, by simpa using hδ, by simpa using hδ,
              hϱ2.trans_le hr₁_r, hζ.trans_le hr₁_r⟩,
            ⟨fun h => absurd rfl h, fun _ => norm_ne_zero_iff.mp ((inv_pos.mpr hr₁0).trans hϱ1).ne'⟩,
            ⟨by simp [k5Transition, k5FlipKappa, hδ], by simp [k5Transition, k5FlipKappa, hδ],
              by simp [k5Transition, k5FlipKappa, hδ],
              by simpa [k5Transition, k5FlipKappa] using hi2.trans_le hr₁_r,
              by simpa [k5Transition, k5FlipKappa] using hζ.trans_le hr₁_r⟩⟩
        have h0_eq : k5Jet1 (ft2FlatScalar (false, false) ((0 : ℂ) • x)) ![ϱ, ζ] = ![0, 0, ϱ, 0, ζ] := by
          rw [hjet00]; funext d; fin_cases d <;> simp
        have hw0_in' : k5Jet1 (ft2FlatScalar (false, false) ((0 : ℂ) • x)) ![ϱ, ζ] ∈
            trial.overlap (false, false) (false, true) := by rw [h0_eq]; exact hw0_in
        filter_upwards [(hjet00_cont x ϱ ζ).continuousAt.eventually
          ((hFin_trial.2.1 (false, false) (false, true)).1.mem_nhds hw0_in')] with t ht
        rw [hSeed_minus _ ht, hjet00]
      have hrhs : ampTaylorCoeff (fun t : ℂ => trial.logCoeff (false, true) (false, false) 1
            (k5Jet1 (ft2FlatScalar (false, false) (t • x)) ![ϱ, ζ])) (m + 3) =
          ϱ * MvPolynomial.eval x (u01 ![ϱ⁻¹, ζ]) - MvPolynomial.eval x (u00 ![ϱ, ζ]) := by
        rw [hglue_neg x ϱ ζ h2a h2b]
        show (((m + 3).factorial : ℂ))⁻¹ • iteratedFDeriv ℂ (m + 3) _ 0 (fun _ => 1) = _
        rw [(hseed_ev.iteratedFDeriv ℂ (m + 3)).eq_of_nhds]; rfl
      change ϱ * ampTaylorCoeff _ (m + 3) - ampTaylorCoeff _ (m + 3) = _ at hcob
      rw [hrhs] at hcob
      linear_combination hcob)
  -- Now `δA_poly` represents `d5Iota (m + 2) (generationPlus (a.input p) m, generationMinus (a.input p) m)`!
  let δA : MPt → Matrix Index Index ℂ := fun x a₁ b₁ =>
    ampTaylorCoeff (fun ε => A_trial ε x a₁ b₁ - A_flat ε x a₁ b₁) 1
  let δA_poly : D5Tensor := fun a₁ b₁ => ctmHomTaylorPoly (fun x => δA x a₁ b₁) (m + 2)
  have hX_eq : (Submodule.Quotient.mk ⟨δA_poly, hmem⟩ : D5C (m + 2)) =
      d5Iota (m + 2) (generationPlus (a.input p) m, generationMinus (a.input p) m) :=
    hcls.trans h_seed_iota
  -- 6. Apply `ft13_linearized_curvature_shift` and `ft13_linearized_record_shift` on `ball 0 r₀`
  let g_flat : ℂ → MetricField := fun _ _ => FixedTangent.metric
  have hA_ana : ∀ x ∈ ball (0 : MPt) r₀, ∀ a₁ b₁ : Index,
      AnalyticAt ℂ (fun p' : ℂ × MPt => A_trial p'.1 p'.2 a₁ b₁) (0, x) := fun x hx a₁ b₁ => by
    have h := hT_can.2.2.2.2.2.2.2.2.2.2.1.2.2.1 x (by rw [hT_can.1]; exact ball_subset_ball hr₀_le_pt hx) a₁ b₁
    rwa [hT_can.2.2.2.2.2.1] at h
  have hg_trial_ana : ∀ x ∈ ball (0 : MPt) r₀, ∀ a₁ b₁ : Index,
      AnalyticAt ℂ (fun p' : ℂ × MPt => g_trial p'.1 p'.2 a₁ b₁) (0, x) := fun x hx a₁ b₁ =>
    (hA_ana x hx a₁ b₁).congr
      (Filter.eventually_of_mem ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨Set.mem_univ 0, hx⟩)
        fun p' hp' => by dsimp only; rw [hg_eq_A p'.2 hp'.2 p'.1])
  have hg_trial_0 : ∀ x ∈ ball (0 : MPt) r₀, g_trial 0 x = FixedTangent.metric := fun x hx => by
    have h := hT_can.2.2.2.2.2.2.2.2.2.2.2.2.1 x (ball_subset_ball hr₀_le_pt hx) (by rw [hDen1 x hx 0, one_pow])
    rwa [hT_can.2.2.2.2.2.2.1] at h
  have hg_eq0 : ∀ x ∈ ball (0 : MPt) r₀, ∀ a₁ b₁ : Index,
      jetTrunc 0 (fun ε => g_trial ε x a₁ b₁) = jetTrunc 0 (fun ε => g_flat ε x a₁ b₁) := fun x hx a₁ b₁ => by
    apply zsc_jetAlgebra_zero_eq
    rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue, hg_trial_0 x hx]
  have hcurv := ft13_linearized_curvature_shift (U := ball (0 : MPt) r₀) isOpen_ball (N := 0)
    (g₁ := g_flat) (g₂ := g_trial)
    (fun _ _ _ _ => analyticAt_const) hg_trial_ana (fun _ _ => rfl) hg_eq0
  have hδA_eq_h : ∀ x ∈ ball (0 : MPt) r₀, ∀ a₁ b₁ : Index,
      ampTaylorCoeff (fun ε => g_trial ε x a₁ b₁ - g_flat ε x a₁ b₁) 1 = δA x a₁ b₁ := fun x hx a₁ b₁ => by
    dsimp only [δA]
    have hfun : (fun ε => g_trial ε x a₁ b₁ - g_flat ε x a₁ b₁) =
        fun ε => A_trial ε x a₁ b₁ - A_flat ε x a₁ b₁ := funext fun ε => by
      rw [hg_eq_A x hx ε, hA_flat_eq ε x (ball_subset_ball hr₀_le_pt hx)]
    rw [hfun]
  have hδA_ana_0 : ∀ a₁ b₁ : Index, AnalyticAt ℂ (fun x => δA x a₁ b₁) 0 := fun a₁ b₁ =>
    (hcurv.1 0 (mem_ball_self hr₀) a₁ b₁).congr
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr₀)) fun x hx => hδA_eq_h x hx a₁ b₁)
  let h_lin : MetricField := fun x a₁ b₁ =>
    ampTaylorCoeff (fun ε => g_trial ε x a₁ b₁ - g_flat ε x a₁ b₁) (0 + 1)
  have hp_match : ∀ a₁ b₁ x, MvPolynomial.eval x (δA_poly a₁ b₁) =
      ampTaylorCoeff (fun t : ℂ => h_lin (t • x) a₁ b₁) (m + 2) := fun a₁ b₁ x => by
    rw [(ft13_homTaylorPoly_spec (hδA_ana_0 a₁ b₁) (m + 2)).2.1 x]
    have hev : (fun t : ℂ => δA (t • x) a₁ b₁) =ᶠ[𝓝 (0 : ℂ)]
        fun t : ℂ => h_lin (t • x) a₁ b₁ := by
      filter_upwards [zsc_eventually_smul (isOpen_ball.mem_nhds (mem_ball_self hr₀)) x] with t ht
      exact (hδA_eq_h (t • x) ht a₁ b₁).symm
    show (((m + 2).factorial : ℂ))⁻¹ • iteratedFDeriv ℂ (m + 2) _ 0 (fun _ => 1) = _
    rw [(hev.iteratedFDeriv ℂ (m + 2)).eq_of_nhds]; rfl
  -- 6a. Identify `Submodule.Quotient.mk (ft3TrialSchoutenOf 0 g_trial (m + 2)) = d5Obstruction (m + 2) [δA_poly]`
  have hsym := C_5_symbol_correction (m + 2) (by omega)
  have hObs_eq : (Submodule.Quotient.mk (ft3TrialSchoutenOf 0 g_trial (m + 2)) : D5Q (m + 2)) =
      d5Obstruction (m + 2) (Submodule.Quotient.mk ⟨δA_poly, hmem⟩) := by
    obtain ⟨hP_mem, hObs_val⟩ := hsym.1 ⟨δA_poly, hmem⟩
    rw [hObs_val]
    congr 1
    apply Subtype.ext
    dsimp only
    funext b c
    apply MvPolynomial.funext; intro v
    rw [(hSchRead (m + 2) (by omega)).1 b c v]
    have hdet0 : (g_trial 0 0).det ≠ 0 := by
      rw [hg_trial_0 0 (mem_ball_self hr₀)]
      have h := congrArg Matrix.det FixedTangent.metric_mul_self
      rw [Matrix.det_mul, Matrix.det_one] at h
      intro h0; rw [h0, zero_mul] at h; exact zero_ne_one h
    have hF_ana : AnalyticAt ℂ (fun p' : ℂ × MPt => generationTraceFreeSchouten (g_trial p'.1) p'.2 b c) (0, 0) :=
      zsc_traceFreeSchouten_joint_analyticAt (hg_trial_ana 0 (mem_ball_self hr₀)) hdet0 b c
    have hswap := zsc_ampTaylorCoeff_swap hF_ana v m
    change ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t : ℂ => generationTraceFreeSchouten (g_trial ε) (t • v) b c) m) 1 = _
    rw [hswap]
    have hflat_sch : ∀ (y : MPt) (ε : ℂ), generationTraceFreeSchouten (g_flat ε) y b c = 0 := fun y _ =>
      zsc_flat_traceFreeSchouten_zero y b c
    have hev_lin : (fun t : ℂ => ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_trial ε) (t • v) b c) 1) =ᶠ[𝓝 (0 : ℂ)]
        fun t : ℂ => ft13LinSchoutenTF h_lin (t • v) b c := by
      filter_upwards [zsc_eventually_smul (isOpen_ball.mem_nhds (mem_ball_self hr₀)) v] with t ht
      have h1 := (hcurv.2.2.2.2.1 (t • v) ht b c).2
      have hsub : (fun ε => generationTraceFreeSchouten (g_trial ε) (t • v) b c -
            generationTraceFreeSchouten (g_flat ε) (t • v) b c) =
          fun ε => generationTraceFreeSchouten (g_trial ε) (t • v) b c :=
        funext fun ε => by rw [hflat_sch (t • v) ε, sub_zero]
      rw [hsub] at h1
      exact h1
    have hcongr : ampTaylorCoeff (fun t : ℂ => ampTaylorCoeff (fun ε => generationTraceFreeSchouten (g_trial ε) (t • v) b c) 1) m =
        ampTaylorCoeff (fun t : ℂ => ft13LinSchoutenTF h_lin (t • v) b c) m := by
      show ((m.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ m _ 0 (fun _ => 1) = _
      rw [(hev_lin.iteratedFDeriv ℂ m).eq_of_nhds]; rfl
    rw [hcongr]
    exact hcurv.2.2.2.2.2 (mem_ball_self hr₀) m δA_poly hp_match b c v
  -- 6b. Identify `trialCoefficientRecord g_trial 1 m = d5Record (m + 2) [δA_poly]`
  have hRec_eq : trialCoefficientRecord g_trial 1 m =
      d5Record (m + 2) (Submodule.Quotient.mk ⟨δA_poly, hmem⟩) := by
    have hrec_sh := ft13_linearized_record_shift (U := ball (0 : MPt) r₀) isOpen_ball
      (mem_ball_self hr₀) (N := 0) (g₁ := g_flat) (g₂ := g_trial)
      (fun _ _ _ _ => analyticAt_const) hg_trial_ana (fun _ _ => rfl) hg_eq0
      (fun _ => 0) (fun ε => generationEinsteinTrace (g_trial ε) 0) m δA_poly hp_match
    have hflat_rec : ∀ a₁ j : ℕ,
        residuePlusComp m (germPlusRecord 0 (fun _ => FixedTangent.metric) m) a₁ j = 0 ∧
        residueMinusComp m (germMinusRecord 0 (fun _ => FixedTangent.metric) m) a₁ j = 0 := fun a₁ j => by
      have hdet0 : FixedTangent.metric.det ≠ 0 := by
        have h := congrArg Matrix.det FixedTangent.metric_mul_self
        rw [Matrix.det_mul, Matrix.det_one] at h
        intro h0; rw [h0, zero_mul] at h; exact zero_ne_one h
      have h := C_c_5_trial_raw_record_bound (fun _ => FixedTangent.metric) 0 1 0 0 0 one_pos
        le_rfl le_rfl (by simp) (fun _ _ _ _ => analyticAt_const) (fun _ _ => hdet0)
        (fun x _ v => by
          rw [ActualFullRiemannJets.riemannJet_zero]
          simp [ActualFullRiemannJets.riemannField, zsc_flat_curvature_zero])
        (fun x _ p₁ q₁ m₁ => by rw [zsc_flat_connection_zero x p₁ q₁ m₁]; simp) m a₁ j
      simp only [zero_mul, add_zero, mul_zero, norm_le_zero_iff] at h
      exact h
    rw [hsym.2.2.1 ⟨δA_poly, hmem⟩]
    apply Prod.ext
    · apply Spinor.mixedComponent_ext
      intro a₁ j₁
      have hle : a₁.1 ≤ m + 4 ∧ j₁.1 ≤ m := ⟨Nat.le_of_lt_succ a₁.isLt, Nat.le_of_lt_succ j₁.isLt⟩
      have hL : Spinor.mixedComponent ℂ (m + 4) m a₁ j₁ (trialCoefficientRecord g_trial 1 m).1 =
          trialPlusCoefficient g_trial 1 m a₁.1 j₁.1 := by
        simpa only [trialCoefficientRecord] using
          Spinor.mixedComponent_inverse ℂ (m + 4) m (fun ij => trialPlusCoefficient g_trial 1 m ij.1 ij.2) a₁ j₁
      have hR : Spinor.mixedComponent ℂ (m + 4) m a₁ j₁ (d5RecordFun (m + 2 - 2) δA_poly).1 =
          residuePlusComp m (d5RecordFun m δA_poly).1 a₁.1 j₁.1 := by
        unfold residuePlusComp; split_ifs; rfl
      rw [hL, hR]
      have hsh := (hrec_sh a₁.1 j₁.1).1.2
      have hsub : (fun ε => residuePlusComp m (germPlusRecord (generationEinsteinTrace (g_trial ε) 0) (g_trial ε) m) a₁.1 j₁.1 -
            residuePlusComp m (germPlusRecord 0 (g_flat ε) m) a₁.1 j₁.1) =
          fun ε => residuePlusComp m (germPlusRecord (generationEinsteinTrace (g_trial ε) 0) (g_trial ε) m) a₁.1 j₁.1 :=
        funext fun ε => by rw [(hflat_rec a₁.1 j₁.1).1, sub_zero]
      rw [hsub] at hsh
      exact hsh
    · apply Spinor.mixedComponent_ext
      intro a₁ j₁
      have hle : a₁.1 ≤ m ∧ j₁.1 ≤ m + 4 := ⟨Nat.le_of_lt_succ a₁.isLt, Nat.le_of_lt_succ j₁.isLt⟩
      have hL : Spinor.mixedComponent ℂ m (m + 4) a₁ j₁ (trialCoefficientRecord g_trial 1 m).2 =
          trialMinusCoefficient g_trial 1 m a₁.1 j₁.1 := by
        simpa only [trialCoefficientRecord] using
          Spinor.mixedComponent_inverse ℂ m (m + 4) (fun ij => trialMinusCoefficient g_trial 1 m ij.1 ij.2) a₁ j₁
      have hR : Spinor.mixedComponent ℂ m (m + 4) a₁ j₁ (d5RecordFun (m + 2 - 2) δA_poly).2 =
          residueMinusComp m (d5RecordFun m δA_poly).2 a₁.1 j₁.1 := by
        unfold residueMinusComp; split_ifs; rfl
      rw [hL, hR]
      have hsh := (hrec_sh a₁.1 j₁.1).2.2
      have hsub : (fun ε => residueMinusComp m (germMinusRecord (generationEinsteinTrace (g_trial ε) 0) (g_trial ε) m) a₁.1 j₁.1 -
            residueMinusComp m (germMinusRecord 0 (g_flat ε) m) a₁.1 j₁.1) =
          fun ε => residueMinusComp m (germMinusRecord (generationEinsteinTrace (g_trial ε) 0) (g_trial ε) m) a₁.1 j₁.1 :=
        funext fun ε => by rw [(hflat_rec a₁.1 j₁.1).2, sub_zero]
      rw [hsub] at hsh
      exact hsh
  -- 7. Conclude via `C_5_symbol_correction`: `d5L (m + 2) (d5Obstruction (m + 2) X) = X - d5Iota (m + 2) (d5Record (m + 2) X)`!
  have hrel := hsym.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Submodule.Quotient.mk ⟨δA_poly, hmem⟩)
  have hiota_sub := map_sub (d5Iota (m + 2))
    ((generationPlus (a.input p) m, generationMinus (a.input p) m) : D5W (m + 2))
    (d5Record (m + 2) (Submodule.Quotient.mk ⟨δA_poly, hmem⟩))
  rw [hObs_eq, hRec_eq, hrel, hiota_sub, ← hX_eq]
  abel


@[expose] public section

theorem S_5_ft13_zero_seed_class_v1_v1
    (h1 : T_5_flat_charts_cocycle)
    (h2 : T_5_flat_charts_contact)
    (h3 : T_5_ideal_calculus)
    (h4 : T_5_jet_coeff_basic)
    (h5 : T_5_jet_lift)
    (h6 : T_5_symbol_correction)
    (h7 : T_6_amp_coeff_spatial_deriv)
    (h8 : T_6_jet_coeff_trunc_formula)
    (h9 : T_6_jet_trunc_lift)
    (h10 : T_6_jet_trunc_residue)
    (h11 : T_6_jet_trunc_ring_hom)
    (h12 : T_6_jet_trunc_truncate)
    (h13 : T_c_5_trial_raw_record_bound)
    (h14 : T_holo_osgood)
    (h15 : T_5_ft14_step_jet_calculus_v1)
    (h16 : T_5_ft13_linearized_curvature_v1)
    (h17 : T_5_ft13_contact_coboundary_v1)
    (h18 : T_5_ft13_contact_to_metric_v1)
    (h19 : T_5_ft13_seed_primitives_v1) :
    T_5_ft13_zero_seed_class_v1 := by
  have : FT13ZeroSeedCtx := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
  intro k
  exact ft13_zero_seed_class (k := k)

end

end ProjectiveTwistorEinsteinGerms.Cards

end
