module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_moser_flow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_real_flow_has_deriv_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_real_flow_one
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_real_flow_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_actual_hilbert_gap_joint
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_moser_field_lipschitz_near
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_moser_trajectory_contact_multiplier
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_construct_analytic_field
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_eventually_actual_moser_path_in_open
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_moser_path_solves_of_integral
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_moser_trajectories_eq_locally_on
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_moser_endpoint_first_jet
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Solution card `S_5_9_offshell_moser_flow_v1_v1`

Proves `T_5_9_offshell_moser_flow_v1` (Block I-B Card B3): general-metric, `W`-free,
Einstein-free real-time Moser contact flow supply on `Ω ×ˢ k5Tube δ D` around any compact
parameter set `C ⊆ Ω_in`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields ActualMetricCovariantSlotCommutator
  AnalyticRadialLift Set Filter PrescribedMoserField
open scoped Topology Interval BigOperators

local notation "MoserPath" => C(Segment, P9Pt)
local notation "Covector" => (P9Pt →L[ℂ] ℂ)

private theorem b3_flatForwardAnalytic (z : P9Pt) : AnalyticAt ℂ generationFlatToPhysical z := by
  have proj (i : Fin 5) : AnalyticAt ℂ (fun y : P9Pt => y i) z :=
    (ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt z
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact (proj 3).fun_neg
  · exact proj 1
  · exact (proj 0).fun_add ((proj 4).fun_mul (proj 3))
  · exact (proj 2).fun_neg
  · exact (proj 4).fun_neg

private theorem b3_compactModelSky_isCompact : IsCompact {z : P9Pt | CompactModelSky z} := by
  let K := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  let j := fun q : ℂ × ℂ => (![0, 0, q.1, 0, q.2] : P9Pt)
  have hj : Continuous j := by
    apply continuous_pi
    intro k
    fin_cases k <;> simp [j] <;> fun_prop
  have eq : {z : P9Pt | CompactModelSky z} = j '' K := by
    ext z
    constructor
    · rintro ⟨⟨z0, z1, z3⟩, z2, z4⟩
      refine ⟨(z 2, z 4), ⟨?_, ?_⟩, ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right] using z2
      · simpa [Metric.mem_closedBall, dist_zero_right] using z4
      · funext k
        fin_cases k <;> simp [j, z0, z1, z3]
    · rintro ⟨⟨r, s⟩, ⟨hr, hs⟩, rfl⟩
      exact ⟨⟨rfl, rfl, rfl⟩,
        by change ‖r‖ ≤ 1; simpa [Metric.mem_closedBall, dist_zero_right] using hr,
        by change ‖s‖ ≤ 1; simpa [Metric.mem_closedBall, dist_zero_right] using hs⟩
  rw [eq]
  exact ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).image hj

private theorem b3_markedRadialNormalAndFrame_firstDerivative {g : MetricField}
    {ρ R : ℝ} {F : Point → Matrix Index Index ℂ}
    (hg : IsMarkedRadialNormalOn g ρ) (hR : 0 < R) (hF : IsRadialFrameOn g R F) :
    (∀ b c, HasFDerivAt (fun x => g x b c) (0 : Point →L[ℂ] ℂ) 0) ∧
    ∀ m k, HasFDerivAt (fun x => F x m k) (0 : Point →L[ℂ] ℂ) 0 := by
  obtain ⟨hρ, h0, hball⟩ := hg
  have ha := (hball 0 (Metric.mem_ball_self hρ)).1
  have hdet := (hball 0 (Metric.mem_ball_self hρ)).2.1
  have hsym : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c, g x b c = g x c b := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hρ] with x hx
    exact (hball x hx).2.2.1
  have hrad : ∀ᶠ x in 𝓝 (0 : Point), ∀ m,
      (∑ a : Index, ∑ b : Index, connection g (ordinaryMetricInverse g) x a b m * x a * x b) = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hρ] with x hx
    exact (hball x hx).2.2.2
  have hm : FormalNormalMetric.IsMarkedMetric (ActualMarkedMetricTaylor.matrixTaylor g ha) := by
    refine ⟨ActualMarkedMetricTaylor.matrixTaylor_symmetric g ha hsym, ?_⟩
    rw [ActualMarkedMetricTaylor.matrixTaylor_value, h0]
    rfl
  have hn := ActualRadialNormalBridge.geodesicNormal_of_actual_radial g ha hdet hsym hrad
  constructor
  · intro b c
    have h := (ha b c).differentiableAt.hasFDerivAt
    rw [ActualNormalMetricFirstJet.actual_fderiv_zero g ha hm hn b c] at h
    exact h
  · intro m k
    have hFa := (hF.2 0 (Metric.mem_ball_self hR)).1
    let f := fun x : Point => F x m k
    have hf : AnalyticAt ℂ f 0 := hFa m k
    have hd : HasFDerivAt (fun x => fderiv ℂ f x x) (fderiv ℂ f 0) 0 := by
      simpa using hf.fderiv.differentiableAt.hasFDerivAt.clm_apply (hasFDerivAt_id (0 : Point))
    have hprod (a b : Index) :
        HasFDerivAt (fun x : Point => connection g (ordinaryMetricInverse g) x a b m *
          x a * F x b k) (0 : Point →L[ℂ] ℂ) 0 := by
      have hΓ := (analyticAt_connection g 0 ha hdet a b m).differentiableAt.hasFDerivAt
      have hx : HasFDerivAt (fun x : Point => x a)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a) (0 : Point) :=
        hasFDerivAt_apply (𝕜 := ℂ) a 0
      have hΓ0 := ActualNormalMetricFirstJet.actual_connection_zero g ha hdet hsym hm hn a b m
      have hz : HasFDerivAt (fun x : Point => connection g (ordinaryMetricInverse g) x a b m *
          x a) (0 : Point →L[ℂ] ℂ) 0 := by
        have h := hΓ.fun_mul hx
        have he : (connection g (ordinaryMetricInverse g) 0 a b m •
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a) +
            (0 : Point) a • fderiv ℂ (fun y => connection g (ordinaryMetricInverse g) y a b m) 0) =
            (0 : Point →L[ℂ] ℂ) := by
          apply ContinuousLinearMap.ext
          intro v
          simp [hΓ0]
        rw [he] at h
        exact h
      convert hz.fun_mul (hFa b k).differentiableAt.hasFDerivAt using 1
      ext v
      simp
    have hsumInner (a : Index) :
        HasFDerivAt (fun x : Point => ∑ b : Index, connection g (ordinaryMetricInverse g) x a b m *
          x a * F x b k) (0 : Point →L[ℂ] ℂ) 0 := by
      simpa only [Finset.sum_const_zero] using
        (HasFDerivAt.fun_sum (u := Finset.univ) (fun b _ => hprod a b))
    have hsum :
        HasFDerivAt (fun x : Point => ∑ a : Index, ∑ b : Index,
          connection g (ordinaryMetricInverse g) x a b m * x a * F x b k)
          (0 : Point →L[ℂ] ℂ) 0 := by
      simpa only [Finset.sum_const_zero] using
        (HasFDerivAt.fun_sum (u := Finset.univ) (fun a _ => hsumInner a))
    have hz := hd.add hsum
    have he : (fun x : Point => fderiv ℂ f x x + ∑ a : Index, ∑ b : Index,
        connection g (ordinaryMetricInverse g) x a b m * x a * F x b k)
        =ᶠ[𝓝 (0 : Point)] fun _ => (0 : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Point) hR] with x hx
      exact (hF.2 x hx).2.2 m k
    have hfzero : fderiv ℂ f 0 = 0 := by
      simpa only [add_zero] using (hz.congr_of_eventuallyEq he.symm).unique
        (hasFDerivAt_const (0 : ℂ) (0 : Point))
    have h := hf.differentiableAt.hasFDerivAt
    rw [hfzero] at h
    exact h

private def B3SameFirstJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (w : P9Pt) (f f₀ : P9Pt → V) : Prop :=
  f w = f₀ w ∧ ∃ L : P9Pt →L[ℂ] V, HasFDerivAt f L w ∧ HasFDerivAt f₀ L w

private theorem B3SameFirstJet.mul {w : P9Pt} {f f₀ h h₀ : P9Pt → ℂ}
    (hf : B3SameFirstJet w f f₀) (hh : B3SameFirstJet w h h₀) :
    B3SameFirstJet w (fun v => f v * h v) (fun v => f₀ v * h₀ v) := by
  obtain ⟨hf0, Lf, hdf, hdf₀⟩ := hf
  obtain ⟨hh0, Lh, hdh, hdh₀⟩ := hh
  refine ⟨?_, f w • Lh + h w • Lf, hdf.mul hdh, ?_⟩
  · change f w * h w = f₀ w * h₀ w
    rw [hf0, hh0]
  · rw [hf0, hh0]
    exact hdf₀.mul hdh₀

private theorem B3SameFirstJet.sum {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {w : P9Pt} {f f₀ : ι → P9Pt → V} (s : Finset ι)
    (h : ∀ j ∈ s, B3SameFirstJet w (f j) (f₀ j)) :
    B3SameFirstJet w (fun v => ∑ j ∈ s, f j v) (fun v => ∑ j ∈ s, f₀ j v) := by
  classical
  have hd : ∀ j, ∃ L : P9Pt →L[ℂ] V, j ∈ s →
      HasFDerivAt (f j) L w ∧ HasFDerivAt (f₀ j) L w := by
    intro j
    by_cases hj : j ∈ s
    · obtain ⟨L, hL⟩ := (h j hj).2
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun hjs => False.elim (hj hjs)⟩
  choose L hL using hd
  exact ⟨Finset.sum_congr rfl (fun j hj => (h j hj).1), ∑ j ∈ s, L j,
    HasFDerivAt.fun_sum (fun j hj => (hL j hj).1),
    HasFDerivAt.fun_sum (fun j hj => (hL j hj).2)⟩

private theorem B3SameFirstJet.smul_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {w : P9Pt} {f f₀ : P9Pt → ℂ} (h : B3SameFirstJet w f f₀) (L : V) :
    B3SameFirstJet w (fun v => f v • L) (fun v => f₀ v • L) := by
  obtain ⟨h0, _, hd, hd₀⟩ := h
  exact ⟨congrArg (fun c => c • L) h0, _, hd.smul_const L, hd₀.smul_const L⟩

private theorem b3_modelCoordinate_analyticAt (w : P9Pt) (j : Fin 5) :
    AnalyticAt ℂ (fun x : P9Pt => x j) w :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j).analyticAt w

private theorem b3_hitBase_analyticAt (c : Bool × Bool) (w : P9Pt) :
    AnalyticAt ℂ (hitBase c) w := by
  rw [analyticAt_pi_iff]
  intro p
  unfold hitBase
  split_ifs
  · exact analyticAt_const
  · exact b3_modelCoordinate_analyticAt w 0
  · exact b3_modelCoordinate_analyticAt w 1
  · exact b3_modelCoordinate_analyticAt w 2

private theorem b3_nullDir_analyticAt (c : Bool × Bool) (w : P9Pt) (p : Index) :
    AnalyticAt ℂ (fun v => nullDir c (hitDir v) p) w := by
  unfold nullDir hitDir p1Spinor
  split_ifs
  · exact analyticAt_const
  · exact analyticAt_const.fun_mul (b3_modelCoordinate_analyticAt w 4)
  · exact (b3_modelCoordinate_analyticAt w 3).fun_mul analyticAt_const
  · exact (b3_modelCoordinate_analyticAt w 3).fun_mul (b3_modelCoordinate_analyticAt w 4)

private theorem b3_actualHilbertDifference_firstJet {ι : Type} (e : ι ≃ Bool × Bool) (i : ι)
    {g : MetricField} {ρ R : ℝ} {F : Point → Matrix Index Index ℂ}
    (hg : IsMarkedRadialNormalOn g ρ) (hR : 0 < R) (hF : IsRadialFrameOn g R F)
    (w : P9Pt) (hw : hitBase (e i) w = 0) :
    let gap := fun v => hilbertForm g F e i v -
      hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) e i v
    gap w = 0 ∧ HasFDerivAt gap (0 : P9Pt →L[ℂ] Covector) w := by
  have ⟨hG, hE⟩ := b3_markedRadialNormalAndFrame_firstDerivative hg hR hF
  have hbase := (b3_hitBase_analyticAt (e i) w).differentiableAt.hasFDerivAt
  have hmetric (p q : Index) :
      B3SameFirstJet w (fun v => g (hitBase (e i) v) p q) (fun _ => FixedTangent.metric p q) := by
    refine ⟨by simp only [hw, hg.2.1], 0, ?_, hasFDerivAt_const _ _⟩
    have h := hG p q
    rw [← hw] at h
    simpa only [ContinuousLinearMap.zero_comp, Function.comp_def] using h.comp w hbase
  have hframe (p q : Index) : B3SameFirstJet w (fun v => F (hitBase (e i) v) p q)
      (fun _ => (1 : Matrix Index Index ℂ) p q) := by
    refine ⟨by simp only [hw, hF.1], 0, ?_, hasFDerivAt_const _ _⟩
    have h := hE p q
    rw [← hw] at h
    simpa only [ContinuousLinearMap.zero_comp, Function.comp_def] using h.comp w hbase
  have hdir (p : Index) :
      B3SameFirstJet w (fun v => canonDir F (e i) v p) (fun v => canonDir (fun _ => 1) (e i) v p) := by
    unfold canonDir Matrix.mulVec dotProduct
    apply B3SameFirstJet.sum Finset.univ
    intro q _
    have hd := (b3_nullDir_analyticAt (e i) w q).differentiableAt.hasFDerivAt
    exact (hframe p q).mul ⟨rfl, _, hd, hd⟩
  have hcovec (q : Index) : B3SameFirstJet w (fun v => hilbertCovec g F (e i) v q)
      (fun v => hilbertCovec (fun _ => FixedTangent.metric) (fun _ => 1) (e i) v q) := by
    unfold hilbertCovec
    apply B3SameFirstJet.sum Finset.univ
    intro p _
    exact (hdir p).mul (hmetric p q)
  have h : B3SameFirstJet w (hilbertForm g F e i)
      (hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) e i) := by
    unfold hilbertForm
    apply B3SameFirstJet.sum Finset.univ
    intro q _
    exact (hcovec q).smul_const (hitCoordCLM (e i) q)
  obtain ⟨hv, _, hd, hd₀⟩ := h
  exact ⟨sub_eq_zero.mpr hv, by simpa only [sub_self] using hd.fun_sub hd₀⟩

private theorem b3_isOpen_modelTube (δ R : ℝ) : IsOpen (k5Tube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

private theorem b3_analyticAt_k5AlphaCLM (z : P9Pt) : AnalyticAt ℂ k5AlphaCLM z := by
  unfold k5AlphaCLM
  exact (analyticAt_const.fun_add
    ((b3_modelCoordinate_analyticAt z 2).fun_smul analyticAt_const)).fun_add
    ((b3_modelCoordinate_analyticAt z 3).fun_smul analyticAt_const)

private theorem b3_actualHilbertGap_firstJet_on_compactSky {P : GenerationPresentation}
    (hP : IsGenerationPresentation P) {g : MetricField} {ρ R : ℝ}
    {F : Point → Matrix Index Index ℂ}
    (hg : IsMarkedRadialNormalOn g ρ) (hR : 0 < R) (hF : IsRadialFrameOn g R F)
    (i : K5Chart) (z : P9Pt) (hz : CompactModelSky z) :
    actualHilbertGap P g F i z = 0 ∧
      HasFDerivAt (actualHilbertGap P g F i) (0 : P9Pt →L[ℂ] Covector) z := by
  have hPres := hP
  obtain ⟨_, _, _, _, hto, _, δ, D, hδ, hD, hcharts⟩ := hPres
  obtain ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩ := hz
  have ht : z ∈ k5Tube δ D :=
    ⟨by simpa [hz0] using hδ, by simpa [hz1] using hδ,
      by simpa [hz3] using hδ, hz2.trans_lt hD, hz4.trans_lt hD⟩
  have hb : hitBase (P.physicalChart i) (P.toPhysical i z) = 0 := by
    rw [hto]
    funext q
    unfold hitBase
    split_ifs <;> simp [generationFlatToPhysical, hz0, hz1, hz3]
  let gp := fun v => hilbertForm g F P.physicalChart i v -
    hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) P.physicalChart i v
  have ⟨hgp, hdgp⟩ := b3_actualHilbertDifference_firstJet P.physicalChart i hg hR hF
    (P.toPhysical i z) hb
  change gp (P.toPhysical i z) = 0 at hgp
  change HasFDerivAt gp (0 : P9Pt →L[ℂ] Covector) (P.toPhysical i z) at hdgp
  have ha := (hcharts i).1 z ht
  have hd : HasFDerivAt (fun u => generationHilbertFrameSign i • gp (P.toPhysical i u))
      (0 : P9Pt →L[ℂ] Covector) z := by
    have hc : HasFDerivAt (fun u => gp (P.toPhysical i u))
        (0 : P9Pt →L[ℂ] Covector) z := by
      simpa only [ContinuousLinearMap.zero_comp, Function.comp_def] using
        hdgp.comp z ha.differentiableAt.hasFDerivAt
    convert hc.fun_const_smul (c := generationHilbertFrameSign i) using 1
    ext v w
    simp only [_root_.zero_apply, _root_.smul_apply, smul_eq_mul, mul_zero]
  have hgps : generationHilbertFrameSign i • gp (P.toPhysical i z) = 0 := by
    rw [hgp]
    ext v
    simp only [_root_.zero_apply, _root_.smul_apply, smul_eq_mul, mul_zero]
  have hdcomp : HasFDerivAt (fun u => (generationHilbertFrameSign i •
      gp (P.toPhysical i u)).comp (fderiv ℂ (P.toPhysical i) u))
      (0 : P9Pt →L[ℂ] Covector) z := by
    have h := hd.clm_comp ha.fderiv.differentiableAt.hasFDerivAt
    rw [hgps] at h
    convert h using 1
    ext v w
    simp
  have he (u : P9Pt) (hu : u ∈ k5Tube δ D) :
      (generationHilbertFrameSign i • gp (P.toPhysical i u)).comp
        (fderiv ℂ (P.toPhysical i) u) = actualHilbertGap P g F i u := by
    rw [actualHilbertGap, ← ((hcharts i).2 u hu).2.2]
    simp only [gp, smul_sub, ContinuousLinearMap.sub_comp]
  refine ⟨?_, hdcomp.congr_of_eventuallyEq ?_⟩
  · rw [← he z ht, hgps, ContinuousLinearMap.zero_comp]
  · filter_upwards [(b3_isOpen_modelTube δ D).mem_nhds ht] with u hu
    exact (he u hu).symm

private theorem b3_flatRowsUnit (r s : ℂ) : (flatRows r s).det ≠ 0 := by
  let B : Matrix Basis5 Basis5 ℂ :=
    ![![1, 0, r, s, 0], ![0, 0, -1, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, -1, 0] ]
  have inv : flatRows r s * B = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [flatRows, B, Fin.sum_univ_succ]
  have h := congrArg Matrix.det inv
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

private theorem b3_systemOnMarkedSky (α : P9Pt → Covector) (x : P9Pt)
    (value : α x = k5AlphaCLM x)
    (derivative : fderiv ℂ α x = fderiv ℂ k5AlphaCLM x) :
    system (fun i => α x (basis i)) (fun j i => formDeriv α x (basis j) (basis i)) =
      flatRows (x 2) (x 3) := by
  have hd : HasFDerivAt k5AlphaCLM
      (((0 : P9Pt →L[ℂ] Covector) +
        (ContinuousLinearMap.proj 2 : Covector).smulRight
          (ContinuousLinearMap.proj 1 : Covector)) +
        (ContinuousLinearMap.proj 3 : Covector).smulRight
          (ContinuousLinearMap.proj 4 : Covector)) x :=
    ((hasFDerivAt_const (ContinuousLinearMap.proj 0 : Covector) x).fun_add
      ((hasFDerivAt_apply (𝕜 := ℂ) (2 : Fin 5) x).smul_const
        (ContinuousLinearMap.proj 1 : Covector))).fun_add
      ((hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 5) x).smul_const
        (ContinuousLinearMap.proj 4 : Covector))
  have eval (v w : P9Pt) : formDeriv α x v w =
      (v 2 * w 1 + v 3 * w 4) - (w 2 * v 1 + w 3 * v 4) := by
    unfold formDeriv
    rw [derivative, hd.fderiv]
    change (0 + v 2 * w 1 + v 3 * w 4) - (0 + w 2 * v 1 + w 3 * v 4) = _
    simp
  ext i j
  refine Fin.cases ?_ (fun r => ?_) i
  · fin_cases j <;> norm_num [system, flatRows, value, k5AlphaCLM, basis, Pi.single_apply]
  · simp only [system, Fin.cases_succ]
    fin_cases r <;> fin_cases j <;>
      norm_num [flatRows, value, k5AlphaCLM, eval, basis, Pi.single_apply]

private def b3_evalDeriv (u v : P9Pt) : (P9Pt →L[ℂ] Covector) →L[ℂ] ℂ :=
  (ContinuousLinearMap.apply ℂ ℂ v).comp (ContinuousLinearMap.apply ℂ Covector u)

private theorem b3_fderiv_pathForm {γ : P9Pt → Covector} {z : P9Pt}
    (hγ : DifferentiableAt ℂ γ z) (t : ℂ) :
    fderiv ℂ (generationMoserPathForm γ t) z = fderiv ℂ k5AlphaCLM z + t • fderiv ℂ γ z :=
  (((b3_analyticAt_k5AlphaCLM z).differentiableAt.hasFDerivAt).fun_add
    (hγ.hasFDerivAt.fun_const_smul (c := t))).fderiv

private theorem b3_scalar_mul_hasFDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z : E} {f b : E → ℂ} (hf : DifferentiableAt ℂ f z) (hb : HasFDerivAt b (0 : E →L[ℂ] ℂ) z)
    (hb0 : b z = 0) : HasFDerivAt (fun w => f w * b w) (0 : E →L[ℂ] ℂ) z := by
  have h := hf.hasFDerivAt.fun_mul hb
  have he : f z • (0 : E →L[ℂ] ℂ) + b z • fderiv ℂ f z = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    simp [hb0]
  rw [he] at h
  exact h

private theorem b3_prescribedMoserField_zero_firstJet {γ : P9Pt → Covector} (z : P9Pt) (t : ℂ)
    (hγA : AnalyticAt ℂ γ z) (hγ0 : γ z = 0)
    (hγD : HasFDerivAt γ (0 : P9Pt →L[ℂ] Covector) z) :
    let Y := fun w => canonicalField (generationMoserPathForm γ t) (γ w) w
    Y z = 0 ∧ HasFDerivAt Y (0 : P9Pt →L[ℂ] P9Pt) z := by
  let α := generationMoserPathForm γ t
  let a := fun w j => α w (basis j)
  let A : P9Pt → Matrix Basis5 Basis5 ℂ := fun w => system (a w)
    (fun j i => formDeriv α w (basis j) (basis i))
  let b := fun w => rhs (a w) (fun j => γ w (basis j))
  have hα : AnalyticAt ℂ α z := (b3_analyticAt_k5AlphaCLM z).fun_add (hγA.fun_const_smul (c := t))
  have hα0 : α z = k5AlphaCLM z := by
    change k5AlphaCLM z + t • γ z = _
    rw [hγ0]
    ext v
    simp
  have hαD : fderiv ℂ α z = fderiv ℂ k5AlphaCLM z := by
    rw [show fderiv ℂ α z = _ from b3_fderiv_pathForm hγA.differentiableAt t, hγD.fderiv]
    ext v w
    simp
  have hAflat : A z = flatRows (z 2) (z 3) := b3_systemOnMarkedSky α z hα0 hαD
  have hdet : (A z).det ≠ 0 := hAflat ▸ b3_flatRowsUnit _ _
  have ha (j : Basis5) : AnalyticAt ℂ (fun w => a w j) z :=
    ((ContinuousLinearMap.apply ℂ ℂ (basis j)).analyticAt _).comp hα
  have hw (j i : Basis5) : AnalyticAt ℂ (fun w => formDeriv α w (basis j) (basis i)) z :=
    (((b3_evalDeriv (basis j) (basis i)).analyticAt _).comp hα.fderiv).fun_sub
      (((b3_evalDeriv (basis i) (basis j)).analyticAt _).comp hα.fderiv)
  have hA (i j : Basis5) : AnalyticAt ℂ (fun w => A w i j) z := by
    refine Fin.cases (ha j) (fun r => ?_) i
    exact ((ha 0).fun_mul (hw j r.succ)).fun_sub ((ha r.succ).fun_mul (hw j 0))
  have hg (j : Basis5) : HasFDerivAt (fun w => γ w (basis j)) (0 : P9Pt →L[ℂ] ℂ) z := by
    simpa only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.apply_apply, Function.comp_def] using
      ((ContinuousLinearMap.apply ℂ ℂ (basis j)).hasFDerivAt).comp z hγD
  have hg0 (j : Basis5) : γ z (basis j) = 0 := by simp [hγ0]
  have hb0 : b z = 0 := by
    funext j
    refine Fin.cases ?_ (fun r => ?_) j
    · rfl
    · simp [b, rhs, hg0]
  have hb (j : Basis5) : HasFDerivAt (fun w => b w j) (0 : P9Pt →L[ℂ] ℂ) z := by
    refine Fin.cases (hasFDerivAt_const (0 : ℂ) z) (fun r => ?_) j
    have h1 := b3_scalar_mul_hasFDerivAt_zero (ha 0).differentiableAt (hg r.succ) (hg0 r.succ)
    have h2 := b3_scalar_mul_hasFDerivAt_zero (ha r.succ).differentiableAt (hg 0) (hg0 0)
    change HasFDerivAt (fun w => -(a w 0 * γ w (basis r.succ) - a w r.succ * γ w (basis 0)))
      (0 : P9Pt →L[ℂ] ℂ) z
    simpa only [sub_self, neg_zero] using (h1.fun_sub h2).fun_neg
  change (A z)⁻¹.mulVec (b z) = 0 ∧ HasFDerivAt (fun w => (A w)⁻¹.mulVec (b w)) (0 : P9Pt →L[ℂ] P9Pt) z
  refine ⟨by rw [hb0, Matrix.mulVec_zero], ?_⟩
  apply hasFDerivAt_pi''
  intro i
  change HasFDerivAt (fun w => ∑ j : Basis5, (A w)⁻¹ i j * b w j) (0 : P9Pt →L[ℂ] ℂ) z
  simpa only [Finset.sum_const_zero] using
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      b3_scalar_mul_hasFDerivAt_zero
        (AnalyticMatrixInverse.analyticAt_inverse_component A hA hdet i j).differentiableAt
        (hb j) (congrFun hb0 j)))

private theorem b3_fderiv_spatialSlice {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {γ : U × P9Pt → Covector} (q : U × P9Pt) (hγ : DifferentiableAt ℂ γ q) :
    fderiv ℂ (fun w => γ (q.1, w)) q.2 =
      (fderiv ℂ γ q).comp (ContinuousLinearMap.inr ℂ U P9Pt) := by
  have hSlice := (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) q.2)
  have h := (hγ.hasFDerivAt.comp q.2 hSlice).fderiv
  have hinr : (0 : P9Pt →L[ℂ] U).prod (ContinuousLinearMap.id ℂ P9Pt) =
      ContinuousLinearMap.inr ℂ U P9Pt := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  simpa only [Function.comp_def, id_eq, hinr] using h

private theorem b3_field_near_compactSky
    (hGapA : T_6_3_analytic_at_actual_hilbert_gap_joint)
    (hFieldC : T_6_3_construct_analytic_field)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (p : U) (t : ℂ) (z : P9Pt) (hz : CompactModelSky z)
    {ρ R : ℝ} (hNormal : IsMarkedRadialNormalOn (g p) ρ) (hR : 0 < R)
    (hRadial : IsRadialFrameOn (g p) R (F p))
    (hG : ∀ a b, AnalyticAt ℂ (fun q : U × Point => g q.1 q.2 a b) (p, 0))
    (hF : ∀ a b, AnalyticAt ℂ (fun q : U × Point => F q.1 q.2 a b) (p, 0)) :
    (AnalyticAt ℂ (actualGenerationMoserField P i g F) (p, t, z) ∧
      (∀ᶠ v in 𝓝 (p, t, z), actualMoserHorizontal P i g F v (actualGenerationMoserField P i g F v)) ∧
      actualGenerationMoserField P i g F (p, t, z) = 0 ∧
      HasFDerivAt (fun w => actualGenerationMoserField P i g F (p, t, w)) (0 : P9Pt →L[ℂ] P9Pt) z) ∧
      ∀ᶠ v in 𝓝 (p, t, z), ∀ y,
        y = actualGenerationMoserField P i g F v ↔ actualMoserHorizontal P i g F v y := by
  have hPres := hP
  obtain ⟨_, _, _, _, hto, _, δ, D, hδ, hD, hcharts⟩ := hPres
  obtain ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩ := hz
  have htube : z ∈ k5Tube δ D :=
    ⟨by simpa [hz0] using hδ, by simpa [hz1] using hδ, by simpa [hz3] using hδ,
      hz2.trans_lt hD, hz4.trans_lt hD⟩
  have hbase : hitBase (P.physicalChart i) (P.toPhysical i z) = 0 := by
    rw [hto]
    funext b
    unfold hitBase
    split_ifs <;> simp [generationFlatToPhysical, hz0, hz1, hz3]
  let γ := fun q : U × P9Pt => actualHilbertGap P (g q.1) (F q.1) i q.2
  have hγA : AnalyticAt ℂ γ (p, z) :=
    hGapA P i g F (p, z) ((hcharts i).1 z htube)
      (fun a b => by simpa only [hbase] using hG a b)
      (fun a b => by simpa only [hbase] using hF a b)
  have hγSlice : AnalyticAt ℂ (fun w => γ (p, w)) z :=
    hγA.comp (f := fun w => (p, w)) (analyticAt_const.prod analyticAt_id)
  have ⟨hγVal, hγDer⟩ := b3_actualHilbertGap_firstJet_on_compactSky hP hNormal hR hRadial i z
    ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩
  let cut := fun v : U × ℂ × P9Pt => (v.1, v.2.2)
  let space := fun v : U × ℂ × P9Pt => v.2.2
  let theta := fun v : U × ℂ × P9Pt => v.2.1
  let form := fun v : U × ℂ × P9Pt => generationMoserPathForm (fun w => γ (v.1, w)) v.2.1
  have hSpace : AnalyticAt ℂ space (p, t, z) := analyticAt_snd.comp analyticAt_snd
  have hTheta : AnalyticAt ℂ theta (p, t, z) := analyticAt_fst.comp analyticAt_snd
  have hCut : AnalyticAt ℂ cut (p, t, z) := analyticAt_fst.prod hSpace
  have hGap : AnalyticAt ℂ (fun v => γ (cut v)) (p, t, z) := hγA.comp (f := cut) (x := (p, t, z)) hCut
  have hFlat : AnalyticAt ℂ (fun v => k5AlphaCLM (space v)) (p, t, z) :=
    (b3_analyticAt_k5AlphaCLM z).comp (f := space) (x := (p, t, z)) hSpace
  have hAform : AnalyticAt ℂ (fun v => form v (space v)) (p, t, z) :=
    hFlat.fun_add (hTheta.fun_smul hGap)
  have hDflat : AnalyticAt ℂ (fun v => fderiv ℂ k5AlphaCLM (space v)) (p, t, z) :=
    (b3_analyticAt_k5AlphaCLM z).fderiv.comp (f := space) (x := (p, t, z)) hSpace
  have hDgap : AnalyticAt ℂ (fun v => fderiv ℂ γ (cut v)) (p, t, z) :=
    hγA.fderiv.comp (f := cut) (x := (p, t, z)) hCut
  have hAnear : ∀ᶠ v in 𝓝 (p, t, z), AnalyticAt ℂ γ (cut v) :=
    hCut.continuousAt.tendsto.eventually hγA.eventually_analyticAt
  have hJac (u w : P9Pt) :
      AnalyticAt ℂ (fun v => fderiv ℂ (form v) (space v) u w) (p, t, z) := by
    let evalGap := (ContinuousLinearMap.apply ℂ ℂ w).comp
      (ContinuousLinearMap.apply ℂ Covector ((0 : U), u))
    have hAnalytic := (((b3_evalDeriv u w).analyticAt _).comp hDflat).fun_add
      (hTheta.fun_mul ((evalGap.analyticAt _).comp hDgap))
    apply hAnalytic.congr
    filter_upwards [hAnear] with v hv
    have hSlice : AnalyticAt ℂ (fun w : P9Pt => γ (v.1, w)) (space v) :=
      hv.comp (f := fun w : P9Pt => (v.1, w)) (x := space v) (analyticAt_const.prod analyticAt_id)
    have h := b3_fderiv_pathForm hSlice.differentiableAt v.2.1
    have hSliceD := b3_fderiv_spatialSlice (cut v) hv.differentiableAt
    change _ = fderiv ℂ (generationMoserPathForm (fun w => γ (v.1, w)) v.2.1) (space v) u w
    rw [h, hSliceD]
    simp only [b3_evalDeriv, evalGap, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.inr_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, theta, Function.comp_def]
  have hFormDeriv (j l : Basis5) :
      AnalyticAt ℂ (fun v => formDeriv (form v) (space v) (basis j) (basis l)) (p, t, z) :=
    (hJac (basis j) (basis l)).fun_sub (hJac (basis l) (basis j))
  have hValue : form (p, t, z) z = k5AlphaCLM z := by
    change k5AlphaCLM z + t • actualHilbertGap P (g p) (F p) i z = _
    rw [hγVal]
    ext v
    simp
  have hDeriv : fderiv ℂ (form (p, t, z)) z = fderiv ℂ k5AlphaCLM z := by
    change fderiv ℂ (generationMoserPathForm (fun w => γ (p, w)) t) z = _
    rw [b3_fderiv_pathForm hγSlice.differentiableAt t]
    change _ + t • fderiv ℂ (actualHilbertGap P (g p) (F p) i) z = _
    rw [hγDer.fderiv]
    ext v w
    simp
  have hAcomp (j : Basis5) : AnalyticAt ℂ (fun v => form v (space v) (basis j)) (p, t, z) :=
    ((ContinuousLinearMap.apply ℂ ℂ (basis j)).analyticAt _).comp hAform
  have hGcomp (j : Basis5) : AnalyticAt ℂ (fun v => γ (cut v) (basis j)) (p, t, z) :=
    ((ContinuousLinearMap.apply ℂ ℂ (basis j)).analyticAt _).comp hGap
  obtain ⟨hField, hUnique⟩ :=
    hFieldC (E := U × ℂ × P9Pt) form (fun v => γ (cut v)) space (p, t, z)
      hAcomp hGcomp hFormDeriv hValue hDeriv
  refine ⟨⟨hField, ?_, b3_prescribedMoserField_zero_firstJet z t hγSlice hγVal hγDer⟩, hUnique⟩
  filter_upwards [hUnique] with v hv
  exact (hv _).mp rfl

private theorem b3_moserPathSolves_unique
    (hLip : T_6_3_analytic_moser_field_lipschitz_near)
    (hLoc : T_6_3_moser_trajectories_eq_locally_on)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (Y : U × ℂ × P9Pt → P9Pt) (q : U × P9Pt) (f g : MoserPath)
    (hf : MoserPathSolves Y q f) (hg : MoserPathSolves Y q g) : f = g := by
  let fR := moserPathAt f
  let gR := moserPathAt g
  let field := fun (t : ℝ) (x : P9Pt) => Y (q.1, (t : ℂ), x)
  let eqs := {t : ℝ | fR t = gR t}
  have hfc : Continuous fR := f.continuous.comp continuous_projIcc
  have hgc : Continuous gR := g.continuous.comp continuous_projIcc
  have hClosed : IsClosed eqs := isClosed_eq hfc hgc
  have hLocal (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (he : t ∈ eqs) : t ∈ interior eqs := by
    let v := fun w : ℂ × P9Pt => Y (q.1, w)
    have he' : fR t = gR t := he
    have hx : (Set.projIcc 0 1 zero_le_one t : ℝ) = t :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht))
    have hY := hf.2.1 (Set.projIcc 0 1 zero_le_one t)
    change AnalyticAt ℂ Y (q.1, ((Set.projIcc 0 1 zero_le_one t : ℝ) : ℂ), fR t) at hY
    rw [hx] at hY
    have hAn : AnalyticAt ℂ v ((t : ℂ), fR t) :=
      hY.comp (f := fun u : ℂ × P9Pt => (q.1, u)) (x := ((t : ℂ), fR t))
        (analyticAt_const.prod analyticAt_id)
    obtain ⟨r, L, hr, hL⟩ := hLip v t (fR t) hAn
    let B := Metric.ball (fR t) r
    have hB : B ∈ 𝓝 (fR t) := Metric.ball_mem_nhds _ hr
    have hB' : B ∈ 𝓝 (gR t) := he' ▸ hB
    have hF : ∀ᶠ u in 𝓝 t, HasDerivAt fR (field u (fR u)) u ∧ fR u ∈ B := by
      filter_upwards [isOpen_Ioo.mem_nhds ht, hfc.continuousAt hB] with u hu hfu
      exact ⟨hf.2.2 u hu, hfu⟩
    have hG : ∀ᶠ u in 𝓝 t, HasDerivAt gR (field u (gR u)) u ∧ gR u ∈ B := by
      filter_upwards [isOpen_Ioo.mem_nhds ht, hgc.continuousAt hB'] with u hu hgu
      exact ⟨hg.2.2 u hu, hgu⟩
    have hEq := hLoc field fR gR B L t Set.univ ordConnected_univ (Set.mem_univ t)
      hfc.continuousOn hgc.continuousOn hL
      (hF.mono fun _ h _ => h) (hG.mono fun _ h _ => h) he'
    exact mem_interior_iff_mem_nhds.mpr (hEq.mono fun u h => h (Set.mem_univ u))
  have hstart : (moserInitialTime : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num [moserInitialTime]
  have hInit : (moserInitialTime : ℝ) ∈ eqs := by
    change f (Set.projIcc 0 1 zero_le_one (moserInitialTime : ℝ)) =
      g (Set.projIcc 0 1 zero_le_one (moserInitialTime : ℝ))
    rw [Set.projIcc_of_mem zero_le_one moserInitialTime.2, hf.1, hg.1]
  have hEqIoo : Ioo (0 : ℝ) 1 ⊆ interior eqs :=
    isPreconnected_Ioo.subset_of_closure_inter_subset isOpen_interior
      ⟨(moserInitialTime : ℝ), hstart, hLocal _ hstart hInit⟩
      (fun t ht => hLocal t ht.2 (closure_minimal interior_subset hClosed ht.1))
  have hEqIcc : Icc (0 : ℝ) 1 ⊆ eqs := by
    have h := closure_minimal (hEqIoo.trans interior_subset) hClosed
    rw [closure_Ioo zero_ne_one] at h
    exact h
  apply ContinuousMap.ext
  intro s
  have hs : fR s = gR s := hEqIcc s.2
  change f (Set.projIcc 0 1 zero_le_one (s : ℝ)) =
    g (Set.projIcc 0 1 zero_le_one (s : ℝ)) at hs
  simpa only [Set.projIcc_of_mem zero_le_one s.2] using hs

private theorem b3_contactMultiplier_from_radialNormal
    (hGapA : T_6_3_analytic_at_actual_hilbert_gap_joint)
    (hFieldC : T_6_3_construct_analytic_field)
    (hTraj : T_6_3_analytic_moser_trajectory_contact_multiplier)
    (hEndJet : T_6_3_physical_moser_endpoint_first_jet)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (p : U) (z : P9Pt) (hz : CompactModelSky z) {ρ R : ℝ}
    (hNormal : IsMarkedRadialNormalOn (g p) ρ) (hR : 0 < R)
    (hRadial : IsRadialFrameOn (g p) R (F p))
    (hG : ∀ a b, AnalyticAt ℂ (fun q : U × Point => g q.1 q.2 a b) (p, 0))
    (hF : ∀ a b, AnalyticAt ℂ (fun q : U × Point => F q.1 q.2 a b) (p, 0)) :
    ∃ (Φ : U × P9Pt → MoserPath) (m : U × P9Pt → ℂ),
      let M := fun q => P.toPhysical i (Φ q moserFinalTime)
      AnalyticAt ℂ Φ (p, z) ∧ AnalyticAt ℂ M (p, z) ∧ AnalyticAt ℂ m (p, z) ∧
      Φ (p, z) = ContinuousMap.const Segment z ∧
      M (p, z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun w => M (p, w)) z = fderiv ℂ generationFlatToPhysical z ∧
      (∀ᶠ q in 𝓝 (p, z), ∀ t : Segment, Φ q t = q.2 +
        (∫ s in (moserInitialTime : ℝ)..(t : ℝ),
          actualMoserRescaledField P i g F
            (q.1, ((Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ) : ℂ),
              moserPathAt (Φ q) s))) ∧
      ∀ᶠ q in 𝓝 (p, z),
        m q = actualMoserPathMultiplier P i g F q (Φ q) ∧ m q ≠ 0 ∧
        actualMoserPullback P i g F M m q := by
  let θ := fun s : ℂ => 3 * s - 1
  let ready := fun q : U × ℂ × P9Pt => (q.1, θ q.2.1, q.2.2)
  let field := actualGenerationMoserField P i g F
  let Y := actualMoserRescaledField P i g F
  let γ := fun u => actualHilbertGap P (g u) (F u) i
  have hPres := hP
  obtain ⟨_, _, _, _, hto, _, δ, D, hδ, hD, hCharts⟩ := hPres
  obtain ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩ := hz
  have hTube : z ∈ k5Tube δ D :=
    ⟨by simpa [hz0] using hδ, by simpa [hz1] using hδ, by simpa [hz3] using hδ,
      hz2.trans_lt hD, hz4.trans_lt hD⟩
  have hχ := (hCharts i).1 z hTube
  have hBase : hitBase (P.physicalChart i) (P.toPhysical i z) = 0 := by
    rw [hto]
    funext b
    unfold hitBase
    split_ifs <;> simp [generationFlatToPhysical, hz0, hz1, hz3]
  have hγ : AnalyticAt ℂ (fun q : U × P9Pt => γ q.1 q.2) (p, z) :=
    hGapA P i g F (p, z) hχ
      (fun a b => by simpa only [hBase] using hG a b)
      (fun a b => by simpa only [hBase] using hF a b)
  have hγ0 : γ p z = 0 :=
    (b3_actualHilbertGap_firstJet_on_compactSky hP hNormal hR hRadial i z
      ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩).1
  have hθ (s : ℂ) : AnalyticAt ℂ θ s :=
    (analyticAt_const.fun_mul analyticAt_id).fun_sub analyticAt_const
  have hθ0 : θ ((moserInitialTime : ℝ) : ℂ) = 0 := by norm_num [θ, moserInitialTime]
  have hθ1 : θ ((moserFinalTime : ℝ) : ℂ) = 1 := by norm_num [θ, moserFinalTime]
  have hClock (s : ℝ) : HasDerivAt (fun t : ℝ => θ (t : ℂ)) (3 : ℂ) s := by
    have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
    simpa only [θ, mul_one] using (hc.const_mul (3 : ℂ)).sub_const 1
  have hData (t : ℂ) := (b3_field_near_compactSky hGapA hFieldC P hP i g F p t z
    ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩ hNormal hR hRadial hG hF).1
  have hReady (q : U × ℂ × P9Pt) : AnalyticAt ℂ ready q := by
    have ht : AnalyticAt ℂ (fun v : U × ℂ × P9Pt => v.2.1) q := analyticAt_fst.comp analyticAt_snd
    have hs : AnalyticAt ℂ (fun v : U × ℂ × P9Pt => v.2.2) q := analyticAt_snd.comp analyticAt_snd
    have hTime : AnalyticAt ℂ (fun v : U × ℂ × P9Pt => θ v.2.1) q :=
      (hθ q.2.1).comp (f := fun v : U × ℂ × P9Pt => v.2.1) (x := q) ht
    exact analyticAt_fst.prod (hTime.prod hs)
  have hY (t : Segment) : AnalyticAt ℂ Y (p, ((t : ℝ) : ℂ), z) :=
    ((hData (θ ((t : ℝ) : ℂ))).1.comp (f := ready) (x := (p, ((t : ℝ) : ℂ), z))
      (hReady (p, ((t : ℝ) : ℂ), z))).fun_const_smul (c := (3 : ℂ))
  have h0 (t : Segment) : Y (p, ((t : ℝ) : ℂ), z) = 0 := by
    change (3 : ℂ) • field (p, θ ((t : ℝ) : ℂ), z) = 0
    have hfield : field (p, θ ((t : ℝ) : ℂ), z) = 0 := (hData (θ ((t : ℝ) : ℂ))).2.2.1
    rw [hfield]
    simp
  have hYd (t : Segment) :
      HasFDerivAt (fun w => Y (p, ((t : ℝ) : ℂ), w)) (0 : P9Pt →L[ℂ] P9Pt) z := by
    have h := ((hData (θ ((t : ℝ) : ℂ))).2.2.2).fun_const_smul (c := (3 : ℂ))
    have he : (3 : ℂ) • (0 : P9Pt →L[ℂ] P9Pt) = 0 := by ext v j; simp
    rw [he] at h
    exact h
  have hContact (t : Segment) : ∀ᶠ q in 𝓝 (p, ((t : ℝ) : ℂ), z),
      let α := generationMoserPathForm (γ q.1) (θ q.2.1)
      α q.2.2 (Y q) = 0 ∧ ∀ w, α q.2.2 w = 0 →
        formDeriv α q.2.2 (Y q) w = -((3 : ℂ) * γ q.1 q.2.2 w) := by
    have hc : ContinuousAt ready (p, ((t : ℝ) : ℂ), z) := (hReady _).continuousAt
    filter_upwards [hc.tendsto.eventually ((hData (θ ((t : ℝ) : ℂ))).2.1)] with q hq
    let α := generationMoserPathForm (γ q.1) (θ q.2.1)
    let u := field (ready q)
    have hh : α q.2.2 u = 0 := hq.1
    refine ⟨?_, ?_⟩
    · change α q.2.2 ((3 : ℂ) • u) = 0
      simp [map_smul, hh]
    · intro w hw
      have ho : formDeriv α q.2.2 u w = -γ q.1 q.2.2 w := hq.2 w hw
      change formDeriv α q.2.2 ((3 : ℂ) • u) w = -((3 : ℂ) * γ q.1 q.2.2 w)
      simp only [formDeriv, map_smul, _root_.smul_apply, smul_eq_mul] at ho ⊢
      rw [← mul_sub, ho]
      ring
  obtain ⟨Φ, m, hΦ, hΦ0, hJet, hI, hm, hPull⟩ := hTraj γ θ (3 : ℂ) Y p z
    moserInitialTime moserFinalTime (by norm_num [moserInitialTime])
    (by norm_num [moserFinalTime]) (by norm_num [moserInitialTime, moserFinalTime])
    hθ0 hθ hClock hγ hγ0 hY h0 hYd hContact
  let read := fun q => Φ q moserFinalTime
  let M := fun q => P.toPhysical i (read q)
  have hRead0 : read (p, z) = z := congrArg (fun f : MoserPath => f moserFinalTime) hΦ0
  have hReadAnalytic : AnalyticAt ℂ read (p, z) := by
    have hEval : AnalyticAt ℂ (fun f : MoserPath => f moserFinalTime) (Φ (p, z)) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := MoserPath) (F := P9Pt)
        (ContinuousMap.evalCLM ℂ moserFinalTime) _
    exact hEval.comp (f := Φ) (x := (p, z)) hΦ
  have hMAnalytic : AnalyticAt ℂ M (p, z) :=
    (hRead0.symm ▸ hχ).comp (f := read) (x := (p, z)) hReadAnalytic
  obtain ⟨hValue, hDeriv⟩ := hEndJet hP i z ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩
    (fun w => read (p, w)) hRead0 (hJet moserFinalTime)
  refine ⟨Φ, m, hΦ, hMAnalytic, hm, hΦ0, hValue, hDeriv, hI, ?_⟩
  have hChartNear : ∀ᶠ q in 𝓝 (p, z), AnalyticAt ℂ (P.toPhysical i) (read q) := by
    have h := hReadAnalytic.continuousAt.tendsto
    rw [hRead0] at h
    exact h.eventually hχ.eventually_analyticAt
  filter_upwards [hPull, hChartNear, hReadAnalytic.eventually_analyticAt] with q hq hqχ hqA
  refine ⟨hq.1, hq.2.1, ?_⟩
  intro v
  have hSlice : AnalyticAt ℂ (fun w => read (q.1, w)) q.2 :=
    hqA.comp (f := fun w : P9Pt => (q.1, w)) (x := q.2) (analyticAt_const.prod analyticAt_id)
  have hdM : fderiv ℂ (fun w => M (q.1, w)) q.2 =
      (fderiv ℂ (P.toPhysical i) (read q)).comp (fderiv ℂ (fun w => read (q.1, w)) q.2) :=
    (hqχ.differentiableAt.hasFDerivAt.comp q.2 hSlice.differentiableAt.hasFDerivAt).fderiv
  have hSign : generationMoserPathForm (γ q.1) 1 (read q) =
      (generationHilbertFrameSign i • hilbertForm (g q.1) (F q.1) P.physicalChart i (M q)).comp
        (fderiv ℂ (P.toPhysical i) (read q)) := by
    unfold generationMoserPathForm γ actualHilbertGap
    rw [one_smul]
    abel
  have hEq := hq.2.2 v
  change generationMoserPathForm (γ q.1) (θ ((moserFinalTime : ℝ) : ℂ))
    (read q) (fderiv ℂ (fun w => read (q.1, w)) q.2 v) = _ at hEq
  rw [hθ1, hSign] at hEq
  rw [hdM]
  simpa only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul] using hEq

private theorem b3_patch_from_radialNormal
    (hGapA : T_6_3_analytic_at_actual_hilbert_gap_joint)
    (hFieldC : T_6_3_construct_analytic_field)
    (hTraj : T_6_3_analytic_moser_trajectory_contact_multiplier)
    (hEndJet : T_6_3_physical_moser_endpoint_first_jet)
    (hInOpen : T_6_3_eventually_actual_moser_path_in_open)
    (hSolves : T_6_3_moser_path_solves_of_integral)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (p : U) (z : P9Pt) (hz : CompactModelSky z) {ρ R : ℝ}
    (hNormal : IsMarkedRadialNormalOn (g p) ρ) (hR : 0 < R)
    (hRadial : IsRadialFrameOn (g p) R (F p))
    (hG : ∀ a b, AnalyticAt ℂ (fun q : U × Point => g q.1 q.2 a b) (p, 0))
    (hF : ∀ a b, AnalyticAt ℂ (fun q : U × Point => F q.1 q.2 a b) (p, 0)) :
    ∃ (Φ : U × P9Pt → MoserPath) (m : U × P9Pt → ℂ),
      let M := fun q => P.toPhysical i (Φ q moserFinalTime)
      AnalyticAt ℂ Φ (p, z) ∧ AnalyticAt ℂ M (p, z) ∧ AnalyticAt ℂ m (p, z) ∧
      Φ (p, z) = ContinuousMap.const Segment z ∧ M (p, z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun w => M (p, w)) z = fderiv ℂ generationFlatToPhysical z ∧
      ∀ᶠ q in 𝓝 (p, z), ActualMoserPathData P i g F q (Φ q) (m q) ∧
        actualMoserPullback P i g F M m q := by
  obtain ⟨Φ, m, hΦ, hM, hm, hΦ0, hM0, hMd, hIntegral, hPull⟩ :=
    b3_contactMultiplier_from_radialNormal hGapA hFieldC hTraj hEndJet P hP i g F p z hz
      hNormal hR hRadial hG hF
  have hPres := hP
  obtain ⟨_, _, _, _, _, _, δ, D, hδ, hD, hCharts⟩ := hPres
  obtain ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩ := hz
  have hTube : z ∈ k5Tube δ D :=
    ⟨by simpa [hz0] using hδ, by simpa [hz1] using hδ, by simpa [hz3] using hδ,
      hz2.trans_lt hD, hz4.trans_lt hD⟩
  let clock := fun s : ℂ => 3 * s - 1
  let source := fun v : U × ℂ × P9Pt => (v.1, clock v.2.1, v.2.2)
  let Y := actualMoserRescaledField P i g F
  let O := {v : U × ℂ × P9Pt | AnalyticAt ℂ Y v ∧ v.2.2 ∈ k5Tube δ D ∧
    ActualMoserRegularAt P i g F (source v)}
  have hSource (v : U × ℂ × P9Pt) : AnalyticAt ℂ source v := by
    have ht : AnalyticAt ℂ (fun q : U × ℂ × P9Pt => q.2.1) v := analyticAt_fst.comp analyticAt_snd
    have hx : AnalyticAt ℂ (fun q : U × ℂ × P9Pt => q.2.2) v := analyticAt_snd.comp analyticAt_snd
    exact analyticAt_fst.prod (((analyticAt_const.fun_mul ht).fun_sub analyticAt_const).prod hx)
  have hO (s : Segment) : (p, ((s : ℝ) : ℂ), z) ∈ interior O := by
    let v : U × ℂ × P9Pt := (p, ((s : ℝ) : ℂ), z)
    have h := b3_field_near_compactSky hGapA hFieldC P hP i g F p
      (clock ((s : ℝ) : ℂ)) z ⟨⟨hz0, hz1, hz3⟩, hz2, hz4⟩ hNormal hR hRadial hG hF
    have hA : AnalyticAt ℂ Y v :=
      (h.1.1.comp (f := source) (x := v) (hSource v)).fun_const_smul (c := (3 : ℂ))
    have hTubeN : ∀ᶠ w : U × ℂ × P9Pt in 𝓝 v, w.2.2 ∈ k5Tube δ D :=
      (continuous_snd.comp continuous_snd).continuousAt ((b3_isOpen_modelTube δ D).mem_nhds hTube)
    have hReg : ∀ᶠ w in 𝓝 (source v), ActualMoserRegularAt P i g F w :=
      h.1.1.eventually_analyticAt.and h.2.eventually_nhds
    exact mem_interior_iff_mem_nhds.mpr
      (hA.eventually_analyticAt.and
        (hTubeN.and ((hSource v).continuousAt.tendsto.eventually hReg)))
  have hTrack := hInOpen p z Φ hΦ.continuousAt hΦ0 (interior O) isOpen_interior hO
  refine ⟨Φ, m, hΦ, hM, hm, hΦ0, hM0, hMd, ?_⟩
  filter_upwards [hIntegral, hPull, hTrack] with q hqI hqPull hqTrack
  have hAll (s : Segment) : (q.1, ((s : ℝ) : ℂ), Φ q s) ∈ O := interior_subset (hqTrack s)
  have hAlong (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      let u := actualMoserRealFlow (Φ q) t
      P.fromPhysical i (P.toPhysical i u) = u ∧ ActualMoserRegularAt P i g F (q.1, (t : ℂ), u) := by
    let s := Set.projIcc (0 : ℝ) 1 zero_le_one ((t + 1) / 3)
    have htime : (s : ℝ) = (t + 1) / 3 :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (by constructor <;> linarith [ht.1, ht.2]))
    have hClock : clock ((s : ℝ) : ℂ) = (t : ℂ) := by
      rw [htime]
      push_cast [clock]
      ring
    have ha := (hAll s).2
    refine ⟨((hCharts i).2 _ ha.1).2.1, ?_⟩
    have h := ha.2
    change ActualMoserRegularAt P i g F (q.1, clock ((s : ℝ) : ℂ), Φ q s) at h
    rw [hClock] at h
    exact h
  refine ⟨⟨hSolves Y q (Φ q) (fun s => (hAll s).1) hqI,
    hqPull.1, hqPull.2.1, ?_, fun t ht => (hAlong t ht).2⟩, hqPull.2.2⟩
  intro t ht
  have h := hAlong t ht
  exact ⟨h.1, (h.2.2.self_of_nhds _).mp rfl⟩

private def b3_forwardMap {U : Type} (P : GenerationPresentation) (i : K5Chart)
    (Φ : U × P9Pt → MoserPath) (q : U × P9Pt) : P9Pt :=
  P.toPhysical i (Φ q moserFinalTime)

private structure B3ForwardOn {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (i : K5Chart) (g : U → MetricField)
    (F : U → Point → Matrix Index Index ℂ) (O : Set (U × P9Pt))
    (Φ : U × P9Pt → MoserPath) (m : U × P9Pt → ℂ) : Prop where
  path_analytic : AnalyticOnNhd ℂ Φ O
  forward_analytic : AnalyticOnNhd ℂ (b3_forwardMap P i Φ) O
  multiplier_analytic : AnalyticOnNhd ℂ m O
  data : ∀ q ∈ O, ActualMoserPathData P i g F q (Φ q) (m q)
  pullback : ∀ q ∈ O, actualMoserPullback P i g F (b3_forwardMap P i Φ) m q

private theorem b3_glue_chart
    (hGapA : T_6_3_analytic_at_actual_hilbert_gap_joint)
    (hFieldC : T_6_3_construct_analytic_field)
    (hTraj : T_6_3_analytic_moser_trajectory_contact_multiplier)
    (hEndJet : T_6_3_physical_moser_endpoint_first_jet)
    (hInOpen : T_6_3_eventually_actual_moser_path_in_open)
    (hSolves : T_6_3_moser_path_solves_of_integral)
    (hLip : T_6_3_analytic_moser_field_lipschitz_near)
    (hLoc : T_6_3_moser_trajectories_eq_locally_on)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (K : Set U) {ρ R : ℝ} (hR : 0 < R)
    (normal : ∀ p ∈ K, IsMarkedRadialNormalOn (g p) ρ ∧ IsRadialFrameOn (g p) R (F p))
    (ag : ∀ p ∈ K, ∀ a b, AnalyticAt ℂ (fun q : U × Point => g q.1 q.2 a b) (p, 0))
    (aF : ∀ p ∈ K, ∀ a b, AnalyticAt ℂ (fun q : U × Point => F q.1 q.2 a b) (p, 0)) :
    ∃ (O : Set (U × P9Pt)) (Φ : U × P9Pt → MoserPath) (m : U × P9Pt → ℂ),
      IsOpen O ∧ K ×ˢ {z | CompactModelSky z} ⊆ O ∧ B3ForwardOn P i g F O Φ m ∧
      ∀ p ∈ K, ∀ z, CompactModelSky z →
        let M := b3_forwardMap P i Φ
        Φ (p, z) = ContinuousMap.const Segment z ∧ M (p, z) = generationFlatToPhysical z ∧
        fderiv ℂ (fun w => M (p, w)) z = fderiv ℂ generationFlatToPhysical z := by
  classical
  let admissible := fun q (a : MoserPath × ℂ) => ActualMoserPathData P i g F q a.1 a.2
  let chooseData := fun q => if h : ∃ a, admissible q a then Classical.choose h else (0, 0)
  let Φ := fun q => (chooseData q).1
  let m := fun q => (chooseData q).2
  let M := b3_forwardMap P i Φ
  let laws := fun (f : U × P9Pt → MoserPath) (b : U × P9Pt → ℂ) q =>
    ActualMoserPathData P i g F q (f q) (b q) ∧
      actualMoserPullback P i g F (b3_forwardMap P i f) b q
  let O := {q : U × P9Pt | ∃ (f : U × P9Pt → MoserPath) (b : U × P9Pt → ℂ),
    AnalyticAt ℂ f q ∧ AnalyticAt ℂ (b3_forwardMap P i f) q ∧ AnalyticAt ℂ b q ∧
      ∀ᶠ w in 𝓝 q, laws f b w}
  have hPathEq (q : U × P9Pt) (f f' : MoserPath) (m₁ m₂ : ℂ)
      (h1 : ActualMoserPathData P i g F q f m₁) (h2 : ActualMoserPathData P i g F q f' m₂) :
      (f, m₁) = (f', m₂) := by
    have he := b3_moserPathSolves_unique hLip hLoc _ _ _ _ h1.solves h2.solves
    subst f'
    exact Prod.ext rfl (h1.multiplier.trans h2.multiplier.symm)
  have hChoose (q : U × P9Pt) (h : ∃ a, admissible q a) : admissible q (chooseData q) := by
    have he : chooseData q = Classical.choose h := dite_eq_left h
    rw [he]
    exact Classical.choose_spec h
  have hGlue (q : U × P9Pt) (f : U × P9Pt → MoserPath) (b : U × P9Pt → ℂ)
      (h : ∀ᶠ w in 𝓝 q, laws f b w) :
      (fun w => (f w, b w)) =ᶠ[𝓝 q] chooseData := by
    filter_upwards [h] with w hw
    exact hPathEq w _ _ _ _ hw.1 (hChoose w ⟨(f w, b w), hw.1⟩)
  have hOpen : IsOpen O := isOpen_iff_mem_nhds.mpr fun q hq => by
    obtain ⟨f, b, hf, hMf, hb, hl⟩ := hq
    filter_upwards [hf.eventually_analyticAt, hMf.eventually_analyticAt,
      hb.eventually_analyticAt, hl.eventually_nhds] with w hwf hwM hwb hwl
    exact ⟨f, b, hwf, hwM, hwb, hwl⟩
  have hOdata (q : U × P9Pt) (hq : q ∈ O) :
      AnalyticAt ℂ Φ q ∧ AnalyticAt ℂ M q ∧ AnalyticAt ℂ m q ∧
        ActualMoserPathData P i g F q (Φ q) (m q) ∧ actualMoserPullback P i g F M m q := by
    obtain ⟨f, b, hf, hMf, hb, hl⟩ := hq
    let Mf := b3_forwardMap P i f
    have hPair := hGlue q f b hl
    have hΦ : f =ᶠ[𝓝 q] Φ := hPair.mono fun _ h => congrArg Prod.fst h
    have hm : b =ᶠ[𝓝 q] m := hPair.mono fun _ h => congrArg Prod.snd h
    have hM : Mf =ᶠ[𝓝 q] M :=
      hΦ.mono fun _ h => congrArg (fun c : MoserPath => P.toPhysical i (c moserFinalTime)) h
    have hsp : (fun w => Mf (q.1, w)) =ᶠ[𝓝 q.2] fun w => M (q.1, w) :=
      (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hM
    have hlq := hl.self_of_nhds
    refine ⟨hf.congr hΦ, hMf.congr hM, hb.congr hm, hChoose q ⟨(f q, b q), hlq.1⟩, ?_⟩
    intro v
    rw [← hM.self_of_nhds, ← hsp.fderiv_eq, ← hm.self_of_nhds]
    exact hlq.2 v
  have hCore (q : U × P9Pt) (hq : q ∈ K ×ˢ {z | CompactModelSky z}) :
      q ∈ O ∧ Φ q = ContinuousMap.const Segment q.2 ∧ M q = generationFlatToPhysical q.2 ∧
        fderiv ℂ (fun w => M (q.1, w)) q.2 = fderiv ℂ generationFlatToPhysical q.2 := by
    obtain ⟨f, b, hf, hMf, hb, h0, hM0, hD, hl⟩ :=
      b3_patch_from_radialNormal hGapA hFieldC hTraj hEndJet hInOpen hSolves P hP i g F q.1 q.2
        hq.2 (normal q.1 hq.1).1 hR (normal q.1 hq.1).2 (ag q.1 hq.1) (aF q.1 hq.1)
    let Mf := b3_forwardMap P i f
    have hΦ : f =ᶠ[𝓝 q] Φ := (hGlue q f b hl).mono fun _ h => congrArg Prod.fst h
    have hM : Mf =ᶠ[𝓝 q] M :=
      hΦ.mono fun _ h => congrArg (fun c : MoserPath => P.toPhysical i (c moserFinalTime)) h
    have hsp : (fun w => Mf (q.1, w)) =ᶠ[𝓝 q.2] fun w => M (q.1, w) :=
      (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hM
    exact ⟨⟨f, b, hf, hMf, hb, hl⟩, hΦ.self_of_nhds.symm.trans h0,
      hM.self_of_nhds.symm.trans hM0, hsp.fderiv_eq.symm.trans hD⟩
  refine ⟨O, Φ, m, hOpen, fun q hq => (hCore q hq).1, ?_, fun p hp z hz => (hCore (p, z) ⟨hp, hz⟩).2⟩
  exact ⟨fun q hq => (hOdata q hq).1, fun q hq => (hOdata q hq).2.1,
    fun q hq => (hOdata q hq).2.2.1, fun q hq => (hOdata q hq).2.2.2.1,
    fun q hq => (hOdata q hq).2.2.2.2⟩

private theorem b3_compactModelSky_buffer {V : Set P9Pt} (hV : IsOpen V)
    (hKV : {z | CompactModelSky z} ⊆ V) :
    ∃ δ D : ℝ, 0 < δ ∧ 1 < D ∧ k5Tube δ D ⊆ V := by
  obtain ⟨δ, hδ, hsub⟩ := b3_compactModelSky_isCompact.exists_cthickening_subset_open hV hKV
  refine ⟨δ, 1 + δ, hδ, by linarith, ?_⟩
  intro z hz
  let c := (1 + δ)⁻¹
  have hd : 0 < 1 + δ := by linarith
  have hc : 0 < c := inv_pos.mpr hd
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hone : c * (1 + δ) = 1 := inv_mul_cancel₀ hd.ne'
  have hab (a : ℂ) (ha : ‖a‖ < 1 + δ) : ‖(c : ℂ) * a‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left ha.le hc.le).trans_eq hone
  have hab' (a : ℂ) (ha : ‖a‖ < 1 + δ) : ‖a - (c : ℂ) * a‖ ≤ δ := by
    rw [show a - (c : ℂ) * a = ((1 - c : ℝ) : ℂ) * a by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hc1)]
    calc
      (1 - c) * ‖a‖ ≤ (1 - c) * (1 + δ) := mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hc1)
      _ = δ := by rw [sub_mul, one_mul, hone]; ring
  obtain ⟨hz0, hz1, hz3, hz2, hz4⟩ := hz
  let w : P9Pt := ![0, 0, (c : ℂ) * z 2, 0, (c : ℂ) * z 4]
  have hw : CompactModelSky w := ⟨⟨rfl, rfl, rfl⟩, hab _ hz2, hab _ hz4⟩
  have hdist : dist z w ≤ δ := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg hδ.le).mpr
    intro j
    fin_cases j
    · simpa [w] using hz0.le
    · simpa [w] using hz1.le
    · exact hab' _ hz2
    · simpa [w] using hz3.le
    · exact hab' _ hz4
  exact hsub (Metric.mem_cthickening_of_dist_le z w δ _ hw hdist)

private theorem b3_eqOn_modelSkyTube_of_compactSky
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {δ D : ℝ} (hδ : 0 < δ) (hD : 1 < D)
    {f g : P9Pt → V} (hf : AnalyticOnNhd ℂ f (k5Tube δ D))
    (hg : AnalyticOnNhd ℂ g (k5Tube δ D))
    (he : EqOn f g {z | CompactModelSky z}) :
    EqOn f g (k5Tube δ D ∩ k5Sky) := by
  let j := fun u : ℂ × ℂ => (![0, 0, u.1, 0, u.2] : P9Pt)
  have hj (u : ℂ × ℂ) : AnalyticAt ℂ j u := by
    apply AnalyticAt.pi
    intro l
    fin_cases l
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_fst
    · exact analyticAt_const
    · exact analyticAt_snd
  have bounds (u : ℂ × ℂ) {r : ℝ} (hu : u ∈ Metric.ball (0 : ℂ × ℂ) r) :
      ‖u.1‖ < r ∧ ‖u.2‖ < r := by
    simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] using hu
  have hjTube (u : ℂ × ℂ) (hu : u ∈ Metric.ball (0 : ℂ × ℂ) D) : j u ∈ k5Tube δ D := by
    obtain ⟨hu₁, hu₂⟩ := bounds u hu
    exact ⟨by simpa [j] using hδ, by simpa [j] using hδ, by simpa [j] using hδ, hu₁, hu₂⟩
  have hFa : AnalyticOnNhd ℂ (f ∘ j) (Metric.ball (0 : ℂ × ℂ) D) :=
    fun u hu => (hf (j u) (hjTube u hu)).comp (f := j) (x := u) (hj u)
  have hGa : AnalyticOnNhd ℂ (g ∘ j) (Metric.ball (0 : ℂ × ℂ) D) :=
    fun u hu => (hg (j u) (hjTube u hu)).comp (f := j) (x := u) (hj u)
  have hsame : f ∘ j =ᶠ[𝓝 (0 : ℂ × ℂ)] g ∘ j := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) zero_lt_one] with u hu
    obtain ⟨h₁, h₂⟩ := bounds u hu
    exact he (show CompactModelSky (j u) from ⟨⟨rfl, rfl, rfl⟩, h₁.le, h₂.le⟩)
  have hOn := hFa.eqOn_of_preconnected_of_eventuallyEq hGa (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self (zero_lt_one.trans hD)) hsame
  rintro z ⟨hz, ⟨h0, h1, h3⟩⟩
  have hz23 : (z 2, z 4) ∈ Metric.ball (0 : ℂ × ℂ) D := by
    simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨hz.2.2.2.1, hz.2.2.2.2⟩
  have hjz : j (z 2, z 4) = z := by
    funext l
    fin_cases l <;> simp [j, h0, h1, h3]
  simpa only [Function.comp_apply, hjz] using hOn hz23

theorem S_5_9_offshell_moser_flow_v1_v1
    (hFlowDeriv : T_6_3_actual_moser_real_flow_has_deriv_at)
    (hFlowOne : T_6_3_actual_moser_real_flow_one)
    (hFlowZero : T_6_3_actual_moser_real_flow_zero)
    (hGapA : T_6_3_analytic_at_actual_hilbert_gap_joint)
    (hLip : T_6_3_analytic_moser_field_lipschitz_near)
    (hTraj : T_6_3_analytic_moser_trajectory_contact_multiplier)
    (hFieldC : T_6_3_construct_analytic_field)
    (hInOpen : T_6_3_eventually_actual_moser_path_in_open)
    (hSolves : T_6_3_moser_path_solves_of_integral)
    (hLoc : T_6_3_moser_trajectories_eq_locally_on)
    (hEndJet : T_6_3_physical_moser_endpoint_first_jet) :
    T_5_9_offshell_moser_flow_v1 := by
  intro E _ _ _ _ P Ω_in C ρ R g F hP hΩ_in hC hCsub hρ hR hNorm hgA hFA
  let F' : E → Point → Matrix Index Index ℂ := fun p x => F (p, x)
  have hAg : ∀ p ∈ Ω_in, ∀ a b, AnalyticAt ℂ (fun q : E × Point => g q.1 q.2 a b) (p, 0) :=
    fun p hp a b => hgA a b (p, 0) ⟨hp, Metric.mem_ball_self hρ⟩
  have hAf : ∀ p ∈ Ω_in, ∀ a b, AnalyticAt ℂ (fun q : E × Point => F' q.1 q.2 a b) (p, 0) :=
    fun p hp a b => hFA a b (p, 0) ⟨hp, Metric.mem_ball_self hR⟩
  choose O Φ m hO hCore hFwd hMark using fun i =>
    b3_glue_chart hGapA hFieldC hTraj hEndJet hInOpen hSolves hLip hLoc P hP i g F' Ω_in hR
      hNorm hAg hAf
  have hOpenInter : IsOpen (⋂ i : K5Chart, O i) := isOpen_iInter_of_finite hO
  have hSubInter : C ×ˢ {z | CompactModelSky z} ⊆ ⋂ i : K5Chart, O i := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    exact mem_iInter.mpr fun i => hCore i ⟨hCsub hp, hz⟩
  obtain ⟨W, V, hW, hV, hCW, hKV, hprod⟩ :=
    generalized_tube_lemma hC b3_compactModelSky_isCompact hOpenInter hSubInter
  obtain ⟨δ, D, hδ, hD, hbox⟩ := b3_compactModelSky_buffer hV hKV
  let Ω := W ∩ Ω_in
  let M : K5Chart → E × P9Pt → P9Pt := fun i => b3_forwardMap P i (Φ i)
  have hSubO : ∀ i, Ω ×ˢ k5Tube δ D ⊆ O i := fun i q hq =>
    mem_iInter.mp (hprod ⟨hq.1.1, hbox hq.2⟩) i
  refine ⟨Ω, δ, D, M, m, inter_subset_right, hW.inter hΩ_in, subset_inter hCW hCsub, hδ, hD,
    fun i => (hFwd i).forward_analytic.mono (hSubO i),
    fun i => (hFwd i).multiplier_analytic.mono (hSubO i), ?_, ?_, ?_⟩
  · intro i z hz
    exact ⟨((hFwd i).data z (hSubO i hz)).unit, (hFwd i).pullback z (hSubO i hz)⟩
  · intro i p hp z hz
    let read := fun w : P9Pt => (p, w)
    have hRead (w : P9Pt) : AnalyticAt ℂ read w := analyticAt_const.prod analyticAt_id
    have hPath : AnalyticOnNhd ℂ (fun w => Φ i (p, w)) (k5Tube δ D) := fun w hw =>
      ((hFwd i).path_analytic _ (hSubO i ⟨hp, hw⟩)).comp (f := read) (x := w) (hRead w)
    have hMa : AnalyticOnNhd ℂ (fun w => M i (p, w)) (k5Tube δ D) := fun w hw =>
      ((hFwd i).forward_analytic _ (hSubO i ⟨hp, hw⟩)).comp (f := read) (x := w) (hRead w)
    have hConst : AnalyticOnNhd ℂ (fun w => ContinuousMap.const Segment w) (k5Tube δ D) :=
      fun w _ => constantMoserPath.analyticAt w
    have hDeriv : AnalyticOnNhd ℂ (fderiv ℂ (fun w => M i (p, w))) (k5Tube δ D) :=
      fun w hw => (hMa w hw).fderiv
    have hFlat : AnalyticOnNhd ℂ (fderiv ℂ generationFlatToPhysical) (k5Tube δ D) :=
      fun w _ => (b3_flatForwardAnalytic w).fderiv
    have hCeq := b3_eqOn_modelSkyTube_of_compactSky hδ hD hPath hConst
      (fun w hw => (hMark i p hp.2 w hw).1)
    have hDeq := b3_eqOn_modelSkyTube_of_compactSky hδ hD hDeriv hFlat
      (fun w hw => (hMark i p hp.2 w hw).2.2)
    have hFlatMap : P.toPhysical = fun _ => generationFlatToPhysical := hP.2.2.2.2.1
    refine ⟨?_, hDeq hz⟩
    simp only [M, b3_forwardMap, hCeq hz, hFlatMap, ContinuousMap.const_apply]
  · intro p hp
    let flow : K5Chart → ℝ → P9Pt → P9Pt := fun i t z => actualMoserRealFlow (Φ i (p, z)) t
    let field : K5Chart → ℝ → P9Pt → P9Pt := fun i t z =>
      actualGenerationMoserField P i g F' (p, (t : ℂ), z)
    refine ⟨flow, field, fun i z hz => ?_⟩
    have hpath := (hFwd i).data (p, z) (hSubO i ⟨hp, hz⟩)
    refine ⟨(hFlowZero _).trans hpath.solves.1, congrArg (P.toPhysical i) (hFlowOne _), ?_⟩
    intro t ht
    obtain ⟨hcoord, hhoriz⟩ := hpath.equations t ht
    have hvel := hFlowDeriv P i g F' (p, z) (Φ i (p, z)) hpath.solves t ht
    exact ⟨hcoord, hvel, hhoriz⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
