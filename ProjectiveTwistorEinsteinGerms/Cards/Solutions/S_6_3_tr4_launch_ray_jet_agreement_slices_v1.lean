module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr4_launch_ray_jet_agreement_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_central_stored_angle_on_direction_ball
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_label_at_mark_of_central_direction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_seed_of_central_direction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_slope_outer_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_slope_outer_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to8_aux_metric_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to8_aux_metric_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to8_launch_analytic_sky_labels_uniform
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_coeff_sub_of_jet_trunc_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_start_jet_of_components
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_ray_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

private theorem tr4Slice {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {base : Set (GenerationParam k)} {Tc : ℝ} {parent : Set E}
    {Yc : GenerationParam k → ℂ → E → ℂ}
    (h : componentAnalyticOn base Tc parent Yc) {p : GenerationParam k}
    (hp : p ∈ base) (hTc : 0 ≤ Tc) {x : E} (hx : x ∈ parent) :
    AnalyticAt ℂ (fun e : ℂ × E => Yc p e.1 e.2) (0, x) := by
  have h1 : AnalyticAt ℂ (fun v : GenerationParam k × ℂ × E => Yc v.1 v.2.1 v.2.2)
      (p, (0 : ℂ), x) :=
    h (p, (0 : ℂ), x) (Set.mk_mem_prod hp (Set.mk_mem_prod (Metric.mem_closedBall_self hTc) hx))
  exact AnalyticAt.comp (g := fun v : GenerationParam k × ℂ × E => Yc v.1 v.2.1 v.2.2)
    (f := fun e : ℂ × E => (p, e)) h1 (analyticAt_const.prod analyticAt_id)

private theorem tr4CompactSky_facts {D : GenerationDomains} (dom : HasCommonSkyBuffer D)
    (i : K5Chart) {z₀ : P9Pt} (hz₀ : CompactModelSky z₀) :
    z₀ ∈ D.chart i ∧ ModelSkyIn D z₀ ∧ ‖launchRayAngle z₀‖ ≤ 1 ∧
      ‖launchRayAngle z₀‖ < D.directionRadius := by
  obtain ⟨-, hR, -, -, ⟨δ, hδ, htube⟩, -⟩ := dom
  obtain ⟨⟨h0, h1, h3⟩, h2, h4⟩ := hz₀
  have hmem : z₀ ∈ k5Tube δ D.directionRadius := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h0, norm_zero]
      exact hδ
    · rw [h1, norm_zero]
      exact hδ
    · rw [h3, norm_zero]
      exact hδ
    · linarith
    · linarith
  have hle : ‖launchRayAngle z₀‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    fin_cases k
    · show ‖z₀ 2‖ ≤ 1
      exact h2
    · show ‖z₀ 4‖ ≤ 1
      exact h4
  exact ⟨htube i hmem, ⟨⟨h0, h1, h3⟩, by linarith, by linarith⟩, hle, by linarith⟩

/-- The `l`-th component of the stored ray field is `to7SlopeOuter` with `σ_l(ε, y) = y l`. -/
private theorem tr4SlopeOuter_proj (f : ℂ × MPt → ℂ) (A : ℂ × MPt → Matrix Index Index ℂ)
    (p : ℂ × MPt) (l : Index) :
    to7SlopeOuter (fun u : ℂ × MPt => u.2 l) f A p =
      ((Matrix.transpose (A p))⁻¹.mulVec
        (fun m => fderiv ℂ (fun y => f (p.1, y)) p.2 (Pi.single m 1))) l := by
  have h : fderiv ℂ (fun y : MPt => y l) p.2 =
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) l :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) l).fderiv
  unfold to7SlopeOuter
  show fderiv ℂ (fun y : MPt => y l) p.2 _ = _
  rw [h]
  rfl

/-- `fieldJet` in abstract form: if the graphs `G(ε, (y, q))` and the auxiliary metrics `A(ε, y)`
are jointly analytic at the mark, `A(0, ·)` is invertible near `0`, and their amplitude jets agree
near `(0, q₀)` and `0`, then the Taylor coefficients of order `≤ N` of the difference of the fields
`(A(ε, x)ᵀ)⁻¹ ∇ₓ G(ε, (x, q))` vanish for `(q, x)` near `(q₀, 0)`. -/
private theorem tr4_fieldJets_abstract (to7SlopeOuter_analyticAt : T_6_3_to7_slope_outer_analytic_at) (to7SlopeOuter_jets : T_6_jet_trunc_ring_hom → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_6_3_to7_slope_outer_jets) (tr3_coeff_sub_of_jetTruncVec : T_6_jet_coeff_clm_comp → T_6_jet_coeff_trunc_formula → T_6_3_tr3_coeff_sub_of_jet_trunc_vec) (ring : T_6_jet_trunc_ring_hom)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (clm : T_6_jet_coeff_clm_comp) (N : ℕ)
    {GF GB : ℂ × (MPt × K5Dir) → ℂ} {AF AB : ℂ × MPt → Matrix Index Index ℂ} {q₀ : K5Dir}
    (aGF : AnalyticAt ℂ GF ((0 : ℂ), ((0 : MPt), q₀)))
    (aGB : AnalyticAt ℂ GB ((0 : ℂ), ((0 : MPt), q₀)))
    (aAF : ∀ a b, AnalyticAt ℂ (fun u => AF u a b) ((0 : ℂ), (0 : MPt)))
    (aAB : ∀ a b, AnalyticAt ℂ (fun u => AB u a b) ((0 : ℂ), (0 : MPt)))
    (detF : ∀ᶠ y in 𝓝 (0 : MPt), (AF (0, y)).det ≠ 0)
    (detB : ∀ᶠ y in 𝓝 (0 : MPt), (AB (0, y)).det ≠ 0)
    (jG : ∀ᶠ w in 𝓝 ((0 : MPt), q₀),
      jetTrunc N (fun ε => GF (ε, w)) = jetTrunc N (fun ε => GB (ε, w)))
    (jA : ∀ᶠ y in 𝓝 (0 : MPt), ∀ a b,
      jetTrunc N (fun ε => AF (ε, y) a b) = jetTrunc N (fun ε => AB (ε, y) a b)) :
    ∀ᶠ w : K5Dir × MPt in 𝓝 (q₀, (0 : MPt)), ∀ k ≤ N, ampTaylorCoeff (fun ε =>
      (Matrix.transpose (AF (ε, w.2)))⁻¹.mulVec
          (fun m => fderiv ℂ (fun y => GF (ε, (y, w.1))) w.2 (Pi.single m 1)) -
        (Matrix.transpose (AB (ε, w.2)))⁻¹.mulVec
          (fun m => fderiv ℂ (fun y => GB (ε, (y, w.1))) w.2 (Pi.single m 1))) k = 0 := by
  have PG : ∀ᶠ v in 𝓝 ((0 : ℂ), ((0 : MPt), q₀)), AnalyticAt ℂ GF v ∧ AnalyticAt ℂ GB v :=
    aGF.eventually_analyticAt.and aGB.eventually_analyticAt
  have PA : ∀ᶠ u in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a b,
      AnalyticAt ℂ (fun u => AF u a b) u ∧ AnalyticAt ℂ (fun u => AB u a b) u :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
      (aAF a b).eventually_analyticAt.and (aAB a b).eventually_analyticAt
  obtain ⟨r1, hr1, h1⟩ := Metric.eventually_nhds_iff_ball.1 PG
  obtain ⟨r2, hr2, h2⟩ := Metric.eventually_nhds_iff_ball.1 PA
  obtain ⟨r3, hr3, h3⟩ := Metric.eventually_nhds_iff_ball.1 jG
  obtain ⟨r4, hr4, h4⟩ := Metric.eventually_nhds_iff_ball.1 (jA.and (detF.and detB))
  set ρ := min (min r1 r2) (min r3 r4)
  have hρ : 0 < ρ := lt_min (lt_min hr1 hr2) (lt_min hr3 hr4)
  have hρ1 : ρ ≤ r1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hρ2 : ρ ≤ r2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hρ3 : ρ ≤ r3 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ4 : ρ ≤ r4 := le_trans (min_le_right _ _) (min_le_right _ _)
  filter_upwards [ball_mem_nhds (q₀, (0 : MPt)) hρ] with w hw
  have hw' : dist w.1 q₀ < ρ ∧ dist w.2 0 < ρ := by
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using hw
  have memG : ∀ u : ℂ × MPt, u ∈ ball (0 : ℂ) ρ ×ˢ ball (0 : MPt) ρ →
      ((u.1, (u.2, w.1)) : ℂ × (MPt × K5Dir)) ∈ ball ((0 : ℂ), ((0 : MPt), q₀)) r1 := by
    intro u hu
    have hu1 : dist u.1 0 < ρ := hu.1
    have hu2 : dist u.2 0 < ρ := hu.2
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le hu1 hρ1, lt_of_lt_of_le hu2 hρ1, lt_of_lt_of_le hw'.1 hρ1⟩
  have memA : ∀ u : ℂ × MPt, u ∈ ball (0 : ℂ) ρ ×ˢ ball (0 : MPt) ρ →
      u ∈ ball ((0 : ℂ), (0 : MPt)) r2 := by
    intro u hu
    have hu1 : dist u.1 0 < ρ := hu.1
    have hu2 : dist u.2 0 < ρ := hu.2
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le hu1 hρ2, lt_of_lt_of_le hu2 hρ2⟩
  have memJ : ∀ y ∈ ball (0 : MPt) ρ, ((y, w.1) : MPt × K5Dir) ∈ ball ((0 : MPt), q₀) r3 := by
    intro y hy
    have hy' : dist y 0 < ρ := hy
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le hy' hρ3, lt_of_lt_of_le hw'.1 hρ3⟩
  have memD : ∀ y ∈ ball (0 : MPt) ρ, y ∈ ball (0 : MPt) r4 := fun y hy =>
    ball_subset_ball hρ4 hy
  have hx : w.2 ∈ ball (0 : MPt) ρ := hw'.2
  have mem0 : ((0 : ℂ), w.2) ∈ ball (0 : ℂ) ρ ×ˢ ball (0 : MPt) ρ := ⟨mem_ball_self hρ, hx⟩
  have hpl : ∀ (l : Index) (y : MPt), AnalyticAt ℂ (fun y : MPt => y l) y := fun l y =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) l).analyticAt y
  have aσ : ∀ l : Index, AnalyticOnNhd ℂ (fun u : ℂ × MPt => u.2 l)
      (ball (0 : ℂ) ρ ×ˢ ball (0 : MPt) ρ) := fun l u _ =>
    AnalyticAt.comp (g := fun y : MPt => y l) (f := fun u : ℂ × MPt => u.2) (hpl l _)
      analyticAt_snd
  have afF : AnalyticOnNhd ℂ (fun u : ℂ × MPt => GF (u.1, (u.2, w.1)))
      (ball (0 : ℂ) ρ ×ˢ ball (0 : MPt) ρ) := fun u hu =>
    AnalyticAt.comp (g := GF) (f := fun u : ℂ × MPt => (u.1, (u.2, w.1)))
      (h1 _ (memG u hu)).1 (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
  have afB : AnalyticOnNhd ℂ (fun u : ℂ × MPt => GB (u.1, (u.2, w.1)))
      (ball (0 : ℂ) ρ ×ˢ ball (0 : MPt) ρ) := fun u hu =>
    AnalyticAt.comp (g := GB) (f := fun u : ℂ × MPt => (u.1, (u.2, w.1)))
      (h1 _ (memG u hu)).2 (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
  have aAF' : ∀ a b, AnalyticOnNhd ℂ (fun u => AF u a b)
      (ball (0 : ℂ) ρ ×ˢ ball (0 : MPt) ρ) := fun a b u hu => (h2 u (memA u hu) a b).1
  have aAB' : ∀ a b, AnalyticOnNhd ℂ (fun u => AB u a b)
      (ball (0 : ℂ) ρ ×ˢ ball (0 : MPt) ρ) := fun a b u hu => (h2 u (memA u hu) a b).2
  have jf : ∀ y ∈ ball (0 : MPt) ρ, jetTrunc N (fun ε => GF (ε, (y, w.1))) =
      jetTrunc N (fun ε => GB (ε, (y, w.1))) := fun y hy => h3 _ (memJ y hy)
  have jA' : ∀ y ∈ ball (0 : MPt) ρ, ∀ a b,
      jetTrunc N (fun ε => AF (ε, y) a b) = jetTrunc N (fun ε => AB (ε, y) a b) :=
    fun y hy => (h4 y (memD y hy)).1
  have dF : (AF (0, w.2)).det ≠ 0 := (h4 w.2 (memD _ hx)).2.1
  have dB : (AB (0, w.2)).det ≠ 0 := (h4 w.2 (memD _ hx)).2.2
  have key : ∀ l : Index,
      jetTrunc N (fun ε => to7SlopeOuter (fun u : ℂ × MPt => u.2 l)
        (fun u : ℂ × MPt => GF (u.1, (u.2, w.1))) AF (ε, w.2)) =
      jetTrunc N (fun ε => to7SlopeOuter (fun u : ℂ × MPt => u.2 l)
        (fun u : ℂ × MPt => GB (u.1, (u.2, w.1))) AB (ε, w.2)) := fun l =>
    to7SlopeOuter_jets ring commute reads N isOpen_ball hρ (aσ l) (aσ l) afF afB aAF' aAB'
      (fun _ _ => rfl) jf jA' hx dF dB
  have slice : ∀ {Φ : ℂ × MPt → ℂ}, AnalyticAt ℂ Φ ((0 : ℂ), w.2) →
      AnalyticAt ℂ (fun ε => Φ (ε, w.2)) 0 := fun hΦ =>
    AnalyticAt.comp (f := fun ε : ℂ => (ε, w.2)) hΦ (analyticAt_id.prod analyticAt_const)
  have hvF : AnalyticAt ℂ (fun ε => fun l : Index => to7SlopeOuter (fun u : ℂ × MPt => u.2 l)
      (fun u : ℂ × MPt => GF (u.1, (u.2, w.1))) AF (ε, w.2)) 0 :=
    AnalyticAt.pi fun l => slice (to7SlopeOuter_analyticAt (aσ l _ mem0) (afF _ mem0)
      (fun a b => aAF' a b _ mem0) dF)
  have hvB : AnalyticAt ℂ (fun ε => fun l : Index => to7SlopeOuter (fun u : ℂ × MPt => u.2 l)
      (fun u : ℂ × MPt => GB (u.1, (u.2, w.1))) AB (ε, w.2)) 0 :=
    AnalyticAt.pi fun l => slice (to7SlopeOuter_analyticAt (aσ l _ mem0) (afB _ mem0)
      (fun a b => aAB' a b _ mem0) dB)
  have hc := tr3_coeff_sub_of_jetTruncVec clm reads N hvF hvB (by
    funext l
    exact key l)
  have eF : ∀ ε : ℂ, (fun l : Index => to7SlopeOuter (fun u : ℂ × MPt => u.2 l)
      (fun u : ℂ × MPt => GF (u.1, (u.2, w.1))) AF (ε, w.2)) =
      (Matrix.transpose (AF (ε, w.2)))⁻¹.mulVec
        (fun m => fderiv ℂ (fun y => GF (ε, (y, w.1))) w.2 (Pi.single m 1)) := fun ε =>
    funext fun l => tr4SlopeOuter_proj (fun u : ℂ × MPt => GF (u.1, (u.2, w.1))) AF (ε, w.2) l
  have eB : ∀ ε : ℂ, (fun l : Index => to7SlopeOuter (fun u : ℂ × MPt => u.2 l)
      (fun u : ℂ × MPt => GB (u.1, (u.2, w.1))) AB (ε, w.2)) =
      (Matrix.transpose (AB (ε, w.2)))⁻¹.mulVec
        (fun m => fderiv ℂ (fun y => GB (ε, (y, w.1))) w.2 (Pi.single m 1)) := fun ε =>
    funext fun l => tr4SlopeOuter_proj (fun u : ℂ × MPt => GB (u.1, (u.2, w.1))) AB (ε, w.2) l
  have eqfun : (fun ε : ℂ => (fun l : Index => to7SlopeOuter (fun u : ℂ × MPt => u.2 l)
      (fun u : ℂ × MPt => GF (u.1, (u.2, w.1))) AF (ε, w.2)) -
      (fun l : Index => to7SlopeOuter (fun u : ℂ × MPt => u.2 l)
      (fun u : ℂ × MPt => GB (u.1, (u.2, w.1))) AB (ε, w.2))) = fun ε =>
      (Matrix.transpose (AF (ε, w.2)))⁻¹.mulVec
          (fun m => fderiv ℂ (fun y => GF (ε, (y, w.1))) w.2 (Pi.single m 1)) -
        (Matrix.transpose (AB (ε, w.2)))⁻¹.mulVec
          (fun m => fderiv ℂ (fun y => GB (ε, (y, w.1))) w.2 (Pi.single m 1)) :=
    funext fun ε => congrArg₂ (· - ·) (eF ε) (eB ε)
  intro k hk
  exact (congrArg (fun f => ampTaylorCoeff f k) eqfun).symm.trans (hc k hk)

/-- **`LaunchRayJetAgreement` at a point of the compact model sky**, finite side against analytic
side, for every finite witness at `(N, p)`. Hypotheses: the closed physical and jet cards
(statements), the ray statement `TR4RayCoreStatement` (proved in v017), the presentation, the
metric interface `LaunchJointFiniteMetricFromItsStorage`, the germs of groups 1 (`.moser i false`),
3 (`.graph i`, `.evaluation`) and 4 (`.density`), and the comparison of the physical metrics
`metric` (as in TO8's `to8_launchCauchySlopeSlices`). -/
private theorem tr4_launchRayJetAgreement_slices (centralStoredAngle_on_direction_ball : (open FixedTangent PlaneWaves CoordinateFields Filter Metric in open scoped Topology in ∀ {k : ℕ}, ∀ (base : Set (GenerationParam k)), ∀ (p : GenerationParam k), (p ∈ base) → ∀ (Tc : ℝ), (0 ≤ Tc) → (T_4_2_sky_branch) → (T_4_2_hit_estimates) → ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (Y : GenerationParam k → ℂ → StoredRayTuple ℂ), ∀ (S : RayTuple K5Chart), ∀ (Λ : ℂ), ∀ (g : MetricField), ∀ (F : Point → Matrix Index Index ℂ), ∀ (γ : Point → Point → ℂ → Point), ∀ (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), (IsHitFlowData g F γ ρ R K T) → (IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart)) → (HasCommonSkyBuffer D) → (IsLaunchChartNormalization P D (Y p 0) (generationRayTupleWithFrame P Λ g F γ A R T) S) → (IsActualCentralStorage D (Y p 0) S) → (IsStoredRayGeometry D (Y p 0) S) → (∀ s, StoredRayAnalyticOn base Tc D Y s) → ∀ (i : K5Chart), (∃ q : K5Dir, ‖q‖ < D.directionRadius ∧ ‖centralStoredAngle (Y p 0) i q‖ < D.directionRadius) → ∀ q : K5Dir, ‖q‖ < D.directionRadius → centralStoredAngle (Y p 0) i q = -q ∧
      centralStoredPhysicalHit P (Y p 0) F γ R T i q ∈ storedMoser (Y p 0) i false '' D.chart i)) (launchLabelAtMark_of_centralDirection : T_4_2_sky_branch → T_4_2_hit_estimates → T_6_3_launch_label_at_mark_of_central_direction) (launchSeedOfCentralDirection : T_6_3_launch_seed_of_central_direction) (to7SlopeOuter_analyticAt : T_6_3_to7_slope_outer_analytic_at) (to7SlopeOuter_jets : T_6_jet_trunc_ring_hom → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_6_3_to7_slope_outer_jets) (to8_auxMetric_analyticAt : T_6_3_to8_aux_metric_analytic_at) (to8_auxMetricJets : T_6_jet_multivariate_comp_vec → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_6_jet_trunc_ring_hom → T_6_3_to8_aux_metric_jets) (to8_launchAnalyticSkyLabels_uniform : T_4_2_sky_basic → T_4_2_hit_atlas_core → T_6_3_to8_launch_analytic_sky_labels_uniform) (tr3_coeff_sub_of_jetTruncVec : T_6_jet_coeff_clm_comp → T_6_jet_coeff_trunc_formula → T_6_3_tr3_coeff_sub_of_jet_trunc_vec) (tr3_startJet_of_components : T_6_jet_multivariate_comp_vec → T_6_jet_coeff_clm_comp → T_6_jet_coeff_trunc_formula → T_6_3_tr3_start_jet_of_components) (core : TR4RayCoreStatement)
    (basic : T_4_2_sky_basic) (atlas : T_4_2_hit_atlas_core)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates)
    (compv : T_6_jet_multivariate_comp_vec) (clm : T_6_jet_coeff_clm_comp)
    (ring : T_6_jet_trunc_ring_hom) (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {F : FiniteGenerationNormalization k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (present : IsGenerationPresentation P)
    (jointFromStorage : LaunchJointFiniteMetricFromItsStorage)
    (hF : IsLaunchFiniteSourceNormalization P a E F) (hWit : IsCartanGenerationWitness P a W)
    (hB : IsLaunchAnalyticNormalization P a W B)
    (N : ℕ) (p : GenerationParam k) (hp : p ∈ storedJetComparisonBase F B)
    (hMoser : ∀ (i : K5Chart) (j : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.moser i false j) →
      F.X N p (.moser i false j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.moser i false j) y))
    (hGraph : ∀ (i : K5Chart) (x : MPt × K5Dir), x ∈ StoredSkyCore (.graph i) →
      F.X N p (.graph i) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.graph i) y))
    (hEval : ∀ (inv : Bool) (j : Index) (x : MPt), x ∈ StoredSkyCore (.evaluation inv j) →
      F.X N p (.evaluation inv j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.evaluation inv j) y))
    (hDens : ∀ (inv : Bool) (x : MPt), x ∈ StoredSkyCore (.density inv) →
      F.X N p (.density inv) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.density inv) y))
    (metric : ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow),
      IsLaunchFiniteMetricTransport N P (a.label p) (F.domain N p) L A →
      (∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
        (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) h) ∧
        MvPowerSeries.coeff d (F.formalMetric N p i j) =
          jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))) →
      (∀ i j, AnalyticAt ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j) (0, 0)) →
      ∃ r : ℝ, 0 < r ∧
        (∀ i j, AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j)
            (ball 0 r ×ˢ ball 0 r) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => W.metric p u.1 u.2 i j)
            (ball 0 r ×ˢ ball 0 r)) ∧
        ∀ x ∈ ball (0 : PlaneWaves.Point) r, ∀ i j,
          jetTrunc N (fun ε => L.metric ε x i j) = jetTrunc N (fun ε => W.metric p ε x i j))
    (i : K5Chart) (x : P9Pt) (hx : CompactModelSky x)
    (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow) (Q : ℂ → RayTuple K5Chart)
    (Y : ℂ → StoredRayTuple ℂ) (witness : TR4FiniteWitness P a E F N p L A Q Y) :
    LaunchRayJetAgreement P N Y (B.Y p) Q (B.ray p) L.metric (W.metric p) i x := by
  have hpF : p ∈ F.nearby := hp.1
  have hpB : p ∈ B.nearby := hp.2
  have hzero : (0 : MPt) ∈ ({x | x = 0} : Set MPt) := rfl
  obtain ⟨dF, -, -⟩ := hF.2.2 N p hpF
  have witness' := witness
  dsimp only [TR4FiniteWitness] at witness'
  obtain ⟨_, _, _, tF, cF, rF, sF, coF, readF⟩ := witness'
  have joint := jointFromStorage P present Y Q dF tF cF rF
    (sF.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1⟩)
  obtain ⟨r, hr, an, gj⟩ := metric L A tF coF joint
  obtain ⟨-, hN0, hAux0, hG0, -, -, -, -, hCD0, -⟩ := sF.self_of_nhds
  have hT0 := tF.1.self_of_nhds
  have atMarkF : ∀ q : K5Dir, ‖q‖ < (F.domain N p).directionRadius →
      generationLaunchLabel (Y 0) i 0 q = (q 0, q 1) := fun q hq =>
    launchLabelAtMark_of_centralDirection branch est P _ Y _ _ _ _ _ _ _ _ _ _ hT0.1 hT0.2.2 dF
      hN0 cF hG0 rF hCD0 i q hq
  -- the analytic witness
  have hB' := hB
  obtain ⟨⟨-, -, hnb⟩, dB, hTc, hTcb, -, hreg, -, -, hamp⟩ := hB'
  have hTc0 : (0 : ℝ) ≤ B.Tc := by linarith
  obtain ⟨-, -, hNB0, hAuxB0, hGB0, -, hCB0, -, -, -, -, hCDB0, -⟩ :=
    hamp p hpB 0 (Metric.mem_closedBall_self hTc0)
  have hWit' := hWit
  obtain ⟨-, -, -, -, -, hWp⟩ := hWit'
  have hsub0 : (0 : ℂ) ∈ closedBall (0 : ℂ) W.Tb := mem_closedBall_self (by linarith)
  obtain ⟨-, -, -, hD0, -, htr0, hray0, -⟩ := hWp p (hnb hpB) 0 hsub0
  rw [hray0] at hNB0
  have atMarkB : ∀ q : K5Dir, ‖q‖ < B.D.directionRadius →
      generationLaunchLabel (B.Y p 0) i 0 q = (q 0, q 1) := by
    intro q hq
    have hball := centralStoredAngle_on_direction_ball B.nearby p hpB B.Tc hTc0 branch est P B.D
      B.Y (B.ray p 0) _ _ _ _ _ _ _ _ _ hD0 htr0 dB hNB0 hCB0 hGB0 hreg i
      (launchSeedOfCentralDirection dB hCDB0 i) q hq
    have e0 : B.Y p 0 (.graphDirectionInverse i 0) (0, q) = -q 0 := congrFun hball.1 0
    have e1 : B.Y p 0 (.graphDirectionInverse i 1) (0, q) = -q 1 := congrFun hball.1 1
    simp only [generationLaunchLabel, e0, e1, neg_neg]
  have hK1B := to8_launchAnalyticSkyLabels_uniform basic atlas hWit hB hpB
  -- central values at amplitude zero
  obtain ⟨hxF, hxMF, hθ1, hθF⟩ := tr4CompactSky_facts dF i hx
  obtain ⟨hxB, -, -, hθB⟩ := tr4CompactSky_facts dB i hx
  have cF' := cF
  have gF' := hG0
  rcases hQ0 : Q 0 with ⟨U, O, φ, α, c, Qs, G1, G2, G3, G4, G5⟩
  rw [hQ0] at cF' gF'
  obtain ⟨-, hEtF0, -, -, -, hcenF, -⟩ := cF'
  have hMF0 : storedMoser (Y 0) i false x = generationFlatToPhysical x := by
    have hU : U = (F.domain N p).chart := gF'.1
    have hzU : x ∈ U i := by
      rw [hU]
      exact hxF
    exact (hcenF i x hzU hxMF).1
  have cB' := hCB0
  rcases hS0 : B.ray p 0 with ⟨UB, OB, φB, αB, cB, QB, H1, H2, H3, H4, H5⟩
  rw [hS0] at cB'
  obtain ⟨-, hEtB0, -⟩ := cB'
  have hHB0 : hitBase (P.physicalChart i) (generationFlatToPhysical x) = 0 := by
    have hxS' := hx
    obtain ⟨⟨hx0, hx1, hx3⟩, -, -⟩ := hxS'
    funext q
    simp [hitBase, generationFlatToPhysical, hx0, hx1, hx3]
  have hLF : hitBase (P.physicalChart i) (storedMoser (Y 0) i false x) = 0 := by
    rw [hMF0]
    exact hHB0
  -- buffers
  have dF' := dF
  obtain ⟨hprF, -, -, -, -, hchMF, -, hballF, _, -, hmF⟩ := dF'
  have dB' := dB
  obtain ⟨hprB, -, -, -, -, hchMB, -, hballB, _, -, hmB⟩ := dB'
  have h0F : (0 : MPt) ∈ ball (0 : MPt) (F.domain N p).pointRadius := mem_ball_self hprF
  have h0B : (0 : MPt) ∈ ball (0 : MPt) B.D.pointRadius := mem_ball_self hprB
  -- joint analyticity at amplitude zero
  have aσF : AnalyticAt ℂ (fun u : ℂ × MPt => Y u.1 (.density false) u.2) (0, 0) :=
    tr4Slice (E := MPt) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.density false)) (Yc := fun _ ε => Y ε (.density false))
      (rF (.density false)) (p := 0) (Set.mem_univ _) le_rfl
      ((hmF (.density false)).2.2.1 ((hballF 0 h0F).2.1 false))
  have aσB : AnalyticAt ℂ (fun u : ℂ × MPt => B.Y p u.1 (.density false) u.2) (0, 0) :=
    tr4Slice (E := MPt) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.density false)) (Yc := fun p' ε => B.Y p' ε (.density false))
      (hreg (.density false)) hpB hTc0 ((hmB (.density false)).2.2.1 ((hballB 0 h0B).2.1 false))
  have aEsF : ∀ (inv : Bool) (s : Index),
      AnalyticAt ℂ (fun u : ℂ × MPt => Y u.1 (.evaluation inv s) u.2) (0, 0) := fun inv s =>
    tr4Slice (E := MPt) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.evaluation inv s))
      (Yc := fun _ ε => Y ε (.evaluation inv s)) (rF (.evaluation inv s)) (p := 0)
      (Set.mem_univ _) le_rfl ((hmF (.evaluation inv s)).2.2.1 ((hballF 0 h0F).1 inv s))
  have aEsB : ∀ (inv : Bool) (s : Index),
      AnalyticAt ℂ (fun u : ℂ × MPt => B.Y p u.1 (.evaluation inv s) u.2) (0, 0) := fun inv s =>
    tr4Slice (E := MPt) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.evaluation inv s))
      (Yc := fun p' ε => B.Y p' ε (.evaluation inv s)) (hreg (.evaluation inv s)) hpB hTc0
      ((hmB (.evaluation inv s)).2.2.1 ((hballB 0 h0B).1 inv s))
  have aEF : AnalyticAt ℂ (fun u : ℂ × MPt => storedEval (Y u.1) true u.2) (0, 0) :=
    AnalyticAt.pi (f := fun s (e : ℂ × MPt) => Y e.1 (.evaluation true s) e.2) fun s =>
      aEsF true s
  have aEB : AnalyticAt ℂ (fun u : ℂ × MPt => storedEval (B.Y p u.1) true u.2) (0, 0) :=
    AnalyticAt.pi (f := fun s (e : ℂ × MPt) => B.Y p e.1 (.evaluation true s) e.2) fun s =>
      aEsB true s
  have aMsF : ∀ s : Fin 5,
      AnalyticAt ℂ (fun u : ℂ × P9Pt => Y u.1 (.moser i false s) u.2) (0, x) := fun s =>
    tr4Slice (E := P9Pt) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.moser i false s))
      (Yc := fun _ ε => Y ε (.moser i false s)) (rF (.moser i false s)) (p := 0)
      (Set.mem_univ _) le_rfl ((hmF (.moser i false s)).2.2.1 (hchMF i s hxF))
  have aMsB : ∀ s : Fin 5,
      AnalyticAt ℂ (fun u : ℂ × P9Pt => B.Y p u.1 (.moser i false s) u.2) (0, x) := fun s =>
    tr4Slice (E := P9Pt) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.moser i false s))
      (Yc := fun p' ε => B.Y p' ε (.moser i false s)) (hreg (.moser i false s)) hpB hTc0
      ((hmB (.moser i false s)).2.2.1 (hchMB i s hxB))
  have aGF : AnalyticAt ℂ (fun w : ℂ × (MPt × K5Dir) => Y w.1 (.graph i) w.2)
      (0, ((0 : MPt), launchRayAngle x)) :=
    tr4Slice (E := MPt × K5Dir) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.graph i)) (Yc := fun _ ε => Y ε (.graph i))
      (rF (.graph i)) (p := 0) (Set.mem_univ _) le_rfl
      ((hmF (.graph i)).2.2.1 ((hballF 0 h0F).2.2 i _ hθF).1)
  have aGB : AnalyticAt ℂ (fun w : ℂ × (MPt × K5Dir) => B.Y p w.1 (.graph i) w.2)
      (0, ((0 : MPt), launchRayAngle x)) :=
    tr4Slice (E := MPt × K5Dir) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.graph i)) (Yc := fun p' ε => B.Y p' ε (.graph i))
      (hreg (.graph i)) hpB hTc0 ((hmB (.graph i)).2.2.1 ((hballB 0 h0B).2.2 i _ hθB).1)
  -- the jets of the components, read through the finite witness
  have MJ : ∀ᶠ z in 𝓝 x, ∀ s : Fin 5, jetTrunc N (fun ε => Y ε (.moser i false s) z) =
      jetTrunc N (fun ε => B.Y p ε (.moser i false s) z) := by
    refine Filter.eventually_all.2 fun s => ?_
    filter_upwards [hMoser i s x hx, ((hmF (.moser i false s)).2.1).mem_nhds (hchMF i s hxF)]
      with y h1 h2
    exact (readF (.moser i false s) y h2).symm.trans h1
  have EJ : ∀ (inv : Bool), ∀ᶠ w in 𝓝 (0 : MPt), ∀ s : Index,
      jetTrunc N (fun ε => Y ε (.evaluation inv s) w) =
        jetTrunc N (fun ε => B.Y p ε (.evaluation inv s) w) := by
    intro inv
    refine Filter.eventually_all.2 fun s => ?_
    filter_upwards [hEval inv s 0 hzero,
      ((hmF (.evaluation inv s)).2.1).mem_nhds ((hballF 0 h0F).1 inv s)] with w h1 h2
    exact (readF (.evaluation inv s) w h2).symm.trans h1
  have heJ : ∀ᶠ w in 𝓝 (0 : MPt),
      jetTruncVec N (fun ε => storedEval (Y ε) true w) =
        jetTruncVec N (fun ε => storedEval (B.Y p ε) true w) := by
    filter_upwards [EJ true] with w hw
    funext s
    exact hw s
  have hdJ : ∀ᶠ w in 𝓝 (0 : MPt), jetTrunc N (fun ε => Y ε (.density false) w) =
      jetTrunc N (fun ε => B.Y p ε (.density false) w) := by
    filter_upwards [hDens false 0 hzero,
      ((hmF (.density false)).2.1).mem_nhds ((hballF 0 h0F).2.1 false)] with w h1 h2
    exact (readF (.density false) w h2).symm.trans h1
  have hgJ : ∀ᶠ w in 𝓝 ((0 : MPt), launchRayAngle x),
      jetTrunc N (fun ε => Y ε (.graph i) w) = jetTrunc N (fun ε => B.Y p ε (.graph i) w) := by
    filter_upwards [hGraph i ((0 : MPt), launchRayAngle x) ⟨rfl, hθ1⟩,
      ((hmF (.graph i)).2.1).mem_nhds ((hballF 0 h0F).2.2 i _ hθF).1] with w h1 h2
    exact (readF (.graph i) w h2).symm.trans h1
  -- the auxiliary metric
  have aAF : ∀ a b, AnalyticAt ℂ
      (fun u : ℂ × MPt => generationAuxMetric (Y u.1) (L.metric u.1) u.2 a b) (0, 0) :=
    fun a b => to8_auxMetric_analyticAt (fun u : ℂ × MPt => storedEval (Y u.1) true u.2)
      aEF hEtF0 (fun u : ℂ × MPt => Y u.1 (.density false) u.2) aσF L.metric hr
      (fun a b => (an a b).1) a b
  have aAB : ∀ a b, AnalyticAt ℂ
      (fun u : ℂ × MPt => generationAuxMetric (B.Y p u.1) (W.metric p u.1) u.2 a b) (0, 0) :=
    fun a b => to8_auxMetric_analyticAt (fun u : ℂ × MPt => storedEval (B.Y p u.1) true u.2)
      aEB hEtB0 (fun u : ℂ × MPt => B.Y p u.1 (.density false) u.2) aσB (W.metric p) hr
      (fun a b => (an a b).2) a b
  have jA := to8_auxMetricJets compv commute reads ring N
    (fun u : ℂ × MPt => storedEval (Y u.1) true u.2)
    (fun u : ℂ × MPt => storedEval (B.Y p u.1) true u.2) aEF aEB hEtF0 hEtB0
    heJ (fun u : ℂ × MPt => Y u.1 (.density false) u.2)
    (fun u : ℂ × MPt => B.Y p u.1 (.density false) u.2) aσF aσB hdJ L.metric (W.metric p) r hr
    (fun a b => (an a b).1) (fun a b => (an a b).2) gj
  have detF : ∀ᶠ y in 𝓝 (0 : MPt),
      (generationAuxMetric (Y 0) (L.metric 0) y).det ≠ 0 :=
    Filter.mem_of_superset (ball_mem_nhds (0 : MPt) hprF) fun y hy => (hAux0 y hy).1
  have detB : ∀ᶠ y in 𝓝 (0 : MPt),
      (generationAuxMetric (B.Y p 0) (W.metric p 0) y).det ≠ 0 :=
    Filter.mem_of_superset (ball_mem_nhds (0 : MPt) hprB) fun y hy => (hAuxB0 y hy).1
  -- fieldJet
  have fieldJet := (tr4_fieldJets_abstract to7SlopeOuter_analyticAt to7SlopeOuter_jets tr3_coeff_sub_of_jetTruncVec) ring commute reads clm N
    (GF := fun w : ℂ × (MPt × K5Dir) => Y w.1 (.graph i) w.2)
    (GB := fun w : ℂ × (MPt × K5Dir) => B.Y p w.1 (.graph i) w.2)
    (AF := fun u : ℂ × MPt => generationAuxMetric (Y u.1) (L.metric u.1) u.2)
    (AB := fun u : ℂ × MPt => generationAuxMetric (B.Y p u.1) (W.metric p u.1) u.2)
    aGF aGB aAF aAB detF detB hgJ jA
  -- startJet
  have startJet := tr3_startJet_of_components compv clm reads (P := P) (N := N) (YF := Y)
    (YB := B.Y p) (i := i) (z₀ := x) aMsF aMsB (by rw [hLF]; exact aEsF false)
    (by rw [hLF]; exact aEsB false) MJ (by rw [hLF]; exact EJ false)
  exact core N _ P _ (F.domain N p) L A Q Y present jointFromStorage tF dF cF rF sF k a W B
    hWit hB p hpB i atMarkF atMarkB x hx hK1B fieldJet startJet

/-- The card `T_6_3_tr4_launch_ray_jet_agreement_slices`. -/
theorem S_6_3_tr4_launch_ray_jet_agreement_slices_v1
    (h1 : T_6_3_central_stored_angle_on_direction_ball)
    (h2 : T_6_3_launch_label_at_mark_of_central_direction)
    (h3 : T_6_3_launch_seed_of_central_direction)
    (h4 : T_6_3_to7_slope_outer_analytic_at)
    (h5 : T_6_3_to7_slope_outer_jets)
    (h6 : T_6_3_to8_aux_metric_analytic_at)
    (h7 : T_6_3_to8_aux_metric_jets)
    (h8 : T_6_3_to8_launch_analytic_sky_labels_uniform)
    (h9 : T_6_3_tr3_coeff_sub_of_jet_trunc_vec)
    (h10 : T_6_3_tr3_start_jet_of_components)
    (h11 : T_6_3_launch_ray_core)
    (h12 : T_4_2_sky_basic)
    (h13 : T_4_2_hit_atlas_core)
    (h14 : T_4_2_sky_branch)
    (h15 : T_4_2_hit_estimates)
    (h16 : T_6_jet_multivariate_comp_vec)
    (h17 : T_6_jet_coeff_clm_comp)
    (h18 : T_6_jet_trunc_ring_hom)
    (h19 : T_6_amp_coeff_spatial_deriv)
    (h20 : T_6_jet_coeff_trunc_formula)
    (h21 : T_6_3_launch_joint_finite_metric_from_storage) :
    T_6_3_tr4_launch_ray_jet_agreement_slices := by
  unfold T_6_3_tr4_launch_ray_jet_agreement_slices
  intro k P a E F W B present hF hWit hB N p hp hMoser hGraph hEval hDens metric i x hx L A Q Y witness
  exact @tr4_launchRayJetAgreement_slices (by unfold T_6_3_central_stored_angle_on_direction_ball at h1; intro a1 a2 a3 a4 a5 a6 _c7 _c8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30; exact @h1 a1 a2 a3 a4 a5 a6 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30) (fun _ _ => h2) h3 h4 (fun _ _ _ => h5) h6 (fun _ _ _ _ => h7) (fun _ _ => h8) (fun _ _ => h9) (fun _ _ _ => h10) h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 k P a E F W B present h21 hF hWit hB N p hp hMoser hGraph hEval hDens metric i x hx L A Q Y witness

end ProjectiveTwistorEinsteinGerms.Cards
