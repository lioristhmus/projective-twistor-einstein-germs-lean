module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normalizer_moser_contact_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normal_ideal_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_jet_ode_implicit_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_actual_radial_frame_joint_of_metric_at_mark
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_actual_geodesic_joint_on_small_box
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_actual_material_sky_branch_on_small_box
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_central_sky_branch_value
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_patch_from_marked_metric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_time_field_path_composition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_prescribed_moser_eq_actual_forward
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_buffered_target_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_overlap_germ_from_sky_gluing
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_overlap_germ_of_marked_seed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_interchart_multiplier_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_rechart_hit_angle_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_hit_base_analytic_at
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proof of Proposition 5.9 Block I-D Helper Card D4b-1 (`T_5_9_normalizer_moser_contact_prefix_v1`)

Propagates order-`(N, D)` spatial metric-jet agreement of `L₁.metric, L₂.metric` at the mark `0`
through:
1. radial frames `A.frame` (Engine Clause 7),
2. geodesic flows `A.geodesic` (Engine Clause 5),
3. material sky branches `skyBranch` (Engine Clauses 1, 3b, 4),
4. Hilbert gap, Moser horizontal field, Moser path `.moser i false`, and `.moserMultiplier i inv`
   (Engine Clauses 1, 2, 3, 6),
5. pulled-back inverse Moser `Jt` and pointwise `.moser i true` on `StoredSkyCore` (Engine Clause 4),
6. contact overlaps `.contact i j` and multipliers `.multiplier i j inv` (Engine Clauses 1, 2, 3b).

Zero Cartan `W` or nonlinear Einstein solver dependencies.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude AnalyticRadialLift Metric Set Filter
open scoped Topology BigOperators Matrix Interval

/-! ## Section 0: Core analytic, ideal, coordinate-bridge, and connection helpers -/

private abbrev D4b1JetEq {p : ℕ} (S : Finset (Fin p)) (U : Set (Fin p → ℂ)) (N D : ℕ)
    (f₁ f₂ : ℂ × (Fin p → ℂ) → ℂ) : Prop :=
  ∀ l ≤ N, (fun x => ampTaylorCoeff (fun ε => f₁ (ε, x) - f₂ (ε, x)) l) ∈ k5LocIdeal S U (D + 1)

private theorem d4b1_cont_det_comp {E F ι : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [Fintype ι] [DecidableEq ι] {f : E → F} {A : F → Matrix ι ι ℂ} {x : E}
    (hf : ContinuousAt f x) (hA : ContinuousAt (fun v => (A v).det) (f x)) :
    ContinuousAt (fun p => (A (f p)).det) x :=
  hA.comp hf

private theorem d4b1_an_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {f g : E → F}
    (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun v => f v + g v) u :=
  (hf.add hg).congr (Eventually.of_forall fun _ => rfl)

private theorem d4b1_an_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {f g : E → F}
    (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun v => f v - g v) u :=
  (hf.sub hg).congr (Eventually.of_forall fun _ => rfl)

private theorem d4b1_an_neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {f : E → F}
    (hf : AnalyticAt ℂ f u) :
    AnalyticAt ℂ (fun v => -f v) u :=
  hf.neg.congr (Eventually.of_forall fun _ => rfl)

private theorem d4b1_an_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E} {f g : E → ℂ} (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun v => f v * g v) u :=
  (hf.mul hg).congr (Eventually.of_forall fun _ => rfl)

private theorem d4b1_an_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E} {f : E → ℂ} (hf : AnalyticAt ℂ f u) (hne : f u ≠ 0) :
    AnalyticAt ℂ (fun v => (f v)⁻¹) u :=
  (hf.inv hne).congr (Eventually.of_forall fun _ => rfl)

private theorem d4b1_an_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E} {f g : E → ℂ} (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) (hne : g u ≠ 0) :
    AnalyticAt ℂ (fun v => f v / g v) u :=
  (hf.div hg hne).congr (Eventually.of_forall fun _ => rfl)

private theorem d4b1_an_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {c : E → ℂ} {f : E → F}
    (hc : AnalyticAt ℂ c u) (hf : AnalyticAt ℂ f u) :
    AnalyticAt ℂ (fun v => c v • f v) u :=
  (hc.smul hf).congr (Eventually.of_forall fun _ => rfl)

private theorem d4b1_an_comp_of {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {u : E} {f : E → F} {g : F → G} (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g (f u)) :
    AnalyticAt ℂ (fun v => g (f v)) u :=
  (hg.comp hf).congr (Eventually.of_forall fun _ => rfl)

private theorem d4b1_an_slice_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : ℂ × E → F} {a : ℂ} {x : E}
    (hg : AnalyticAt ℂ g (a, x)) : AnalyticAt ℂ (fun ε : ℂ => g (ε, x)) a :=
  d4b1_an_comp_of (f := fun ε : ℂ => (ε, x)) (analyticAt_id.prod analyticAt_const) hg

private theorem d4b1_an_moser {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (i : K5Chart) (inv : Bool) (q : Fin 5) {z : P9Pt} (hz : z ∈ D.parent (.moser i inv q)) :
    AnalyticAt ℂ (fun u : ℂ × P9Pt => Y u.1 (.moser i inv q) u.2) (0, z) :=
  d4b1_an_comp_of (analyticAt_const.prod analyticAt_id)
    (hAn (.moser i inv q) ((0 : GenerationParam 0), (0 : ℂ), z) ⟨Set.mem_univ _, ⟨Metric.mem_closedBall_self le_rfl, hz⟩⟩)

private theorem d4b1_an_slice_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : ℂ × E → F} {a : ℂ} {x : E}
    (hg : AnalyticAt ℂ g (a, x)) : AnalyticAt ℂ (fun y : E => g (a, y)) x :=
  d4b1_an_comp_of (f := fun y : E => (a, y)) (analyticAt_const.prod analyticAt_id) hg

private theorem d4b1_an_finset_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {ι : Type*} {u : E} (s : Finset ι)
    (f : ι → E → F) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) u) :
    AnalyticAt ℂ (fun v => ∑ i ∈ s, f i v) u := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (analyticAt_const (v := (0 : F)))
  | @insert a t ha ih =>
    refine (d4b1_an_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))).congr (Eventually.of_forall fun v => ?_)
    simp [Finset.sum_insert ha]

private theorem d4b1_an_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {u : E} {f : E → ι → ℂ}
    (hf : ∀ i : ι, AnalyticAt ℂ (fun v => f v i) u) :
    AnalyticAt ℂ f u := by
  refine (d4b1_an_finset_sum Finset.univ
    (fun i v => f v i • Pi.single (M := fun _ : ι => ℂ) i (1 : ℂ))
    fun i _ => d4b1_an_smul (hf i) analyticAt_const).congr (Eventually.of_forall fun v => ?_)
  funext j; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

private theorem d4b1_an_proj {ι : Type*} [Fintype ι] (i : ι) (x : ι → ℂ) :
    AnalyticAt ℂ (fun y : ι → ℂ => y i) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt x).congr
    (Eventually.of_forall fun _ => rfl)

private theorem d4b1_an_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {u : E} {A : E → Matrix ι ι ℂ}
    (hA : ∀ a b, AnalyticAt ℂ (fun v => A v a b) u) :
    AnalyticAt ℂ (fun v => (A v).det) u := by
  have hrew : (fun v => (A v).det) =
      (fun v => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i : ι, A v (σ i) i) := by
    funext v; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hrew]
  refine d4b1_an_finset_sum Finset.univ _ fun σ _ => d4b1_an_mul analyticAt_const ?_
  have hprod : ∀ (s : Finset ι), AnalyticAt ℂ (fun v => ∏ i ∈ s, A v (σ i) i) u := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simpa using (analyticAt_const (v := (1 : ℂ)))
    | @insert a t ha ih =>
      refine (d4b1_an_mul (hA (σ a) a) ih).congr (Eventually.of_forall fun v => ?_)
      simp [Finset.prod_insert ha]
  exact hprod Finset.univ

private theorem d4b1_an_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {u : E} {A : E → Matrix ι ι ℂ}
    (hA : ∀ a b, AnalyticAt ℂ (fun v => A v a b) u) (hdet : (A u).det ≠ 0) (a b : ι) :
    AnalyticAt ℂ (fun v => (A v)⁻¹ a b) u := by
  have hrew : ∀ v, (A v)⁻¹ a b = ((A v).det)⁻¹ * (A v).adjugate a b := by
    intro v; simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  have hadj : AnalyticAt ℂ (fun v => (A v).adjugate a b) u := by
    have h1 : ∀ v, (A v).adjugate a b =
        (Matrix.updateRow (A v) b (Pi.single a (1 : ℂ))).det := by
      intro v; simp [Matrix.adjugate_apply]
    simp_rw [h1]
    refine d4b1_an_matrix_det fun i j => ?_
    by_cases h : i = b
    · subst h; simp only [Matrix.updateRow_self]; exact analyticAt_const
    · simp only [Matrix.updateRow_ne h]; exact hA i j
  exact (d4b1_an_mul (d4b1_an_inv (d4b1_an_matrix_det hA) hdet) hadj).congr
    (Eventually.of_forall fun v => (hrew v).symm)

private theorem d4b1_an_k5PD_joint {p : ℕ} {U : Set (Fin p → ℂ)} {r : ℝ}
    {f : ℂ × (Fin p → ℂ) → ℂ} (hU : IsOpen U) (_hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 r ×ˢ U)) (j : Fin p) :
    AnalyticOnNhd ℂ (fun u : ℂ × (Fin p → ℂ) => k5PD j (fun y => f (u.1, y)) u.2)
      (ball 0 r ×ˢ U) := by
  intro u hu
  have hfd : AnalyticAt ℂ (fderiv ℂ f) u := (hf u hu).fderiv
  have hev : AnalyticAt ℂ (fun q : ℂ × (Fin p → ℂ) => fderiv ℂ f q (0, Pi.single j (1 : ℂ))) u :=
    (((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), Pi.single j (1 : ℂ))).analyticAt _).comp hfd).congr
      (Eventually.of_forall fun _ => rfl)
  refine hev.congr ?_
  filter_upwards [(isOpen_ball.prod hU).mem_nhds hu] with q hq
  have hlin : HasFDerivAt (fun y : Fin p → ℂ => (q.1, y))
      (ContinuousLinearMap.inr ℂ ℂ (Fin p → ℂ)) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have hcomp := (hf q hq).differentiableAt.hasFDerivAt.comp q.2 hlin
  change fderiv ℂ f q (0, Pi.single j 1) = fderiv ℂ (f ∘ fun y => (q.1, y)) q.2 (Pi.single j 1)
  rw [hcomp.fderiv]; rfl

private theorem d4b1_anOn_iteratedDeriv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {r : ℝ} (hU : IsOpen U) (_hr : 0 < r) {f : ℂ × E → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 r ×ˢ U)) (l : ℕ) :
    AnalyticOnNhd ℂ (fun q : ℂ × E => iteratedDeriv l (fun ε => f (ε, q.2)) q.1) (ball 0 r ×ˢ U) := by
  induction l with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ l ih =>
    intro q hq
    have hfd : AnalyticAt ℂ (fun p : ℂ × E =>
        fderiv ℂ (fun u => iteratedDeriv l (fun ε => f (ε, u.2)) u.1) p (1, 0)) q :=
      (((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : E))).analyticAt _).comp (ih q hq).fderiv).congr
        (Eventually.of_forall fun _ => rfl)
    refine hfd.congr (Filter.Eventually.mono ((isOpen_ball.prod hU).mem_nhds hq) fun p hp => ?_)
    have hcomp := (ih p hp).differentiableAt.hasFDerivAt.comp_hasDerivAt p.1
      (hasFDerivAt_prodMk_left p.1 p.2).hasDerivAt
    dsimp only; rw [iteratedDeriv_succ]; exact hcomp.deriv.symm

private theorem d4b1_anOn_ampTaylorCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {r : ℝ} (hU : IsOpen U) (hr : 0 < r) {f : ℂ × E → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 r ×ˢ U)) (l : ℕ) :
    AnalyticOnNhd ℂ (fun x : E => ampTaylorCoeff (fun ε => f (ε, x)) l) U := by
  intro x hx
  have h1 := d4b1_an_slice_snd (d4b1_anOn_iteratedDeriv_fst hU hr hf l (0, x) ⟨Metric.mem_ball_self hr, hx⟩)
  exact (d4b1_an_mul (analyticAt_const (v := (l.factorial : ℂ)⁻¹)) h1).congr (Eventually.of_forall fun y => by
    simp [ampTaylorCoeff, smul_eq_mul])

private theorem d4b1_iteratedFDeriv_comp_clm {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L : E →L[ℂ] F) {f : F → G} {x : E} (hf : AnalyticAt ℂ f (L x)) (m : ℕ) :
    iteratedFDeriv ℂ m (f ∘ L) x =
      (iteratedFDeriv ℂ m f (L x)).compContinuousLinearMap fun _ => L := by
  obtain ⟨r, hr, hAn⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  have hU : IsOpen (Metric.ball (L x) r) := Metric.isOpen_ball
  have hLU : IsOpen (L ⁻¹' Metric.ball (L x) r) := hU.preimage L.continuous
  have hx : x ∈ L ⁻¹' Metric.ball (L x) r := Metric.mem_ball_self hr
  have hg : ContDiffOn ℂ m f (Metric.ball (L x) r) :=
    fun y hy => (hAn y hy).contDiffAt.contDiffWithinAt.of_le le_top
  have key := L.iteratedFDerivWithin_comp_right hg hU.uniqueDiffOn hLU.uniqueDiffOn hx (i := m) le_rfl
  rwa [iteratedFDerivWithin_of_isOpen m hLU hx,
    iteratedFDerivWithin_of_isOpen m hU (Metric.mem_ball_self hr)] at key

private theorem d4b1_ampTaylorCoeff_congr_eq {f g : ℂ → ℂ} (hfg : f =ᶠ[𝓝 (0 : ℂ)] g) (l : ℕ) :
    ampTaylorCoeff f l = ampTaylorCoeff g l := by
  unfold ampTaylorCoeff; rw [Filter.EventuallyEq.iteratedDeriv_eq l hfg]

private theorem d4b1_ampTaylorCoeff_sub_lin
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (l : ℕ) :
    ampTaylorCoeff (fun ε => f ε - g ε) l = ampTaylorCoeff f l - ampTaylorCoeff g l := by
  unfold ampTaylorCoeff
  rw [show (fun ε => f ε - g ε) = f - g from rfl,
    iteratedDeriv_sub (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), smul_sub]

private theorem d4b1_jetCoeff_sub (hBasic : T_5_jet_coeff_basic) (N : ℕ) (u v : JetAlgebra N) (l : ℕ) :
    jetCoeff N (u - v) l = jetCoeff N u l - jetCoeff N v l := by
  rw [sub_eq_add_neg, (hBasic N).1 u (-v) l]
  have hneg : jetCoeff N (-v) l = -jetCoeff N v l := by
    have := (hBasic N).2.1 (-1 : ℂ) v l
    simpa [neg_one_smul] using this
  rw [hneg, ← sub_eq_add_neg]

private theorem d4b1_ideal_zero {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)}
    (hU : IsOpen U) (m : ℕ) : (fun _ : Fin p → ℂ => (0 : ℂ)) ∈ k5LocIdeal S U m := by
  intro x hx
  refine ⟨U, hU, hx, Subset.rfl, ?_⟩
  induction m with
  | zero => exact analyticOnNhd_const
  | succ k ih => exact ⟨fun _ _ => 0, fun _ _ => ih, fun _ _ => by simp⟩

private theorem d4b1_ideal_restrict (hId : T_5_ideal_calculus)
    {p : ℕ} {S : Finset (Fin p)} {U V : Set (Fin p → ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {m : ℕ} {f : (Fin p → ℂ) → ℂ} (hf : f ∈ k5LocIdeal S U m) :
    f ∈ k5LocIdeal S V m :=
  (hId p S U hU).2.2.2.2.2.2.2.2.2.2.1 m f V hV hVU hf

private theorem d4b1_jet_mono (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} (hU : IsOpen U) {N K₁ K₂ : ℕ}
    (hK : K₁ ≤ K₂) {F₁ F₂ : ℂ × (Fin p → ℂ) → ℂ} (hF : D4b1JetEq S U N K₂ F₁ F₂) :
    D4b1JetEq S U N K₁ F₁ F₂ :=
  fun l hl => hCalc.2.2.2.2.1 p S U hU _ (Nat.add_le_add_right hK 1) (hF l hl)

private theorem d4b1_jet_restrict (hId : T_5_ideal_calculus)
    {p : ℕ} {S : Finset (Fin p)} {U V : Set (Fin p → ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {N D : ℕ} {F₁ F₂ : ℂ × (Fin p → ℂ) → ℂ} (hF : D4b1JetEq S U N D F₁ F₂) :
    D4b1JetEq S V N D F₁ F₂ :=
  fun l hl => d4b1_ideal_restrict hId hU hV hVU (hF l hl)

private theorem d4b1_jet_sum (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus) {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} {rε : ℝ}
    (hU : IsOpen U) (hrε : 0 < rε) {N K : ℕ} {ι : Type*} (s : Finset ι)
    (F₁ F₂ : ι → ℂ × (Fin p → ℂ) → ℂ)
    (hF1 : ∀ t ∈ s, AnalyticOnNhd ℂ (F₁ t) (ball 0 rε ×ˢ U))
    (hF2 : ∀ t ∈ s, AnalyticOnNhd ℂ (F₂ t) (ball 0 rε ×ˢ U))
    (hJ : ∀ t ∈ s, D4b1JetEq S U N K (F₁ t) (F₂ t)) :
    D4b1JetEq S U N K (fun u => ∑ t ∈ s, F₁ t u) (fun u => ∑ t ∈ s, F₂ t u) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro l _
    refine (hId p S U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (d4b1_ideal_zero hU _) fun y _ => ?_
    simp [ampTaylorCoeff]
  | @insert x s' hx ih =>
    have h1x := hF1 x (Finset.mem_insert_self x s')
    have h2x := hF2 x (Finset.mem_insert_self x s')
    have h1s : AnalyticOnNhd ℂ (fun u => ∑ t ∈ s', F₁ t u) (ball 0 rε ×ˢ U) :=
      fun u hu => d4b1_an_finset_sum s' _ fun t ht => hF1 t (Finset.mem_insert_of_mem ht) u hu
    have h2s : AnalyticOnNhd ℂ (fun u => ∑ t ∈ s', F₂ t u) (ball 0 rε ×ˢ U) :=
      fun u hu => d4b1_an_finset_sum s' _ fun t ht => hF2 t (Finset.mem_insert_of_mem ht) u hu
    have ih' := ih (fun t ht => hF1 t (Finset.mem_insert_of_mem ht))
      (fun t ht => hF2 t (Finset.mem_insert_of_mem ht)) (fun t ht => hJ t (Finset.mem_insert_of_mem ht))
    have hadd := ((hEng.1 p S U rε N K hU hrε).1 _ _ _ _ h1x h2x h1s h2s
      (hJ x (Finset.mem_insert_self x s')) ih').1
    intro l hl
    refine (hId p S U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (hadd l hl) fun y _ => ?_
    congr 1; funext ε; simp [Finset.sum_insert hx]

private def d4b1ToPoint : (Fin 4 → ℂ) →ₗ[ℂ] Point where
  toFun y idx := y (finProdFinEquiv idx)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def d4b1FromPoint : Point →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x k := x (finProdFinEquiv.symm k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def d4b1PointEquiv : (Fin 4 → ℂ) ≃ₗᵢ[ℂ] Point where
  toLinearMap := d4b1ToPoint
  invFun := d4b1FromPoint
  left_inv y := by ext k; simp [d4b1ToPoint, d4b1FromPoint]
  right_inv x := by ext idx; simp [d4b1ToPoint, d4b1FromPoint]
  norm_map' y := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
      intro idx; exact norm_le_pi_norm y (finProdFinEquiv idx)
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro k
      have := norm_le_pi_norm (d4b1ToPoint y) (finProdFinEquiv.symm k)
      simpa [d4b1ToPoint] using this

private theorem d4b1_pointEquiv_apply (y : Fin 4 → ℂ) (idx : Index) :
    d4b1PointEquiv y idx = y (finProdFinEquiv idx) := rfl

private theorem d4b1_pointEquiv_symm_apply (x : Point) (k : Fin 4) :
    d4b1PointEquiv.symm x k = x (finProdFinEquiv.symm k) := rfl

private theorem d4b1_toPoint_single (a : Index) :
    d4b1PointEquiv (Pi.single (finProdFinEquiv a) (1 : ℂ)) = Pi.single a (1 : ℂ) := by
  ext b
  simp only [d4b1_pointEquiv_apply, Pi.single_apply]
  by_cases h : b = a
  · subst h; simp
  · have hne : finProdFinEquiv b ≠ finProdFinEquiv a := fun he => h (finProdFinEquiv.injective he)
    simp [h, hne]

private theorem d4b1_coordPartial_eq_k5PD {f : Point → ℂ} {y : Fin 4 → ℂ}
    (hf : AnalyticAt ℂ f (d4b1PointEquiv y)) (a : Index) :
    coordPartial a f (d4b1PointEquiv y) =
      k5PD (finProdFinEquiv a) (fun w => f (d4b1PointEquiv w)) y := by
  have hshift : (fun t : ℂ => shift (d4b1PointEquiv y) a t) =
      (fun t : ℂ => d4b1PointEquiv y + t • Pi.single a (1 : ℂ)) := by
    funext t; ext b
    by_cases h : b = a
    · subst h; simp [shift]
    · simp [shift, h]
  have hline : HasDerivAt (fun t : ℂ => d4b1PointEquiv y + t • Pi.single a (1 : ℂ))
      (Pi.single a (1 : ℂ)) 0 := by
    have h1 := (hasDerivAt_const (0 : ℂ) (d4b1PointEquiv y)).add
      ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a (1 : ℂ)))
    rw [zero_add, one_smul] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hd : HasDerivAt (fun t : ℂ => f (shift (d4b1PointEquiv y) a t))
      (fderiv ℂ f (d4b1PointEquiv y) (Pi.single a (1 : ℂ))) 0 := by
    have hfshift : (fun t : ℂ => f (shift (d4b1PointEquiv y) a t)) =
        (fun t : ℂ => f (d4b1PointEquiv y + t • Pi.single a (1 : ℂ))) := by
      funext t; rw [congrFun hshift t]
    rw [hfshift]
    have hfd : HasFDerivAt f (fderiv ℂ f (d4b1PointEquiv y)) (d4b1PointEquiv y + (0 : ℂ) • Pi.single a (1 : ℂ)) := by
      rw [zero_smul, add_zero]; exact hf.differentiableAt.hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hline).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hcomp := hf.differentiableAt.hasFDerivAt.comp y
    (d4b1PointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := y))
  change deriv (fun t : ℂ => f (shift (d4b1PointEquiv y) a t)) 0 =
    fderiv ℂ (f ∘ d4b1PointEquiv) y (Pi.single (finProdFinEquiv a) (1 : ℂ))
  rw [hd.deriv, hcomp.fderiv]
  change fderiv ℂ f (d4b1PointEquiv y) (Pi.single a (1 : ℂ)) =
    fderiv ℂ f (d4b1PointEquiv y) (d4b1PointEquiv (Pi.single (finProdFinEquiv a) (1 : ℂ)))
  rw [d4b1_toPoint_single]

private theorem d4b1_matrix_inv_reindex (A : Matrix Index Index ℂ) (hdet : A.det ≠ 0) :
    let B : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of fun i j => A (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
    B.det ≠ 0 ∧ ∀ a b : Index, (A⁻¹) a b = (B⁻¹) (finProdFinEquiv a) (finProdFinEquiv b) := by
  intro B
  have hAB : B = Matrix.reindex finProdFinEquiv finProdFinEquiv A := by ext i j; rfl
  have hdetB : B.det ≠ 0 := by rw [hAB, Matrix.det_reindex_self]; exact hdet
  refine ⟨hdetB, fun a b => ?_⟩
  let C : Matrix Index Index ℂ := Matrix.of fun p q => (B⁻¹) (finProdFinEquiv p) (finProdFinEquiv q)
  have hAC : A * C = 1 := by
    ext p q
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hdetB))
      (finProdFinEquiv p)) (finProdFinEquiv q)
    simp only [Matrix.mul_apply, Matrix.one_apply] at hmul ⊢
    have hsum_eq : ∑ j : Index, A p j * C j q = ∑ k : Fin 4, B (finProdFinEquiv p) k * B⁻¹ k (finProdFinEquiv q) :=
      Fintype.sum_equiv finProdFinEquiv _ _ fun j => by
        simp only [B, C, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [hsum_eq, hmul]; simp [finProdFinEquiv.injective.eq_iff]
  rw [left_inv_eq_right_inv (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)) hAC]; rfl

private theorem d4b1_isOpen_k5Tube (δ R : ℝ) : IsOpen (k5Tube δ R) :=
  (isOpen_lt (continuous_norm.comp (continuous_apply (0 : Fin 5))) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_apply (1 : Fin 5))) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_apply (3 : Fin 5))) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp (continuous_apply (2 : Fin 5))) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_apply (4 : Fin 5))) continuous_const))))

private theorem d4b1_isOpen_U6 (rPt R' : ℝ) :
    IsOpen {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'} := by
  have h1 : IsOpen {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt} := by
    rw [show {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt} =
        ⋂ k : Fin 4, {w | ‖w (Fin.castAdd 2 k)‖ < rPt} by ext; simp]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
  exact h1.inter ((isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_apply 5)) continuous_const))

private theorem d4b1_append_4 (a : Fin 4 → ℂ) (b : K5Dir) : Fin.append a b 4 = b 0 :=
  Fin.append_right a b (0 : Fin 2)

private theorem d4b1_append_5 (a : Fin 4 → ℂ) (b : K5Dir) : Fin.append a b 5 = b 1 :=
  Fin.append_right a b (1 : Fin 2)

private theorem d4b1_ideal_of_spatial_fin4
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    {rε rPt : ℝ} (hrε : 0 < rε) (hrPt : 0 < rPt) {N D : ℕ}
    {f₁ f₂ : ℂ × MPt → ℂ}
    (hf1 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => f₁ (u.1, d4b1PointEquiv u.2)) (ball 0 rε ×ˢ ball 0 rPt))
    (hf2 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => f₂ (u.1, d4b1PointEquiv u.2)) (ball 0 rε ×ˢ ball 0 rPt))
    (hSp : SpatialJetEqAtMarkV2 N D
      (fun x => jetTrunc N (fun ε => f₁ (ε, x)))
      (fun x => jetTrunc N (fun ε => f₂ (ε, x)))) :
    D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) N D
      (fun u => f₁ (u.1, d4b1PointEquiv u.2)) (fun u => f₂ (u.1, d4b1PointEquiv u.2)) := by
  intro l hl
  have hAn : AnalyticOnNhd ℂ (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₁ (ε, d4b1PointEquiv y) - f₂ (ε, d4b1PointEquiv y)) l) (ball 0 rPt) :=
    d4b1_anOn_ampTaylorCoeff isOpen_ball hrε (fun u hu => d4b1_an_sub (hf1 u hu) (hf2 u hu)) l
  rw [hCalc.1 4 Finset.univ (ball 0 rPt) isOpen_ball (D + 1) _ hAn]
  intro y hy hy0 L hLlen _
  have hyz : y = 0 := by ext i; exact hy0 i (Finset.mem_univ i)
  subst hyz
  let v : Fin L.length → Fin 4 := fun r => L.get r
  have hLv : List.ofFn v = L := List.ofFn_get L
  rw [← hLv, ← hCalc.2.2.2.2.2.1 4 (ball 0 rPt) isOpen_ball _ hAn L.length 0 (Metric.mem_ball_self hrPt) v]
  let hL : (Fin 4 → ℂ) →L[ℂ] MPt := d4b1PointEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have heq_sub : (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₁ (ε, d4b1PointEquiv y) - f₂ (ε, d4b1PointEquiv y)) l) =ᶠ[𝓝 (0 : Fin 4 → ℂ)]
      (((fun x : MPt => jetCoeff N (jetTrunc N (fun ε => f₁ (ε, x))) l) ∘ hL) -
       ((fun x : MPt => jetCoeff N (jetTrunc N (fun ε => f₂ (ε, x))) l) ∘ hL)) := by
    filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrPt)] with y hy
    dsimp only [Pi.sub_apply, Function.comp_apply, hL]
    rw [hTrunc N _ l, hTrunc N _ l]; simp only [hl, ↓reduceIte]
    exact d4b1_ampTaylorCoeff_sub_lin
      (d4b1_an_slice_fst (hf1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
      (d4b1_an_slice_fst (hf2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) l
  rw [(Filter.EventuallyEq.iteratedFDeriv ℂ heq_sub L.length).eq_of_nhds]
  have h1a : AnalyticAt ℂ ((fun x : MPt => jetCoeff N (jetTrunc N (fun ε => f₁ (ε, x))) l) ∘ hL) 0 :=
    (show AnalyticAt ℂ (fun x : MPt => jetCoeff N (jetTrunc N (fun ε => f₁ (ε, x))) l) (hL 0) by rw [map_zero]; exact (hSp.1 l hl).1).comp (hL.analyticAt (0 : Fin 4 → ℂ))
  have h2a : AnalyticAt ℂ ((fun x : MPt => jetCoeff N (jetTrunc N (fun ε => f₂ (ε, x))) l) ∘ hL) 0 :=
    (show AnalyticAt ℂ (fun x : MPt => jetCoeff N (jetTrunc N (fun ε => f₂ (ε, x))) l) (hL 0) by rw [map_zero]; exact (hSp.1 l hl).2).comp (hL.analyticAt (0 : Fin 4 → ℂ))
  rw [iteratedFDeriv_sub_apply (h1a.contDiffAt.of_le le_top) (h2a.contDiffAt.of_le le_top),
    d4b1_iteratedFDeriv_comp_clm hL (by simpa using (hSp.1 l hl).1) L.length,
    d4b1_iteratedFDeriv_comp_clm hL (by simpa using (hSp.1 l hl).2) L.length,
    map_zero, hSp.2 l hl L.length (Nat.lt_succ_iff.mp hLlen), sub_self]; simp

private theorem d4b1_compact_sky_ball_cover
    {P : ℂ × P9Pt → Prop}
    (hloc : ∀ z : P9Pt, CompactModelSky z → ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), z), P q) :
    ∃ rε δ R : ℝ, 0 < rε ∧ 0 < δ ∧ 1 < R ∧ ∀ q ∈ ball (0 : ℂ) rε ×ˢ k5Tube δ R, P q := by
  let K : Set P9Pt := {z | CompactModelSky z}
  have hK_closed : IsClosed K := by
    have heq : K = {z : P9Pt | z 0 = 0} ∩ ({z : P9Pt | z 1 = 0} ∩ ({z : P9Pt | z 3 = 0} ∩
        ({z : P9Pt | ‖z 2‖ ≤ 1} ∩ {z : P9Pt | ‖z 4‖ ≤ 1}))) := by
      ext z; simp [K, CompactModelSky, k5Sky, and_assoc]
    rw [heq]
    exact (isClosed_eq (continuous_apply (0 : Fin 5)) continuous_const).inter
      ((isClosed_eq (continuous_apply (1 : Fin 5)) continuous_const).inter
        ((isClosed_eq (continuous_apply (3 : Fin 5)) continuous_const).inter
          ((isClosed_le (continuous_norm.comp (continuous_apply (2 : Fin 5))) continuous_const).inter
            (isClosed_le (continuous_norm.comp (continuous_apply (4 : Fin 5))) continuous_const))))
  have hK_comp : IsCompact K := by
    refine (isCompact_closedBall (0 : P9Pt) 1).of_isClosed_subset hK_closed fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k; fin_cases k <;> simp [hz.1.1, hz.1.2.1, hz.1.2.2, hz.2.1, hz.2.2]
  have hex : ∀ z ∈ K, ∃ ρ > (0 : ℝ), ∀ q : ℂ × P9Pt, ‖q.1‖ < ρ → dist q.2 z < ρ → P q := fun z hz => by
    obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hloc z hz)
    exact ⟨ρ, hρ, fun q hq1 hq2 => hb q (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨by simpa [dist_zero_right] using hq1, hq2⟩)⟩
  classical
  choose ρ hρ hρP using hex
  obtain ⟨t, -, ht⟩ := hK_comp.elim_nhds_subcover (fun z => if hz : z ∈ K then ball z (ρ z hz / 2) else ∅)
    fun z hz => by simp only [hz, ↓reduceDIte]; exact Metric.ball_mem_nhds z (half_pos (hρ z hz))
  have htE : t.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; subst he
    have h0K : (0 : P9Pt) ∈ K := ⟨⟨rfl, rfl, rfl⟩, by simp, by simp⟩
    have := ht h0K; simp at this
  let η : ℝ := t.inf' htE (fun z => if hz : z ∈ K then ρ z hz / 2 else 1)
  have hη : 0 < η := (Finset.lt_inf'_iff _).mpr fun z _ => by
    by_cases hz : z ∈ K
    · simp only [hz, ↓reduceDIte]; exact half_pos (hρ z hz)
    · simp only [hz, ↓reduceDIte]; exact zero_lt_one
  refine ⟨η, η, 1 + η, hη, hη, by linarith, fun q hq => ?_⟩
  let clip : ℂ → ℂ := fun c => if ‖c‖ ≤ 1 then c else ((‖c‖ : ℂ)⁻¹ * c)
  have hclip : ∀ c : ℂ, ‖c‖ < 1 + η → ‖clip c‖ ≤ 1 ∧ ‖c - clip c‖ < η := by
    intro c hc
    by_cases h1 : ‖c‖ ≤ 1
    · refine ⟨?_, ?_⟩ <;> simp [clip, h1, hη]
    · push Not at h1
      have hpos : 0 < ‖c‖ := lt_trans zero_lt_one h1
      simp only [clip, not_le.mpr h1, ↓reduceIte]
      have hnc : ‖(‖c‖ : ℂ)⁻¹ * c‖ = 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
      have hdiff : c - (‖c‖ : ℂ)⁻¹ * c = ((1 - ‖c‖⁻¹ : ℝ) : ℂ) * c := by push_cast; ring
      have hnd : ‖c - (‖c‖ : ℂ)⁻¹ * c‖ = ‖c‖ - 1 := by
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
          have : ‖c‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1; linarith)]
        have hne : ‖c‖ ≠ 0 := ne_of_gt hpos; field_simp
      exact ⟨le_of_eq hnc, by rw [hnd]; linarith⟩
  let w' : P9Pt := ![0, 0, clip (q.2 2), 0, clip (q.2 4)]
  have hw'K : w' ∈ K := ⟨⟨rfl, rfl, rfl⟩, (hclip _ hq.2.2.2.2.1).1, (hclip _ hq.2.2.2.2.2).1⟩
  have hdist : dist q.2 w' < η := by
    rw [dist_eq_norm, pi_norm_lt_iff hη]
    intro k; fin_cases k
    · simpa [w'] using hq.2.1
    · simpa [w'] using hq.2.2.1
    · simpa [w'] using (hclip _ hq.2.2.2.2.1).2
    · simpa [w'] using hq.2.2.2.1
    · simpa [w'] using (hclip _ hq.2.2.2.2.2).2
  obtain ⟨z0, hz0t, hz0m⟩ := Set.mem_iUnion₂.mp (ht hw'K)
  by_cases hz0K : z0 ∈ K
  · simp only [hz0K, ↓reduceDIte] at hz0m
    have hle : η ≤ ρ z0 hz0K / 2 := by
      simpa only [hz0K, ↓reduceDIte] using
        Finset.inf'_le (f := fun z => if hz : z ∈ K then ρ z hz / 2 else 1) hz0t
    have hq1 : ‖q.1‖ < ρ z0 hz0K := by
      have hqn : ‖q.1‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hq.1
      linarith [hρ z0 hz0K]
    have hq2 : dist q.2 z0 < ρ z0 hz0K := by
      calc dist q.2 z0 ≤ dist q.2 w' + dist w' z0 := dist_triangle _ _ _
        _ < η + ρ z0 hz0K / 2 := add_lt_add hdist (Metric.mem_ball.mp hz0m)
        _ ≤ ρ z0 hz0K := by linarith
    exact hρP z0 hz0K q hq1 hq2
  · simp only [hz0K, ↓reduceDIte] at hz0m; exact False.elim hz0m

/-- Flat metric germ `g =ᶠ[𝓝 0] FixedTangent.metric` satisfies `IsMarkedNormalEinsteinOn 0 g ρ`. -/
private theorem d4b1_flat_isMarkedNormalEinsteinOn {g : MetricField}
    (hg : ∀ᶠ x in 𝓝 (0 : Point), g x = FixedTangent.metric) :
    ∃ ρ : ℝ, 0 < ρ ∧ IsMarkedNormalEinsteinOn 0 g ρ ∧ ∀ x ∈ ball (0 : Point) ρ, g x = FixedTangent.metric := by
  obtain ⟨ρ, hρ, hgb⟩ := Metric.eventually_nhds_iff_ball.mp hg
  have hη_det : FixedTangent.metric.det ≠ 0 :=
    isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)
  have hconn0 : ∀ x ∈ ball (0 : Point) ρ, ∀ a b m : Index,
      connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b m = 0 := by
    intro x hx a b m
    have heq : ∀ c e : Index, (fun y : Point => g y c e) =ᶠ[𝓝 x] fun _ => FixedTangent.metric c e := fun c e =>
      Filter.Eventually.mono (isOpen_ball.mem_nhds hx) fun y hy => congrFun (congrFun (hgb y hy) c) e
    have hcp0 : ∀ r c e : Index, coordPartial r (fun y => g y c e) x = 0 := fun r c e => by
      have hline : (fun t : ℂ => g (shift x r t) c e) =ᶠ[𝓝 (0 : ℂ)] fun _ => FixedTangent.metric c e :=
        Filter.Eventually.mono ((CoordinateFields.continuous_shift x r).continuousAt (x := (0 : ℂ)) |>.preimage_mem_nhds
          ((isOpen_ball (x := (0 : Point)) (ε := ρ)).mem_nhds (by rw [CoordinateFields.shift_zero]; exact hx)))
          fun t ht => congrFun (congrFun (hgb _ ht) c) e
      unfold coordPartial; rw [hline.deriv_eq, deriv_const]
    unfold connection CoordinateCurvature.lowerConnection metricFirst
    simp [hcp0, Matrix.mulVec, dotProduct]
  have hcurv0 : ∀ x ∈ ball (0 : Point) ρ, ∀ a b c e : Index,
      curvature g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b c e = 0 := by
    intro x hx a b c e
    have hcp_conn : ∀ r p q s : Index,
        coordPartial r (fun y => connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y p q s) x = 0 := by
      intro r p q s
      have hline : (fun t : ℂ => connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (shift x r t) p q s) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
        Filter.Eventually.mono ((CoordinateFields.continuous_shift x r).continuousAt (x := (0 : ℂ)) |>.preimage_mem_nhds
          ((isOpen_ball (x := (0 : Point)) (ε := ρ)).mem_nhds (by rw [CoordinateFields.shift_zero]; exact hx)))
          fun t ht => hconn0 _ ht p q s
      unfold coordPartial; rw [hline.deriv_eq, deriv_const]
    unfold CoordinateFields.curvature CoordinateFields.raisedCurvature
    simp [hconn0 x hx, hcp_conn]
  refine ⟨ρ, hρ, ⟨hρ, hgb 0 (Metric.mem_ball_self hρ), fun x hx => ⟨?_, ?_, ?_, ?_, ?_⟩⟩, fun x hx => hgb x hx⟩
  · intro i j
    exact analyticAt_const.congr (Filter.Eventually.mono (isOpen_ball.mem_nhds hx) fun y hy => (congrFun (congrFun (hgb y hy) i) j).symm)
  · rw [hgb x hx]; exact hη_det
  · intro i j; rw [hgb x hx]; exact FixedTangent.metric_symmetric i j
  · intro b c; unfold WaveMetricGeometry.ricci; simp [hcurv0 x hx]
  · intro m; simp [hconn0 x hx]

/-- Christoffel connection `(N, D - 1)`-jet propagation on `ball 0 rPt`. -/
private theorem d4b1_inv_and_conn
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {rε rPt : ℝ} (hrε : 0 < rε) (_hrPt : 0 < rPt) {N D : ℕ} (hD : 1 ≤ D)
    (g₁ g₂ : ℂ → MetricField)
    (hg1 : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => g₁ u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt))
    (hg2 : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => g₂ u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt))
    (hdet1 : ∀ u ∈ ball (0 : ℂ) rε ×ˢ ball (0 : Fin 4 → ℂ) rPt, (g₁ u.1 (d4b1PointEquiv u.2)).det ≠ 0)
    (hdet2 : ∀ u ∈ ball (0 : ℂ) rε ×ˢ ball (0 : Fin 4 → ℂ) rPt, (g₂ u.1 (d4b1PointEquiv u.2)).det ≠ 0)
    (hg0 : ∀ y ∈ ball (0 : Fin 4 → ℂ) rPt, g₁ 0 (d4b1PointEquiv y) = g₂ 0 (d4b1PointEquiv y))
    (hJet : ∀ a b : Index, D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) N D
      (fun u => g₁ u.1 (d4b1PointEquiv u.2) a b) (fun u => g₂ u.1 (d4b1PointEquiv u.2) a b)) :
    ∀ b c m : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d4b1PointEquiv u.2) b c m) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d4b1PointEquiv u.2) b c m) (ball 0 rε ×ˢ ball 0 rPt) ∧
      D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) N (D - 1)
        (fun u => connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d4b1PointEquiv u.2) b c m)
        (fun u => connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d4b1PointEquiv u.2) b c m) := by
  let U : Set (Fin 4 → ℂ) := ball 0 rPt
  have hU : IsOpen U := isOpen_ball
  let inv1 : Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a b u =>
    ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1) (d4b1PointEquiv u.2) a b
  let inv2 : Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a b u =>
    ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1) (d4b1PointEquiv u.2) a b
  have hInv : ∀ a b : Index, AnalyticOnNhd ℂ (inv1 a b) (ball 0 rε ×ˢ U) ∧
      AnalyticOnNhd ℂ (inv2 a b) (ball 0 rε ×ˢ U) ∧ D4b1JetEq Finset.univ U N D (inv1 a b) (inv2 a b) := by
    let B₁ : ℂ × (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun u =>
      Matrix.of fun i j => g₁ u.1 (d4b1PointEquiv u.2) (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
    let B₂ : ℂ × (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun u =>
      Matrix.of fun i j => g₂ u.1 (d4b1PointEquiv u.2) (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
    have hBinv := (hEng.1 4 Finset.univ U rε N D hU hrε).2.2 4 B₁ B₂
      (fun i j => hg1 _ _) (fun i j => hg2 _ _)
      (fun y hy => ⟨(d4b1_matrix_inv_reindex _ (hdet1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)).1,
        by ext i j; simp [B₁, B₂, hg0 y hy]⟩)
      (fun i j => hJet _ _)
    intro a b
    refine ⟨fun u hu => d4b1_an_matrix_inv (fun p q => hg1 p q u hu) (hdet1 u hu) a b,
      fun u hu => d4b1_an_matrix_inv (fun p q => hg2 p q u hu) (hdet2 u hu) a b,
      fun l hl => (hId 4 Finset.univ U hU).2.2.2.2.2.2.2.2.2.1 _ _ _
        (hBinv (finProdFinEquiv a) (finProdFinEquiv b) l hl) fun y hy =>
        d4b1_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε))
          fun ε hε => by
            change (B₁ (ε, y))⁻¹ (finProdFinEquiv a) (finProdFinEquiv b) - (B₂ (ε, y))⁻¹ (finProdFinEquiv a) (finProdFinEquiv b) =
              (g₁ ε (d4b1PointEquiv y))⁻¹ a b - (g₂ ε (d4b1PointEquiv y))⁻¹ a b
            rw [(d4b1_matrix_inv_reindex (g₁ ε (d4b1PointEquiv y)) (hdet1 (ε, y) ⟨hε, hy⟩)).2 a b,
              (d4b1_matrix_inv_reindex (g₂ ε (d4b1PointEquiv y)) (hdet2 (ε, y) ⟨hε, hy⟩)).2 a b]) l⟩
  have hcp : ∀ (F₁ F₂ : ℂ → Point → ℂ),
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => F₁ u.1 (d4b1PointEquiv u.2)) (ball 0 rε ×ˢ U) →
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => F₂ u.1 (d4b1PointEquiv u.2)) (ball 0 rε ×ˢ U) →
      D4b1JetEq Finset.univ U N D (fun u => F₁ u.1 (d4b1PointEquiv u.2)) (fun u => F₂ u.1 (d4b1PointEquiv u.2)) →
      ∀ a : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => coordPartial a (F₁ u.1) (d4b1PointEquiv u.2)) (ball 0 rε ×ˢ U) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => coordPartial a (F₂ u.1) (d4b1PointEquiv u.2)) (ball 0 rε ×ˢ U) ∧
        D4b1JetEq Finset.univ U N (D - 1)
          (fun u => coordPartial a (F₁ u.1) (d4b1PointEquiv u.2))
          (fun u => coordPartial a (F₂ u.1) (d4b1PointEquiv u.2)) := by
    intro F₁ F₂ hF1 hF2 hFJ a
    have hpd1 := d4b1_an_k5PD_joint hU hrε hF1 (finProdFinEquiv a)
    have hpd2 := d4b1_an_k5PD_joint hU hrε hF2 (finProdFinEquiv a)
    have hpdJ := (hEng.2.1 4 Finset.univ U rε N D _ _ hU hrε hF1 hF2 hFJ).2 hD (finProdFinEquiv a)
    have heq1 : ∀ u ∈ ball (0 : ℂ) rε ×ˢ U,
        coordPartial a (F₁ u.1) (d4b1PointEquiv u.2) = k5PD (finProdFinEquiv a) (fun w => F₁ u.1 (d4b1PointEquiv w)) u.2 := fun u hu =>
      d4b1_coordPartial_eq_k5PD ((d4b1_an_comp_of (d4b1PointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _)
        (by simpa using d4b1_an_slice_snd (hF1 u hu))).congr (Eventually.of_forall fun x => by simp)) a
    have heq2 : ∀ u ∈ ball (0 : ℂ) rε ×ˢ U,
        coordPartial a (F₂ u.1) (d4b1PointEquiv u.2) = k5PD (finProdFinEquiv a) (fun w => F₂ u.1 (d4b1PointEquiv w)) u.2 := fun u hu =>
      d4b1_coordPartial_eq_k5PD ((d4b1_an_comp_of (d4b1PointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _)
        (by simpa using d4b1_an_slice_snd (hF2 u hu))).congr (Eventually.of_forall fun x => by simp)) a
    exact ⟨fun u hu => (hpd1 u hu).congr (Filter.Eventually.mono ((isOpen_ball.prod hU).mem_nhds hu) fun q hq => (heq1 q hq).symm),
      fun u hu => (hpd2 u hu).congr (Filter.Eventually.mono ((isOpen_ball.prod hU).mem_nhds hu) fun q hq => (heq2 q hq).symm),
      fun l hl => (hId 4 Finset.univ U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (hpdJ l hl) fun y hy =>
        d4b1_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε))
          fun ε hε => by dsimp only; rw [heq1 (ε, y) ⟨hε, hy⟩, heq2 (ε, y) ⟨hε, hy⟩]) l⟩
  let lc1 : Index → Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun b c n u =>
    CoordinateCurvature.lowerConnection (metricFirst (g₁ u.1) (d4b1PointEquiv u.2)) b c n
  let lc2 : Index → Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun b c n u =>
    CoordinateCurvature.lowerConnection (metricFirst (g₂ u.1) (d4b1PointEquiv u.2)) b c n
  have hlow : ∀ b c n : Index, AnalyticOnNhd ℂ (lc1 b c n) (ball 0 rε ×ˢ U) ∧
      AnalyticOnNhd ℂ (lc2 b c n) (ball 0 rε ×ˢ U) ∧ D4b1JetEq Finset.univ U N (D - 1) (lc1 b c n) (lc2 b c n) := by
    intro b c n
    have h1 := hcp (fun ε x => g₁ ε x c n) (fun ε x => g₂ ε x c n) (hg1 c n) (hg2 c n) (hJet c n) b
    have h2 := hcp (fun ε x => g₁ ε x b n) (fun ε x => g₂ ε x b n) (hg1 b n) (hg2 b n) (hJet b n) c
    have h3 := hcp (fun ε x => g₁ ε x b c) (fun ε x => g₂ ε x b c) (hg1 b c) (hg2 b c) (hJet b c) n
    have halg := (hEng.1 4 Finset.univ U rε N (D - 1) hU hrε).1
    have hadd := (halg _ _ _ _ h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2 h2.2.2).1
    have hsub := (halg _ _ _ _
      (fun u hu => d4b1_an_add (h1.1 u hu) (h2.1 u hu)) (fun u hu => d4b1_an_add (h1.2.1 u hu) (h2.2.1 u hu))
      h3.1 h3.2.1 hadd h3.2.2).2.1
    have hmul := (halg (fun _ => (2 : ℂ)⁻¹) (fun _ => (2 : ℂ)⁻¹) _ _
      analyticOnNhd_const analyticOnNhd_const
      (fun u hu => d4b1_an_sub (d4b1_an_add (h1.1 u hu) (h2.1 u hu)) (h3.1 u hu))
      (fun u hu => d4b1_an_sub (d4b1_an_add (h1.2.1 u hu) (h2.2.1 u hu)) (h3.2.1 u hu))
      (fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hU _) hsub).2.2
    refine ⟨fun u hu => d4b1_an_div (d4b1_an_sub (d4b1_an_add (h1.1 u hu) (h2.1 u hu)) (h3.1 u hu)) analyticAt_const (by norm_num),
      fun u hu => d4b1_an_div (d4b1_an_sub (d4b1_an_add (h1.2.1 u hu) (h2.2.1 u hu)) (h3.2.1 u hu)) analyticAt_const (by norm_num),
      fun l hl => (hId 4 Finset.univ U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (hmul l hl) fun y _ => ?_⟩
    congr 1; funext ε; simp only [lc1, lc2, CoordinateCurvature.lowerConnection, metricFirst]; ring
  intro b c m
  have hprod : ∀ n : Index, D4b1JetEq Finset.univ U N (D - 1)
      (fun u => inv1 m n u * lc1 b c n u) (fun u => inv2 m n u * lc2 b c n u) := fun n =>
    ((hEng.1 4 Finset.univ U rε N (D - 1) hU hrε).1 (inv1 m n) (inv2 m n) (lc1 b c n) (lc2 b c n)
      (hInv m n).1 (hInv m n).2.1 (hlow b c n).1 (hlow b c n).2.1
      (d4b1_jet_mono hCalc hU (Nat.sub_le D 1) (hInv m n).2.2) (hlow b c n).2.2).2.2
  have hsum := d4b1_jet_sum hEng hId hU hrε Finset.univ
    (fun n u => inv1 m n u * lc1 b c n u) (fun n u => inv2 m n u * lc2 b c n u)
    (fun n _ u hu => d4b1_an_mul ((hInv m n).1 u hu) ((hlow b c n).1 u hu))
    (fun n _ u hu => d4b1_an_mul ((hInv m n).2.1 u hu) ((hlow b c n).2.1 u hu))
    (fun n _ => hprod n)
  exact ⟨fun u hu => d4b1_an_finset_sum Finset.univ _ fun n _ => d4b1_an_mul ((hInv m n).1 u hu) ((hlow b c n).1 u hu),
    fun u hu => d4b1_an_finset_sum Finset.univ _ fun n _ => d4b1_an_mul ((hInv m n).2.1 u hu) ((hlow b c n).2.1 u hu), hsum⟩

/-! ## Section 1: Radial Frame (`A.frame`) via Engine Clause 7 -/

private theorem d4b1_flat_radial_frame_eq_one {ρ : ℝ} {g : MetricField} {F : Point → Matrix Index Index ℂ}
    (hgf : ∀ y ∈ ball (0 : Fin 4 → ℂ) ρ, g (d4b1PointEquiv y) = FixedTangent.metric)
    (hRad : IsRadialFrameOn g ρ F) :
    ∀ y ∈ ball (0 : Fin 4 → ℂ) ρ, F (d4b1PointEquiv y) = 1 := by
  intro y hy; ext a b
  let φ : ℝ → ℂ := fun t => F ((t : ℂ) • d4b1PointEquiv y) a b
  have hφ_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) • d4b1PointEquiv y ∈ ball (0 : Point) ρ := fun t ht => by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1, d4b1PointEquiv.norm_map]
    have hy' : ‖y‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hy
    calc t * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg y)
      _ < ρ := by linarith
  have hconn0 : ∀ x ∈ ball (0 : Point) ρ, ∀ p q m : Index,
      connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x p q m = 0 := fun x hx p q m => by
    have hcp0 : ∀ r c e : Index, coordPartial r (fun z => g z c e) x = 0 := fun r c e => by
      have hline : (fun t : ℂ => g (shift x r t) c e) =ᶠ[𝓝 (0 : ℂ)] fun _ => FixedTangent.metric c e :=
        Filter.Eventually.mono ((CoordinateFields.continuous_shift x r).continuousAt (x := (0 : ℂ)) |>.preimage_mem_nhds
          ((isOpen_ball (x := (0 : Point)) (ε := ρ)).mem_nhds (by rw [CoordinateFields.shift_zero]; exact hx))) fun t ht => by
            have := hgf (d4b1PointEquiv.symm (shift x r t)) (by simpa [Metric.mem_ball, dist_zero_right] using ht)
            simpa using congrFun (congrFun this c) e
      unfold coordPartial; rw [hline.deriv_eq, deriv_const]
    unfold connection CoordinateCurvature.lowerConnection metricFirst; simp [hcp0, Matrix.mulVec, dotProduct]
  have hderiv0 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt φ 0 t := fun t ht => by
    have hxt := hφ_in t ⟨le_of_lt ht.1, ht.2⟩
    have hF_an := (hRad.2 _ hxt).1 a b
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) • d4b1PointEquiv y) (d4b1PointEquiv y) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const (d4b1PointEquiv y)
    have hcomp := (hF_an.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
    have heul := (hRad.2 _ hxt).2.2 a b
    simp only [hconn0 _ hxt, zero_mul, Finset.sum_const_zero, add_zero] at heul
    have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
    have hfd0 : fderiv ℂ (fun z => F z a b) ((t : ℂ) • d4b1PointEquiv y) (d4b1PointEquiv y) = 0 := by
      rw [map_smul, smul_eq_mul] at heul; exact (mul_eq_zero.mp heul).resolve_left hne
    have hval : ((fderiv ℂ (fun z => F z a b) ((t : ℂ) • d4b1PointEquiv y)).restrictScalars ℝ) (d4b1PointEquiv y) = 0 := hfd0
    rw [hval] at hcomp; exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hφ_eq1 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, φ s = φ 1 := fun s hs => by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (s := Set.Ioc (0 : ℝ) 1)
      (f' := fun _ => (0 : ℂ)) (C := 0) (fun t ht => (hderiv0 t ht).hasDerivWithinAt)
      (fun _ _ => by simp) (convex_Ioc 0 1) ⟨zero_lt_one, le_rfl⟩ hs
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt; exact hmvt
  have hsm : Continuous (fun s : ℝ => (s : ℂ) • d4b1PointEquiv y) := Complex.continuous_ofReal.smul continuous_const
  have hcont0 : ContinuousAt φ 0 := ContinuousAt.comp (f := fun s : ℝ => (s : ℂ) • d4b1PointEquiv y) (g := fun z => F z a b)
    ((hRad.2 _ (hφ_in 0 ⟨le_rfl, zero_le_one⟩)).1 a b).continuousAt (hsm.continuousAt (x := (0 : ℝ)))
  have ht1 : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) := hcont0.continuousWithinAt
  have ht2 : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (φ 1)) := tendsto_const_nhds.congr'
    (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun s hs => (hφ_eq1 s ⟨hs.1, le_of_lt hs.2⟩).symm)
  have h01 : φ 0 = φ 1 := tendsto_nhds_unique ht1 ht2
  simpa [φ, hRad.1] using h01.symm

private theorem d4b1_step1a_box_and_conn
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus) (hTrunc : T_6_jet_coeff_trunc_formula)
    (hFrameJoint : T_4_2_actual_radial_frame_joint_of_metric_at_mark)
    {N D : ℕ} (hD : 1 ≤ D)
    (g₁ g₂ : ℂ → MetricField) (F₁ F₂ : ℂ → Point → Matrix Index Index ℂ)
    (γ₁ γ₂ : ℂ → Point → Point → ℂ → Point) {ρ₁ R₁ K₁ T₁ ρ₂ R₂ K₂ T₂ : ℝ}
    (hHF₁ : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g₁ ε) (F₁ ε) (γ₁ ε) ρ₁ R₁ K₁ T₁)
    (hHF₂ : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g₂ ε) (F₂ ε) (γ₂ ε) ρ₂ R₂ K₂ T₂)
    (hgAn : ∀ a b : Index, AnalyticAt ℂ (fun u : ℂ × Point => g₁ u.1 u.2 a b) (0, 0) ∧
      AnalyticAt ℂ (fun u : ℂ × Point => g₂ u.1 u.2 a b) (0, 0))
    (hgFlat : ∀ᶠ x in 𝓝 (0 : Point), g₁ 0 x = FixedTangent.metric ∧ g₂ 0 x = FixedTangent.metric)
    (hgJet : ∀ a b : Index, SpatialJetEqAtMarkV2 N D
      (fun x => jetTrunc N (fun ε => g₁ ε x a b))
      (fun x => jetTrunc N (fun ε => g₂ ε x a b))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min R₁ R₂ ∧
      (∀ u ∈ ball (0 : ℂ) ρ ×ˢ ball (0 : Fin 4 → ℂ) ρ,
        IsHitFlowData (g₁ u.1) (F₁ u.1) (γ₁ u.1) ρ₁ R₁ K₁ T₁ ∧
        IsHitFlowData (g₂ u.1) (F₂ u.1) (γ₂ u.1) ρ₂ R₂ K₂ T₂ ∧
        g₁ 0 (d4b1PointEquiv u.2) = FixedTangent.metric ∧ g₂ 0 (d4b1PointEquiv u.2) = FixedTangent.metric ∧
        (∀ a b, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => g₁ q.1 (d4b1PointEquiv q.2) a b) u ∧
          AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => g₂ q.1 (d4b1PointEquiv q.2) a b) u ∧
          AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => F₁ q.1 (d4b1PointEquiv q.2) a b) u ∧
          AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => F₂ q.1 (d4b1PointEquiv q.2) a b) u) ∧
        (g₁ u.1 (d4b1PointEquiv u.2)).det ≠ 0 ∧ (g₂ u.1 (d4b1PointEquiv u.2)).det ≠ 0 ∧
        (F₁ u.1 (d4b1PointEquiv u.2)).det ≠ 0 ∧ (F₂ u.1 (d4b1PointEquiv u.2)).det ≠ 0) ∧
      (∀ a b : Index, D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ) N D
        (fun u => g₁ u.1 (d4b1PointEquiv u.2) a b) (fun u => g₂ u.1 (d4b1PointEquiv u.2) a b)) ∧
      (∀ b c m : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d4b1PointEquiv u.2) b c m) (ball 0 ρ ×ˢ ball 0 ρ) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d4b1PointEquiv u.2) b c m) (ball 0 ρ ×ˢ ball 0 ρ) ∧
        D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ) N (D - 1)
          (fun u => connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d4b1PointEquiv u.2) b c m)
          (fun u => connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d4b1PointEquiv u.2) b c m)) := by
  have hF1_an := hFrameJoint g₁ F₁ γ₁ hHF₁ (fun a b => (hgAn a b).1)
  have hF2_an := hFrameJoint g₂ F₂ γ₂ hHF₂ (fun a b => (hgAn a b).2)
  have hHF1_0 := hHF₁.self_of_nhds
  have hHF2_0 := hHF₂.self_of_nhds
  have hη_det : FixedTangent.metric.det ≠ 0 :=
    isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)
  have hmap : AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => (q.1, d4b1PointEquiv q.2)) (0, 0) :=
    analyticAt_fst.prod (d4b1_an_comp_of analyticAt_snd (d4b1PointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (0 : Fin 4 → ℂ)))
  have hg1_0 : ∀ a b, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => g₁ q.1 (d4b1PointEquiv q.2) a b) (0, 0) :=
    fun a b => d4b1_an_comp_of hmap (by simpa using (hgAn a b).1)
  have hg2_0 : ∀ a b, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => g₂ q.1 (d4b1PointEquiv q.2) a b) (0, 0) :=
    fun a b => d4b1_an_comp_of hmap (by simpa using (hgAn a b).2)
  have hF1_0 : ∀ a b, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => F₁ q.1 (d4b1PointEquiv q.2) a b) (0, 0) :=
    fun a b => d4b1_an_comp_of hmap (by simpa using hF1_an a b)
  have hF2_0 : ∀ a b, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => F₂ q.1 (d4b1PointEquiv q.2) a b) (0, 0) :=
    fun a b => d4b1_an_comp_of hmap (by simpa using hF2_an a b)
  have hall : ∀ᶠ q : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
      IsHitFlowData (g₁ q.1) (F₁ q.1) (γ₁ q.1) ρ₁ R₁ K₁ T₁ ∧
      IsHitFlowData (g₂ q.1) (F₂ q.1) (γ₂ q.1) ρ₂ R₂ K₂ T₂ ∧
      g₁ 0 (d4b1PointEquiv q.2) = FixedTangent.metric ∧ g₂ 0 (d4b1PointEquiv q.2) = FixedTangent.metric ∧
      (∀ a b, AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => g₁ u.1 (d4b1PointEquiv u.2) a b) q ∧
        AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => g₂ u.1 (d4b1PointEquiv u.2) a b) q ∧
        AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => F₁ u.1 (d4b1PointEquiv u.2) a b) q ∧
        AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => F₂ u.1 (d4b1PointEquiv u.2) a b) q) ∧
      (g₁ q.1 (d4b1PointEquiv q.2)).det ≠ 0 ∧ (g₂ q.1 (d4b1PointEquiv q.2)).det ≠ 0 ∧
      (F₁ q.1 (d4b1PointEquiv q.2)).det ≠ 0 ∧ (F₂ q.1 (d4b1PointEquiv q.2)).det ≠ 0 := by
    have hm := Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
      (hg1_0 a b).eventually_analyticAt.and ((hg2_0 a b).eventually_analyticAt.and
        ((hF1_0 a b).eventually_analyticAt.and (hF2_0 a b).eventually_analyticAt))
    have hd1 := (d4b1_an_matrix_det hg1_0).continuousAt.eventually_ne (by dsimp only; rw [map_zero, hgFlat.self_of_nhds.1]; exact hη_det)
    have hd2 := (d4b1_an_matrix_det hg2_0).continuousAt.eventually_ne (by dsimp only; rw [map_zero, hgFlat.self_of_nhds.2]; exact hη_det)
    have hfd1 := (d4b1_an_matrix_det hF1_0).continuousAt.eventually_ne (by dsimp only; rw [map_zero, hHF1_0.2.2.2.2.2.1.1, Matrix.det_one]; exact one_ne_zero)
    have hfd2 := (d4b1_an_matrix_det hF2_0).continuousAt.eventually_ne (by dsimp only; rw [map_zero, hHF2_0.2.2.2.2.2.1.1, Matrix.det_one]; exact one_ne_zero)
    have hfl := ((d4b1PointEquiv.continuous.comp continuous_snd).continuousAt (x := ((0 : ℂ), (0 : Fin 4 → ℂ)))).eventually
      (show ∀ᶠ y in 𝓝 (d4b1PointEquiv 0), g₁ 0 y = FixedTangent.metric ∧ g₂ 0 y = FixedTangent.metric by rw [map_zero]; exact hgFlat)
    filter_upwards [continuous_fst.continuousAt.eventually hHF₁, continuous_fst.continuousAt.eventually hHF₂, hfl, hm, hd1, hd2, hfd1, hfd2]
      with q h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3.1, h3.2, h4, h5, h6, h7, h8⟩
  obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff_ball.mp hall
  let ρ := min η (min R₁ R₂)
  have hρ : 0 < ρ := lt_min hη (lt_min hHF1_0.1 hHF2_0.1)
  have hsub : ∀ u ∈ ball (0 : ℂ) ρ ×ˢ ball (0 : Fin 4 → ℂ) ρ, u ∈ ball ((0 : ℂ), (0 : Fin 4 → ℂ)) η := fun u hu => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_left _ _),
      lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (min_le_left _ _)⟩
  have hgJ : ∀ a b : Index, D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ) N D
      (fun u => g₁ u.1 (d4b1PointEquiv u.2) a b) (fun u => g₂ u.1 (d4b1PointEquiv u.2) a b) := fun a b =>
    d4b1_ideal_of_spatial_fin4 hCalc hTrunc hρ hρ
      (f₁ := fun u => g₁ u.1 u.2 a b) (f₂ := fun u => g₂ u.1 u.2 a b)
      (fun u hu => ((hηb u (hsub u hu)).2.2.2.2.1 a b).1)
      (fun u hu => ((hηb u (hsub u hu)).2.2.2.2.1 a b).2.1) (hgJet a b)
  have hConn := d4b1_inv_and_conn hCalc hEng hId hρ hρ hD g₁ g₂
    (fun a b u hu => ((hηb u (hsub u hu)).2.2.2.2.1 a b).1)
    (fun a b u hu => ((hηb u (hsub u hu)).2.2.2.2.1 a b).2.1)
    (fun u hu => (hηb u (hsub u hu)).2.2.2.2.2.1)
    (fun u hu => (hηb u (hsub u hu)).2.2.2.2.2.2.1)
    (fun y hy => by
      have h := hηb (0, y) (hsub (0, y) ⟨Metric.mem_ball_self hρ, hy⟩)
      rw [h.2.2.1, h.2.2.2.1])
    hgJ
  exact ⟨ρ, hρ, min_le_right _ _, fun u hu => hηb u (hsub u hu), hgJ, hConn⟩

private theorem d4b1_step1_frame
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus) (hTrunc : T_6_jet_coeff_trunc_formula)
    (hFrameJoint : T_4_2_actual_radial_frame_joint_of_metric_at_mark)
    {N D : ℕ} (hD : 1 ≤ D)
    (g₁ g₂ : ℂ → MetricField) (F₁ F₂ : ℂ → Point → Matrix Index Index ℂ)
    (γ₁ γ₂ : ℂ → Point → Point → ℂ → Point) {ρ₁ R₁ K₁ T₁ ρ₂ R₂ K₂ T₂ : ℝ}
    (hHF₁ : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g₁ ε) (F₁ ε) (γ₁ ε) ρ₁ R₁ K₁ T₁)
    (hHF₂ : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g₂ ε) (F₂ ε) (γ₂ ε) ρ₂ R₂ K₂ T₂)
    (hgAn : ∀ a b : Index, AnalyticAt ℂ (fun u : ℂ × Point => g₁ u.1 u.2 a b) (0, 0) ∧
      AnalyticAt ℂ (fun u : ℂ × Point => g₂ u.1 u.2 a b) (0, 0))
    (hgFlat : ∀ᶠ x in 𝓝 (0 : Point), g₁ 0 x = FixedTangent.metric ∧ g₂ 0 x = FixedTangent.metric)
    (hgJet : ∀ a b : Index, SpatialJetEqAtMarkV2 N D
      (fun x => jetTrunc N (fun ε => g₁ ε x a b))
      (fun x => jetTrunc N (fun ε => g₂ ε x a b))) :
    ∃ rε ρ : ℝ, 0 < rε ∧ 0 < ρ ∧ ρ ≤ min R₁ R₂ ∧
      (∀ u ∈ ball (0 : ℂ) rε ×ˢ ball (0 : Fin 4 → ℂ) ρ,
        (g₁ u.1 (d4b1PointEquiv u.2)).det ≠ 0 ∧ (g₂ u.1 (d4b1PointEquiv u.2)).det ≠ 0 ∧
        (F₁ u.1 (d4b1PointEquiv u.2)).det ≠ 0 ∧ (F₂ u.1 (d4b1PointEquiv u.2)).det ≠ 0) ∧
      (∀ y ∈ ball (0 : Fin 4 → ℂ) ρ,
        g₁ 0 (d4b1PointEquiv y) = FixedTangent.metric ∧ g₂ 0 (d4b1PointEquiv y) = FixedTangent.metric ∧
        F₁ 0 (d4b1PointEquiv y) = 1 ∧ F₂ 0 (d4b1PointEquiv y) = 1) ∧
      (∀ a b : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => g₁ u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 ρ) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => g₂ u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 ρ) ∧
        D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ) N D
          (fun u => g₁ u.1 (d4b1PointEquiv u.2) a b) (fun u => g₂ u.1 (d4b1PointEquiv u.2) a b)) ∧
      (∀ b c m : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d4b1PointEquiv u.2) b c m) (ball 0 rε ×ˢ ball 0 ρ) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d4b1PointEquiv u.2) b c m) (ball 0 rε ×ˢ ball 0 ρ) ∧
        D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ) N (D - 1)
          (fun u => connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d4b1PointEquiv u.2) b c m)
          (fun u => connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d4b1PointEquiv u.2) b c m)) ∧
      (∀ a b : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => F₁ u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 ρ) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => F₂ u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 ρ) ∧
        D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ) N D
          (fun u => F₁ u.1 (d4b1PointEquiv u.2) a b) (fun u => F₂ u.1 (d4b1PointEquiv u.2) a b)) := by
  obtain ⟨ρ, hρ, hρ_le, hBox, hgJ, hConn⟩ :=
    d4b1_step1a_box_and_conn hCalc hEng hId hTrunc hFrameJoint hD g₁ g₂ F₁ F₂ γ₁ γ₂ hHF₁ hHF₂ hgAn hgFlat hgJet
  have hHF1_0 := hHF₁.self_of_nhds
  have hHF2_0 := hHF₂.self_of_nhds
  -- Apply Engine Clause 7 (`hEng.2.2.2.2.2.2`) to reindexed frames `E_k` and connections `Γ_k`!
  let Γ₁ : ℂ × (Fin 4 → ℂ) → Fin 4 → Fin 4 → Fin 4 → ℂ := fun q a b m =>
    connection (g₁ q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ q.1))
      (d4b1PointEquiv q.2) (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) (finProdFinEquiv.symm m)
  let Γ₂ : ℂ × (Fin 4 → ℂ) → Fin 4 → Fin 4 → Fin 4 → ℂ := fun q a b m =>
    connection (g₂ q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ q.1))
      (d4b1PointEquiv q.2) (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) (finProdFinEquiv.symm m)
  let E₁ : ℂ × (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun q m k =>
    F₁ q.1 (d4b1PointEquiv q.2) (finProdFinEquiv.symm m) (finProdFinEquiv.symm k)
  let E₂ : ℂ × (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun q m k =>
    F₂ q.1 (d4b1PointEquiv q.2) (finProdFinEquiv.symm m) (finProdFinEquiv.symm k)
  have hEuler : ∀ ε ∈ ball (0 : ℂ) ρ, ∀ x ∈ ball (0 : Fin 4 → ℂ) ρ, ∀ m k : Fin 4,
      fderiv ℂ (fun y => E₁ (ε, y) m k) x x + ∑ a : Fin 4, ∑ b : Fin 4, Γ₁ (ε, x) a b m * x a * E₁ (ε, x) b k = 0 ∧
      fderiv ℂ (fun y => E₂ (ε, y) m k) x x + ∑ a : Fin 4, ∑ b : Fin 4, Γ₂ (ε, x) a b m * x a * E₂ (ε, x) b k = 0 := by
    intro ε hε x hx m k
    have hHF := hBox (ε, x) ⟨hε, hx⟩
    have hxR1 : d4b1PointEquiv x ∈ ball (0 : Point) R₁ := by
      rw [Metric.mem_ball, dist_zero_right, d4b1PointEquiv.norm_map]
      exact lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hx) (le_trans hρ_le (min_le_left _ _))
    have hxR2 : d4b1PointEquiv x ∈ ball (0 : Point) R₂ := by
      rw [Metric.mem_ball, dist_zero_right, d4b1PointEquiv.norm_map]
      exact lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hx) (le_trans hρ_le (min_le_right _ _))
    have hrad1 := (hHF.1.2.2.2.2.2.1.2 (d4b1PointEquiv x) hxR1)
    have hrad2 := (hHF.2.1.2.2.2.2.2.1.2 (d4b1PointEquiv x) hxR2)
    have hfd1 : fderiv ℂ (fun y => E₁ (ε, y) m k) x x =
        fderiv ℂ (fun y => F₁ ε y (finProdFinEquiv.symm m) (finProdFinEquiv.symm k)) (d4b1PointEquiv x) (d4b1PointEquiv x) := by
      have h1 := (hrad1.1 (finProdFinEquiv.symm m) (finProdFinEquiv.symm k)).differentiableAt.hasFDerivAt.comp x
        (d4b1PointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := x))
      exact congrArg (fun L => L x) h1.fderiv
    have hfd2 : fderiv ℂ (fun y => E₂ (ε, y) m k) x x =
        fderiv ℂ (fun y => F₂ ε y (finProdFinEquiv.symm m) (finProdFinEquiv.symm k)) (d4b1PointEquiv x) (d4b1PointEquiv x) := by
      have h2 := (hrad2.1 (finProdFinEquiv.symm m) (finProdFinEquiv.symm k)).differentiableAt.hasFDerivAt.comp x
        (d4b1PointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := x))
      exact congrArg (fun L => L x) h2.fderiv
    have hsum1 : ∑ a : Fin 4, ∑ b : Fin 4, Γ₁ (ε, x) a b m * x a * E₁ (ε, x) b k =
        ∑ a : Index, ∑ b : Index, connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε))
          (d4b1PointEquiv x) a b (finProdFinEquiv.symm m) * d4b1PointEquiv x a * F₁ ε (d4b1PointEquiv x) b (finProdFinEquiv.symm k) := by
      refine Fintype.sum_equiv finProdFinEquiv.symm (fun a : Fin 4 => ∑ b : Fin 4, Γ₁ (ε, x) a b m * x a * E₁ (ε, x) b k)
        (fun a : Index => ∑ b : Index, connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d4b1PointEquiv x) a b (finProdFinEquiv.symm m) * d4b1PointEquiv x a * F₁ ε (d4b1PointEquiv x) b (finProdFinEquiv.symm k)) fun a => ?_
      refine Fintype.sum_equiv finProdFinEquiv.symm (fun b : Fin 4 => Γ₁ (ε, x) a b m * x a * E₁ (ε, x) b k)
        (fun b : Index => connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d4b1PointEquiv x) (finProdFinEquiv.symm a) b (finProdFinEquiv.symm m) * d4b1PointEquiv x (finProdFinEquiv.symm a) * F₁ ε (d4b1PointEquiv x) b (finProdFinEquiv.symm k)) fun b => ?_
      simp [Γ₁, E₁, d4b1_pointEquiv_apply]
    have hsum2 : ∑ a : Fin 4, ∑ b : Fin 4, Γ₂ (ε, x) a b m * x a * E₂ (ε, x) b k =
        ∑ a : Index, ∑ b : Index, connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε))
          (d4b1PointEquiv x) a b (finProdFinEquiv.symm m) * d4b1PointEquiv x a * F₂ ε (d4b1PointEquiv x) b (finProdFinEquiv.symm k) := by
      refine Fintype.sum_equiv finProdFinEquiv.symm (fun a : Fin 4 => ∑ b : Fin 4, Γ₂ (ε, x) a b m * x a * E₂ (ε, x) b k)
        (fun a : Index => ∑ b : Index, connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d4b1PointEquiv x) a b (finProdFinEquiv.symm m) * d4b1PointEquiv x a * F₂ ε (d4b1PointEquiv x) b (finProdFinEquiv.symm k)) fun a => ?_
      refine Fintype.sum_equiv finProdFinEquiv.symm (fun b : Fin 4 => Γ₂ (ε, x) a b m * x a * E₂ (ε, x) b k)
        (fun b : Index => connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d4b1PointEquiv x) (finProdFinEquiv.symm a) b (finProdFinEquiv.symm m) * d4b1PointEquiv x (finProdFinEquiv.symm a) * F₂ ε (d4b1PointEquiv x) b (finProdFinEquiv.symm k)) fun b => ?_
      simp [Γ₂, E₂, d4b1_pointEquiv_apply]
    rw [hfd1, hsum1, hfd2, hsum2]
    exact ⟨hrad1.2.2 (finProdFinEquiv.symm m) (finProdFinEquiv.symm k),
      hrad2.2.2 (finProdFinEquiv.symm m) (finProdFinEquiv.symm k)⟩
  have hE_jet := hEng.2.2.2.2.2.2 ρ ρ N (D - 1) Γ₁ Γ₂ E₁ E₂ hρ hρ
    (fun a b m => (hConn _ _ _).1) (fun a b m => (hConn _ _ _).2.1) (fun a b m => (hConn _ _ _).2.2)
    (fun m k u hu => ((hBox u hu).2.2.2.2.1 _ _).2.2.1)
    (fun m k u hu => ((hBox u hu).2.2.2.2.1 _ _).2.2.2)
    (fun ε hε => by
      have h := hBox (ε, 0) ⟨hε, Metric.mem_ball_self hρ⟩
      constructor <;> (ext m k; simp only [E₁, E₂, map_zero, h.1.2.2.2.2.2.1.1, h.2.1.2.2.2.2.2.1.1, Matrix.one_apply, Equiv.symm_apply_eq, Equiv.apply_symm_apply]))
    hEuler
  have hF_flat : ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ),
      (∀ y ∈ ball (0 : Fin 4 → ℂ) ρ, g (d4b1PointEquiv y) = FixedTangent.metric) →
      IsRadialFrameOn g ρ F →
      ∀ y ∈ ball (0 : Fin 4 → ℂ) ρ, F (d4b1PointEquiv y) = 1 :=
    fun _ _ hgf hRad => d4b1_flat_radial_frame_eq_one hgf hRad
  have hRad1_0 : IsRadialFrameOn (g₁ 0) ρ (F₁ 0) :=
    ⟨hHF1_0.2.2.2.2.2.1.1, fun x hx => hHF1_0.2.2.2.2.2.1.2 x
      (Metric.ball_subset_ball (le_trans hρ_le (min_le_left _ _)) hx)⟩
  have hRad2_0 : IsRadialFrameOn (g₂ 0) ρ (F₂ 0) :=
    ⟨hHF2_0.2.2.2.2.2.1.1, fun x hx => hHF2_0.2.2.2.2.2.1.2 x
      (Metric.ball_subset_ball (le_trans hρ_le (min_le_right _ _)) hx)⟩
  refine ⟨ρ, ρ, hρ, hρ, hρ_le,
    fun u hu => ⟨(hBox u hu).2.2.2.2.2.1, (hBox u hu).2.2.2.2.2.2.1,
      (hBox u hu).2.2.2.2.2.2.2.1, (hBox u hu).2.2.2.2.2.2.2.2⟩,
    fun y hy => ⟨(hBox (0, y) ⟨Metric.mem_ball_self hρ, hy⟩).2.2.1,
      (hBox (0, y) ⟨Metric.mem_ball_self hρ, hy⟩).2.2.2.1,
      hF_flat (g₁ 0) (F₁ 0) (fun z hz => (hBox (0, z) ⟨Metric.mem_ball_self hρ, hz⟩).2.2.1) hRad1_0 y hy,
      hF_flat (g₂ 0) (F₂ 0) (fun z hz => (hBox (0, z) ⟨Metric.mem_ball_self hρ, hz⟩).2.2.2.1) hRad2_0 y hy⟩,
    fun a b => ⟨fun u hu => ((hBox u hu).2.2.2.2.1 a b).1,
      fun u hu => ((hBox u hu).2.2.2.2.1 a b).2.1, hgJ a b⟩,
    hConn,
    fun a b => ⟨fun u hu => ((hBox u hu).2.2.2.2.1 a b).2.2.1,
      fun u hu => ((hBox u hu).2.2.2.2.1 a b).2.2.2,
      by
        have h := hE_jet (finProdFinEquiv a) (finProdFinEquiv b)
        rw [Nat.sub_add_cancel hD] at h
        simpa only [E₁, E₂, Equiv.symm_apply_apply] using h⟩⟩

/-! ## Section 2: Geodesic Flow (`A.geodesic`) via Engine Clause 5 -/

private theorem d4b1_step2_geodesic
    (hEng : T_5_9_jet_ode_implicit_prefix_v1) (hId : T_5_ideal_calculus)
    (hGeoJoint : T_4_2_actual_geodesic_joint_on_small_box)
    {N D_conn : ℕ} (hD : N * (N + 1) ≤ D_conn)
    (g₁ g₂ : ℂ → MetricField) (F₁ F₂ : ℂ → Point → Matrix Index Index ℂ)
    (γ₁ γ₂ : ℂ → Point → Point → ℂ → Point) {ρ₁ R₁ K₁ T₁ ρ₂ R₂ K₂ T₂ : ℝ}
    (hHF₁ : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g₁ ε) (F₁ ε) (γ₁ ε) ρ₁ R₁ K₁ T₁)
    (hHF₂ : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g₂ ε) (F₂ ε) (γ₂ ε) ρ₂ R₂ K₂ T₂)
    (hgAn : ∀ a b : Index, AnalyticAt ℂ (fun u : ℂ × Point => g₁ u.1 u.2 a b) (0, 0) ∧
      AnalyticAt ℂ (fun u : ℂ × Point => g₂ u.1 u.2 a b) (0, 0))
    {rε_c ρ_c : ℝ} (hrε_c : 0 < rε_c) (hρ_c : 0 < ρ_c)
    (hgFlat : ∀ y ∈ ball (0 : Fin 4 → ℂ) ρ_c,
      g₁ 0 (d4b1PointEquiv y) = FixedTangent.metric ∧ g₂ 0 (d4b1PointEquiv y) = FixedTangent.metric)
    (hConn : ∀ b c m : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d4b1PointEquiv u.2) b c m) (ball 0 rε_c ×ˢ ball 0 ρ_c) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d4b1PointEquiv u.2) b c m) (ball 0 rε_c ×ˢ ball 0 ρ_c) ∧
      D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ_c) N D_conn
        (fun u => connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d4b1PointEquiv u.2) b c m)
        (fun u => connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d4b1PointEquiv u.2) b c m)) :
    let K₀ := min K₁ K₂
    ∃ rε_g b_g t_g : ℝ, 0 < rε_g ∧ 0 < b_g ∧ 0 < t_g ∧ rε_g ≤ rε_c ∧ b_g ≤ min R₁ R₂ ∧ t_g ≤ min T₁ T₂ ∧
      let U9 : Set (Fin 9 → ℂ) :=
        {w | (∀ a : Fin 4, ‖w (Fin.castAdd 5 a)‖ < b_g) ∧
             (∀ a : Fin 4, ‖w (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀) ∧ ‖w 8‖ < t_g}
      let S9 : Finset (Fin 9) := {0, 1, 2, 3, 8}
      (∀ w ∈ U9,
        γ₁ 0 (d4b1PointEquiv fun a => w (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => w (Fin.castSucc (Fin.natAdd 4 a))) (w 8) =
          d4b1PointEquiv (fun a => w (Fin.castAdd 5 a)) + w 8 • d4b1PointEquiv (fun a => w (Fin.castSucc (Fin.natAdd 4 a))) ∧
        γ₂ 0 (d4b1PointEquiv fun a => w (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => w (Fin.castSucc (Fin.natAdd 4 a))) (w 8) =
          d4b1PointEquiv (fun a => w (Fin.castAdd 5 a)) + w 8 • d4b1PointEquiv (fun a => w (Fin.castSucc (Fin.natAdd 4 a))) ∧
        deriv (γ₁ 0 (d4b1PointEquiv fun a => w (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => w (Fin.castSucc (Fin.natAdd 4 a)))) (w 8) =
          d4b1PointEquiv (fun a => w (Fin.castSucc (Fin.natAdd 4 a))) ∧
        deriv (γ₂ 0 (d4b1PointEquiv fun a => w (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => w (Fin.castSucc (Fin.natAdd 4 a)))) (w 8) =
          d4b1PointEquiv (fun a => w (Fin.castSucc (Fin.natAdd 4 a)))) ∧
      (∀ idx : Index,
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) =>
          γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx)
          (ball 0 rε_g ×ˢ U9) ∧
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) =>
          γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx)
          (ball 0 rε_g ×ˢ U9) ∧
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) =>
          deriv (γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx)
          (ball 0 rε_g ×ˢ U9) ∧
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) =>
          deriv (γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx)
          (ball 0 rε_g ×ˢ U9) ∧
        D4b1JetEq S9 U9 N (D_conn - N * (N + 1))
          (fun q => γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx)
          (fun q => γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx) ∧
        D4b1JetEq S9 U9 N (D_conn - N * (N + 1))
          (fun q => deriv (γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx)
          (fun q => deriv (γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx)) := by
  intro K₀
  obtain ⟨a₁, b₁, t₁, ha₁, hb₁, ht₁, hb₁R, ht₁T, hGAn₁⟩ := hGeoJoint g₁ F₁ γ₁ hHF₁ (fun a b => (hgAn a b).1)
  obtain ⟨a₂, b₂, t₂, ha₂, hb₂, ht₂, hb₂R, ht₂T, hGAn₂⟩ := hGeoJoint g₂ F₂ γ₂ hHF₂ (fun a b => (hgAn a b).2)
  obtain ⟨rε_h, hrε_h, hHFb⟩ := Metric.eventually_nhds_iff_ball.mp (hHF₁.and hHF₂)
  have hK₀_pos : 0 < K₀ := lt_min hHF₁.self_of_nhds.2.2.2.1 hHF₂.self_of_nhds.2.2.2.1
  let rε_g := min rε_c (min rε_h (min a₁ a₂))
  let b_g := min (ρ_c / 2) (min b₁ b₂)
  let t_g := min (ρ_c / (2 * (K₀ + 1))) (min t₁ t₂)
  have hrε_g : 0 < rε_g := lt_min hrε_c (lt_min hrε_h (lt_min ha₁ ha₂))
  have hb_g : 0 < b_g := lt_min (half_pos hρ_c) (lt_min hb₁ hb₂)
  have ht_g : 0 < t_g := lt_min (div_pos hρ_c (by linarith)) (lt_min ht₁ ht₂)
  let U8 : Set (Fin 8 → ℂ) :=
    {w | (∀ a : Fin 4, ‖w (Fin.castAdd 4 a)‖ < b_g) ∧ (∀ a : Fin 4, ‖w (Fin.natAdd 4 a)‖ < K₀)}
  have hU8O : IsOpen U8 := by
    have h1 : IsOpen {w : Fin 8 → ℂ | ∀ a : Fin 4, ‖w (Fin.castAdd 4 a)‖ < b_g} := by
      rw [show {w : Fin 8 → ℂ | ∀ a : Fin 4, ‖w (Fin.castAdd 4 a)‖ < b_g} = ⋂ a : Fin 4, {w | ‖w (Fin.castAdd 4 a)‖ < b_g} by ext; simp]
      exact isOpen_iInter_of_finite fun a => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
    have h2 : IsOpen {w : Fin 8 → ℂ | ∀ a : Fin 4, ‖w (Fin.natAdd 4 a)‖ < K₀} := by
      rw [show {w : Fin 8 → ℂ | ∀ a : Fin 4, ‖w (Fin.natAdd 4 a)‖ < K₀} = ⋂ a : Fin 4, {w | ‖w (Fin.natAdd 4 a)‖ < K₀} by ext; simp]
      exact isOpen_iInter_of_finite fun a => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
    exact h1.inter h2
  let S8 : Finset (Fin 8) := {0, 1, 2, 3}
  let U9 : Set (Fin 9 → ℂ) := {w | Fin.init w ∈ U8 ∧ w (Fin.last 8) ∈ ball (0 : ℂ) t_g}
  have hU9O : IsOpen U9 := by
    show IsOpen ((fun w : Fin 9 → ℂ => Fin.init w) ⁻¹' U8 ∩ (fun w : Fin 9 → ℂ => w (Fin.last 8)) ⁻¹' ball (0 : ℂ) t_g)
    exact (hU8O.preimage (continuous_pi fun i => continuous_apply (Fin.castSucc i))).inter
      ((isOpen_ball (x := (0 : ℂ)) (ε := t_g)).preimage (continuous_apply (Fin.last 8)))
  -- Show `U9` is identical to the goal's `U9`
  have hU9_eq : U9 = {w : Fin 9 → ℂ | (∀ a : Fin 4, ‖w (Fin.castAdd 5 a)‖ < b_g) ∧
      (∀ a : Fin 4, ‖w (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀) ∧ ‖w 8‖ < t_g} := by
    have hca : ∀ a : Fin 4, (Fin.castAdd 4 a).castSucc = Fin.castAdd 5 a := fun a => by ext; simp
    ext w; simp [U9, U8, Fin.init, Metric.mem_ball, dist_zero_right, hca, and_assoc]
  -- Define 1st-order ODE state `u_k : ℂ × (Fin 9 → ℂ) → (Fin 8 → ℂ)` = `(γ_k, γ_k')`
  let xOf : (Fin 9 → ℂ) → Point := fun w => d4b1PointEquiv (fun a => w (Fin.castAdd 5 a))
  let kOf : (Fin 9 → ℂ) → Point := fun w => d4b1PointEquiv (fun a => w (Fin.castSucc (Fin.natAdd 4 a)))
  let u₁ : ℂ × (Fin 9 → ℂ) → (Fin 8 → ℂ) := fun q =>
    Fin.append (d4b1PointEquiv.symm (γ₁ q.1 (xOf q.2) (kOf q.2) (q.2 8)))
      (d4b1PointEquiv.symm (deriv (γ₁ q.1 (xOf q.2) (kOf q.2)) (q.2 8)))
  let u₂ : ℂ × (Fin 9 → ℂ) → (Fin 8 → ℂ) := fun q =>
    Fin.append (d4b1PointEquiv.symm (γ₂ q.1 (xOf q.2) (kOf q.2) (q.2 8)))
      (d4b1PointEquiv.symm (deriv (γ₂ q.1 (xOf q.2) (kOf q.2)) (q.2 8)))
  -- Uniform bound `‖γ_k(ε, x, k, t)‖ < ρ_c` on `ball 0 rε_g ×ˢ U9` using `‖γ'(s) - k‖ ≤ 1/100`!
  have hγ_in_ρ : ∀ q ∈ ball (0 : ℂ) rε_g ×ˢ U9,
      ‖γ₁ q.1 (xOf q.2) (kOf q.2) (q.2 8)‖ < ρ_c ∧ ‖γ₂ q.1 (xOf q.2) (kOf q.2) (q.2 8)‖ < ρ_c := by
    intro q hq
    have hHF := hHFb q.1 (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hq.1)
    have hU9m : (∀ a : Fin 4, ‖q.2 (Fin.castAdd 5 a)‖ < b_g) ∧
        (∀ a : Fin 4, ‖q.2 (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀) ∧ ‖q.2 8‖ < t_g := by
      rw [hU9_eq] at hq; exact hq.2
    have hx_lt : ‖xOf q.2‖ < b_g := by
      dsimp only [xOf]; rw [d4b1PointEquiv.norm_map, pi_norm_lt_iff hb_g]; exact hU9m.1
    have hk_lt : ‖kOf q.2‖ < K₀ := by
      dsimp only [kOf]; rw [d4b1PointEquiv.norm_map, pi_norm_lt_iff hK₀_pos]; exact hU9m.2.1
    have ht_lt : ‖q.2 8‖ < t_g := hU9m.2.2
    have hbound : ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
        {ρ R K T : ℝ}, IsHitFlowData g F γ ρ R K T → b_g ≤ R → K₀ ≤ K → t_g ≤ T →
        ‖γ (xOf q.2) (kOf q.2) (q.2 8)‖ < ρ_c := by
      intro g F γ ρ R K T hD_hf hbR hKK htT
      have hmvt : ‖γ (xOf q.2) (kOf q.2) (q.2 8) - xOf q.2‖ ≤ (K₀ + 1) * ‖q.2 8‖ := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg _))]
        intro idx
        let φ : ℝ → ℂ := fun s => γ (xOf q.2) (kOf q.2) ((s : ℂ) * q.2 8) idx
        have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            HasDerivAt φ (deriv (γ (xOf q.2) (kOf q.2)) ((s : ℂ) * q.2 8) idx * q.2 8) s := fun s hs => by
          have hst : ‖(s : ℂ) * q.2 8‖ < T := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
            calc s * ‖q.2 8‖ ≤ 1 * ‖q.2 8‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
              _ < t_g := by linarith
              _ ≤ T := htT
          have hdiff : DifferentiableAt ℂ (γ (xOf q.2) (kOf q.2)) ((s : ℂ) * q.2 8) := by
            have hfd := hD_hf.2.2.2.2.2.2.1.1
            have hmem : (xOf q.2, kOf q.2, (s : ℂ) * q.2 8) ∈ flowDom R K T :=
              ⟨lt_of_lt_of_le hx_lt hbR, lt_of_lt_of_le hk_lt hKK, hst⟩
            have hopen : IsOpen (flowDom R K T) :=
              (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
                ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
                  (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
            have hda := hfd.differentiableAt (hopen.mem_nhds hmem)
            exact DifferentiableAt.comp (g := fun p : Point × Point × ℂ => γ p.1 p.2.1 p.2.2)
              (f := fun t : ℂ => (xOf q.2, kOf q.2, t)) ((s : ℂ) * q.2 8) hda
              ((differentiableAt_const (c := xOf q.2)).prodMk ((differentiableAt_const (c := kOf q.2)).prodMk differentiableAt_id))
          have hd_c : HasDerivAt (fun t : ℂ => γ (xOf q.2) (kOf q.2) t idx) (deriv (γ (xOf q.2) (kOf q.2)) ((s : ℂ) * q.2 8) idx) ((s : ℂ) * q.2 8) :=
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) idx).hasFDerivAt.comp_hasDerivAt _ hdiff.hasDerivAt
          have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * q.2 8) (q.2 8) s := by
            have := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (q.2 8); simpa using this
          have hcomp := (hd_c.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hlin
          have hval : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
              (deriv (γ (xOf q.2) (kOf q.2)) ((s : ℂ) * q.2 8) idx)).restrictScalars ℝ) (q.2 8) =
              deriv (γ (xOf q.2) (kOf q.2)) ((s : ℂ) * q.2 8) idx * q.2 8 := by
            change (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) _) (q.2 8) = _
            simp [mul_comm]
          exact hval ▸ hcomp
        have hnorm_d : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            ‖deriv (γ (xOf q.2) (kOf q.2)) ((s : ℂ) * q.2 8) idx * q.2 8‖ ≤ (K₀ + 1) * ‖q.2 8‖ := fun s hs => by
          have hst : ‖(s : ℂ) * q.2 8‖ < T := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
            calc s * ‖q.2 8‖ ≤ 1 * ‖q.2 8‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
              _ < t_g := by linarith
              _ ≤ T := htT
          have h100 := (hD_hf.2.2.2.2.2.2.2.2.2.2.2.1 (xOf q.2) (kOf q.2) ((s : ℂ) * q.2 8)
            (lt_of_lt_of_le hx_lt hbR) (lt_of_lt_of_le hk_lt hKK) hst).1
          have hd_le : ‖deriv (γ (xOf q.2) (kOf q.2)) ((s : ℂ) * q.2 8) idx‖ ≤ K₀ + 1 := by
            calc ‖deriv (γ (xOf q.2) (kOf q.2)) ((s : ℂ) * q.2 8) idx‖
                ≤ ‖deriv (γ (xOf q.2) (kOf q.2)) ((s : ℂ) * q.2 8)‖ := norm_le_pi_norm _ idx
              _ ≤ ‖deriv (γ (xOf q.2) (kOf q.2)) ((s : ℂ) * q.2 8) - kOf q.2‖ + ‖kOf q.2‖ := norm_le_norm_sub_add _ _
              _ ≤ 1 / 100 + K₀ := by linarith
              _ ≤ K₀ + 1 := by linarith
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right hd_le (norm_nonneg _)
        have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (s := Set.Icc (0 : ℝ) 1)
          (f' := fun s => deriv (γ (xOf q.2) (kOf q.2)) ((s : ℂ) * q.2 8) idx * q.2 8)
          (C := (K₀ + 1) * ‖q.2 8‖) (fun s hs => (hderiv s hs).hasDerivWithinAt) hnorm_d (convex_Icc 0 1)
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        have hφ0 : φ 0 = xOf q.2 idx := by
          simpa [φ] using congrFun (hD_hf.2.2.2.2.2.2.1.2 (xOf q.2) (kOf q.2) (lt_of_lt_of_le hx_lt hbR) (lt_of_lt_of_le hk_lt hKK)).1 idx
        have hφ1 : φ 1 = γ (xOf q.2) (kOf q.2) (q.2 8) idx := by simp [φ]
        rw [hφ1, hφ0, sub_zero, norm_one, mul_one] at h1; exact h1
      have htg_le : t_g ≤ ρ_c / (2 * (K₀ + 1)) := min_le_left _ _
      have hprod_lt : (K₀ + 1) * ‖q.2 8‖ < ρ_c / 2 := by
        have hpos : (0 : ℝ) < K₀ + 1 := by linarith
        calc (K₀ + 1) * ‖q.2 8‖ < (K₀ + 1) * t_g := mul_lt_mul_of_pos_left ht_lt hpos
          _ ≤ (K₀ + 1) * (ρ_c / (2 * (K₀ + 1))) := mul_le_mul_of_nonneg_left htg_le (le_of_lt hpos)
          _ = ρ_c / 2 := by field_simp
      have hbg_le : b_g ≤ ρ_c / 2 := min_le_left _ _
      calc ‖γ (xOf q.2) (kOf q.2) (q.2 8)‖
          ≤ ‖γ (xOf q.2) (kOf q.2) (q.2 8) - xOf q.2‖ + ‖xOf q.2‖ := norm_le_norm_sub_add _ _
        _ < ρ_c / 2 + ρ_c / 2 := by linarith
        _ = ρ_c := add_halves ρ_c
    exact ⟨hbound (g₁ q.1) (F₁ q.1) (γ₁ q.1) hHF.1 (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hb₁R)) (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ht₁T)),
      hbound (g₂ q.1) (F₂ q.1) (γ₂ q.1) hHF.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) hb₂R)) (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ht₂T))⟩
  -- Flat slice `ε = 0`: `γ_k 0 x k t = x + t • k` and `deriv = k` on `U9`!
  have hFlat0 : ∀ w ∈ U9,
      γ₁ 0 (xOf w) (kOf w) (w 8) = xOf w + w 8 • kOf w ∧
      γ₂ 0 (xOf w) (kOf w) (w 8) = xOf w + w 8 • kOf w ∧
      deriv (γ₁ 0 (xOf w) (kOf w)) (w 8) = kOf w ∧
      deriv (γ₂ 0 (xOf w) (kOf w)) (w 8) = kOf w := by
    intro w hw
    have hU9m : (∀ a : Fin 4, ‖w (Fin.castAdd 5 a)‖ < b_g) ∧
        (∀ a : Fin 4, ‖w (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀) ∧ ‖w 8‖ < t_g := by
      rw [hU9_eq] at hw; exact hw
    have hx_lt : ‖xOf w‖ < b_g := by dsimp only [xOf]; rw [d4b1PointEquiv.norm_map, pi_norm_lt_iff hb_g]; exact hU9m.1
    have hk_lt : ‖kOf w‖ < K₀ := by dsimp only [kOf]; rw [d4b1PointEquiv.norm_map, pi_norm_lt_iff hK₀_pos]; exact hU9m.2.1
    have hflat_one : ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
        {ρ R K T : ℝ}, IsHitFlowData g F γ ρ R K T → b_g ≤ R → K₀ ≤ K → t_g ≤ T →
        (∀ y ∈ ball (0 : Fin 4 → ℂ) ρ_c, g (d4b1PointEquiv y) = FixedTangent.metric) →
        (∀ s : ℂ, ‖s‖ < t_g → ‖γ (xOf w) (kOf w) s‖ < ρ_c) →
        γ (xOf w) (kOf w) (w 8) = xOf w + w 8 • kOf w ∧ deriv (γ (xOf w) (kOf w)) (w 8) = kOf w := by
      intro g F γ ρ R K T hD_hf hbR hKK htT hgf hγ_ball
      have hconn0 : ∀ z ∈ ball (0 : Point) ρ_c, ∀ p q m : Index,
          connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) z p q m = 0 := fun z hz p q m => by
        have hcp0 : ∀ r c e : Index, coordPartial r (fun y => g y c e) z = 0 := fun r c e => by
          have hline : (fun t : ℂ => g (shift z r t) c e) =ᶠ[𝓝 (0 : ℂ)] fun _ => FixedTangent.metric c e :=
            Filter.Eventually.mono ((CoordinateFields.continuous_shift z r).continuousAt (x := (0 : ℂ)) |>.preimage_mem_nhds
              ((isOpen_ball (x := (0 : Point)) (ε := ρ_c)).mem_nhds (by rw [CoordinateFields.shift_zero]; exact hz))) fun t ht => by
                have := hgf (d4b1PointEquiv.symm (shift z r t)) (by simpa [Metric.mem_ball, dist_zero_right] using ht)
                simpa using congrFun (congrFun this c) e
          unfold coordPartial; rw [hline.deriv_eq, deriv_const]
        unfold connection CoordinateCurvature.lowerConnection metricFirst; simp [hcp0, Matrix.mulVec, dotProduct]
      have hgeo := hD_hf.2.2.2.2.2.2.1.2 (xOf w) (kOf w) (lt_of_lt_of_le hx_lt hbR) (lt_of_lt_of_le hk_lt hKK)
      have hd2_zero : ∀ s ∈ ball (0 : ℂ) t_g, HasDerivAt (deriv (γ (xOf w) (kOf w))) 0 s := fun s hs => by
        have hsT : ‖s‖ < T := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hs) htT
        have hd := hgeo.2.2 s hsT
        have hca0 : -christoffelAction g (γ (xOf w) (kOf w) s) (deriv (γ (xOf w) (kOf w)) s) (deriv (γ (xOf w) (kOf w)) s) = 0 := by
          ext m; simp [christoffelAction, hconn0 _ (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hγ_ball s (by simpa [Metric.mem_ball, dist_zero_right] using hs)))]
        rwa [hca0] at hd
      have hball_const : ∀ (φ : ℂ → Point), (∀ s ∈ ball (0 : ℂ) t_g, HasDerivAt φ 0 s) →
          ∀ s ∈ ball (0 : ℂ) t_g, φ s = φ 0 := fun φ hφ s hs => by
        have hsn : ‖s‖ < t_g := by simpa [Metric.mem_ball, dist_zero_right] using hs
        ext idx
        have hd_real : ∀ r ∈ Set.Icc (0 : ℝ) 1,
            HasDerivWithinAt (fun u : ℝ => φ ((u : ℂ) * s) idx) 0 (Set.Icc (0 : ℝ) 1) r := fun r hr => by
          have hrs : (r : ℂ) * s ∈ ball (0 : ℂ) t_g := by
            rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
            calc r * ‖s‖ ≤ 1 * ‖s‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
              _ < t_g := by linarith
          have hd_c : HasDerivAt (fun t : ℂ => φ t idx) 0 ((r : ℂ) * s) := by
            rw [hasDerivAt_iff_tendsto_slope_zero]
            have h0 := hasDerivAt_iff_tendsto_slope_zero.mp (hφ _ hrs)
            exact ((continuous_apply idx).continuousAt.tendsto.comp h0).congr fun t => by simp [smul_eq_mul]
          have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * s) s r := by
            have := (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const s; simpa using this
          have hcomp := (hd_c.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r hlin
          have hval : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (0 : ℂ)).restrictScalars ℝ) s = 0 := by
            change (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (0 : ℂ)) s = 0; simp
          exact (hval ▸ hcomp).hasDerivWithinAt
        have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun u : ℝ => φ ((u : ℂ) * s) idx) (s := Set.Icc (0 : ℝ) 1)
          (f' := fun _ => (0 : ℂ)) (C := 0) hd_real (fun _ _ => by simp) (convex_Icc 0 1)
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        simp only [zero_mul, Complex.ofReal_one, one_mul, Complex.ofReal_zero] at hle
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
      have hd1_const : ∀ s ∈ ball (0 : ℂ) t_g, deriv (γ (xOf w) (kOf w)) s = kOf w := fun s hs => by
        rw [hball_const _ hd2_zero s hs, hgeo.2.1]
      have hd_sub0 : ∀ s ∈ ball (0 : ℂ) t_g,
          HasDerivAt (fun t : ℂ => γ (xOf w) (kOf w) t - (xOf w + t • kOf w)) 0 s := fun s hs => by
        have hsT : ‖s‖ < T := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hs) htT
        have hopen : IsOpen (flowDom R K T) :=
          (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
            ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
              (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
        have hdiff : DifferentiableAt ℂ (γ (xOf w) (kOf w)) s :=
          DifferentiableAt.comp (g := fun p : Point × Point × ℂ => γ p.1 p.2.1 p.2.2)
            (f := fun t : ℂ => (xOf w, kOf w, t)) s
            (hD_hf.2.2.2.2.2.2.1.1.differentiableAt (hopen.mem_nhds ⟨lt_of_lt_of_le hx_lt hbR, lt_of_lt_of_le hk_lt hKK, hsT⟩))
            ((differentiableAt_const (c := xOf w)).prodMk ((differentiableAt_const (c := kOf w)).prodMk differentiableAt_id))
        have h1 : HasDerivAt (γ (xOf w) (kOf w)) (kOf w) s := by
          have h := hdiff.hasDerivAt; rw [hd1_const s hs] at h; exact h
        have h2 : HasDerivAt (fun t : ℂ => xOf w + t • kOf w) (kOf w) s := by
          have h := (hasDerivAt_const s (xOf w)).add ((hasDerivAt_id s).smul_const (kOf w))
          rw [zero_add, one_smul] at h; exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        have hsub := h1.sub h2; rw [sub_self] at hsub; exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have hw8_b : w 8 ∈ ball (0 : ℂ) t_g := Metric.mem_ball.mpr (by simpa [dist_zero_right] using hU9m.2.2)
      have h0eq := hball_const _ hd_sub0 (w 8) hw8_b
      simp only [zero_smul, add_zero, hgeo.1, sub_self, sub_eq_zero] at h0eq
      exact ⟨h0eq, hd1_const (w 8) hw8_b⟩
    have hw_sub : ∀ s : ℂ, ‖s‖ < t_g → Function.update w 8 s ∈ U9 := fun s hs => by
      rw [hU9_eq]
      refine ⟨fun a => ?_, fun a => ?_, by simpa using hs⟩
      · have hne : Fin.castAdd 5 a ≠ (8 : Fin 9) := fun h => by have := congrArg Fin.val h; simp at this; omega
        rw [Function.update_of_ne hne]; exact hU9m.1 a
      · have hne : Fin.castSucc (Fin.natAdd 4 a) ≠ (8 : Fin 9) := fun h => by have := congrArg Fin.val h; simp at this; omega
        rw [Function.update_of_ne hne]; exact hU9m.2.1 a
    have h1 := hflat_one (g₁ 0) (F₁ 0) (γ₁ 0) hHF₁.self_of_nhds
      (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hb₁R)) (min_le_left _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ht₁T))
      (fun y hy => (hgFlat y hy).1)
      (fun s hs => by
        have hm := (hγ_in_ρ (0, Function.update w 8 s) ⟨Metric.mem_ball_self hrε_g, hw_sub s hs⟩).1
        have hx_u : xOf (Function.update w 8 s) = xOf w := by
          ext idx; simp only [xOf, d4b1_pointEquiv_apply]
          have hne : Fin.castAdd 5 (finProdFinEquiv idx) ≠ (8 : Fin 9) := fun h => by have := congrArg Fin.val h; simp at this; omega
          rw [Function.update_of_ne hne]
        have hk_u : kOf (Function.update w 8 s) = kOf w := by
          ext idx; simp only [kOf, d4b1_pointEquiv_apply]
          have hne : Fin.castSucc (Fin.natAdd 4 (finProdFinEquiv idx)) ≠ (8 : Fin 9) := fun h => by have := congrArg Fin.val h; simp at this; omega
          rw [Function.update_of_ne hne]
        simpa [hx_u, hk_u] using hm)
    have h2 := hflat_one (g₂ 0) (F₂ 0) (γ₂ 0) hHF₂.self_of_nhds
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) hb₂R)) (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ht₂T))
      (fun y hy => (hgFlat y hy).2)
      (fun s hs => by
        have hm := (hγ_in_ρ (0, Function.update w 8 s) ⟨Metric.mem_ball_self hrε_g, hw_sub s hs⟩).2
        have hx_u : xOf (Function.update w 8 s) = xOf w := by
          ext idx; simp only [xOf, d4b1_pointEquiv_apply]
          have hne : Fin.castAdd 5 (finProdFinEquiv idx) ≠ (8 : Fin 9) := fun h => by have := congrArg Fin.val h; simp at this; omega
          rw [Function.update_of_ne hne]
        have hk_u : kOf (Function.update w 8 s) = kOf w := by
          ext idx; simp only [kOf, d4b1_pointEquiv_apply]
          have hne : Fin.castSucc (Fin.natAdd 4 (finProdFinEquiv idx)) ≠ (8 : Fin 9) := fun h => by have := congrArg Fin.val h; simp at this; omega
          rw [Function.update_of_ne hne]
        simpa [hx_u, hk_u] using hm)
    exact ⟨h1.1, h2.1, h1.2, h2.2⟩
  -- Analyticity of `u₁, u₂` on `ball 0 rε_g ×ˢ U9`
  have hγ_an1 : AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) => γ₁ q.1 (xOf q.2) (kOf q.2) (q.2 8)) (ball 0 rε_g ×ˢ U9) := by
    let map9 : ℂ × (Fin 9 → ℂ) →L[ℂ] ℂ × (Point × Point × ℂ) :=
      (ContinuousLinearMap.fst ℂ _ _).prod
        (((d4b1PointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun a : Fin 4 => (ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd 5 a)).comp (ContinuousLinearMap.snd ℂ _ _))).prod
          ((d4b1PointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun a : Fin 4 => (ContinuousLinearMap.proj (R := ℂ) (Fin.castSucc (Fin.natAdd 4 a))).comp (ContinuousLinearMap.snd ℂ _ _))).prod
          ((ContinuousLinearMap.proj (R := ℂ) (8 : Fin 9)).comp (ContinuousLinearMap.snd ℂ _ _)))))
    intro q hq
    have hU9m : (∀ a : Fin 4, ‖q.2 (Fin.castAdd 5 a)‖ < b_g) ∧ (∀ a : Fin 4, ‖q.2 (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀) ∧ ‖q.2 8‖ < t_g := by
      rw [hU9_eq] at hq; exact hq.2
    have hmem : map9 q ∈ ball (0 : ℂ) a₁ ×ˢ flowDom b₁ K₁ t₁ := by
      refine ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))) hq.1, ?_, ?_, ?_⟩
      · change ‖xOf q.2‖ < b₁; dsimp only [xOf]; rw [d4b1PointEquiv.norm_map, pi_norm_lt_iff (lt_of_lt_of_le hb_g (le_trans (min_le_right _ _) (min_le_left _ _)))]
        intro a; exact lt_of_lt_of_le (hU9m.1 a) (le_trans (min_le_right _ _) (min_le_left _ _))
      · change ‖kOf q.2‖ < K₁; dsimp only [kOf]; rw [d4b1PointEquiv.norm_map, pi_norm_lt_iff (lt_of_lt_of_le hK₀_pos (min_le_left _ _))]
        intro a; exact lt_of_lt_of_le (hU9m.2.1 a) (min_le_left _ _)
      · change ‖q.2 8‖ < t₁; exact lt_of_lt_of_le hU9m.2.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    exact d4b1_an_comp_of (map9.analyticAt q) (hGAn₁ (map9 q) hmem)
  have hγ_an2 : AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) => γ₂ q.1 (xOf q.2) (kOf q.2) (q.2 8)) (ball 0 rε_g ×ˢ U9) := by
    let map9 : ℂ × (Fin 9 → ℂ) →L[ℂ] ℂ × (Point × Point × ℂ) :=
      (ContinuousLinearMap.fst ℂ _ _).prod
        (((d4b1PointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun a : Fin 4 => (ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd 5 a)).comp (ContinuousLinearMap.snd ℂ _ _))).prod
          ((d4b1PointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun a : Fin 4 => (ContinuousLinearMap.proj (R := ℂ) (Fin.castSucc (Fin.natAdd 4 a))).comp (ContinuousLinearMap.snd ℂ _ _))).prod
          ((ContinuousLinearMap.proj (R := ℂ) (8 : Fin 9)).comp (ContinuousLinearMap.snd ℂ _ _)))))
    intro q hq
    have hU9m : (∀ a : Fin 4, ‖q.2 (Fin.castAdd 5 a)‖ < b_g) ∧ (∀ a : Fin 4, ‖q.2 (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀) ∧ ‖q.2 8‖ < t_g := by
      rw [hU9_eq] at hq; exact hq.2
    have hmem : map9 q ∈ ball (0 : ℂ) a₂ ×ˢ flowDom b₂ K₂ t₂ := by
      refine ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) hq.1, ?_, ?_, ?_⟩
      · change ‖xOf q.2‖ < b₂; dsimp only [xOf]; rw [d4b1PointEquiv.norm_map, pi_norm_lt_iff (lt_of_lt_of_le hb_g (le_trans (min_le_right _ _) (min_le_right _ _)))]
        intro a; exact lt_of_lt_of_le (hU9m.1 a) (le_trans (min_le_right _ _) (min_le_right _ _))
      · change ‖kOf q.2‖ < K₂; dsimp only [kOf]; rw [d4b1PointEquiv.norm_map, pi_norm_lt_iff (lt_of_lt_of_le hK₀_pos (min_le_right _ _))]
        intro a; exact lt_of_lt_of_le (hU9m.2.1 a) (min_le_right _ _)
      · change ‖q.2 8‖ < t₂; exact lt_of_lt_of_le hU9m.2.2 (le_trans (min_le_right _ _) (min_le_right _ _))
    exact d4b1_an_comp_of (map9.analyticAt q) (hGAn₂ (map9 q) hmem)
  -- Helper: `k5PD 8` of `γ_k · idx` equals `deriv (γ_k ...) (q.2 8) idx`!
  have hderiv_eq_pd : ∀ (γ : ℂ → Point → Point → ℂ → Point),
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) => γ q.1 (xOf q.2) (kOf q.2) (q.2 8)) (ball 0 rε_g ×ˢ U9) →
      ∀ q ∈ ball (0 : ℂ) rε_g ×ˢ U9, ∀ idx : Index,
        deriv (γ q.1 (xOf q.2) (kOf q.2)) (q.2 8) idx =
          k5PD (8 : Fin 9) (fun w => γ q.1 (xOf w) (kOf w) (w 8) idx) q.2 := by
    intro γ hγ q hq idx
    have hcomp_an : AnalyticAt ℂ (fun w : Fin 9 → ℂ => γ q.1 (xOf w) (kOf w) (w 8) idx) q.2 :=
      d4b1_an_comp_of (d4b1_an_slice_snd (hγ q hq)) (d4b1_an_proj idx _)
    let e8 : Fin 9 → ℂ := Pi.single (8 : Fin 9) (1 : ℂ)
    have hline_eq : (fun t : ℂ => γ q.1 (xOf (q.2 + t • e8)) (kOf (q.2 + t • e8)) ((q.2 + t • e8) 8) idx) =
        (fun t : ℂ => γ q.1 (xOf q.2) (kOf q.2) (q.2 8 + t) idx) := by
      funext t
      have hx : xOf (q.2 + t • e8) = xOf q.2 := by
        ext p; simp only [xOf, d4b1_pointEquiv_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e8]
        have hne : Fin.castAdd 5 (finProdFinEquiv p) ≠ (8 : Fin 9) := fun h => by have := congrArg Fin.val h; simp at this; omega
        rw [Pi.single_eq_of_ne hne, mul_zero, add_zero]
      have hk : kOf (q.2 + t • e8) = kOf q.2 := by
        ext p; simp only [kOf, d4b1_pointEquiv_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e8]
        have hne : Fin.castSucc (Fin.natAdd 4 (finProdFinEquiv p)) ≠ (8 : Fin 9) := fun h => by have := congrArg Fin.val h; simp at this; omega
        rw [Pi.single_eq_of_ne hne, mul_zero, add_zero]
      rw [hx, hk]; simp [e8]
    have hd1 : HasDerivAt (fun t : ℂ => γ q.1 (xOf q.2) (kOf q.2) (q.2 8 + t) idx)
        (k5PD (8 : Fin 9) (fun w => γ q.1 (xOf w) (kOf w) (w 8) idx) q.2) 0 := by
      rw [← hline_eq]
      have hl : HasDerivAt (fun t : ℂ => q.2 + t • e8) e8 0 := by
        have h1 := (hasDerivAt_const (0 : ℂ) q.2).add ((hasDerivAt_id (0 : ℂ)).smul_const e8)
        rw [zero_add, one_smul] at h1; exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have hfd : HasFDerivAt (fun w => γ q.1 (xOf w) (kOf w) (w 8) idx)
          (fderiv ℂ (fun w => γ q.1 (xOf w) (kOf w) (w 8) idx) q.2) (q.2 + (0 : ℂ) • e8) := by
        rw [zero_smul, add_zero]; exact hcomp_an.differentiableAt.hasFDerivAt
      exact (hfd.comp_hasDerivAt 0 hl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hline_an : AnalyticAt ℂ (fun s : ℂ => γ q.1 (xOf q.2) (kOf q.2) s) (q.2 8) := by
      let emb : ℂ → Fin 9 → ℂ := fun s => Function.update q.2 8 s
      have hemb_an : AnalyticAt ℂ emb (q.2 8) := d4b1_an_pi fun j => by
        by_cases hj : j = 8
        · subst hj; simp [emb]; exact analyticAt_id
        · simp [emb, Function.update_of_ne hj]; exact analyticAt_const
      have heq_f : (fun s : ℂ => γ q.1 (xOf q.2) (kOf q.2) s) = fun s => γ q.1 (xOf (emb s)) (kOf (emb s)) (emb s 8) := by
        funext s
        have hx : xOf (emb s) = xOf q.2 := by
          ext p; simp only [xOf, emb, d4b1_pointEquiv_apply]
          have hne : Fin.castAdd 5 (finProdFinEquiv p) ≠ (8 : Fin 9) := fun h => by have := congrArg Fin.val h; simp at this; omega
          rw [Function.update_of_ne hne]
        have hk : kOf (emb s) = kOf q.2 := by
          ext p; simp only [kOf, emb, d4b1_pointEquiv_apply]
          have hne : Fin.castSucc (Fin.natAdd 4 (finProdFinEquiv p)) ≠ (8 : Fin 9) := fun h => by have := congrArg Fin.val h; simp at this; omega
          rw [Function.update_of_ne hne]
        simp [hx, hk, emb]
      rw [heq_f]
      exact d4b1_an_comp_of hemb_an (by simpa [emb] using d4b1_an_slice_snd (hγ q hq))
    have hd2 : HasDerivAt (fun t : ℂ => γ q.1 (xOf q.2) (kOf q.2) (q.2 8 + t) idx)
        (deriv (γ q.1 (xOf q.2) (kOf q.2)) (q.2 8) idx) 0 := by
      have hadd : HasDerivAt (fun t : ℂ => q.2 8 + t) 1 (0 : ℂ) := by
        have h := (hasDerivAt_const (0 : ℂ) (q.2 8)).add (hasDerivAt_id (0 : ℂ)); rw [zero_add] at h; exact h
      have hout : HasDerivAt (fun s : ℂ => γ q.1 (xOf q.2) (kOf q.2) s idx) (deriv (γ q.1 (xOf q.2) (kOf q.2)) (q.2 8) idx) (q.2 8 + (0 : ℂ)) := by
        rw [add_zero]; exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) idx).hasFDerivAt.comp_hasDerivAt (q.2 8) hline_an.differentiableAt.hasDerivAt
      have hc := hout.comp (0 : ℂ) hadd; rw [mul_one] at hc; exact hc
    exact hd2.unique hd1
  have hu_an : ∀ a : Fin 8, AnalyticOnNhd ℂ (fun q => u₁ q a) (ball 0 rε_g ×ˢ U9) ∧
      AnalyticOnNhd ℂ (fun q => u₂ q a) (ball 0 rε_g ×ˢ U9) := fun a =>
    Fin.addCases (m := 4) (n := 4)
      (fun k => by
        simp only [u₁, u₂, Fin.append_left, d4b1_pointEquiv_symm_apply]
        exact ⟨fun q hq => d4b1_an_comp_of (hγ_an1 q hq) (d4b1_an_proj (finProdFinEquiv.symm k) _),
          fun q hq => d4b1_an_comp_of (hγ_an2 q hq) (d4b1_an_proj (finProdFinEquiv.symm k) _)⟩)
      (fun k => by
        simp only [u₁, u₂, Fin.append_right, d4b1_pointEquiv_symm_apply]
        have hpd1 := d4b1_an_k5PD_joint hU9O hrε_g (fun q hq => (d4b1_an_proj (finProdFinEquiv.symm k) _).comp (hγ_an1 q hq)) 8
        have hpd2 := d4b1_an_k5PD_joint hU9O hrε_g (fun q hq => (d4b1_an_proj (finProdFinEquiv.symm k) _).comp (hγ_an2 q hq)) 8
        exact ⟨fun q hq => (hpd1 q hq).congr (Filter.Eventually.mono ((isOpen_ball.prod hU9O).mem_nhds hq) fun p hp => (hderiv_eq_pd γ₁ hγ_an1 p hp _).symm),
          fun q hq => (hpd2 q hq).congr (Filter.Eventually.mono ((isOpen_ball.prod hU9O).mem_nhds hq) fun p hp => (hderiv_eq_pd γ₂ hγ_an2 p hp _).symm)⟩) a
  -- Build RHS `W₁, W₂ : ℂ × (Fin 17 → ℂ) → (Fin 8 → ℂ)` on `V17 = {v | v[9..12] ∈ ball 0 ρ_c}`, `T17 = {9, 10, 11, 12}`!
  let V17 : Set (Fin 17 → ℂ) := {v | (fun a : Fin 4 => v (Fin.natAdd 9 (Fin.castAdd 4 a))) ∈ ball (0 : Fin 4 → ℂ) ρ_c}
  have hV17O : IsOpen V17 := isOpen_ball.preimage (continuous_pi fun a => continuous_apply _)
  let T17 : Finset (Fin 17) := {9, 10, 11, 12}
  let W₁ : ℂ × (Fin 17 → ℂ) → (Fin 8 → ℂ) := fun q =>
    Fin.append (fun a : Fin 4 => q.2 (Fin.natAdd 9 (Fin.natAdd 4 a)))
      (fun m : Fin 4 => -∑ a : Fin 4, ∑ b : Fin 4,
        connection (g₁ q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ q.1))
          (d4b1PointEquiv fun s => q.2 (Fin.natAdd 9 (Fin.castAdd 4 s)))
          (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) (finProdFinEquiv.symm m) *
          q.2 (Fin.natAdd 9 (Fin.natAdd 4 a)) * q.2 (Fin.natAdd 9 (Fin.natAdd 4 b)))
  let W₂ : ℂ × (Fin 17 → ℂ) → (Fin 8 → ℂ) := fun q =>
    Fin.append (fun a : Fin 4 => q.2 (Fin.natAdd 9 (Fin.natAdd 4 a)))
      (fun m : Fin 4 => -∑ a : Fin 4, ∑ b : Fin 4,
        connection (g₂ q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ q.1))
          (d4b1PointEquiv fun s => q.2 (Fin.natAdd 9 (Fin.castAdd 4 s)))
          (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) (finProdFinEquiv.symm m) *
          q.2 (Fin.natAdd 9 (Fin.natAdd 4 a)) * q.2 (Fin.natAdd 9 (Fin.natAdd 4 b)))
  have hW_an_jet : ∀ a : Fin 8,
      AnalyticOnNhd ℂ (fun q => W₁ q a) (ball 0 rε_g ×ˢ V17) ∧
      AnalyticOnNhd ℂ (fun q => W₂ q a) (ball 0 rε_g ×ˢ V17) ∧
      D4b1JetEq T17 V17 N D_conn (fun q => W₁ q a) (fun q => W₂ q a) := fun a =>
    Fin.addCases (m := 4) (n := 4)
      (fun k => by
        simp only [W₁, W₂, Fin.append_left]
        exact ⟨fun q _ => d4b1_an_comp_of analyticAt_snd (d4b1_an_proj _ q.2),
          fun q _ => d4b1_an_comp_of analyticAt_snd (d4b1_an_proj _ q.2),
          fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hV17O _⟩)
      (fun m => by
        simp only [W₁, W₂, Fin.append_right]
        let pr4 : (Fin 17 → ℂ) → (Fin 4 → ℂ) := fun v s => v (Fin.natAdd 9 (Fin.castAdd 4 s))
        have hpr_an : ∀ v : Fin 17 → ℂ, AnalyticAt ℂ pr4 v := fun v => d4b1_an_pi fun s => d4b1_an_proj _ v
        have hΓ_p : ∀ r s : Fin 4,
            AnalyticOnNhd ℂ (fun q : ℂ × (Fin 17 → ℂ) => connection (g₁ q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ q.1)) (d4b1PointEquiv (pr4 q.2)) (finProdFinEquiv.symm r) (finProdFinEquiv.symm s) (finProdFinEquiv.symm m)) (ball 0 rε_g ×ˢ V17) ∧
            AnalyticOnNhd ℂ (fun q : ℂ × (Fin 17 → ℂ) => connection (g₂ q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ q.1)) (d4b1PointEquiv (pr4 q.2)) (finProdFinEquiv.symm r) (finProdFinEquiv.symm s) (finProdFinEquiv.symm m)) (ball 0 rε_g ×ˢ V17) ∧
            D4b1JetEq T17 V17 N D_conn
              (fun q => connection (g₁ q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ q.1)) (d4b1PointEquiv (pr4 q.2)) (finProdFinEquiv.symm r) (finProdFinEquiv.symm s) (finProdFinEquiv.symm m))
              (fun q => connection (g₂ q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ q.1)) (d4b1PointEquiv (pr4 q.2)) (finProdFinEquiv.symm r) (finProdFinEquiv.symm s) (finProdFinEquiv.symm m)) := fun r s =>
          ⟨fun q hq => d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_comp_of analyticAt_snd (hpr_an q.2)))
              ((hConn _ _ _).1 (q.1, pr4 q.2) ⟨Metric.ball_subset_ball (min_le_left _ _) hq.1, hq.2⟩),
           fun q hq => d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_comp_of analyticAt_snd (hpr_an q.2)))
              ((hConn _ _ _).2.1 (q.1, pr4 q.2) ⟨Metric.ball_subset_ball (min_le_left _ _) hq.1, hq.2⟩),
           fun l hl => hEng.2.2.1.1 17 4 T17 Finset.univ V17 (ball 0 ρ_c) pr4 (D_conn + 1) _ hV17O isOpen_ball
              (fun k v _ => d4b1_an_proj _ v) (fun _ hv => hv)
              (fun v _ hv0 k _ => hv0 (Fin.natAdd 9 (Fin.castAdd 4 k)) (by fin_cases k <;> decide))
              ((hConn _ _ _).2.2 l hl)⟩
        have halg := (hEng.1 17 T17 V17 rε_g N D_conn hV17O hrε_g).1
        have hterm : ∀ r s : Fin 4,
            AnalyticOnNhd ℂ (fun q : ℂ × (Fin 17 → ℂ) => connection (g₁ q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ q.1)) (d4b1PointEquiv (pr4 q.2)) (finProdFinEquiv.symm r) (finProdFinEquiv.symm s) (finProdFinEquiv.symm m) * q.2 (Fin.natAdd 9 (Fin.natAdd 4 r)) * q.2 (Fin.natAdd 9 (Fin.natAdd 4 s))) (ball 0 rε_g ×ˢ V17) ∧
            AnalyticOnNhd ℂ (fun q : ℂ × (Fin 17 → ℂ) => connection (g₂ q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ q.1)) (d4b1PointEquiv (pr4 q.2)) (finProdFinEquiv.symm r) (finProdFinEquiv.symm s) (finProdFinEquiv.symm m) * q.2 (Fin.natAdd 9 (Fin.natAdd 4 r)) * q.2 (Fin.natAdd 9 (Fin.natAdd 4 s))) (ball 0 rε_g ×ˢ V17) ∧
            D4b1JetEq T17 V17 N D_conn
              (fun q => connection (g₁ q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ q.1)) (d4b1PointEquiv (pr4 q.2)) (finProdFinEquiv.symm r) (finProdFinEquiv.symm s) (finProdFinEquiv.symm m) * q.2 (Fin.natAdd 9 (Fin.natAdd 4 r)) * q.2 (Fin.natAdd 9 (Fin.natAdd 4 s)))
              (fun q => connection (g₂ q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ q.1)) (d4b1PointEquiv (pr4 q.2)) (finProdFinEquiv.symm r) (finProdFinEquiv.symm s) (finProdFinEquiv.symm m) * q.2 (Fin.natAdd 9 (Fin.natAdd 4 r)) * q.2 (Fin.natAdd 9 (Fin.natAdd 4 s))) := fun r s => by
          have hv_an : ∀ c : Fin 4, AnalyticOnNhd ℂ (fun q : ℂ × (Fin 17 → ℂ) => q.2 (Fin.natAdd 9 (Fin.natAdd 4 c))) (ball 0 rε_g ×ˢ V17) :=
            fun c q _ => d4b1_an_comp_of analyticAt_snd (d4b1_an_proj _ q.2)
          have hv_j : ∀ c : Fin 4, D4b1JetEq T17 V17 N D_conn
              (fun q => q.2 (Fin.natAdd 9 (Fin.natAdd 4 c))) (fun q => q.2 (Fin.natAdd 9 (Fin.natAdd 4 c))) :=
            fun c l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hV17O _
          have hm1 := (halg _ _ _ _ (hΓ_p r s).1 (hΓ_p r s).2.1 (hv_an r) (hv_an r) (hΓ_p r s).2.2 (hv_j r)).2.2
          have hm2 := (halg _ _ _ _ (fun q hq => d4b1_an_mul ((hΓ_p r s).1 q hq) (hv_an r q hq))
            (fun q hq => d4b1_an_mul ((hΓ_p r s).2.1 q hq) (hv_an r q hq)) (hv_an s) (hv_an s) hm1 (hv_j s)).2.2
          exact ⟨fun q hq => d4b1_an_mul (d4b1_an_mul ((hΓ_p r s).1 q hq) (hv_an r q hq)) (hv_an s q hq),
            fun q hq => d4b1_an_mul (d4b1_an_mul ((hΓ_p r s).2.1 q hq) (hv_an r q hq)) (hv_an s q hq), hm2⟩
        have hsum := d4b1_jet_sum hEng hId hV17O hrε_g Finset.univ _ _
          (fun r _ q hq => d4b1_an_finset_sum Finset.univ _ fun s _ => (hterm r s).1 q hq)
          (fun r _ q hq => d4b1_an_finset_sum Finset.univ _ fun s _ => (hterm r s).2.1 q hq)
          (fun r _ => d4b1_jet_sum hEng hId hV17O hrε_g Finset.univ _ _ (fun s _ => (hterm r s).1) (fun s _ => (hterm r s).2.1) (fun s _ => (hterm r s).2.2))
        have hneg := (halg (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) _ _ analyticOnNhd_const analyticOnNhd_const
          (fun q hq => d4b1_an_finset_sum Finset.univ _ fun r _ => d4b1_an_finset_sum Finset.univ _ fun s _ => (hterm r s).1 q hq)
          (fun q hq => d4b1_an_finset_sum Finset.univ _ fun r _ => d4b1_an_finset_sum Finset.univ _ fun s _ => (hterm r s).2.1 q hq)
          (fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hV17O _) hsum).2.1
        refine ⟨fun q hq => d4b1_an_neg (d4b1_an_finset_sum Finset.univ _ fun r _ => d4b1_an_finset_sum Finset.univ _ fun s _ => (hterm r s).1 q hq),
          fun q hq => d4b1_an_neg (d4b1_an_finset_sum Finset.univ _ fun r _ => d4b1_an_finset_sum Finset.univ _ fun s _ => (hterm r s).2.1 q hq),
          fun l hl => (hId 17 T17 V17 hV17O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hneg l hl) fun v _ => by
            congr 1; funext ε; simp [pr4]⟩) a
  -- ODE check `k5PD 8 u_k = W_k (ε, Fin.append w (u_k))` on `ball 0 rε_g ×ˢ U9`
  have hODE : ∀ q ∈ ball (0 : ℂ) rε_g ×ˢ U9, ∀ a : Fin 8,
      k5PD (Fin.last 8) (fun w => u₁ (q.1, w) a) q.2 = W₁ (q.1, Fin.append q.2 (u₁ q)) a ∧
      k5PD (Fin.last 8) (fun w => u₂ (q.1, w) a) q.2 = W₂ (q.1, Fin.append q.2 (u₂ q)) a := by
    intro q hq a
    have hHF := hHFb q.1 (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hq.1)
    have hU9m : (∀ k : Fin 4, ‖q.2 (Fin.castAdd 5 k)‖ < b_g) ∧ (∀ k : Fin 4, ‖q.2 (Fin.castSucc (Fin.natAdd 4 k))‖ < K₀) ∧ ‖q.2 8‖ < t_g := by
      rw [hU9_eq] at hq; exact hq.2
    have hx_lt : ‖xOf q.2‖ < b_g := by dsimp only [xOf]; rw [d4b1PointEquiv.norm_map, pi_norm_lt_iff hb_g]; exact hU9m.1
    have hk_lt : ‖kOf q.2‖ < K₀ := by dsimp only [kOf]; rw [d4b1PointEquiv.norm_map, pi_norm_lt_iff hK₀_pos]; exact hU9m.2.1
    refine Fin.addCases (m := 4) (n := 4) (fun k => ?_) (fun m => ?_) a
    · simp only [u₁, u₂, W₁, W₂, Fin.append_left, Fin.append_right, d4b1_pointEquiv_symm_apply]
      exact ⟨(hderiv_eq_pd γ₁ hγ_an1 q hq _).symm, (hderiv_eq_pd γ₂ hγ_an2 q hq _).symm⟩
    · -- Second derivative: `k5PD 8 (deriv γ · m) = deriv (deriv γ) · m = -christoffelAction ...`!
      have hone : ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
          {ρ R K T : ℝ}, IsHitFlowData g F γ ρ R K T → b_g ≤ R → K₀ ≤ K → t_g ≤ T →
          AnalyticAt ℂ (fun w : Fin 9 → ℂ => deriv (γ (xOf w) (kOf w)) (w 8) (finProdFinEquiv.symm m)) q.2 →
          k5PD (Fin.last 8) (fun w => deriv (γ (xOf w) (kOf w)) (w 8) (finProdFinEquiv.symm m)) q.2 =
            -∑ r : Fin 4, ∑ s : Fin 4,
              connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                (γ (xOf q.2) (kOf q.2) (q.2 8)) (finProdFinEquiv.symm r) (finProdFinEquiv.symm s) (finProdFinEquiv.symm m) *
                deriv (γ (xOf q.2) (kOf q.2)) (q.2 8) (finProdFinEquiv.symm r) *
                deriv (γ (xOf q.2) (kOf q.2)) (q.2 8) (finProdFinEquiv.symm s) := by
        intro g F γ ρ R K T hD_hf hbR hKK htT hd_an
        have hd_t : HasDerivAt (fun t : ℂ => deriv (γ (xOf q.2) (kOf q.2)) (q.2 8 + t) (finProdFinEquiv.symm m))
            (k5PD (Fin.last 8) (fun w => deriv (γ (xOf w) (kOf w)) (w 8) (finProdFinEquiv.symm m)) q.2) 0 := by
          let e8 : Fin 9 → ℂ := Pi.single (Fin.last 8) (1 : ℂ)
          have hline_eq : (fun t : ℂ => deriv (γ (xOf (q.2 + t • e8)) (kOf (q.2 + t • e8))) ((q.2 + t • e8) 8) (finProdFinEquiv.symm m)) =
              (fun t : ℂ => deriv (γ (xOf q.2) (kOf q.2)) (q.2 8 + t) (finProdFinEquiv.symm m)) := by
            funext t
            have hx : xOf (q.2 + t • e8) = xOf q.2 := by
              ext p; simp only [xOf, d4b1_pointEquiv_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e8]
              have hne : Fin.castAdd 5 (finProdFinEquiv p) ≠ Fin.last 8 := fun h => by have := congrArg Fin.val h; simp at this; omega
              rw [Pi.single_eq_of_ne hne, mul_zero, add_zero]
            have hk : kOf (q.2 + t • e8) = kOf q.2 := by
              ext p; simp only [kOf, d4b1_pointEquiv_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e8]
              have hne : Fin.castSucc (Fin.natAdd 4 (finProdFinEquiv p)) ≠ Fin.last 8 := fun h => by have := congrArg Fin.val h; simp at this; omega
              rw [Pi.single_eq_of_ne hne, mul_zero, add_zero]
            rw [hx, hk]; simp [e8]
          rw [← hline_eq]
          have hl : HasDerivAt (fun t : ℂ => q.2 + t • e8) e8 0 := by
            have h1 := (hasDerivAt_const (0 : ℂ) q.2).add ((hasDerivAt_id (0 : ℂ)).smul_const e8)
            rw [zero_add, one_smul] at h1; exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
          have hfd : HasFDerivAt (fun w => deriv (γ (xOf w) (kOf w)) (w 8) (finProdFinEquiv.symm m))
              (fderiv ℂ (fun w => deriv (γ (xOf w) (kOf w)) (w 8) (finProdFinEquiv.symm m)) q.2) (q.2 + (0 : ℂ) • e8) := by
            rw [zero_smul, add_zero]; exact hd_an.differentiableAt.hasFDerivAt
          exact (hfd.comp_hasDerivAt 0 hl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        have hgeo := (hD_hf.2.2.2.2.2.2.1.2 (xOf q.2) (kOf q.2) (lt_of_lt_of_le hx_lt hbR) (lt_of_lt_of_le hk_lt hKK)).2.2
          (q.2 8) (lt_of_lt_of_le hU9m.2.2 htT)
        have hadd : HasDerivAt (fun t : ℂ => q.2 8 + t) 1 (0 : ℂ) := by
          have h := (hasDerivAt_const (0 : ℂ) (q.2 8)).add (hasDerivAt_id (0 : ℂ)); rw [zero_add] at h; exact h
        have hout : HasDerivAt (fun s : ℂ => deriv (γ (xOf q.2) (kOf q.2)) s (finProdFinEquiv.symm m))
            ((-christoffelAction g (γ (xOf q.2) (kOf q.2) (q.2 8)) (deriv (γ (xOf q.2) (kOf q.2)) (q.2 8)) (deriv (γ (xOf q.2) (kOf q.2)) (q.2 8))) (finProdFinEquiv.symm m)) (q.2 8 + (0 : ℂ)) := by
          rw [add_zero]; exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (finProdFinEquiv.symm m)).hasFDerivAt.comp_hasDerivAt (q.2 8) hgeo
        have hd_t2 := hout.comp (0 : ℂ) hadd; rw [mul_one] at hd_t2
        have heq := hd_t.unique hd_t2
        rw [heq]; simp only [Pi.neg_apply, christoffelAction]
        congr 1
      have h1 := hone (g₁ q.1) (F₁ q.1) (γ₁ q.1) hHF.1
        (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hb₁R)) (min_le_left _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ht₁T))
        ((d4b1_an_slice_snd ((hu_an (Fin.natAdd 4 m)).1 q hq)).congr (Eventually.of_forall fun w => by
          dsimp only [u₁]; rw [Fin.append_right, d4b1_pointEquiv_symm_apply]))
      have h2 := hone (g₂ q.1) (F₂ q.1) (γ₂ q.1) hHF.2
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) hb₂R)) (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ht₂T))
        ((d4b1_an_slice_snd ((hu_an (Fin.natAdd 4 m)).2 q hq)).congr (Eventually.of_forall fun w => by
          dsimp only [u₂]; rw [Fin.append_right, d4b1_pointEquiv_symm_apply]))
      have hrew_p1 : d4b1PointEquiv (fun s => d4b1PointEquiv.symm (γ₁ q.1 (xOf q.2) (kOf q.2) (q.2 8)) s) = γ₁ q.1 (xOf q.2) (kOf q.2) (q.2 8) := d4b1PointEquiv.apply_symm_apply _
      have hrew_p2 : d4b1PointEquiv (fun s => d4b1PointEquiv.symm (γ₂ q.1 (xOf q.2) (kOf q.2) (q.2 8)) s) = γ₂ q.1 (xOf q.2) (kOf q.2) (q.2 8) := d4b1PointEquiv.apply_symm_apply _
      dsimp only [u₁, u₂, W₁, W₂]
      simp only [Fin.append_right, Fin.append_left]
      rw [hrew_p1, hrew_p2]
      simp only [d4b1_pointEquiv_symm_apply]
      exact ⟨h1, h2⟩
  -- Apply Engine Clause 5 (`hEng.2.2.2.2.1`)!
  have hu_jet := hEng.2.2.2.2.1 8 8 S8 T17 U8 t_g V17 rε_g N D_conn W₁ W₂ u₁ u₂
    hU8O ht_g hV17O hrε_g hD
    (fun a => (hW_an_jet a).1) (fun a => (hW_an_jet a).2.1) (fun a => (hW_an_jet a).2.2)
    (fun a => (hu_an a).1) (fun a => (hu_an a).2)
    (fun q hq => ⟨by
        change (fun a : Fin 4 => Fin.append q.2 (u₁ q) (Fin.natAdd 9 (Fin.castAdd 4 a))) ∈ ball (0 : Fin 4 → ℂ) ρ_c
        have heq : (fun a : Fin 4 => Fin.append q.2 (u₁ q) (Fin.natAdd 9 (Fin.castAdd 4 a))) =
            d4b1PointEquiv.symm (γ₁ q.1 (xOf q.2) (kOf q.2) (q.2 8)) := by ext a; simp [u₁, Fin.append_right, Fin.append_left]
        rw [heq, Metric.mem_ball, dist_zero_right, d4b1PointEquiv.symm.norm_map]; exact (hγ_in_ρ q hq).1,
      by
        change (fun a : Fin 4 => Fin.append q.2 (u₂ q) (Fin.natAdd 9 (Fin.castAdd 4 a))) ∈ ball (0 : Fin 4 → ℂ) ρ_c
        have heq : (fun a : Fin 4 => Fin.append q.2 (u₂ q) (Fin.natAdd 9 (Fin.castAdd 4 a))) =
            d4b1PointEquiv.symm (γ₂ q.1 (xOf q.2) (kOf q.2) (q.2 8)) := by ext a; simp [u₂, Fin.append_right, Fin.append_left]
        rw [heq, Metric.mem_ball, dist_zero_right, d4b1PointEquiv.symm.norm_map]; exact (hγ_in_ρ q hq).2⟩)
    (fun w hw => by
      have hf := hFlat0 w hw
      ext a; refine Fin.addCases (m := 4) (n := 4)
        (fun k => by dsimp only [u₁, u₂]; rw [Fin.append_left, Fin.append_left, hf.1, hf.2.1])
        (fun k => by dsimp only [u₁, u₂]; rw [Fin.append_right, Fin.append_right, hf.2.2.1, hf.2.2.2]) a)
    (fun w hw hw0 j hj => by
      have hf := hFlat0 w hw
      have hx0 : xOf w = 0 := by ext idx; simp only [xOf, d4b1_pointEquiv_apply, Pi.zero_apply]; exact hw0 _ (by generalize finProdFinEquiv idx = k; fin_cases k <;> decide)
      have ht0 : w 8 = 0 := hw0 (Fin.last 8) (Finset.mem_insert_self _ _)
      have hγ0 : γ₁ 0 (xOf w) (kOf w) (w 8) = 0 := by rw [hf.1, hx0, ht0]; simp
      fin_cases j <;> simp [T17] at hj ⊢
      · rw [show (9 : Fin 17) = Fin.natAdd 9 (0 : Fin 8) from rfl, Fin.append_right]
        dsimp only [u₁]; rw [show (0 : Fin 8) = Fin.castAdd 4 (0 : Fin 4) from rfl, Fin.append_left, hγ0, map_zero]; rfl
      · rw [show (10 : Fin 17) = Fin.natAdd 9 (1 : Fin 8) from rfl, Fin.append_right]
        dsimp only [u₁]; rw [show (1 : Fin 8) = Fin.castAdd 4 (1 : Fin 4) from rfl, Fin.append_left, hγ0, map_zero]; rfl
      · rw [show (11 : Fin 17) = Fin.natAdd 9 (2 : Fin 8) from rfl, Fin.append_right]
        dsimp only [u₁]; rw [show (2 : Fin 8) = Fin.castAdd 4 (2 : Fin 4) from rfl, Fin.append_left, hγ0, map_zero]; rfl
      · rw [show (12 : Fin 17) = Fin.natAdd 9 (3 : Fin 8) from rfl, Fin.append_right]
        dsimp only [u₁]; rw [show (3 : Fin 8) = Fin.castAdd 4 (3 : Fin 4) from rfl, Fin.append_left, hγ0, map_zero]; rfl)
    (fun a l _ => by
      refine (hId 8 S8 U8 hU8O).2.2.2.2.2.2.2.2.2.1 _ _ _ (d4b1_ideal_zero hU8O _) fun w hw => ?_
      have h0 : ∀ ε ∈ ball (0 : ℂ) rε_g, u₁ (ε, Fin.snoc w 0) a = u₂ (ε, Fin.snoc w 0) a := fun ε hε => by
        have hHF := hHFb ε (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hε)
        have hx_lt : ‖xOf (Fin.snoc w 0)‖ < b_g := by
          dsimp only [xOf]; rw [d4b1PointEquiv.norm_map, pi_norm_lt_iff hb_g]
          intro k; have hca : (Fin.castAdd 5 k : Fin 9) = Fin.castSucc (Fin.castAdd 4 k) := by ext; simp
          rw [hca, Fin.snoc_castSucc]; exact hw.1 k
        have hk_lt : ‖kOf (Fin.snoc w 0)‖ < K₀ := by
          dsimp only [kOf]; rw [d4b1PointEquiv.norm_map, pi_norm_lt_iff hK₀_pos]
          intro k; rw [Fin.snoc_castSucc]; exact hw.2 k
        have hg1 := hHF.1.2.2.2.2.2.2.1.2 (xOf (Fin.snoc w 0)) (kOf (Fin.snoc w 0))
          (lt_of_lt_of_le hx_lt (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hb₁R))) (lt_of_lt_of_le hk_lt (min_le_left _ _))
        have hg2 := hHF.2.2.2.2.2.2.2.1.2 (xOf (Fin.snoc w 0)) (kOf (Fin.snoc w 0))
          (lt_of_lt_of_le hx_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) hb₂R))) (lt_of_lt_of_le hk_lt (min_le_right _ _))
        have hs8 : Fin.snoc (α := fun _ => ℂ) w (0 : ℂ) (8 : Fin 9) = 0 := by
          change Fin.snoc (α := fun _ => ℂ) w (0 : ℂ) (Fin.last 8) = 0; exact Fin.snoc_last (α := fun _ => ℂ) (0 : ℂ) w
        refine Fin.addCases (m := 4) (n := 4)
          (fun k => by dsimp only [u₁, u₂]; rw [Fin.append_left, Fin.append_left, hs8, hg1.1, hg2.1])
          (fun k => by dsimp only [u₁, u₂]; rw [Fin.append_right, Fin.append_right, hs8, hg1.2.1, hg2.2.1]) a
      have hcongr := d4b1_ampTaylorCoeff_congr_eq
        (f := fun ε => u₁ (ε, Fin.snoc w 0) a - u₂ (ε, Fin.snoc w 0) a)
        (g := fun _ => (0 : ℂ))
        (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_g))
          fun ε hε => by dsimp only; rw [h0 ε hε, sub_self]) l
      rw [hcongr]; simp [ampTaylorCoeff])
    hODE
  have hS9_eq : insert (Fin.last 8) (S8.map ⟨Fin.castSucc, Fin.castSucc_injective 8⟩) = ({0, 1, 2, 3, 8} : Finset (Fin 9)) := by
    ext x; fin_cases x <;> decide
  refine ⟨rε_g, b_g, t_g, hrε_g, hb_g, ht_g, min_le_left _ _,
    le_trans (min_le_right _ _) (min_le_min hb₁R hb₂R), le_trans (min_le_right _ _) (min_le_min ht₁T ht₂T),
    fun w hw => hFlat0 w (hU9_eq ▸ hw), fun idx => ?_⟩
  refine ⟨fun q hq => d4b1_an_comp_of (hγ_an1 q (⟨hq.1, hU9_eq ▸ hq.2⟩)) (d4b1_an_proj idx _),
    fun q hq => d4b1_an_comp_of (hγ_an2 q (⟨hq.1, hU9_eq ▸ hq.2⟩)) (d4b1_an_proj idx _),
    fun q hq => ((hu_an (Fin.natAdd 4 (finProdFinEquiv idx))).1 q ⟨hq.1, hU9_eq ▸ hq.2⟩).congr
      (Eventually.of_forall fun p => by dsimp only [u₁]; rw [Fin.append_right, d4b1_pointEquiv_symm_apply, Equiv.symm_apply_apply]),
    fun q hq => ((hu_an (Fin.natAdd 4 (finProdFinEquiv idx))).2 q ⟨hq.1, hU9_eq ▸ hq.2⟩).congr
      (Eventually.of_forall fun p => by dsimp only [u₂]; rw [Fin.append_right, d4b1_pointEquiv_symm_apply, Equiv.symm_apply_apply]),
    ?_, ?_⟩
  · intro l hl
    have h := hu_jet (Fin.castAdd 4 (finProdFinEquiv idx)) l hl
    change _ ∈ k5LocIdeal _ U9 _ at h; rw [hS9_eq, hU9_eq] at h
    refine (hId 9 ({0, 1, 2, 3, 8} : Finset (Fin 9)) _ (hU9_eq ▸ hU9O)).2.2.2.2.2.2.2.2.2.1 _ _ _ h fun w _ => ?_
    congr 1; funext ε; dsimp only [u₁, u₂]; rw [Fin.append_left, Fin.append_left, d4b1_pointEquiv_symm_apply, d4b1_pointEquiv_symm_apply, Equiv.symm_apply_apply]
  · intro l hl
    have h := hu_jet (Fin.natAdd 4 (finProdFinEquiv idx)) l hl
    change _ ∈ k5LocIdeal _ U9 _ at h; rw [hS9_eq, hU9_eq] at h
    refine (hId 9 ({0, 1, 2, 3, 8} : Finset (Fin 9)) _ (hU9_eq ▸ hU9O)).2.2.2.2.2.2.2.2.2.1 _ _ _ h fun w _ => ?_
    congr 1; funext ε; dsimp only [u₁, u₂]; rw [Fin.append_right, Fin.append_right, d4b1_pointEquiv_symm_apply, d4b1_pointEquiv_symm_apply, Equiv.symm_apply_apply]


/-! ## Section 3: Material Sky Branches (`skyBranch`) via Engine Clauses 1, 3b, 4 -/

private theorem d4b1_nullDir_hat (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Hat c.2) = 1 ∧
    nullDir c z (p1Other c.1, p1Hat c.2) = z.1 ∧
    nullDir c z (p1Hat c.1, p1Other c.2) = z.2 := by
  have h1 : p1Other c.1 ≠ p1Hat c.1 := by cases c.1 <;> decide
  have h2 : p1Other c.2 ≠ p1Hat c.2 := by cases c.2 <;> decide
  exact ⟨by simp [nullDir, p1Spinor], by simp [nullDir, p1Spinor, h1], by simp [nullDir, p1Spinor, h2]⟩

private theorem d4b1_hitBase_coords (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c w (p1Hat c.1, p1Hat c.2) = 0 ∧
    hitBase c w (p1Other c.1, p1Hat c.2) = w 0 ∧
    hitBase c w (p1Hat c.1, p1Other c.2) = w 1 ∧
    hitBase c w (p1Other c.1, p1Other c.2) = w 2 := by
  have h1 : p1Other c.1 ≠ p1Hat c.1 := by cases c.1 <;> decide
  have h2 : p1Other c.2 ≠ p1Hat c.2 := by cases c.2 <;> decide
  refine ⟨by simp [hitBase], by simp [hitBase, h1], by simp [hitBase, h2], ?_⟩
  simp [hitBase, h1, h2]

private theorem d4b1_step3b_hit_vel
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {N D_sky D_tau D_geo D_f : ℕ}
    (hD_sky_tau : D_sky + 2 * N ≤ D_tau) (hD_sky_f : D_sky + N ≤ D_f)
    (hD_tau_geo : D_tau + N * (N + 1) + N ≤ D_geo) (hD_tau_f : D_tau ≤ D_f)
    (F₁ F₂ : ℂ → Point → Matrix Index Index ℂ)
    (γ₁ γ₂ : ℂ → Point → Point → ℂ → Point) {R₁ K₁ T₁ R₂ K₂ T₂ ρ_f : ℝ}
    (hFflat : ∀ y ∈ ball (0 : Fin 4 → ℂ) ρ_f, F₁ 0 (d4b1PointEquiv y) = 1 ∧ F₂ 0 (d4b1PointEquiv y) = 1)
    {rε_g b_g t_g : ℝ}
    (hGeoJet : let K₀ := min K₁ K₂
      let U9 : Set (Fin 9 → ℂ) :=
        {w | (∀ a : Fin 4, ‖w (Fin.castAdd 5 a)‖ < b_g) ∧
             (∀ a : Fin 4, ‖w (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀) ∧ ‖w 8‖ < t_g}
      let S9 : Finset (Fin 9) := {0, 1, 2, 3, 8}
      ∀ idx : Index,
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) =>
          γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx)
          (ball 0 rε_g ×ˢ U9) ∧
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) =>
          γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx)
          (ball 0 rε_g ×ˢ U9) ∧
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) =>
          deriv (γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx)
          (ball 0 rε_g ×ˢ U9) ∧
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) =>
          deriv (γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx)
          (ball 0 rε_g ×ˢ U9) ∧
        D4b1JetEq S9 U9 N D_geo
          (fun q => γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx)
          (fun q => γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx) ∧
        D4b1JetEq S9 U9 N D_geo
          (fun q => deriv (γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx)
          (fun q => deriv (γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx))
    {rε_s rPt_s R_z : ℝ} (hrε_s : 0 < rε_s) (hrPt_s : 0 < rPt_s)
    (hrε_g_le : rε_s ≤ rε_g) (hrPt_f_le : rPt_s ≤ ρ_f / 5) (hrPt_bg_le : rPt_s ≤ b_g / 2)
    (c : Bool × Bool)
    (hS_an1 : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)) (ball 0 rε_s ×ˢ U₆))
    (hS_an2 : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)) (ball 0 rε_s ×ˢ U₆))
    (hk_lt_K0 : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      ∀ u ∈ ball (0 : ℂ) rε_s ×ˢ U₆,
        ‖(F₁ u.1 (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))).mulVec (nullDir c (u.2 4, u.2 5))‖ < min K₁ K₂ ∧
        ‖(F₂ u.1 (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))).mulVec (nullDir c (u.2 4, u.2 5))‖ < min K₁ K₂)
    (hk_props : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      ∀ idx : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => (F₁ u.1 (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))).mulVec (nullDir c (u.2 4, u.2 5)) idx) (ball 0 rε_s ×ˢ U₆) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => (F₂ u.1 (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))).mulVec (nullDir c (u.2 4, u.2 5)) idx) (ball 0 rε_s ×ˢ U₆) ∧
        D4b1JetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N D_f
          (fun u => (F₁ u.1 (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))).mulVec (nullDir c (u.2 4, u.2 5)) idx)
          (fun u => (F₂ u.1 (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))).mulVec (nullDir c (u.2 4, u.2 5)) idx))
    (hHits : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      ∀ u ∈ ball (0 : ℂ) rε_s ×ˢ U₆,
        let w₁ := (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).1
        let w₂ := (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).1
        let s₁ := (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).2.1
        let s₂ := (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).2.1
        let τ₁ := (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).2.2
        let τ₂ := (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).2.2
        skyHits (F₁ u.1) (γ₁ u.1) T₁ R₁ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5) w₁ s₁ τ₁ ∧
        skyHits (F₂ u.1) (γ₂ u.1) T₂ R₂ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5) w₂ s₂ τ₂ ∧
        ‖τ₁‖ < t_g ∧ ‖τ₂‖ < t_g ∧ ‖hitBase c w₁‖ < ρ_f ∧ ‖hitBase c w₂‖ < ρ_f ∧ s₁ ≠ 0 ∧ s₂ ≠ 0)
    (hFlat_sky : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      ∀ w ∈ U₆,
        (skyBranch (F₁ 0) (γ₁ 0) T₁ R₁ (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) c (w 4, w 5)).2.2 = -w (Fin.castAdd 2 (finProdFinEquiv (p1Hat c.1, p1Hat c.2))) ∧
        (skyBranch (F₂ 0) (γ₂ 0) T₂ R₂ (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) c (w 4, w 5)).2.2 = -w (Fin.castAdd 2 (finProdFinEquiv (p1Hat c.1, p1Hat c.2))) ∧
        (skyBranch (F₁ 0) (γ₁ 0) T₁ R₁ (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) c (w 4, w 5)).2.1 = 1 ∧
        (skyBranch (F₂ 0) (γ₂ 0) T₂ R₂ (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) c (w 4, w 5)).2.1 = 1 ∧
        (skyBranch (F₁ 0) (γ₁ 0) T₁ R₁ (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) c (w 4, w 5)).1 =
          (skyBranch (F₂ 0) (γ₂ 0) T₂ R₂ (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) c (w 4, w 5)).1)
    (hτ_an : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).2.2) (ball 0 rε_s ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).2.2) (ball 0 rε_s ×ˢ U₆))
    (hτ_jet : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      D4b1JetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N D_tau
        (fun u => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).2.2)
        (fun u => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).2.2)) :
    let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
    let S6 : Finset (Fin 6) := {0, 1, 2, 3}
    let x6 : (Fin 6 → ℂ) → Point := fun w idx => w (Fin.castAdd 2 (finProdFinEquiv idx))
    let k₁ : ℂ × (Fin 6 → ℂ) → Point := fun u => (F₁ u.1 (x6 u.2)).mulVec (nullDir c (u.2 4, u.2 5))
    let k₂ : ℂ × (Fin 6 → ℂ) → Point := fun u => (F₂ u.1 (x6 u.2)).mulVec (nullDir c (u.2 4, u.2 5))
    let w₁ : ℂ × (Fin 6 → ℂ) → P9Pt := fun u => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (x6 u.2) c (u.2 4, u.2 5)).1
    let w₂ : ℂ × (Fin 6 → ℂ) → P9Pt := fun u => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (x6 u.2) c (u.2 4, u.2 5)).1
    let τ₁ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (x6 u.2) c (u.2 4, u.2 5)).2.2
    let τ₂ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (x6 u.2) c (u.2 4, u.2 5)).2.2
    (∀ idx : Index,
      AnalyticOnNhd ℂ (fun u => hitBase c (w₁ u) idx) (ball 0 rε_s ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u => hitBase c (w₂ u) idx) (ball 0 rε_s ×ˢ U₆) ∧
      D4b1JetEq S6 U₆ N (D_tau - N) (fun u => hitBase c (w₁ u) idx) (fun u => hitBase c (w₂ u) idx)) ∧
    (∀ idx : Index,
      D4b1JetEq S6 U₆ N D_sky (fun u => hitBase c (w₁ u) idx) (fun u => hitBase c (w₂ u) idx) ∧
      AnalyticOnNhd ℂ (fun u => deriv (γ₁ u.1 (x6 u.2) (k₁ u)) (τ₁ u) idx) (ball 0 rε_s ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u => deriv (γ₂ u.1 (x6 u.2) (k₂ u)) (τ₂ u) idx) (ball 0 rε_s ×ˢ U₆) ∧
      D4b1JetEq S6 U₆ N D_sky
        (fun u => deriv (γ₁ u.1 (x6 u.2) (k₁ u)) (τ₁ u) idx)
        (fun u => deriv (γ₂ u.1 (x6 u.2) (k₂ u)) (τ₂ u) idx)) := by
  let K₀ := min K₁ K₂
  let U9 : Set (Fin 9 → ℂ) := {w | (∀ a : Fin 4, ‖w (Fin.castAdd 5 a)‖ < b_g) ∧ (∀ a : Fin 4, ‖w (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀) ∧ ‖w 8‖ < t_g}
  have hU9O : IsOpen U9 := by
    have h1 : IsOpen {w : Fin 9 → ℂ | ∀ a : Fin 4, ‖w (Fin.castAdd 5 a)‖ < b_g} := by
      rw [show {w : Fin 9 → ℂ | ∀ a : Fin 4, ‖w (Fin.castAdd 5 a)‖ < b_g} = ⋂ a : Fin 4, {w | ‖w (Fin.castAdd 5 a)‖ < b_g} by ext; simp]
      exact isOpen_iInter_of_finite fun a => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
    have h2 : IsOpen {w : Fin 9 → ℂ | ∀ a : Fin 4, ‖w (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀} := by
      rw [show {w : Fin 9 → ℂ | ∀ a : Fin 4, ‖w (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀} = ⋂ a : Fin 4, {w | ‖w (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀} by ext; simp]
      exact isOpen_iInter_of_finite fun a => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
    exact h1.inter (h2.inter (isOpen_lt (continuous_norm.comp (continuous_apply 8)) continuous_const))
  let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
  have hU₆O : IsOpen U₆ := d4b1_isOpen_U6 rPt_s R_z
  let S6 : Finset (Fin 6) := {0, 1, 2, 3}
  let x6 : (Fin 6 → ℂ) → Point := fun w idx => w (Fin.castAdd 2 (finProdFinEquiv idx))
  have hx6_norm : ∀ w ∈ U₆, ‖x6 w‖ < rPt_s := fun w hw => by rw [pi_norm_lt_iff hrPt_s]; intro idx; exact hw.1 (finProdFinEquiv idx)
  let k₁ : ℂ × (Fin 6 → ℂ) → Point := fun u => (F₁ u.1 (x6 u.2)).mulVec (nullDir c (u.2 4, u.2 5))
  let k₂ : ℂ × (Fin 6 → ℂ) → Point := fun u => (F₂ u.1 (x6 u.2)).mulVec (nullDir c (u.2 4, u.2 5))
  let w₁ : ℂ × (Fin 6 → ℂ) → P9Pt := fun u => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (x6 u.2) c (u.2 4, u.2 5)).1
  let w₂ : ℂ × (Fin 6 → ℂ) → P9Pt := fun u => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (x6 u.2) c (u.2 4, u.2 5)).1
  let s₁ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (x6 u.2) c (u.2 4, u.2 5)).2.1
  let s₂ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (x6 u.2) c (u.2 4, u.2 5)).2.1
  let τ₁ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (x6 u.2) c (u.2 4, u.2 5)).2.2
  let τ₂ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (x6 u.2) c (u.2 4, u.2 5)).2.2
  -- Step 3B: Compose `γ_k` and `deriv γ_k` with `(x6, k_k, τ_k)` via Engine Clause 3b to get `hitBase c w_k` and `v_k` to order `(N, D_sky)`!
  let φ₁ : ℂ × (Fin 6 → ℂ) → (Fin 9 → ℂ) := fun u =>
    Fin.snoc (Fin.append (fun a : Fin 4 => u.2 (Fin.castAdd 2 a)) (d4b1PointEquiv.symm (k₁ u))) (τ₁ u)
  let φ₂ : ℂ × (Fin 6 → ℂ) → (Fin 9 → ℂ) := fun u =>
    Fin.snoc (Fin.append (fun a : Fin 4 => u.2 (Fin.castAdd 2 a)) (d4b1PointEquiv.symm (k₂ u))) (τ₂ u)
  have hφ_mem : ∀ u ∈ ball (0 : ℂ) rε_s ×ˢ U₆, φ₁ u ∈ U9 ∧ φ₂ u ∈ U9 := fun u hu => by
    have hk := hk_lt_K0 u hu; have hh := hHits u hu
    refine ⟨⟨fun a => by
        rw [show Fin.castAdd 5 a = Fin.castSucc (Fin.castAdd 4 a) from rfl]; simp [φ₁, Fin.snoc_castSucc, Fin.append_left]
        exact lt_of_lt_of_le (hu.2.1 a) (le_trans hrPt_bg_le (by linarith)),
      fun a => by
        dsimp only [φ₁]; rw [Fin.snoc_castSucc, Fin.append_right, d4b1_pointEquiv_symm_apply]
        exact lt_of_le_of_lt (norm_le_pi_norm (k₁ u) _) hk.1,
      by change ‖φ₁ u (Fin.last 8)‖ < t_g; dsimp only [φ₁]; rw [Fin.snoc_last]; exact hh.2.2.1⟩,
     ⟨fun a => by
        rw [show Fin.castAdd 5 a = Fin.castSucc (Fin.castAdd 4 a) from rfl]; simp [φ₂, Fin.snoc_castSucc, Fin.append_left]
        exact lt_of_lt_of_le (hu.2.1 a) (le_trans hrPt_bg_le (by linarith)),
      fun a => by
        dsimp only [φ₂]; rw [Fin.snoc_castSucc, Fin.append_right, d4b1_pointEquiv_symm_apply]
        exact lt_of_le_of_lt (norm_le_pi_norm (k₂ u) _) hk.2,
      by change ‖φ₂ u (Fin.last 8)‖ < t_g; dsimp only [φ₂]; rw [Fin.snoc_last]; exact hh.2.2.2.1⟩⟩
  have hφ_an_j : ∀ j : Fin 9, AnalyticOnNhd ℂ (fun u => φ₁ u j) (ball 0 rε_s ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u => φ₂ u j) (ball 0 rε_s ×ˢ U₆) ∧
      D4b1JetEq S6 U₆ N (D_sky + N) (fun u => φ₁ u j) (fun u => φ₂ u j) :=
    Fin.lastCases
      (by simp only [φ₁, φ₂, Fin.snoc_last]; exact ⟨hτ_an.1, hτ_an.2, d4b1_jet_mono hCalc hU₆O (by omega) hτ_jet⟩)
      (fun i8 => Fin.addCases (m := 4) (n := 4)
        (fun a => by
          simp only [φ₁, φ₂, Fin.snoc_castSucc, Fin.append_left]
          exact ⟨fun u _ => d4b1_an_comp_of analyticAt_snd (d4b1_an_proj _ u.2),
            fun u _ => d4b1_an_comp_of analyticAt_snd (d4b1_an_proj _ u.2),
            fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hU₆O _⟩)
        (fun a => by
          simp only [φ₁, φ₂, Fin.snoc_castSucc, Fin.append_right, d4b1_pointEquiv_symm_apply]
          exact ⟨(hk_props (finProdFinEquiv.symm a)).1, (hk_props (finProdFinEquiv.symm a)).2.1,
            d4b1_jet_mono hCalc hU₆O hD_sky_f (hk_props (finProdFinEquiv.symm a)).2.2⟩) i8)
  have hφ0_eq : ∀ w ∈ U₆, φ₁ (0, w) = φ₂ (0, w) := fun w hw => by
    have hF1 : F₁ 0 (x6 w) = 1 := by
      simpa using (hFflat (d4b1PointEquiv.symm (x6 w))
        (by rw [Metric.mem_ball, dist_zero_right, d4b1PointEquiv.symm.norm_map]; exact lt_of_lt_of_le (hx6_norm w hw) (le_trans hrPt_f_le (by linarith)))).1
    have hF2 : F₂ 0 (x6 w) = 1 := by
      simpa using (hFflat (d4b1PointEquiv.symm (x6 w))
        (by rw [Metric.mem_ball, dist_zero_right, d4b1PointEquiv.symm.norm_map]; exact lt_of_lt_of_le (hx6_norm w hw) (le_trans hrPt_f_le (by linarith)))).2
    have hk12 : k₁ (0, w) = k₂ (0, w) := by dsimp only [k₁, k₂]; rw [hF1, hF2]
    have hτ12 : τ₁ (0, w) = τ₂ (0, w) := (hFlat_sky w hw).1.trans (hFlat_sky w hw).2.1.symm
    dsimp only [φ₁, φ₂]; rw [hk12, hτ12]
  have hφ0_sky : ∀ w ∈ U₆, (∀ s ∈ S6, w s = 0) → ∀ j ∈ ({0, 1, 2, 3, 8} : Finset (Fin 9)), φ₁ (0, w) j = 0 := fun w hw hw0 j hj => by
    fin_cases j <;> simp at hj ⊢
    · rw [show (0 : Fin 9) = Fin.castSucc (Fin.castAdd 4 0) from rfl]; dsimp only [φ₁]; rw [Fin.snoc_castSucc, Fin.append_left]; exact hw0 0 (by decide)
    · rw [show (1 : Fin 9) = Fin.castSucc (Fin.castAdd 4 1) from rfl]; dsimp only [φ₁]; rw [Fin.snoc_castSucc, Fin.append_left]; exact hw0 1 (by decide)
    · rw [show (2 : Fin 9) = Fin.castSucc (Fin.castAdd 4 2) from rfl]; dsimp only [φ₁]; rw [Fin.snoc_castSucc, Fin.append_left]; exact hw0 2 (by decide)
    · rw [show (3 : Fin 9) = Fin.castSucc (Fin.castAdd 4 3) from rfl]; dsimp only [φ₁]; rw [Fin.snoc_castSucc, Fin.append_left]; exact hw0 3 (by decide)
    · change φ₁ (0, w) (Fin.last 8) = 0; dsimp only [φ₁]; rw [Fin.snoc_last (α := fun _ => ℂ)]
      dsimp only [τ₁]; rw [(hFlat_sky w hw).1]
      have hx0 : w (Fin.castAdd 2 (finProdFinEquiv (p1Hat c.1, p1Hat c.2))) = 0 := hw0 (Fin.castAdd 2 (finProdFinEquiv (p1Hat c.1, p1Hat c.2)))
        (by generalize finProdFinEquiv (p1Hat c.1, p1Hat c.2) = k; fin_cases k <;> decide)
      exact neg_eq_zero.mpr hx0
  have hφ1_e : ∀ u, d4b1PointEquiv (fun a => φ₁ u (Fin.castAdd 5 a)) = x6 u.2 ∧
      d4b1PointEquiv (fun a => φ₁ u (Fin.castSucc (Fin.natAdd 4 a))) = k₁ u ∧ φ₁ u 8 = τ₁ u := fun u =>
    ⟨by ext p; simp [φ₁, x6, d4b1_pointEquiv_apply, show Fin.castAdd 5 (finProdFinEquiv p) = Fin.castSucc (Fin.castAdd 4 (finProdFinEquiv p)) from rfl, Fin.snoc_castSucc, Fin.append_left],
     by ext p; rw [d4b1_pointEquiv_apply]; dsimp only [φ₁]; rw [Fin.snoc_castSucc, Fin.append_right, d4b1_pointEquiv_symm_apply, Equiv.symm_apply_apply],
     by change φ₁ u (Fin.last 8) = τ₁ u; dsimp only [φ₁]; rw [Fin.snoc_last]⟩
  have hφ2_e : ∀ u, d4b1PointEquiv (fun a => φ₂ u (Fin.castAdd 5 a)) = x6 u.2 ∧
      d4b1PointEquiv (fun a => φ₂ u (Fin.castSucc (Fin.natAdd 4 a))) = k₂ u ∧ φ₂ u 8 = τ₂ u := fun u =>
    ⟨by ext p; simp [φ₂, x6, d4b1_pointEquiv_apply, show Fin.castAdd 5 (finProdFinEquiv p) = Fin.castSucc (Fin.castAdd 4 (finProdFinEquiv p)) from rfl, Fin.snoc_castSucc, Fin.append_left],
     by ext p; rw [d4b1_pointEquiv_apply]; dsimp only [φ₂]; rw [Fin.snoc_castSucc, Fin.append_right, d4b1_pointEquiv_symm_apply, Equiv.symm_apply_apply],
     by change φ₂ u (Fin.last 8) = τ₂ u; dsimp only [φ₂]; rw [Fin.snoc_last]⟩
  have hhb_jet_N : ∀ idx : Index,
      AnalyticOnNhd ℂ (fun u => hitBase c (w₁ u) idx) (ball 0 rε_s ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u => hitBase c (w₂ u) idx) (ball 0 rε_s ×ˢ U₆) ∧
      D4b1JetEq S6 U₆ N (D_tau - N) (fun u => hitBase c (w₁ u) idx) (fun u => hitBase c (w₂ u) idx) := by
    intro idx
    have hAn1 : AnalyticOnNhd ℂ (fun u => hitBase c (w₁ u) idx) (ball 0 rε_s ×ˢ U₆) := fun u hu => by
      unfold hitBase; split_ifs
      · exact analyticAt_const
      · exact (d4b1_an_proj 0 _).comp (analyticAt_fst.comp (hS_an1 u hu))
      · exact (d4b1_an_proj 1 _).comp (analyticAt_fst.comp (hS_an1 u hu))
      · exact (d4b1_an_proj 2 _).comp (analyticAt_fst.comp (hS_an1 u hu))
    have hAn2 : AnalyticOnNhd ℂ (fun u => hitBase c (w₂ u) idx) (ball 0 rε_s ×ˢ U₆) := fun u hu => by
      unfold hitBase; split_ifs
      · exact analyticAt_const
      · exact (d4b1_an_proj 0 _).comp (analyticAt_fst.comp (hS_an2 u hu))
      · exact (d4b1_an_proj 1 _).comp (analyticAt_fst.comp (hS_an2 u hu))
      · exact (d4b1_an_proj 2 _).comp (analyticAt_fst.comp (hS_an2 u hu))
    have hφ_jN : ∀ j : Fin 9, D4b1JetEq S6 U₆ N D_tau (fun u => φ₁ u j) (fun u => φ₂ u j) :=
      Fin.lastCases (by simp only [φ₁, φ₂, Fin.snoc_last]; exact hτ_jet)
        (fun i8 => Fin.addCases (m := 4) (n := 4)
          (fun a => by simp only [φ₁, φ₂, Fin.snoc_castSucc, Fin.append_left]; intro l _; simpa [ampTaylorCoeff] using d4b1_ideal_zero hU₆O _)
          (fun a => by simp only [φ₁, φ₂, Fin.snoc_castSucc, Fin.append_right, d4b1_pointEquiv_symm_apply]; exact d4b1_jet_mono hCalc hU₆O (by omega) (hk_props _).2.2) i8)
    have hGeo1 := d4b1_jet_mono hCalc hU9O (K₁ := D_tau) (by omega) (hGeoJet idx).2.2.2.2.1
    have hcomp_γ := hEng.2.2.1.2 6 9 S6 {0, 1, 2, 3, 8} U₆ U9 rε_s N D_tau φ₁ φ₂
      (fun q => γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx)
      (fun q => γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx)
      hU₆O hU9O hrε_s (by omega) (fun j => (hφ_an_j j).1) (fun j => (hφ_an_j j).2.1) hφ_mem hφ0_eq hφ0_sky hφ_jN
      (fun q hq => (hGeoJet idx).1 q ⟨Metric.ball_subset_ball hrε_g_le hq.1, hq.2⟩)
      (fun q hq => (hGeoJet idx).2.1 q ⟨Metric.ball_subset_ball hrε_g_le hq.1, hq.2⟩)
      hGeo1
    exact ⟨hAn1, hAn2, fun l hl => (hId 6 S6 U₆ hU₆O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hcomp_γ l hl) fun w hw =>
      d4b1_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_s)) fun ε hε => by
        dsimp only; rw [(hφ1_e (ε, w)).1, (hφ1_e (ε, w)).2.1, (hφ1_e (ε, w)).2.2,
          (hφ2_e (ε, w)).1, (hφ2_e (ε, w)).2.1, (hφ2_e (ε, w)).2.2,
          (hHits (ε, w) ⟨hε, hw⟩).1.2.2.2.1, (hHits (ε, w) ⟨hε, hw⟩).2.1.2.2.2.1]) l⟩
  have hhb_v_jet : ∀ idx : Index,
      D4b1JetEq S6 U₆ N D_sky (fun u => hitBase c (w₁ u) idx) (fun u => hitBase c (w₂ u) idx) ∧
      AnalyticOnNhd ℂ (fun u => deriv (γ₁ u.1 (x6 u.2) (k₁ u)) (τ₁ u) idx) (ball 0 rε_s ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u => deriv (γ₂ u.1 (x6 u.2) (k₂ u)) (τ₂ u) idx) (ball 0 rε_s ×ˢ U₆) ∧
      D4b1JetEq S6 U₆ N D_sky
        (fun u => deriv (γ₁ u.1 (x6 u.2) (k₁ u)) (τ₁ u) idx)
        (fun u => deriv (γ₂ u.1 (x6 u.2) (k₂ u)) (τ₂ u) idx) := by
    intro idx
    have hGeo2 := d4b1_jet_mono hCalc hU9O (K₁ := D_sky + N) (by omega) (hGeoJet idx).2.2.2.2.2
    have hcomp_d := hEng.2.2.1.2 6 9 S6 {0, 1, 2, 3, 8} U₆ U9 rε_s N (D_sky + N) φ₁ φ₂
      (fun q => deriv (γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx)
      (fun q => deriv (γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx)
      hU₆O hU9O hrε_s (Nat.le_add_left N _) (fun j => (hφ_an_j j).1) (fun j => (hφ_an_j j).2.1) hφ_mem hφ0_eq hφ0_sky
      (fun j => (hφ_an_j j).2.2)
      (fun q hq => (hGeoJet idx).2.2.1 q ⟨Metric.ball_subset_ball hrε_g_le hq.1, hq.2⟩)
      (fun q hq => (hGeoJet idx).2.2.2.1 q ⟨Metric.ball_subset_ball hrε_g_le hq.1, hq.2⟩)
      hGeo2
    rw [Nat.add_sub_cancel] at hcomp_d
    refine ⟨d4b1_jet_mono hCalc hU₆O (by omega) (hhb_jet_N idx).2.2,
      fun u hu => (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_pi fun j => (hφ_an_j j).1 u hu))
        ((hGeoJet idx).2.2.1 (u.1, φ₁ u) ⟨Metric.ball_subset_ball hrε_g_le hu.1, (hφ_mem u hu).1⟩)).congr
        (Eventually.of_forall fun p => by dsimp only; rw [(hφ1_e p).1, (hφ1_e p).2.1, (hφ1_e p).2.2]),
      fun u hu => (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_pi fun j => (hφ_an_j j).2.1 u hu))
        ((hGeoJet idx).2.2.2.1 (u.1, φ₂ u) ⟨Metric.ball_subset_ball hrε_g_le hu.1, (hφ_mem u hu).2⟩)).congr
        (Eventually.of_forall fun p => by dsimp only; rw [(hφ2_e p).1, (hφ2_e p).2.1, (hφ2_e p).2.2]),
      fun l hl => (hId 6 S6 U₆ hU₆O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hcomp_d l hl) fun w _ => by
        congr 1; funext ε; dsimp only; rw [(hφ1_e (ε, w)).1, (hφ1_e (ε, w)).2.1, (hφ1_e (ε, w)).2.2,
          (hφ2_e (ε, w)).1, (hφ2_e (ε, w)).2.1, (hφ2_e (ε, w)).2.2]⟩
  exact ⟨hhb_jet_N, hhb_v_jet⟩

private theorem d4b1_step3b_pull_F_inv
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus) (hSkyCen : T_4_2_central_sky_branch_value)
    {N D_sky D_tau D_geo D_f : ℕ}
    (hD_sky_tau : D_sky + 2 * N ≤ D_tau) (hD_sky_f : D_sky + N ≤ D_f)
    (hD_tau_geo : D_tau + N * (N + 1) + N ≤ D_geo) (hD_tau_f : D_tau ≤ D_f)
    (g₁ : ℂ → MetricField) (F₁ F₂ : ℂ → Point → Matrix Index Index ℂ)
    (γ₁ γ₂ : ℂ → Point → Point → ℂ → Point) {ρ₁ R₁ K₁ T₁ R₂ K₂ T₂ : ℝ}
    (hHF1_0 : IsHitFlowData (g₁ 0) (F₁ 0) (γ₁ 0) ρ₁ R₁ K₁ T₁)
    {rε_f ρ_f : ℝ}
    (hFdet : ∀ u ∈ ball (0 : ℂ) rε_f ×ˢ ball (0 : Fin 4 → ℂ) ρ_f,
      (F₁ u.1 (d4b1PointEquiv u.2)).det ≠ 0 ∧ (F₂ u.1 (d4b1PointEquiv u.2)).det ≠ 0)
    (hFflat : ∀ y ∈ ball (0 : Fin 4 → ℂ) ρ_f, F₁ 0 (d4b1PointEquiv y) = 1 ∧ F₂ 0 (d4b1PointEquiv y) = 1)
    (hFjet : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => F₁ u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => F₂ u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ_f) N D_f
        (fun u => F₁ u.1 (d4b1PointEquiv u.2) a b) (fun u => F₂ u.1 (d4b1PointEquiv u.2) a b))
    {rε_g b_g t_g : ℝ}
    (hGeoJet : let K₀ := min K₁ K₂
      let U9 : Set (Fin 9 → ℂ) :=
        {w | (∀ a : Fin 4, ‖w (Fin.castAdd 5 a)‖ < b_g) ∧
             (∀ a : Fin 4, ‖w (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀) ∧ ‖w 8‖ < t_g}
      let S9 : Finset (Fin 9) := {0, 1, 2, 3, 8}
      ∀ idx : Index,
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) =>
          γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx)
          (ball 0 rε_g ×ˢ U9) ∧
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) =>
          γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx)
          (ball 0 rε_g ×ˢ U9) ∧
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) =>
          deriv (γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx)
          (ball 0 rε_g ×ˢ U9) ∧
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) =>
          deriv (γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx)
          (ball 0 rε_g ×ˢ U9) ∧
        D4b1JetEq S9 U9 N D_geo
          (fun q => γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx)
          (fun q => γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx) ∧
        D4b1JetEq S9 U9 N D_geo
          (fun q => deriv (γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx)
          (fun q => deriv (γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx))
    {rε_s rPt_s R_z : ℝ} (hrε_s : 0 < rε_s) (hrPt_s : 0 < rPt_s) (hRz54 : R_z < 5 / 4)
    (hrε_f_le : rε_s ≤ rε_f) (hrε_g_le : rε_s ≤ rε_g)
    (hrPt_f_le : rPt_s ≤ ρ_f / 5) (hrPt_bg_le : rPt_s ≤ b_g / 2)
    (c : Bool × Bool)
    (hS_an1 : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)) (ball 0 rε_s ×ˢ U₆))
    (hS_an2 : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)) (ball 0 rε_s ×ˢ U₆))
    (hk_lt_K0 : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      ∀ u ∈ ball (0 : ℂ) rε_s ×ˢ U₆,
        ‖(F₁ u.1 (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))).mulVec (nullDir c (u.2 4, u.2 5))‖ < min K₁ K₂ ∧
        ‖(F₂ u.1 (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))).mulVec (nullDir c (u.2 4, u.2 5))‖ < min K₁ K₂)
    (hk_props : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      ∀ idx : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => (F₁ u.1 (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))).mulVec (nullDir c (u.2 4, u.2 5)) idx) (ball 0 rε_s ×ˢ U₆) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => (F₂ u.1 (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))).mulVec (nullDir c (u.2 4, u.2 5)) idx) (ball 0 rε_s ×ˢ U₆) ∧
        D4b1JetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N D_f
          (fun u => (F₁ u.1 (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))).mulVec (nullDir c (u.2 4, u.2 5)) idx)
          (fun u => (F₂ u.1 (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))).mulVec (nullDir c (u.2 4, u.2 5)) idx))
    (hHits : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      ∀ u ∈ ball (0 : ℂ) rε_s ×ˢ U₆,
        let w₁ := (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).1
        let w₂ := (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).1
        let s₁ := (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).2.1
        let s₂ := (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).2.1
        let τ₁ := (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).2.2
        let τ₂ := (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).2.2
        skyHits (F₁ u.1) (γ₁ u.1) T₁ R₁ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5) w₁ s₁ τ₁ ∧
        skyHits (F₂ u.1) (γ₂ u.1) T₂ R₂ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5) w₂ s₂ τ₂ ∧
        ‖τ₁‖ < t_g ∧ ‖τ₂‖ < t_g ∧ ‖hitBase c w₁‖ < ρ_f ∧ ‖hitBase c w₂‖ < ρ_f ∧ s₁ ≠ 0 ∧ s₂ ≠ 0)
    (hFlat_sky : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      ∀ w ∈ U₆,
        (skyBranch (F₁ 0) (γ₁ 0) T₁ R₁ (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) c (w 4, w 5)).2.2 = -w (Fin.castAdd 2 (finProdFinEquiv (p1Hat c.1, p1Hat c.2))) ∧
        (skyBranch (F₂ 0) (γ₂ 0) T₂ R₂ (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) c (w 4, w 5)).2.2 = -w (Fin.castAdd 2 (finProdFinEquiv (p1Hat c.1, p1Hat c.2))) ∧
        (skyBranch (F₁ 0) (γ₁ 0) T₁ R₁ (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) c (w 4, w 5)).2.1 = 1 ∧
        (skyBranch (F₂ 0) (γ₂ 0) T₂ R₂ (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) c (w 4, w 5)).2.1 = 1 ∧
        (skyBranch (F₁ 0) (γ₁ 0) T₁ R₁ (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) c (w 4, w 5)).1 =
          (skyBranch (F₂ 0) (γ₂ 0) T₂ R₂ (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) c (w 4, w 5)).1)
    (hτ_an : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).2.2) (ball 0 rε_s ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).2.2) (ball 0 rε_s ×ˢ U₆))
    (hτ_jet : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      D4b1JetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N D_tau
        (fun u => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).2.2)
        (fun u => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).2.2)) :
    let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
    let S6 : Finset (Fin 6) := {0, 1, 2, 3}
    let x6 : (Fin 6 → ℂ) → Point := fun w idx => w (Fin.castAdd 2 (finProdFinEquiv idx))
    let k₁ : ℂ × (Fin 6 → ℂ) → Point := fun u => (F₁ u.1 (x6 u.2)).mulVec (nullDir c (u.2 4, u.2 5))
    let k₂ : ℂ × (Fin 6 → ℂ) → Point := fun u => (F₂ u.1 (x6 u.2)).mulVec (nullDir c (u.2 4, u.2 5))
    let w₁ : ℂ × (Fin 6 → ℂ) → P9Pt := fun u => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (x6 u.2) c (u.2 4, u.2 5)).1
    let w₂ : ℂ × (Fin 6 → ℂ) → P9Pt := fun u => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (x6 u.2) c (u.2 4, u.2 5)).1
    let s₁ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (x6 u.2) c (u.2 4, u.2 5)).2.1
    let s₂ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (x6 u.2) c (u.2 4, u.2 5)).2.1
    let τ₁ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (x6 u.2) c (u.2 4, u.2 5)).2.2
    let τ₂ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (x6 u.2) c (u.2 4, u.2 5)).2.2
    let u₁ : ℂ × (Fin 6 → ℂ) → Point := fun u => (F₁ u.1 (hitBase c (w₁ u)))⁻¹.mulVec (deriv (γ₁ u.1 (x6 u.2) (k₁ u)) (τ₁ u))
    let u₂ : ℂ × (Fin 6 → ℂ) → Point := fun u => (F₂ u.1 (hitBase c (w₂ u)))⁻¹.mulVec (deriv (γ₂ u.1 (x6 u.2) (k₂ u)) (τ₂ u))
    (∀ idx : Index, D4b1JetEq S6 U₆ N D_sky (fun u => hitBase c (w₁ u) idx) (fun u => hitBase c (w₂ u) idx)) ∧
    (∀ a : Index, AnalyticOnNhd ℂ (fun u => u₁ u a) (ball 0 rε_s ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u => u₂ u a) (ball 0 rε_s ×ˢ U₆) ∧
      D4b1JetEq S6 U₆ N D_sky (fun u => u₁ u a) (fun u => u₂ u a)) ∧
    (∀ u ∈ ball (0 : ℂ) rε_s ×ˢ U₆,
      u₁ u = s₁ u • nullDir c (w₁ u 3, w₁ u 4) ∧ u₂ u = s₂ u • nullDir c (w₂ u 3, w₂ u 4)) := by
  let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
  have hU₆O : IsOpen U₆ := d4b1_isOpen_U6 rPt_s R_z
  let S6 : Finset (Fin 6) := {0, 1, 2, 3}
  let x6 : (Fin 6 → ℂ) → Point := fun w idx => w (Fin.castAdd 2 (finProdFinEquiv idx))
  let k₁ : ℂ × (Fin 6 → ℂ) → Point := fun u => (F₁ u.1 (x6 u.2)).mulVec (nullDir c (u.2 4, u.2 5))
  let k₂ : ℂ × (Fin 6 → ℂ) → Point := fun u => (F₂ u.1 (x6 u.2)).mulVec (nullDir c (u.2 4, u.2 5))
  let w₁ : ℂ × (Fin 6 → ℂ) → P9Pt := fun u => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (x6 u.2) c (u.2 4, u.2 5)).1
  let w₂ : ℂ × (Fin 6 → ℂ) → P9Pt := fun u => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (x6 u.2) c (u.2 4, u.2 5)).1
  let s₁ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (x6 u.2) c (u.2 4, u.2 5)).2.1
  let s₂ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (x6 u.2) c (u.2 4, u.2 5)).2.1
  let τ₁ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (x6 u.2) c (u.2 4, u.2 5)).2.2
  let τ₂ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (x6 u.2) c (u.2 4, u.2 5)).2.2
  have ⟨hhb_jet_N, hhb_v_jet⟩ := d4b1_step3b_hit_vel hCalc hEng hId hD_sky_tau hD_sky_f hD_tau_geo hD_tau_f
    F₁ F₂ γ₁ γ₂ hFflat hGeoJet hrε_s hrPt_s hrε_g_le hrPt_f_le hrPt_bg_le c
    hS_an1 hS_an2 hk_lt_K0 hk_props hHits hFlat_sky hτ_an hτ_jet
  -- Pull back `F_k` along `hitBase c w_k` (order `D_sky`, assuming `D_sky + 2 * N ≤ D_tau`)
  let hb₁ : ℂ × (Fin 6 → ℂ) → (Fin 4 → ℂ) := fun u k => hitBase c (w₁ u) (finProdFinEquiv.symm k)
  let hb₂ : ℂ × (Fin 6 → ℂ) → (Fin 4 → ℂ) := fun u k => hitBase c (w₂ u) (finProdFinEquiv.symm k)
  have hhb1_eq : ∀ u, d4b1PointEquiv (hb₁ u) = hitBase c (w₁ u) := fun u => by
    ext idx; rw [d4b1_pointEquiv_apply]; dsimp only [hb₁]; rw [Equiv.symm_apply_apply]
  have hhb2_eq : ∀ u, d4b1PointEquiv (hb₂ u) = hitBase c (w₂ u) := fun u => by
    ext idx; rw [d4b1_pointEquiv_apply]; dsimp only [hb₂]; rw [Equiv.symm_apply_apply]
  have hhb_mem : ∀ u ∈ ball (0 : ℂ) rε_s ×ˢ U₆, hb₁ u ∈ ball (0 : Fin 4 → ℂ) ρ_f ∧ hb₂ u ∈ ball (0 : Fin 4 → ℂ) ρ_f := fun u hu =>
    ⟨by rw [Metric.mem_ball, dist_zero_right, ← d4b1PointEquiv.norm_map, hhb1_eq]; exact (hHits u hu).2.2.2.2.1,
     by rw [Metric.mem_ball, dist_zero_right, ← d4b1PointEquiv.norm_map, hhb2_eq]; exact (hHits u hu).2.2.2.2.2.1⟩
  have hhb_dN : ∀ k : Fin 4, D4b1JetEq S6 U₆ N (D_sky + N) (fun u => hb₁ u k) (fun u => hb₂ u k) := fun k =>
    d4b1_jet_mono hCalc hU₆O (K₁ := D_sky + N) (by omega)
      (F₁ := fun u => hitBase c (w₁ u) (finProdFinEquiv.symm k))
      (F₂ := fun u => hitBase c (w₂ u) (finProdFinEquiv.symm k))
      (hhb_jet_N (finProdFinEquiv.symm k)).2.2
  have hFhb : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u => F₁ u.1 (hitBase c (w₁ u)) a b) (ball 0 rε_s ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u => F₂ u.1 (hitBase c (w₂ u)) a b) (ball 0 rε_s ×ˢ U₆) ∧
      D4b1JetEq S6 U₆ N D_sky (fun u => F₁ u.1 (hitBase c (w₁ u)) a b) (fun u => F₂ u.1 (hitBase c (w₂ u)) a b) := by
    intro a b
    have hF_dN := d4b1_jet_mono hCalc isOpen_ball (K₁ := D_sky + N) hD_sky_f
      (F₁ := fun q => F₁ q.1 (d4b1PointEquiv q.2) a b)
      (F₂ := fun q => F₂ q.1 (d4b1PointEquiv q.2) a b) (hFjet a b).2.2
    have hc := hEng.2.2.1.2 6 4 S6 Finset.univ U₆ (ball 0 ρ_f) rε_s N (D_sky + N) hb₁ hb₂
      (fun q => F₁ q.1 (d4b1PointEquiv q.2) a b) (fun q => F₂ q.1 (d4b1PointEquiv q.2) a b)
      hU₆O isOpen_ball hrε_s (Nat.le_add_left N _)
      (fun k => (hhb_jet_N (finProdFinEquiv.symm k)).1) (fun k => (hhb_jet_N (finProdFinEquiv.symm k)).2.1)
      hhb_mem
      (fun w hw => by ext k; dsimp only [hb₁, hb₂, w₁, w₂]; rw [(hFlat_sky w hw).2.2.2.2])
      (fun w hw hw0 k _ => by
        have hx0 : x6 w = 0 := by ext idx; exact hw0 (Fin.castAdd 2 (finProdFinEquiv idx)) (by generalize finProdFinEquiv idx = s; fin_cases s <;> decide)
        have hcen := hSkyCen (g₁ 0) (F₁ 0) (γ₁ 0) ρ₁ R₁ K₁ T₁ hHF1_0 c (w 4, w 5) (lt_trans hw.2.1 hRz54) (lt_trans hw.2.2 hRz54)
        have hw10 : w₁ (0, w) = ![0, 0, 0, w 4, w 5] := by dsimp only [w₁]; rw [hx0, hcen]
        dsimp only [hb₁]; rw [hw10]; unfold hitBase; split_ifs <;> rfl)
      hhb_dN
      (fun q hq => (hFjet a b).1 q ⟨Metric.ball_subset_ball hrε_f_le hq.1, hq.2⟩)
      (fun q hq => (hFjet a b).2.1 q ⟨Metric.ball_subset_ball hrε_f_le hq.1, hq.2⟩)
      hF_dN
    rw [Nat.add_sub_cancel] at hc
    exact ⟨fun u hu => (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_pi fun k => (hhb_jet_N _).1 u hu))
        ((hFjet a b).1 (u.1, hb₁ u) ⟨Metric.ball_subset_ball hrε_f_le hu.1, (hhb_mem u hu).1⟩)).congr
        (Eventually.of_forall fun p => by dsimp only; rw [hhb1_eq]),
      fun u hu => (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_pi fun k => (hhb_jet_N _).2.1 u hu))
        ((hFjet a b).2.1 (u.1, hb₂ u) ⟨Metric.ball_subset_ball hrε_f_le hu.1, (hhb_mem u hu).2⟩)).congr
        (Eventually.of_forall fun p => by dsimp only; rw [hhb2_eq]),
      fun l hl => (hId 6 S6 U₆ hU₆O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hc l hl) fun w _ => by
        congr 1; funext ε; dsimp only; rw [hhb1_eq, hhb2_eq]⟩
  -- Invert `F_k (hitBase c w_k)` via Engine Clause 1 (`d4b1_matrix_inv_reindex`) and multiply by `v_k`!
  let B₁ : ℂ × (Fin 6 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun u =>
    Matrix.of fun i j => F₁ u.1 (hitBase c (w₁ u)) (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
  let B₂ : ℂ × (Fin 6 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun u =>
    Matrix.of fun i j => F₂ u.1 (hitBase c (w₂ u)) (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
  have hFhb_det : ∀ u ∈ ball (0 : ℂ) rε_s ×ˢ U₆, (F₁ u.1 (hitBase c (w₁ u))).det ≠ 0 ∧ (F₂ u.1 (hitBase c (w₂ u))).det ≠ 0 := fun u hu =>
    ⟨by have h := (hFdet (u.1, hb₁ u) ⟨Metric.ball_subset_ball hrε_f_le hu.1, (hhb_mem u hu).1⟩).1; rwa [hhb1_eq] at h,
     by have h := (hFdet (u.1, hb₂ u) ⟨Metric.ball_subset_ball hrε_f_le hu.1, (hhb_mem u hu).2⟩).2; rwa [hhb2_eq] at h⟩
  have hBinv := (hEng.1 6 S6 U₆ rε_s N D_sky hU₆O hrε_s).2.2 4 B₁ B₂
    (fun i j => (hFhb _ _).1) (fun i j => (hFhb _ _).2.1)
    (fun w hw => ⟨(d4b1_matrix_inv_reindex _ (hFhb_det (0, w) ⟨Metric.mem_ball_self hrε_s, hw⟩).1).1, by
      have h1 : F₁ 0 (hitBase c (w₁ (0, w))) = 1 := by
        have h := (hFflat (hb₁ (0, w)) (hhb_mem (0, w) ⟨Metric.mem_ball_self hrε_s, hw⟩).1).1; rwa [hhb1_eq] at h
      have h2 : F₂ 0 (hitBase c (w₂ (0, w))) = 1 := by
        have h := (hFflat (hb₂ (0, w)) (hhb_mem (0, w) ⟨Metric.mem_ball_self hrε_s, hw⟩).2).2; rwa [hhb2_eq] at h
      ext i j; simp [B₁, B₂, h1, h2]⟩)
    (fun i j => (hFhb _ _).2.2)
  let u₁ : ℂ × (Fin 6 → ℂ) → Point := fun u => (F₁ u.1 (hitBase c (w₁ u)))⁻¹.mulVec (deriv (γ₁ u.1 (x6 u.2) (k₁ u)) (τ₁ u))
  let u₂ : ℂ × (Fin 6 → ℂ) → Point := fun u => (F₂ u.1 (hitBase c (w₂ u)))⁻¹.mulVec (deriv (γ₂ u.1 (x6 u.2) (k₂ u)) (τ₂ u))
  have hu_props : ∀ a : Index, AnalyticOnNhd ℂ (fun u => u₁ u a) (ball 0 rε_s ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u => u₂ u a) (ball 0 rε_s ×ˢ U₆) ∧
      D4b1JetEq S6 U₆ N D_sky (fun u => u₁ u a) (fun u => u₂ u a) := by
    have hFinv : ∀ a b : Index, AnalyticOnNhd ℂ (fun u => (F₁ u.1 (hitBase c (w₁ u)))⁻¹ a b) (ball 0 rε_s ×ˢ U₆) ∧
        AnalyticOnNhd ℂ (fun u => (F₂ u.1 (hitBase c (w₂ u)))⁻¹ a b) (ball 0 rε_s ×ˢ U₆) ∧
        D4b1JetEq S6 U₆ N D_sky (fun u => (F₁ u.1 (hitBase c (w₁ u)))⁻¹ a b) (fun u => (F₂ u.1 (hitBase c (w₂ u)))⁻¹ a b) := fun a b =>
      ⟨fun u hu => d4b1_an_matrix_inv (E := ℂ × (Fin 6 → ℂ)) (ι := Index) (A := fun v => F₁ v.1 (hitBase c (w₁ v))) (fun p q => (hFhb p q).1 u hu) (hFhb_det u hu).1 a b,
       fun u hu => d4b1_an_matrix_inv (E := ℂ × (Fin 6 → ℂ)) (ι := Index) (A := fun v => F₂ v.1 (hitBase c (w₂ v))) (fun p q => (hFhb p q).2.1 u hu) (hFhb_det u hu).2 a b,
       fun l hl => (hId 6 S6 U₆ hU₆O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hBinv (finProdFinEquiv a) (finProdFinEquiv b) l hl) fun w hw =>
         d4b1_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_s)) fun ε hε => by
           dsimp only
           rw [← (d4b1_matrix_inv_reindex _ (hFhb_det (ε, w) ⟨hε, hw⟩).1).2 a b,
               ← (d4b1_matrix_inv_reindex _ (hFhb_det (ε, w) ⟨hε, hw⟩).2).2 a b]) l⟩
    have halg := (hEng.1 6 S6 U₆ rε_s N D_sky hU₆O hrε_s).1
    intro a
    have hterm : ∀ b : Index, D4b1JetEq S6 U₆ N D_sky
        (fun u => (F₁ u.1 (hitBase c (w₁ u)))⁻¹ a b * deriv (γ₁ u.1 (x6 u.2) (k₁ u)) (τ₁ u) b)
        (fun u => (F₂ u.1 (hitBase c (w₂ u)))⁻¹ a b * deriv (γ₂ u.1 (x6 u.2) (k₂ u)) (τ₂ u) b) := fun b =>
      (halg _ _ _ _ (hFinv a b).1 (hFinv a b).2.1 (hhb_v_jet b).2.1 (hhb_v_jet b).2.2.1 (hFinv a b).2.2 (hhb_v_jet b).2.2.2).2.2
    have hsum := d4b1_jet_sum hEng hId hU₆O hrε_s Finset.univ _ _
      (fun b _ u hu => d4b1_an_mul ((hFinv a b).1 u hu) ((hhb_v_jet b).2.1 u hu))
      (fun b _ u hu => d4b1_an_mul ((hFinv a b).2.1 u hu) ((hhb_v_jet b).2.2.1 u hu)) (fun b _ => hterm b)
    exact ⟨fun u hu => d4b1_an_finset_sum Finset.univ _ fun b _ => d4b1_an_mul ((hFinv a b).1 u hu) ((hhb_v_jet b).2.1 u hu),
      fun u hu => d4b1_an_finset_sum Finset.univ _ fun b _ => d4b1_an_mul ((hFinv a b).2.1 u hu) ((hhb_v_jet b).2.2.1 u hu), hsum⟩
  have hu_eq : ∀ u ∈ ball (0 : ℂ) rε_s ×ˢ U₆,
      u₁ u = s₁ u • nullDir c (w₁ u 3, w₁ u 4) ∧ u₂ u = s₂ u • nullDir c (w₂ u 3, w₂ u 4) := fun u hu => by
    have hh := hHits u hu; have hd := hFhb_det u hu
    constructor
    · dsimp only [u₁]; rw [hh.1.2.2.2.2]; unfold canonDir hitDir
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd.1), Matrix.one_mulVec]
    · dsimp only [u₂]; rw [hh.2.1.2.2.2.2]; unfold canonDir hitDir
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd.2), Matrix.one_mulVec]
  exact ⟨fun idx => (hhb_v_jet idx).1, hu_props, hu_eq⟩

private theorem d4b1_step3b_skyBranch_readout_abs
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {N D_sky : ℕ} {U₆ : Set (Fin 6 → ℂ)} (hU₆O : IsOpen U₆) {rε_s : ℝ} (hrε_s : 0 < rε_s)
    (c : Bool × Bool)
    (w₁ w₂ : ℂ × (Fin 6 → ℂ) → P9Pt)
    (s₁ s₂ : ℂ × (Fin 6 → ℂ) → ℂ)
    (u₁ u₂ : ℂ × (Fin 6 → ℂ) → Point)
    (hhb_j : ∀ idx : Index, D4b1JetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N D_sky
      (fun u => hitBase c (w₁ u) idx) (fun u => hitBase c (w₂ u) idx))
    (hu_props : ∀ idx : Index,
      AnalyticOnNhd ℂ (fun u => u₁ u idx) (ball 0 rε_s ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u => u₂ u idx) (ball 0 rε_s ×ˢ U₆) ∧
      D4b1JetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N D_sky (fun u => u₁ u idx) (fun u => u₂ u idx))
    (hu_eq : ∀ u ∈ ball (0 : ℂ) rε_s ×ˢ U₆,
      u₁ u = s₁ u • nullDir c (w₁ u 3, w₁ u 4) ∧ u₂ u = s₂ u • nullDir c (w₂ u 3, w₂ u 4))
    (hs_ne : ∀ u ∈ ball (0 : ℂ) rε_s ×ˢ U₆, s₁ u ≠ 0 ∧ s₂ u ≠ 0)
    (hs_0 : ∀ w ∈ U₆, s₁ (0, w) = 1 ∧ s₂ (0, w) = 1) :
    ∀ q : Fin 5, D4b1JetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N D_sky (fun u => w₁ u q) (fun u => w₂ u q) := by
  let S6 : Finset (Fin 6) := {0, 1, 2, 3}
  have hs_inv_jet : D4b1JetEq S6 U₆ N D_sky (fun u => (u₁ u (p1Hat c.1, p1Hat c.2))⁻¹) (fun u => (u₂ u (p1Hat c.1, p1Hat c.2))⁻¹) :=
    (hEng.1 6 S6 U₆ rε_s N D_sky hU₆O hrε_s).2.1 _ _ (hu_props _).1 (hu_props _).2.1
      (fun w hw => by
        have h := hu_eq (0, w) ⟨Metric.mem_ball_self hrε_s, hw⟩
        have h1 : u₁ (0, w) (p1Hat c.1, p1Hat c.2) = 1 := by
          rw [congrFun h.1 (p1Hat c.1, p1Hat c.2), Pi.smul_apply, smul_eq_mul, (d4b1_nullDir_hat c _).1, mul_one, (hs_0 w hw).1]
        have h2 : u₂ (0, w) (p1Hat c.1, p1Hat c.2) = 1 := by
          rw [congrFun h.2 (p1Hat c.1, p1Hat c.2), Pi.smul_apply, smul_eq_mul, (d4b1_nullDir_hat c _).1, mul_one, (hs_0 w hw).2]
        exact ⟨by rw [h1]; exact one_ne_zero, by rw [h1, h2]⟩)
      (hu_props _).2.2
  have hu1_inv_an : AnalyticOnNhd ℂ (fun u => (u₁ u (p1Hat c.1, p1Hat c.2))⁻¹) (ball 0 rε_s ×ˢ U₆) := fun u hu =>
    d4b1_an_inv ((hu_props (p1Hat c.1, p1Hat c.2)).1 u hu) (by
      rw [congrFun (hu_eq u hu).1 (p1Hat c.1, p1Hat c.2), Pi.smul_apply, smul_eq_mul, (d4b1_nullDir_hat c _).1, mul_one]
      exact (hs_ne u hu).1)
  have hu2_inv_an : AnalyticOnNhd ℂ (fun u => (u₂ u (p1Hat c.1, p1Hat c.2))⁻¹) (ball 0 rε_s ×ˢ U₆) := fun u hu =>
    d4b1_an_inv ((hu_props (p1Hat c.1, p1Hat c.2)).2.1 u hu) (by
      rw [congrFun (hu_eq u hu).2 (p1Hat c.1, p1Hat c.2), Pi.smul_apply, smul_eq_mul, (d4b1_nullDir_hat c _).1, mul_one]
      exact (hs_ne u hu).2)
  have halg := (hEng.1 6 S6 U₆ rε_s N D_sky hU₆O hrε_s).1
  intro q; fin_cases q <;> dsimp only
  · intro l hl; refine (hId 6 S6 U₆ hU₆O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hhb_j (p1Other c.1, p1Hat c.2) l hl) fun w _ => by
      congr 1; funext ε; simp only [(d4b1_hitBase_coords c _).2.1]; rfl
  · intro l hl; refine (hId 6 S6 U₆ hU₆O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hhb_j (p1Hat c.1, p1Other c.2) l hl) fun w _ => by
      congr 1; funext ε; simp only [(d4b1_hitBase_coords c _).2.2.1]; rfl
  · intro l hl; refine (hId 6 S6 U₆ hU₆O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hhb_j (p1Other c.1, p1Other c.2) l hl) fun w _ => by
      congr 1; funext ε; simp only [(d4b1_hitBase_coords c _).2.2.2]; rfl
  · have hmul := (halg (fun u => u₁ u (p1Other c.1, p1Hat c.2)) (fun u => u₂ u (p1Other c.1, p1Hat c.2))
      (fun u => (u₁ u (p1Hat c.1, p1Hat c.2))⁻¹) (fun u => (u₂ u (p1Hat c.1, p1Hat c.2))⁻¹)
      (hu_props _).1 (hu_props _).2.1 hu1_inv_an hu2_inv_an (hu_props _).2.2 hs_inv_jet).2.2
    intro l hl
    refine (hId 6 S6 U₆ hU₆O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hmul l hl) fun w hw =>
      d4b1_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_s)) fun ε hε => by
        have h := hu_eq (ε, w) ⟨hε, hw⟩; have hs := hs_ne (ε, w) ⟨hε, hw⟩
        have e1 : u₁ (ε, w) (p1Other c.1, p1Hat c.2) * (u₁ (ε, w) (p1Hat c.1, p1Hat c.2))⁻¹ = w₁ (ε, w) 3 := by
          rw [congrFun h.1 _, congrFun h.1 _]; simp only [Pi.smul_apply, smul_eq_mul, (d4b1_nullDir_hat c _).1, (d4b1_nullDir_hat c _).2.1, mul_one]
          rw [mul_comm (s₁ (ε, w)) (w₁ (ε, w) 3), mul_assoc, mul_inv_cancel₀ hs.1, mul_one]
        have e2 : u₂ (ε, w) (p1Other c.1, p1Hat c.2) * (u₂ (ε, w) (p1Hat c.1, p1Hat c.2))⁻¹ = w₂ (ε, w) 3 := by
          rw [congrFun h.2 _, congrFun h.2 _]; simp only [Pi.smul_apply, smul_eq_mul, (d4b1_nullDir_hat c _).1, (d4b1_nullDir_hat c _).2.1, mul_one]
          rw [mul_comm (s₂ (ε, w)) (w₂ (ε, w) 3), mul_assoc, mul_inv_cancel₀ hs.2, mul_one]
        dsimp only; rw [e1, e2]; rfl) l
  · have hmul := (halg (fun u => u₁ u (p1Hat c.1, p1Other c.2)) (fun u => u₂ u (p1Hat c.1, p1Other c.2))
      (fun u => (u₁ u (p1Hat c.1, p1Hat c.2))⁻¹) (fun u => (u₂ u (p1Hat c.1, p1Hat c.2))⁻¹)
      (hu_props _).1 (hu_props _).2.1 hu1_inv_an hu2_inv_an (hu_props _).2.2 hs_inv_jet).2.2
    intro l hl
    refine (hId 6 S6 U₆ hU₆O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hmul l hl) fun w hw =>
      d4b1_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_s)) fun ε hε => by
        have h := hu_eq (ε, w) ⟨hε, hw⟩; have hs := hs_ne (ε, w) ⟨hε, hw⟩
        have e1 : u₁ (ε, w) (p1Hat c.1, p1Other c.2) * (u₁ (ε, w) (p1Hat c.1, p1Hat c.2))⁻¹ = w₁ (ε, w) 4 := by
          rw [congrFun h.1 _, congrFun h.1 _]; simp only [Pi.smul_apply, smul_eq_mul, (d4b1_nullDir_hat c _).1, (d4b1_nullDir_hat c _).2.2, mul_one]
          rw [mul_comm (s₁ (ε, w)) (w₁ (ε, w) 4), mul_assoc, mul_inv_cancel₀ hs.1, mul_one]
        have e2 : u₂ (ε, w) (p1Hat c.1, p1Other c.2) * (u₂ (ε, w) (p1Hat c.1, p1Hat c.2))⁻¹ = w₂ (ε, w) 4 := by
          rw [congrFun h.2 _, congrFun h.2 _]; simp only [Pi.smul_apply, smul_eq_mul, (d4b1_nullDir_hat c _).1, (d4b1_nullDir_hat c _).2.2, mul_one]
          rw [mul_comm (s₂ (ε, w)) (w₂ (ε, w) 4), mul_assoc, mul_inv_cancel₀ hs.2, mul_one]
        dsimp only; rw [e1, e2]; rfl) l

private theorem d4b1_step3_skyBranch
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hSkyAn : T_4_2_actual_material_sky_branch_on_small_box)
    (hSkyB : T_4_2_sky_branch)
    (hSkyEst : T_4_2_sky_branch_estimates)
    (hSkyCen : T_4_2_central_sky_branch_value)
    {N D_sky D_tau D_geo D_f : ℕ}
    (hD_sky_tau : D_sky + 2 * N ≤ D_tau)
    (hD_sky_f : D_sky + N ≤ D_f)
    (hD_tau_geo : D_tau + N * (N + 1) + N ≤ D_geo)
    (hD_tau_f : D_tau + N * (N + 1) + N ≤ D_f)
    (g₁ g₂ : ℂ → MetricField) (F₁ F₂ : ℂ → Point → Matrix Index Index ℂ)
    (γ₁ γ₂ : ℂ → Point → Point → ℂ → Point) {ρ₁ R₁ K₁ T₁ ρ₂ R₂ K₂ T₂ : ℝ}
    (hHF₁ : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g₁ ε) (F₁ ε) (γ₁ ε) ρ₁ R₁ K₁ T₁)
    (hHF₂ : ∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g₂ ε) (F₂ ε) (γ₂ ε) ρ₂ R₂ K₂ T₂)
    (hgAn : ∀ a b : Index, AnalyticAt ℂ (fun u : ℂ × Point => g₁ u.1 u.2 a b) (0, 0) ∧
      AnalyticAt ℂ (fun u : ℂ × Point => g₂ u.1 u.2 a b) (0, 0))
    {rε_f ρ_f : ℝ} (hrε_f : 0 < rε_f) (hρ_f : 0 < ρ_f)
    (hFdet : ∀ u ∈ ball (0 : ℂ) rε_f ×ˢ ball (0 : Fin 4 → ℂ) ρ_f,
      (F₁ u.1 (d4b1PointEquiv u.2)).det ≠ 0 ∧ (F₂ u.1 (d4b1PointEquiv u.2)).det ≠ 0)
    (hFflat : ∀ y ∈ ball (0 : Fin 4 → ℂ) ρ_f,
      F₁ 0 (d4b1PointEquiv y) = 1 ∧ F₂ 0 (d4b1PointEquiv y) = 1)
    (hFjet : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => F₁ u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => F₂ u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ_f) N D_f
        (fun u => F₁ u.1 (d4b1PointEquiv u.2) a b) (fun u => F₂ u.1 (d4b1PointEquiv u.2) a b))
    {rε_g b_g t_g : ℝ} (hrε_g : 0 < rε_g) (hb_g : 0 < b_g) (ht_g : 0 < t_g)
    (hGeoFlat : let K₀ := min K₁ K₂
      let U9 : Set (Fin 9 → ℂ) :=
        {w | (∀ a : Fin 4, ‖w (Fin.castAdd 5 a)‖ < b_g) ∧
             (∀ a : Fin 4, ‖w (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀) ∧ ‖w 8‖ < t_g}
      ∀ w ∈ U9,
        γ₁ 0 (d4b1PointEquiv fun a => w (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => w (Fin.castSucc (Fin.natAdd 4 a))) (w 8) =
          d4b1PointEquiv (fun a => w (Fin.castAdd 5 a)) + w 8 • d4b1PointEquiv (fun a => w (Fin.castSucc (Fin.natAdd 4 a))) ∧
        γ₂ 0 (d4b1PointEquiv fun a => w (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => w (Fin.castSucc (Fin.natAdd 4 a))) (w 8) =
          d4b1PointEquiv (fun a => w (Fin.castAdd 5 a)) + w 8 • d4b1PointEquiv (fun a => w (Fin.castSucc (Fin.natAdd 4 a))) ∧
        deriv (γ₁ 0 (d4b1PointEquiv fun a => w (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => w (Fin.castSucc (Fin.natAdd 4 a)))) (w 8) =
          d4b1PointEquiv (fun a => w (Fin.castSucc (Fin.natAdd 4 a))) ∧
        deriv (γ₂ 0 (d4b1PointEquiv fun a => w (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => w (Fin.castSucc (Fin.natAdd 4 a)))) (w 8) =
          d4b1PointEquiv (fun a => w (Fin.castSucc (Fin.natAdd 4 a))))
    (hGeoJet : let K₀ := min K₁ K₂
      let U9 : Set (Fin 9 → ℂ) :=
        {w | (∀ a : Fin 4, ‖w (Fin.castAdd 5 a)‖ < b_g) ∧
             (∀ a : Fin 4, ‖w (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀) ∧ ‖w 8‖ < t_g}
      ∀ idx : Index,
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) =>
          γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx)
          (ball 0 rε_g ×ˢ U9) ∧
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) =>
          γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx)
          (ball 0 rε_g ×ˢ U9) ∧
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) =>
          deriv (γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx)
          (ball 0 rε_g ×ˢ U9) ∧
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 9 → ℂ) =>
          deriv (γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx)
          (ball 0 rε_g ×ˢ U9) ∧
        D4b1JetEq ({0, 1, 2, 3, 8} : Finset (Fin 9)) U9 N D_geo
          (fun q => γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx)
          (fun q => γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) idx) ∧
        D4b1JetEq ({0, 1, 2, 3, 8} : Finset (Fin 9)) U9 N D_geo
          (fun q => deriv (γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx)
          (fun q => deriv (γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a)))) (q.2 8) idx)) :
    ∃ rε_s rPt_s R_z : ℝ, 0 < rε_s ∧ 0 < rPt_s ∧ 1 < R_z ∧ R_z < 5 / 4 ∧
      let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      ∀ (c : Bool × Bool) (q : Fin 5),
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
          (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁
            (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).1 q)
          (ball 0 rε_s ×ˢ U₆) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
          (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂
            (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).1 q)
          (ball 0 rε_s ×ˢ U₆) ∧
        (∀ w ∈ U₆,
          (skyBranch (F₁ 0) (γ₁ 0) T₁ R₁ (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) c (w 4, w 5)).1 q =
          (skyBranch (F₂ 0) (γ₂ 0) T₂ R₂ (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) c (w 4, w 5)).1 q) ∧
        (∀ w ∈ U₆, (∀ k : Fin 4, w (Fin.castAdd 2 k) = 0) →
          (skyBranch (F₁ 0) (γ₁ 0) T₁ R₁ (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) c (w 4, w 5)).1 q =
          (![0, 0, 0, w 4, w 5] : P9Pt) q) ∧
        D4b1JetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N D_sky
          (fun u => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁
            (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).1 q)
          (fun u => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂
            (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) c (u.2 4, u.2 5)).1 q) := by
  let K₀ := min K₁ K₂
  let U9 : Set (Fin 9 → ℂ) :=
    {w | (∀ a : Fin 4, ‖w (Fin.castAdd 5 a)‖ < b_g) ∧
         (∀ a : Fin 4, ‖w (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀) ∧ ‖w 8‖ < t_g}
  have hU9O : IsOpen U9 := by
    have h1 : IsOpen {w : Fin 9 → ℂ | ∀ a : Fin 4, ‖w (Fin.castAdd 5 a)‖ < b_g} := by
      rw [show {w : Fin 9 → ℂ | ∀ a : Fin 4, ‖w (Fin.castAdd 5 a)‖ < b_g} = ⋂ a : Fin 4, {w | ‖w (Fin.castAdd 5 a)‖ < b_g} by ext; simp]
      exact isOpen_iInter_of_finite fun a => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
    have h2 : IsOpen {w : Fin 9 → ℂ | ∀ a : Fin 4, ‖w (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀} := by
      rw [show {w : Fin 9 → ℂ | ∀ a : Fin 4, ‖w (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀} = ⋂ a : Fin 4, {w | ‖w (Fin.castSucc (Fin.natAdd 4 a))‖ < K₀} by ext; simp]
      exact isOpen_iInter_of_finite fun a => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
    exact h1.inter (h2.inter (isOpen_lt (continuous_norm.comp (continuous_apply 8)) continuous_const))
  obtain ⟨a₁, r₁, ha₁, hr₁, hAnS₁⟩ := hSkyAn g₁ F₁ γ₁ hHF₁ (fun a b => (hgAn a b).1)
  obtain ⟨a₂, r₂, ha₂, hr₂, hAnS₂⟩ := hSkyAn g₂ F₂ γ₂ hHF₂ (fun a b => (hgAn a b).2)
  obtain ⟨rε_h, hrε_h, hHFb⟩ := Metric.eventually_nhds_iff_ball.mp (hHF₁.and hHF₂)
  have hHF1_0 := hHF₁.self_of_nhds
  have hHF2_0 := hHF₂.self_of_nhds
  -- Lower bound `K₀ > (19/16)^2 > (9/8)^2` from `hSkyEst` at `ε = 0, x = 0, z = (19/16, 19/16)`!
  have hK₀_gt : (9 / 8 : ℝ) ^ 2 < K₀ := by
    have h1 := (hSkyEst (g₁ 0) (F₁ 0) (γ₁ 0) ρ₁ R₁ K₁ T₁ R₁ T₁ hHF1_0 hHF1_0.1 le_rfl hHF1_0.2.1 le_rfl
      0 (false, false) ((19 / 16 : ℂ), (19 / 16 : ℂ)) (by simpa using div_pos hHF1_0.1 (by norm_num : (0 : ℝ) < 5))
      (by norm_num) (by norm_num)).2.1
    have h2 := (hSkyEst (g₂ 0) (F₂ 0) (γ₂ 0) ρ₂ R₂ K₂ T₂ R₂ T₂ hHF2_0 hHF2_0.1 le_rfl hHF2_0.2.1 le_rfl
      0 (false, false) ((19 / 16 : ℂ), (19 / 16 : ℂ)) (by simpa using div_pos hHF2_0.1 (by norm_num : (0 : ℝ) < 5))
      (by norm_num) (by norm_num)).2.1
    have hF10 : F₁ 0 0 = 1 := by simpa using (hFflat 0 (Metric.mem_ball_self hρ_f)).1
    have hF20 : F₂ 0 0 = 1 := by simpa using (hFflat 0 (Metric.mem_ball_self hρ_f)).2
    rw [hF10, Matrix.one_mulVec] at h1; rw [hF20, Matrix.one_mulVec] at h2
    have hnorm : (9 / 8 : ℝ) ^ 2 < ‖nullDir (false, false) ((19 / 16 : ℂ), (19 / 16 : ℂ))‖ := by
      have hge := norm_le_pi_norm (nullDir (false, false) ((19 / 16 : ℂ), (19 / 16 : ℂ))) (1, 1)
      have hval : ‖nullDir (false, false) ((19 / 16 : ℂ), (19 / 16 : ℂ)) (1, 1)‖ = (19 / 16 : ℝ) ^ 2 := by
        simp [nullDir, p1Spinor, p1Hat]; norm_num
      rw [hval] at hge; nlinarith
    exact lt_min (lt_trans hnorm h1) (lt_trans hnorm h2)
  -- Since `F_k (0, 0) = 1`, on a small ball `ball 0 rε_k ×ˢ ball 0 ρ_k` we have `‖(F_k - 1)‖ < δ_F` so `‖F_k.mulVec (nullDir c z)‖ < K₀` for `‖z‖ < 9/8`!
  let δ_F : ℝ := (K₀ - (9 / 8 : ℝ) ^ 2) / (4 * (9 / 8 : ℝ) ^ 2 + 1)
  have hδF_pos : 0 < δ_F := div_pos (sub_pos.mpr hK₀_gt) (by positivity)
  have hF_close : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
      ∀ a b : Index, ‖F₁ u.1 (d4b1PointEquiv u.2) a b - (1 : Matrix Index Index ℂ) a b‖ < δ_F ∧
        ‖F₂ u.1 (d4b1PointEquiv u.2) a b - (1 : Matrix Index Index ℂ) a b‖ < δ_F := by
    refine Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => ?_
    have h1 := ((hFjet a b).1 (0, 0) ⟨Metric.mem_ball_self hrε_f, Metric.mem_ball_self hρ_f⟩).continuousAt
    have h2 := ((hFjet a b).2.1 (0, 0) ⟨Metric.mem_ball_self hrε_f, Metric.mem_ball_self hρ_f⟩).continuousAt
    have h10 : F₁ 0 (d4b1PointEquiv 0) a b = (1 : Matrix Index Index ℂ) a b := congrFun (congrFun (hFflat 0 (Metric.mem_ball_self hρ_f)).1 a) b
    have h20 : F₂ 0 (d4b1PointEquiv 0) a b = (1 : Matrix Index Index ℂ) a b := congrFun (congrFun (hFflat 0 (Metric.mem_ball_self hρ_f)).2 a) b
    have hb1 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
        ‖F₁ u.1 (d4b1PointEquiv u.2) a b - (1 : Matrix Index Index ℂ) a b‖ < δ_F :=
      Filter.Eventually.mono (h1.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [h10]; exact Metric.mem_ball_self hδF_pos)))
        fun u hu => by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hb2 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
        ‖F₂ u.1 (d4b1PointEquiv u.2) a b - (1 : Matrix Index Index ℂ) a b‖ < δ_F :=
      Filter.Eventually.mono (h2.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [h20]; exact Metric.mem_ball_self hδF_pos)))
        fun u hu => by simpa [Metric.mem_ball, dist_eq_norm] using hu
    exact hb1.and hb2
  obtain ⟨η_F, hη_F, hFcb⟩ := Metric.eventually_nhds_iff_ball.mp hF_close
  let R_z : ℝ := 9 / 8
  have h1Rz : 1 < R_z := by norm_num [R_z]
  have hRz54 : R_z < 5 / 4 := by norm_num [R_z]
  let rε_s : ℝ := min η_F (min rε_f (min rε_g (min rε_h (min a₁ a₂))))
  let rPt_s : ℝ := min η_F (min (ρ_f / 5) (min (b_g / 2) (min (t_g * 15 / 64)
    (min (min R₁ R₂ / 5) (min r₁ r₂ / 5)))))
  have hrε_s : 0 < rε_s := lt_min hη_F (lt_min hrε_f (lt_min hrε_g (lt_min hrε_h (lt_min ha₁ ha₂))))
  have hrPt_s : 0 < rPt_s := lt_min hη_F (lt_min (div_pos hρ_f (by norm_num))
    (lt_min (half_pos hb_g) (lt_min (by positivity)
      (lt_min (div_pos (lt_min hHF1_0.1 hHF2_0.1) (by norm_num)) (div_pos (lt_min hr₁ hr₂) (by norm_num))))))
  let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
  have hU₆O : IsOpen U₆ := d4b1_isOpen_U6 rPt_s R_z
  let S6 : Finset (Fin 6) := {0, 1, 2, 3}
  have hrε_f_le : rε_s ≤ rε_f := le_trans (min_le_right _ _) (min_le_left _ _)
  have hrε_g_le : rε_s ≤ rε_g := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hrε_h_le : rε_s ≤ rε_h := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hrε_a1_le : rε_s ≤ a₁ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hrε_a2_le : rε_s ≤ a₂ := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hrPt_f_le : rPt_s ≤ ρ_f / 5 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hrPt_bg_le : rPt_s ≤ b_g / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hrPt_tg_le : rPt_s ≤ t_g * 15 / 64 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hrPt_R_le : rPt_s ≤ min R₁ R₂ / 5 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hrPt_r_le : rPt_s ≤ min r₁ r₂ / 5 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  refine ⟨rε_s, rPt_s, R_z, hrε_s, hrPt_s, h1Rz, hRz54, fun c => ?_⟩
  -- For a fixed spin chart `c`, analyze `skyBranch` on `ball 0 rε_s ×ˢ U₆`!
  let x6 : (Fin 6 → ℂ) → Point := fun w idx => w (Fin.castAdd 2 (finProdFinEquiv idx))
  have hx6_norm : ∀ w ∈ U₆, ‖x6 w‖ < rPt_s := fun w hw => by
    rw [pi_norm_lt_iff hrPt_s]; intro idx; exact hw.1 (finProdFinEquiv idx)
  -- Analyticity of `skyBranch` (`w, s, τ`) on `ball 0 rε_s ×ˢ U₆`
  let embS : ℂ × (Fin 6 → ℂ) →L[ℂ] MaterialSkyParameter ℂ :=
    (ContinuousLinearMap.fst ℂ _ _).prod
      ((ContinuousLinearMap.pi fun idx : Index =>
          (ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd 2 (finProdFinEquiv idx))).comp (ContinuousLinearMap.snd ℂ _ _)).prod
        (((ContinuousLinearMap.proj (R := ℂ) (4 : Fin 6)).comp (ContinuousLinearMap.snd ℂ _ _)).prod
         ((ContinuousLinearMap.proj (R := ℂ) (5 : Fin 6)).comp (ContinuousLinearMap.snd ℂ _ _))))
  have hS_an1 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (x6 u.2) c (u.2 4, u.2 5)) (ball 0 rε_s ×ˢ U₆) := fun u hu => by
    have hm : embS u ∈ materialSkyDomain (ball 0 a₁) r₁ :=
      ⟨Metric.ball_subset_ball hrε_a1_le hu.1,
       lt_of_lt_of_le (hx6_norm u.2 hu.2) (le_trans hrPt_r_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))),
       lt_trans hu.2.2.1 hRz54, lt_trans hu.2.2.2 hRz54⟩
    exact (hAnS₁ c (embS u) hm).comp (embS.analyticAt u)
  have hS_an2 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (x6 u.2) c (u.2 4, u.2 5)) (ball 0 rε_s ×ˢ U₆) := fun u hu => by
    have hm : embS u ∈ materialSkyDomain (ball 0 a₂) r₂ :=
      ⟨Metric.ball_subset_ball hrε_a2_le hu.1,
       lt_of_lt_of_le (hx6_norm u.2 hu.2) (le_trans hrPt_r_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))),
       lt_trans hu.2.2.1 hRz54, lt_trans hu.2.2.2 hRz54⟩
    exact (hAnS₂ c (embS u) hm).comp (embS.analyticAt u)
  -- Null launch velocity `k_k(ε, w) = (F_k ε (x6 w)).mulVec (nullDir c (w 4, w 5))`
  let k₁ : ℂ × (Fin 6 → ℂ) → Point := fun u => (F₁ u.1 (x6 u.2)).mulVec (nullDir c (u.2 4, u.2 5))
  let k₂ : ℂ × (Fin 6 → ℂ) → Point := fun u => (F₂ u.1 (x6 u.2)).mulVec (nullDir c (u.2 4, u.2 5))
  have hnull_le : ∀ w ∈ U₆, ‖nullDir c (w 4, w 5)‖ ≤ R_z ^ 2 := fun w hw => by
    rw [pi_norm_le_iff_of_nonneg (sq_nonneg R_z)]; intro p
    have h1 : ‖p1Spinor c.1 (w 4) p.1‖ ≤ R_z := by
      unfold p1Spinor; split_ifs
      · simpa using le_of_lt h1Rz
      · exact le_of_lt hw.2.1
    have h2 : ‖p1Spinor c.2 (w 5) p.2‖ ≤ R_z := by
      unfold p1Spinor; split_ifs
      · simpa using le_of_lt h1Rz
      · exact le_of_lt hw.2.2
    rw [nullDir, norm_mul, sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (le_of_lt (lt_trans zero_lt_one h1Rz))
  have hk_lt_K0 : ∀ u ∈ ball (0 : ℂ) rε_s ×ˢ U₆, ‖k₁ u‖ < K₀ ∧ ‖k₂ u‖ < K₀ := by
    intro u hu
    have hF := hFcb (u.1, fun k => u.2 (Fin.castAdd 2 k)) (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_left _ _), ?_⟩
      rw [dist_zero_right, pi_norm_lt_iff hη_F]; intro k
      exact lt_of_lt_of_le (hu.2.1 k) (min_le_left _ _))
    have hnd := hnull_le u.2 hu.2
    have hbound_one : ∀ (M : Matrix Index Index ℂ), (∀ a b, ‖M a b - (1 : Matrix Index Index ℂ) a b‖ < δ_F) →
        ‖M.mulVec (nullDir c (u.2 4, u.2 5))‖ < K₀ := fun M hM => by
      rw [pi_norm_lt_iff (lt_trans (by positivity : (0 : ℝ) < (9 / 8 : ℝ) ^ 2) hK₀_gt)]
      intro a
      have hdiff : M.mulVec (nullDir c (u.2 4, u.2 5)) a =
          nullDir c (u.2 4, u.2 5) a + ∑ b : Index, (M a b - (1 : Matrix Index Index ℂ) a b) * nullDir c (u.2 4, u.2 5) b := by
        simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
      rw [hdiff]
      have h1 : ‖nullDir c (u.2 4, u.2 5) a‖ ≤ R_z ^ 2 := le_trans (norm_le_pi_norm _ a) hnd
      have h2 : ‖∑ b : Index, (M a b - (1 : Matrix Index Index ℂ) a b) * nullDir c (u.2 4, u.2 5) b‖ ≤ 4 * δ_F * R_z ^ 2 := by
        calc ‖∑ b : Index, (M a b - (1 : Matrix Index Index ℂ) a b) * nullDir c (u.2 4, u.2 5) b‖
            ≤ ∑ b : Index, ‖(M a b - (1 : Matrix Index Index ℂ) a b) * nullDir c (u.2 4, u.2 5) b‖ := norm_sum_le _ _
          _ ≤ ∑ _b : Index, (δ_F * R_z ^ 2) := Finset.sum_le_sum fun b _ => by
                rw [norm_mul]; exact mul_le_mul (le_of_lt (hM a b)) (le_trans (norm_le_pi_norm _ b) hnd) (norm_nonneg _) (le_of_lt hδF_pos)
          _ = 4 * δ_F * R_z ^ 2 := by simp [Fintype.card_prod]; ring
      have h3 : 4 * δ_F * R_z ^ 2 < K₀ - R_z ^ 2 := by
        dsimp only [δ_F, R_z]
        have hden : (0 : ℝ) < 4 * (9 / 8 : ℝ) ^ 2 + 1 := by positivity
        rw [show 4 * ((K₀ - (9 / 8) ^ 2) / (4 * (9 / 8) ^ 2 + 1)) * (9 / 8) ^ 2 =
            (K₀ - (9 / 8) ^ 2) * ((4 * (9 / 8) ^ 2) / (4 * (9 / 8) ^ 2 + 1)) by ring]
        have hfrac : (4 * (9 / 8 : ℝ) ^ 2) / (4 * (9 / 8 : ℝ) ^ 2 + 1) < 1 := (div_lt_one hden).mpr (by linarith)
        nlinarith [hK₀_gt]
      calc ‖nullDir c (u.2 4, u.2 5) a + ∑ b : Index, (M a b - (1 : Matrix Index Index ℂ) a b) * nullDir c (u.2 4, u.2 5) b‖
          ≤ ‖nullDir c (u.2 4, u.2 5) a‖ + ‖∑ b : Index, (M a b - (1 : Matrix Index Index ℂ) a b) * nullDir c (u.2 4, u.2 5) b‖ := norm_add_le _ _
        _ < K₀ := by linarith
    exact ⟨hbound_one _ fun a b => (hF a b).1, hbound_one _ fun a b => (hF a b).2⟩
  -- `k_k` analyticity & `(N, D_f)` jets on `ball 0 rε_s ×ˢ U₆`
  have hk_props : ∀ idx : Index,
      AnalyticOnNhd ℂ (fun u => k₁ u idx) (ball 0 rε_s ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u => k₂ u idx) (ball 0 rε_s ×ˢ U₆) ∧
      D4b1JetEq S6 U₆ N D_f (fun u => k₁ u idx) (fun u => k₂ u idx) := by
    let pr4 : (Fin 6 → ℂ) → (Fin 4 → ℂ) := fun w k => w (Fin.castAdd 2 k)
    have hpr4_mem : MapsTo pr4 U₆ (ball (0 : Fin 4 → ℂ) ρ_f) := fun w hw => by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hρ_f]
      intro k; exact lt_of_lt_of_le (hw.1 k) (le_trans hrPt_f_le (by linarith))
    have hF_pull : ∀ a b : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => F₁ u.1 (x6 u.2) a b) (ball 0 rε_s ×ˢ U₆) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => F₂ u.1 (x6 u.2) a b) (ball 0 rε_s ×ˢ U₆) ∧
        D4b1JetEq S6 U₆ N D_f (fun u => F₁ u.1 (x6 u.2) a b) (fun u => F₂ u.1 (x6 u.2) a b) := fun a b =>
      ⟨fun u hu => d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_pi fun k => d4b1_an_comp_of analyticAt_snd (d4b1_an_proj (Fin.castAdd 2 k) u.2)))
          ((hFjet a b).1 (u.1, pr4 u.2) ⟨Metric.ball_subset_ball hrε_f_le hu.1, hpr4_mem hu.2⟩),
       fun u hu => d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_pi fun k => d4b1_an_comp_of analyticAt_snd (d4b1_an_proj (Fin.castAdd 2 k) u.2)))
          ((hFjet a b).2.1 (u.1, pr4 u.2) ⟨Metric.ball_subset_ball hrε_f_le hu.1, hpr4_mem hu.2⟩),
       fun l hl => hEng.2.2.1.1 6 4 S6 Finset.univ U₆ (ball 0 ρ_f) pr4 (D_f + 1) _ hU₆O isOpen_ball
          (fun k w _ => d4b1_an_proj (Fin.castAdd 2 k) w) hpr4_mem
          (fun w _ hw0 k _ => hw0 (Fin.castAdd 2 k) (by fin_cases k <;> decide))
          ((hFjet a b).2.2 l hl)⟩
    have hnd_an : ∀ b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => nullDir c (u.2 4, u.2 5) b) (ball 0 rε_s ×ˢ U₆) := fun b u _ => by
      have ha1 : AnalyticAt ℂ (fun q : ℂ × (Fin 6 → ℂ) => p1Spinor c.1 (q.2 4) b.1) u := by
        unfold p1Spinor; split_ifs
        · exact analyticAt_const
        · exact d4b1_an_comp_of analyticAt_snd (d4b1_an_proj 4 u.2)
      have ha2 : AnalyticAt ℂ (fun q : ℂ × (Fin 6 → ℂ) => p1Spinor c.2 (q.2 5) b.2) u := by
        unfold p1Spinor; split_ifs
        · exact analyticAt_const
        · exact d4b1_an_comp_of analyticAt_snd (d4b1_an_proj 5 u.2)
      exact d4b1_an_mul ha1 ha2
    have halg := (hEng.1 6 S6 U₆ rε_s N D_f hU₆O hrε_s).1
    intro idx
    have hterm : ∀ b : Index, D4b1JetEq S6 U₆ N D_f
        (fun u => F₁ u.1 (x6 u.2) idx b * nullDir c (u.2 4, u.2 5) b)
        (fun u => F₂ u.1 (x6 u.2) idx b * nullDir c (u.2 4, u.2 5) b) := fun b =>
      (halg _ _ _ _ (hF_pull idx b).1 (hF_pull idx b).2.1 (hnd_an b) (hnd_an b)
        (hF_pull idx b).2.2 (fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hU₆O _)).2.2
    have hsum := d4b1_jet_sum hEng hId hU₆O hrε_s Finset.univ _ _
      (fun b _ u hu => d4b1_an_mul ((hF_pull idx b).1 u hu) (hnd_an b u hu))
      (fun b _ u hu => d4b1_an_mul ((hF_pull idx b).2.1 u hu) (hnd_an b u hu))
      (fun b _ => hterm b)
    exact ⟨fun u hu => d4b1_an_finset_sum Finset.univ _ fun b _ => d4b1_an_mul ((hF_pull idx b).1 u hu) (hnd_an b u hu),
      fun u hu => d4b1_an_finset_sum Finset.univ _ fun b _ => d4b1_an_mul ((hF_pull idx b).2.1 u hu) (hnd_an b u hu),
      hsum⟩
  -- SkyHits on `ball 0 rε_s ×ˢ U₆`, plus `τ_k`, `w_k`, `s_k` estimates and flat `ε = 0` values!
  let w₁ : ℂ × (Fin 6 → ℂ) → P9Pt := fun u => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (x6 u.2) c (u.2 4, u.2 5)).1
  let w₂ : ℂ × (Fin 6 → ℂ) → P9Pt := fun u => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (x6 u.2) c (u.2 4, u.2 5)).1
  let s₁ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (x6 u.2) c (u.2 4, u.2 5)).2.1
  let s₂ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (x6 u.2) c (u.2 4, u.2 5)).2.1
  let τ₁ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₁ u.1) (γ₁ u.1) T₁ R₁ (x6 u.2) c (u.2 4, u.2 5)).2.2
  let τ₂ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => (skyBranch (F₂ u.1) (γ₂ u.1) T₂ R₂ (x6 u.2) c (u.2 4, u.2 5)).2.2
  have hHits : ∀ u ∈ ball (0 : ℂ) rε_s ×ˢ U₆,
      skyHits (F₁ u.1) (γ₁ u.1) T₁ R₁ (x6 u.2) c (u.2 4, u.2 5) (w₁ u) (s₁ u) (τ₁ u) ∧
      skyHits (F₂ u.1) (γ₂ u.1) T₂ R₂ (x6 u.2) c (u.2 4, u.2 5) (w₂ u) (s₂ u) (τ₂ u) ∧
      ‖τ₁ u‖ < t_g ∧ ‖τ₂ u‖ < t_g ∧ ‖hitBase c (w₁ u)‖ < ρ_f ∧ ‖hitBase c (w₂ u)‖ < ρ_f ∧
      s₁ u ≠ 0 ∧ s₂ u ≠ 0 := by
    intro u hu
    have hHF := hHFb u.1 (Metric.ball_subset_ball hrε_h_le hu.1)
    have hx_lt := hx6_norm u.2 hu.2
    have hxR1 : ‖x6 u.2‖ < R₁ / 5 := lt_of_lt_of_le hx_lt (le_trans hrPt_R_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
    have hxR2 : ‖x6 u.2‖ < R₂ / 5 := lt_of_lt_of_le hx_lt (le_trans hrPt_R_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
    have hz1 : ‖u.2 4‖ < 5 / 4 := lt_trans hu.2.2.1 hRz54
    have hz2 : ‖u.2 5‖ < 5 / 4 := lt_trans hu.2.2.2 hRz54
    have hh1 := ((hSkyB (g₁ u.1) (F₁ u.1) (γ₁ u.1) ρ₁ R₁ K₁ T₁ R₁ T₁ hHF.1 hHF.1.1 le_rfl hHF.1.2.1 le_rfl).1
      (x6 u.2) c (u.2 4, u.2 5) hxR1 hz1 hz2).1
    have hh2 := ((hSkyB (g₂ u.1) (F₂ u.1) (γ₂ u.1) ρ₂ R₂ K₂ T₂ R₂ T₂ hHF.2 hHF.2.1 le_rfl hHF.2.2.1 le_rfl).1
      (x6 u.2) c (u.2 4, u.2 5) hxR2 hz1 hz2).1
    have he1 := (hSkyEst (g₁ u.1) (F₁ u.1) (γ₁ u.1) ρ₁ R₁ K₁ T₁ R₁ T₁ hHF.1 hHF.1.1 le_rfl hHF.1.2.1 le_rfl
      (x6 u.2) c (u.2 4, u.2 5) hxR1 hz1 hz2).2.2.2 _ _ _ hh1
    have he2 := (hSkyEst (g₂ u.1) (F₂ u.1) (γ₂ u.1) ρ₂ R₂ K₂ T₂ R₂ T₂ hHF.2 hHF.2.1 le_rfl hHF.2.2.1 le_rfl
      (x6 u.2) c (u.2 4, u.2 5) hxR2 hz1 hz2).2.2.2 _ _ _ hh2
    refine ⟨hh1, hh2, ?_, ?_, ?_, ?_, hh1.2.1, hh2.2.1⟩
    · have hlt_tg : ‖x6 u.2‖ < t_g * 15 / 64 := lt_of_lt_of_le (hx6_norm u.2 hu.2) hrPt_tg_le
      calc ‖τ₁ u‖ ≤ 32 / 15 * ‖x6 u.2‖ := he1.1
        _ < 32 / 15 * (t_g * 15 / 64) := mul_lt_mul_of_pos_left hlt_tg (by norm_num)
        _ < t_g := by linarith
    · have hlt_tg : ‖x6 u.2‖ < t_g * 15 / 64 := lt_of_lt_of_le (hx6_norm u.2 hu.2) hrPt_tg_le
      calc ‖τ₂ u‖ ≤ 32 / 15 * ‖x6 u.2‖ := he2.1
        _ < 32 / 15 * (t_g * 15 / 64) := mul_lt_mul_of_pos_left hlt_tg (by norm_num)
        _ < t_g := by linarith
    · have hlt_f : ‖x6 u.2‖ < ρ_f / 5 := lt_of_lt_of_le (hx6_norm u.2 hu.2) hrPt_f_le
      calc ‖hitBase c (w₁ u)‖ ≤ 9 / 2 * ‖x6 u.2‖ := he1.2.1
        _ < 9 / 2 * (ρ_f / 5) := mul_lt_mul_of_pos_left hlt_f (by norm_num)
        _ < ρ_f := by linarith
    · have hlt_f : ‖x6 u.2‖ < ρ_f / 5 := lt_of_lt_of_le (hx6_norm u.2 hu.2) hrPt_f_le
      calc ‖hitBase c (w₂ u)‖ ≤ 9 / 2 * ‖x6 u.2‖ := he2.2.1
        _ < 9 / 2 * (ρ_f / 5) := mul_lt_mul_of_pos_left hlt_f (by norm_num)
        _ < ρ_f := by linarith
  -- Flat slice `ε = 0`: compute `τ_k(0, w), w_k(0, w), s_k(0, w)` explicitly!
  have hFlat_sky : ∀ w ∈ U₆,
      τ₁ (0, w) = -x6 w (p1Hat c.1, p1Hat c.2) ∧ τ₂ (0, w) = -x6 w (p1Hat c.1, p1Hat c.2) ∧
      s₁ (0, w) = 1 ∧ s₂ (0, w) = 1 ∧ w₁ (0, w) = w₂ (0, w) := by
    intro w hw
    have hh := hHits (0, w) ⟨Metric.mem_ball_self hrε_s, hw⟩
    have hx_f : d4b1PointEquiv.symm (x6 w) ∈ ball (0 : Fin 4 → ℂ) ρ_f := by
      rw [Metric.mem_ball, dist_zero_right, d4b1PointEquiv.symm.norm_map]
      exact lt_of_lt_of_le (hx6_norm w hw) (le_trans hrPt_f_le (by linarith))
    have hF1 : F₁ 0 (x6 w) = 1 := by simpa using (hFflat _ hx_f).1
    have hF2 : F₂ 0 (x6 w) = 1 := by simpa using (hFflat _ hx_f).2
    have hF1_hb : F₁ 0 (hitBase c (w₁ (0, w))) = 1 := by
      simpa using (hFflat (d4b1PointEquiv.symm (hitBase c (w₁ (0, w))))
        (by rw [Metric.mem_ball, dist_zero_right, d4b1PointEquiv.symm.norm_map]; exact hh.2.2.2.2.1)).1
    have hF2_hb : F₂ 0 (hitBase c (w₂ (0, w))) = 1 := by
      simpa using (hFflat (d4b1PointEquiv.symm (hitBase c (w₂ (0, w))))
        (by rw [Metric.mem_ball, dist_zero_right, d4b1PointEquiv.symm.norm_map]; exact hh.2.2.2.2.2.1)).2
    let v8 : Fin 8 → ℂ := Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k)) (d4b1PointEquiv.symm (nullDir c (w 4, w 5)))
    have hq_in : ∀ τ : ℂ, ‖τ‖ < t_g → Fin.snoc (α := fun _ => ℂ) v8 τ ∈ U9 := fun τ hτ => by
      refine ⟨fun a => ?_, fun a => ?_, by
        change ‖Fin.snoc (α := fun _ => ℂ) v8 τ (Fin.last 8)‖ < t_g; rw [Fin.snoc_last]; exact hτ⟩
      · have : Fin.snoc (α := fun _ => ℂ) v8 τ (Fin.castAdd 5 a) = w (Fin.castAdd 2 a) := by
          rw [show Fin.castAdd 5 a = Fin.castSucc (Fin.castAdd 4 a) from rfl, Fin.snoc_castSucc]; exact Fin.append_left _ _ a
        rw [this]; exact lt_of_lt_of_le (hw.1 a) (le_trans hrPt_bg_le (by linarith))
      · rw [Fin.snoc_castSucc]; dsimp only [v8]; rw [Fin.append_right, d4b1_pointEquiv_symm_apply]
        exact lt_of_le_of_lt (norm_le_pi_norm (nullDir c (w 4, w 5)) (finProdFinEquiv.symm a)) (lt_of_le_of_lt (hnull_le w hw) hK₀_gt)
    have hflat_g1 := hGeoFlat _ (hq_in (τ₁ (0, w)) hh.2.2.1)
    have hflat_g2 := hGeoFlat _ (hq_in (τ₂ (0, w)) hh.2.2.2.1)
    have hxe : ∀ τ : ℂ, d4b1PointEquiv (fun a => Fin.snoc (α := fun _ => ℂ) v8 τ (Fin.castAdd 5 a)) = x6 w := fun τ => by
      ext idx; rw [d4b1_pointEquiv_apply, show Fin.castAdd 5 (finProdFinEquiv idx) = Fin.castSucc (Fin.castAdd 4 (finProdFinEquiv idx)) from rfl,
        Fin.snoc_castSucc]; dsimp only [v8]; rw [Fin.append_left]
    have hke : ∀ τ : ℂ, d4b1PointEquiv (fun a => Fin.snoc (α := fun _ => ℂ) v8 τ (Fin.castSucc (Fin.natAdd 4 a))) = nullDir c (w 4, w 5) := fun τ => by
      ext idx; rw [d4b1_pointEquiv_apply, Fin.snoc_castSucc]; dsimp only [v8]; rw [Fin.append_right, d4b1_pointEquiv_symm_apply, Equiv.symm_apply_apply]
    have hsn8 : ∀ τ : ℂ, Fin.snoc (α := fun _ => ℂ) v8 τ (8 : Fin 9) = τ := fun τ => by
      change Fin.snoc (α := fun _ => ℂ) v8 τ (Fin.last 8) = τ; exact Fin.snoc_last (α := fun _ => ℂ) τ v8
    have hγ1_eq : γ₁ 0 (x6 w) (nullDir c (w 4, w 5)) (τ₁ (0, w)) = x6 w + τ₁ (0, w) • nullDir c (w 4, w 5) := by
      have h := hflat_g1.1; rw [hxe, hke, hsn8] at h; exact h
    have hγ2_eq : γ₂ 0 (x6 w) (nullDir c (w 4, w 5)) (τ₂ (0, w)) = x6 w + τ₂ (0, w) • nullDir c (w 4, w 5) := by
      have h := hflat_g2.2.1; rw [hxe, hke, hsn8] at h; exact h
    have hd1_eq : deriv (γ₁ 0 (x6 w) (nullDir c (w 4, w 5))) (τ₁ (0, w)) = nullDir c (w 4, w 5) := by
      have h := hflat_g1.2.2.1; rw [hxe, hke, hsn8] at h; exact h
    have hd2_eq : deriv (γ₂ 0 (x6 w) (nullDir c (w 4, w 5))) (τ₂ (0, w)) = nullDir c (w 4, w 5) := by
      have h := hflat_g2.2.2.2; rw [hxe, hke, hsn8] at h; exact h
    have hhit1 := hh.1.2.2; have hhit2 := hh.2.1.2.2
    dsimp only at hhit1 hhit2
    rw [hF1, Matrix.one_mulVec] at hhit1
    unfold canonHitAt at hhit1
    rw [hγ1_eq, hd1_eq] at hhit1
    rw [hF2, Matrix.one_mulVec] at hhit2
    unfold canonHitAt at hhit2
    rw [hγ2_eq, hd2_eq] at hhit2
    have hτ1 : τ₁ (0, w) = -x6 w (p1Hat c.1, p1Hat c.2) := by
      have := congrFun hhit1.2.1 (p1Hat c.1, p1Hat c.2)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (d4b1_nullDir_hat c _).1, mul_one, (d4b1_hitBase_coords c _).1] at this
      exact eq_neg_of_add_eq_zero_right this
    have hτ2 : τ₂ (0, w) = -x6 w (p1Hat c.1, p1Hat c.2) := by
      have := congrFun hhit2.2.1 (p1Hat c.1, p1Hat c.2)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (d4b1_nullDir_hat c _).1, mul_one, (d4b1_hitBase_coords c _).1] at this
      exact eq_neg_of_add_eq_zero_right this
    have hcd1 : canonDir (F₁ 0) c (w₁ (0, w)) = nullDir c (w₁ (0, w) 3, w₁ (0, w) 4) := by
      simp [canonDir, hitDir, hF1_hb]
    have hcd2 : canonDir (F₂ 0) c (w₂ (0, w)) = nullDir c (w₂ (0, w) 3, w₂ (0, w) 4) := by
      simp [canonDir, hitDir, hF2_hb]
    have hs1 : s₁ (0, w) = 1 := by
      have := congrFun hhit1.2.2 (p1Hat c.1, p1Hat c.2)
      rw [hcd1] at this; simp only [Pi.smul_apply, smul_eq_mul, (d4b1_nullDir_hat c _).1, mul_one] at this; exact this.symm
    have hs2 : s₂ (0, w) = 1 := by
      have := congrFun hhit2.2.2 (p1Hat c.1, p1Hat c.2)
      rw [hcd2] at this; simp only [Pi.smul_apply, smul_eq_mul, (d4b1_nullDir_hat c _).1, mul_one] at this; exact this.symm
    have hw_eq : w₁ (0, w) = w₂ (0, w) := by
      ext q; fin_cases q <;> dsimp only
      · change w₁ (0, w) 0 = w₂ (0, w) 0
        have e1 := congrFun hhit1.2.1 (p1Other c.1, p1Hat c.2)
        have e2 := congrFun hhit2.2.1 (p1Other c.1, p1Hat c.2)
        rw [(d4b1_hitBase_coords c _).2.1] at e1 e2; rw [← e1, ← e2, hτ1, hτ2]
      · change w₁ (0, w) 1 = w₂ (0, w) 1
        have e1 := congrFun hhit1.2.1 (p1Hat c.1, p1Other c.2)
        have e2 := congrFun hhit2.2.1 (p1Hat c.1, p1Other c.2)
        rw [(d4b1_hitBase_coords c _).2.2.1] at e1 e2; rw [← e1, ← e2, hτ1, hτ2]
      · change w₁ (0, w) 2 = w₂ (0, w) 2
        have e1 := congrFun hhit1.2.1 (p1Other c.1, p1Other c.2)
        have e2 := congrFun hhit2.2.1 (p1Other c.1, p1Other c.2)
        rw [(d4b1_hitBase_coords c _).2.2.2] at e1 e2; rw [← e1, ← e2, hτ1, hτ2]
      · change w₁ (0, w) 3 = w₂ (0, w) 3
        have e1 := congrFun hhit1.2.2 (p1Other c.1, p1Hat c.2)
        have e2 := congrFun hhit2.2.2 (p1Other c.1, p1Hat c.2)
        rw [hcd1, hs1, one_smul, (d4b1_nullDir_hat c _).2.1, (d4b1_nullDir_hat c _).2.1] at e1
        rw [hcd2, hs2, one_smul, (d4b1_nullDir_hat c _).2.1, (d4b1_nullDir_hat c _).2.1] at e2
        dsimp only at e1 e2; exact e1.symm.trans e2
      · change w₁ (0, w) 4 = w₂ (0, w) 4
        have e1 := congrFun hhit1.2.2 (p1Hat c.1, p1Other c.2)
        have e2 := congrFun hhit2.2.2 (p1Hat c.1, p1Other c.2)
        rw [hcd1, hs1, one_smul, (d4b1_nullDir_hat c _).2.2, (d4b1_nullDir_hat c _).2.2] at e1
        rw [hcd2, hs2, one_smul, (d4b1_nullDir_hat c _).2.2, (d4b1_nullDir_hat c _).2.2] at e2
        dsimp only at e1 e2; exact e1.symm.trans e2
    exact ⟨hτ1, hτ2, hs1, hs2, hw_eq⟩
  -- Step 3A: Solve `G_k (ε, w, τ) = γ_k (x, k_k, τ) (p1Hat c.1, p1Hat c.2) = 0` for `τ_k` via Engine Clause 4 (`p = 6, m = 1`)!
  let V₇ : Set (Fin 7 → ℂ) := {v | (fun j : Fin 6 => v (Fin.castAdd 1 j)) ∈ U₆ ∧ ‖v 6‖ < t_g}
  have hV₇O : IsOpen V₇ := (hU₆O.preimage (continuous_pi fun j : Fin 6 => (continuous_apply (Fin.castAdd 1 j) : Continuous fun v : Fin 7 → ℂ => v (Fin.castAdd 1 j)))).inter
    (isOpen_lt (continuous_norm.comp (continuous_apply (6 : Fin 7) : Continuous fun v : Fin 7 → ℂ => v 6)) continuous_const)
  let T₇ : Finset (Fin 7) := {0, 1, 2, 3, 6}
  let ψ₁ : ℂ × (Fin 7 → ℂ) → (Fin 9 → ℂ) := fun p =>
    Fin.snoc (Fin.append (fun a : Fin 4 => p.2 (Fin.castAdd 1 (Fin.castAdd 2 a)))
      (d4b1PointEquiv.symm (k₁ (p.1, fun j => p.2 (Fin.castAdd 1 j))))) (p.2 6)
  let ψ₂ : ℂ × (Fin 7 → ℂ) → (Fin 9 → ℂ) := fun p =>
    Fin.snoc (Fin.append (fun a : Fin 4 => p.2 (Fin.castAdd 1 (Fin.castAdd 2 a)))
      (d4b1PointEquiv.symm (k₂ (p.1, fun j => p.2 (Fin.castAdd 1 j))))) (p.2 6)
  have hψ_mem : ∀ p ∈ ball (0 : ℂ) rε_s ×ˢ V₇, ψ₁ p ∈ U9 ∧ ψ₂ p ∈ U9 := fun p hp => by
    have hk := hk_lt_K0 (p.1, fun j => p.2 (Fin.castAdd 1 j)) ⟨hp.1, hp.2.1⟩
    constructor
    · refine ⟨fun a => ?_, fun a => ?_, by change ‖ψ₁ p (Fin.last 8)‖ < t_g; dsimp only [ψ₁]; rw [Fin.snoc_last]; exact hp.2.2⟩
      · have : ψ₁ p (Fin.castAdd 5 a) = p.2 (Fin.castAdd 1 (Fin.castAdd 2 a)) := by
          dsimp only [ψ₁]; rw [show Fin.castAdd 5 a = Fin.castSucc (Fin.castAdd 4 a) from rfl, Fin.snoc_castSucc, Fin.append_left]
        rw [this]; exact lt_of_lt_of_le (hp.2.1.1 a) (le_trans hrPt_bg_le (by linarith))
      · dsimp only [ψ₁]; rw [Fin.snoc_castSucc, Fin.append_right, d4b1_pointEquiv_symm_apply]
        exact lt_of_le_of_lt (norm_le_pi_norm _ _) hk.1
    · refine ⟨fun a => ?_, fun a => ?_, by change ‖ψ₂ p (Fin.last 8)‖ < t_g; dsimp only [ψ₂]; rw [Fin.snoc_last]; exact hp.2.2⟩
      · have : ψ₂ p (Fin.castAdd 5 a) = p.2 (Fin.castAdd 1 (Fin.castAdd 2 a)) := by
          dsimp only [ψ₂]; rw [show Fin.castAdd 5 a = Fin.castSucc (Fin.castAdd 4 a) from rfl, Fin.snoc_castSucc, Fin.append_left]
        rw [this]; exact lt_of_lt_of_le (hp.2.1.1 a) (le_trans hrPt_bg_le (by linarith))
      · dsimp only [ψ₂]; rw [Fin.snoc_castSucc, Fin.append_right, d4b1_pointEquiv_symm_apply]
        exact lt_of_le_of_lt (norm_le_pi_norm _ _) hk.2
  have hψ_an_j : ∀ j : Fin 9, AnalyticOnNhd ℂ (fun p => ψ₁ p j) (ball 0 rε_s ×ˢ V₇) ∧
      AnalyticOnNhd ℂ (fun p => ψ₂ p j) (ball 0 rε_s ×ˢ V₇) ∧
      D4b1JetEq T₇ V₇ N (D_tau + N * (N + 1) + N) (fun p => ψ₁ p j) (fun p => ψ₂ p j) := by
    let pr6 : (Fin 7 → ℂ) → (Fin 6 → ℂ) := fun v j => v (Fin.castAdd 1 j)
    refine Fin.lastCases ?_ (fun i8 => Fin.addCases (m := 4) (n := 4) ?_ ?_ i8)
    · simp only [ψ₁, ψ₂, Fin.snoc_last]
      exact ⟨fun p _ => d4b1_an_comp_of analyticAt_snd (d4b1_an_proj 6 p.2),
        fun p _ => d4b1_an_comp_of analyticAt_snd (d4b1_an_proj 6 p.2),
        fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hV₇O _⟩
    · intro a
      simp only [ψ₁, ψ₂, Fin.snoc_castSucc, Fin.append_left]
      exact ⟨fun p _ => d4b1_an_comp_of analyticAt_snd (d4b1_an_proj _ p.2),
        fun p _ => d4b1_an_comp_of analyticAt_snd (d4b1_an_proj _ p.2),
        fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hV₇O _⟩
    · intro a
      simp only [ψ₁, ψ₂, Fin.snoc_castSucc, Fin.append_right, d4b1_pointEquiv_symm_apply]
      have hpr_an : ∀ p : ℂ × (Fin 7 → ℂ), AnalyticAt ℂ (fun q : ℂ × (Fin 7 → ℂ) => (q.1, pr6 q.2)) p := fun p =>
        analyticAt_fst.prod (d4b1_an_pi fun j => d4b1_an_comp_of analyticAt_snd (d4b1_an_proj (Fin.castAdd 1 j) p.2))
      exact ⟨fun p hp => d4b1_an_comp_of (hpr_an p) ((hk_props _).1 (p.1, pr6 p.2) ⟨hp.1, hp.2.1⟩),
        fun p hp => d4b1_an_comp_of (hpr_an p) ((hk_props _).2.1 (p.1, pr6 p.2) ⟨hp.1, hp.2.1⟩),
        fun l hl => hEng.2.2.1.1 7 6 T₇ S6 V₇ U₆ pr6 (D_tau + N * (N + 1) + N + 1) _ hV₇O hU₆O
          (fun j v _ => d4b1_an_proj (Fin.castAdd 1 j) v) (fun _ hv => hv.1)
          (fun v _ hv0 j hj => by fin_cases j <;> simp [S6] at hj ⊢ <;> exact hv0 _ (by decide))
          (d4b1_jet_mono hCalc hU₆O hD_tau_f (hk_props _).2.2 l hl)⟩
  let G₁ : ℂ × (Fin 7 → ℂ) → (Fin 1 → ℂ) := fun p _ =>
    γ₁ p.1 (d4b1PointEquiv fun a => ψ₁ p (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => ψ₁ p (Fin.castSucc (Fin.natAdd 4 a))) (ψ₁ p 8) (p1Hat c.1, p1Hat c.2)
  let G₂ : ℂ × (Fin 7 → ℂ) → (Fin 1 → ℂ) := fun p _ =>
    γ₂ p.1 (d4b1PointEquiv fun a => ψ₂ p (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => ψ₂ p (Fin.castSucc (Fin.natAdd 4 a))) (ψ₂ p 8) (p1Hat c.1, p1Hat c.2)
  have hG_jet : D4b1JetEq T₇ V₇ N (D_tau + N * (N + 1)) (fun p => G₁ p 0) (fun p => G₂ p 0) := by
    have hc := hEng.2.2.1.2 7 9 T₇ ({0, 1, 2, 3, 8} : Finset (Fin 9)) V₇ U9 rε_s N (D_tau + N * (N + 1) + N) ψ₁ ψ₂
      (fun q => γ₁ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) (p1Hat c.1, p1Hat c.2))
      (fun q => γ₂ q.1 (d4b1PointEquiv fun a => q.2 (Fin.castAdd 5 a)) (d4b1PointEquiv fun a => q.2 (Fin.castSucc (Fin.natAdd 4 a))) (q.2 8) (p1Hat c.1, p1Hat c.2))
      hV₇O hU9O hrε_s (Nat.le_add_left N _) (fun j => (hψ_an_j j).1) (fun j => (hψ_an_j j).2.1) hψ_mem
      (fun v hv => by
        have hF1 : F₁ 0 (x6 (fun j => v (Fin.castAdd 1 j))) = 1 := by
          simpa using (hFflat (d4b1PointEquiv.symm (x6 (fun j => v (Fin.castAdd 1 j))))
            (by rw [Metric.mem_ball, dist_zero_right, d4b1PointEquiv.symm.norm_map]; exact lt_of_lt_of_le (hx6_norm _ hv.1) (le_trans hrPt_f_le (by linarith)))).1
        have hF2 : F₂ 0 (x6 (fun j => v (Fin.castAdd 1 j))) = 1 := by
          simpa using (hFflat (d4b1PointEquiv.symm (x6 (fun j => v (Fin.castAdd 1 j))))
            (by rw [Metric.mem_ball, dist_zero_right, d4b1PointEquiv.symm.norm_map]; exact lt_of_lt_of_le (hx6_norm _ hv.1) (le_trans hrPt_f_le (by linarith)))).2
        simp only [ψ₁, ψ₂, k₁, k₂, hF1, hF2])
      (fun v _ hv0 j hj => by
        fin_cases j <;> simp at hj ⊢
        · rw [show (0 : Fin 9) = Fin.castSucc (Fin.castAdd 4 0) from rfl]; dsimp only [ψ₁]; rw [Fin.snoc_castSucc, Fin.append_left]; exact hv0 0 (by decide)
        · rw [show (1 : Fin 9) = Fin.castSucc (Fin.castAdd 4 1) from rfl]; dsimp only [ψ₁]; rw [Fin.snoc_castSucc, Fin.append_left]; exact hv0 1 (by decide)
        · rw [show (2 : Fin 9) = Fin.castSucc (Fin.castAdd 4 2) from rfl]; dsimp only [ψ₁]; rw [Fin.snoc_castSucc, Fin.append_left]; exact hv0 2 (by decide)
        · rw [show (3 : Fin 9) = Fin.castSucc (Fin.castAdd 4 3) from rfl]; dsimp only [ψ₁]; rw [Fin.snoc_castSucc, Fin.append_left]; exact hv0 3 (by decide)
        · change ψ₁ (0, v) (Fin.last 8) = 0; dsimp only [ψ₁]; rw [Fin.snoc_last]; exact hv0 6 (by decide))
      (fun j => (hψ_an_j j).2.2)
      (fun q hq => (hGeoJet _).1 q ⟨Metric.ball_subset_ball hrε_g_le hq.1, hq.2⟩)
      (fun q hq => (hGeoJet _).2.1 q ⟨Metric.ball_subset_ball hrε_g_le hq.1, hq.2⟩)
      (d4b1_jet_mono hCalc hU9O hD_tau_geo (hGeoJet _).2.2.2.2.1)
    rw [Nat.add_sub_cancel] at hc; exact hc
  have hG_an : AnalyticOnNhd ℂ (fun p => G₁ p 0) (ball 0 rε_s ×ˢ V₇) ∧ AnalyticOnNhd ℂ (fun p => G₂ p 0) (ball 0 rε_s ×ˢ V₇) :=
    ⟨fun p hp => d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_pi fun j => (hψ_an_j j).1 p hp))
        ((hGeoJet _).1 (p.1, ψ₁ p) ⟨Metric.ball_subset_ball hrε_g_le hp.1, (hψ_mem p hp).1⟩),
     fun p hp => d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_pi fun j => (hψ_an_j j).2.1 p hp))
        ((hGeoJet _).2.1 (p.1, ψ₂ p) ⟨Metric.ball_subset_ball hrε_g_le hp.1, (hψ_mem p hp).2⟩)⟩
  -- `G_k (ε, Fin.append w (fun _ => τ_k(ε, w))) = 0` and `∂_τ G₁(0, w, τ) = 1 ≠ 0`!
  have hτ_an : AnalyticOnNhd ℂ τ₁ (ball 0 rε_s ×ˢ U₆) ∧ AnalyticOnNhd ℂ τ₂ (ball 0 rε_s ×ˢ U₆) :=
    ⟨fun u hu => d4b1_an_comp_of (d4b1_an_comp_of (hS_an1 u hu) analyticAt_snd) analyticAt_snd,
     fun u hu => d4b1_an_comp_of (d4b1_an_comp_of (hS_an2 u hu) analyticAt_snd) analyticAt_snd⟩
  have hτ_jet_raw := hEng.2.2.2.1 6 1 S6 T₇ U₆ V₇ rε_s N (D_tau + N * (N + 1)) G₁ G₂ (fun u _ => τ₁ u) (fun u _ => τ₂ u)
    hU₆O hV₇O hrε_s (Nat.le_add_left _ _) (fun _ => hG_an.1) (fun _ => hG_an.2) (fun _ => hG_jet)
    (fun _ => hτ_an.1) (fun _ => hτ_an.2)
    (fun u hu => ⟨⟨by simpa [Fin.append_left] using hu.2, by rw [show Fin.append u.2 (fun _ : Fin 1 => τ₁ u) 6 = τ₁ u from Fin.append_right _ _ 0]; exact (hHits u hu).2.2.1⟩,
      ⟨by simpa [Fin.append_left] using hu.2, by rw [show Fin.append u.2 (fun _ : Fin 1 => τ₂ u) 6 = τ₂ u from Fin.append_right _ _ 0]; exact (hHits u hu).2.2.2.1⟩⟩)
    (fun w hw => by ext _; rw [(hFlat_sky w hw).1, (hFlat_sky w hw).2.1])
    (fun w hw hw0 j => Fin.addCases (m := 6) (n := 1)
      (fun k hk => (Fin.append_left w (fun _ : Fin 1 => τ₁ (0, w)) k).trans (hw0 k (by fin_cases k <;> simp [T₇, S6] at hk ⊢)))
      (fun b _ => by
        fin_cases b
        have h6 : Fin.append w (fun _ : Fin 1 => τ₁ (0, w)) (Fin.natAdd 6 (0 : Fin 1)) = τ₁ (0, w) := Fin.append_right w _ (0 : Fin 1)
        change Fin.append w (fun _ : Fin 1 => τ₁ (0, w)) (Fin.natAdd 6 (0 : Fin 1)) = 0
        rw [h6, (hFlat_sky w hw).1]
        have hx0 : x6 w (p1Hat c.1, p1Hat c.2) = 0 := hw0 (Fin.castAdd 2 (finProdFinEquiv (p1Hat c.1, p1Hat c.2)))
          (by generalize finProdFinEquiv (p1Hat c.1, p1Hat c.2) = k; fin_cases k <;> decide)
        simp [hx0]) j)
    (fun u hu => by
      ext _
      have hh := hHits u hu
      have hψ1_e : d4b1PointEquiv (fun a => ψ₁ (u.1, Fin.append u.2 (fun _ : Fin 1 => τ₁ u)) (Fin.castAdd 5 a)) = x6 u.2 ∧
          d4b1PointEquiv (fun a => ψ₁ (u.1, Fin.append u.2 (fun _ : Fin 1 => τ₁ u)) (Fin.castSucc (Fin.natAdd 4 a))) = k₁ u ∧
          ψ₁ (u.1, Fin.append u.2 (fun _ : Fin 1 => τ₁ u)) 8 = τ₁ u := by
        have hpr1 : (fun j : Fin 6 => Fin.append u.2 (fun _ : Fin 1 => τ₁ u) (Fin.castAdd 1 j)) = u.2 := funext fun j => Fin.append_left _ _ j
        refine ⟨by ext idx; rw [d4b1_pointEquiv_apply]; dsimp only [ψ₁, x6]; rw [show Fin.castAdd 5 (finProdFinEquiv idx) = Fin.castSucc (Fin.castAdd 4 (finProdFinEquiv idx)) from rfl, Fin.snoc_castSucc, Fin.append_left, Fin.append_left],
          by ext idx; rw [d4b1_pointEquiv_apply]; dsimp only [ψ₁]; rw [Fin.snoc_castSucc, Fin.append_right, d4b1_pointEquiv_symm_apply, hpr1, Equiv.symm_apply_apply],
          by change ψ₁ (u.1, Fin.append u.2 (fun _ : Fin 1 => τ₁ u)) (Fin.last 8) = τ₁ u; dsimp only [ψ₁]; rw [Fin.snoc_last]; exact Fin.append_right u.2 _ (0 : Fin 1)⟩
      have hψ2_e : d4b1PointEquiv (fun a => ψ₂ (u.1, Fin.append u.2 (fun _ : Fin 1 => τ₂ u)) (Fin.castAdd 5 a)) = x6 u.2 ∧
          d4b1PointEquiv (fun a => ψ₂ (u.1, Fin.append u.2 (fun _ : Fin 1 => τ₂ u)) (Fin.castSucc (Fin.natAdd 4 a))) = k₂ u ∧
          ψ₂ (u.1, Fin.append u.2 (fun _ : Fin 1 => τ₂ u)) 8 = τ₂ u := by
        have hpr2 : (fun j : Fin 6 => Fin.append u.2 (fun _ : Fin 1 => τ₂ u) (Fin.castAdd 1 j)) = u.2 := funext fun j => Fin.append_left _ _ j
        refine ⟨by ext idx; rw [d4b1_pointEquiv_apply]; dsimp only [ψ₂, x6]; rw [show Fin.castAdd 5 (finProdFinEquiv idx) = Fin.castSucc (Fin.castAdd 4 (finProdFinEquiv idx)) from rfl, Fin.snoc_castSucc, Fin.append_left, Fin.append_left],
          by ext idx; rw [d4b1_pointEquiv_apply]; dsimp only [ψ₂]; rw [Fin.snoc_castSucc, Fin.append_right, d4b1_pointEquiv_symm_apply, hpr2, Equiv.symm_apply_apply],
          by change ψ₂ (u.1, Fin.append u.2 (fun _ : Fin 1 => τ₂ u)) (Fin.last 8) = τ₂ u; dsimp only [ψ₂]; rw [Fin.snoc_last]; exact Fin.append_right u.2 _ (0 : Fin 1)⟩
      dsimp only [G₁, G₂]
      rw [hψ1_e.1, hψ1_e.2.1, hψ1_e.2.2, hψ2_e.1, hψ2_e.2.1, hψ2_e.2.2]
      have h1 := congrFun hh.1.2.2.2.1 (p1Hat c.1, p1Hat c.2)
      have h2 := congrFun hh.2.1.2.2.2.1 (p1Hat c.1, p1Hat c.2)
      rw [h1, h2, (d4b1_hitBase_coords c _).1, (d4b1_hitBase_coords c _).1])
    (fun w hw => by
      rw [Matrix.det_fin_one]
      let v₀ : Fin 7 → ℂ := Fin.append w (fun _ : Fin 1 => τ₁ (0, w))
      have hv₀V : v₀ ∈ V₇ := ⟨by simpa [v₀, Fin.append_left] using hw,
        by rw [show v₀ 6 = τ₁ (0, w) from Fin.append_right _ _ 0]; exact (hHits (0, w) ⟨Metric.mem_ball_self hrε_s, hw⟩).2.2.1⟩
      let e6 : Fin 7 → ℂ := Pi.single (6 : Fin 7) (1 : ℂ)
      have hline : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), G₁ (0, v₀ + t • e6) 0 = x6 w (p1Hat c.1, p1Hat c.2) + (τ₁ (0, w) + t) := by
        have hmem : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), v₀ + t • e6 ∈ V₇ :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
            (hV₇O.mem_nhds (by simpa using hv₀V))
        filter_upwards [hmem] with t ht
        have hψm := (hψ_mem (0, v₀ + t • e6) ⟨Metric.mem_ball_self hrε_s, ht⟩).1
        have hfg := (hGeoFlat _ hψm).1
        have hF0 : F₁ 0 (x6 w) = 1 := by
          simpa using (hFflat (d4b1PointEquiv.symm (x6 w))
            (by rw [Metric.mem_ball, dist_zero_right, d4b1PointEquiv.symm.norm_map]; exact lt_of_lt_of_le (hx6_norm w hw) (le_trans hrPt_f_le (by linarith)))).1
        have hpr : (fun j : Fin 6 => (v₀ + t • e6) (Fin.castAdd 1 j)) = w := by
          ext j; have hne : Fin.castAdd 1 j ≠ (6 : Fin 7) := fun h => by have := congrArg Fin.val h; simp at this; omega
          simp [e6, v₀, hne, Fin.append_left]
        have h6 : (v₀ + t • e6) 6 = τ₁ (0, w) + t := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e6, Pi.single_eq_same, mul_one]
          exact congrArg (· + t) (Fin.append_right w (fun _ : Fin 1 => τ₁ (0, w)) 0)
        dsimp only [G₁]; rw [hfg]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : d4b1PointEquiv (fun a => ψ₁ (0, v₀ + t • e6) (Fin.castAdd 5 a)) = x6 w := by
          ext idx; simp [ψ₁, x6, d4b1_pointEquiv_apply, show Fin.castAdd 5 (finProdFinEquiv idx) = Fin.castSucc (Fin.castAdd 4 (finProdFinEquiv idx)) from rfl, Fin.snoc_castSucc, Fin.append_left, congrFun hpr]
        have h2 : d4b1PointEquiv (fun a => ψ₁ (0, v₀ + t • e6) (Fin.castSucc (Fin.natAdd 4 a))) = nullDir c (w 4, w 5) := by
          ext idx; rw [d4b1_pointEquiv_apply]; dsimp only [ψ₁]; rw [Fin.snoc_castSucc, Fin.append_right, d4b1_pointEquiv_symm_apply, hpr, Equiv.symm_apply_apply]
          dsimp only [k₁]; rw [hF0, Matrix.one_mulVec]
        have h3 : ψ₁ (0, v₀ + t • e6) 8 = τ₁ (0, w) + t := by
          change ψ₁ (0, v₀ + t • e6) (Fin.last 8) = τ₁ (0, w) + t; dsimp only [ψ₁]; rw [Fin.snoc_last, h6]
        rw [h1, h2, h3, (d4b1_nullDir_hat c _).1, mul_one]
      have hd1 : HasDerivAt (fun t : ℂ => G₁ (0, v₀ + t • e6) 0) (k5PD 6 (fun v => G₁ (0, v) 0) v₀) 0 := by
        have hl : HasDerivAt (fun t : ℂ => v₀ + t • e6) e6 0 := by
          have h1 := (hasDerivAt_const (0 : ℂ) v₀).add ((hasDerivAt_id (0 : ℂ)).smul_const e6)
          rw [zero_add, one_smul] at h1; exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        have hfd : HasFDerivAt (fun v : Fin 7 → ℂ => G₁ (0, v) 0) (fderiv ℂ (fun v => G₁ (0, v) 0) v₀) (v₀ + (0 : ℂ) • e6) := by
          rw [zero_smul, add_zero]; exact (d4b1_an_slice_snd (hG_an.1 (0, v₀) ⟨Metric.mem_ball_self hrε_s, hv₀V⟩)).differentiableAt.hasFDerivAt
        exact (hfd.comp_hasDerivAt 0 hl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have hd2 : HasDerivAt (fun t : ℂ => x6 w (p1Hat c.1, p1Hat c.2) + (τ₁ (0, w) + t)) 1 0 := by
        have h := (hasDerivAt_const (0 : ℂ) (x6 w (p1Hat c.1, p1Hat c.2))).add ((hasDerivAt_const (0 : ℂ) (τ₁ (0, w))).add (hasDerivAt_id (0 : ℂ)))
        rw [zero_add, zero_add] at h
        exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      change k5PD 6 (fun v => G₁ (0, v) 0) v₀ ≠ 0
      rw [hd1.unique (hd2.congr_of_eventuallyEq hline)]; exact one_ne_zero)
  have hτ_jet : D4b1JetEq S6 U₆ N D_tau τ₁ τ₂ := by
    have h := hτ_jet_raw 0; rw [Nat.add_sub_cancel] at h; exact h
  have ⟨hhb_j, hu_props, hu_eq⟩ := d4b1_step3b_pull_F_inv hCalc hEng hId hSkyCen hD_sky_tau hD_sky_f hD_tau_geo (by omega)
    g₁ F₁ F₂ γ₁ γ₂ hHF1_0 hFdet hFflat hFjet hGeoJet
    hrε_s hrPt_s hRz54 hrε_f_le hrε_g_le hrPt_f_le hrPt_bg_le c
    hS_an1 hS_an2 hk_lt_K0 hk_props hHits hFlat_sky hτ_an hτ_jet
  have hw_jet := d4b1_step3b_skyBranch_readout_abs hEng hId hU₆O hrε_s c w₁ w₂ s₁ s₂
    (fun u => (F₁ u.1 (hitBase c (w₁ u)))⁻¹.mulVec (deriv (γ₁ u.1 (x6 u.2) (k₁ u)) (τ₁ u)))
    (fun u => (F₂ u.1 (hitBase c (w₂ u)))⁻¹.mulVec (deriv (γ₂ u.1 (x6 u.2) (k₂ u)) (τ₂ u)))
    hhb_j hu_props hu_eq (fun u hu => (hHits u hu).2.2.2.2.2.2) (fun w hw => ⟨(hFlat_sky w hw).2.2.1, (hFlat_sky w hw).2.2.2.1⟩)
  intro q
  exact ⟨fun u hu => d4b1_an_comp_of (d4b1_an_comp_of (hS_an1 u hu) analyticAt_fst) (d4b1_an_proj q _),
    fun u hu => d4b1_an_comp_of (d4b1_an_comp_of (hS_an2 u hu) analyticAt_fst) (d4b1_an_proj q _),
    fun w hw => congrFun (hFlat_sky w hw).2.2.2.2 q,
    fun w hw hwx => by
      have hx0 : x6 w = 0 := by ext idx; exact hwx _
      have hcen := hSkyCen (g₁ 0) (F₁ 0) (γ₁ 0) ρ₁ R₁ K₁ T₁ hHF1_0 c (w 4, w 5) (lt_trans hw.2.1 hRz54) (lt_trans hw.2.2 hRz54)
      show w₁ (0, w) q = _; dsimp only [w₁]; rw [hx0, hcen],
    hw_jet q⟩

/-! ## Section 4: Hilbert Gap, Moser Field, Forward Moser Flow, and Moser Multipliers -/

private theorem d4b1_locIdeal_of_open_cover
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} (hUO : IsOpen U)
    {m : ℕ} {f : (Fin p → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hcov : ∀ x ∈ U, (∀ s ∈ S, x s = 0) → ∃ V : Set (Fin p → ℂ), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ f ∈ k5LocIdeal S V m) :
    f ∈ k5LocIdeal S U m := by
  rw [hCalc.1 p S U hUO m f hf]
  intro x hx hx0 L hLlen hLS
  obtain ⟨V, hVO, hxV, hVU, hfV⟩ := hcov x hx hx0
  have hfV_an : AnalyticOnNhd ℂ f V := fun y hy => hf y (hVU hy)
  exact (hCalc.1 p S V hVO m f hfV_an).mp hfV x hxV hx0 L hLlen hLS

private theorem d4b1_moser_solves_to_integral
    {Y : ℂ × ℂ × P9Pt → P9Pt} {q : ℂ × P9Pt} {f g : C(Segment, P9Pt)}
    (hf : MoserPathSolves Y q f)
    (hg : ∀ s : Segment, g s = Y (q.1, ((s : ℝ) : ℂ), f s)) :
    f = ContinuousMap.const Segment q.2 +
      (VolterraPrimitive.primitiveCLM g -
        ContinuousMap.const Segment (VolterraPrimitive.primitiveCLM g moserInitialTime)) := by
  have hIoo : ∀ s : Segment, 0 < (s : ℝ) → (s : ℝ) < 1 →
      f s = q.2 + (VolterraPrimitive.primitiveCLM g s - VolterraPrimitive.primitiveCLM g moserInitialTime) := by
    intro s hs0 hs1
    let gext : ℝ → P9Pt := Set.IccExtend zero_le_one g
    have hgext_cont : Continuous gext := g.continuous.Icc_extend'
    have hftc : (∫ u in (moserInitialTime : ℝ)..(s : ℝ), gext u) = moserPathAt f (s : ℝ) - moserPathAt f (moserInitialTime : ℝ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_) (hgext_cont.intervalIntegrable _ _)
      have hu_mem : u ∈ Ioo (0 : ℝ) 1 := by
        rw [Set.mem_uIcc] at hu
        have h3a : (0 : ℝ) < (moserInitialTime : ℝ) := by dsimp [moserInitialTime]; norm_num
        have h3b : (moserInitialTime : ℝ) < 1 := by dsimp [moserInitialTime]; norm_num
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      have hhd := hf.2.2 u hu_mem
      have hproj : (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ) = u :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨le_of_lt hu_mem.1, le_of_lt hu_mem.2⟩)
      have hgeq : gext u = Y (q.1, (u : ℂ), moserPathAt f u) := by
        change g (Set.projIcc (0 : ℝ) 1 zero_le_one u) = _
        rw [hg, hproj]; rfl
      rwa [← hgeq] at hhd
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hgext_cont.intervalIntegrable (0 : ℝ) (moserInitialTime : ℝ))
      (hgext_cont.intervalIntegrable (moserInitialTime : ℝ) (s : ℝ))
    have hmp_s : moserPathAt f (s : ℝ) = f s := by
      unfold moserPathAt; rw [Set.projIcc_of_mem zero_le_one s.property]
    have hmp_0 : moserPathAt f (moserInitialTime : ℝ) = q.2 := by
      unfold moserPathAt; rw [Set.projIcc_of_mem zero_le_one moserInitialTime.property]; exact hf.1
    rw [hmp_s, hmp_0] at hftc
    change f s = q.2 + ((∫ u in (0 : ℝ)..(s : ℝ), gext u) - ∫ u in (0 : ℝ)..(moserInitialTime : ℝ), gext u)
    rw [← hadj, add_sub_cancel_left, hftc]; abel
  apply ContinuousMap.ext; intro s
  change f s = q.2 + (VolterraPrimitive.primitiveCLM g s - VolterraPrimitive.primitiveCLM g moserInitialTime)
  by_cases hs0 : (s : ℝ) = 0
  · let seq : ℕ → Segment := fun n => ⟨1 / ((n : ℝ) + 2), by positivity, by
      have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_le_one_of_le₀ this (by positivity)⟩
    have htend : Tendsto seq atTop (𝓝 s) := by
      rw [tendsto_subtype_rng, hs0]
      exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n => by
        dsimp only [Function.comp_apply, seq]; push_cast; ring
    have h1 := f.continuous.continuousAt.tendsto.comp htend
    have h2 : Tendsto (fun n => q.2 + (VolterraPrimitive.primitiveCLM g (seq n) - VolterraPrimitive.primitiveCLM g moserInitialTime))
        atTop (𝓝 (q.2 + (VolterraPrimitive.primitiveCLM g s - VolterraPrimitive.primitiveCLM g moserInitialTime))) :=
      ((continuous_const (y := q.2)).add ((VolterraPrimitive.primitiveCLM g).continuous.sub
        (continuous_const (y := VolterraPrimitive.primitiveCLM g moserInitialTime)))).continuousAt.tendsto.comp htend
    have heq_seq : ∀ n : ℕ, f (seq n) = q.2 + (VolterraPrimitive.primitiveCLM g (seq n) - VolterraPrimitive.primitiveCLM g moserInitialTime) := fun n =>
      hIoo (seq n) (by dsimp [seq]; positivity) (by
        dsimp [seq]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
    exact tendsto_nhds_unique h1 (h2.congr fun n => (heq_seq n).symm)
  · by_cases hs1 : (s : ℝ) = 1
    · let seq : ℕ → Segment := fun n => ⟨1 - 1 / ((n : ℝ) + 2), by
        have hle : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        linarith, by have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := (by positivity); linarith⟩
      have htend : Tendsto seq atTop (𝓝 s) := by
        rw [tendsto_subtype_rng, hs1]
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n => by
            dsimp only [Function.comp_apply]; push_cast; ring
        have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        rw [sub_zero] at hsub; exact hsub
      have h1 := f.continuous.continuousAt.tendsto.comp htend
      have h2 : Tendsto (fun n => q.2 + (VolterraPrimitive.primitiveCLM g (seq n) - VolterraPrimitive.primitiveCLM g moserInitialTime))
          atTop (𝓝 (q.2 + (VolterraPrimitive.primitiveCLM g s - VolterraPrimitive.primitiveCLM g moserInitialTime))) :=
        ((continuous_const (y := q.2)).add ((VolterraPrimitive.primitiveCLM g).continuous.sub
          (continuous_const (y := VolterraPrimitive.primitiveCLM g moserInitialTime)))).continuousAt.tendsto.comp htend
      have heq_seq : ∀ n : ℕ, f (seq n) = q.2 + (VolterraPrimitive.primitiveCLM g (seq n) - VolterraPrimitive.primitiveCLM g moserInitialTime) := fun n =>
        hIoo (seq n) (by
          dsimp [seq]; have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]); linarith)
          (by dsimp [seq]; have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := (by positivity); linarith)
      exact tendsto_nhds_unique h1 (h2.congr fun n => (heq_seq n).symm)
    · exact hIoo s (lt_of_le_of_ne s.property.1 (Ne.symm hs0)) (lt_of_le_of_ne s.property.2 hs1)

private theorem d4b1_flat_to_from_phys (z : P9Pt) :
    generationFlatFromPhysical (generationFlatToPhysical z) = z ∧
    generationFlatToPhysical (generationFlatFromPhysical z) = z := by
  constructor <;> (ext k; fin_cases k <;> simp [generationFlatToPhysical, generationFlatFromPhysical])

private theorem d4b1_flat_to_phys_fderiv (z v : P9Pt) :
    fderiv ℂ generationFlatToPhysical z v = ![-v 3, v 1, v 0 + z 4 * v 3 + v 4 * z 3, -v 2, -v 4] := by
  let L : P9Pt →L[ℂ] P9Pt := ContinuousLinearMap.pi fun k =>
    match k with
    | ⟨0, _⟩ => -(ContinuousLinearMap.proj (R := ℂ) (3 : Fin 5))
    | ⟨1, _⟩ => ContinuousLinearMap.proj (R := ℂ) (1 : Fin 5)
    | ⟨2, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 5)) +
        z 4 • (ContinuousLinearMap.proj (R := ℂ) (3 : Fin 5)) +
        z 3 • (ContinuousLinearMap.proj (R := ℂ) (4 : Fin 5))
    | ⟨3, _⟩ => -(ContinuousLinearMap.proj (R := ℂ) (2 : Fin 5))
    | ⟨4, _⟩ => -(ContinuousLinearMap.proj (R := ℂ) (4 : Fin 5))
  have hhd : HasFDerivAt generationFlatToPhysical L z := by
    rw [hasFDerivAt_pi]; intro k; fin_cases k
    · exact ((hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 5) z).neg).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    · exact (hasFDerivAt_apply (𝕜 := ℂ) (1 : Fin 5) z).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    · have ha := (hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin 5) z).add ((hasFDerivAt_apply (𝕜 := ℂ) (4 : Fin 5) z).mul (hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 5) z))
      have hL2 : ContinuousLinearMap.proj (R := ℂ) (0 : Fin 5) +
          (z 4 • ContinuousLinearMap.proj (R := ℂ) (3 : Fin 5) + z 3 • ContinuousLinearMap.proj (R := ℂ) (4 : Fin 5)) =
          (ContinuousLinearMap.proj (R := ℂ) (2 : Fin 5)).comp L := by
        ext w; simp [L]; ring
      have ha2 := hL2 ▸ ha
      exact ha2.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [generationFlatToPhysical])
    · exact ((hasFDerivAt_apply (𝕜 := ℂ) (2 : Fin 5) z).neg).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    · exact ((hasFDerivAt_apply (𝕜 := ℂ) (4 : Fin 5) z).neg).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  rw [hhd.fderiv]; ext k; fin_cases k <;> dsimp only
  · simp [L]
  · simp [L]
  · simp [L]; ring
  · simp [L]
  · simp [L]

private theorem d4b1_flat_to_phys_sky_hitBase (c : Bool × Bool) (z : P9Pt) (hz : z ∈ k5Sky) :
    hitBase c (generationFlatToPhysical z) = 0 := by
  ext a
  have h0 := hz.1; have h1 := hz.2.1; have h3 := hz.2.2
  unfold hitBase generationFlatToPhysical
  split_ifs <;> simp [h0, h1, h3]

private theorem d4b1_flat_to_phys_k5Transition_sky (P : GenerationPresentation) (hP : IsGenerationPresentation P)
    (i j : K5Chart) (z : P9Pt) (hz : CompactModelSkyOverlap i j z) :
    physicalSkyOverlapBuffer 1 (P.physicalChart i) (P.physicalChart j) (generationFlatToPhysical z) ∧
    (![0, 0, 0,
      (rechartHitDirection (P.physicalChart i) (P.physicalChart j) (generationFlatToPhysical z)).1,
      (rechartHitDirection (P.physicalChart i) (P.physicalChart j) (generationFlatToPhysical z)).2] : P9Pt) =
      generationFlatToPhysical (k5Transition i j z) := by
  have hpc := hP.2.2.2.1
  have hzS := hz.1.1; have hz2 := hz.1.2.1; have hz4 := hz.1.2.2
  have hov := hz.2.1; have htr2 := hz.2.2.2.1; have htr4 := hz.2.2.2.2
  have htr_eq : k5Transition i j z =
      ![0, 0, if i.2 = j.2 then z 2 else (z 2)⁻¹, 0, if i.1 = j.1 then z 4 else (z 4)⁻¹] := by
    ext k; rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
    cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;> fin_cases k <;>
      simp [k5Transition, k5FlipKappa, k5FlipPi, hzS.1, hzS.2.1, hzS.2.2]
  have hr1 : (rechartHitDirection (P.physicalChart i) (P.physicalChart j) (generationFlatToPhysical z)).1 =
      -(k5Transition i j z 2) := by
    rw [htr_eq]; simp only [rechartHitDirection, rechartHitAngle, hpc, generationFlatToPhysical, Matrix.cons_val]
    cases i.2 <;> cases j.2 <;> simp [inv_neg]
  have hr2 : (rechartHitDirection (P.physicalChart i) (P.physicalChart j) (generationFlatToPhysical z)).2 =
      -(k5Transition i j z 4) := by
    rw [htr_eq]; simp only [rechartHitDirection, rechartHitAngle, hpc, generationFlatToPhysical, Matrix.cons_val]
    cases i.1 <;> cases j.1 <;> simp [inv_neg]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [d4b1_flat_to_phys_sky_hitBase _ z hzS]; norm_num
  · simp only [generationFlatToPhysical, Matrix.cons_val, norm_neg]; linarith
  · simp only [generationFlatToPhysical, Matrix.cons_val, norm_neg]; linarith
  · intro hne; simp only [generationFlatToPhysical, Matrix.cons_val, neg_ne_zero]
    exact hov.2 (fun h => hne (by rw [hpc, hpc, h]))
  · intro hne; simp only [generationFlatToPhysical, Matrix.cons_val, neg_ne_zero]
    exact hov.1 (fun h => hne (by rw [hpc, hpc, h]))
  · rw [hr1, norm_neg]; linarith
  · rw [hr2, norm_neg]; linarith
  · rw [hr1, hr2]; ext k; fin_cases k <;>
      simp [generationFlatToPhysical, htr_eq]

private theorem d4b1_formDeriv_eq_k5PD
    {α : P9Pt → (P9Pt →L[ℂ] ℂ)} {z : P9Pt}
    (hα : ∀ r : Fin 5, DifferentiableAt ℂ (fun w => α w (PrescribedMoserField.basis r)) z)
    (j r : Fin 5) :
    formDeriv α z (PrescribedMoserField.basis j) (PrescribedMoserField.basis r) =
      k5PD j (fun w => α w (PrescribedMoserField.basis r)) z -
      k5PD r (fun w => α w (PrescribedMoserField.basis j)) z := by
  have hrep : α = fun w => ∑ s : Fin 5, (α w (PrescribedMoserField.basis s)) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) s) := by
    funext w; ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    conv_lhs => rw [show v = ∑ s : Fin 5, v s • PrescribedMoserField.basis s by
      ext k; simp [PrescribedMoserField.basis, Pi.single_apply] ]
    rw [map_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hda : DifferentiableAt ℂ α z := by
    rw [hrep]
    exact DifferentiableAt.fun_sum fun s _ => (hα s).smul_const _
  have hclm : ∀ a b : Fin 5, fderiv ℂ α z (PrescribedMoserField.basis a) (PrescribedMoserField.basis b) =
      k5PD a (fun w => α w (PrescribedMoserField.basis b)) z := fun a b => by
    have hc := ((ContinuousLinearMap.apply ℂ ℂ (PrescribedMoserField.basis b)).hasFDerivAt (x := α z)).comp z hda.hasFDerivAt
    exact (congrArg (fun L => L (PrescribedMoserField.basis a)) hc.fderiv).symm
  unfold formDeriv; rw [hclm j r, hclm r j]

private theorem d4b1_flatRowsUnit (r s : ℂ) : (PrescribedMoserField.flatRows r s).det ≠ 0 := by
  let B : Matrix PrescribedMoserField.Basis5 PrescribedMoserField.Basis5 ℂ :=
    ![![1, 0, r, s, 0], ![0, 0, -1, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, -1, 0] ]
  have inv : PrescribedMoserField.flatRows r s * B = 1 := by
    ext i j; rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [PrescribedMoserField.flatRows, B, Fin.sum_univ_succ]
  have h := congrArg Matrix.det inv
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

private theorem d4b1_system_k5Alpha (z : P9Pt) :
    PrescribedMoserField.system (fun r => k5AlphaCLM z (PrescribedMoserField.basis r))
      (fun j r => formDeriv k5AlphaCLM z (PrescribedMoserField.basis j) (PrescribedMoserField.basis r)) =
    PrescribedMoserField.flatRows (z 2) (z 3) := by
  have hd : HasFDerivAt k5AlphaCLM
      (((0 : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ)) +
        (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ).smulRight (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ)) +
        (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ).smulRight (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ)) z :=
    ((hasFDerivAt_const (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ) z).fun_add
      ((hasFDerivAt_apply (𝕜 := ℂ) (2 : Fin 5) z).smul_const (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ))).fun_add
      ((hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 5) z).smul_const (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ))
  have eval (v w : P9Pt) : formDeriv k5AlphaCLM z v w = (v 2 * w 1 + v 3 * w 4) - (w 2 * v 1 + w 3 * v 4) := by
    unfold formDeriv; rw [hd.fderiv]
    change (0 + v 2 * w 1 + v 3 * w 4) - (0 + w 2 * v 1 + w 3 * v 4) = _; simp
  ext i j; refine Fin.cases ?_ (fun r => ?_) i
  · fin_cases j <;> norm_num [PrescribedMoserField.system, PrescribedMoserField.flatRows, k5AlphaCLM, PrescribedMoserField.basis, Pi.single_apply]
  · simp only [PrescribedMoserField.system, Fin.cases_succ]
    fin_cases r <;> fin_cases j <;> norm_num [PrescribedMoserField.flatRows, k5AlphaCLM, eval, PrescribedMoserField.basis, Pi.single_apply]

/-- Step 4A: `actualHilbertGap` is jointly analytic, vanishes at `ε = 0`, and agrees to `(N, D_f)` on `k5Tube δ_g R_g`. -/
private theorem d4b1_step4a_hilbert_gap
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (P : GenerationPresentation) (hP : IsGenerationPresentation P)
    (g₁ g₂ : ℂ → MetricField) (F₁ F₂ : ℂ → Point → Matrix Index Index ℂ)
    {rε_f ρ_f : ℝ} (hrε_f : 0 < rε_f) (hρ_f : 0 < ρ_f) {N D_f : ℕ}
    (hgflat : ∀ y ∈ ball (0 : Fin 4 → ℂ) ρ_f, g₁ 0 (d4b1PointEquiv y) = FixedTangent.metric ∧ g₂ 0 (d4b1PointEquiv y) = FixedTangent.metric)
    (hFflat : ∀ y ∈ ball (0 : Fin 4 → ℂ) ρ_f, F₁ 0 (d4b1PointEquiv y) = 1 ∧ F₂ 0 (d4b1PointEquiv y) = 1)
    (hgjet : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => g₁ u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => g₂ u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ_f) N D_f
        (fun u => g₁ u.1 (d4b1PointEquiv u.2) a b) (fun u => g₂ u.1 (d4b1PointEquiv u.2) a b))
    (hFjet : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => F₁ u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => F₂ u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ_f) N D_f
        (fun u => F₁ u.1 (d4b1PointEquiv u.2) a b) (fun u => F₂ u.1 (d4b1PointEquiv u.2) a b)) :
    ∃ δ_g R_g : ℝ, 0 < δ_g ∧ 1 < R_g ∧
      ∀ (i : K5Chart) (r : Fin 5),
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => actualHilbertGap P (g₁ u.1) (F₁ u.1) i u.2 (PrescribedMoserField.basis r))
          (ball 0 rε_f ×ˢ k5Tube δ_g R_g) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => actualHilbertGap P (g₂ u.1) (F₂ u.1) i u.2 (PrescribedMoserField.basis r))
          (ball 0 rε_f ×ˢ k5Tube δ_g R_g) ∧
        (∀ z ∈ k5Tube δ_g R_g, actualHilbertGap P (g₁ 0) (F₁ 0) i z = 0 ∧ actualHilbertGap P (g₂ 0) (F₂ 0) i z = 0) ∧
        D4b1JetEq k5NormalIdx (k5Tube δ_g R_g) N D_f
          (fun u => actualHilbertGap P (g₁ u.1) (F₁ u.1) i u.2 (PrescribedMoserField.basis r))
          (fun u => actualHilbertGap P (g₂ u.1) (F₂ u.1) i u.2 (PrescribedMoserField.basis r)) := by
  obtain ⟨_, _, _, _, hToP, _, δ_P, R_P, hδ_P, hR_P, hPCharts⟩ := hP
  let R_g : ℝ := min R_P (5 / 4)
  have h1Rg : 1 < R_g := lt_min hR_P (by norm_num)
  let δ_g : ℝ := min δ_P (ρ_f / (2 * (1 + R_g)))
  have hδ_g : 0 < δ_g := lt_min hδ_P (div_pos hρ_f (by linarith))
  let U : Set P9Pt := k5Tube δ_g R_g
  have hUO : IsOpen U := d4b1_isOpen_k5Tube δ_g R_g
  have hU_P : U ⊆ k5Tube δ_P R_P := fun z hz =>
    ⟨lt_of_lt_of_le hz.1 (min_le_left _ _), lt_of_lt_of_le hz.2.1 (min_le_left _ _),
     lt_of_lt_of_le hz.2.2.1 (min_le_left _ _), lt_of_lt_of_le hz.2.2.2.1 (min_le_left _ _),
     lt_of_lt_of_le hz.2.2.2.2 (min_le_left _ _)⟩
  refine ⟨δ_g, R_g, hδ_g, h1Rg, fun i => ?_⟩
  let c : Bool × Bool := P.physicalChart i
  let hbMap : P9Pt → (Fin 4 → ℂ) := fun z => d4b1PointEquiv.symm (hitBase c (generationFlatToPhysical z))
  have hhb_mem : MapsTo hbMap U (ball (0 : Fin 4 → ℂ) ρ_f) := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right, d4b1PointEquiv.symm.norm_map, pi_norm_lt_iff hρ_f]
    intro idx
    have hδ_le : δ_g ≤ ρ_f / (2 * (1 + R_g)) := min_le_right _ _
    have h1 : ‖z 0 + z 4 * z 3‖ < ρ_f := by
      calc ‖z 0 + z 4 * z 3‖ ≤ ‖z 0‖ + ‖z 4‖ * ‖z 3‖ := by simpa [norm_mul] using norm_add_le (z 0) (z 4 * z 3)
        _ < δ_g + R_g * δ_g := add_lt_add hz.1 (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_of_lt hz.2.2.2.2) (norm_nonneg _)) (mul_lt_mul_of_pos_left hz.2.2.1 (by linarith)))
        _ = (1 + R_g) * δ_g := by ring
        _ ≤ (1 + R_g) * (ρ_f / (2 * (1 + R_g))) := mul_le_mul_of_nonneg_left hδ_le (by linarith)
        _ = ρ_f / 2 := by
          have hne : (1 + R_g) ≠ 0 := by linarith
          field_simp
        _ < ρ_f := half_lt_self hρ_f
    have h2 : δ_g < ρ_f := by
      have : (1 + R_g) * δ_g ≤ ρ_f / 2 := by
        calc (1 + R_g) * δ_g ≤ (1 + R_g) * (ρ_f / (2 * (1 + R_g))) := mul_le_mul_of_nonneg_left hδ_le (by linarith)
          _ = ρ_f / 2 := by
            have hne : (1 + R_g) ≠ 0 := by linarith
            field_simp
      nlinarith
    unfold hitBase generationFlatToPhysical
    split_ifs <;> simp only [norm_zero, norm_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact hρ_f
    · exact lt_trans hz.2.2.1 h2
    · exact lt_trans hz.2.1 h2
    · exact h1
  have hhb_an : ∀ k : Fin 4, AnalyticOnNhd ℂ (fun z : P9Pt => hbMap z k) U := fun k z _ => by
    have hft : AnalyticAt ℂ generationFlatToPhysical z := d4b1_an_pi fun s => by
      fin_cases s
      · exact d4b1_an_neg (d4b1_an_proj 3 z)
      · exact d4b1_an_proj 1 z
      · exact d4b1_an_add (d4b1_an_proj 0 z) (d4b1_an_mul (d4b1_an_proj 4 z) (d4b1_an_proj 3 z))
      · exact d4b1_an_neg (d4b1_an_proj 2 z)
      · exact d4b1_an_neg (d4b1_an_proj 4 z)
    have hhb : AnalyticAt ℂ (fun w : P9Pt => hitBase c w (finProdFinEquiv.symm k)) (generationFlatToPhysical z) := by
      unfold hitBase; split_ifs
      · exact analyticAt_const
      · exact d4b1_an_proj 0 _
      · exact d4b1_an_proj 1 _
      · exact d4b1_an_proj 2 _
    exact d4b1_an_comp_of hft hhb
  have hhb_sky : ∀ z ∈ U, (∀ s ∈ k5NormalIdx, z s = 0) → ∀ k ∈ Finset.univ, hbMap z k = 0 := fun z _ hz0 k _ => by
    have hsky : z ∈ k5Sky := ⟨hz0 0 (by decide), hz0 1 (by decide), hz0 3 (by decide)⟩
    dsimp only [hbMap]; rw [d4b1_flat_to_phys_sky_hitBase c z hsky, map_zero]; rfl
  have hg_pull : ∀ p q : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => g₁ u.1 (hitBase c (generationFlatToPhysical u.2)) p q) (ball 0 rε_f ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => g₂ u.1 (hitBase c (generationFlatToPhysical u.2)) p q) (ball 0 rε_f ×ˢ U) ∧
      D4b1JetEq k5NormalIdx U N D_f
        (fun u => g₁ u.1 (hitBase c (generationFlatToPhysical u.2)) p q)
        (fun u => g₂ u.1 (hitBase c (generationFlatToPhysical u.2)) p q) := fun p q =>
    ⟨fun u hu => (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_comp_of analyticAt_snd (d4b1_an_pi fun k => hhb_an k u.2 hu.2)))
        ((hgjet p q).1 (u.1, hbMap u.2) ⟨hu.1, hhb_mem hu.2⟩)).congr (Eventually.of_forall fun v => by simp [hbMap]),
     fun u hu => (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_comp_of analyticAt_snd (d4b1_an_pi fun k => hhb_an k u.2 hu.2)))
        ((hgjet p q).2.1 (u.1, hbMap u.2) ⟨hu.1, hhb_mem hu.2⟩)).congr (Eventually.of_forall fun v => by simp [hbMap]),
     fun l hl => (hId 5 k5NormalIdx U hUO).2.2.2.2.2.2.2.2.2.1 _ _ _
        (hEng.2.2.1.1 5 4 k5NormalIdx Finset.univ U (ball 0 ρ_f) hbMap (D_f + 1) _ hUO isOpen_ball hhb_an hhb_mem hhb_sky ((hgjet p q).2.2 l hl))
        fun z _ => by simp [hbMap]⟩
  have hF_pull : ∀ p s : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => F₁ u.1 (hitBase c (generationFlatToPhysical u.2)) p s) (ball 0 rε_f ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => F₂ u.1 (hitBase c (generationFlatToPhysical u.2)) p s) (ball 0 rε_f ×ˢ U) ∧
      D4b1JetEq k5NormalIdx U N D_f
        (fun u => F₁ u.1 (hitBase c (generationFlatToPhysical u.2)) p s)
        (fun u => F₂ u.1 (hitBase c (generationFlatToPhysical u.2)) p s) := fun p s =>
    ⟨fun u hu => (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_comp_of analyticAt_snd (d4b1_an_pi fun k => hhb_an k u.2 hu.2)))
        ((hFjet p s).1 (u.1, hbMap u.2) ⟨hu.1, hhb_mem hu.2⟩)).congr (Eventually.of_forall fun v => by simp [hbMap]),
     fun u hu => (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_comp_of analyticAt_snd (d4b1_an_pi fun k => hhb_an k u.2 hu.2)))
        ((hFjet p s).2.1 (u.1, hbMap u.2) ⟨hu.1, hhb_mem hu.2⟩)).congr (Eventually.of_forall fun v => by simp [hbMap]),
     fun l hl => (hId 5 k5NormalIdx U hUO).2.2.2.2.2.2.2.2.2.1 _ _ _
        (hEng.2.2.1.1 5 4 k5NormalIdx Finset.univ U (ball 0 ρ_f) hbMap (D_f + 1) _ hUO isOpen_ball hhb_an hhb_mem hhb_sky ((hFjet p s).2.2 l hl))
        fun z _ => by simp [hbMap]⟩
  have hgap0 : ∀ z ∈ U, actualHilbertGap P (g₁ 0) (F₁ 0) i z = 0 ∧ actualHilbertGap P (g₂ 0) (F₂ 0) i z = 0 := by
    intro z hz
    have hg0 := hgflat (hbMap z) (hhb_mem hz)
    have hF0 := hFflat (hbMap z) (hhb_mem hz)
    simp only [hbMap, LinearIsometryEquiv.apply_symm_apply] at hg0 hF0
    have hPeq := ((hPCharts i).2 z (hU_P hz)).2.2
    dsimp only [c] at hg0 hF0
    have h1 : hilbertForm (g₁ 0) (F₁ 0) P.physicalChart i (P.toPhysical i z) =
        hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) P.physicalChart i (P.toPhysical i z) := by
      ext v; simp only [hilbertForm, hilbertCovec, canonDir, hToP, hg0.1, hF0.1]
    have h2 : hilbertForm (g₂ 0) (F₂ 0) P.physicalChart i (P.toPhysical i z) =
        hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) P.physicalChart i (P.toPhysical i z) := by
      ext v; simp only [hilbertForm, hilbertCovec, canonDir, hToP, hg0.2, hF0.2]
    exact ⟨by unfold actualHilbertGap; rw [h1, hPeq, sub_self], by unfold actualHilbertGap; rw [h2, hPeq, sub_self]⟩
  have halg := (hEng.1 5 k5NormalIdx U rε_f N D_f hUO hrε_f).1
  have hnd_an : ∀ s : Index, AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => nullDir c (-u.2 2, -u.2 4) s) (ball 0 rε_f ×ˢ U) := fun s u _ => by
    have ha1 : AnalyticAt ℂ (fun q : ℂ × P9Pt => p1Spinor c.1 (-q.2 2) s.1) u := by
      unfold p1Spinor; split_ifs
      · exact analyticAt_const
      · exact d4b1_an_neg (d4b1_an_comp_of analyticAt_snd (d4b1_an_proj 2 u.2))
    have ha2 : AnalyticAt ℂ (fun q : ℂ × P9Pt => p1Spinor c.2 (-q.2 4) s.2) u := by
      unfold p1Spinor; split_ifs
      · exact analyticAt_const
      · exact d4b1_an_neg (d4b1_an_comp_of analyticAt_snd (d4b1_an_proj 4 u.2))
    exact d4b1_an_mul ha1 ha2
  have hcd_an : ∀ p : Index, AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => canonDir (F₁ u.1) c (generationFlatToPhysical u.2) p) (ball 0 rε_f ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => canonDir (F₂ u.1) c (generationFlatToPhysical u.2) p) (ball 0 rε_f ×ˢ U) ∧
      D4b1JetEq k5NormalIdx U N D_f
        (fun u => canonDir (F₁ u.1) c (generationFlatToPhysical u.2) p)
        (fun u => canonDir (F₂ u.1) c (generationFlatToPhysical u.2) p) := fun p => by
    have hrew : ∀ (F : Point → Matrix Index Index ℂ) (z : P9Pt),
        canonDir F c (generationFlatToPhysical z) p =
          ∑ s : Index, F (hitBase c (generationFlatToPhysical z)) p s * nullDir c (-z 2, -z 4) s := fun F z => by
      simp [canonDir, hitDir, Matrix.mulVec, dotProduct, generationFlatToPhysical]
    have hsum := d4b1_jet_sum hEng hId hUO hrε_f Finset.univ
      (fun s u => F₁ u.1 (hitBase c (generationFlatToPhysical u.2)) p s * nullDir c (-u.2 2, -u.2 4) s)
      (fun s u => F₂ u.1 (hitBase c (generationFlatToPhysical u.2)) p s * nullDir c (-u.2 2, -u.2 4) s)
      (fun s _ u hu => d4b1_an_mul ((hF_pull p s).1 u hu) (hnd_an s u hu))
      (fun s _ u hu => d4b1_an_mul ((hF_pull p s).2.1 u hu) (hnd_an s u hu))
      (fun s _ => (halg _ _ _ _ (hF_pull p s).1 (hF_pull p s).2.1 (hnd_an s) (hnd_an s)
        (hF_pull p s).2.2 (fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hUO _)).2.2)
    exact ⟨fun u hu => (d4b1_an_finset_sum Finset.univ _ fun s _ => d4b1_an_mul ((hF_pull p s).1 u hu) (hnd_an s u hu)).congr
        (Eventually.of_forall fun v => (hrew _ _).symm),
      fun u hu => (d4b1_an_finset_sum Finset.univ _ fun s _ => d4b1_an_mul ((hF_pull p s).2.1 u hu) (hnd_an s u hu)).congr
        (Eventually.of_forall fun v => (hrew _ _).symm),
      fun l hl => (hId 5 k5NormalIdx U hUO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hsum l hl) fun z _ => by
        simp only [hrew]⟩
  intro r
  have hclm_an : ∀ q : Index, AnalyticOnNhd ℂ (fun u : ℂ × P9Pt =>
      hitCoordCLM c q (fderiv ℂ generationFlatToPhysical u.2 (PrescribedMoserField.basis r))) (ball 0 rε_f ×ˢ U) := fun q u _ => by
    have hfd_an : AnalyticAt ℂ (fun v : ℂ × P9Pt => fderiv ℂ generationFlatToPhysical v.2 (PrescribedMoserField.basis r)) u := by
      have hfn : (fun v : ℂ × P9Pt => fderiv ℂ generationFlatToPhysical v.2 (PrescribedMoserField.basis r)) =
          fun v => ![-(PrescribedMoserField.basis r) 3, (PrescribedMoserField.basis r) 1,
            (PrescribedMoserField.basis r) 0 + v.2 4 * (PrescribedMoserField.basis r) 3 + (PrescribedMoserField.basis r) 4 * v.2 3,
            -(PrescribedMoserField.basis r) 2, -(PrescribedMoserField.basis r) 4] :=
        funext fun v => d4b1_flat_to_phys_fderiv v.2 _
      rw [hfn]; refine d4b1_an_pi fun k => ?_; fin_cases k
      · exact analyticAt_const
      · exact analyticAt_const
      · exact d4b1_an_add (d4b1_an_add analyticAt_const (d4b1_an_mul (d4b1_an_comp_of analyticAt_snd (d4b1_an_proj 4 u.2)) analyticAt_const))
          (d4b1_an_mul analyticAt_const (d4b1_an_comp_of analyticAt_snd (d4b1_an_proj 3 u.2)))
      · exact analyticAt_const
      · exact analyticAt_const
    exact d4b1_an_comp_of hfd_an ((hitCoordCLM c q).analyticAt _)
  have hterm : ∀ q : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt =>
        hilbertCovec (g₁ u.1) (F₁ u.1) c (generationFlatToPhysical u.2) q *
          hitCoordCLM c q (fderiv ℂ generationFlatToPhysical u.2 (PrescribedMoserField.basis r))) (ball 0 rε_f ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt =>
        hilbertCovec (g₂ u.1) (F₂ u.1) c (generationFlatToPhysical u.2) q *
          hitCoordCLM c q (fderiv ℂ generationFlatToPhysical u.2 (PrescribedMoserField.basis r))) (ball 0 rε_f ×ˢ U) ∧
      D4b1JetEq k5NormalIdx U N D_f
        (fun u => hilbertCovec (g₁ u.1) (F₁ u.1) c (generationFlatToPhysical u.2) q *
          hitCoordCLM c q (fderiv ℂ generationFlatToPhysical u.2 (PrescribedMoserField.basis r)))
        (fun u => hilbertCovec (g₂ u.1) (F₂ u.1) c (generationFlatToPhysical u.2) q *
          hitCoordCLM c q (fderiv ℂ generationFlatToPhysical u.2 (PrescribedMoserField.basis r))) := fun q => by
    have hcov_j := d4b1_jet_sum hEng hId hUO hrε_f Finset.univ
      (fun p u => canonDir (F₁ u.1) c (generationFlatToPhysical u.2) p * g₁ u.1 (hitBase c (generationFlatToPhysical u.2)) p q)
      (fun p u => canonDir (F₂ u.1) c (generationFlatToPhysical u.2) p * g₂ u.1 (hitBase c (generationFlatToPhysical u.2)) p q)
      (fun p _ u hu => d4b1_an_mul ((hcd_an p).1 u hu) ((hg_pull p q).1 u hu))
      (fun p _ u hu => d4b1_an_mul ((hcd_an p).2.1 u hu) ((hg_pull p q).2.1 u hu))
      (fun p _ => (halg _ _ _ _ (hcd_an p).1 (hcd_an p).2.1 (hg_pull p q).1 (hg_pull p q).2.1 (hcd_an p).2.2 (hg_pull p q).2.2).2.2)
    have hcov_a1 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => hilbertCovec (g₁ u.1) (F₁ u.1) c (generationFlatToPhysical u.2) q) (ball 0 rε_f ×ˢ U) :=
      fun u hu => d4b1_an_finset_sum Finset.univ _ fun p _ => d4b1_an_mul ((hcd_an p).1 u hu) ((hg_pull p q).1 u hu)
    have hcov_a2 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => hilbertCovec (g₂ u.1) (F₂ u.1) c (generationFlatToPhysical u.2) q) (ball 0 rε_f ×ˢ U) :=
      fun u hu => d4b1_an_finset_sum Finset.univ _ fun p _ => d4b1_an_mul ((hcd_an p).2.1 u hu) ((hg_pull p q).2.1 u hu)
    exact ⟨fun u hu => d4b1_an_mul (hcov_a1 u hu) (hclm_an q u hu),
      fun u hu => d4b1_an_mul (hcov_a2 u hu) (hclm_an q u hu),
      (halg _ _ _ _ hcov_a1 hcov_a2 (hclm_an q) (hclm_an q) hcov_j
        (fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hUO _)).2.2⟩
  have hsum_q := d4b1_jet_sum hEng hId hUO hrε_f Finset.univ _ _
    (fun q _ => (hterm q).1) (fun q _ => (hterm q).2.1) (fun q _ => (hterm q).2.2)
  have hk5_an : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => k5AlphaCLM u.2 (PrescribedMoserField.basis r)) (ball 0 rε_f ×ˢ U) := fun u _ => by
    have hrew : (fun v : ℂ × P9Pt => k5AlphaCLM v.2 (PrescribedMoserField.basis r)) =
        fun v => (PrescribedMoserField.basis r) 0 + v.2 2 * (PrescribedMoserField.basis r) 1 + v.2 3 * (PrescribedMoserField.basis r) 4 := by
      funext v; simp [k5AlphaCLM]
    rw [hrew]
    exact d4b1_an_add (d4b1_an_add analyticAt_const (d4b1_an_mul (d4b1_an_comp_of analyticAt_snd (d4b1_an_proj 2 u.2)) analyticAt_const))
      (d4b1_an_mul (d4b1_an_comp_of analyticAt_snd (d4b1_an_proj 3 u.2)) analyticAt_const)
  have hgap_rew : ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (z : P9Pt),
      actualHilbertGap P g F i z (PrescribedMoserField.basis r) =
        generationHilbertFrameSign i *
          (∑ q : Index, hilbertCovec g F c (generationFlatToPhysical z) q *
            hitCoordCLM c q (fderiv ℂ generationFlatToPhysical z (PrescribedMoserField.basis r))) -
        k5AlphaCLM z (PrescribedMoserField.basis r) := fun g F z => by
    dsimp only [c]; simp [actualHilbertGap, hilbertForm, hToP]
  have hs1 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => ∑ q : Index, hilbertCovec (g₁ u.1) (F₁ u.1) c (generationFlatToPhysical u.2) q *
      hitCoordCLM c q (fderiv ℂ generationFlatToPhysical u.2 (PrescribedMoserField.basis r))) (ball 0 rε_f ×ˢ U) :=
    fun u hu => d4b1_an_finset_sum Finset.univ _ fun q _ => (hterm q).1 u hu
  have hs2 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => ∑ q : Index, hilbertCovec (g₂ u.1) (F₂ u.1) c (generationFlatToPhysical u.2) q *
      hitCoordCLM c q (fderiv ℂ generationFlatToPhysical u.2 (PrescribedMoserField.basis r))) (ball 0 rε_f ×ˢ U) :=
    fun u hu => d4b1_an_finset_sum Finset.univ _ fun q _ => (hterm q).2.1 u hu
  have hmul_s := (halg (fun _ => generationHilbertFrameSign i) (fun _ => generationHilbertFrameSign i) _ _
    analyticOnNhd_const analyticOnNhd_const hs1 hs2
    (fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hUO _) hsum_q).2.2
  have hsub_s := (halg _ _ _ _ (fun u hu => d4b1_an_mul analyticAt_const (hs1 u hu))
    (fun u hu => d4b1_an_mul analyticAt_const (hs2 u hu)) hk5_an hk5_an hmul_s
    (fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hUO _)).2.1
  exact ⟨fun u hu => (d4b1_an_sub (d4b1_an_mul analyticAt_const (hs1 u hu)) (hk5_an u hu)).congr (Eventually.of_forall fun v => (hgap_rew _ _ _).symm),
    fun u hu => (d4b1_an_sub (d4b1_an_mul analyticAt_const (hs2 u hu)) (hk5_an u hu)).congr (Eventually.of_forall fun v => (hgap_rew _ _ _).symm),
    hgap0,
    fun l hl => (hId 5 k5NormalIdx U hUO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hsub_s l hl) fun z _ => by
      simp only [hgap_rew]⟩

/-- Step 4B: `actualMoserRescaledField` is jointly analytic near `(0, s, z)`, vanishes at `ε = 0`, and agrees to `(N, D_f - 1)` uniformly in `s : Segment`. -/
private def d4b1MoserA (P : GenerationPresentation) (g : ℂ → MetricField)
    (F : ℂ → Point → Matrix Index Index ℂ) (i : K5Chart) (v : ℂ × ℂ × P9Pt) (r : Fin 5) : ℂ :=
  generationMoserPathForm (actualHilbertGap P (g v.1) (F v.1) i) (3 * v.2.1 - 1) v.2.2 (PrescribedMoserField.basis r)

private def d4b1MoserOmega (P : GenerationPresentation) (g : ℂ → MetricField)
    (F : ℂ → Point → Matrix Index Index ℂ) (i : K5Chart) (v : ℂ × ℂ × P9Pt) (j r : Fin 5) : ℂ :=
  formDeriv (generationMoserPathForm (actualHilbertGap P (g v.1) (F v.1) i) (3 * v.2.1 - 1)) v.2.2
    (PrescribedMoserField.basis j) (PrescribedMoserField.basis r)

private def d4b1MoserS (P : GenerationPresentation) (g : ℂ → MetricField)
    (F : ℂ → Point → Matrix Index Index ℂ) (i : K5Chart) (v : ℂ × ℂ × P9Pt) : Matrix (Fin 5) (Fin 5) ℂ :=
  PrescribedMoserField.system (d4b1MoserA P g F i v) (d4b1MoserOmega P g F i v)

private theorem d4b1_moser_rescaled_apply (P : GenerationPresentation) (g : ℂ → MetricField)
    (F : ℂ → Point → Matrix Index Index ℂ) (i : K5Chart) (v : ℂ × ℂ × P9Pt) (a : Fin 5) :
    actualMoserRescaledField P i g F v a =
      (3 : ℂ) * ∑ b : Fin 5, (d4b1MoserS P g F i v)⁻¹ a b *
        PrescribedMoserField.rhs (d4b1MoserA P g F i v)
          (fun r => actualHilbertGap P (g v.1) (F v.1) i v.2.2 (PrescribedMoserField.basis r)) b := by
  unfold d4b1MoserS d4b1MoserA d4b1MoserOmega
  simp [actualMoserRescaledField, actualGenerationMoserField, PrescribedMoserField.canonicalField,
    Matrix.mulVec, dotProduct]

private theorem d4b1_step4b_moser_field_box
    (P : GenerationPresentation)
    (g₁ g₂ : ℂ → MetricField) (F₁ F₂ : ℂ → Point → Matrix Index Index ℂ)
    {rε_f δ_g R_g : ℝ} (hrε_f : 0 < rε_f) (hδ_g : 0 < δ_g) (h1Rg : 1 < R_g)
    (hGap : ∀ (i : K5Chart) (r : Fin 5),
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => actualHilbertGap P (g₁ u.1) (F₁ u.1) i u.2 (PrescribedMoserField.basis r))
        (ball 0 rε_f ×ˢ k5Tube δ_g R_g) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => actualHilbertGap P (g₂ u.1) (F₂ u.1) i u.2 (PrescribedMoserField.basis r))
        (ball 0 rε_f ×ˢ k5Tube δ_g R_g) ∧
      (∀ z ∈ k5Tube δ_g R_g, actualHilbertGap P (g₁ 0) (F₁ 0) i z = 0 ∧ actualHilbertGap P (g₂ 0) (F₂ 0) i z = 0)) :
    let Ug : Set P9Pt := k5Tube δ_g R_g
    let a₁ := d4b1MoserA P g₁ F₁
    let a₂ := d4b1MoserA P g₂ F₂
    let ω₁ := d4b1MoserOmega P g₁ F₁
    let ω₂ := d4b1MoserOmega P g₂ F₂
    let S₁ := d4b1MoserS P g₁ F₁
    let S₂ := d4b1MoserS P g₂ F₂
    ∃ rε_v δ_v R_v : ℝ, 0 < rε_v ∧ 0 < δ_v ∧ 1 < R_v ∧ rε_v ≤ rε_f ∧ δ_v ≤ δ_g ∧ R_v ≤ R_g ∧
      (∀ i r (v : ℂ × ℂ × P9Pt), v.1 ∈ ball 0 rε_f → v.2.2 ∈ Ug → AnalyticAt ℂ (fun q => a₁ i q r) v ∧ AnalyticAt ℂ (fun q => a₂ i q r) v) ∧
      (∀ i (v : ℂ × ℂ × P9Pt), v.1 ∈ ball 0 rε_f → v.2.2 ∈ Ug → ∀ j r : Fin 5,
        ω₁ i v j r = formDeriv k5AlphaCLM v.2.2 (PrescribedMoserField.basis j) (PrescribedMoserField.basis r) +
          (3 * v.2.1 - 1) * (k5PD j (fun w => actualHilbertGap P (g₁ v.1) (F₁ v.1) i w (PrescribedMoserField.basis r)) v.2.2 -
            k5PD r (fun w => actualHilbertGap P (g₁ v.1) (F₁ v.1) i w (PrescribedMoserField.basis j)) v.2.2) ∧
        ω₂ i v j r = formDeriv k5AlphaCLM v.2.2 (PrescribedMoserField.basis j) (PrescribedMoserField.basis r) +
          (3 * v.2.1 - 1) * (k5PD j (fun w => actualHilbertGap P (g₂ v.1) (F₂ v.1) i w (PrescribedMoserField.basis r)) v.2.2 -
            k5PD r (fun w => actualHilbertGap P (g₂ v.1) (F₂ v.1) i w (PrescribedMoserField.basis j)) v.2.2)) ∧
      (∀ i j r (v : ℂ × ℂ × P9Pt), v.1 ∈ ball 0 rε_f → v.2.2 ∈ Ug → AnalyticAt ℂ (fun q => ω₁ i q j r) v ∧ AnalyticAt ℂ (fun q => ω₂ i q j r) v) ∧
      (∀ i (t : ℂ) (z : P9Pt), z ∈ Ug → S₁ i (0, t, z) = PrescribedMoserField.flatRows (z 2) (z 3) ∧ S₂ i (0, t, z) = PrescribedMoserField.flatRows (z 2) (z 3)) ∧
      (∀ q ∈ ball (0 : ℂ) rε_v ×ˢ k5Tube δ_v R_v, ∀ (i : K5Chart) (s : Segment),
        (S₁ i (q.1, ((s : ℝ) : ℂ), q.2)).det ≠ 0 ∧ (S₂ i (q.1, ((s : ℝ) : ℂ), q.2)).det ≠ 0) ∧
      (∀ (i : K5Chart) (v : ℂ × ℂ × P9Pt), v.1 ∈ ball 0 rε_f → v.2.2 ∈ Ug →
        (S₁ i v).det ≠ 0 → (S₂ i v).det ≠ 0 →
        AnalyticAt ℂ (actualMoserRescaledField P i g₁ F₁) v ∧ AnalyticAt ℂ (actualMoserRescaledField P i g₂ F₂) v) := by
  let Ug : Set P9Pt := k5Tube δ_g R_g
  have hUgO : IsOpen Ug := d4b1_isOpen_k5Tube δ_g R_g
  -- Components `a_k(i, ε, t, z, r)` and `ω_k(i, ε, t, z, j, r)` of `generationMoserPathForm (gap_k) (3*t - 1)`
  let a₁ : K5Chart → ℂ × ℂ × P9Pt → Fin 5 → ℂ := fun i v r =>
    generationMoserPathForm (actualHilbertGap P (g₁ v.1) (F₁ v.1) i) (3 * v.2.1 - 1) v.2.2 (PrescribedMoserField.basis r)
  let a₂ : K5Chart → ℂ × ℂ × P9Pt → Fin 5 → ℂ := fun i v r =>
    generationMoserPathForm (actualHilbertGap P (g₂ v.1) (F₂ v.1) i) (3 * v.2.1 - 1) v.2.2 (PrescribedMoserField.basis r)
  let ω₁ : K5Chart → ℂ × ℂ × P9Pt → Matrix (Fin 5) (Fin 5) ℂ := fun i v j r =>
    formDeriv (generationMoserPathForm (actualHilbertGap P (g₁ v.1) (F₁ v.1) i) (3 * v.2.1 - 1)) v.2.2
      (PrescribedMoserField.basis j) (PrescribedMoserField.basis r)
  let ω₂ : K5Chart → ℂ × ℂ × P9Pt → Matrix (Fin 5) (Fin 5) ℂ := fun i v j r =>
    formDeriv (generationMoserPathForm (actualHilbertGap P (g₂ v.1) (F₂ v.1) i) (3 * v.2.1 - 1)) v.2.2
      (PrescribedMoserField.basis j) (PrescribedMoserField.basis r)
  have ha_an : ∀ i r (v : ℂ × ℂ × P9Pt), v.1 ∈ ball 0 rε_f → v.2.2 ∈ Ug →
      AnalyticAt ℂ (fun q => a₁ i q r) v ∧ AnalyticAt ℂ (fun q => a₂ i q r) v := fun i r v h1 h2 => by
    have hpr : AnalyticAt ℂ (fun q : ℂ × ℂ × P9Pt => (q.1, q.2.2)) v :=
      analyticAt_fst.prod (d4b1_an_comp_of analyticAt_snd analyticAt_snd)
    have ht : AnalyticAt ℂ (fun q : ℂ × ℂ × P9Pt => 3 * q.2.1 - 1) v :=
      d4b1_an_sub (d4b1_an_mul analyticAt_const (d4b1_an_comp_of analyticAt_snd analyticAt_fst)) analyticAt_const
    have hk : AnalyticAt ℂ (fun q : ℂ × ℂ × P9Pt => k5AlphaCLM q.2.2 (PrescribedMoserField.basis r)) v := by
      have hrew : (fun q : ℂ × ℂ × P9Pt => k5AlphaCLM q.2.2 (PrescribedMoserField.basis r)) =
          fun q => (PrescribedMoserField.basis r) 0 + q.2.2 2 * (PrescribedMoserField.basis r) 1 + q.2.2 3 * (PrescribedMoserField.basis r) 4 := by
        funext q; simp [k5AlphaCLM]
      rw [hrew]
      have hz := d4b1_an_comp_of analyticAt_snd (analyticAt_snd (p := (v.2.1, v.2.2)))
      exact d4b1_an_add (d4b1_an_add analyticAt_const (d4b1_an_mul (d4b1_an_comp_of hz (d4b1_an_proj 2 v.2.2)) analyticAt_const))
        (d4b1_an_mul (d4b1_an_comp_of hz (d4b1_an_proj 3 v.2.2)) analyticAt_const)
    exact ⟨d4b1_an_add hk (d4b1_an_mul ht (d4b1_an_comp_of hpr ((hGap i r).1 (v.1, v.2.2) ⟨h1, h2⟩))),
      d4b1_an_add hk (d4b1_an_mul ht (d4b1_an_comp_of hpr ((hGap i r).2.1 (v.1, v.2.2) ⟨h1, h2⟩)))⟩
  have hω_rew : ∀ i (v : ℂ × ℂ × P9Pt), v.1 ∈ ball 0 rε_f → v.2.2 ∈ Ug → ∀ j r : Fin 5,
      ω₁ i v j r = formDeriv k5AlphaCLM v.2.2 (PrescribedMoserField.basis j) (PrescribedMoserField.basis r) +
        (3 * v.2.1 - 1) * (k5PD j (fun w => actualHilbertGap P (g₁ v.1) (F₁ v.1) i w (PrescribedMoserField.basis r)) v.2.2 -
          k5PD r (fun w => actualHilbertGap P (g₁ v.1) (F₁ v.1) i w (PrescribedMoserField.basis j)) v.2.2) ∧
      ω₂ i v j r = formDeriv k5AlphaCLM v.2.2 (PrescribedMoserField.basis j) (PrescribedMoserField.basis r) +
        (3 * v.2.1 - 1) * (k5PD j (fun w => actualHilbertGap P (g₂ v.1) (F₂ v.1) i w (PrescribedMoserField.basis r)) v.2.2 -
          k5PD r (fun w => actualHilbertGap P (g₂ v.1) (F₂ v.1) i w (PrescribedMoserField.basis j)) v.2.2) := by
    intro i v h1 h2 j r
    have hk_d : ∀ s : Fin 5, DifferentiableAt ℂ (fun w => k5AlphaCLM w (PrescribedMoserField.basis s)) v.2.2 := fun s => by
      have hrew : (fun w : P9Pt => k5AlphaCLM w (PrescribedMoserField.basis s)) =
          fun w => (PrescribedMoserField.basis s) 0 + w 2 * (PrescribedMoserField.basis s) 1 + w 3 * (PrescribedMoserField.basis s) 4 := by
        funext w; simp [k5AlphaCLM]
      rw [hrew]; exact (d4b1_an_add (d4b1_an_add analyticAt_const (d4b1_an_mul (d4b1_an_proj 2 v.2.2) analyticAt_const))
        (d4b1_an_mul (d4b1_an_proj 3 v.2.2) analyticAt_const)).differentiableAt
    have hg1_d : ∀ s : Fin 5, DifferentiableAt ℂ (fun w => actualHilbertGap P (g₁ v.1) (F₁ v.1) i w (PrescribedMoserField.basis s)) v.2.2 :=
      fun s => (d4b1_an_slice_snd ((hGap i s).1 (v.1, v.2.2) ⟨h1, h2⟩)).differentiableAt
    have hg2_d : ∀ s : Fin 5, DifferentiableAt ℂ (fun w => actualHilbertGap P (g₂ v.1) (F₂ v.1) i w (PrescribedMoserField.basis s)) v.2.2 :=
      fun s => (d4b1_an_slice_snd ((hGap i s).2.1 (v.1, v.2.2) ⟨h1, h2⟩)).differentiableAt
    have hstep : ∀ (γ : P9Pt → P9Pt →L[ℂ] ℂ), (∀ s, DifferentiableAt ℂ (fun w => γ w (PrescribedMoserField.basis s)) v.2.2) →
        formDeriv (generationMoserPathForm γ (3 * v.2.1 - 1)) v.2.2 (PrescribedMoserField.basis j) (PrescribedMoserField.basis r) =
          formDeriv k5AlphaCLM v.2.2 (PrescribedMoserField.basis j) (PrescribedMoserField.basis r) +
          (3 * v.2.1 - 1) * (k5PD j (fun w => γ w (PrescribedMoserField.basis r)) v.2.2 -
            k5PD r (fun w => γ w (PrescribedMoserField.basis j)) v.2.2) := by
      intro γ hγ
      rw [d4b1_formDeriv_eq_k5PD (fun s => (hk_d s).add ((hγ s).const_mul _)), d4b1_formDeriv_eq_k5PD hk_d]
      have hpd_lin : ∀ a b : Fin 5, k5PD a (fun w => generationMoserPathForm γ (3 * v.2.1 - 1) w (PrescribedMoserField.basis b)) v.2.2 =
          k5PD a (fun w => k5AlphaCLM w (PrescribedMoserField.basis b)) v.2.2 +
          (3 * v.2.1 - 1) * k5PD a (fun w => γ w (PrescribedMoserField.basis b)) v.2.2 := fun a b => by
        unfold k5PD generationMoserPathForm
        have hhd := (hk_d b).hasFDerivAt.add ((hγ b).hasFDerivAt.const_smul (3 * v.2.1 - 1))
        have heq : fderiv ℂ (fun w => k5AlphaCLM w (PrescribedMoserField.basis b) + (3 * v.2.1 - 1) * γ w (PrescribedMoserField.basis b)) v.2.2 =
            fderiv ℂ (fun w => k5AlphaCLM w (PrescribedMoserField.basis b)) v.2.2 +
            (3 * v.2.1 - 1) • fderiv ℂ (fun w => γ w (PrescribedMoserField.basis b)) v.2.2 := hhd.fderiv
        simpa [add_apply, smul_eq_mul] using
          congrArg (fun L => L (Pi.single a 1)) heq
      rw [hpd_lin j r, hpd_lin r j]; ring
    exact ⟨hstep _ hg1_d, hstep _ hg2_d⟩
  have hω_an : ∀ i j r (v : ℂ × ℂ × P9Pt), v.1 ∈ ball 0 rε_f → v.2.2 ∈ Ug →
      AnalyticAt ℂ (fun q => ω₁ i q j r) v ∧ AnalyticAt ℂ (fun q => ω₂ i q j r) v := fun i j r v h1 h2 => by
    have hpr : AnalyticAt ℂ (fun q : ℂ × ℂ × P9Pt => (q.1, q.2.2)) v :=
      analyticAt_fst.prod (d4b1_an_comp_of analyticAt_snd analyticAt_snd)
    have ht : AnalyticAt ℂ (fun q : ℂ × ℂ × P9Pt => 3 * q.2.1 - 1) v :=
      d4b1_an_sub (d4b1_an_mul analyticAt_const (d4b1_an_comp_of analyticAt_snd analyticAt_fst)) analyticAt_const
    have hnb : ∀ᶠ q : ℂ × ℂ × P9Pt in 𝓝 v, q.1 ∈ ball 0 rε_f ∧ q.2.2 ∈ Ug :=
      Filter.Eventually.and (continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h1))
        ((continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds (hUgO.mem_nhds h2))
    have hpd1_r := d4b1_an_k5PD_joint hUgO hrε_f (hGap i r).1 j (v.1, v.2.2) ⟨h1, h2⟩
    have hpd1_j := d4b1_an_k5PD_joint hUgO hrε_f (hGap i j).1 r (v.1, v.2.2) ⟨h1, h2⟩
    have hpd2_r := d4b1_an_k5PD_joint hUgO hrε_f (hGap i r).2.1 j (v.1, v.2.2) ⟨h1, h2⟩
    have hpd2_j := d4b1_an_k5PD_joint hUgO hrε_f (hGap i j).2.1 r (v.1, v.2.2) ⟨h1, h2⟩
    have hkc : AnalyticAt ℂ (fun q : ℂ × ℂ × P9Pt => formDeriv k5AlphaCLM q.2.2 (PrescribedMoserField.basis j) (PrescribedMoserField.basis r)) v := by
      have hfd : ∀ z : P9Pt, formDeriv k5AlphaCLM z (PrescribedMoserField.basis j) (PrescribedMoserField.basis r) =
          ((PrescribedMoserField.basis j) 2 * (PrescribedMoserField.basis r) 1 + (PrescribedMoserField.basis j) 3 * (PrescribedMoserField.basis r) 4) -
          ((PrescribedMoserField.basis r) 2 * (PrescribedMoserField.basis j) 1 + (PrescribedMoserField.basis r) 3 * (PrescribedMoserField.basis j) 4) := fun z => by
        have hd : HasFDerivAt k5AlphaCLM
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (2 : Fin 5)).smulRight
                (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (1 : Fin 5))) +
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (3 : Fin 5)).smulRight
                (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (4 : Fin 5)))) z :=
          ((((hasFDerivAt_apply (𝕜 := ℂ) (2 : Fin 5) z).smul_const
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (1 : Fin 5))).const_add
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (0 : Fin 5))).fun_add
            ((hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 5) z).smul_const
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (4 : Fin 5)))).congr_of_eventuallyEq
            (Eventually.of_forall fun y => by ext v; simp [k5AlphaCLM])
        unfold formDeriv; rw [hd.fderiv]
        simp only [add_apply, ContinuousLinearMap.smulRight_apply,
          smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      exact analyticAt_const.congr (Eventually.of_forall fun q => (hfd q.2.2).symm)
    exact ⟨(d4b1_an_add hkc (d4b1_an_mul ht (d4b1_an_sub (d4b1_an_comp_of hpr hpd1_r) (d4b1_an_comp_of hpr hpd1_j)))).congr
        (hnb.mono fun q hq => (hω_rew i q hq.1 hq.2 j r).1.symm),
      (d4b1_an_add hkc (d4b1_an_mul ht (d4b1_an_sub (d4b1_an_comp_of hpr hpd2_r) (d4b1_an_comp_of hpr hpd2_j)))).congr
        (hnb.mono fun q hq => (hω_rew i q hq.1 hq.2 j r).2.symm)⟩
  let S₁ : K5Chart → ℂ × ℂ × P9Pt → Matrix (Fin 5) (Fin 5) ℂ := fun i v => PrescribedMoserField.system (a₁ i v) (ω₁ i v)
  let S₂ : K5Chart → ℂ × ℂ × P9Pt → Matrix (Fin 5) (Fin 5) ℂ := fun i v => PrescribedMoserField.system (a₂ i v) (ω₂ i v)
  have hS_an : ∀ i p q (v : ℂ × ℂ × P9Pt), v.1 ∈ ball 0 rε_f → v.2.2 ∈ Ug →
      AnalyticAt ℂ (fun w => S₁ i w p q) v ∧ AnalyticAt ℂ (fun w => S₂ i w p q) v := fun i p q v h1 h2 => by
    refine Fin.cases (ha_an i q v h1 h2) (fun r => ?_) p
    exact ⟨d4b1_an_sub (d4b1_an_mul (ha_an i 0 v h1 h2).1 (hω_an i q r.succ v h1 h2).1)
        (d4b1_an_mul (ha_an i r.succ v h1 h2).1 (hω_an i q 0 v h1 h2).1),
      d4b1_an_sub (d4b1_an_mul (ha_an i 0 v h1 h2).2 (hω_an i q r.succ v h1 h2).2)
        (d4b1_an_mul (ha_an i r.succ v h1 h2).2 (hω_an i q 0 v h1 h2).2)⟩
  have hS0 : ∀ i (t : ℂ) (z : P9Pt), z ∈ Ug →
      S₁ i (0, t, z) = PrescribedMoserField.flatRows (z 2) (z 3) ∧
      S₂ i (0, t, z) = PrescribedMoserField.flatRows (z 2) (z 3) := fun i t z hz => by
    have h0 := (hGap i 0).2.2
    have hα1 : generationMoserPathForm (actualHilbertGap P (g₁ 0) (F₁ 0) i) (3 * t - 1) =ᶠ[𝓝 z] k5AlphaCLM :=
      Filter.Eventually.mono (hUgO.mem_nhds hz) fun w hw => by ext v; simp [generationMoserPathForm, (h0 w hw).1]
    have hα2 : generationMoserPathForm (actualHilbertGap P (g₂ 0) (F₂ 0) i) (3 * t - 1) =ᶠ[𝓝 z] k5AlphaCLM :=
      Filter.Eventually.mono (hUgO.mem_nhds hz) fun w hw => by ext v; simp [generationMoserPathForm, (h0 w hw).2]
    have hfd1 : ∀ j r, ω₁ i (0, t, z) j r = formDeriv k5AlphaCLM z (PrescribedMoserField.basis j) (PrescribedMoserField.basis r) := fun j r => by
      dsimp only [ω₁]; unfold formDeriv; rw [Filter.EventuallyEq.fderiv_eq hα1]
    have hfd2 : ∀ j r, ω₂ i (0, t, z) j r = formDeriv k5AlphaCLM z (PrescribedMoserField.basis j) (PrescribedMoserField.basis r) := fun j r => by
      dsimp only [ω₂]; unfold formDeriv; rw [Filter.EventuallyEq.fderiv_eq hα2]
    have ha1 : ∀ r, a₁ i (0, t, z) r = k5AlphaCLM z (PrescribedMoserField.basis r) := fun r => by
      dsimp only [a₁]; rw [hα1.eq_of_nhds]
    have ha2 : ∀ r, a₂ i (0, t, z) r = k5AlphaCLM z (PrescribedMoserField.basis r) := fun r => by
      dsimp only [a₂]; rw [hα2.eq_of_nhds]
    constructor
    · dsimp only [S₁]; rw [show a₁ i (0, t, z) = _ from funext ha1, show ω₁ i (0, t, z) = _ from Matrix.ext hfd1]; exact d4b1_system_k5Alpha z
    · dsimp only [S₂]; rw [show a₂ i (0, t, z) = _ from funext ha2, show ω₂ i (0, t, z) = _ from Matrix.ext hfd2]; exact d4b1_system_k5Alpha z
  -- By compactness of `Segment` and `CompactModelSky`, obtain `rε_v, δ_v, R_v` where `det S_k ≠ 0` for all `i, s`!
  have hloc : ∀ z : P9Pt, CompactModelSky z → ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
      q.1 ∈ ball 0 rε_f ∧ q.2 ∈ Ug ∧ ∀ (i : K5Chart) (s : Segment), (S₁ i (q.1, ((s : ℝ) : ℂ), q.2)).det ≠ 0 ∧ (S₂ i (q.1, ((s : ℝ) : ℂ), q.2)).det ≠ 0 := by
    intro z hz
    have hzUg : z ∈ Ug := ⟨by simpa [hz.1.1] using hδ_g, by simpa [hz.1.2.1] using hδ_g, by simpa [hz.1.2.2] using hδ_g,
      lt_of_le_of_lt hz.2.1 h1Rg, lt_of_le_of_lt hz.2.2 h1Rg⟩
    have hmem : ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), z), q.1 ∈ ball 0 rε_f ∧ q.2 ∈ Ug :=
      Filter.Eventually.and (continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_f)))
        (continuous_snd.continuousAt.preimage_mem_nhds (hUgO.mem_nhds hzUg))
    have hall_i : ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), z), ∀ i : K5Chart, ∀ s : Segment,
        (S₁ i (q.1, ((s : ℝ) : ℂ), q.2)).det ≠ 0 ∧ (S₂ i (q.1, ((s : ℝ) : ℂ), q.2)).det ≠ 0 := by
      refine Filter.eventually_all.mpr fun i => ?_
      have hseg : ∀ s : Segment, ∃ V : Set (ℂ × P9Pt), V ∈ 𝓝 ((0 : ℂ), z) ∧ ∃ W : Set Segment, W ∈ 𝓝 s ∧
          ∀ q ∈ V, ∀ t ∈ W, (S₁ i (q.1, ((t : ℝ) : ℂ), q.2)).det ≠ 0 ∧ (S₂ i (q.1, ((t : ℝ) : ℂ), q.2)).det ≠ 0 := fun s => by
        have h1 : ContinuousAt (fun p : (ℂ × P9Pt) × Segment => (S₁ i (p.1.1, ((p.2 : ℝ) : ℂ), p.1.2)).det) (((0 : ℂ), z), s) := by
          have hmap : ContinuousAt (fun p : (ℂ × P9Pt) × Segment => (p.1.1, ((p.2 : ℝ) : ℂ), p.1.2)) (((0 : ℂ), z), s) :=
            (continuous_fst.comp continuous_fst).continuousAt.prodMk
              ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).continuousAt.prodMk
                (continuous_snd.comp continuous_fst).continuousAt)
          have hd1 : AnalyticAt ℂ (fun v : ℂ × ℂ × P9Pt => (S₁ i v).det) (0, ((s : ℝ) : ℂ), z) :=
            d4b1_an_matrix_det (E := ℂ × ℂ × P9Pt) (ι := Fin 5) (A := S₁ i)
              (fun a b => (hS_an i a b (0, ((s : ℝ) : ℂ), z) (Metric.mem_ball_self hrε_f) hzUg).1)
          exact d4b1_cont_det_comp (A := S₁ i) hmap hd1.continuousAt
        have h2 : ContinuousAt (fun p : (ℂ × P9Pt) × Segment => (S₂ i (p.1.1, ((p.2 : ℝ) : ℂ), p.1.2)).det) (((0 : ℂ), z), s) := by
          have hmap : ContinuousAt (fun p : (ℂ × P9Pt) × Segment => (p.1.1, ((p.2 : ℝ) : ℂ), p.1.2)) (((0 : ℂ), z), s) :=
            (continuous_fst.comp continuous_fst).continuousAt.prodMk
              ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).continuousAt.prodMk
                (continuous_snd.comp continuous_fst).continuousAt)
          have hd2 : AnalyticAt ℂ (fun v : ℂ × ℂ × P9Pt => (S₂ i v).det) (0, ((s : ℝ) : ℂ), z) :=
            d4b1_an_matrix_det (E := ℂ × ℂ × P9Pt) (ι := Fin 5) (A := S₂ i)
              (fun a b => (hS_an i a b (0, ((s : ℝ) : ℂ), z) (Metric.mem_ball_self hrε_f) hzUg).2)
          exact d4b1_cont_det_comp (A := S₂ i) hmap hd2.continuousAt
        have hev := (h1.eventually_ne (by dsimp only; rw [(hS0 i _ z hzUg).1]; exact d4b1_flatRowsUnit _ _)).and
          (h2.eventually_ne (by dsimp only; rw [(hS0 i _ z hzUg).2]; exact d4b1_flatRowsUnit _ _))
        rw [nhds_prod_eq] at hev
        obtain ⟨V, hV, W, hW, hVW⟩ := Filter.eventually_prod_iff.mp hev
        exact ⟨V, hV, W, hW, fun q hq t ht => hVW hq ht⟩
      classical
      choose V hV W hW hVW using hseg
      obtain ⟨finS, -, hfinS⟩ := isCompact_univ.elim_nhds_subcover (fun s : Segment => W s) fun s _ => hW s
      refine Filter.Eventually.mono ((Filter.biInter_finset_mem finS).mpr fun s _ => hV s) fun q hq t => ?_
      obtain ⟨s, hs, hts⟩ := Set.mem_iUnion₂.mp (hfinS (Set.mem_univ t))
      exact hVW s q (Set.mem_iInter₂.mp hq s hs) t hts
    exact (hmem.and hall_i).mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
  obtain ⟨rε₀, δ₀, R₀, hrε₀, hδ₀, h1R₀, hbox⟩ := d4b1_compact_sky_ball_cover hloc
  let rε_v := min rε₀ rε_f
  let δ_v := min δ₀ δ_g
  let R_v := min R₀ R_g
  have hrε_v : 0 < rε_v := lt_min hrε₀ hrε_f
  have hδ_v : 0 < δ_v := lt_min hδ₀ hδ_g
  have h1R_v : 1 < R_v := lt_min h1R₀ h1Rg
  let Uv : Set P9Pt := k5Tube δ_v R_v
  have hUvO : IsOpen Uv := d4b1_isOpen_k5Tube δ_v R_v
  have hUv_sub0 : ∀ q ∈ ball (0 : ℂ) rε_v ×ˢ Uv, q ∈ ball (0 : ℂ) rε₀ ×ˢ k5Tube δ₀ R₀ := fun q hq =>
    ⟨Metric.ball_subset_ball (min_le_left _ _) hq.1,
     lt_of_lt_of_le hq.2.1 (min_le_left _ _), lt_of_lt_of_le hq.2.2.1 (min_le_left _ _),
     lt_of_lt_of_le hq.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hq.2.2.2.2.1 (min_le_left _ _),
     lt_of_lt_of_le hq.2.2.2.2.2 (min_le_left _ _)⟩
  have hUv_subg : Uv ⊆ Ug := fun z hz =>
    ⟨lt_of_lt_of_le hz.1 (min_le_right _ _), lt_of_lt_of_le hz.2.1 (min_le_right _ _),
     lt_of_lt_of_le hz.2.2.1 (min_le_right _ _), lt_of_lt_of_le hz.2.2.2.1 (min_le_right _ _),
     lt_of_lt_of_le hz.2.2.2.2 (min_le_right _ _)⟩
  have hrhs_an : ∀ i p (v : ℂ × ℂ × P9Pt), v.1 ∈ ball 0 rε_f → v.2.2 ∈ Ug →
      AnalyticAt ℂ (fun q => PrescribedMoserField.rhs (a₁ i q) (fun r => actualHilbertGap P (g₁ q.1) (F₁ q.1) i q.2.2 (PrescribedMoserField.basis r)) p) v ∧
      AnalyticAt ℂ (fun q => PrescribedMoserField.rhs (a₂ i q) (fun r => actualHilbertGap P (g₂ q.1) (F₂ q.1) i q.2.2 (PrescribedMoserField.basis r)) p) v := fun i p v h1 h2 => by
    have hpr : AnalyticAt ℂ (fun q : ℂ × ℂ × P9Pt => (q.1, q.2.2)) v :=
      analyticAt_fst.prod (d4b1_an_comp_of analyticAt_snd analyticAt_snd)
    refine Fin.cases ⟨analyticAt_const, analyticAt_const⟩ (fun r => ?_) p
    exact ⟨d4b1_an_neg (d4b1_an_sub
        (d4b1_an_mul (ha_an i 0 v h1 h2).1 (d4b1_an_comp_of hpr ((hGap i r.succ).1 (v.1, v.2.2) ⟨h1, h2⟩)))
        (d4b1_an_mul (ha_an i r.succ v h1 h2).1 (d4b1_an_comp_of hpr ((hGap i 0).1 (v.1, v.2.2) ⟨h1, h2⟩)))),
      d4b1_an_neg (d4b1_an_sub
        (d4b1_an_mul (ha_an i 0 v h1 h2).2 (d4b1_an_comp_of hpr ((hGap i r.succ).2.1 (v.1, v.2.2) ⟨h1, h2⟩)))
        (d4b1_an_mul (ha_an i r.succ v h1 h2).2 (d4b1_an_comp_of hpr ((hGap i 0).2.1 (v.1, v.2.2) ⟨h1, h2⟩))))⟩
  have hY_an : ∀ i (v : ℂ × ℂ × P9Pt), v.1 ∈ ball 0 rε_f → v.2.2 ∈ Ug →
      (S₁ i v).det ≠ 0 → (S₂ i v).det ≠ 0 →
      AnalyticAt ℂ (actualMoserRescaledField P i g₁ F₁) v ∧ AnalyticAt ℂ (actualMoserRescaledField P i g₂ F₂) v := fun i v h1 h2 hd1 hd2 => by
    have hrew1 : ∀ q : ℂ × ℂ × P9Pt, actualMoserRescaledField P i g₁ F₁ q =
        fun a => (3 : ℂ) * ∑ b : Fin 5, (S₁ i q)⁻¹ a b *
          PrescribedMoserField.rhs (a₁ i q) (fun r => actualHilbertGap P (g₁ q.1) (F₁ q.1) i q.2.2 (PrescribedMoserField.basis r)) b := fun q => by
      ext a; simp [actualMoserRescaledField, actualGenerationMoserField, PrescribedMoserField.canonicalField, Matrix.mulVec, dotProduct, S₁, a₁, ω₁]
    have hrew2 : ∀ q : ℂ × ℂ × P9Pt, actualMoserRescaledField P i g₂ F₂ q =
        fun a => (3 : ℂ) * ∑ b : Fin 5, (S₂ i q)⁻¹ a b *
          PrescribedMoserField.rhs (a₂ i q) (fun r => actualHilbertGap P (g₂ q.1) (F₂ q.1) i q.2.2 (PrescribedMoserField.basis r)) b := fun q => by
      ext a; simp [actualMoserRescaledField, actualGenerationMoserField, PrescribedMoserField.canonicalField, Matrix.mulVec, dotProduct, S₂, a₂, ω₂]
    exact ⟨(d4b1_an_pi fun a => d4b1_an_mul analyticAt_const (d4b1_an_finset_sum Finset.univ _ fun b _ =>
        d4b1_an_mul (d4b1_an_matrix_inv (E := ℂ × ℂ × P9Pt) (ι := Fin 5) (A := S₁ i) (fun p q => (hS_an i p q v h1 h2).1) hd1 a b)
          (hrhs_an i b v h1 h2).1)).congr (Eventually.of_forall fun q => (hrew1 q).symm),
      (d4b1_an_pi fun a => d4b1_an_mul analyticAt_const (d4b1_an_finset_sum Finset.univ _ fun b _ =>
        d4b1_an_mul (d4b1_an_matrix_inv (E := ℂ × ℂ × P9Pt) (ι := Fin 5) (A := S₂ i) (fun p q => (hS_an i p q v h1 h2).2) hd2 a b)
          (hrhs_an i b v h1 h2).2)).congr (Eventually.of_forall fun q => (hrew2 q).symm)⟩
  exact ⟨rε_v, δ_v, R_v, hrε_v, hδ_v, h1R_v, min_le_right _ _, min_le_right _ _, min_le_right _ _,
    ha_an, hω_rew, hω_an, hS0, fun q hq i s => (hbox q (hUv_sub0 q hq)).2.2 i s, hY_an⟩

private theorem d4b1_step4b_moser_field_Sinv
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (P : GenerationPresentation)
    (g₁ g₂ : ℂ → MetricField) (F₁ F₂ : ℂ → Point → Matrix Index Index ℂ)
    {rε_f δ_g R_g rε_v δ_v R_v : ℝ} (hrε_v : 0 < rε_v)
    (hrε_le : rε_v ≤ rε_f) (hUv_subg : k5Tube δ_v R_v ⊆ k5Tube δ_g R_g)
    {N D_f : ℕ} (hDf : 1 ≤ D_f) (i : K5Chart) (s : Segment)
    (hGap : ∀ r : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => actualHilbertGap P (g₁ u.1) (F₁ u.1) i u.2 (PrescribedMoserField.basis r)) (ball 0 rε_f ×ˢ k5Tube δ_g R_g) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => actualHilbertGap P (g₂ u.1) (F₂ u.1) i u.2 (PrescribedMoserField.basis r)) (ball 0 rε_f ×ˢ k5Tube δ_g R_g) ∧
      D4b1JetEq k5NormalIdx (k5Tube δ_g R_g) N D_f
        (fun u => actualHilbertGap P (g₁ u.1) (F₁ u.1) i u.2 (PrescribedMoserField.basis r))
        (fun u => actualHilbertGap P (g₂ u.1) (F₂ u.1) i u.2 (PrescribedMoserField.basis r)))
    (ha_an : ∀ r (v : ℂ × ℂ × P9Pt), v.1 ∈ ball 0 rε_f → v.2.2 ∈ k5Tube δ_g R_g →
      AnalyticAt ℂ (fun q => d4b1MoserA P g₁ F₁ i q r) v ∧ AnalyticAt ℂ (fun q => d4b1MoserA P g₂ F₂ i q r) v)
    (hω_rew : ∀ (v : ℂ × ℂ × P9Pt), v.1 ∈ ball 0 rε_f → v.2.2 ∈ k5Tube δ_g R_g → ∀ j r : Fin 5,
      d4b1MoserOmega P g₁ F₁ i v j r = formDeriv k5AlphaCLM v.2.2 (PrescribedMoserField.basis j) (PrescribedMoserField.basis r) +
        (3 * v.2.1 - 1) * (k5PD j (fun w => actualHilbertGap P (g₁ v.1) (F₁ v.1) i w (PrescribedMoserField.basis r)) v.2.2 -
          k5PD r (fun w => actualHilbertGap P (g₁ v.1) (F₁ v.1) i w (PrescribedMoserField.basis j)) v.2.2) ∧
      d4b1MoserOmega P g₂ F₂ i v j r = formDeriv k5AlphaCLM v.2.2 (PrescribedMoserField.basis j) (PrescribedMoserField.basis r) +
        (3 * v.2.1 - 1) * (k5PD j (fun w => actualHilbertGap P (g₂ v.1) (F₂ v.1) i w (PrescribedMoserField.basis r)) v.2.2 -
          k5PD r (fun w => actualHilbertGap P (g₂ v.1) (F₂ v.1) i w (PrescribedMoserField.basis j)) v.2.2))
    (hω_an : ∀ j r (v : ℂ × ℂ × P9Pt), v.1 ∈ ball 0 rε_f → v.2.2 ∈ k5Tube δ_g R_g →
      AnalyticAt ℂ (fun q => d4b1MoserOmega P g₁ F₁ i q j r) v ∧ AnalyticAt ℂ (fun q => d4b1MoserOmega P g₂ F₂ i q j r) v)
    (hS0 : ∀ (t : ℂ) (z : P9Pt), z ∈ k5Tube δ_g R_g →
      d4b1MoserS P g₁ F₁ i (0, t, z) = PrescribedMoserField.flatRows (z 2) (z 3) ∧
      d4b1MoserS P g₂ F₂ i (0, t, z) = PrescribedMoserField.flatRows (z 2) (z 3))
    (hdet_on : ∀ q ∈ ball (0 : ℂ) rε_v ×ˢ k5Tube δ_v R_v,
      (d4b1MoserS P g₁ F₁ i (q.1, ((s : ℝ) : ℂ), q.2)).det ≠ 0 ∧
      (d4b1MoserS P g₂ F₂ i (q.1, ((s : ℝ) : ℂ), q.2)).det ≠ 0) :
    let Uv : Set P9Pt := k5Tube δ_v R_v
    let ts : ℂ := ((s : ℝ) : ℂ)
    (∀ r : Fin 5,
      AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => d4b1MoserA P g₁ F₁ i (q.1, ts, q.2) r) (ball 0 rε_v ×ˢ Uv) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => d4b1MoserA P g₂ F₂ i (q.1, ts, q.2) r) (ball 0 rε_v ×ˢ Uv) ∧
      D4b1JetEq k5NormalIdx Uv N (D_f - 1) (fun q => d4b1MoserA P g₁ F₁ i (q.1, ts, q.2) r) (fun q => d4b1MoserA P g₂ F₂ i (q.1, ts, q.2) r)) ∧
    (∀ a b : Fin 5,
      AnalyticOnNhd ℂ (fun v : ℂ × P9Pt => (d4b1MoserS P g₁ F₁ i (v.1, ts, v.2))⁻¹ a b) (ball 0 rε_v ×ˢ Uv) ∧
      AnalyticOnNhd ℂ (fun v : ℂ × P9Pt => (d4b1MoserS P g₂ F₂ i (v.1, ts, v.2))⁻¹ a b) (ball 0 rε_v ×ˢ Uv) ∧
      D4b1JetEq k5NormalIdx Uv N (D_f - 1)
        (fun v => (d4b1MoserS P g₁ F₁ i (v.1, ts, v.2))⁻¹ a b)
        (fun v => (d4b1MoserS P g₂ F₂ i (v.1, ts, v.2))⁻¹ a b)) := by
  let Ug : Set P9Pt := k5Tube δ_g R_g
  let Uv : Set P9Pt := k5Tube δ_v R_v
  have hUgO : IsOpen Ug := d4b1_isOpen_k5Tube δ_g R_g
  have hUvO : IsOpen Uv := d4b1_isOpen_k5Tube δ_v R_v
  let ts : ℂ := ((s : ℝ) : ℂ)
  have halg := (hEng.1 5 k5NormalIdx Uv rε_v N (D_f - 1) hUvO hrε_v).1
  have hconst0 : ∀ c : ℂ, D4b1JetEq k5NormalIdx Uv N (D_f - 1) (fun _ => c) (fun _ => c) := fun c l _ => by
    simpa [ampTaylorCoeff] using d4b1_ideal_zero hUvO _
  have hgap_v : ∀ r : Fin 5,
      AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => actualHilbertGap P (g₁ q.1) (F₁ q.1) i q.2 (PrescribedMoserField.basis r)) (ball 0 rε_v ×ˢ Uv) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => actualHilbertGap P (g₂ q.1) (F₂ q.1) i q.2 (PrescribedMoserField.basis r)) (ball 0 rε_v ×ˢ Uv) ∧
      D4b1JetEq k5NormalIdx Uv N D_f
        (fun q => actualHilbertGap P (g₁ q.1) (F₁ q.1) i q.2 (PrescribedMoserField.basis r))
        (fun q => actualHilbertGap P (g₂ q.1) (F₂ q.1) i q.2 (PrescribedMoserField.basis r)) := fun r =>
    ⟨fun q hq => (hGap r).1 q ⟨Metric.ball_subset_ball hrε_le hq.1, hUv_subg hq.2⟩,
     fun q hq => (hGap r).2.1 q ⟨Metric.ball_subset_ball hrε_le hq.1, hUv_subg hq.2⟩,
     d4b1_jet_restrict hId hUgO hUvO hUv_subg (hGap r).2.2⟩
  have hgap_v1 : ∀ r : Fin 5, D4b1JetEq k5NormalIdx Uv N (D_f - 1)
      (fun q => actualHilbertGap P (g₁ q.1) (F₁ q.1) i q.2 (PrescribedMoserField.basis r))
      (fun q => actualHilbertGap P (g₂ q.1) (F₂ q.1) i q.2 (PrescribedMoserField.basis r)) := fun r =>
    d4b1_jet_mono hCalc hUvO (Nat.sub_le D_f 1) (hgap_v r).2.2
  have ha_s : ∀ r : Fin 5,
      AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => d4b1MoserA P g₁ F₁ i (q.1, ts, q.2) r) (ball 0 rε_v ×ˢ Uv) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => d4b1MoserA P g₂ F₂ i (q.1, ts, q.2) r) (ball 0 rε_v ×ˢ Uv) ∧
      D4b1JetEq k5NormalIdx Uv N (D_f - 1) (fun q => d4b1MoserA P g₁ F₁ i (q.1, ts, q.2) r) (fun q => d4b1MoserA P g₂ F₂ i (q.1, ts, q.2) r) := fun r => by
    have hmap : ∀ q : ℂ × P9Pt, AnalyticAt ℂ (fun p : ℂ × P9Pt => (p.1, ts, p.2)) q := fun q =>
      analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
    have h1 : AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => d4b1MoserA P g₁ F₁ i (q.1, ts, q.2) r) (ball 0 rε_v ×ˢ Uv) := fun q hq =>
      d4b1_an_comp_of (hmap q) (ha_an r (q.1, ts, q.2) (Metric.ball_subset_ball hrε_le hq.1) (hUv_subg hq.2)).1
    have h2 : AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => d4b1MoserA P g₂ F₂ i (q.1, ts, q.2) r) (ball 0 rε_v ×ˢ Uv) := fun q hq =>
      d4b1_an_comp_of (hmap q) (ha_an r (q.1, ts, q.2) (Metric.ball_subset_ball hrε_le hq.1) (hUv_subg hq.2)).2
    have hmul := (halg (fun _ => 3 * ts - 1) (fun _ => 3 * ts - 1) _ _ analyticOnNhd_const analyticOnNhd_const (hgap_v r).1 (hgap_v r).2.1 (hconst0 (3 * ts - 1)) (hgap_v1 r)).2.2
    exact ⟨h1, h2, fun l hl => (hId 5 k5NormalIdx Uv hUvO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hmul l hl) fun z _ => by
      congr 1; funext ε; simp [d4b1MoserA, generationMoserPathForm]⟩
  have hω_s : ∀ j r : Fin 5,
      AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => d4b1MoserOmega P g₁ F₁ i (q.1, ts, q.2) j r) (ball 0 rε_v ×ˢ Uv) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => d4b1MoserOmega P g₂ F₂ i (q.1, ts, q.2) j r) (ball 0 rε_v ×ˢ Uv) ∧
      D4b1JetEq k5NormalIdx Uv N (D_f - 1) (fun q => d4b1MoserOmega P g₁ F₁ i (q.1, ts, q.2) j r) (fun q => d4b1MoserOmega P g₂ F₂ i (q.1, ts, q.2) j r) := fun j r => by
    have hmap : ∀ q : ℂ × P9Pt, AnalyticAt ℂ (fun p : ℂ × P9Pt => (p.1, ts, p.2)) q := fun q =>
      analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
    have h1 : AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => d4b1MoserOmega P g₁ F₁ i (q.1, ts, q.2) j r) (ball 0 rε_v ×ˢ Uv) := fun q hq =>
      d4b1_an_comp_of (hmap q) (hω_an j r (q.1, ts, q.2) (Metric.ball_subset_ball hrε_le hq.1) (hUv_subg hq.2)).1
    have h2 : AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => d4b1MoserOmega P g₂ F₂ i (q.1, ts, q.2) j r) (ball 0 rε_v ×ˢ Uv) := fun q hq =>
      d4b1_an_comp_of (hmap q) (hω_an j r (q.1, ts, q.2) (Metric.ball_subset_ball hrε_le hq.1) (hUv_subg hq.2)).2
    have hpd_r := (hEng.2.1 5 k5NormalIdx Uv rε_v N D_f _ _ hUvO hrε_v (hgap_v r).1 (hgap_v r).2.1 (hgap_v r).2.2).2 hDf j
    have hpd_j := (hEng.2.1 5 k5NormalIdx Uv rε_v N D_f _ _ hUvO hrε_v (hgap_v j).1 (hgap_v j).2.1 (hgap_v j).2.2).2 hDf r
    have hsub := (halg _ _ _ _ (d4b1_an_k5PD_joint hUvO hrε_v (hgap_v r).1 j) (d4b1_an_k5PD_joint hUvO hrε_v (hgap_v r).2.1 j)
      (d4b1_an_k5PD_joint hUvO hrε_v (hgap_v j).1 r) (d4b1_an_k5PD_joint hUvO hrε_v (hgap_v j).2.1 r) hpd_r hpd_j).2.1
    have hmul := (halg (fun _ => 3 * ts - 1) (fun _ => 3 * ts - 1) _ _ analyticOnNhd_const analyticOnNhd_const
      (fun q hq => d4b1_an_sub (d4b1_an_k5PD_joint hUvO hrε_v (hgap_v r).1 j q hq) (d4b1_an_k5PD_joint hUvO hrε_v (hgap_v j).1 r q hq))
      (fun q hq => d4b1_an_sub (d4b1_an_k5PD_joint hUvO hrε_v (hgap_v r).2.1 j q hq) (d4b1_an_k5PD_joint hUvO hrε_v (hgap_v j).2.1 r q hq))
      (hconst0 (3 * ts - 1)) hsub).2.2
    refine ⟨h1, h2, fun l hl => (hId 5 k5NormalIdx Uv hUvO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hmul l hl) fun z hz => ?_⟩
    exact d4b1_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_v)) fun ε hε => by
      have hre := hω_rew (ε, ts, z) (Metric.ball_subset_ball hrε_le hε) (hUv_subg hz) j r
      dsimp only; rw [hre.1, hre.2]; ring) l
  have hS_s : ∀ p q : Fin 5,
      AnalyticOnNhd ℂ (fun w : ℂ × P9Pt => d4b1MoserS P g₁ F₁ i (w.1, ts, w.2) p q) (ball 0 rε_v ×ˢ Uv) ∧
      AnalyticOnNhd ℂ (fun w : ℂ × P9Pt => d4b1MoserS P g₂ F₂ i (w.1, ts, w.2) p q) (ball 0 rε_v ×ˢ Uv) ∧
      D4b1JetEq k5NormalIdx Uv N (D_f - 1) (fun w => d4b1MoserS P g₁ F₁ i (w.1, ts, w.2) p q) (fun w => d4b1MoserS P g₂ F₂ i (w.1, ts, w.2) p q) := fun p q => by
    refine Fin.cases (ha_s q) (fun r => ?_) p
    have hm1 := (halg (fun w => d4b1MoserA P g₁ F₁ i (w.1, ts, w.2) 0) (fun w => d4b1MoserA P g₂ F₂ i (w.1, ts, w.2) 0)
      (fun w => d4b1MoserOmega P g₁ F₁ i (w.1, ts, w.2) q r.succ) (fun w => d4b1MoserOmega P g₂ F₂ i (w.1, ts, w.2) q r.succ)
      (ha_s 0).1 (ha_s 0).2.1 (hω_s q r.succ).1 (hω_s q r.succ).2.1 (ha_s 0).2.2 (hω_s q r.succ).2.2).2.2
    have hm2 := (halg (fun w => d4b1MoserA P g₁ F₁ i (w.1, ts, w.2) r.succ) (fun w => d4b1MoserA P g₂ F₂ i (w.1, ts, w.2) r.succ)
      (fun w => d4b1MoserOmega P g₁ F₁ i (w.1, ts, w.2) q 0) (fun w => d4b1MoserOmega P g₂ F₂ i (w.1, ts, w.2) q 0)
      (ha_s r.succ).1 (ha_s r.succ).2.1 (hω_s q 0).1 (hω_s q 0).2.1 (ha_s r.succ).2.2 (hω_s q 0).2.2).2.2
    have hs_j := (halg _ _ _ _
      (fun w hw => d4b1_an_mul ((ha_s 0).1 w hw) ((hω_s q r.succ).1 w hw))
      (fun w hw => d4b1_an_mul ((ha_s 0).2.1 w hw) ((hω_s q r.succ).2.1 w hw))
      (fun w hw => d4b1_an_mul ((ha_s r.succ).1 w hw) ((hω_s q 0).1 w hw))
      (fun w hw => d4b1_an_mul ((ha_s r.succ).2.1 w hw) ((hω_s q 0).2.1 w hw)) hm1 hm2).2.1
    exact ⟨fun w hw => d4b1_an_sub (d4b1_an_mul ((ha_s 0).1 w hw) ((hω_s q r.succ).1 w hw)) (d4b1_an_mul ((ha_s r.succ).1 w hw) ((hω_s q 0).1 w hw)),
      fun w hw => d4b1_an_sub (d4b1_an_mul ((ha_s 0).2.1 w hw) ((hω_s q r.succ).2.1 w hw)) (d4b1_an_mul ((ha_s r.succ).2.1 w hw) ((hω_s q 0).2.1 w hw)),
      hs_j⟩
  have hSinv_j := (hEng.1 5 k5NormalIdx Uv rε_v N (D_f - 1) hUvO hrε_v).2.2 5
    (fun w => d4b1MoserS P g₁ F₁ i (w.1, ts, w.2)) (fun w => d4b1MoserS P g₂ F₂ i (w.1, ts, w.2))
    (fun p q => (hS_s p q).1) (fun p q => (hS_s p q).2.1)
    (fun z hz => ⟨by dsimp only; rw [(hS0 ts z (hUv_subg hz)).1]; exact d4b1_flatRowsUnit _ _,
      by dsimp only; rw [(hS0 ts z (hUv_subg hz)).1, (hS0 ts z (hUv_subg hz)).2]⟩)
    (fun p q => (hS_s p q).2.2)
  exact ⟨ha_s, fun a b =>
    ⟨fun w hw => d4b1_an_matrix_inv (E := ℂ × P9Pt) (ι := Fin 5) (A := fun v : ℂ × P9Pt => d4b1MoserS P g₁ F₁ i (v.1, ts, v.2))
      (fun p q => (hS_s p q).1 w hw) (hdet_on w hw).1 a b,
     fun w hw => d4b1_an_matrix_inv (E := ℂ × P9Pt) (ι := Fin 5) (A := fun v : ℂ × P9Pt => d4b1MoserS P g₂ F₂ i (v.1, ts, v.2))
      (fun p q => (hS_s p q).2.1 w hw) (hdet_on w hw).2 a b,
     hSinv_j a b⟩⟩

private theorem d4b1_step4b_moser_field
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (P : GenerationPresentation)
    (g₁ g₂ : ℂ → MetricField) (F₁ F₂ : ℂ → Point → Matrix Index Index ℂ)
    {rε_f δ_g R_g : ℝ} (hrε_f : 0 < rε_f) (hδ_g : 0 < δ_g) (h1Rg : 1 < R_g) {N D_f : ℕ} (hDf : 1 ≤ D_f)
    (hGap : ∀ (i : K5Chart) (r : Fin 5),
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => actualHilbertGap P (g₁ u.1) (F₁ u.1) i u.2 (PrescribedMoserField.basis r))
        (ball 0 rε_f ×ˢ k5Tube δ_g R_g) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => actualHilbertGap P (g₂ u.1) (F₂ u.1) i u.2 (PrescribedMoserField.basis r))
        (ball 0 rε_f ×ˢ k5Tube δ_g R_g) ∧
      (∀ z ∈ k5Tube δ_g R_g, actualHilbertGap P (g₁ 0) (F₁ 0) i z = 0 ∧ actualHilbertGap P (g₂ 0) (F₂ 0) i z = 0) ∧
      D4b1JetEq k5NormalIdx (k5Tube δ_g R_g) N D_f
        (fun u => actualHilbertGap P (g₁ u.1) (F₁ u.1) i u.2 (PrescribedMoserField.basis r))
        (fun u => actualHilbertGap P (g₂ u.1) (F₂ u.1) i u.2 (PrescribedMoserField.basis r))) :
    ∃ rε_v δ_v R_v : ℝ, 0 < rε_v ∧ 0 < δ_v ∧ 1 < R_v ∧ rε_v ≤ rε_f ∧ δ_v ≤ δ_g ∧ R_v ≤ R_g ∧
      (∀ (i : K5Chart) (s : Segment) (z : P9Pt), z ∈ k5Tube δ_v R_v →
        AnalyticAt ℂ (actualMoserRescaledField P i g₁ F₁) (0, ((s : ℝ) : ℂ), z) ∧
        AnalyticAt ℂ (actualMoserRescaledField P i g₂ F₂) (0, ((s : ℝ) : ℂ), z)) ∧
      (∀ (i : K5Chart) (s : Segment) (a : Fin 5),
        AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => actualMoserRescaledField P i g₁ F₁ (q.1, ((s : ℝ) : ℂ), q.2) a)
          (ball 0 rε_v ×ˢ k5Tube δ_v R_v) ∧
        AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => actualMoserRescaledField P i g₂ F₂ (q.1, ((s : ℝ) : ℂ), q.2) a)
          (ball 0 rε_v ×ˢ k5Tube δ_v R_v) ∧
        (∀ y ∈ k5Tube δ_v R_v, actualMoserRescaledField P i g₁ F₁ (0, ((s : ℝ) : ℂ), y) a = 0 ∧ actualMoserRescaledField P i g₂ F₂ (0, ((s : ℝ) : ℂ), y) a = 0) ∧
        D4b1JetEq k5NormalIdx (k5Tube δ_v R_v) N (D_f - 1)
          (fun q => actualMoserRescaledField P i g₁ F₁ (q.1, ((s : ℝ) : ℂ), q.2) a)
          (fun q => actualMoserRescaledField P i g₂ F₂ (q.1, ((s : ℝ) : ℂ), q.2) a)) := by
  let Ug : Set P9Pt := k5Tube δ_g R_g
  have hUgO : IsOpen Ug := d4b1_isOpen_k5Tube δ_g R_g
  obtain ⟨rε_v, δ_v, R_v, hrε_v, hδ_v, h1R_v, hrε_le, hδ_le, hR_le, ha_an, hω_rew, hω_an, hS0, hdet_on, hY_an⟩ :=
    d4b1_step4b_moser_field_box P g₁ g₂ F₁ F₂ hrε_f hδ_g h1Rg
      (fun i r => ⟨(hGap i r).1, (hGap i r).2.1, (hGap i r).2.2.1⟩)
  let Uv : Set P9Pt := k5Tube δ_v R_v
  have hUvO : IsOpen Uv := d4b1_isOpen_k5Tube δ_v R_v
  have hUv_subg : Uv ⊆ Ug := fun z hz =>
    ⟨lt_of_lt_of_le hz.1 hδ_le, lt_of_lt_of_le hz.2.1 hδ_le,
     lt_of_lt_of_le hz.2.2.1 hδ_le, lt_of_lt_of_le hz.2.2.2.1 hR_le,
     lt_of_lt_of_le hz.2.2.2.2 hR_le⟩
  refine ⟨rε_v, δ_v, R_v, hrε_v, hδ_v, h1R_v, hrε_le, hδ_le, hR_le,
    fun i s z hz => hY_an i (0, ((s : ℝ) : ℂ), z) (Metric.mem_ball_self hrε_f) (hUv_subg hz)
      (hdet_on (0, z) ⟨Metric.mem_ball_self hrε_v, hz⟩ i s).1
      (hdet_on (0, z) ⟨Metric.mem_ball_self hrε_v, hz⟩ i s).2,
    fun i s => ?_⟩
  let ts : ℂ := ((s : ℝ) : ℂ)
  have ⟨ha_s, hSinv⟩ := d4b1_step4b_moser_field_Sinv hCalc hEng hId P g₁ g₂ F₁ F₂
    hrε_v hrε_le hUv_subg hDf i s (fun r => ⟨(hGap i r).1, (hGap i r).2.1, (hGap i r).2.2.2⟩)
    (ha_an i) (hω_rew i) (hω_an i) (hS0 i) (fun q hq => hdet_on q hq i s)
  have halg := (hEng.1 5 k5NormalIdx Uv rε_v N (D_f - 1) hUvO hrε_v).1
  have hconst0 : ∀ c : ℂ, D4b1JetEq k5NormalIdx Uv N (D_f - 1) (fun _ => c) (fun _ => c) := fun c l _ => by
    simpa [ampTaylorCoeff] using d4b1_ideal_zero hUvO _
  have hgap_v : ∀ r : Fin 5,
      AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => actualHilbertGap P (g₁ q.1) (F₁ q.1) i q.2 (PrescribedMoserField.basis r)) (ball 0 rε_v ×ˢ Uv) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => actualHilbertGap P (g₂ q.1) (F₂ q.1) i q.2 (PrescribedMoserField.basis r)) (ball 0 rε_v ×ˢ Uv) ∧
      D4b1JetEq k5NormalIdx Uv N (D_f - 1)
        (fun q => actualHilbertGap P (g₁ q.1) (F₁ q.1) i q.2 (PrescribedMoserField.basis r))
        (fun q => actualHilbertGap P (g₂ q.1) (F₂ q.1) i q.2 (PrescribedMoserField.basis r)) := fun r =>
    ⟨fun q hq => (hGap i r).1 q ⟨Metric.ball_subset_ball hrε_le hq.1, hUv_subg hq.2⟩,
     fun q hq => (hGap i r).2.1 q ⟨Metric.ball_subset_ball hrε_le hq.1, hUv_subg hq.2⟩,
     d4b1_jet_mono hCalc hUvO (Nat.sub_le D_f 1) (d4b1_jet_restrict hId hUgO hUvO hUv_subg (hGap i r).2.2.2)⟩
  have hrhs_s : ∀ b : Fin 5,
      AnalyticOnNhd ℂ (fun w : ℂ × P9Pt => PrescribedMoserField.rhs (d4b1MoserA P g₁ F₁ i (w.1, ts, w.2)) (fun r => actualHilbertGap P (g₁ w.1) (F₁ w.1) i w.2 (PrescribedMoserField.basis r)) b) (ball 0 rε_v ×ˢ Uv) ∧
      AnalyticOnNhd ℂ (fun w : ℂ × P9Pt => PrescribedMoserField.rhs (d4b1MoserA P g₂ F₂ i (w.1, ts, w.2)) (fun r => actualHilbertGap P (g₂ w.1) (F₂ w.1) i w.2 (PrescribedMoserField.basis r)) b) (ball 0 rε_v ×ˢ Uv) ∧
      D4b1JetEq k5NormalIdx Uv N (D_f - 1)
        (fun w => PrescribedMoserField.rhs (d4b1MoserA P g₁ F₁ i (w.1, ts, w.2)) (fun r => actualHilbertGap P (g₁ w.1) (F₁ w.1) i w.2 (PrescribedMoserField.basis r)) b)
        (fun w => PrescribedMoserField.rhs (d4b1MoserA P g₂ F₂ i (w.1, ts, w.2)) (fun r => actualHilbertGap P (g₂ w.1) (F₂ w.1) i w.2 (PrescribedMoserField.basis r)) b) := fun b => by
    refine Fin.cases ⟨analyticOnNhd_const, analyticOnNhd_const, hconst0 0⟩ (fun r => ?_) b
    have hm1 := (halg _ _ _ _ (ha_s 0).1 (ha_s 0).2.1 (hgap_v r.succ).1 (hgap_v r.succ).2.1 (ha_s 0).2.2 (hgap_v r.succ).2.2).2.2
    have hm2 := (halg _ _ _ _ (ha_s r.succ).1 (ha_s r.succ).2.1 (hgap_v 0).1 (hgap_v 0).2.1 (ha_s r.succ).2.2 (hgap_v 0).2.2).2.2
    have hsub := (halg _ _ _ _
      (fun w hw => d4b1_an_mul ((ha_s 0).1 w hw) ((hgap_v r.succ).1 w hw))
      (fun w hw => d4b1_an_mul ((ha_s 0).2.1 w hw) ((hgap_v r.succ).2.1 w hw))
      (fun w hw => d4b1_an_mul ((ha_s r.succ).1 w hw) ((hgap_v 0).1 w hw))
      (fun w hw => d4b1_an_mul ((ha_s r.succ).2.1 w hw) ((hgap_v 0).2.1 w hw)) hm1 hm2).2.1
    have hneg := (halg (fun _ : ℂ × P9Pt => (0 : ℂ)) (fun _ : ℂ × P9Pt => (0 : ℂ)) _ _ analyticOnNhd_const analyticOnNhd_const
      (fun w hw => d4b1_an_sub (d4b1_an_mul ((ha_s 0).1 w hw) ((hgap_v r.succ).1 w hw)) (d4b1_an_mul ((ha_s r.succ).1 w hw) ((hgap_v 0).1 w hw)))
      (fun w hw => d4b1_an_sub (d4b1_an_mul ((ha_s 0).2.1 w hw) ((hgap_v r.succ).2.1 w hw)) (d4b1_an_mul ((ha_s r.succ).2.1 w hw) ((hgap_v 0).2.1 w hw)))
      (hconst0 0) hsub).2.1
    exact ⟨fun w hw => d4b1_an_neg (d4b1_an_sub (d4b1_an_mul ((ha_s 0).1 w hw) ((hgap_v r.succ).1 w hw)) (d4b1_an_mul ((ha_s r.succ).1 w hw) ((hgap_v 0).1 w hw))),
      fun w hw => d4b1_an_neg (d4b1_an_sub (d4b1_an_mul ((ha_s 0).2.1 w hw) ((hgap_v r.succ).2.1 w hw)) (d4b1_an_mul ((ha_s r.succ).2.1 w hw) ((hgap_v 0).2.1 w hw))),
      fun l hl => (hId 5 k5NormalIdx Uv hUvO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hneg l hl) fun z _ => by
        congr 1; funext ε; simp [PrescribedMoserField.rhs]; ring⟩
  intro a
  have hsum := d4b1_jet_sum hEng hId hUvO hrε_v Finset.univ
    (fun b w => (d4b1MoserS P g₁ F₁ i (w.1, ts, w.2))⁻¹ a b * PrescribedMoserField.rhs (d4b1MoserA P g₁ F₁ i (w.1, ts, w.2)) (fun r => actualHilbertGap P (g₁ w.1) (F₁ w.1) i w.2 (PrescribedMoserField.basis r)) b)
    (fun b w => (d4b1MoserS P g₂ F₂ i (w.1, ts, w.2))⁻¹ a b * PrescribedMoserField.rhs (d4b1MoserA P g₂ F₂ i (w.1, ts, w.2)) (fun r => actualHilbertGap P (g₂ w.1) (F₂ w.1) i w.2 (PrescribedMoserField.basis r)) b)
    (fun b _ w hw => d4b1_an_mul ((hSinv a b).1 w hw) ((hrhs_s b).1 w hw))
    (fun b _ w hw => d4b1_an_mul ((hSinv a b).2.1 w hw) ((hrhs_s b).2.1 w hw))
    (fun b _ => (halg _ _ _ _ (hSinv a b).1 (hSinv a b).2.1 (hrhs_s b).1 (hrhs_s b).2.1 (hSinv a b).2.2 (hrhs_s b).2.2).2.2)
  have h3mul := (halg (fun _ : ℂ × P9Pt => (3 : ℂ)) (fun _ : ℂ × P9Pt => (3 : ℂ)) _ _ analyticOnNhd_const analyticOnNhd_const
    (fun w hw => d4b1_an_finset_sum Finset.univ _ fun b _ => d4b1_an_mul ((hSinv a b).1 w hw) ((hrhs_s b).1 w hw))
    (fun w hw => d4b1_an_finset_sum Finset.univ _ fun b _ => d4b1_an_mul ((hSinv a b).2.1 w hw) ((hrhs_s b).2.1 w hw))
    (hconst0 3) hsum).2.2
  have hmap : ∀ w : ℂ × P9Pt, AnalyticAt ℂ (fun q : ℂ × P9Pt => (q.1, ts, q.2)) w := fun _ =>
    analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
  refine ⟨fun w hw => d4b1_an_comp_of (g := fun y : P9Pt => y a) (d4b1_an_comp_of (hmap w)
        (hY_an i (w.1, ts, w.2) (Metric.ball_subset_ball hrε_le hw.1) (hUv_subg hw.2)
          (hdet_on w hw i s).1 (hdet_on w hw i s).2).1) (d4b1_an_proj a _),
    fun w hw => d4b1_an_comp_of (g := fun y : P9Pt => y a) (d4b1_an_comp_of (hmap w)
        (hY_an i (w.1, ts, w.2) (Metric.ball_subset_ball hrε_le hw.1) (hUv_subg hw.2)
          (hdet_on w hw i s).1 (hdet_on w hw i s).2).2) (d4b1_an_proj a _),
    fun y hy => by
      have h0 := ((hGap i 0).2.2.1 y (hUv_subg hy)).1
      have hr0 : PrescribedMoserField.rhs (d4b1MoserA P g₁ F₁ i (0, ts, y)) (fun r => actualHilbertGap P (g₁ 0) (F₁ 0) i y (PrescribedMoserField.basis r)) = 0 := by
        ext b; refine Fin.cases rfl (fun r => ?_) b; simp [PrescribedMoserField.rhs, h0]
      have h02 := ((hGap i 0).2.2.1 y (hUv_subg hy)).2
      have hr02 : PrescribedMoserField.rhs (d4b1MoserA P g₂ F₂ i (0, ts, y)) (fun r => actualHilbertGap P (g₂ 0) (F₂ 0) i y (PrescribedMoserField.basis r)) = 0 := by
        ext b; refine Fin.cases rfl (fun r => ?_) b; simp [PrescribedMoserField.rhs, h02]
      constructor
      · rw [d4b1_moser_rescaled_apply, hr0]; simp
      · rw [d4b1_moser_rescaled_apply, hr02]; simp,
    fun l hl => (hId 5 k5NormalIdx Uv hUvO).2.2.2.2.2.2.2.2.2.1 _ _ _ (h3mul l hl) fun z _ =>
      d4b1_ampTaylorCoeff_congr_eq (Eventually.of_forall fun ε => by
        dsimp only; rw [d4b1_moser_rescaled_apply, d4b1_moser_rescaled_apply]) l⟩
/-- Step 4C: Forward Moser `.moser i false q` analyticity and `(N, d_m)`-jet equality on `k5Tube δ_m R_m` via Engine Clause 6. -/
private theorem d4b1_step4c_moser_flow
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hPatch : T_6_3_actual_moser_patch_from_marked_metric)
    (hTimeComp : T_6_3_actual_moser_time_field_path_composition)
    (hStoredEq : T_6_3_stored_prescribed_moser_eq_actual_forward)
    {N d_m D_v : ℕ} (hDv : d_m + N * (N + 1) ≤ D_v)
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (Λ : ℂ)
    (D₁ D₂ : GenerationDomains) (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
    (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hDom₁ : HasCommonSkyBuffer D₁) (hDom₂ : HasCommonSkyBuffer D₂)
    (hEvM₁ : ∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ ε)) D₁ (Y₁ ε))
    (hEvM₂ : ∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε))
    (hMetAn : ∀ a b : Index, AnalyticAt ℂ (fun u : ℂ × Point => L₁.metric u.1 u.2 a b) (0, 0) ∧
      AnalyticAt ℂ (fun u : ℂ × Point => L₂.metric u.1 u.2 a b) (0, 0))
    (hMetFlat : ∀ᶠ x in 𝓝 (0 : Point), L₁.metric 0 x = FixedTangent.metric ∧ L₂.metric 0 x = FixedTangent.metric)
    {rε_f ρ_f : ℝ} (hrε_f : 0 < rε_f) (hρ_f : 0 < ρ_f)
    (hFflat : ∀ y ∈ ball (0 : Fin 4 → ℂ) ρ_f, A₁.frame 0 (d4b1PointEquiv y) = 1 ∧ A₂.frame 0 (d4b1PointEquiv y) = 1)
    (hFjet : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => A₁.frame u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => A₂.frame u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f))
    {rε_v δ_v R_v : ℝ} (hrε_v : 0 < rε_v) (hδ_v : 0 < δ_v) (h1R_v : 1 < R_v)
    (hY_joint : ∀ (i : K5Chart) (s : Segment) (z : P9Pt), z ∈ k5Tube δ_v R_v →
      AnalyticAt ℂ (actualMoserRescaledField P i L₁.metric A₁.frame) (0, ((s : ℝ) : ℂ), z) ∧
      AnalyticAt ℂ (actualMoserRescaledField P i L₂.metric A₂.frame) (0, ((s : ℝ) : ℂ), z))
    (hY_box : ∀ (i : K5Chart) (s : Segment) (a : Fin 5),
      AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => actualMoserRescaledField P i L₁.metric A₁.frame (q.1, ((s : ℝ) : ℂ), q.2) a)
        (ball 0 rε_v ×ˢ k5Tube δ_v R_v) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => actualMoserRescaledField P i L₂.metric A₂.frame (q.1, ((s : ℝ) : ℂ), q.2) a)
        (ball 0 rε_v ×ˢ k5Tube δ_v R_v) ∧
      (∀ y ∈ k5Tube δ_v R_v, actualMoserRescaledField P i L₁.metric A₁.frame (0, ((s : ℝ) : ℂ), y) a = 0 ∧ actualMoserRescaledField P i L₂.metric A₂.frame (0, ((s : ℝ) : ℂ), y) a = 0) ∧
      D4b1JetEq k5NormalIdx (k5Tube δ_v R_v) N D_v
        (fun q => actualMoserRescaledField P i L₁.metric A₁.frame (q.1, ((s : ℝ) : ℂ), q.2) a)
        (fun q => actualMoserRescaledField P i L₂.metric A₂.frame (q.1, ((s : ℝ) : ℂ), q.2) a)) :
    ∃ rε_m δ_m R_m : ℝ, 0 < rε_m ∧ 0 < δ_m ∧ 1 < R_m ∧ rε_m ≤ rε_v ∧ δ_m ≤ δ_v ∧ R_m ≤ R_v ∧
      (∀ i, k5Tube δ_m R_m ⊆ D₁.chart i ∩ D₂.chart i) ∧
      ∀ (i : K5Chart) (q : Fin 5),
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
        (∀ z ∈ k5Tube δ_m R_m,
          storedMoser (Y₁ 0) i false z q = generationFlatToPhysical z q ∧
          storedMoser (Y₂ 0) i false z q = generationFlatToPhysical z q) ∧
        D4b1JetEq k5NormalIdx (k5Tube δ_m R_m) N d_m
          (fun u => storedMoser (Y₁ u.1) i false u.2 q)
          (fun u => storedMoser (Y₂ u.1) i false u.2 q) := by
  obtain ⟨ρ₁, hρ₁, hEin₁, hg1_flat⟩ := d4b1_flat_isMarkedNormalEinsteinOn (hMetFlat.mono fun _ h => h.1)
  obtain ⟨ρ₂, hρ₂, hEin₂, hg2_flat⟩ := d4b1_flat_isMarkedNormalEinsteinOn (hMetFlat.mono fun _ h => h.2)
  let R_rad : ℝ := min ρ_f (min ρ₁ ρ₂)
  have hR_rad : 0 < R_rad := lt_min hρ_f (lt_min hρ₁ hρ₂)
  have hRad_flat : ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ),
      (∀ x ∈ ball (0 : Point) R_rad, g x = FixedTangent.metric ∧ F x = 1) →
      IsRadialFrameOn g R_rad F := by
    intro g F hflat
    refine ⟨(hflat 0 (Metric.mem_ball_self hR_rad)).2, fun x hx => ⟨?_, ?_, ?_⟩⟩
    · intro a b
      exact analyticAt_const.congr (Filter.Eventually.mono (isOpen_ball.mem_nhds hx) fun y hy =>
        (congrFun (congrFun (hflat y hy).2 a) b).symm)
    · rw [(hflat x hx).1, (hflat x hx).2]; simp
    · intro m k
      have hfd0 : fderiv ℂ (fun y => F y m k) x = 0 := by
        have heq : (fun y : Point => F y m k) =ᶠ[𝓝 x] fun _ => (1 : Matrix Index Index ℂ) m k :=
          Filter.Eventually.mono (isOpen_ball.mem_nhds hx) fun y hy => congrFun (congrFun (hflat y hy).2 m) k
        rw [heq.fderiv_eq]; simp
      have hconn0 : ∀ a b : Index, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b m = 0 := by
        intro a b
        have hcp0 : ∀ r c e : Index, coordPartial r (fun y => g y c e) x = 0 := fun r c e => by
          have hline : (fun t : ℂ => g (shift x r t) c e) =ᶠ[𝓝 (0 : ℂ)] fun _ => FixedTangent.metric c e :=
            Filter.Eventually.mono ((CoordinateFields.continuous_shift x r).continuousAt (x := (0 : ℂ)) |>.preimage_mem_nhds
              ((isOpen_ball (x := (0 : Point)) (ε := R_rad)).mem_nhds (by rw [CoordinateFields.shift_zero]; exact hx)))
              fun t ht => congrFun (congrFun (hflat _ ht).1 c) e
          unfold coordPartial; rw [hline.deriv_eq, deriv_const]
        unfold connection CoordinateCurvature.lowerConnection metricFirst; simp [hcp0, Matrix.mulVec, dotProduct]
      simp [hfd0, hconn0]
  have hRad1 : IsRadialFrameOn (L₁.metric 0) R_rad (A₁.frame 0) := hRad_flat _ _ fun x hx => by
    have hxn : ‖x‖ < R_rad := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hx_f : d4b1PointEquiv.symm x ∈ ball (0 : Fin 4 → ℂ) ρ_f := by
      rw [Metric.mem_ball, dist_zero_right, d4b1PointEquiv.symm.norm_map]
      exact lt_of_lt_of_le hxn (min_le_left _ _)
    have h1 := (hFflat _ hx_f).1
    rw [LinearIsometryEquiv.apply_symm_apply] at h1
    exact ⟨hg1_flat x (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hx), h1⟩
  have hRad2 : IsRadialFrameOn (L₂.metric 0) R_rad (A₂.frame 0) := hRad_flat _ _ fun x hx => by
    have hxn : ‖x‖ < R_rad := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hx_f : d4b1PointEquiv.symm x ∈ ball (0 : Fin 4 → ℂ) ρ_f := by
      rw [Metric.mem_ball, dist_zero_right, d4b1PointEquiv.symm.norm_map]
      exact lt_of_lt_of_le hxn (min_le_left _ _)
    have h2 := (hFflat _ hx_f).2
    rw [LinearIsometryEquiv.apply_symm_apply] at h2
    exact ⟨hg2_flat x (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hx), h2⟩
  have hFAn0 : ∀ a b : Index, AnalyticAt ℂ (fun q : ℂ × Point => A₁.frame q.1 q.2 a b) (0, 0) ∧
      AnalyticAt ℂ (fun q : ℂ × Point => A₂.frame q.1 q.2 a b) (0, 0) := fun a b =>
    ⟨(d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_comp_of analyticAt_snd (d4b1PointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (0 : Point))))
        (by simpa using (hFjet a b).1 (0, 0) ⟨Metric.mem_ball_self hrε_f, Metric.mem_ball_self hρ_f⟩)).congr (Eventually.of_forall fun p => by simp),
     (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_comp_of analyticAt_snd (d4b1PointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (0 : Point))))
        (by simpa using (hFjet a b).2 (0, 0) ⟨Metric.mem_ball_self hrε_f, Metric.mem_ball_self hρ_f⟩)).congr (Eventually.of_forall fun p => by simp)⟩
  let V : Set P9Pt := k5Tube δ_v R_v
  have hVO : IsOpen V := d4b1_isOpen_k5Tube δ_v R_v
  obtain ⟨δ_D1, hδ_D1, hTube_D1⟩ := hDom₁.2.2.2.2.1
  obtain ⟨δ_D2, hδ_D2, hTube_D2⟩ := hDom₂.2.2.2.2.1
  -- Around each `z₀ ∈ CompactModelSky`, build a small open ball `ball z₀ ρ₀` with `D4b1JetEq` via Engine Clause 6!
  have hloc : ∀ z₀ : P9Pt, CompactModelSky z₀ →
      ∃ r₀ ρ₀ : ℝ, 0 < r₀ ∧ 0 < ρ₀ ∧ r₀ ≤ rε_v ∧ ball z₀ ρ₀ ⊆ V ∧
        (∀ i, ball z₀ ρ₀ ⊆ D₁.chart i ∩ D₂.chart i) ∧
        ∀ (i : K5Chart) (q : Fin 5),
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 r₀ ×ˢ ball z₀ ρ₀) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 r₀ ×ˢ ball z₀ ρ₀) ∧
          (∀ z ∈ ball z₀ ρ₀,
            storedMoser (Y₁ 0) i false z q = generationFlatToPhysical z q ∧
            storedMoser (Y₂ 0) i false z q = generationFlatToPhysical z q) ∧
          D4b1JetEq k5NormalIdx (ball z₀ ρ₀) N d_m
            (fun u => storedMoser (Y₁ u.1) i false u.2 q)
            (fun u => storedMoser (Y₂ u.1) i false u.2 q) := by
    intro z₀ hz₀
    have hz₀V : z₀ ∈ V := ⟨by simpa [hz₀.1.1] using hδ_v, by simpa [hz₀.1.2.1] using hδ_v, by simpa [hz₀.1.2.2] using hδ_v,
      lt_of_le_of_lt hz₀.2.1 h1R_v, lt_of_le_of_lt hz₀.2.2 h1R_v⟩
    have hz₀D : ∀ i, z₀ ∈ D₁.chart i ∩ D₂.chart i := fun i =>
      ⟨hTube_D1 i ⟨by simpa [hz₀.1.1] using hδ_D1, by simpa [hz₀.1.2.1] using hδ_D1, by simpa [hz₀.1.2.2] using hδ_D1,
         lt_of_le_of_lt hz₀.2.1 hDom₁.2.1, lt_of_le_of_lt hz₀.2.2 hDom₁.2.1⟩,
       hTube_D2 i ⟨by simpa [hz₀.1.1] using hδ_D2, by simpa [hz₀.1.2.1] using hδ_D2, by simpa [hz₀.1.2.2] using hδ_D2,
         lt_of_le_of_lt hz₀.2.1 hDom₂.2.1, lt_of_le_of_lt hz₀.2.2 hDom₂.2.1⟩⟩
    -- Build per-chart local data then intersect over finite `K5Chart`
    have hchart : ∀ i : K5Chart, ∃ r_i ρ_i : ℝ, 0 < r_i ∧ 0 < ρ_i ∧ r_i ≤ rε_v ∧ ball z₀ ρ_i ⊆ V ∧
        ball z₀ ρ_i ⊆ D₁.chart i ∩ D₂.chart i ∧
        ∀ q : Fin 5,
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 r_i ×ˢ ball z₀ ρ_i) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 r_i ×ˢ ball z₀ ρ_i) ∧
          (∀ z ∈ ball z₀ ρ_i,
            storedMoser (Y₁ 0) i false z q = generationFlatToPhysical z q ∧
            storedMoser (Y₂ 0) i false z q = generationFlatToPhysical z q) ∧
          D4b1JetEq k5NormalIdx (ball z₀ ρ_i) N d_m
            (fun u => storedMoser (Y₁ u.1) i false u.2 q)
            (fun u => storedMoser (Y₂ u.1) i false u.2 q) := by
      intro i
      obtain ⟨Φ₁, m₁, hΦ₁, _, _, hΦ₁0, _, _, hDat₁⟩ := hPatch P hP i L₁.metric A₁.frame 0 z₀ hz₀ hEin₁ hR_rad hRad1
        (fun a b => (hMetAn a b).1) (fun a b => (hFAn0 a b).1)
      obtain ⟨Φ₂, m₂, hΦ₂, _, _, hΦ₂0, _, _, hDat₂⟩ := hPatch P hP i L₂.metric A₂.frame 0 z₀ hz₀ hEin₂ hR_rad hRad2
        (fun a b => (hMetAn a b).2) (fun a b => (hFAn0 a b).2)
      obtain ⟨N₁, hN₁, hN₁eq⟩ := hTimeComp (actualMoserRescaledField P i L₁.metric A₁.frame) (0 : ℂ) z₀
        (fun s => (hY_joint i s z₀ hz₀V).1)
      obtain ⟨N₂, hN₂, hN₂eq⟩ := hTimeComp (actualMoserRescaledField P i L₂.metric A₂.frame) (0 : ℂ) z₀
        (fun s => (hY_joint i s z₀ hz₀V).2)
      let G₁ : ℂ × P9Pt → C(Segment, P9Pt) := fun q => N₁ (q.1, Φ₁ q)
      let G₂ : ℂ × P9Pt → C(Segment, P9Pt) := fun q => N₂ (q.1, Φ₂ q)
      have hG₁_an : AnalyticAt ℂ G₁ (0, z₀) :=
        d4b1_an_comp_of (analyticAt_fst.prod hΦ₁) (by rw [hΦ₁0]; exact hN₁)
      have hG₂_an : AnalyticAt ℂ G₂ (0, z₀) :=
        d4b1_an_comp_of (analyticAt_fst.prod hΦ₂) (by rw [hΦ₂0]; exact hN₂)
      have hG₁_ev : ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ∀ s : Segment, G₁ q s = actualMoserRescaledField P i L₁.metric A₁.frame (q.1, ((s : ℝ) : ℂ), Φ₁ q s) :=
        (show Tendsto (fun q : ℂ × P9Pt => (q.1, Φ₁ q)) (𝓝 ((0 : ℂ), z₀)) (𝓝 ((0 : ℂ), ContinuousMap.const Segment z₀)) by
          rw [← hΦ₁0]; exact continuousAt_fst.prodMk hΦ₁.continuousAt).eventually hN₁eq
      have hG₂_ev : ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ∀ s : Segment, G₂ q s = actualMoserRescaledField P i L₂.metric A₂.frame (q.1, ((s : ℝ) : ℂ), Φ₂ q s) :=
        (show Tendsto (fun q : ℂ × P9Pt => (q.1, Φ₂ q)) (𝓝 ((0 : ℂ), z₀)) (𝓝 ((0 : ℂ), ContinuousMap.const Segment z₀)) by
          rw [← hΦ₂0]; exact continuousAt_fst.prodMk hΦ₂.continuousAt).eventually hN₂eq
      -- `Φ_k q s ∈ V` eventually around `(0, z₀)` using open ball around `z₀` inside `V`
      obtain ⟨rV, hrV, hrV_sub⟩ := Metric.isOpen_iff.mp hVO z₀ hz₀V
      have hΦ₁_V : ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ∀ s : Segment, Φ₁ q s ∈ V := by
        have hnb : ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), Φ₁ q ∈ ball (ContinuousMap.const Segment z₀) rV :=
          hΦ₁.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hΦ₁0]; exact Metric.mem_ball_self hrV))
        refine hnb.mono fun q hq s => hrV_sub ?_
        have hdist : dist (Φ₁ q s) z₀ ≤ dist (Φ₁ q) (ContinuousMap.const Segment z₀) := by
          rw [dist_eq_norm, dist_eq_norm]
          exact ContinuousMap.norm_coe_le_norm (Φ₁ q - ContinuousMap.const Segment z₀) s
        exact lt_of_le_of_lt hdist (Metric.mem_ball.mp hq)
      have hΦ₂_V : ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ∀ s : Segment, Φ₂ q s ∈ V := by
        have hnb : ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), Φ₂ q ∈ ball (ContinuousMap.const Segment z₀) rV :=
          hΦ₂.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hΦ₂0]; exact Metric.mem_ball_self hrV))
        refine hnb.mono fun q hq s => hrV_sub ?_
        have hdist : dist (Φ₂ q s) z₀ ≤ dist (Φ₂ q) (ContinuousMap.const Segment z₀) := by
          rw [dist_eq_norm, dist_eq_norm]
          exact ContinuousMap.norm_coe_le_norm (Φ₂ q - ContinuousMap.const Segment z₀) s
        exact lt_of_le_of_lt hdist (Metric.mem_ball.mp hq)
      have hD_ev : ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), q.2 ∈ D₁.chart i ∧ q.2 ∈ D₂.chart i :=
        Filter.Eventually.and (continuous_snd.continuousAt.preimage_mem_nhds ((hDom₁.2.2.2.1 i).mem_nhds (hz₀D i).1))
          (continuous_snd.continuousAt.preimage_mem_nhds ((hDom₂.2.2.2.1 i).mem_nhds (hz₀D i).2))
      have hall := hΦ₁.eventually_analyticAt.and (hΦ₂.eventually_analyticAt.and (hG₁_an.eventually_analyticAt.and (hG₂_an.eventually_analyticAt.and
        (hΦ₁_V.and (hΦ₂_V.and (hG₁_ev.and (hG₂_ev.and (hDat₁.and (hDat₂.and (hD_ev.and
          ((continuous_fst.continuousAt (x := ((0 : ℂ), z₀))).eventually (hEvM₁.and hEvM₂))))))))))))
      obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff_ball.mp hall
      let r_i := min η rε_v
      let ρ_i := min η rV
      have hr_i : 0 < r_i := lt_min hη hrε_v
      have hρ_i : 0 < ρ_i := lt_min hη hrV
      have hsub_η : ∀ q ∈ ball (0 : ℂ) r_i ×ˢ ball z₀ ρ_i, q ∈ ball ((0 : ℂ), z₀) η := fun q hq => by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (min_le_left _ _),
          lt_of_lt_of_le (Metric.mem_ball.mp hq.2) (min_le_left _ _)⟩
      have hsub_V : ball z₀ ρ_i ⊆ V := fun z hz => hrV_sub (Metric.ball_subset_ball (min_le_right _ _) hz)
      have hInt : ∀ q ∈ ball (0 : ℂ) r_i ×ˢ ball z₀ ρ_i,
          Φ₁ q = ContinuousMap.const Segment q.2 + (VolterraPrimitive.primitiveCLM (G₁ q) - ContinuousMap.const Segment (VolterraPrimitive.primitiveCLM (G₁ q) moserInitialTime)) ∧
          Φ₂ q = ContinuousMap.const Segment q.2 + (VolterraPrimitive.primitiveCLM (G₂ q) - ContinuousMap.const Segment (VolterraPrimitive.primitiveCLM (G₂ q) moserInitialTime)) := fun q hq => by
        have h := hηb q (hsub_η q hq)
        exact ⟨d4b1_moser_solves_to_integral h.2.2.2.2.2.2.2.2.1.1.solves h.2.2.2.2.2.2.1,
          d4b1_moser_solves_to_integral h.2.2.2.2.2.2.2.2.2.1.1.solves h.2.2.2.2.2.2.2.1⟩
      -- At `ε = 0`: `V_k (0, s, Φ_k (0, z) s) = 0`, so `G_k (0, z) = 0`, hence `Φ_k (0, z) = const z`!
      have hΦ0 : ∀ z ∈ ball z₀ ρ_i, Φ₁ (0, z) = ContinuousMap.const Segment z ∧ Φ₂ (0, z) = ContinuousMap.const Segment z := fun z hz => by
        have h := hηb (0, z) (hsub_η (0, z) ⟨Metric.mem_ball_self hr_i, hz⟩)
        have hgi := hInt (0, z) ⟨Metric.mem_ball_self hr_i, hz⟩
        have hG10 : G₁ (0, z) = 0 := by
          ext s a; rw [h.2.2.2.2.2.2.1 s]; exact ((hY_box i s a).2.2.1 _ (h.2.2.2.2.1 s)).1
        have hG20 : G₂ (0, z) = 0 := by
          ext s a; rw [h.2.2.2.2.2.2.2.1 s]; exact ((hY_box i s a).2.2.1 _ (h.2.2.2.2.2.1 s)).2
        exact ⟨by rw [hgi.1, hG10, map_zero]; ext s; simp, by rw [hgi.2, hG20, map_zero]; ext s; simp⟩
      have hEqM : ∀ q ∈ ball (0 : ℂ) r_i ×ˢ ball z₀ ρ_i,
          storedMoser (Y₁ q.1) i false q.2 = generationFlatToPhysical (Φ₁ q moserFinalTime) ∧
          storedMoser (Y₂ q.1) i false q.2 = generationFlatToPhysical (Φ₂ q moserFinalTime) := fun q hq => by
        have h := hηb q (hsub_η q hq)
        have h1 := hStoredEq P i L₁.metric A₁.frame q (Φ₁ q) (m₁ q) h.2.2.2.2.2.2.2.2.1.1
          (generationRayForms (generationPhysicalRay P Λ L₁ A₁ q.1)) D₁ (Y₁ q.1)
          h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1.1 rfl
        have h2 := hStoredEq P i L₂.metric A₂.frame q (Φ₂ q) (m₂ q) h.2.2.2.2.2.2.2.2.2.1.1
          (generationRayForms (generationPhysicalRay P Λ L₂ A₂ q.1)) D₂ (Y₂ q.1)
          h.2.2.2.2.2.2.2.2.2.2.2.2 h.2.2.2.2.2.2.2.2.2.2.1.2 rfl
        rw [hP.2.2.2.2.1] at h1 h2; exact ⟨h1, h2⟩
      have hΦ_jet := hEng.2.2.2.2.2.1 5 k5NormalIdx (ball z₀ ρ_i) V r_i N D_v moserInitialTime
        (actualMoserRescaledField P i L₁.metric A₁.frame) (actualMoserRescaledField P i L₂.metric A₂.frame)
        Φ₁ Φ₂ isOpen_ball hVO hr_i (by omega) hsub_V
        (fun s a => ⟨fun q hq => (hY_box i s a).1 q ⟨Metric.ball_subset_ball (min_le_right _ _) hq.1, hq.2⟩,
          fun q hq => (hY_box i s a).2.1 q ⟨Metric.ball_subset_ball (min_le_right _ _) hq.1, hq.2⟩,
          fun y hy => ((hY_box i s a).2.2.1 y hy).1, (hY_box i s a).2.2.2⟩)
        (fun q hq => (hηb q (hsub_η q hq)).1) (fun q hq => (hηb q (hsub_η q hq)).2.1)
        (fun q hq s => ⟨(hηb q (hsub_η q hq)).2.2.2.2.1 s, (hηb q (hsub_η q hq)).2.2.2.2.2.1 s⟩)
        hΦ0
        ⟨G₁, G₂, fun q hq => (hηb q (hsub_η q hq)).2.2.1, fun q hq => (hηb q (hsub_η q hq)).2.2.2.1,
          fun q hq s => ⟨(hηb q (hsub_η q hq)).2.2.2.2.2.2.1 s, (hηb q (hsub_η q hq)).2.2.2.2.2.2.2.1 s⟩, hInt⟩
        moserFinalTime
      have hΦf_an : ∀ a : Fin 5,
          AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => Φ₁ q moserFinalTime a) (ball 0 r_i ×ˢ ball z₀ ρ_i) ∧
          AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => Φ₂ q moserFinalTime a) (ball 0 r_i ×ˢ ball z₀ ρ_i) ∧
          D4b1JetEq k5NormalIdx (ball z₀ ρ_i) N d_m (fun q => Φ₁ q moserFinalTime a) (fun q => Φ₂ q moserFinalTime a) := fun a =>
        ⟨fun q hq => d4b1_an_comp_of (d4b1_an_comp_of (hηb q (hsub_η q hq)).1 ((ContinuousMap.evalCLM ℂ moserFinalTime).analyticAt _)) (d4b1_an_proj a _),
         fun q hq => d4b1_an_comp_of (d4b1_an_comp_of (hηb q (hsub_η q hq)).2.1 ((ContinuousMap.evalCLM ℂ moserFinalTime).analyticAt _)) (d4b1_an_proj a _),
         d4b1_jet_mono hCalc isOpen_ball (by omega) (hΦ_jet a)⟩
      have halg := (hEng.1 5 k5NormalIdx (ball z₀ ρ_i) r_i N d_m isOpen_ball hr_i).1
      have hP_jet : ∀ q : Fin 5,
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => generationFlatToPhysical (Φ₁ u moserFinalTime) q) (ball 0 r_i ×ˢ ball z₀ ρ_i) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => generationFlatToPhysical (Φ₂ u moserFinalTime) q) (ball 0 r_i ×ˢ ball z₀ ρ_i) ∧
          D4b1JetEq k5NormalIdx (ball z₀ ρ_i) N d_m
            (fun u => generationFlatToPhysical (Φ₁ u moserFinalTime) q)
            (fun u => generationFlatToPhysical (Φ₂ u moserFinalTime) q) := fun q => by
        fin_cases q <;> dsimp only
        · show AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => -Φ₁ u moserFinalTime 3) _ ∧
              AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => -Φ₂ u moserFinalTime 3) _ ∧
              D4b1JetEq k5NormalIdx (ball z₀ ρ_i) N d_m (fun u => -Φ₁ u moserFinalTime 3) (fun u => -Φ₂ u moserFinalTime 3)
          have hneg := (halg (fun _ : ℂ × P9Pt => (0 : ℂ)) (fun _ : ℂ × P9Pt => (0 : ℂ)) _ _ analyticOnNhd_const analyticOnNhd_const (hΦf_an 3).1 (hΦf_an 3).2.1
            (fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero isOpen_ball _) (hΦf_an 3).2.2).2.1
          exact ⟨fun u hu => d4b1_an_neg ((hΦf_an 3).1 u hu), fun u hu => d4b1_an_neg ((hΦf_an 3).2.1 u hu),
            fun l hl => (hId 5 k5NormalIdx (ball z₀ ρ_i) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (hneg l hl) fun z _ => by
              congr 1; funext ε; ring⟩
        · show AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Φ₁ u moserFinalTime 1) _ ∧
              AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Φ₂ u moserFinalTime 1) _ ∧
              D4b1JetEq k5NormalIdx (ball z₀ ρ_i) N d_m (fun u => Φ₁ u moserFinalTime 1) (fun u => Φ₂ u moserFinalTime 1)
          exact ⟨(hΦf_an 1).1, (hΦf_an 1).2.1, (hΦf_an 1).2.2⟩
        · show AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Φ₁ u moserFinalTime 0 + Φ₁ u moserFinalTime 4 * Φ₁ u moserFinalTime 3) _ ∧
              AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Φ₂ u moserFinalTime 0 + Φ₂ u moserFinalTime 4 * Φ₂ u moserFinalTime 3) _ ∧
              D4b1JetEq k5NormalIdx (ball z₀ ρ_i) N d_m (fun u => Φ₁ u moserFinalTime 0 + Φ₁ u moserFinalTime 4 * Φ₁ u moserFinalTime 3) (fun u => Φ₂ u moserFinalTime 0 + Φ₂ u moserFinalTime 4 * Φ₂ u moserFinalTime 3)
          have hm := (halg _ _ _ _ (hΦf_an 4).1 (hΦf_an 4).2.1 (hΦf_an 3).1 (hΦf_an 3).2.1 (hΦf_an 4).2.2 (hΦf_an 3).2.2).2.2
          have ha := (halg _ _ _ _ (hΦf_an 0).1 (hΦf_an 0).2.1
            (fun u hu => d4b1_an_mul ((hΦf_an 4).1 u hu) ((hΦf_an 3).1 u hu))
            (fun u hu => d4b1_an_mul ((hΦf_an 4).2.1 u hu) ((hΦf_an 3).2.1 u hu)) (hΦf_an 0).2.2 hm).1
          exact ⟨fun u hu => d4b1_an_add ((hΦf_an 0).1 u hu) (d4b1_an_mul ((hΦf_an 4).1 u hu) ((hΦf_an 3).1 u hu)),
            fun u hu => d4b1_an_add ((hΦf_an 0).2.1 u hu) (d4b1_an_mul ((hΦf_an 4).2.1 u hu) ((hΦf_an 3).2.1 u hu)), ha⟩
        · show AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => -Φ₁ u moserFinalTime 2) _ ∧
              AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => -Φ₂ u moserFinalTime 2) _ ∧
              D4b1JetEq k5NormalIdx (ball z₀ ρ_i) N d_m (fun u => -Φ₁ u moserFinalTime 2) (fun u => -Φ₂ u moserFinalTime 2)
          have hneg := (halg (fun _ : ℂ × P9Pt => (0 : ℂ)) (fun _ : ℂ × P9Pt => (0 : ℂ)) _ _ analyticOnNhd_const analyticOnNhd_const (hΦf_an 2).1 (hΦf_an 2).2.1
            (fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero isOpen_ball _) (hΦf_an 2).2.2).2.1
          exact ⟨fun u hu => d4b1_an_neg ((hΦf_an 2).1 u hu), fun u hu => d4b1_an_neg ((hΦf_an 2).2.1 u hu),
            fun l hl => (hId 5 k5NormalIdx (ball z₀ ρ_i) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (hneg l hl) fun z _ => by
              congr 1; funext ε; ring⟩
        · show AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => -Φ₁ u moserFinalTime 4) _ ∧
              AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => -Φ₂ u moserFinalTime 4) _ ∧
              D4b1JetEq k5NormalIdx (ball z₀ ρ_i) N d_m (fun u => -Φ₁ u moserFinalTime 4) (fun u => -Φ₂ u moserFinalTime 4)
          have hneg := (halg (fun _ : ℂ × P9Pt => (0 : ℂ)) (fun _ : ℂ × P9Pt => (0 : ℂ)) _ _ analyticOnNhd_const analyticOnNhd_const (hΦf_an 4).1 (hΦf_an 4).2.1
            (fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero isOpen_ball _) (hΦf_an 4).2.2).2.1
          exact ⟨fun u hu => d4b1_an_neg ((hΦf_an 4).1 u hu), fun u hu => d4b1_an_neg ((hΦf_an 4).2.1 u hu),
            fun l hl => (hId 5 k5NormalIdx (ball z₀ ρ_i) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (hneg l hl) fun z _ => by
              congr 1; funext ε; ring⟩
      refine ⟨r_i, ρ_i, hr_i, hρ_i, min_le_right _ _, hsub_V,
        fun z hz => (hηb (0, z) (hsub_η (0, z) ⟨Metric.mem_ball_self hr_i, hz⟩)).2.2.2.2.2.2.2.2.2.2.1, fun q => ?_⟩
      refine ⟨fun u hu => ((hP_jet q).1 u hu).congr (Filter.Eventually.mono ((isOpen_ball.prod isOpen_ball).mem_nhds hu) fun p hp => (congrFun (hEqM p hp).1 q).symm),
        fun u hu => ((hP_jet q).2.1 u hu).congr (Filter.Eventually.mono ((isOpen_ball.prod isOpen_ball).mem_nhds hu) fun p hp => (congrFun (hEqM p hp).2 q).symm),
        fun z hz => by
          have he := hEqM (0, z) ⟨Metric.mem_ball_self hr_i, hz⟩
          have hf0 := hΦ0 z hz
          rw [he.1, he.2, hf0.1, hf0.2]; exact ⟨rfl, rfl⟩,
        fun l hl => (hId 5 k5NormalIdx (ball z₀ ρ_i) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ ((hP_jet q).2.2 l hl) fun z hz =>
          d4b1_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hr_i)) fun ε hε => by
            dsimp only; rw [congrFun (hEqM (ε, z) ⟨hε, hz⟩).1 q, congrFun (hEqM (ε, z) ⟨hε, hz⟩).2 q]) l⟩
    classical
    choose r_i ρ_i hr_i hρ_i hr_le hρV hρD hres using hchart
    let r₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty r_i
    let ρ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ_i
    have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff _).mpr fun i _ => hr_i i
    have hρ₀ : 0 < ρ₀ := (Finset.lt_inf'_iff _).mpr fun i _ => hρ_i i
    have hr_le_i : ∀ i, r₀ ≤ r_i i := fun i => Finset.inf'_le r_i (Finset.mem_univ i)
    have hρ_le_i : ∀ i, ρ₀ ≤ ρ_i i := fun i => Finset.inf'_le ρ_i (Finset.mem_univ i)
    refine ⟨r₀, ρ₀, hr₀, hρ₀, le_trans (hr_le_i (false, false)) (hr_le (false, false)),
      (Metric.ball_subset_ball (hρ_le_i (false, false))).trans (hρV (false, false)),
      fun i => (Metric.ball_subset_ball (hρ_le_i i)).trans (hρD i), fun i q => ?_⟩
    exact ⟨fun u hu => (hres i q).1 u ⟨Metric.ball_subset_ball (hr_le_i i) hu.1, Metric.ball_subset_ball (hρ_le_i i) hu.2⟩,
      fun u hu => (hres i q).2.1 u ⟨Metric.ball_subset_ball (hr_le_i i) hu.1, Metric.ball_subset_ball (hρ_le_i i) hu.2⟩,
      fun z hz => (hres i q).2.2.1 z (Metric.ball_subset_ball (hρ_le_i i) hz),
      d4b1_jet_restrict hId isOpen_ball isOpen_ball (Metric.ball_subset_ball (hρ_le_i i)) (hres i q).2.2.2⟩
  -- Cover `CompactModelSky` by finitely many `(r₀, ρ₀)` balls and glue globally on `k5Tube δ_m R_m` via `d4b1_locIdeal_of_open_cover`!
  classical
  choose r₀ ρ₀ hr₀ hρ₀ hr₀_le hρ₀V hρ₀D hloc_res using hloc
  have hcover_prop : ∀ z : P9Pt, CompactModelSky z → ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
      ∃ z₀ : P9Pt, ∃ hz₀ : CompactModelSky z₀, q.1 ∈ ball 0 (r₀ z₀ hz₀) ∧ q.2 ∈ ball z₀ (ρ₀ z₀ hz₀) := fun z hz =>
    Filter.Eventually.mono ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨Metric.mem_ball_self (hr₀ z hz), Metric.mem_ball_self (hρ₀ z hz)⟩)
      fun q hq => ⟨z, hz, hq.1, hq.2⟩
  obtain ⟨rε₁, δ₁, R₁, hrε₁, hδ₁, h1R₁, hcov1⟩ := d4b1_compact_sky_ball_cover hcover_prop
  let rε_m := min rε₁ rε_v
  let δ_m := min δ₁ δ_v
  let R_m := min R₁ R_v
  have hrε_m : 0 < rε_m := lt_min hrε₁ hrε_v
  have hδ_m : 0 < δ_m := lt_min hδ₁ hδ_v
  have h1R_m : 1 < R_m := lt_min h1R₁ h1R_v
  let Um : Set P9Pt := k5Tube δ_m R_m
  have hUmO : IsOpen Um := d4b1_isOpen_k5Tube δ_m R_m
  have hUm_sub1 : ∀ q ∈ ball (0 : ℂ) rε_m ×ˢ Um, q ∈ ball (0 : ℂ) rε₁ ×ˢ k5Tube δ₁ R₁ := fun q hq =>
    ⟨Metric.ball_subset_ball (min_le_left _ _) hq.1,
     lt_of_lt_of_le hq.2.1 (min_le_left _ _), lt_of_lt_of_le hq.2.2.1 (min_le_left _ _),
     lt_of_lt_of_le hq.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hq.2.2.2.2.1 (min_le_left _ _),
     lt_of_lt_of_le hq.2.2.2.2.2 (min_le_left _ _)⟩
  refine ⟨rε_m, δ_m, R_m, hrε_m, hδ_m, h1R_m, min_le_right _ _, min_le_right _ _, min_le_right _ _,
    fun i z hz => by
      obtain ⟨z₀, hz₀, _, hzB⟩ := hcov1 (0, z) (hUm_sub1 (0, z) ⟨Metric.mem_ball_self hrε_m, hz⟩)
      exact hρ₀D z₀ hz₀ i hzB,
    fun i q => ?_⟩
  have hAn1 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 rε_m ×ˢ Um) := fun u hu => by
    obtain ⟨z₀, hz₀, h1, h2⟩ := hcov1 u (hUm_sub1 u hu)
    exact (hloc_res z₀ hz₀ i q).1 u ⟨h1, h2⟩
  have hAn2 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 rε_m ×ˢ Um) := fun u hu => by
    obtain ⟨z₀, hz₀, h1, h2⟩ := hcov1 u (hUm_sub1 u hu)
    exact (hloc_res z₀ hz₀ i q).2.1 u ⟨h1, h2⟩
  refine ⟨hAn1, hAn2, fun z hz => by
    obtain ⟨z₀, hz₀, _, h2⟩ := hcov1 (0, z) (hUm_sub1 (0, z) ⟨Metric.mem_ball_self hrε_m, hz⟩)
    exact (hloc_res z₀ hz₀ i q).2.2.1 z h2, fun l hl => ?_⟩
  refine d4b1_locIdeal_of_open_cover hCalc hUmO
    (d4b1_anOn_ampTaylorCoeff hUmO hrε_m (fun u hu => d4b1_an_sub (hAn1 u hu) (hAn2 u hu)) l) fun z hz _ => ?_
  obtain ⟨z₀, hz₀, _, hzB⟩ := hcov1 (0, z) (hUm_sub1 (0, z) ⟨Metric.mem_ball_self hrε_m, hz⟩)
  exact ⟨ball z₀ (ρ₀ z₀ hz₀) ∩ Um, isOpen_ball.inter hUmO, ⟨hzB, hz⟩, Set.inter_subset_right,
    d4b1_ideal_restrict hId isOpen_ball (isOpen_ball.inter hUmO) Set.inter_subset_left ((hloc_res z₀ hz₀ i q).2.2.2 l hl)⟩


/-- Step 4D: Moser multipliers `.moserMultiplier i false` and `.moserMultiplier i true` on `k5Tube δ_mu R_mu`. -/
private theorem d4b1_step4d_pull_gF
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {N d_mult d_m D_f : ℕ} (hdmN : d_mult + N ≤ d_m) (hDf : d_mult + N ≤ D_f)
    (P : GenerationPresentation) (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
    (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    {rε_f ρ_f : ℝ}
    (hgjet : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => L₁.metric u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => L₂.metric u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ_f) N D_f
        (fun u => L₁.metric u.1 (d4b1PointEquiv u.2) a b) (fun u => L₂.metric u.1 (d4b1PointEquiv u.2) a b))
    (hFjet : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => A₁.frame u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => A₂.frame u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ_f) N D_f
        (fun u => A₁.frame u.1 (d4b1PointEquiv u.2) a b) (fun u => A₂.frame u.1 (d4b1PointEquiv u.2) a b))
    {rε_m δ_m R_m rε_mu δ_mu R_mu : ℝ} (hrε_mu : 0 < rε_mu)
    (hrε_m_le : rε_mu ≤ rε_m) (hrε_f_le : rε_mu ≤ rε_f)
    (hUmu_subm : k5Tube δ_mu R_mu ⊆ k5Tube δ_m R_m)
    (hMosF : ∀ (i : K5Chart) (q : Fin 5),
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      (∀ z ∈ k5Tube δ_m R_m,
        storedMoser (Y₁ 0) i false z q = generationFlatToPhysical z q ∧
        storedMoser (Y₂ 0) i false z q = generationFlatToPhysical z q) ∧
      D4b1JetEq k5NormalIdx (k5Tube δ_m R_m) N d_m
        (fun u => storedMoser (Y₁ u.1) i false u.2 q)
        (fun u => storedMoser (Y₂ u.1) i false u.2 q))
    (i : K5Chart)
    (hhb_on : ∀ u ∈ ball (0 : ℂ) rε_mu ×ˢ k5Tube δ_mu R_mu,
      d4b1PointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₁ u.1) i false u.2)) ∈ ball (0 : Fin 4 → ℂ) ρ_f ∧
      d4b1PointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₂ u.1) i false u.2)) ∈ ball (0 : Fin 4 → ℂ) ρ_f) :
    let Umu : Set P9Pt := k5Tube δ_mu R_mu
    let c : Bool × Bool := P.physicalChart i
    (∀ q : Fin 5, AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 rε_mu ×ˢ Umu) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 rε_mu ×ˢ Umu) ∧
      D4b1JetEq k5NormalIdx Umu N d_m (fun u => storedMoser (Y₁ u.1) i false u.2 q) (fun u => storedMoser (Y₂ u.1) i false u.2 q)) ∧
    (∀ p q : Index, AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => L₁.metric u.1 (hitBase c (storedMoser (Y₁ u.1) i false u.2)) p q) (ball 0 rε_mu ×ˢ Umu) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => L₂.metric u.1 (hitBase c (storedMoser (Y₂ u.1) i false u.2)) p q) (ball 0 rε_mu ×ˢ Umu) ∧
      D4b1JetEq k5NormalIdx Umu N d_mult
        (fun u => L₁.metric u.1 (hitBase c (storedMoser (Y₁ u.1) i false u.2)) p q)
        (fun u => L₂.metric u.1 (hitBase c (storedMoser (Y₂ u.1) i false u.2)) p q)) ∧
    (∀ p : Index, AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => canonDir (A₁.frame u.1) c (storedMoser (Y₁ u.1) i false u.2) p) (ball 0 rε_mu ×ˢ Umu) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => canonDir (A₂.frame u.1) c (storedMoser (Y₂ u.1) i false u.2) p) (ball 0 rε_mu ×ˢ Umu) ∧
      D4b1JetEq k5NormalIdx Umu N d_mult
        (fun u => canonDir (A₁.frame u.1) c (storedMoser (Y₁ u.1) i false u.2) p)
        (fun u => canonDir (A₂.frame u.1) c (storedMoser (Y₂ u.1) i false u.2) p)) := by
  let Umu : Set P9Pt := k5Tube δ_mu R_mu
  have hUmuO : IsOpen Umu := d4b1_isOpen_k5Tube δ_mu R_mu
  let c : Bool × Bool := P.physicalChart i
  let φ₁ : ℂ × P9Pt → (Fin 4 → ℂ) := fun u => d4b1PointEquiv.symm (hitBase c (storedMoser (Y₁ u.1) i false u.2))
  let φ₂ : ℂ × P9Pt → (Fin 4 → ℂ) := fun u => d4b1PointEquiv.symm (hitBase c (storedMoser (Y₂ u.1) i false u.2))
  have hM_mu : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 rε_mu ×ˢ Umu) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 rε_mu ×ˢ Umu) ∧
      D4b1JetEq k5NormalIdx Umu N d_m
        (fun u => storedMoser (Y₁ u.1) i false u.2 q) (fun u => storedMoser (Y₂ u.1) i false u.2 q) := fun q =>
    ⟨fun u hu => (hMosF i q).1 u ⟨Metric.ball_subset_ball hrε_m_le hu.1, hUmu_subm hu.2⟩,
     fun u hu => (hMosF i q).2.1 u ⟨Metric.ball_subset_ball hrε_m_le hu.1, hUmu_subm hu.2⟩,
     d4b1_jet_restrict hId (d4b1_isOpen_k5Tube δ_m R_m) hUmuO hUmu_subm (hMosF i q).2.2.2⟩
  have hφ_props : ∀ k : Fin 4,
      AnalyticOnNhd ℂ (fun u => φ₁ u k) (ball 0 rε_mu ×ˢ Umu) ∧
      AnalyticOnNhd ℂ (fun u => φ₂ u k) (ball 0 rε_mu ×ˢ Umu) ∧
      D4b1JetEq k5NormalIdx Umu N (d_mult + N) (fun u => φ₁ u k) (fun u => φ₂ u k) := fun k => by
    have hcase : ∀ (a : Index),
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => hitBase c (storedMoser (Y₁ u.1) i false u.2) a) (ball 0 rε_mu ×ˢ Umu) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => hitBase c (storedMoser (Y₂ u.1) i false u.2) a) (ball 0 rε_mu ×ˢ Umu) ∧
        D4b1JetEq k5NormalIdx Umu N (d_mult + N)
          (fun u => hitBase c (storedMoser (Y₁ u.1) i false u.2) a)
          (fun u => hitBase c (storedMoser (Y₂ u.1) i false u.2) a) := fun a => by
      unfold hitBase; split_ifs
      · exact ⟨analyticOnNhd_const, analyticOnNhd_const, fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hUmuO _⟩
      · exact ⟨(hM_mu 0).1, (hM_mu 0).2.1, d4b1_jet_mono hCalc hUmuO hdmN (hM_mu 0).2.2⟩
      · exact ⟨(hM_mu 1).1, (hM_mu 1).2.1, d4b1_jet_mono hCalc hUmuO hdmN (hM_mu 1).2.2⟩
      · exact ⟨(hM_mu 2).1, (hM_mu 2).2.1, d4b1_jet_mono hCalc hUmuO hdmN (hM_mu 2).2.2⟩
    have hrew1 : (fun u => φ₁ u k) = fun u => hitBase c (storedMoser (Y₁ u.1) i false u.2) (finProdFinEquiv.symm k) :=
      funext fun u => d4b1_pointEquiv_symm_apply _ k
    have hrew2 : (fun u => φ₂ u k) = fun u => hitBase c (storedMoser (Y₂ u.1) i false u.2) (finProdFinEquiv.symm k) :=
      funext fun u => d4b1_pointEquiv_symm_apply _ k
    rw [hrew1, hrew2]; exact hcase (finProdFinEquiv.symm k)
  have hφ0_eq : ∀ z ∈ Umu, φ₁ (0, z) = φ₂ (0, z) := fun z hz => by
    have hm1 : storedMoser (Y₁ 0) i false z = generationFlatToPhysical z := funext fun q => ((hMosF i q).2.2.1 z (hUmu_subm hz)).1
    have hm2 : storedMoser (Y₂ 0) i false z = generationFlatToPhysical z := funext fun q => ((hMosF i q).2.2.1 z (hUmu_subm hz)).2
    simp only [φ₁, φ₂, hm1, hm2]
  have hφ0_sky : ∀ z ∈ Umu, (∀ s ∈ k5NormalIdx, z s = 0) → ∀ k ∈ Finset.univ, φ₁ (0, z) k = 0 := fun z hz hz0 k _ => by
    have hm1 : storedMoser (Y₁ 0) i false z = generationFlatToPhysical z := funext fun q => ((hMosF i q).2.2.1 z (hUmu_subm hz)).1
    have hsky : z ∈ k5Sky := ⟨hz0 0 (by decide), hz0 1 (by decide), hz0 3 (by decide)⟩
    dsimp only [φ₁]; rw [hm1, d4b1_flat_to_phys_sky_hitBase c z hsky, map_zero]; rfl
  have hg_comp : ∀ p q : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => L₁.metric u.1 (hitBase c (storedMoser (Y₁ u.1) i false u.2)) p q) (ball 0 rε_mu ×ˢ Umu) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => L₂.metric u.1 (hitBase c (storedMoser (Y₂ u.1) i false u.2)) p q) (ball 0 rε_mu ×ˢ Umu) ∧
      D4b1JetEq k5NormalIdx Umu N d_mult
        (fun u => L₁.metric u.1 (hitBase c (storedMoser (Y₁ u.1) i false u.2)) p q)
        (fun u => L₂.metric u.1 (hitBase c (storedMoser (Y₂ u.1) i false u.2)) p q) := fun p q => by
    have hc := hEng.2.2.1.2 5 4 k5NormalIdx Finset.univ Umu (ball 0 ρ_f) rε_mu N (d_mult + N) φ₁ φ₂
      (fun u => L₁.metric u.1 (d4b1PointEquiv u.2) p q) (fun u => L₂.metric u.1 (d4b1PointEquiv u.2) p q)
      hUmuO isOpen_ball hrε_mu (Nat.le_add_left N d_mult)
      (fun k => (hφ_props k).1) (fun k => (hφ_props k).2.1) (fun u hu => hhb_on u hu)
      hφ0_eq hφ0_sky (fun k => (hφ_props k).2.2)
      (fun u hu => (hgjet p q).1 u ⟨Metric.ball_subset_ball hrε_f_le hu.1, hu.2⟩)
      (fun u hu => (hgjet p q).2.1 u ⟨Metric.ball_subset_ball hrε_f_le hu.1, hu.2⟩)
      (d4b1_jet_mono hCalc isOpen_ball hDf (hgjet p q).2.2)
    rw [Nat.add_sub_cancel] at hc
    exact ⟨fun u hu => (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_pi fun k => (hφ_props k).1 u hu))
        ((hgjet p q).1 (u.1, φ₁ u) ⟨Metric.ball_subset_ball hrε_f_le hu.1, (hhb_on u hu).1⟩)).congr (Eventually.of_forall fun v => by simp [φ₁]),
      fun u hu => (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_pi fun k => (hφ_props k).2.1 u hu))
        ((hgjet p q).2.1 (u.1, φ₂ u) ⟨Metric.ball_subset_ball hrε_f_le hu.1, (hhb_on u hu).2⟩)).congr (Eventually.of_forall fun v => by simp [φ₂]),
      by simpa only [φ₁, φ₂, LinearIsometryEquiv.apply_symm_apply] using hc⟩
  have hF_comp : ∀ p s : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => A₁.frame u.1 (hitBase c (storedMoser (Y₁ u.1) i false u.2)) p s) (ball 0 rε_mu ×ˢ Umu) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => A₂.frame u.1 (hitBase c (storedMoser (Y₂ u.1) i false u.2)) p s) (ball 0 rε_mu ×ˢ Umu) ∧
      D4b1JetEq k5NormalIdx Umu N d_mult
        (fun u => A₁.frame u.1 (hitBase c (storedMoser (Y₁ u.1) i false u.2)) p s)
        (fun u => A₂.frame u.1 (hitBase c (storedMoser (Y₂ u.1) i false u.2)) p s) := fun p s => by
    have hc := hEng.2.2.1.2 5 4 k5NormalIdx Finset.univ Umu (ball 0 ρ_f) rε_mu N (d_mult + N) φ₁ φ₂
      (fun u => A₁.frame u.1 (d4b1PointEquiv u.2) p s) (fun u => A₂.frame u.1 (d4b1PointEquiv u.2) p s)
      hUmuO isOpen_ball hrε_mu (Nat.le_add_left N d_mult)
      (fun k => (hφ_props k).1) (fun k => (hφ_props k).2.1) (fun u hu => hhb_on u hu)
      hφ0_eq hφ0_sky (fun k => (hφ_props k).2.2)
      (fun u hu => (hFjet p s).1 u ⟨Metric.ball_subset_ball hrε_f_le hu.1, hu.2⟩)
      (fun u hu => (hFjet p s).2.1 u ⟨Metric.ball_subset_ball hrε_f_le hu.1, hu.2⟩)
      (d4b1_jet_mono hCalc isOpen_ball hDf (hFjet p s).2.2)
    rw [Nat.add_sub_cancel] at hc
    exact ⟨fun u hu => (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_pi fun k => (hφ_props k).1 u hu))
        ((hFjet p s).1 (u.1, φ₁ u) ⟨Metric.ball_subset_ball hrε_f_le hu.1, (hhb_on u hu).1⟩)).congr (Eventually.of_forall fun v => by simp [φ₁]),
      fun u hu => (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_pi fun k => (hφ_props k).2.1 u hu))
        ((hFjet p s).2.1 (u.1, φ₂ u) ⟨Metric.ball_subset_ball hrε_f_le hu.1, (hhb_on u hu).2⟩)).congr (Eventually.of_forall fun v => by simp [φ₂]),
      by simpa only [φ₁, φ₂, LinearIsometryEquiv.apply_symm_apply] using hc⟩
  have halg := (hEng.1 5 k5NormalIdx Umu rε_mu N d_mult hUmuO hrε_mu).1
  have hnd_m : ∀ s : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => nullDir c (storedMoser (Y₁ u.1) i false u.2 3, storedMoser (Y₁ u.1) i false u.2 4) s) (ball 0 rε_mu ×ˢ Umu) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => nullDir c (storedMoser (Y₂ u.1) i false u.2 3, storedMoser (Y₂ u.1) i false u.2 4) s) (ball 0 rε_mu ×ˢ Umu) ∧
      D4b1JetEq k5NormalIdx Umu N d_mult
        (fun u => nullDir c (storedMoser (Y₁ u.1) i false u.2 3, storedMoser (Y₁ u.1) i false u.2 4) s)
        (fun u => nullDir c (storedMoser (Y₂ u.1) i false u.2 3, storedMoser (Y₂ u.1) i false u.2 4) s) := fun s => by
    have hsp1 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => p1Spinor c.1 (storedMoser (Y₁ u.1) i false u.2 3) s.1) (ball 0 rε_mu ×ˢ Umu) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => p1Spinor c.1 (storedMoser (Y₂ u.1) i false u.2 3) s.1) (ball 0 rε_mu ×ˢ Umu) ∧
        D4b1JetEq k5NormalIdx Umu N d_mult
          (fun u => p1Spinor c.1 (storedMoser (Y₁ u.1) i false u.2 3) s.1)
          (fun u => p1Spinor c.1 (storedMoser (Y₂ u.1) i false u.2 3) s.1) := by
      unfold p1Spinor; split_ifs
      · exact ⟨analyticOnNhd_const, analyticOnNhd_const, fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hUmuO _⟩
      · exact ⟨(hM_mu 3).1, (hM_mu 3).2.1, d4b1_jet_mono hCalc hUmuO (by omega) (hM_mu 3).2.2⟩
    have hsp2 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => p1Spinor c.2 (storedMoser (Y₁ u.1) i false u.2 4) s.2) (ball 0 rε_mu ×ˢ Umu) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => p1Spinor c.2 (storedMoser (Y₂ u.1) i false u.2 4) s.2) (ball 0 rε_mu ×ˢ Umu) ∧
        D4b1JetEq k5NormalIdx Umu N d_mult
          (fun u => p1Spinor c.2 (storedMoser (Y₁ u.1) i false u.2 4) s.2)
          (fun u => p1Spinor c.2 (storedMoser (Y₂ u.1) i false u.2 4) s.2) := by
      unfold p1Spinor; split_ifs
      · exact ⟨analyticOnNhd_const, analyticOnNhd_const, fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hUmuO _⟩
      · exact ⟨(hM_mu 4).1, (hM_mu 4).2.1, d4b1_jet_mono hCalc hUmuO (by omega) (hM_mu 4).2.2⟩
    exact ⟨fun u hu => d4b1_an_mul (hsp1.1 u hu) (hsp2.1 u hu),
      fun u hu => d4b1_an_mul (hsp1.2.1 u hu) (hsp2.2.1 u hu),
      (halg _ _ _ _ hsp1.1 hsp1.2.1 hsp2.1 hsp2.2.1 hsp1.2.2 hsp2.2.2).2.2⟩
  have hcd_m : ∀ p : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => canonDir (A₁.frame u.1) c (storedMoser (Y₁ u.1) i false u.2) p) (ball 0 rε_mu ×ˢ Umu) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => canonDir (A₂.frame u.1) c (storedMoser (Y₂ u.1) i false u.2) p) (ball 0 rε_mu ×ˢ Umu) ∧
      D4b1JetEq k5NormalIdx Umu N d_mult
        (fun u => canonDir (A₁.frame u.1) c (storedMoser (Y₁ u.1) i false u.2) p)
        (fun u => canonDir (A₂.frame u.1) c (storedMoser (Y₂ u.1) i false u.2) p) := fun p => by
    have hsum := d4b1_jet_sum hEng hId hUmuO hrε_mu Finset.univ
      (fun s u => A₁.frame u.1 (hitBase c (storedMoser (Y₁ u.1) i false u.2)) p s * nullDir c (storedMoser (Y₁ u.1) i false u.2 3, storedMoser (Y₁ u.1) i false u.2 4) s)
      (fun s u => A₂.frame u.1 (hitBase c (storedMoser (Y₂ u.1) i false u.2)) p s * nullDir c (storedMoser (Y₂ u.1) i false u.2 3, storedMoser (Y₂ u.1) i false u.2 4) s)
      (fun s _ u hu => d4b1_an_mul ((hF_comp p s).1 u hu) ((hnd_m s).1 u hu))
      (fun s _ u hu => d4b1_an_mul ((hF_comp p s).2.1 u hu) ((hnd_m s).2.1 u hu))
      (fun s _ => (halg _ _ _ _ (hF_comp p s).1 (hF_comp p s).2.1 (hnd_m s).1 (hnd_m s).2.1 (hF_comp p s).2.2 (hnd_m s).2.2).2.2)
    exact ⟨fun u hu => d4b1_an_finset_sum Finset.univ _ fun s _ => d4b1_an_mul ((hF_comp p s).1 u hu) ((hnd_m s).1 u hu),
      fun u hu => d4b1_an_finset_sum Finset.univ _ fun s _ => d4b1_an_mul ((hF_comp p s).2.1 u hu) ((hnd_m s).2.1 u hu), hsum⟩
  exact ⟨hM_mu, hg_comp, hcd_m⟩

private theorem d4b1_jet_idx_dot
    (hEng : T_5_9_jet_ode_implicit_prefix_v1) (hId : T_5_ideal_calculus)
    {U : Set P9Pt} (hUO : IsOpen U) {rε : ℝ} (hrε : 0 < rε) {N d : ℕ}
    (a₁ a₂ b₁ b₂ : Index → ℂ × P9Pt → ℂ)
    (ha : ∀ p : Index, AnalyticOnNhd ℂ (a₁ p) (ball 0 rε ×ˢ U) ∧ AnalyticOnNhd ℂ (a₂ p) (ball 0 rε ×ˢ U) ∧
      D4b1JetEq k5NormalIdx U N d (a₁ p) (a₂ p))
    (hb : ∀ p : Index, AnalyticOnNhd ℂ (b₁ p) (ball 0 rε ×ˢ U) ∧ AnalyticOnNhd ℂ (b₂ p) (ball 0 rε ×ˢ U) ∧
      D4b1JetEq k5NormalIdx U N d (b₁ p) (b₂ p)) :
    AnalyticOnNhd ℂ (fun u => ∑ p : Index, a₁ p u * b₁ p u) (ball 0 rε ×ˢ U) ∧
    AnalyticOnNhd ℂ (fun u => ∑ p : Index, a₂ p u * b₂ p u) (ball 0 rε ×ˢ U) ∧
    D4b1JetEq k5NormalIdx U N d (fun u => ∑ p : Index, a₁ p u * b₁ p u) (fun u => ∑ p : Index, a₂ p u * b₂ p u) := by
  have halg := (hEng.1 5 k5NormalIdx U rε N d hUO hrε).1
  exact ⟨fun u hu => d4b1_an_finset_sum Finset.univ _ fun p _ => d4b1_an_mul ((ha p).1 u hu) ((hb p).1 u hu),
    fun u hu => d4b1_an_finset_sum Finset.univ _ fun p _ => d4b1_an_mul ((ha p).2.1 u hu) ((hb p).2.1 u hu),
    d4b1_jet_sum hEng hId hUO hrε Finset.univ (fun p u => a₁ p u * b₁ p u) (fun p u => a₂ p u * b₂ p u)
      (fun p _ u hu => d4b1_an_mul ((ha p).1 u hu) ((hb p).1 u hu))
      (fun p _ u hu => d4b1_an_mul ((ha p).2.1 u hu) ((hb p).2.1 u hu))
      (fun p _ => (halg (a₁ p) (a₂ p) (b₁ p) (b₂ p) (ha p).1 (ha p).2.1 (hb p).1 (hb p).2.1 (ha p).2.2 (hb p).2.2).2.2)⟩

private theorem d4b1_step4d_f_jet
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {N d_mult d_m D_f : ℕ} (hdm1 : d_mult + 1 ≤ d_m) (hdmN : d_mult + N ≤ d_m) (hDf : d_mult + N ≤ D_f)
    (P : GenerationPresentation) (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
    (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    {rε_f ρ_f : ℝ} (_hρ_f : 0 < ρ_f)
    (hgjet : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => L₁.metric u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => L₂.metric u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ_f) N D_f
        (fun u => L₁.metric u.1 (d4b1PointEquiv u.2) a b) (fun u => L₂.metric u.1 (d4b1PointEquiv u.2) a b))
    (hFjet : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => A₁.frame u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => A₂.frame u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ_f) N D_f
        (fun u => A₁.frame u.1 (d4b1PointEquiv u.2) a b) (fun u => A₂.frame u.1 (d4b1PointEquiv u.2) a b))
    {rε_m δ_m R_m rε_mu δ_mu R_mu : ℝ} (hrε_mu : 0 < rε_mu)
    (hrε_m_le : rε_mu ≤ rε_m) (hrε_f_le : rε_mu ≤ rε_f)
    (hUmu_subm : k5Tube δ_mu R_mu ⊆ k5Tube δ_m R_m)
    (hMosF : ∀ (i : K5Chart) (q : Fin 5),
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      (∀ z ∈ k5Tube δ_m R_m,
        storedMoser (Y₁ 0) i false z q = generationFlatToPhysical z q ∧
        storedMoser (Y₂ 0) i false z q = generationFlatToPhysical z q) ∧
      D4b1JetEq k5NormalIdx (k5Tube δ_m R_m) N d_m
        (fun u => storedMoser (Y₁ u.1) i false u.2 q)
        (fun u => storedMoser (Y₂ u.1) i false u.2 q))
    (i : K5Chart)
    (hhb_on : ∀ u ∈ ball (0 : ℂ) rε_mu ×ˢ k5Tube δ_mu R_mu,
      d4b1PointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₁ u.1) i false u.2)) ∈ ball (0 : Fin 4 → ℂ) ρ_f ∧
      d4b1PointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₂ u.1) i false u.2)) ∈ ball (0 : Fin 4 → ℂ) ρ_f) :
    let Umu : Set P9Pt := k5Tube δ_mu R_mu
    let c : Bool × Bool := P.physicalChart i
    let f1 : ℂ × P9Pt → ℂ := fun u => generationHilbertFrameSign i *
      ∑ q : Index, hilbertCovec (L₁.metric u.1) (A₁.frame u.1) c (storedMoser (Y₁ u.1) i false u.2) q *
        hitCoordCLM c q (fun s => k5PD 0 (fun w => storedMoser (Y₁ u.1) i false w s) u.2)
    let f2 : ℂ × P9Pt → ℂ := fun u => generationHilbertFrameSign i *
      ∑ q : Index, hilbertCovec (L₂.metric u.1) (A₂.frame u.1) c (storedMoser (Y₂ u.1) i false u.2) q *
        hitCoordCLM c q (fun s => k5PD 0 (fun w => storedMoser (Y₂ u.1) i false w s) u.2)
    AnalyticOnNhd ℂ f1 (ball 0 rε_mu ×ˢ Umu) ∧
    AnalyticOnNhd ℂ f2 (ball 0 rε_mu ×ˢ Umu) ∧
    D4b1JetEq k5NormalIdx Umu N d_mult f1 f2 := by
  let Umu : Set P9Pt := k5Tube δ_mu R_mu
  have hUmuO : IsOpen Umu := d4b1_isOpen_k5Tube δ_mu R_mu
  let c : Bool × Bool := P.physicalChart i
  have ⟨hM_mu, hg_comp, hcd_m⟩ := d4b1_step4d_pull_gF hCalc hEng hId hdmN hDf P L₁ L₂ A₁ A₂ Y₁ Y₂
    hgjet hFjet hrε_mu hrε_m_le hrε_f_le hUmu_subm hMosF i hhb_on
  have hpd0_m : ∀ s : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => k5PD 0 (fun w => storedMoser (Y₁ u.1) i false w s) u.2) (ball 0 rε_mu ×ˢ Umu) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => k5PD 0 (fun w => storedMoser (Y₂ u.1) i false w s) u.2) (ball 0 rε_mu ×ˢ Umu) ∧
      D4b1JetEq k5NormalIdx Umu N d_mult
        (fun u => k5PD 0 (fun w => storedMoser (Y₁ u.1) i false w s) u.2)
        (fun u => k5PD 0 (fun w => storedMoser (Y₂ u.1) i false w s) u.2) := fun s =>
    ⟨d4b1_an_k5PD_joint hUmuO hrε_mu (hM_mu s).1 0, d4b1_an_k5PD_joint hUmuO hrε_mu (hM_mu s).2.1 0,
     d4b1_jet_mono hCalc hUmuO (by omega)
       ((hEng.2.1 5 k5NormalIdx Umu rε_mu N d_m _ _ hUmuO hrε_mu (hM_mu s).1 (hM_mu s).2.1 (hM_mu s).2.2).2 (by omega) 0)⟩
  have hcov : ∀ q : Index,
      AnalyticOnNhd ℂ (fun u => hilbertCovec (L₁.metric u.1) (A₁.frame u.1) c (storedMoser (Y₁ u.1) i false u.2) q) (ball 0 rε_mu ×ˢ Umu) ∧
      AnalyticOnNhd ℂ (fun u => hilbertCovec (L₂.metric u.1) (A₂.frame u.1) c (storedMoser (Y₂ u.1) i false u.2) q) (ball 0 rε_mu ×ˢ Umu) ∧
      D4b1JetEq k5NormalIdx Umu N d_mult
        (fun u => hilbertCovec (L₁.metric u.1) (A₁.frame u.1) c (storedMoser (Y₁ u.1) i false u.2) q)
        (fun u => hilbertCovec (L₂.metric u.1) (A₂.frame u.1) c (storedMoser (Y₂ u.1) i false u.2) q) := fun q =>
    d4b1_jet_idx_dot hEng hId hUmuO hrε_mu
      (fun p u => canonDir (A₁.frame u.1) c (storedMoser (Y₁ u.1) i false u.2) p)
      (fun p u => canonDir (A₂.frame u.1) c (storedMoser (Y₂ u.1) i false u.2) p)
      (fun p u => L₁.metric u.1 (hitBase c (storedMoser (Y₁ u.1) i false u.2)) p q)
      (fun p u => L₂.metric u.1 (hitBase c (storedMoser (Y₂ u.1) i false u.2)) p q)
      hcd_m (fun p => hg_comp p q)
  have hhit_v : ∀ q : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => hitCoordCLM c q (fun s => k5PD 0 (fun w => storedMoser (Y₁ u.1) i false w s) u.2)) (ball 0 rε_mu ×ˢ Umu) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => hitCoordCLM c q (fun s => k5PD 0 (fun w => storedMoser (Y₂ u.1) i false w s) u.2)) (ball 0 rε_mu ×ˢ Umu) ∧
      D4b1JetEq k5NormalIdx Umu N d_mult
        (fun u => hitCoordCLM c q (fun s => k5PD 0 (fun w => storedMoser (Y₁ u.1) i false w s) u.2))
        (fun u => hitCoordCLM c q (fun s => k5PD 0 (fun w => storedMoser (Y₂ u.1) i false w s) u.2)) := fun q => by
    unfold hitCoordCLM; split_ifs
    · exact ⟨analyticOnNhd_const, analyticOnNhd_const, fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hUmuO _⟩
    · exact hpd0_m 0
    · exact hpd0_m 1
    · exact hpd0_m 2
  have hdot := d4b1_jet_idx_dot hEng hId hUmuO hrε_mu
    (fun q u => hilbertCovec (L₁.metric u.1) (A₁.frame u.1) c (storedMoser (Y₁ u.1) i false u.2) q)
    (fun q u => hilbertCovec (L₂.metric u.1) (A₂.frame u.1) c (storedMoser (Y₂ u.1) i false u.2) q)
    (fun q u => hitCoordCLM c q (fun s => k5PD 0 (fun w => storedMoser (Y₁ u.1) i false w s) u.2))
    (fun q u => hitCoordCLM c q (fun s => k5PD 0 (fun w => storedMoser (Y₂ u.1) i false w s) u.2))
    hcov hhit_v
  have halg := (hEng.1 5 k5NormalIdx Umu rε_mu N d_mult hUmuO hrε_mu).1
  exact ⟨fun u hu => d4b1_an_mul analyticAt_const (hdot.1 u hu),
    fun u hu => d4b1_an_mul analyticAt_const (hdot.2.1 u hu),
    (halg (fun _ : ℂ × P9Pt => generationHilbertFrameSign i) (fun _ : ℂ × P9Pt => generationHilbertFrameSign i)
      _ _ analyticOnNhd_const analyticOnNhd_const hdot.1 hdot.2.1
      (fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hUmuO _) hdot.2.2).2.2⟩

private theorem d4b1_step4d_moser_mult
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {N d_mult d_m D_f : ℕ} (hdm1 : d_mult + 1 ≤ d_m) (hdmN : d_mult + N ≤ d_m) (hDf : d_mult + N ≤ D_f)
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (Λ : ℂ)
    (D₁ D₂ : GenerationDomains) (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
    (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hEvM₁ : ∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ ε)) D₁ (Y₁ ε))
    (hEvM₂ : ∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε))
    {rε_f ρ_f : ℝ} (hrε_f : 0 < rε_f) (hρ_f : 0 < ρ_f)
    (hgflat : ∀ y ∈ ball (0 : Fin 4 → ℂ) ρ_f, L₁.metric 0 (d4b1PointEquiv y) = FixedTangent.metric ∧ L₂.metric 0 (d4b1PointEquiv y) = FixedTangent.metric)
    (hFflat : ∀ y ∈ ball (0 : Fin 4 → ℂ) ρ_f, A₁.frame 0 (d4b1PointEquiv y) = 1 ∧ A₂.frame 0 (d4b1PointEquiv y) = 1)
    (hgjet : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => L₁.metric u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => L₂.metric u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ_f) N D_f
        (fun u => L₁.metric u.1 (d4b1PointEquiv u.2) a b) (fun u => L₂.metric u.1 (d4b1PointEquiv u.2) a b))
    (hFjet : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => A₁.frame u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => A₂.frame u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      D4b1JetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ_f) N D_f
        (fun u => A₁.frame u.1 (d4b1PointEquiv u.2) a b) (fun u => A₂.frame u.1 (d4b1PointEquiv u.2) a b))
    {rε_m δ_m R_m : ℝ} (hrε_m : 0 < rε_m) (hδ_m : 0 < δ_m) (h1R_m : 1 < R_m)
    (hTubeD : ∀ i, k5Tube δ_m R_m ⊆ D₁.chart i ∩ D₂.chart i)
    (hMosF : ∀ (i : K5Chart) (q : Fin 5),
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      (∀ z ∈ k5Tube δ_m R_m,
        storedMoser (Y₁ 0) i false z q = generationFlatToPhysical z q ∧
        storedMoser (Y₂ 0) i false z q = generationFlatToPhysical z q) ∧
      D4b1JetEq k5NormalIdx (k5Tube δ_m R_m) N d_m
        (fun u => storedMoser (Y₁ u.1) i false u.2 q)
        (fun u => storedMoser (Y₂ u.1) i false u.2 q)) :
    ∃ rε_mu δ_mu R_mu : ℝ, 0 < rε_mu ∧ 0 < δ_mu ∧ 1 < R_mu ∧ rε_mu ≤ rε_m ∧ δ_mu ≤ δ_m ∧ R_mu ≤ R_m ∧
      ∀ (i : K5Chart) (inv : Bool),
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.moserMultiplier i inv) u.2) (ball 0 rε_mu ×ˢ k5Tube δ_mu R_mu) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.moserMultiplier i inv) u.2) (ball 0 rε_mu ×ˢ k5Tube δ_mu R_mu) ∧
        D4b1JetEq k5NormalIdx (k5Tube δ_mu R_mu) N d_mult
          (fun u => Y₁ u.1 (.moserMultiplier i inv) u.2)
          (fun u => Y₂ u.1 (.moserMultiplier i inv) u.2) := by
  obtain ⟨rε_e, hrε_e, hEvMb⟩ := Metric.eventually_nhds_iff_ball.mp (hEvM₁.and hEvM₂)
  obtain ⟨_, _, _, _, hToP, _, δ_P, R_P, hδ_P, hR_P, hPCharts⟩ := hP
  have hloc : ∀ z : P9Pt, CompactModelSky z → ∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
      ∀ i : K5Chart,
        d4b1PointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₁ q.1) i false q.2)) ∈ ball (0 : Fin 4 → ℂ) ρ_f ∧
        d4b1PointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₂ q.1) i false q.2)) ∈ ball (0 : Fin 4 → ℂ) ρ_f := by
    intro z hz
    have hzM : z ∈ k5Tube δ_m R_m := ⟨by simpa [hz.1.1] using hδ_m, by simpa [hz.1.2.1] using hδ_m, by simpa [hz.1.2.2] using hδ_m,
      lt_of_le_of_lt hz.2.1 h1R_m, lt_of_le_of_lt hz.2.2 h1R_m⟩
    refine Filter.eventually_all.mpr fun i => ?_
    have hhb_cont : Continuous (fun w : P9Pt => d4b1PointEquiv.symm (hitBase (P.physicalChart i) w)) :=
      d4b1PointEquiv.symm.continuous.comp (continuous_pi fun idx => by
        unfold hitBase; split_ifs
        · exact continuous_const
        · exact continuous_apply 0
        · exact continuous_apply 1
        · exact continuous_apply 2)
    have hM1c : ContinuousAt (fun q : ℂ × P9Pt => storedMoser (Y₁ q.1) i false q.2) (0, z) :=
      (d4b1_an_pi fun s => (hMosF i s).1 (0, z) ⟨Metric.mem_ball_self hrε_m, hzM⟩).continuousAt
    have hM2c : ContinuousAt (fun q : ℂ × P9Pt => storedMoser (Y₂ q.1) i false q.2) (0, z) :=
      (d4b1_an_pi fun s => (hMosF i s).2.1 (0, z) ⟨Metric.mem_ball_self hrε_m, hzM⟩).continuousAt
    have hval1 : d4b1PointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₁ 0) i false z)) = 0 := by
      have hm : storedMoser (Y₁ 0) i false z = generationFlatToPhysical z := funext fun q => ((hMosF i q).2.2.1 z hzM).1
      rw [hm, d4b1_flat_to_phys_sky_hitBase _ z hz.1, map_zero]
    have hval2 : d4b1PointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₂ 0) i false z)) = 0 := by
      have hm : storedMoser (Y₂ 0) i false z = generationFlatToPhysical z := funext fun q => ((hMosF i q).2.2.1 z hzM).2
      rw [hm, d4b1_flat_to_phys_sky_hitBase _ z hz.1, map_zero]
    have hM1b : ContinuousAt (fun q : ℂ × P9Pt => d4b1PointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₁ q.1) i false q.2))) (0, z) :=
      hhb_cont.continuousAt.comp hM1c
    have hM2b : ContinuousAt (fun q : ℂ × P9Pt => d4b1PointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₂ q.1) i false q.2))) (0, z) :=
      hhb_cont.continuousAt.comp hM2c
    exact Filter.Eventually.and (hM1b.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hval1]; exact Metric.mem_ball_self hρ_f)))
      (hM2b.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hval2]; exact Metric.mem_ball_self hρ_f)))
  obtain ⟨rε₀, δ₀, R₀, hrε₀, hδ₀, h1R₀, hhb_box⟩ := d4b1_compact_sky_ball_cover hloc
  let rε_mu := min rε₀ (min rε_m (min rε_f rε_e))
  let δ_mu := min δ₀ (min δ_m δ_P)
  let R_mu := min R₀ (min R_m R_P)
  have hrε_mu : 0 < rε_mu := lt_min hrε₀ (lt_min hrε_m (lt_min hrε_f hrε_e))
  have hδ_mu : 0 < δ_mu := lt_min hδ₀ (lt_min hδ_m hδ_P)
  have h1R_mu : 1 < R_mu := lt_min h1R₀ (lt_min h1R_m hR_P)
  let Umu : Set P9Pt := k5Tube δ_mu R_mu
  have hUmuO : IsOpen Umu := d4b1_isOpen_k5Tube δ_mu R_mu
  have hUmu_subm : Umu ⊆ k5Tube δ_m R_m := fun z hz =>
    ⟨lt_of_lt_of_le hz.1 (le_trans (min_le_right _ _) (min_le_left _ _)),
     lt_of_lt_of_le hz.2.1 (le_trans (min_le_right _ _) (min_le_left _ _)),
     lt_of_lt_of_le hz.2.2.1 (le_trans (min_le_right _ _) (min_le_left _ _)),
     lt_of_lt_of_le hz.2.2.2.1 (le_trans (min_le_right _ _) (min_le_left _ _)),
     lt_of_lt_of_le hz.2.2.2.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  have hUmu_subP : Umu ⊆ k5Tube δ_P R_P := fun z hz =>
    ⟨lt_of_lt_of_le hz.1 (le_trans (min_le_right _ _) (min_le_right _ _)),
     lt_of_lt_of_le hz.2.1 (le_trans (min_le_right _ _) (min_le_right _ _)),
     lt_of_lt_of_le hz.2.2.1 (le_trans (min_le_right _ _) (min_le_right _ _)),
     lt_of_lt_of_le hz.2.2.2.1 (le_trans (min_le_right _ _) (min_le_right _ _)),
     lt_of_lt_of_le hz.2.2.2.2 (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  have hUmu_sub0 : ∀ q ∈ ball (0 : ℂ) rε_mu ×ˢ Umu, q ∈ ball (0 : ℂ) rε₀ ×ˢ k5Tube δ₀ R₀ := fun q hq =>
    ⟨Metric.ball_subset_ball (min_le_left _ _) hq.1,
     lt_of_lt_of_le hq.2.1 (min_le_left _ _), lt_of_lt_of_le hq.2.2.1 (min_le_left _ _),
     lt_of_lt_of_le hq.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hq.2.2.2.2.1 (min_le_left _ _),
     lt_of_lt_of_le hq.2.2.2.2.2 (min_le_left _ _)⟩
  have hrε_m_le : rε_mu ≤ rε_m := le_trans (min_le_right _ _) (min_le_left _ _)
  have hrε_f_le : rε_mu ≤ rε_f := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hrε_e_le : rε_mu ≤ rε_e := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨rε_mu, δ_mu, R_mu, hrε_mu, hδ_mu, h1R_mu, hrε_m_le, le_trans (min_le_right _ _) (min_le_left _ _), le_trans (min_le_right _ _) (min_le_left _ _), fun i => ?_⟩
  let c : Bool × Bool := P.physicalChart i
  let φ₁ : ℂ × P9Pt → (Fin 4 → ℂ) := fun u => d4b1PointEquiv.symm (hitBase c (storedMoser (Y₁ u.1) i false u.2))
  let φ₂ : ℂ × P9Pt → (Fin 4 → ℂ) := fun u => d4b1PointEquiv.symm (hitBase c (storedMoser (Y₂ u.1) i false u.2))
  have hM_mu : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 rε_mu ×ˢ Umu) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 rε_mu ×ˢ Umu) := fun q =>
    ⟨fun u hu => (hMosF i q).1 u ⟨Metric.ball_subset_ball hrε_m_le hu.1, hUmu_subm hu.2⟩,
     fun u hu => (hMosF i q).2.1 u ⟨Metric.ball_subset_ball hrε_m_le hu.1, hUmu_subm hu.2⟩⟩
  let f1 : ℂ × P9Pt → ℂ := fun u => generationHilbertFrameSign i *
    ∑ q : Index, hilbertCovec (L₁.metric u.1) (A₁.frame u.1) c (storedMoser (Y₁ u.1) i false u.2) q *
      hitCoordCLM c q (fun s => k5PD 0 (fun w => storedMoser (Y₁ u.1) i false w s) u.2)
  let f2 : ℂ × P9Pt → ℂ := fun u => generationHilbertFrameSign i *
    ∑ q : Index, hilbertCovec (L₂.metric u.1) (A₂.frame u.1) c (storedMoser (Y₂ u.1) i false u.2) q *
      hitCoordCLM c q (fun s => k5PD 0 (fun w => storedMoser (Y₂ u.1) i false w s) u.2)
  have ⟨hf_an1, hf_an2, hf_jet⟩ := d4b1_step4d_f_jet hCalc hEng hId hdm1 hdmN hDf P L₁ L₂ A₁ A₂ Y₁ Y₂
    hρ_f hgjet hFjet hrε_mu hrε_m_le hrε_f_le hUmu_subm hMosF i (fun u hu => hhb_box u (hUmu_sub0 u hu) i)
  have hread : ∀ u ∈ ball (0 : ℂ) rε_mu ×ˢ Umu,
      Y₁ u.1 (.moserMultiplier i false) u.2 = f1 u ∧ Y₂ u.1 (.moserMultiplier i false) u.2 = f2 u ∧
      Y₁ u.1 (.moserMultiplier i false) u.2 * Y₁ u.1 (.moserMultiplier i true) u.2 = 1 ∧
      Y₂ u.1 (.moserMultiplier i false) u.2 * Y₂ u.1 (.moserMultiplier i true) u.2 = 1 := by
    intro u hu
    have hEv := hEvMb u.1 (Metric.ball_subset_ball hrε_e_le hu.1)
    have hD := hTubeD i (hUmu_subm hu.2)
    rcases hEv.1 with ⟨fl1, fi1, hM1⟩; rcases hEv.2 with ⟨fl2, fi2, hM2⟩
    have hm1 := hM1 i u.2 hD.1; have hm2 := hM2 i u.2 hD.2
    have hfd1 : fderiv ℂ (storedMoser (Y₁ u.1) i false) u.2 (Pi.single 0 1) =
        fun s => k5PD 0 (fun w => storedMoser (Y₁ u.1) i false w s) u.2 := by
      ext s
      have hd : DifferentiableAt ℂ (storedMoser (Y₁ u.1) i false) u.2 :=
        (d4b1_an_pi fun r => d4b1_an_slice_snd ((hM_mu r).1 u hu)).differentiableAt
      have hc := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) s).hasFDerivAt (x := storedMoser (Y₁ u.1) i false u.2)).comp u.2 hd.hasFDerivAt
      exact (congrArg (fun L => L (Pi.single 0 1)) hc.fderiv).symm
    have hfd2 : fderiv ℂ (storedMoser (Y₂ u.1) i false) u.2 (Pi.single 0 1) =
        fun s => k5PD 0 (fun w => storedMoser (Y₂ u.1) i false w s) u.2 := by
      ext s
      have hd : DifferentiableAt ℂ (storedMoser (Y₂ u.1) i false) u.2 :=
        (d4b1_an_pi fun r => d4b1_an_slice_snd ((hM_mu r).2 u hu)).differentiableAt
      have hc := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) s).hasFDerivAt (x := storedMoser (Y₂ u.1) i false u.2)).comp u.2 hd.hasFDerivAt
      exact (congrArg (fun L => L (Pi.single 0 1)) hc.fderiv).symm
    have h1 := hm1.2.2.2.1 (Pi.single 0 1); have h2 := hm2.2.2.2.1 (Pi.single 0 1)
    have hk1 : k5AlphaCLM u.2 (Pi.single 0 1) = 1 := by simp [k5AlphaCLM]
    rw [hk1, mul_one, hfd1] at h1; rw [hk1, mul_one, hfd2] at h2
    refine ⟨?_, ?_, hm1.2.2.2.2.1, hm2.2.2.2.2.1⟩
    · rw [← h1]; simp [f1, generationRayForms, generationPhysicalRay, generationRayTupleWithFrame, hilbertForm, c]
    · rw [← h2]; simp [f2, generationRayForms, generationPhysicalRay, generationRayTupleWithFrame, hilbertForm, c]
  have hf0_one : ∀ z ∈ Umu, f1 (0, z) = 1 ∧ f2 (0, z) = 1 := by
    intro z hz
    have hPeq := ((hPCharts i).2 z (hUmu_subP hz)).2.2
    have hm1_eq : storedMoser (Y₁ 0) i false =ᶠ[𝓝 z] generationFlatToPhysical :=
      Filter.Eventually.mono (hUmuO.mem_nhds hz) fun w hw => funext fun q => ((hMosF i q).2.2.1 w (hUmu_subm hw)).1
    have hm2_eq : storedMoser (Y₂ 0) i false =ᶠ[𝓝 z] generationFlatToPhysical :=
      Filter.Eventually.mono (hUmuO.mem_nhds hz) fun w hw => funext fun q => ((hMosF i q).2.2.1 w (hUmu_subm hw)).2
    have hfl := hgflat (φ₁ (0, z)) (hhb_box (0, z) (hUmu_sub0 (0, z) ⟨Metric.mem_ball_self hrε_mu, hz⟩) i).1
    have hFfl := hFflat (φ₁ (0, z)) (hhb_box (0, z) (hUmu_sub0 (0, z) ⟨Metric.mem_ball_self hrε_mu, hz⟩) i).1
    have hfl2 := hgflat (φ₂ (0, z)) (hhb_box (0, z) (hUmu_sub0 (0, z) ⟨Metric.mem_ball_self hrε_mu, hz⟩) i).2
    have hFfl2 := hFflat (φ₂ (0, z)) (hhb_box (0, z) (hUmu_sub0 (0, z) ⟨Metric.mem_ball_self hrε_mu, hz⟩) i).2
    simp only [φ₁, φ₂, LinearIsometryEquiv.apply_symm_apply] at hfl hFfl hfl2 hFfl2
    have hstep : ∀ (Y : StoredRayTuple ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ),
        storedMoser Y i false =ᶠ[𝓝 z] generationFlatToPhysical →
        g (hitBase c (storedMoser Y i false z)) = FixedTangent.metric →
        F (hitBase c (storedMoser Y i false z)) = 1 →
        generationHilbertFrameSign i * ∑ q : Index, hilbertCovec g F c (storedMoser Y i false z) q *
          hitCoordCLM c q (fun s => k5PD 0 (fun w => storedMoser Y i false w s) z) = 1 := by
      intro Y g F hme hg0 hF0
      have hfd : (fun s => k5PD 0 (fun w => storedMoser Y i false w s) z) = fderiv ℂ generationFlatToPhysical z (Pi.single 0 1) := by
        ext s
        have hEqs : (fun w => storedMoser Y i false w s) =ᶠ[𝓝 z] (fun w => generationFlatToPhysical w s) :=
          hme.mono fun w hw => congrFun hw s
        unfold k5PD; rw [Filter.EventuallyEq.fderiv_eq hEqs]
        have hd : DifferentiableAt ℂ generationFlatToPhysical z := by
          have : AnalyticAt ℂ generationFlatToPhysical z := d4b1_an_pi fun r => by
            fin_cases r <;> dsimp only
            · show AnalyticAt ℂ (fun x : P9Pt => -x 3) z; exact d4b1_an_neg (d4b1_an_proj 3 z)
            · show AnalyticAt ℂ (fun x : P9Pt => x 1) z; exact d4b1_an_proj 1 z
            · show AnalyticAt ℂ (fun x : P9Pt => x 0 + x 4 * x 3) z; exact d4b1_an_add (d4b1_an_proj 0 z) (d4b1_an_mul (d4b1_an_proj 4 z) (d4b1_an_proj 3 z))
            · show AnalyticAt ℂ (fun x : P9Pt => -x 2) z; exact d4b1_an_neg (d4b1_an_proj 2 z)
            · show AnalyticAt ℂ (fun x : P9Pt => -x 4) z; exact d4b1_an_neg (d4b1_an_proj 4 z)
          exact this.differentiableAt
        have hc := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) s).hasFDerivAt (x := generationFlatToPhysical z)).comp z hd.hasFDerivAt
        exact congrArg (fun L => L (Pi.single 0 1)) hc.fderiv
      rw [hfd]
      have hmz := hme.eq_of_nhds
      have hcomp := congrArg (fun L => L (Pi.single 0 1)) hPeq
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hToP, hilbertForm,
        FunLike.coe_sum, Finset.sum_apply, k5AlphaCLM] at hcomp
      have hcov_eq : ∀ q, hilbertCovec g F c (storedMoser Y i false z) q =
          hilbertCovec (fun _ => FixedTangent.metric) (fun _ => 1) c (generationFlatToPhysical z) q := fun q => by
        simp only [hilbertCovec, canonDir]; rw [hg0, hF0, hmz]
      simp only [hcov_eq]; simpa [c] using hcomp
    exact ⟨hstep (Y₁ 0) (L₁.metric 0) (A₁.frame 0) hm1_eq hfl.1 hFfl.1,
      hstep (Y₂ 0) (L₂.metric 0) (A₂.frame 0) hm2_eq hfl2.2 hFfl2.2⟩
  intro inv; cases inv
  · exact ⟨fun u hu => (hf_an1 u hu).congr (Filter.Eventually.mono ((isOpen_ball.prod hUmuO).mem_nhds hu) fun v hv => (hread v hv).1.symm),
      fun u hu => (hf_an2 u hu).congr (Filter.Eventually.mono ((isOpen_ball.prod hUmuO).mem_nhds hu) fun v hv => (hread v hv).2.1.symm),
      fun l hl => (hId 5 k5NormalIdx Umu hUmuO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hf_jet l hl) fun z hz =>
        d4b1_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_mu)) fun ε hε => by
          dsimp only; rw [(hread (ε, z) ⟨hε, hz⟩).1, (hread (ε, z) ⟨hε, hz⟩).2.1]) l⟩
  · have hinv_j := (hEng.1 5 k5NormalIdx Umu rε_mu N d_mult hUmuO hrε_mu).2.1 f1 f2 hf_an1 hf_an2
      (fun z hz => ⟨by rw [(hf0_one z hz).1]; exact one_ne_zero, by rw [(hf0_one z hz).1, (hf0_one z hz).2]⟩) hf_jet
    have hEq1 : ∀ u ∈ ball (0 : ℂ) rε_mu ×ˢ Umu, Y₁ u.1 (.moserMultiplier i true) u.2 = (f1 u)⁻¹ := fun u hu => by
      have h := hread u hu; rw [h.1] at h; exact eq_inv_of_mul_eq_one_right h.2.2.1
    have hEq2 : ∀ u ∈ ball (0 : ℂ) rε_mu ×ˢ Umu, Y₂ u.1 (.moserMultiplier i true) u.2 = (f2 u)⁻¹ := fun u hu => by
      have h := hread u hu; rw [h.2.1] at h; exact eq_inv_of_mul_eq_one_right h.2.2.2
    have hne1 : ∀ u ∈ ball (0 : ℂ) rε_mu ×ˢ Umu, f1 u ≠ 0 := fun u hu => by
      have h := hread u hu; rw [h.1] at h; exact left_ne_zero_of_mul_eq_one h.2.2.1
    have hne2 : ∀ u ∈ ball (0 : ℂ) rε_mu ×ˢ Umu, f2 u ≠ 0 := fun u hu => by
      have h := hread u hu; rw [h.2.1] at h; exact left_ne_zero_of_mul_eq_one h.2.2.2
    exact ⟨fun u hu => (d4b1_an_inv (hf_an1 u hu) (hne1 u hu)).congr (Filter.Eventually.mono ((isOpen_ball.prod hUmuO).mem_nhds hu) fun v hv => (hEq1 v hv).symm),
      fun u hu => (d4b1_an_inv (hf_an2 u hu) (hne2 u hu)).congr (Filter.Eventually.mono ((isOpen_ball.prod hUmuO).mem_nhds hu) fun v hv => (hEq2 v hv).symm),
      fun l hl => (hId 5 k5NormalIdx Umu hUmuO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hinv_j l hl) fun z hz =>
        d4b1_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_mu)) fun ε hε => by
          dsimp only; rw [hEq1 (ε, z) ⟨hε, hz⟩, hEq2 (ε, z) ⟨hε, hz⟩]) l⟩

/-! ## Section 5: Pulled-Back Inverse Moser `Jt` and Pointwise `.moser i true` on `StoredSkyCore` -/

private theorem d4b1_step5_moser_inv
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hBufTgt : T_6_3_actual_moser_buffered_target_germ)
    {N d_inv d_m : ℕ} (hdm : d_inv + N * (N + 1) ≤ d_m)
    (P : GenerationPresentation) (Λ : ℂ)
    (D₁ D₂ : GenerationDomains) (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
    (norm₁ norm₂ : ℂ → RayTuple K5Chart) (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hDom₁ : HasCommonSkyBuffer D₁) (hDom₂ : HasCommonSkyBuffer D₂)
    (hCen₁ : IsActualCentralStorage D₁ (Y₁ 0) (norm₁ 0))
    (hCen₂ : IsActualCentralStorage D₂ (Y₂ 0) (norm₂ 0))
    (hAn₁ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₁ (fun _ => Y₁) s)
    (hAn₂ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₂ (fun _ => Y₂) s)
    (hEvM₁ : ∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ ε)) D₁ (Y₁ ε) ∧ IsStoredRayGeometry D₁ (Y₁ ε) (norm₁ ε))
    (hEvM₂ : ∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧ IsStoredRayGeometry D₂ (Y₂ ε) (norm₂ ε))
    {rε_m δ_m R_m : ℝ} (hrε_m : 0 < rε_m) (hδ_m : 0 < δ_m) (h1R_m : 1 < R_m)
    (hMosF : ∀ (i : K5Chart) (q : Fin 5),
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      (∀ z ∈ k5Tube δ_m R_m,
        storedMoser (Y₁ 0) i false z q = generationFlatToPhysical z q ∧
        storedMoser (Y₂ 0) i false z q = generationFlatToPhysical z q) ∧
      D4b1JetEq k5NormalIdx (k5Tube δ_m R_m) N d_m
        (fun u => storedMoser (Y₁ u.1) i false u.2 q)
        (fun u => storedMoser (Y₂ u.1) i false u.2 q)) :
    ∃ rε_inv δ_inv R_inv : ℝ, 0 < rε_inv ∧ 0 < δ_inv ∧ 1 < R_inv ∧ rε_inv ≤ rε_m ∧ δ_inv ≤ δ_m ∧ R_inv ≤ R_m ∧
      (∀ (i : K5Chart) (q : Fin 5),
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i true (generationFlatToPhysical u.2) q)
          (ball 0 rε_inv ×ˢ k5Tube δ_inv R_inv) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i true (generationFlatToPhysical u.2) q)
          (ball 0 rε_inv ×ˢ k5Tube δ_inv R_inv) ∧
        (∀ z ∈ k5Tube δ_inv R_inv,
          storedMoser (Y₁ 0) i true (generationFlatToPhysical z) q = z q ∧
          storedMoser (Y₂ 0) i true (generationFlatToPhysical z) q = z q) ∧
        D4b1JetEq k5NormalIdx (k5Tube δ_inv R_inv) N d_inv
          (fun u => storedMoser (Y₁ u.1) i true (generationFlatToPhysical u.2) q)
          (fun u => storedMoser (Y₂ u.1) i true (generationFlatToPhysical u.2) q)) ∧
      (∀ i (q : Fin 5) (l : ℕ), l ≤ N → ∀ w : P9Pt, w ∈ StoredSkyCore (.moser i true q) →
        AnalyticAt ℂ (fun x : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.moser i true q) x)) l) w ∧
        AnalyticAt ℂ (fun x : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.moser i true q) x)) l) w ∧
        ∀ m ≤ d_inv,
          iteratedFDeriv ℂ m (fun x : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.moser i true q) x)) l) w =
            iteratedFDeriv ℂ m (fun x : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.moser i true q) x)) l) w) := by
  let Um : Set P9Pt := k5Tube δ_m R_m
  have hUmO : IsOpen Um := d4b1_isOpen_k5Tube δ_m R_m
  let Mt₁ : K5Chart → ℂ × P9Pt → P9Pt := fun i u => generationFlatFromPhysical (storedMoser (Y₁ u.1) i false u.2)
  let Mt₂ : K5Chart → ℂ × P9Pt → P9Pt := fun i u => generationFlatFromPhysical (storedMoser (Y₂ u.1) i false u.2)
  let Jt₁ : K5Chart → ℂ × P9Pt → P9Pt := fun i u => storedMoser (Y₁ u.1) i true (generationFlatToPhysical u.2)
  let Jt₂ : K5Chart → ℂ × P9Pt → P9Pt := fun i u => storedMoser (Y₂ u.1) i true (generationFlatToPhysical u.2)
  have hMt_props : ∀ i (q : Fin 5),
      AnalyticOnNhd ℂ (fun u => Mt₁ i u q) (ball 0 rε_m ×ˢ Um) ∧
      AnalyticOnNhd ℂ (fun u => Mt₂ i u q) (ball 0 rε_m ×ˢ Um) ∧
      (∀ z ∈ Um, Mt₁ i (0, z) q = z q ∧ Mt₂ i (0, z) q = z q) ∧
      D4b1JetEq k5NormalIdx Um N d_m (fun u => Mt₁ i u q) (fun u => Mt₂ i u q) := by
    intro i q
    have halg := (hEng.1 5 k5NormalIdx Um rε_m N d_m hUmO hrε_m).1
    have h0eq : ∀ z ∈ Um, Mt₁ i (0, z) q = z q ∧ Mt₂ i (0, z) q = z q := fun z hz => by
      have h1 : storedMoser (Y₁ 0) i false z = generationFlatToPhysical z := funext fun s => ((hMosF i s).2.2.1 z hz).1
      have h2 : storedMoser (Y₂ 0) i false z = generationFlatToPhysical z := funext fun s => ((hMosF i s).2.2.1 z hz).2
      dsimp only [Mt₁, Mt₂]; rw [h1, h2, (d4b1_flat_to_from_phys z).1]; exact ⟨rfl, rfl⟩
    fin_cases q
    · have hm := (halg _ _ _ _ (hMosF i 4).1 (hMosF i 4).2.1 (hMosF i 0).1 (hMosF i 0).2.1 (hMosF i 4).2.2.2 (hMosF i 0).2.2.2).2.2
      have hs := (halg _ _ _ _ (hMosF i 2).1 (hMosF i 2).2.1
        (fun u hu => d4b1_an_mul ((hMosF i 4).1 u hu) ((hMosF i 0).1 u hu))
        (fun u hu => d4b1_an_mul ((hMosF i 4).2.1 u hu) ((hMosF i 0).2.1 u hu)) (hMosF i 2).2.2.2 hm).2.1
      exact ⟨fun u hu => d4b1_an_sub ((hMosF i 2).1 u hu) (d4b1_an_mul ((hMosF i 4).1 u hu) ((hMosF i 0).1 u hu)),
        fun u hu => d4b1_an_sub ((hMosF i 2).2.1 u hu) (d4b1_an_mul ((hMosF i 4).2.1 u hu) ((hMosF i 0).2.1 u hu)), h0eq, hs⟩
    · exact ⟨(hMosF i 1).1, (hMosF i 1).2.1, h0eq, (hMosF i 1).2.2.2⟩
    · have hn := (halg (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) _ _ analyticOnNhd_const analyticOnNhd_const (hMosF i 3).1 (hMosF i 3).2.1
        (fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hUmO _) (hMosF i 3).2.2.2).2.1
      exact ⟨fun u hu => d4b1_an_neg ((hMosF i 3).1 u hu), fun u hu => d4b1_an_neg ((hMosF i 3).2.1 u hu), h0eq,
        fun l hl => (hId 5 k5NormalIdx Um hUmO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hn l hl) fun z _ => by
          dsimp only; congr 1; funext ε; simp [Mt₁, Mt₂, generationFlatFromPhysical]⟩
    · have hn := (halg (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) _ _ analyticOnNhd_const analyticOnNhd_const (hMosF i 0).1 (hMosF i 0).2.1
        (fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hUmO _) (hMosF i 0).2.2.2).2.1
      exact ⟨fun u hu => d4b1_an_neg ((hMosF i 0).1 u hu), fun u hu => d4b1_an_neg ((hMosF i 0).2.1 u hu), h0eq,
        fun l hl => (hId 5 k5NormalIdx Um hUmO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hn l hl) fun z _ => by
          dsimp only; congr 1; funext ε; simp [Mt₁, Mt₂, generationFlatFromPhysical]⟩
    · have hn := (halg (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) _ _ analyticOnNhd_const analyticOnNhd_const (hMosF i 4).1 (hMosF i 4).2.1
        (fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hUmO _) (hMosF i 4).2.2.2).2.1
      exact ⟨fun u hu => d4b1_an_neg ((hMosF i 4).1 u hu), fun u hu => d4b1_an_neg ((hMosF i 4).2.1 u hu), h0eq,
        fun l hl => (hId 5 k5NormalIdx Um hUmO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hn l hl) fun z _ => by
          dsimp only; congr 1; funext ε; simp [Mt₁, Mt₂, generationFlatFromPhysical]⟩
  have hft_an : ∀ z : P9Pt, AnalyticAt ℂ generationFlatToPhysical z := fun z => d4b1_an_pi fun s => by
    fin_cases s
    · exact d4b1_an_neg (d4b1_an_proj 3 z)
    · exact d4b1_an_proj 1 z
    · exact d4b1_an_add (d4b1_an_proj 0 z) (d4b1_an_mul (d4b1_an_proj 4 z) (d4b1_an_proj 3 z))
    · exact d4b1_an_neg (d4b1_an_proj 2 z)
    · exact d4b1_an_neg (d4b1_an_proj 4 z)
  have hloc : ∀ z₀ : P9Pt, CompactModelSky z₀ → ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      ∀ i : K5Chart,
        (∀ q : Fin 5, AnalyticAt ℂ (fun v => Jt₁ i v q) u ∧ AnalyticAt ℂ (fun v => Jt₂ i v q) u) ∧
        Jt₁ i u ∈ Um ∧ Jt₂ i u ∈ Um ∧ Mt₁ i (u.1, Jt₁ i u) = u.2 ∧ Mt₂ i (u.1, Jt₂ i u) = u.2 := by
    intro z₀ hz₀
    have hz₀m : z₀ ∈ Um := ⟨by simpa [hz₀.1.1] using hδ_m, by simpa [hz₀.1.2.1] using hδ_m, by simpa [hz₀.1.2.2] using hδ_m,
      lt_of_le_of_lt hz₀.2.1 h1R_m, lt_of_le_of_lt hz₀.2.2 h1R_m⟩
    refine Filter.eventually_all.mpr fun i => ?_
    have hb1 := hBufTgt Set.univ (0 : GenerationParam 0) trivial 0 le_rfl P D₁ (fun _ => Y₁)
      (generationPhysicalRay P Λ L₁ A₁) norm₁ hDom₁ hAn₁ hCen₁ (hEvM₁.self_of_nhds).2 (hEvM₁.mono fun _ h => h.1) i z₀ hz₀
    have hb2 := hBufTgt Set.univ (0 : GenerationParam 0) trivial 0 le_rfl P D₂ (fun _ => Y₂)
      (generationPhysicalRay P Λ L₂ A₂) norm₂ hDom₂ hAn₂ hCen₂ (hEvM₂.self_of_nhds).2 (hEvM₂.mono fun _ h => h.1) i z₀ hz₀
    have hpull_map : ContinuousAt (fun u : ℂ × P9Pt => (u.1, generationFlatToPhysical u.2)) (0, z₀) :=
      continuousAt_fst.prodMk (d4b1_an_comp_of analyticAt_snd (hft_an z₀)).continuousAt
    have h1 := hpull_map.eventually hb1
    have h2 := hpull_map.eventually hb2
    have hft_map : AnalyticAt ℂ (fun v : ℂ × P9Pt => (v.1, generationFlatToPhysical v.2)) (0, z₀) :=
      analyticAt_fst.prod (d4b1_an_comp_of analyticAt_snd (hft_an z₀))
    have hJ1_an0 : ∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => Jt₁ i v q) (0, z₀) := fun q => by
      have hcore : generationFlatToPhysical z₀ ∈ D₁.parent (.moser i true q) :=
        (hDom₁.2.2.2.2.2.2.2.2.choose_spec.2 (.moser i true q)).2.2.1 (hb1.self_of_nhds.1 q)
      exact d4b1_an_comp_of hft_map (d4b1_an_moser hAn₁ i true q hcore)
    have hJ2_an0 : ∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => Jt₂ i v q) (0, z₀) := fun q => by
      have hcore : generationFlatToPhysical z₀ ∈ D₂.parent (.moser i true q) :=
        (hDom₂.2.2.2.2.2.2.2.2.choose_spec.2 (.moser i true q)).2.2.1 (hb2.self_of_nhds.1 q)
      exact d4b1_an_comp_of hft_map (d4b1_an_moser hAn₂ i true q hcore)
    have hJ1_0 : Jt₁ i (0, z₀) = z₀ := by
      have hm : storedMoser (Y₁ 0) i false z₀ = generationFlatToPhysical z₀ := funext fun q => ((hMosF i q).2.2.1 z₀ hz₀m).1
      rcases (hEvM₁.self_of_nhds).1 with ⟨_, _, hpm⟩
      have hD1 : z₀ ∈ D₁.chart i := by
        obtain ⟨δ1, hδ1, ht1⟩ := hDom₁.2.2.2.2.1
        exact ht1 i ⟨by simpa [hz₀.1.1] using hδ1, by simpa [hz₀.1.2.1] using hδ1, by simpa [hz₀.1.2.2] using hδ1,
          lt_of_le_of_lt hz₀.2.1 hDom₁.2.1, lt_of_le_of_lt hz₀.2.2 hDom₁.2.1⟩
      dsimp only [Jt₁]; rw [← hm]; exact (hpm i z₀ hD1).2.2.1
    have hJ2_0 : Jt₂ i (0, z₀) = z₀ := by
      have hm : storedMoser (Y₂ 0) i false z₀ = generationFlatToPhysical z₀ := funext fun q => ((hMosF i q).2.2.1 z₀ hz₀m).2
      rcases (hEvM₂.self_of_nhds).1 with ⟨_, _, hpm⟩
      have hD2 : z₀ ∈ D₂.chart i := by
        obtain ⟨δ2, hδ2, ht2⟩ := hDom₂.2.2.2.2.1
        exact ht2 i ⟨by simpa [hz₀.1.1] using hδ2, by simpa [hz₀.1.2.1] using hδ2, by simpa [hz₀.1.2.2] using hδ2,
          lt_of_le_of_lt hz₀.2.1 hDom₂.2.1, lt_of_le_of_lt hz₀.2.2 hDom₂.2.1⟩
      dsimp only [Jt₂]; rw [← hm]; exact (hpm i z₀ hD2).2.2.1
    have hJ1_mem : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), Jt₁ i u ∈ Um :=
      (d4b1_an_pi hJ1_an0).continuousAt.preimage_mem_nhds (hUmO.mem_nhds (by rw [hJ1_0]; exact hz₀m))
    have hJ2_mem : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), Jt₂ i u ∈ Um :=
      (d4b1_an_pi hJ2_an0).continuousAt.preimage_mem_nhds (hUmO.mem_nhds (by rw [hJ2_0]; exact hz₀m))
    have hAn_ev : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ∀ q : Fin 5, AnalyticAt ℂ (fun v => Jt₁ i v q) u ∧ AnalyticAt ℂ (fun v => Jt₂ i v q) u :=
      Filter.eventually_all.mpr fun q => (hJ1_an0 q).eventually_analyticAt.and (hJ2_an0 q).eventually_analyticAt
    filter_upwards [hAn_ev, hJ1_mem, hJ2_mem, h1, h2] with u ha hm1 hm2 hu1 hu2
    refine ⟨ha, hm1, hm2, ?_, ?_⟩
    · dsimp only [Mt₁, Jt₁]; dsimp only [moserAtAmplitude] at hu1; rw [hu1.2.2, (d4b1_flat_to_from_phys u.2).1]
    · dsimp only [Mt₂, Jt₂]; dsimp only [moserAtAmplitude] at hu2; rw [hu2.2.2, (d4b1_flat_to_from_phys u.2).1]
  obtain ⟨rε₀, δ₀, R₀, hrε₀, hδ₀, h1R₀, hJbox⟩ := d4b1_compact_sky_ball_cover hloc
  let rε_inv := min rε₀ rε_m
  let δ_inv := min δ₀ δ_m
  let R_inv := min R₀ R_m
  have hrε_inv : 0 < rε_inv := lt_min hrε₀ hrε_m
  have hδ_inv : 0 < δ_inv := lt_min hδ₀ hδ_m
  have h1R_inv : 1 < R_inv := lt_min h1R₀ h1R_m
  let Uinv : Set P9Pt := k5Tube δ_inv R_inv
  have hUinvO : IsOpen Uinv := d4b1_isOpen_k5Tube δ_inv R_inv
  have hUinv_sub0 : ∀ q ∈ ball (0 : ℂ) rε_inv ×ˢ Uinv, q ∈ ball (0 : ℂ) rε₀ ×ˢ k5Tube δ₀ R₀ := fun q hq =>
    ⟨Metric.ball_subset_ball (min_le_left _ _) hq.1,
     lt_of_lt_of_le hq.2.1 (min_le_left _ _), lt_of_lt_of_le hq.2.2.1 (min_le_left _ _),
     lt_of_lt_of_le hq.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hq.2.2.2.2.1 (min_le_left _ _),
     lt_of_lt_of_le hq.2.2.2.2.2 (min_le_left _ _)⟩
  have hJ0_id : ∀ i, ∀ z ∈ Uinv, Jt₁ i (0, z) = z ∧ Jt₂ i (0, z) = z := fun i z hz => by
    have hb := hJbox (0, z) (hUinv_sub0 (0, z) ⟨Metric.mem_ball_self hrε_inv, hz⟩) i
    have hm1 : Mt₁ i (0, Jt₁ i (0, z)) = Jt₁ i (0, z) := funext fun q => ((hMt_props i q).2.2.1 _ hb.2.1).1
    have hm2 : Mt₂ i (0, Jt₂ i (0, z)) = Jt₂ i (0, z) := funext fun q => ((hMt_props i q).2.2.1 _ hb.2.2.1).2
    exact ⟨hm1.symm.trans hb.2.2.2.1, hm2.symm.trans hb.2.2.2.2⟩
  have hJtilde_jet : ∀ (i : K5Chart) (q : Fin 5),
      AnalyticOnNhd ℂ (fun u => Jt₁ i u q) (ball 0 rε_inv ×ˢ Uinv) ∧
      AnalyticOnNhd ℂ (fun u => Jt₂ i u q) (ball 0 rε_inv ×ˢ Uinv) ∧
      (∀ z ∈ Uinv, Jt₁ i (0, z) q = z q ∧ Jt₂ i (0, z) q = z q) ∧
      D4b1JetEq k5NormalIdx Uinv N d_inv (fun u => Jt₁ i u q) (fun u => Jt₂ i u q) := by
    intro i
    let V10 : Set (Fin 10 → ℂ) := {v | (fun b : Fin 5 => v (Fin.natAdd 5 b)) ∈ Um}
    have hV10O : IsOpen V10 := hUmO.preimage (continuous_pi fun b : Fin 5 => (continuous_apply (Fin.natAdd 5 b) : Continuous fun v : Fin 10 → ℂ => v (Fin.natAdd 5 b)))
    let T10 : Finset (Fin 10) := {5, 6, 8}
    let F₁ : ℂ × (Fin 10 → ℂ) → P9Pt := fun p a => Mt₁ i (p.1, fun b => p.2 (Fin.natAdd 5 b)) a - p.2 (Fin.castAdd 5 a)
    let F₂ : ℂ × (Fin 10 → ℂ) → P9Pt := fun p a => Mt₂ i (p.1, fun b => p.2 (Fin.natAdd 5 b)) a - p.2 (Fin.castAdd 5 a)
    have hF_an : ∀ a : Fin 5, AnalyticOnNhd ℂ (fun p => F₁ p a) (ball 0 rε_inv ×ˢ V10) ∧
        AnalyticOnNhd ℂ (fun p => F₂ p a) (ball 0 rε_inv ×ˢ V10) := fun a => by
      have hpr : ∀ v : Fin 10 → ℂ, AnalyticAt ℂ (fun w : Fin 10 → ℂ => fun b : Fin 5 => w (Fin.natAdd 5 b)) v :=
        fun v => d4b1_an_pi fun b => d4b1_an_proj (Fin.natAdd 5 b) v
      exact ⟨fun p hp => d4b1_an_sub (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_comp_of analyticAt_snd (hpr p.2)))
          ((hMt_props i a).1 (p.1, fun b => p.2 (Fin.natAdd 5 b)) ⟨Metric.ball_subset_ball (min_le_right _ _) hp.1, hp.2⟩))
          (d4b1_an_comp_of analyticAt_snd (d4b1_an_proj (Fin.castAdd 5 a) p.2)),
        fun p hp => d4b1_an_sub (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_comp_of analyticAt_snd (hpr p.2)))
          ((hMt_props i a).2.1 (p.1, fun b => p.2 (Fin.natAdd 5 b)) ⟨Metric.ball_subset_ball (min_le_right _ _) hp.1, hp.2⟩))
          (d4b1_an_comp_of analyticAt_snd (d4b1_an_proj (Fin.castAdd 5 a) p.2))⟩
    have hF_jet : ∀ a : Fin 5, D4b1JetEq T10 V10 N d_m (fun p => F₁ p a) (fun p => F₂ p a) := fun a l hl => by
      have hpull := hEng.2.2.1.1 10 5 T10 k5NormalIdx V10 Um (fun v b => v (Fin.natAdd 5 b)) (d_m + 1) _
        hV10O hUmO (fun b v _ => d4b1_an_proj (Fin.natAdd 5 b) v) (fun _ hv => hv)
        (fun v _ hv0 j hj => by fin_cases j <;> simp [k5NormalIdx] at hj ⊢ <;> exact hv0 _ (by decide))
        ((hMt_props i a).2.2.2 l hl)
      refine (hId 10 T10 V10 hV10O).2.2.2.2.2.2.2.2.2.1 _ _ _ hpull fun v _ => ?_
      congr 1; funext ε; dsimp only [F₁, F₂]; ring
    have hJ_raw := hEng.2.2.2.1 5 5 k5NormalIdx T10 Uinv V10 rε_inv N d_m F₁ F₂ (Jt₁ i) (Jt₂ i)
      hUinvO hV10O hrε_inv (by omega)
      (fun a => (hF_an a).1) (fun a => (hF_an a).2) hF_jet
      (fun a u hu => ((hJbox u (hUinv_sub0 u hu) i).1 a).1)
      (fun a u hu => ((hJbox u (hUinv_sub0 u hu) i).1 a).2)
      (fun u hu => ⟨by
          change (fun b : Fin 5 => Fin.append u.2 (Jt₁ i u) (Fin.natAdd 5 b)) ∈ Um
          have heq : (fun b : Fin 5 => Fin.append u.2 (Jt₁ i u) (Fin.natAdd 5 b)) = Jt₁ i u := funext fun b => Fin.append_right _ _ b
          rw [heq]; exact (hJbox u (hUinv_sub0 u hu) i).2.1,
        by
          change (fun b : Fin 5 => Fin.append u.2 (Jt₂ i u) (Fin.natAdd 5 b)) ∈ Um
          have heq : (fun b : Fin 5 => Fin.append u.2 (Jt₂ i u) (Fin.natAdd 5 b)) = Jt₂ i u := funext fun b => Fin.append_right _ _ b
          rw [heq]; exact (hJbox u (hUinv_sub0 u hu) i).2.2.1⟩)
      (fun z hz => by rw [(hJ0_id i z hz).1, (hJ0_id i z hz).2])
      (fun z hz hz0 j hj => by
        fin_cases j <;> simp [T10] at hj ⊢
        · exact (Fin.append_right z _ (0 : Fin 5)).trans (by rw [(hJ0_id i z hz).1]; exact hz0 0 (by decide))
        · exact (Fin.append_right z _ (1 : Fin 5)).trans (by rw [(hJ0_id i z hz).1]; exact hz0 1 (by decide))
        · exact (Fin.append_right z _ (3 : Fin 5)).trans (by rw [(hJ0_id i z hz).1]; exact hz0 3 (by decide)))
      (fun u hu => by
        have hb := hJbox u (hUinv_sub0 u hu) i
        ext a; dsimp only [F₁, F₂]
        simp only [Fin.append_left, Fin.append_right, hb.2.2.2.1, hb.2.2.2.2])
      (fun z hz => by
        have hM1 : (Matrix.of fun a b : Fin 5 => k5PD (Fin.natAdd 5 b) (fun v => F₁ (0, v) a) (Fin.append z (Jt₁ i (0, z)))) = 1 := by
          ext a b
          have hmem : Fin.append z (Jt₁ i (0, z)) ∈ V10 := by
            change (fun b : Fin 5 => Fin.append z (Jt₁ i (0, z)) (Fin.natAdd 5 b)) ∈ Um
            have heq : (fun b : Fin 5 => Fin.append z (Jt₁ i (0, z)) (Fin.natAdd 5 b)) = Jt₁ i (0, z) := funext fun b => Fin.append_right _ _ b
            rw [heq]; exact (hJbox (0, z) (hUinv_sub0 (0, z) ⟨Metric.mem_ball_self hrε_inv, hz⟩) i).2.1
          have heq : (fun v : Fin 10 → ℂ => F₁ (0, v) a) =ᶠ[𝓝 (Fin.append z (Jt₁ i (0, z)))] fun v => v (Fin.natAdd 5 a) - v (Fin.castAdd 5 a) :=
            Filter.Eventually.mono (hV10O.mem_nhds hmem) fun v hv => by
              dsimp only [F₁]; rw [((hMt_props i a).2.2.1 _ hv).1]
          dsimp only [Matrix.of_apply, k5PD]; rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) heq]
          have hhd : HasFDerivAt (fun v : Fin 10 → ℂ => v (Fin.natAdd 5 a) - v (Fin.castAdd 5 a)) _ (Fin.append z (Jt₁ i (0, z))) :=
            (hasFDerivAt_apply (𝕜 := ℂ) (Fin.natAdd 5 a) (Fin.append z (Jt₁ i (0, z)))).sub
              (hasFDerivAt_apply (𝕜 := ℂ) (Fin.castAdd 5 a) (Fin.append z (Jt₁ i (0, z))))
          rw [hhd.fderiv]
          simp only [Matrix.one_apply, sub_apply, ContinuousLinearMap.proj_apply, Pi.single_apply]
          have hne : Fin.castAdd 5 a ≠ Fin.natAdd 5 b := fun h => by have := congrArg Fin.val h; simp at this; omega
          have hna : (Fin.natAdd 5 a = Fin.natAdd 5 b) ↔ (a = b) :=
            ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega), fun h => by rw [h]⟩
          simp only [hne, hna, ite_false, sub_zero]
        rw [hM1, Matrix.det_one]; exact one_ne_zero)
    intro q
    exact ⟨fun u hu => ((hJbox u (hUinv_sub0 u hu) i).1 q).1, fun u hu => ((hJbox u (hUinv_sub0 u hu) i).1 q).2,
      fun z hz => ⟨congrFun (hJ0_id i z hz).1 q, congrFun (hJ0_id i z hz).2 q⟩,
      d4b1_jet_mono hCalc hUinvO (by omega) (hJ_raw q)⟩
  refine ⟨rε_inv, δ_inv, R_inv, hrε_inv, hδ_inv, h1R_inv, min_le_right _ _, min_le_right _ _, min_le_right _ _, hJtilde_jet, ?_⟩
  intro i q l hl w hw
  let z₀ : P9Pt := generationFlatFromPhysical w
  have hz₀_sky : CompactModelSky z₀ := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [z₀, generationFlatFromPhysical, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2]
  have hz₀_in : z₀ ∈ Uinv := ⟨by simpa [hz₀_sky.1.1] using hδ_inv, by simpa [hz₀_sky.1.2.1] using hδ_inv,
    by simpa [hz₀_sky.1.2.2] using hδ_inv, lt_of_le_of_lt hz₀_sky.2.1 h1R_inv, lt_of_le_of_lt hz₀_sky.2.2 h1R_inv⟩
  let W : Set P9Pt := generationFlatFromPhysical ⁻¹' Uinv
  have hfp_an : ∀ x : P9Pt, AnalyticAt ℂ generationFlatFromPhysical x := fun x => d4b1_an_pi fun s => by
    fin_cases s <;> dsimp only
    · show AnalyticAt ℂ (fun y : P9Pt => y 2 - y 4 * y 0) x; exact d4b1_an_sub (d4b1_an_proj 2 x) (d4b1_an_mul (d4b1_an_proj 4 x) (d4b1_an_proj 0 x))
    · show AnalyticAt ℂ (fun y : P9Pt => y 1) x; exact d4b1_an_proj 1 x
    · show AnalyticAt ℂ (fun y : P9Pt => -y 3) x; exact d4b1_an_neg (d4b1_an_proj 3 x)
    · show AnalyticAt ℂ (fun y : P9Pt => -y 0) x; exact d4b1_an_neg (d4b1_an_proj 0 x)
    · show AnalyticAt ℂ (fun y : P9Pt => -y 4) x; exact d4b1_an_neg (d4b1_an_proj 4 x)
  have hWO : IsOpen W := hUinvO.preimage (continuous_iff_continuousAt.mpr fun x => (hfp_an x).continuousAt)
  have hwW : w ∈ W := hz₀_in
  have hrew1 : ∀ x : P9Pt, jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.moser i true q) x)) l =
      ampTaylorCoeff (fun ε => Jt₁ i (ε, generationFlatFromPhysical x) q) l := fun x => by
    rw [hTrunc N _ l]; simp only [hl, ↓reduceIte]; congr 1; funext ε
    dsimp only [Jt₁, storedMoser]; rw [(d4b1_flat_to_from_phys x).2]
  have hrew2 : ∀ x : P9Pt, jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.moser i true q) x)) l =
      ampTaylorCoeff (fun ε => Jt₂ i (ε, generationFlatFromPhysical x) q) l := fun x => by
    rw [hTrunc N _ l]; simp only [hl, ↓reduceIte]; congr 1; funext ε
    dsimp only [Jt₂, storedMoser]; rw [(d4b1_flat_to_from_phys x).2]
  have hAn1 : AnalyticOnNhd ℂ (fun x => ampTaylorCoeff (fun ε => Jt₁ i (ε, generationFlatFromPhysical x) q) l) W :=
    d4b1_anOn_ampTaylorCoeff hWO hrε_inv (fun u hu => d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_comp_of analyticAt_snd (hfp_an u.2)))
      ((hJtilde_jet i q).1 (u.1, generationFlatFromPhysical u.2) ⟨hu.1, hu.2⟩)) l
  have hAn2 : AnalyticOnNhd ℂ (fun x => ampTaylorCoeff (fun ε => Jt₂ i (ε, generationFlatFromPhysical x) q) l) W :=
    d4b1_anOn_ampTaylorCoeff hWO hrε_inv (fun u hu => d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_comp_of analyticAt_snd (hfp_an u.2)))
      ((hJtilde_jet i q).2.1 (u.1, generationFlatFromPhysical u.2) ⟨hu.1, hu.2⟩)) l
  have hpull_id : (fun x => ampTaylorCoeff (fun ε => Jt₁ i (ε, generationFlatFromPhysical x) q - Jt₂ i (ε, generationFlatFromPhysical x) q) l) ∈
      k5LocIdeal ({0, 1, 2} : Finset (Fin 5)) W (d_inv + 1) :=
    hEng.2.2.1.1 5 5 ({0, 1, 2} : Finset (Fin 5)) k5NormalIdx W Uinv generationFlatFromPhysical (d_inv + 1) _
      hWO hUinvO (fun s x _ => d4b1_an_comp_of (f := generationFlatFromPhysical) (hfp_an x) (d4b1_an_proj s _)) (fun _ hx => hx)
      (fun x _ hx0 j hj => by
        fin_cases j <;> simp [k5NormalIdx] at hj ⊢ <;>
          simp [generationFlatFromPhysical, hx0 0 (by decide), hx0 1 (by decide), hx0 2 (by decide)])
      ((hJtilde_jet i q).2.2.2 l hl)
  have heq1 : (fun x : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.moser i true q) x)) l) =
      fun x => ampTaylorCoeff (fun ε => Jt₁ i (ε, generationFlatFromPhysical x) q) l := funext hrew1
  have heq2 : (fun x : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.moser i true q) x)) l) =
      fun x => ampTaylorCoeff (fun ε => Jt₂ i (ε, generationFlatFromPhysical x) q) l := funext hrew2
  refine ⟨by rw [heq1]; exact hAn1 w hwW, by rw [heq2]; exact hAn2 w hwW, fun m hm => ?_⟩
  have hdiff0 : iteratedFDeriv ℂ m (fun x => ampTaylorCoeff (fun ε => Jt₁ i (ε, generationFlatFromPhysical x) q - Jt₂ i (ε, generationFlatFromPhysical x) q) l) w = 0 :=
    hCalc.2.2.2.2.2.2 5 ({0, 1, 2} : Finset (Fin 5)) W hWO d_inv _ hpull_id w hwW
      (fun s hs => by fin_cases s <;> simp at hs ⊢ <;> [exact hw.1; exact hw.2.1; exact hw.2.2.1]) m hm
  have heq_sub : (fun x => ampTaylorCoeff (fun ε => Jt₁ i (ε, generationFlatFromPhysical x) q - Jt₂ i (ε, generationFlatFromPhysical x) q) l) =ᶠ[𝓝 w]
      ((fun x => ampTaylorCoeff (fun ε => Jt₁ i (ε, generationFlatFromPhysical x) q) l) -
       (fun x => ampTaylorCoeff (fun ε => Jt₂ i (ε, generationFlatFromPhysical x) q) l)) := by
    filter_upwards [hWO.mem_nhds hwW] with x hx
    exact d4b1_ampTaylorCoeff_sub_lin
      (d4b1_an_slice_fst ((hJtilde_jet i q).1 (0, generationFlatFromPhysical x) ⟨Metric.mem_ball_self hrε_inv, hx⟩))
      (d4b1_an_slice_fst ((hJtilde_jet i q).2.1 (0, generationFlatFromPhysical x) ⟨Metric.mem_ball_self hrε_inv, hx⟩)) l
  rw [(Filter.EventuallyEq.iteratedFDeriv ℂ heq_sub m).eq_of_nhds,
    iteratedFDeriv_sub_apply ((hAn1 w hwW).contDiffAt.of_le le_top) ((hAn2 w hwW).contDiffAt.of_le le_top)] at hdiff0
  rw [heq1, heq2]
  exact sub_eq_zero.mp hdiff0

/-! ## Section 6: Interchart Contact Overlaps `.contact i j` and `.multiplier i j` -/

private theorem d4b1_step6_contact_from_T
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {N d d_inv : ℕ} (hdinv : d + 1 + N ≤ d_inv)
    (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    {rε_inv δ_inv R_inv r_z ρ_z : ℝ} (hr_z : 0 < r_z) (hr_inv_le : r_z ≤ rε_inv)
    (i j : K5Chart) (z₀ : P9Pt) (T₁ T₂ : ℂ × P9Pt → P9Pt)
    (hJtilde : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) j true (generationFlatToPhysical u.2) q) (ball 0 rε_inv ×ˢ k5Tube δ_inv R_inv) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) j true (generationFlatToPhysical u.2) q) (ball 0 rε_inv ×ˢ k5Tube δ_inv R_inv) ∧
      (∀ z ∈ k5Tube δ_inv R_inv,
        storedMoser (Y₁ 0) j true (generationFlatToPhysical z) q = z q ∧
        storedMoser (Y₂ 0) j true (generationFlatToPhysical z) q = z q) ∧
      D4b1JetEq k5NormalIdx (k5Tube δ_inv R_inv) N d_inv
        (fun u => storedMoser (Y₁ u.1) j true (generationFlatToPhysical u.2) q)
        (fun u => storedMoser (Y₂ u.1) j true (generationFlatToPhysical u.2) q))
    (hT_props : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u => T₁ u q) (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
      AnalyticOnNhd ℂ (fun u => T₂ u q) (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
      (∀ z ∈ ball z₀ ρ_z, T₁ (0, z) q = T₂ (0, z) q) ∧
      D4b1JetEq k5NormalIdx (ball z₀ ρ_z) N (d + 1 + N) (fun u => T₁ u q) (fun u => T₂ u q))
    (hT_inv : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ ball z₀ ρ_z,
      generationFlatFromPhysical (T₁ u) ∈ k5Tube δ_inv R_inv ∧
      generationFlatFromPhysical (T₂ u) ∈ k5Tube δ_inv R_inv)
    (hCont_eq : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ ball z₀ ρ_z,
      storedPoint (Y₁ u.1) i j u.2 = storedMoser (Y₁ u.1) j true (generationFlatToPhysical (generationFlatFromPhysical (T₁ u))) ∧
      storedPoint (Y₂ u.1) i j u.2 = storedMoser (Y₂ u.1) j true (generationFlatToPhysical (generationFlatFromPhysical (T₂ u))))
    (hTt0_sky : ∀ z ∈ ball z₀ ρ_z, (∀ s ∈ k5NormalIdx, z s = 0) →
      ∀ q ∈ k5NormalIdx, generationFlatFromPhysical (T₁ (0, z)) q = 0) :
    ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.contact i j q) u.2) (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.contact i j q) u.2) (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
      (∀ z ∈ ball z₀ ρ_z, Y₁ 0 (.contact i j q) z = Y₂ 0 (.contact i j q) z) ∧
      D4b1JetEq k5NormalIdx (ball z₀ ρ_z) N (d + 1)
        (fun u => Y₁ u.1 (.contact i j q) u.2) (fun u => Y₂ u.1 (.contact i j q) u.2) := by
  let Bz : Set P9Pt := ball z₀ ρ_z
  let Uinv : Set P9Pt := k5Tube δ_inv R_inv
  have hBzO : IsOpen Bz := isOpen_ball
  have hUinvO : IsOpen Uinv := d4b1_isOpen_k5Tube δ_inv R_inv
  let Tt₁ : ℂ × P9Pt → P9Pt := fun u => generationFlatFromPhysical (T₁ u)
  let Tt₂ : ℂ × P9Pt → P9Pt := fun u => generationFlatFromPhysical (T₂ u)
  have hTt_props : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u => Tt₁ u q) (ball 0 r_z ×ˢ Bz) ∧
      AnalyticOnNhd ℂ (fun u => Tt₂ u q) (ball 0 r_z ×ˢ Bz) ∧
      (∀ z ∈ Bz, Tt₁ (0, z) q = Tt₂ (0, z) q) ∧
      D4b1JetEq k5NormalIdx Bz N (d + 1 + N) (fun u => Tt₁ u q) (fun u => Tt₂ u q) := by
    intro q
    have halg := (hEng.1 5 k5NormalIdx Bz r_z N (d + 1 + N) hBzO hr_z).1
    have h0eq : ∀ z ∈ Bz, Tt₁ (0, z) q = Tt₂ (0, z) q := fun z hz => by
      have ht : T₁ (0, z) = T₂ (0, z) := funext fun r => (hT_props r).2.2.1 z hz
      simp only [Tt₁, Tt₂, ht]
    fin_cases q <;> dsimp only
    · show AnalyticOnNhd ℂ (fun u => T₁ u 2 - T₁ u 4 * T₁ u 0) _ ∧ AnalyticOnNhd ℂ (fun u => T₂ u 2 - T₂ u 4 * T₂ u 0) _ ∧
          (∀ z ∈ Bz, Tt₁ (0, z) 0 = Tt₂ (0, z) 0) ∧ D4b1JetEq k5NormalIdx Bz N (d + 1 + N) (fun u => T₁ u 2 - T₁ u 4 * T₁ u 0) (fun u => T₂ u 2 - T₂ u 4 * T₂ u 0)
      have hm := (halg _ _ _ _ (hT_props 4).1 (hT_props 4).2.1 (hT_props 0).1 (hT_props 0).2.1 (hT_props 4).2.2.2 (hT_props 0).2.2.2).2.2
      have hs := (halg _ _ _ _ (hT_props 2).1 (hT_props 2).2.1
        (fun u hu => d4b1_an_mul ((hT_props 4).1 u hu) ((hT_props 0).1 u hu))
        (fun u hu => d4b1_an_mul ((hT_props 4).2.1 u hu) ((hT_props 0).2.1 u hu)) (hT_props 2).2.2.2 hm).2.1
      exact ⟨fun u hu => d4b1_an_sub ((hT_props 2).1 u hu) (d4b1_an_mul ((hT_props 4).1 u hu) ((hT_props 0).1 u hu)),
        fun u hu => d4b1_an_sub ((hT_props 2).2.1 u hu) (d4b1_an_mul ((hT_props 4).2.1 u hu) ((hT_props 0).2.1 u hu)), h0eq, hs⟩
    · show AnalyticOnNhd ℂ (fun u => T₁ u 1) _ ∧ AnalyticOnNhd ℂ (fun u => T₂ u 1) _ ∧
          (∀ z ∈ Bz, Tt₁ (0, z) 1 = Tt₂ (0, z) 1) ∧ D4b1JetEq k5NormalIdx Bz N (d + 1 + N) (fun u => T₁ u 1) (fun u => T₂ u 1)
      exact ⟨(hT_props 1).1, (hT_props 1).2.1, h0eq, (hT_props 1).2.2.2⟩
    · show AnalyticOnNhd ℂ (fun u => -T₁ u 3) _ ∧ AnalyticOnNhd ℂ (fun u => -T₂ u 3) _ ∧
          (∀ z ∈ Bz, Tt₁ (0, z) 2 = Tt₂ (0, z) 2) ∧ D4b1JetEq k5NormalIdx Bz N (d + 1 + N) (fun u => -T₁ u 3) (fun u => -T₂ u 3)
      have hn := (halg (fun _ : ℂ × P9Pt => (0 : ℂ)) (fun _ : ℂ × P9Pt => (0 : ℂ)) _ _ analyticOnNhd_const analyticOnNhd_const (hT_props 3).1 (hT_props 3).2.1
        (fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hBzO _) (hT_props 3).2.2.2).2.1
      exact ⟨fun u hu => d4b1_an_neg ((hT_props 3).1 u hu), fun u hu => d4b1_an_neg ((hT_props 3).2.1 u hu), h0eq,
        fun l hl => (hId 5 k5NormalIdx Bz hBzO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hn l hl) fun z _ => by
          dsimp only; congr 1; funext ε; ring⟩
    · show AnalyticOnNhd ℂ (fun u => -T₁ u 0) _ ∧ AnalyticOnNhd ℂ (fun u => -T₂ u 0) _ ∧
          (∀ z ∈ Bz, Tt₁ (0, z) 3 = Tt₂ (0, z) 3) ∧ D4b1JetEq k5NormalIdx Bz N (d + 1 + N) (fun u => -T₁ u 0) (fun u => -T₂ u 0)
      have hn := (halg (fun _ : ℂ × P9Pt => (0 : ℂ)) (fun _ : ℂ × P9Pt => (0 : ℂ)) _ _ analyticOnNhd_const analyticOnNhd_const (hT_props 0).1 (hT_props 0).2.1
        (fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hBzO _) (hT_props 0).2.2.2).2.1
      exact ⟨fun u hu => d4b1_an_neg ((hT_props 0).1 u hu), fun u hu => d4b1_an_neg ((hT_props 0).2.1 u hu), h0eq,
        fun l hl => (hId 5 k5NormalIdx Bz hBzO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hn l hl) fun z _ => by
          dsimp only; congr 1; funext ε; ring⟩
    · show AnalyticOnNhd ℂ (fun u => -T₁ u 4) _ ∧ AnalyticOnNhd ℂ (fun u => -T₂ u 4) _ ∧
          (∀ z ∈ Bz, Tt₁ (0, z) 4 = Tt₂ (0, z) 4) ∧ D4b1JetEq k5NormalIdx Bz N (d + 1 + N) (fun u => -T₁ u 4) (fun u => -T₂ u 4)
      have hn := (halg (fun _ : ℂ × P9Pt => (0 : ℂ)) (fun _ : ℂ × P9Pt => (0 : ℂ)) _ _ analyticOnNhd_const analyticOnNhd_const (hT_props 4).1 (hT_props 4).2.1
        (fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hBzO _) (hT_props 4).2.2.2).2.1
      exact ⟨fun u hu => d4b1_an_neg ((hT_props 4).1 u hu), fun u hu => d4b1_an_neg ((hT_props 4).2.1 u hu), h0eq,
        fun l hl => (hId 5 k5NormalIdx Bz hBzO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hn l hl) fun z _ => by
          dsimp only; congr 1; funext ε; ring⟩
  intro q
  have hc := hEng.2.2.1.2 5 5 k5NormalIdx k5NormalIdx Bz Uinv r_z N (d + 1 + N) Tt₁ Tt₂
    (fun u => storedMoser (Y₁ u.1) j true (generationFlatToPhysical u.2) q)
    (fun u => storedMoser (Y₂ u.1) j true (generationFlatToPhysical u.2) q)
    hBzO hUinvO hr_z (Nat.le_add_left N (d + 1))
    (fun s => (hTt_props s).1) (fun s => (hTt_props s).2.1)
    hT_inv (fun z hz => funext fun s => (hTt_props s).2.2.1 z hz) hTt0_sky (fun s => (hTt_props s).2.2.2)
    (fun u hu => (hJtilde q).1 u ⟨Metric.ball_subset_ball hr_inv_le hu.1, hu.2⟩)
    (fun u hu => (hJtilde q).2.1 u ⟨Metric.ball_subset_ball hr_inv_le hu.1, hu.2⟩)
    (d4b1_jet_mono hCalc hUinvO hdinv (hJtilde q).2.2.2)
  rw [Nat.add_sub_cancel] at hc
  refine ⟨fun u hu => (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_pi fun s => (hTt_props s).1 u hu))
      ((hJtilde q).1 (u.1, Tt₁ u) ⟨Metric.ball_subset_ball hr_inv_le hu.1, (hT_inv u hu).1⟩)).congr
      (Filter.Eventually.mono ((isOpen_ball.prod hBzO).mem_nhds hu) fun v hv => (congrFun (hCont_eq v hv).1 q).symm),
    fun u hu => (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_pi fun s => (hTt_props s).2.1 u hu))
      ((hJtilde q).2.1 (u.1, Tt₂ u) ⟨Metric.ball_subset_ball hr_inv_le hu.1, (hT_inv u hu).2⟩)).congr
      (Filter.Eventually.mono ((isOpen_ball.prod hBzO).mem_nhds hu) fun v hv => (congrFun (hCont_eq v hv).2 q).symm),
    fun z hz => by
      have he := hCont_eq (0, z) ⟨Metric.mem_ball_self hr_z, hz⟩
      have h1 := ((hJtilde q).2.2.1 (Tt₁ (0, z)) (hT_inv (0, z) ⟨Metric.mem_ball_self hr_z, hz⟩).1).1
      have h2 := ((hJtilde q).2.2.1 (Tt₂ (0, z)) (hT_inv (0, z) ⟨Metric.mem_ball_self hr_z, hz⟩).2).2
      change storedPoint (Y₁ 0) i j z q = storedPoint (Y₂ 0) i j z q
      rw [congrFun he.1 q, congrFun he.2 q, h1, h2, (hTt_props q).2.2.1 z hz],
    fun l hl => (hId 5 k5NormalIdx Bz hBzO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hc l hl) fun z hz =>
      d4b1_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hr_z)) fun ε hε => by
        dsimp only
        change storedMoser (Y₁ ε) j true (generationFlatToPhysical (Tt₁ (ε, z))) q -
            storedMoser (Y₂ ε) j true (generationFlatToPhysical (Tt₂ (ε, z))) q =
          storedPoint (Y₁ ε) i j z q - storedPoint (Y₂ ε) i j z q
        rw [congrFun (hCont_eq (ε, z) ⟨hε, hz⟩).1 q, congrFun (hCont_eq (ε, z) ⟨hε, hz⟩).2 q]) l⟩

private theorem d4b1_step6_mult_from_contact
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {N d : ℕ} (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    {r_z ρ_z : ℝ} (hr_z : 0 < r_z) (i j : K5Chart) (z₀ : P9Pt)
    (hCont_props : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.contact i j q) u.2) (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.contact i j q) u.2) (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
      (∀ z ∈ ball z₀ ρ_z, Y₁ 0 (.contact i j q) z = Y₂ 0 (.contact i j q) z) ∧
      D4b1JetEq k5NormalIdx (ball z₀ ρ_z) N (d + 1)
        (fun u => Y₁ u.1 (.contact i j q) u.2) (fun u => Y₂ u.1 (.contact i j q) u.2))
    (hmf_read : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ ball z₀ ρ_z,
      Y₁ u.1 (.multiplier i j false) u.2 =
        (k5PD 0 (fun w => Y₁ u.1 (.contact i j 0) w) u.2 +
          Y₁ u.1 (.contact i j 2) u.2 * k5PD 0 (fun w => Y₁ u.1 (.contact i j 1) w) u.2 +
          Y₁ u.1 (.contact i j 3) u.2 * k5PD 0 (fun w => Y₁ u.1 (.contact i j 4) w) u.2) ∧
      Y₂ u.1 (.multiplier i j false) u.2 =
        (k5PD 0 (fun w => Y₂ u.1 (.contact i j 0) w) u.2 +
          Y₂ u.1 (.contact i j 2) u.2 * k5PD 0 (fun w => Y₂ u.1 (.contact i j 1) w) u.2 +
          Y₂ u.1 (.contact i j 3) u.2 * k5PD 0 (fun w => Y₂ u.1 (.contact i j 4) w) u.2) ∧
      Y₁ u.1 (.multiplier i j false) u.2 * Y₁ u.1 (.multiplier i j true) u.2 = 1 ∧
      Y₂ u.1 (.multiplier i j false) u.2 * Y₂ u.1 (.multiplier i j true) u.2 = 1) :
    ∀ inv : Bool,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.multiplier i j inv) u.2) (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.multiplier i j inv) u.2) (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
      D4b1JetEq k5NormalIdx (ball z₀ ρ_z) N d
        (fun u => Y₁ u.1 (.multiplier i j inv) u.2) (fun u => Y₂ u.1 (.multiplier i j inv) u.2) := by
  let Bz : Set P9Pt := ball z₀ ρ_z
  have hBzO : IsOpen Bz := isOpen_ball
  have hpd0_c : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => k5PD 0 (fun w => Y₁ u.1 (.contact i j q) w) u.2) (ball 0 r_z ×ˢ Bz) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => k5PD 0 (fun w => Y₂ u.1 (.contact i j q) w) u.2) (ball 0 r_z ×ˢ Bz) ∧
      (∀ z ∈ Bz, k5PD 0 (fun w => Y₁ 0 (.contact i j q) w) z = k5PD 0 (fun w => Y₂ 0 (.contact i j q) w) z) ∧
      D4b1JetEq k5NormalIdx Bz N d
        (fun u => k5PD 0 (fun w => Y₁ u.1 (.contact i j q) w) u.2)
        (fun u => k5PD 0 (fun w => Y₂ u.1 (.contact i j q) w) u.2) := fun q =>
    ⟨d4b1_an_k5PD_joint hBzO hr_z (hCont_props q).1 0, d4b1_an_k5PD_joint hBzO hr_z (hCont_props q).2.1 0,
     fun z hz => congrArg (fun L => L (Pi.single 0 1)) (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ)
       (Filter.Eventually.mono (hBzO.mem_nhds hz) fun w hw => (hCont_props q).2.2.1 w hw)),
     by have h := (hEng.2.1 5 k5NormalIdx Bz r_z N (d + 1) _ _ hBzO hr_z (hCont_props q).1 (hCont_props q).2.1 (hCont_props q).2.2.2).2 (by omega) 0
        rw [Nat.add_sub_cancel] at h; exact h⟩
  let mf1 : ℂ × P9Pt → ℂ := fun u =>
    k5PD 0 (fun w => Y₁ u.1 (.contact i j 0) w) u.2 +
    Y₁ u.1 (.contact i j 2) u.2 * k5PD 0 (fun w => Y₁ u.1 (.contact i j 1) w) u.2 +
    Y₁ u.1 (.contact i j 3) u.2 * k5PD 0 (fun w => Y₁ u.1 (.contact i j 4) w) u.2
  let mf2 : ℂ × P9Pt → ℂ := fun u =>
    k5PD 0 (fun w => Y₂ u.1 (.contact i j 0) w) u.2 +
    Y₂ u.1 (.contact i j 2) u.2 * k5PD 0 (fun w => Y₂ u.1 (.contact i j 1) w) u.2 +
    Y₂ u.1 (.contact i j 3) u.2 * k5PD 0 (fun w => Y₂ u.1 (.contact i j 4) w) u.2
  have hmf_an1 : AnalyticOnNhd ℂ mf1 (ball 0 r_z ×ˢ Bz) := fun u hu =>
    d4b1_an_add (d4b1_an_add ((hpd0_c 0).1 u hu) (d4b1_an_mul ((hCont_props 2).1 u hu) ((hpd0_c 1).1 u hu)))
      (d4b1_an_mul ((hCont_props 3).1 u hu) ((hpd0_c 4).1 u hu))
  have hmf_an2 : AnalyticOnNhd ℂ mf2 (ball 0 r_z ×ˢ Bz) := fun u hu =>
    d4b1_an_add (d4b1_an_add ((hpd0_c 0).2.1 u hu) (d4b1_an_mul ((hCont_props 2).2.1 u hu) ((hpd0_c 1).2.1 u hu)))
      (d4b1_an_mul ((hCont_props 3).2.1 u hu) ((hpd0_c 4).2.1 u hu))
  have halg_d := (hEng.1 5 k5NormalIdx Bz r_z N d hBzO hr_z).1
  have hmf_jet : D4b1JetEq k5NormalIdx Bz N d mf1 mf2 := by
    have hm1 := (halg_d _ _ _ _ (hCont_props 2).1 (hCont_props 2).2.1 (hpd0_c 1).1 (hpd0_c 1).2.1
      (d4b1_jet_mono hCalc hBzO (Nat.le_succ d) (hCont_props 2).2.2.2) (hpd0_c 1).2.2.2).2.2
    have hm2 := (halg_d _ _ _ _ (hCont_props 3).1 (hCont_props 3).2.1 (hpd0_c 4).1 (hpd0_c 4).2.1
      (d4b1_jet_mono hCalc hBzO (Nat.le_succ d) (hCont_props 3).2.2.2) (hpd0_c 4).2.2.2).2.2
    have ha1 := (halg_d _ _ _ _ (hpd0_c 0).1 (hpd0_c 0).2.1
      (fun u hu => d4b1_an_mul ((hCont_props 2).1 u hu) ((hpd0_c 1).1 u hu))
      (fun u hu => d4b1_an_mul ((hCont_props 2).2.1 u hu) ((hpd0_c 1).2.1 u hu)) (hpd0_c 0).2.2.2 hm1).1
    exact (halg_d _ _ _ _
      (fun u hu => d4b1_an_add ((hpd0_c 0).1 u hu) (d4b1_an_mul ((hCont_props 2).1 u hu) ((hpd0_c 1).1 u hu)))
      (fun u hu => d4b1_an_add ((hpd0_c 0).2.1 u hu) (d4b1_an_mul ((hCont_props 2).2.1 u hu) ((hpd0_c 1).2.1 u hu)))
      (fun u hu => d4b1_an_mul ((hCont_props 3).1 u hu) ((hpd0_c 4).1 u hu))
      (fun u hu => d4b1_an_mul ((hCont_props 3).2.1 u hu) ((hpd0_c 4).2.1 u hu)) ha1 hm2).1
  intro inv; cases inv
  · exact ⟨fun u hu => (hmf_an1 u hu).congr (Filter.Eventually.mono ((isOpen_ball.prod hBzO).mem_nhds hu) fun v hv => (hmf_read v hv).1.symm),
      fun u hu => (hmf_an2 u hu).congr (Filter.Eventually.mono ((isOpen_ball.prod hBzO).mem_nhds hu) fun v hv => (hmf_read v hv).2.1.symm),
      fun l hl => (hId 5 k5NormalIdx Bz hBzO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hmf_jet l hl) fun z hz =>
        d4b1_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hr_z)) fun ε hε => by
          dsimp only; rw [(hmf_read (ε, z) ⟨hε, hz⟩).1, (hmf_read (ε, z) ⟨hε, hz⟩).2.1]) l⟩
  · have hinv_j := (hEng.1 5 k5NormalIdx Bz r_z N d hBzO hr_z).2.1 mf1 mf2 hmf_an1 hmf_an2
      (fun z hz => ⟨by have h := hmf_read (0, z) ⟨Metric.mem_ball_self hr_z, hz⟩; rw [h.1] at h; exact left_ne_zero_of_mul_eq_one h.2.2.1,
        by dsimp only [mf1, mf2]; rw [(hpd0_c 0).2.2.1 z hz, (hCont_props 2).2.2.1 z hz, (hpd0_c 1).2.2.1 z hz, (hCont_props 3).2.2.1 z hz, (hpd0_c 4).2.2.1 z hz]⟩)
      hmf_jet
    have hEq1 : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ Bz, Y₁ u.1 (.multiplier i j true) u.2 = (mf1 u)⁻¹ := fun u hu => by
      have h := hmf_read u hu; rw [h.1] at h; exact eq_inv_of_mul_eq_one_right h.2.2.1
    have hEq2 : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ Bz, Y₂ u.1 (.multiplier i j true) u.2 = (mf2 u)⁻¹ := fun u hu => by
      have h := hmf_read u hu; rw [h.2.1] at h; exact eq_inv_of_mul_eq_one_right h.2.2.2
    have hne1 : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ Bz, mf1 u ≠ 0 := fun u hu => by
      have h := hmf_read u hu; rw [h.1] at h; exact left_ne_zero_of_mul_eq_one h.2.2.1
    have hne2 : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ Bz, mf2 u ≠ 0 := fun u hu => by
      have h := hmf_read u hu; rw [h.2.1] at h; exact left_ne_zero_of_mul_eq_one h.2.2.2
    exact ⟨fun u hu => (d4b1_an_inv (hmf_an1 u hu) (hne1 u hu)).congr (Filter.Eventually.mono ((isOpen_ball.prod hBzO).mem_nhds hu) fun v hv => (hEq1 v hv).symm),
      fun u hu => (d4b1_an_inv (hmf_an2 u hu) (hne2 u hu)).congr (Filter.Eventually.mono ((isOpen_ball.prod hBzO).mem_nhds hu) fun v hv => (hEq2 v hv).symm),
      fun l hl => (hId 5 k5NormalIdx Bz hBzO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hinv_j l hl) fun z hz =>
        d4b1_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hr_z)) fun ε hε => by
          dsimp only; rw [hEq1 (ε, z) ⟨hε, hz⟩, hEq2 (ε, z) ⟨hε, hz⟩]) l⟩

private structure D4b1Step6Nbhd
    (P : GenerationPresentation) (Λ : ℂ) (D₁ D₂ : GenerationDomains)
    (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
    (norm₁ norm₂ : ℂ → RayTuple K5Chart) (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (rε_m δ_m R_m rε_inv δ_inv R_inv rε_s rPt_s R_z : ℝ)
    (i j : K5Chart) (z₀ : P9Pt) (r_z ρ_z : ℝ) : Prop where
  hr_z : 0 < r_z
  hρ_z : 0 < ρ_z
  hr_m : r_z ≤ rε_m
  hr_inv : r_z ≤ rε_inv
  hr_s : r_z ≤ rε_s
  hBz_subm : ball z₀ ρ_z ⊆ k5Tube δ_m R_m
  hψ_mem : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ ball z₀ ρ_z,
    let w₁ := storedMoser (Y₁ u.1) i false u.2
    let w₂ := storedMoser (Y₂ u.1) i false u.2
    let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
    Fin.append (d4b1PointEquiv.symm (hitBase (P.physicalChart i) w₁))
      ![rechartHitAngle (P.physicalChart i).1 (P.physicalChart j).1 (w₁ 3),
        rechartHitAngle (P.physicalChart i).2 (P.physicalChart j).2 (w₁ 4)] ∈ U₆ ∧
    Fin.append (d4b1PointEquiv.symm (hitBase (P.physicalChart i) w₂))
      ![rechartHitAngle (P.physicalChart i).1 (P.physicalChart j).1 (w₂ 3),
        rechartHitAngle (P.physicalChart i).2 (P.physicalChart j).2 (w₂ 4)] ∈ U₆
  hT_eq : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ ball z₀ ρ_z,
    let w₁ := storedMoser (Y₁ u.1) i false u.2
    let w₂ := storedMoser (Y₂ u.1) i false u.2
    (generationPhysicalRay P Λ L₁ A₁ u.1).2.2.1 i j w₁ =
      (skyBranch (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius
        (hitBase (P.physicalChart i) w₁) (P.physicalChart j)
        (rechartHitDirection (P.physicalChart i) (P.physicalChart j) w₁)).1 ∧
    (generationPhysicalRay P Λ L₂ A₂ u.1).2.2.1 i j w₂ =
      (skyBranch (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius
        (hitBase (P.physicalChart i) w₂) (P.physicalChart j)
        (rechartHitDirection (P.physicalChart i) (P.physicalChart j) w₂)).1
  hT_inv : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ ball z₀ ρ_z,
    generationFlatFromPhysical ((generationPhysicalRay P Λ L₁ A₁ u.1).2.2.1 i j (storedMoser (Y₁ u.1) i false u.2)) ∈ k5Tube δ_inv R_inv ∧
    generationFlatFromPhysical ((generationPhysicalRay P Λ L₂ A₂ u.1).2.2.1 i j (storedMoser (Y₂ u.1) i false u.2)) ∈ k5Tube δ_inv R_inv
  hsov : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ ball z₀ ρ_z,
    (u.2 ∈ (norm₁ u.1).2.1 i j ∧ u.2 ∈ bufferedConjugatedOverlap D₁ (Y₁ u.1) (generationPhysicalRay P Λ L₁ A₁ u.1) i j) ∧
    (u.2 ∈ (norm₂ u.1).2.1 i j ∧ u.2 ∈ bufferedConjugatedOverlap D₂ (Y₂ u.1) (generationPhysicalRay P Λ L₂ A₂ u.1) i j)
  hM_ne3 : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ ball z₀ ρ_z, (P.physicalChart i).1 ≠ (P.physicalChart j).1 →
    storedMoser (Y₁ u.1) i false u.2 3 ≠ 0 ∧ storedMoser (Y₂ u.1) i false u.2 3 ≠ 0
  hM_ne4 : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ ball z₀ ρ_z, (P.physicalChart i).2 ≠ (P.physicalChart j).2 →
    storedMoser (Y₁ u.1) i false u.2 4 ≠ 0 ∧ storedMoser (Y₂ u.1) i false u.2 4 ≠ 0
  hphys_diff : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ ball z₀ ρ_z,
    DifferentiableAt ℂ (hitTransition (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius P.physicalChart i j) (storedMoser (Y₁ u.1) i false u.2) ∧
    DifferentiableAt ℂ (hitTransition (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius P.physicalChart i j) (storedMoser (Y₂ u.1) i false u.2)
  hJm_ev : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ ball z₀ ρ_z,
    storedMoser (Y₁ u.1) j true ((generationPhysicalRay P Λ L₁ A₁ u.1).2.2.1 i j (storedMoser (Y₁ u.1) i false u.2)) ∈ k5Tube δ_m R_m ∧
    storedMoser (Y₂ u.1) j true ((generationPhysicalRay P Λ L₂ A₂ u.1).2.2.1 i j (storedMoser (Y₂ u.1) i false u.2)) ∈ k5Tube δ_m R_m
  hEv_on : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ ball z₀ ρ_z,
    (IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ u.1)) D₁ (Y₁ u.1) ∧
     IsLaunchChartNormalization P D₁ (Y₁ u.1) (generationPhysicalRay P Λ L₁ A₁ u.1) (norm₁ u.1) ∧
     IsStoredRayGeometry D₁ (Y₁ u.1) (norm₁ u.1) ∧
     IsActualCentralStorage D₁ (Y₁ u.1) (norm₁ u.1)) ∧
    (IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ u.1)) D₂ (Y₂ u.1) ∧
     IsLaunchChartNormalization P D₂ (Y₂ u.1) (generationPhysicalRay P Λ L₂ A₂ u.1) (norm₂ u.1) ∧
     IsStoredRayGeometry D₂ (Y₂ u.1) (norm₂ u.1) ∧
     IsActualCentralStorage D₂ (Y₂ u.1) (norm₂ u.1)) ∧
    (IsHitFlowData (L₁.metric u.1) (A₁.frame u.1) (A₁.geodesic u.1) A₁.ambientRadius A₁.chartRadius A₁.velocityBound A₁.timeRadius ∧
     IsHitTransition (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius P.physicalChart
       (hitTransition (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius P.physicalChart)) ∧
    (IsHitFlowData (L₂.metric u.1) (A₂.frame u.1) (A₂.geodesic u.1) A₂.ambientRadius A₂.chartRadius A₂.velocityBound A₂.timeRadius ∧
     IsHitTransition (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius P.physicalChart
       (hitTransition (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius P.physicalChart))

private theorem d4b1_step6_phys_diff
    (hRechart : T_6_3_rechart_hit_angle_analytic)
    (hHitBase : T_6_3_hit_base_analytic_at)
    (P : GenerationPresentation) (A : FinitePhysicalRayFlow)
    {rε_s rPt_s R_z : ℝ} (hrε_s : 0 < rε_s)
    (i j : K5Chart) (w₀ : P9Pt)
    (hne3 : (P.physicalChart i).1 ≠ (P.physicalChart j).1 → w₀ 3 ≠ 0)
    (hne4 : (P.physicalChart i).2 ≠ (P.physicalChart j).2 → w₀ 4 ≠ 0)
    (hψw0_in : Fin.append (d4b1PointEquiv.symm (hitBase (P.physicalChart i) w₀))
        ![rechartHitAngle (P.physicalChart i).1 (P.physicalChart j).1 (w₀ 3),
          rechartHitAngle (P.physicalChart i).2 (P.physicalChart j).2 (w₀ 4)] ∈
        {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z})
    (hSkyBj : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        (skyBranch (A.frame u.1) (A.geodesic u.1) A.timeRadius A.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart j) (u.2 4, u.2 5)).1 q)
        (ball 0 rε_s ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}))
    (hpov : ∀ᶠ p : ℂ × P9Pt in 𝓝 ((0 : ℂ), w₀),
      hitTransition (A.frame p.1) (A.geodesic p.1) A.timeRadius A.chartRadius P.physicalChart i j p.2 =
        (skyBranch (A.frame p.1) (A.geodesic p.1) A.timeRadius A.chartRadius
          (hitBase (P.physicalChart i) p.2) (P.physicalChart j)
          (rechartHitDirection (P.physicalChart i) (P.physicalChart j) p.2)).1) :
    ∀ᶠ p : ℂ × P9Pt in 𝓝 ((0 : ℂ), w₀),
      DifferentiableAt ℂ (hitTransition (A.frame p.1) (A.geodesic p.1) A.timeRadius A.chartRadius P.physicalChart i j) p.2 := by
  let ci := P.physicalChart i; let cj := P.physicalChart j
  let ψw : ℂ × P9Pt → (Fin 6 → ℂ) := fun p =>
    Fin.append (d4b1PointEquiv.symm (hitBase ci p.2)) ![rechartHitAngle ci.1 cj.1 (p.2 3), rechartHitAngle ci.2 cj.2 (p.2 4)]
  have hsnd : AnalyticAt ℂ (fun p : ℂ × P9Pt => p.2) (0, w₀) := analyticAt_snd
  have hsnd3 : AnalyticAt ℂ (fun p : ℂ × P9Pt => p.2 3) (0, w₀) := d4b1_an_comp_of hsnd (d4b1_an_proj 3 w₀)
  have hsnd4 : AnalyticAt ℂ (fun p : ℂ × P9Pt => p.2 4) (0, w₀) := d4b1_an_comp_of hsnd (d4b1_an_proj 4 w₀)
  have hψw : AnalyticAt ℂ ψw (0, w₀) :=
    d4b1_an_pi fun s => Fin.addCases (m := 4) (n := 2)
      (fun k => by
        have e : (fun p : ℂ × P9Pt => ψw p (Fin.castAdd 2 k)) = fun p => d4b1PointEquiv.symm (hitBase ci p.2) k :=
          funext fun p => Fin.append_left _ _ k
        rw [e]; exact d4b1_an_comp_of (d4b1_an_comp_of (d4b1_an_comp_of hsnd (hHitBase ci w₀))
          (d4b1PointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _)) (d4b1_an_proj k _))
      (fun b => by
        fin_cases b
        · change AnalyticAt ℂ (fun p : ℂ × P9Pt => ψw p (Fin.natAdd 4 (0 : Fin 2))) (0, w₀)
          have e : (fun p : ℂ × P9Pt => ψw p (Fin.natAdd 4 (0 : Fin 2))) = fun p => rechartHitAngle ci.1 cj.1 (p.2 3) :=
            funext fun p => Fin.append_right _ _ (0 : Fin 2)
          rw [e]; exact d4b1_an_comp_of hsnd3 (hRechart ci.1 cj.1 (w₀ 3) hne3)
        · change AnalyticAt ℂ (fun p : ℂ × P9Pt => ψw p (Fin.natAdd 4 (1 : Fin 2))) (0, w₀)
          have e : (fun p : ℂ × P9Pt => ψw p (Fin.natAdd 4 (1 : Fin 2))) = fun p => rechartHitAngle ci.2 cj.2 (p.2 4) :=
            funext fun p => Fin.append_right _ _ (1 : Fin 2)
          rw [e]; exact d4b1_an_comp_of hsnd4 (hRechart ci.2 cj.2 (w₀ 4) hne4)) s
  have hψw_coords : ∀ p : ℂ × P9Pt,
      (fun idx : Index => ψw p (Fin.castAdd 2 (finProdFinEquiv idx))) = hitBase ci p.2 ∧
      (ψw p 4, ψw p 5) = rechartHitDirection ci cj p.2 := fun p => by
    refine ⟨by ext idx; simp [ψw, Fin.append_left, d4b1_pointEquiv_symm_apply], Prod.ext ?_ ?_⟩
    · change ψw p (Fin.natAdd 4 (0 : Fin 2)) = rechartHitAngle ci.1 cj.1 (p.2 3); exact Fin.append_right _ _ (0 : Fin 2)
    · change ψw p (Fin.natAdd 4 (1 : Fin 2)) = rechartHitAngle ci.2 cj.2 (p.2 4); exact Fin.append_right _ _ (1 : Fin 2)
  have hAn_ht : AnalyticAt ℂ (fun p : ℂ × P9Pt => hitTransition (A.frame p.1) (A.geodesic p.1) A.timeRadius A.chartRadius P.physicalChart i j p.2) (0, w₀) :=
    (d4b1_an_pi fun q => d4b1_an_comp_of (analyticAt_fst.prod hψw) (hSkyBj q (0, ψw (0, w₀)) ⟨Metric.mem_ball_self hrε_s, hψw0_in⟩)).congr
      (hpov.mono fun p hp => by ext q; dsimp only; rw [hp, (hψw_coords p).1, (hψw_coords p).2])
  exact hAn_ht.eventually_analyticAt.mono fun p hp => (d4b1_an_slice_snd hp).differentiableAt

private theorem d4b1_step6_contact_nbhd
    (hSkyCen : T_4_2_central_sky_branch_value)
    (hPhysOv : T_6_3_physical_overlap_germ_from_sky_gluing)
    (hStoredOv : T_6_3_stored_overlap_germ_of_marked_seed)
    (hRechart : T_6_3_rechart_hit_angle_analytic)
    (hHitBase : T_6_3_hit_base_analytic_at)
    {N : ℕ} (P : GenerationPresentation) (hP : IsGenerationPresentation P) (Λ : ℂ)
    (D₁ D₂ : GenerationDomains) (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
    (norm₁ norm₂ : ℂ → RayTuple K5Chart) (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hDom₁ : HasCommonSkyBuffer D₁) (hDom₂ : HasCommonSkyBuffer D₂)
    (hLT₁ : IsLaunchFiniteMetricTransport N P Λ D₁ L₁ A₁)
    (hLT₂ : IsLaunchFiniteMetricTransport N P Λ D₂ L₂ A₂)
    (hCen₁ : IsActualCentralStorage D₁ (Y₁ 0) (norm₁ 0))
    (hCen₂ : IsActualCentralStorage D₂ (Y₂ 0) (norm₂ 0))
    (hAn₁ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₁ (fun _ => Y₁) s)
    (hAn₂ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₂ (fun _ => Y₂) s)
    (hEv₁ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ ε)) D₁ (Y₁ ε) ∧
      IsLaunchChartNormalization P D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (norm₁ ε) ∧
      IsStoredRayGeometry D₁ (Y₁ ε) (norm₁ ε) ∧
      IsActualCentralStorage D₁ (Y₁ ε) (norm₁ ε))
    (hEv₂ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
      IsLaunchChartNormalization P D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsStoredRayGeometry D₂ (Y₂ ε) (norm₂ ε) ∧
      IsActualCentralStorage D₂ (Y₂ ε) (norm₂ ε))
    {rε_m δ_m R_m : ℝ} (hrε_m : 0 < rε_m) (hδ_m : 0 < δ_m) (h1R_m : 1 < R_m)
    {rε_inv δ_inv R_inv : ℝ} (hrε_inv : 0 < rε_inv) (hδ_inv : 0 < δ_inv) (h1R_inv : 1 < R_inv)
    {rε_s rPt_s R_z : ℝ} (hrε_s : 0 < rε_s) (hrPt_s : 0 < rPt_s) (h1R_z : 1 < R_z)
    (i j : K5Chart) (z₀ : P9Pt) (hz₀ : CompactModelSkyOverlap i j z₀)
    (hMosFi : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      ∀ z ∈ k5Tube δ_m R_m,
        storedMoser (Y₁ 0) i false z q = generationFlatToPhysical z q ∧
        storedMoser (Y₂ 0) i false z q = generationFlatToPhysical z q)
    (hJtildej : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) j true (generationFlatToPhysical u.2) q) (ball 0 rε_inv ×ˢ k5Tube δ_inv R_inv) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) j true (generationFlatToPhysical u.2) q) (ball 0 rε_inv ×ˢ k5Tube δ_inv R_inv) ∧
      ∀ z ∈ k5Tube δ_inv R_inv,
        storedMoser (Y₁ 0) j true (generationFlatToPhysical z) q = z q ∧
        storedMoser (Y₂ 0) j true (generationFlatToPhysical z) q = z q)
    (hSkyBj : ∀ q : Fin 5,
      let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        (skyBranch (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart j) (u.2 4, u.2 5)).1 q)
        (ball 0 rε_s ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        (skyBranch (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart j) (u.2 4, u.2 5)).1 q)
        (ball 0 rε_s ×ˢ U₆)) :
    ∃ r_z ρ_z : ℝ, D4b1Step6Nbhd P Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
      rε_m δ_m R_m rε_inv δ_inv R_inv rε_s rPt_s R_z i j z₀ r_z ρ_z := by
  let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
  have hU₆O : IsOpen U₆ := d4b1_isOpen_U6 rPt_s R_z
  let Um : Set P9Pt := k5Tube δ_m R_m
  let Uinv : Set P9Pt := k5Tube δ_inv R_inv
  have hUmO : IsOpen Um := d4b1_isOpen_k5Tube δ_m R_m
  have hUinvO : IsOpen Uinv := d4b1_isOpen_k5Tube δ_inv R_inv
  let w₀ : P9Pt := generationFlatToPhysical z₀
  let ci := P.physicalChart i; let cj := P.physicalChart j
  have hz₀_m : z₀ ∈ Um := ⟨by simpa [hz₀.1.1.1] using hδ_m, by simpa [hz₀.1.1.2.1] using hδ_m, by simpa [hz₀.1.1.2.2] using hδ_m,
    lt_of_le_of_lt hz₀.1.2.1 h1R_m, lt_of_le_of_lt hz₀.1.2.2 h1R_m⟩
  have htr_inv : k5Transition i j z₀ ∈ Uinv := ⟨by simpa [hz₀.2.2.1.1] using hδ_inv, by simpa [hz₀.2.2.1.2.1] using hδ_inv,
    by simpa [hz₀.2.2.1.2.2] using hδ_inv, lt_of_le_of_lt hz₀.2.2.2.1 h1R_inv, lt_of_le_of_lt hz₀.2.2.2.2 h1R_inv⟩
  have hbuf := d4b1_flat_to_phys_k5Transition_sky P hP i j z₀ hz₀
  have hbuf1 : physicalSkyOverlapBuffer A₁.chartRadius ci cj w₀ :=
    ⟨by rw [d4b1_flat_to_phys_sky_hitBase _ z₀ hz₀.1.1, norm_zero]; exact div_pos (hLT₁.1.self_of_nhds).1.1 (by norm_num),
     hbuf.1.2.1, hbuf.1.2.2.1, hbuf.1.2.2.2.1, hbuf.1.2.2.2.2.1, hbuf.1.2.2.2.2.2.1, hbuf.1.2.2.2.2.2.2⟩
  have hbuf2 : physicalSkyOverlapBuffer A₂.chartRadius ci cj w₀ :=
    ⟨by rw [d4b1_flat_to_phys_sky_hitBase _ z₀ hz₀.1.1, norm_zero]; exact div_pos (hLT₂.1.self_of_nhds).1.1 (by norm_num),
     hbuf.1.2.1, hbuf.1.2.2.1, hbuf.1.2.2.2.1, hbuf.1.2.2.2.2.1, hbuf.1.2.2.2.2.2.1, hbuf.1.2.2.2.2.2.2⟩
  have hpov1 := hPhysOv L₁.metric A₁.frame A₁.geodesic A₁.ambientRadius A₁.chartRadius A₁.velocityBound A₁.timeRadius
    P.physicalChart (fun ε => hitTransition (A₁.frame ε) (A₁.geodesic ε) A₁.timeRadius A₁.chartRadius P.physicalChart)
    (hLT₁.1.mono fun ε h => ⟨h.1, h.2.2⟩) i j w₀ hbuf1
  have hpov2 := hPhysOv L₂.metric A₂.frame A₂.geodesic A₂.ambientRadius A₂.chartRadius A₂.velocityBound A₂.timeRadius
    P.physicalChart (fun ε => hitTransition (A₂.frame ε) (A₂.geodesic ε) A₂.timeRadius A₂.chartRadius P.physicalChart)
    (hLT₂.1.mono fun ε h => ⟨h.1, h.2.2⟩) i j w₀ hbuf2
  let ψ₁ : ℂ × P9Pt → (Fin 6 → ℂ) := fun u =>
    let w := storedMoser (Y₁ u.1) i false u.2
    Fin.append (d4b1PointEquiv.symm (hitBase ci w)) ![rechartHitAngle ci.1 cj.1 (w 3), rechartHitAngle ci.2 cj.2 (w 4)]
  let ψ₂ : ℂ × P9Pt → (Fin 6 → ℂ) := fun u =>
    let w := storedMoser (Y₂ u.1) i false u.2
    Fin.append (d4b1PointEquiv.symm (hitBase ci w)) ![rechartHitAngle ci.1 cj.1 (w 3), rechartHitAngle ci.2 cj.2 (w 4)]
  have hM1_0 : storedMoser (Y₁ 0) i false z₀ = w₀ := funext fun q => ((hMosFi q).2.2 z₀ hz₀_m).1
  have hM2_0 : storedMoser (Y₂ 0) i false z₀ = w₀ := funext fun q => ((hMosFi q).2.2 z₀ hz₀_m).2
  have hM1a0 : AnalyticAt ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2) (0, z₀) :=
    d4b1_an_pi fun q => (hMosFi q).1 (0, z₀) ⟨Metric.mem_ball_self hrε_m, hz₀_m⟩
  have hM2a0 : AnalyticAt ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2) (0, z₀) :=
    d4b1_an_pi fun q => (hMosFi q).2.1 (0, z₀) ⟨Metric.mem_ball_self hrε_m, hz₀_m⟩
  have hψ1_an0 : AnalyticAt ℂ ψ₁ (0, z₀) := d4b1_an_pi fun s => Fin.addCases (m := 4) (n := 2)
    (fun k => by
      have e : (fun u => ψ₁ u (Fin.castAdd 2 k)) = fun u => d4b1PointEquiv.symm (hitBase ci (storedMoser (Y₁ u.1) i false u.2)) k :=
        funext fun u => Fin.append_left _ _ k
      rw [e]; exact d4b1_an_comp_of (d4b1_an_comp_of (d4b1_an_comp_of hM1a0 (hHitBase ci _))
        (d4b1PointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _)) (d4b1_an_proj k _))
    (fun b => by
      fin_cases b
      · change AnalyticAt ℂ (fun u => ψ₁ u (Fin.natAdd 4 (0 : Fin 2))) (0, z₀)
        have e : (fun u => ψ₁ u (Fin.natAdd 4 (0 : Fin 2))) = fun u => rechartHitAngle ci.1 cj.1 (storedMoser (Y₁ u.1) i false u.2 3) :=
          funext fun u => Fin.append_right _ _ (0 : Fin 2)
        rw [e]; exact d4b1_an_comp_of (d4b1_an_comp_of hM1a0 (d4b1_an_proj 3 _)) (hRechart ci.1 cj.1 _ (by intro h; rw [hM1_0]; exact hbuf.1.2.2.2.1 h))
      · change AnalyticAt ℂ (fun u => ψ₁ u (Fin.natAdd 4 (1 : Fin 2))) (0, z₀)
        have e : (fun u => ψ₁ u (Fin.natAdd 4 (1 : Fin 2))) = fun u => rechartHitAngle ci.2 cj.2 (storedMoser (Y₁ u.1) i false u.2 4) :=
          funext fun u => Fin.append_right _ _ (1 : Fin 2)
        rw [e]; exact d4b1_an_comp_of (d4b1_an_comp_of hM1a0 (d4b1_an_proj 4 _)) (hRechart ci.2 cj.2 _ (by intro h; rw [hM1_0]; exact hbuf.1.2.2.2.2.1 h))) s
  have hψ2_an0 : AnalyticAt ℂ ψ₂ (0, z₀) := d4b1_an_pi fun s => Fin.addCases (m := 4) (n := 2)
    (fun k => by
      have e : (fun u => ψ₂ u (Fin.castAdd 2 k)) = fun u => d4b1PointEquiv.symm (hitBase ci (storedMoser (Y₂ u.1) i false u.2)) k :=
        funext fun u => Fin.append_left _ _ k
      rw [e]; exact d4b1_an_comp_of (d4b1_an_comp_of (d4b1_an_comp_of hM2a0 (hHitBase ci _))
        (d4b1PointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _)) (d4b1_an_proj k _))
    (fun b => by
      fin_cases b
      · change AnalyticAt ℂ (fun u => ψ₂ u (Fin.natAdd 4 (0 : Fin 2))) (0, z₀)
        have e : (fun u => ψ₂ u (Fin.natAdd 4 (0 : Fin 2))) = fun u => rechartHitAngle ci.1 cj.1 (storedMoser (Y₂ u.1) i false u.2 3) :=
          funext fun u => Fin.append_right _ _ (0 : Fin 2)
        rw [e]; exact d4b1_an_comp_of (d4b1_an_comp_of hM2a0 (d4b1_an_proj 3 _)) (hRechart ci.1 cj.1 _ (by intro h; rw [hM2_0]; exact hbuf.1.2.2.2.1 h))
      · change AnalyticAt ℂ (fun u => ψ₂ u (Fin.natAdd 4 (1 : Fin 2))) (0, z₀)
        have e : (fun u => ψ₂ u (Fin.natAdd 4 (1 : Fin 2))) = fun u => rechartHitAngle ci.2 cj.2 (storedMoser (Y₂ u.1) i false u.2 4) :=
          funext fun u => Fin.append_right _ _ (1 : Fin 2)
        rw [e]; exact d4b1_an_comp_of (d4b1_an_comp_of hM2a0 (d4b1_an_proj 4 _)) (hRechart ci.2 cj.2 _ (by intro h; rw [hM2_0]; exact hbuf.1.2.2.2.2.1 h))) s
  have hψ0_in : ψ₁ (0, z₀) ∈ U₆ ∧ ψ₂ (0, z₀) ∈ U₆ := by
    have h0 : ψ₁ (0, z₀) = ψ₂ (0, z₀) := by simp only [ψ₁, ψ₂, hM1_0, hM2_0]
    have hψ1_in : ψ₁ (0, z₀) ∈ U₆ := by
      refine ⟨fun k => ?_, ?_, ?_⟩
      · simp only [ψ₁, hM1_0, w₀, Fin.append_left, d4b1_flat_to_phys_sky_hitBase ci z₀ hz₀.1.1, map_zero, Pi.zero_apply, norm_zero]; exact hrPt_s
      · have : ψ₁ (0, z₀) 4 = (rechartHitDirection ci cj w₀).1 := by simp only [ψ₁, hM1_0, rechartHitDirection]; exact Fin.append_right _ _ (0 : Fin 2)
        have h1 : (rechartHitDirection ci cj w₀).1 = -(k5Transition i j z₀ 2) := congrFun hbuf.2 3
        rw [this, h1, norm_neg]; exact lt_of_le_of_lt hz₀.2.2.2.1 h1R_z
      · have : ψ₁ (0, z₀) 5 = (rechartHitDirection ci cj w₀).2 := by simp only [ψ₁, hM1_0, rechartHitDirection]; exact Fin.append_right _ _ (1 : Fin 2)
        have h2 : (rechartHitDirection ci cj w₀).2 = -(k5Transition i j z₀ 4) := congrFun hbuf.2 4
        rw [this, h2, norm_neg]; exact lt_of_le_of_lt hz₀.2.2.2.2 h1R_z
    exact ⟨hψ1_in, h0 ▸ hψ1_in⟩
  let T₁ : ℂ × P9Pt → P9Pt := fun u => (generationPhysicalRay P Λ L₁ A₁ u.1).2.2.1 i j (storedMoser (Y₁ u.1) i false u.2)
  let T₂ : ℂ × P9Pt → P9Pt := fun u => (generationPhysicalRay P Λ L₂ A₂ u.1).2.2.1 i j (storedMoser (Y₂ u.1) i false u.2)
  have hM1c : Tendsto (fun u : ℂ × P9Pt => (u.1, storedMoser (Y₁ u.1) i false u.2)) (𝓝 ((0 : ℂ), z₀)) (𝓝 ((0 : ℂ), w₀)) := by
    rw [← hM1_0]; exact continuousAt_fst.prodMk hM1a0.continuousAt
  have hM2c : Tendsto (fun u : ℂ × P9Pt => (u.1, storedMoser (Y₂ u.1) i false u.2)) (𝓝 ((0 : ℂ), z₀)) (𝓝 ((0 : ℂ), w₀)) := by
    rw [← hM2_0]; exact continuousAt_fst.prodMk hM2a0.continuousAt
  have hT1_eq_ev : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      storedMoser (Y₁ u.1) i false u.2 ∈ (generationPhysicalRay P Λ L₁ A₁ u.1).2.1 i j ∧
      T₁ u = (skyBranch (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius
        (hitBase ci (storedMoser (Y₁ u.1) i false u.2)) cj (rechartHitDirection ci cj (storedMoser (Y₁ u.1) i false u.2))).1 :=
    hM1c.eventually hpov1
  have hT2_eq_ev : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      storedMoser (Y₂ u.1) i false u.2 ∈ (generationPhysicalRay P Λ L₂ A₂ u.1).2.1 i j ∧
      T₂ u = (skyBranch (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius
        (hitBase ci (storedMoser (Y₂ u.1) i false u.2)) cj (rechartHitDirection ci cj (storedMoser (Y₂ u.1) i false u.2))).1 :=
    hM2c.eventually hpov2
  have hT1_an0 : AnalyticAt ℂ T₁ (0, z₀) :=
    (d4b1_an_pi fun q => d4b1_an_comp_of (analyticAt_fst.prod hψ1_an0) ((hSkyBj q).1 (0, ψ₁ (0, z₀)) ⟨Metric.mem_ball_self hrε_s, hψ0_in.1⟩)).congr
      (hT1_eq_ev.mono fun u hu => by
        have hx : (fun idx => ψ₁ u (Fin.castAdd 2 (finProdFinEquiv idx))) = hitBase ci (storedMoser (Y₁ u.1) i false u.2) := by
          ext idx; simp [ψ₁, Fin.append_left, d4b1_pointEquiv_symm_apply]
        have h4 : ψ₁ u 4 = (rechartHitDirection ci cj (storedMoser (Y₁ u.1) i false u.2)).1 := Fin.append_right _ _ (0 : Fin 2)
        have h5 : ψ₁ u 5 = (rechartHitDirection ci cj (storedMoser (Y₁ u.1) i false u.2)).2 := Fin.append_right _ _ (1 : Fin 2)
        have hd : (ψ₁ u 4, ψ₁ u 5) = rechartHitDirection ci cj (storedMoser (Y₁ u.1) i false u.2) := Prod.ext h4 h5
        ext q; dsimp only; rw [hu.2, hx, hd])
  have hT2_an0 : AnalyticAt ℂ T₂ (0, z₀) :=
    (d4b1_an_pi fun q => d4b1_an_comp_of (analyticAt_fst.prod hψ2_an0) ((hSkyBj q).2 (0, ψ₂ (0, z₀)) ⟨Metric.mem_ball_self hrε_s, hψ0_in.2⟩)).congr
      (hT2_eq_ev.mono fun u hu => by
        have hx : (fun idx => ψ₂ u (Fin.castAdd 2 (finProdFinEquiv idx))) = hitBase ci (storedMoser (Y₂ u.1) i false u.2) := by
          ext idx; simp [ψ₂, Fin.append_left, d4b1_pointEquiv_symm_apply]
        have h4 : ψ₂ u 4 = (rechartHitDirection ci cj (storedMoser (Y₂ u.1) i false u.2)).1 := Fin.append_right _ _ (0 : Fin 2)
        have h5 : ψ₂ u 5 = (rechartHitDirection ci cj (storedMoser (Y₂ u.1) i false u.2)).2 := Fin.append_right _ _ (1 : Fin 2)
        have hd : (ψ₂ u 4, ψ₂ u 5) = rechartHitDirection ci cj (storedMoser (Y₂ u.1) i false u.2) := Prod.ext h4 h5
        ext q; dsimp only; rw [hu.2, hx, hd])
  have hT0_val : T₁ (0, z₀) = generationFlatToPhysical (k5Transition i j z₀) ∧ T₂ (0, z₀) = generationFlatToPhysical (k5Transition i j z₀) := by
    have h1 := (hT1_eq_ev.self_of_nhds).2; have h2 := (hT2_eq_ev.self_of_nhds).2
    rw [hM1_0, d4b1_flat_to_phys_sky_hitBase ci z₀ hz₀.1.1] at h1
    rw [hM2_0, d4b1_flat_to_phys_sky_hitBase ci z₀ hz₀.1.1] at h2
    rw [h1, hSkyCen (L₁.metric 0) (A₁.frame 0) (A₁.geodesic 0) A₁.ambientRadius A₁.chartRadius A₁.velocityBound A₁.timeRadius
      (hLT₁.1.self_of_nhds).1 cj _ hbuf.1.2.2.2.2.2.1 hbuf.1.2.2.2.2.2.2, hbuf.2]
    rw [h2, hSkyCen (L₂.metric 0) (A₂.frame 0) (A₂.geodesic 0) A₂.ambientRadius A₂.chartRadius A₂.velocityBound A₂.timeRadius
      (hLT₂.1.self_of_nhds).1 cj _ hbuf.1.2.2.2.2.2.1 hbuf.1.2.2.2.2.2.2, hbuf.2]
    exact ⟨rfl, rfl⟩
  have hseed1 : ∀ᶠ ε in 𝓝 (0 : ℂ), z₀ ∈ (norm₁ ε).2.1 i j :=
    hEv₁.mono fun ε h => (h.2.2.2.2.2.2.2.2.2 i j z₀ ⟨⟨hz₀.1.1, lt_of_le_of_lt hz₀.1.2.1 hDom₁.2.1, lt_of_le_of_lt hz₀.1.2.2 hDom₁.2.1⟩,
      hz₀.2.1, ⟨hz₀.2.2.1, lt_of_le_of_lt hz₀.2.2.2.1 hDom₁.2.1, lt_of_le_of_lt hz₀.2.2.2.2 hDom₁.2.1⟩⟩).1
  have hseed2 : ∀ᶠ ε in 𝓝 (0 : ℂ), z₀ ∈ (norm₂ ε).2.1 i j :=
    hEv₂.mono fun ε h => (h.2.2.2.2.2.2.2.2.2 i j z₀ ⟨⟨hz₀.1.1, lt_of_le_of_lt hz₀.1.2.1 hDom₂.2.1, lt_of_le_of_lt hz₀.1.2.2 hDom₂.2.1⟩,
      hz₀.2.1, ⟨hz₀.2.2.1, lt_of_le_of_lt hz₀.2.2.2.1 hDom₂.2.1, lt_of_le_of_lt hz₀.2.2.2.2 hDom₂.2.1⟩⟩).1
  have hsov1 := hStoredOv Set.univ (0 : GenerationParam 0) trivial 0 le_rfl P D₁ (fun _ => Y₁)
    (generationPhysicalRay P Λ L₁ A₁) norm₁ hDom₁ hAn₁ hCen₁ (hEv₁.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    i j z₀ hz₀ hseed1 (hT1_eq_ev.mono fun _ h => h.1) hT0_val.1 hT1_an0
  have hsov2 := hStoredOv Set.univ (0 : GenerationParam 0) trivial 0 le_rfl P D₂ (fun _ => Y₂)
    (generationPhysicalRay P Λ L₂ A₂) norm₂ hDom₂ hAn₂ hCen₂ (hEv₂.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    i j z₀ hz₀ hseed2 (hT2_eq_ev.mono fun _ h => h.1) hT0_val.2 hT2_an0
  have hfp_an : ∀ w : P9Pt, AnalyticAt ℂ generationFlatFromPhysical w := fun w => d4b1_an_pi fun s => by
    fin_cases s <;> dsimp only
    · show AnalyticAt ℂ (fun y : P9Pt => y 2 - y 4 * y 0) w; exact d4b1_an_sub (d4b1_an_proj 2 w) (d4b1_an_mul (d4b1_an_proj 4 w) (d4b1_an_proj 0 w))
    · show AnalyticAt ℂ (fun y : P9Pt => y 1) w; exact d4b1_an_proj 1 w
    · show AnalyticAt ℂ (fun y : P9Pt => -y 3) w; exact d4b1_an_neg (d4b1_an_proj 3 w)
    · show AnalyticAt ℂ (fun y : P9Pt => -y 0) w; exact d4b1_an_neg (d4b1_an_proj 0 w)
    · show AnalyticAt ℂ (fun y : P9Pt => -y 4) w; exact d4b1_an_neg (d4b1_an_proj 4 w)
  have hT1_inv : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), generationFlatFromPhysical (T₁ u) ∈ Uinv :=
    (d4b1_an_comp_of hT1_an0 (hfp_an (T₁ (0, z₀)))).continuousAt.preimage_mem_nhds
      (hUinvO.mem_nhds (by rw [hT0_val.1, (d4b1_flat_to_from_phys _).1]; exact htr_inv))
  have hT2_inv : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), generationFlatFromPhysical (T₂ u) ∈ Uinv :=
    (d4b1_an_comp_of hT2_an0 (hfp_an (T₂ (0, z₀)))).continuousAt.preimage_mem_nhds
      (hUinvO.mem_nhds (by rw [hT0_val.2, (d4b1_flat_to_from_phys _).1]; exact htr_inv))
  have hT_inv_ev := hT1_inv.and hT2_inv
  have htr_m : k5Transition i j z₀ ∈ Um := ⟨by simpa [hz₀.2.2.1.1] using hδ_m, by simpa [hz₀.2.2.1.2.1] using hδ_m,
    by simpa [hz₀.2.2.1.2.2] using hδ_m, lt_of_le_of_lt hz₀.2.2.2.1 h1R_m, lt_of_le_of_lt hz₀.2.2.2.2 h1R_m⟩
  have hJm_ev : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      storedMoser (Y₁ u.1) j true (T₁ u) ∈ Um ∧ storedMoser (Y₂ u.1) j true (T₂ u) ∈ Um := by
    have hJ1_c : ContinuousAt (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) j true (generationFlatToPhysical (generationFlatFromPhysical (T₁ u)))) (0, z₀) :=
      (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_comp_of hT1_an0 (hfp_an (T₁ (0, z₀)))))
        (d4b1_an_pi fun q => (hJtildej q).1 (0, generationFlatFromPhysical (T₁ (0, z₀)))
          ⟨Metric.mem_ball_self hrε_inv, by rw [hT0_val.1, (d4b1_flat_to_from_phys _).1]; exact htr_inv⟩)).continuousAt
    have hJ2_c : ContinuousAt (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) j true (generationFlatToPhysical (generationFlatFromPhysical (T₂ u)))) (0, z₀) :=
      (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_comp_of hT2_an0 (hfp_an (T₂ (0, z₀)))))
        (d4b1_an_pi fun q => (hJtildej q).2.1 (0, generationFlatFromPhysical (T₂ (0, z₀)))
          ⟨Metric.mem_ball_self hrε_inv, by rw [hT0_val.2, (d4b1_flat_to_from_phys _).1]; exact htr_inv⟩)).continuousAt
    have hv1 : storedMoser (Y₁ 0) j true (generationFlatToPhysical (generationFlatFromPhysical (T₁ (0, z₀)))) = k5Transition i j z₀ := by
      rw [hT0_val.1, (d4b1_flat_to_from_phys _).1]; exact funext fun q => ((hJtildej q).2.2 _ htr_inv).1
    have hv2 : storedMoser (Y₂ 0) j true (generationFlatToPhysical (generationFlatFromPhysical (T₂ (0, z₀)))) = k5Transition i j z₀ := by
      rw [hT0_val.2, (d4b1_flat_to_from_phys _).1]; exact funext fun q => ((hJtildej q).2.2 _ htr_inv).2
    exact Filter.Eventually.mono (Filter.Eventually.and (hJ1_c.preimage_mem_nhds (hUmO.mem_nhds (by dsimp only; rw [hv1]; exact htr_m)))
      (hJ2_c.preimage_mem_nhds (hUmO.mem_nhds (by dsimp only; rw [hv2]; exact htr_m)))) fun u hu => by
        simpa only [(d4b1_flat_to_from_phys _).2] using hu
  have hψ_mem : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ψ₁ u ∈ U₆ ∧ ψ₂ u ∈ U₆ :=
    Filter.Eventually.and (hψ1_an0.continuousAt.preimage_mem_nhds (hU₆O.mem_nhds hψ0_in.1))
      (hψ2_an0.continuousAt.preimage_mem_nhds (hU₆O.mem_nhds hψ0_in.2))
  have hM_ne3 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ci.1 ≠ cj.1 → storedMoser (Y₁ u.1) i false u.2 3 ≠ 0 ∧ storedMoser (Y₂ u.1) i false u.2 3 ≠ 0 := by
    by_cases hne : ci.1 ≠ cj.1
    · exact (((d4b1_an_comp_of hM1a0 (d4b1_an_proj 3 _)).continuousAt.eventually_ne (by dsimp only; rw [hM1_0]; exact hbuf.1.2.2.2.1 hne)).and
        ((d4b1_an_comp_of hM2a0 (d4b1_an_proj 3 _)).continuousAt.eventually_ne (by dsimp only; rw [hM2_0]; exact hbuf.1.2.2.2.1 hne))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => False.elim (hne h)
  have hM_ne4 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ci.2 ≠ cj.2 → storedMoser (Y₁ u.1) i false u.2 4 ≠ 0 ∧ storedMoser (Y₂ u.1) i false u.2 4 ≠ 0 := by
    by_cases hne : ci.2 ≠ cj.2
    · exact (((d4b1_an_comp_of hM1a0 (d4b1_an_proj 4 _)).continuousAt.eventually_ne (by dsimp only; rw [hM1_0]; exact hbuf.1.2.2.2.2.1 hne)).and
        ((d4b1_an_comp_of hM2a0 (d4b1_an_proj 4 _)).continuousAt.eventually_ne (by dsimp only; rw [hM2_0]; exact hbuf.1.2.2.2.2.1 hne))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => False.elim (hne h)
  have hψw0_in : Fin.append (d4b1PointEquiv.symm (hitBase ci w₀))
      ![rechartHitAngle ci.1 cj.1 (w₀ 3), rechartHitAngle ci.2 cj.2 (w₀ 4)] ∈ U₆ := by
    simpa only [ψ₁, hM1_0] using hψ0_in.1
  have hphys_diff : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      DifferentiableAt ℂ (hitTransition (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius P.physicalChart i j) (storedMoser (Y₁ u.1) i false u.2) ∧
      DifferentiableAt ℂ (hitTransition (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius P.physicalChart i j) (storedMoser (Y₂ u.1) i false u.2) :=
    (hM1c.eventually (d4b1_step6_phys_diff hRechart hHitBase P A₁ hrε_s i j w₀ hbuf.1.2.2.2.1 hbuf.1.2.2.2.2.1 hψw0_in
      (fun q => (hSkyBj q).1) (hpov1.mono fun _ h => h.2))).and
    (hM2c.eventually (d4b1_step6_phys_diff hRechart hHitBase P A₂ hrε_s i j w₀ hbuf.1.2.2.2.1 hbuf.1.2.2.2.2.1 hψw0_in
      (fun q => (hSkyBj q).2) (hpov2.mono fun _ h => h.2)))
  have hUm_ev : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), u.2 ∈ Um :=
    continuous_snd.continuousAt.preimage_mem_nhds (hUmO.mem_nhds hz₀_m)
  have hEv_ev : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      (IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ u.1)) D₁ (Y₁ u.1) ∧
       IsLaunchChartNormalization P D₁ (Y₁ u.1) (generationPhysicalRay P Λ L₁ A₁ u.1) (norm₁ u.1) ∧
       IsStoredRayGeometry D₁ (Y₁ u.1) (norm₁ u.1) ∧
       IsActualCentralStorage D₁ (Y₁ u.1) (norm₁ u.1)) ∧
      (IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ u.1)) D₂ (Y₂ u.1) ∧
       IsLaunchChartNormalization P D₂ (Y₂ u.1) (generationPhysicalRay P Λ L₂ A₂ u.1) (norm₂ u.1) ∧
       IsStoredRayGeometry D₂ (Y₂ u.1) (norm₂ u.1) ∧
       IsActualCentralStorage D₂ (Y₂ u.1) (norm₂ u.1)) ∧
      (IsHitFlowData (L₁.metric u.1) (A₁.frame u.1) (A₁.geodesic u.1) A₁.ambientRadius A₁.chartRadius A₁.velocityBound A₁.timeRadius ∧
       IsHitTransition (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius P.physicalChart
         (hitTransition (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius P.physicalChart)) ∧
      (IsHitFlowData (L₂.metric u.1) (A₂.frame u.1) (A₂.geodesic u.1) A₂.ambientRadius A₂.chartRadius A₂.velocityBound A₂.timeRadius ∧
       IsHitTransition (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius P.physicalChart
         (hitTransition (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius P.physicalChart)) :=
    (continuous_fst.continuousAt (x := ((0 : ℂ), z₀))).eventually
      (hEv₁.and (hEv₂.and ((hLT₁.1.mono fun _ h => And.intro h.1 h.2.2).and (hLT₂.1.mono fun _ h => And.intro h.1 h.2.2))))
  have hall : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      u.2 ∈ Um ∧ (ψ₁ u ∈ U₆ ∧ ψ₂ u ∈ U₆) ∧
      (T₁ u = (skyBranch (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius
        (hitBase ci (storedMoser (Y₁ u.1) i false u.2)) cj (rechartHitDirection ci cj (storedMoser (Y₁ u.1) i false u.2))).1 ∧
       T₂ u = (skyBranch (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius
        (hitBase ci (storedMoser (Y₂ u.1) i false u.2)) cj (rechartHitDirection ci cj (storedMoser (Y₂ u.1) i false u.2))).1) ∧
      (generationFlatFromPhysical (T₁ u) ∈ Uinv ∧ generationFlatFromPhysical (T₂ u) ∈ Uinv) ∧
      ((u.2 ∈ (norm₁ u.1).2.1 i j ∧ u.2 ∈ bufferedConjugatedOverlap D₁ (Y₁ u.1) (generationPhysicalRay P Λ L₁ A₁ u.1) i j) ∧
       (u.2 ∈ (norm₂ u.1).2.1 i j ∧ u.2 ∈ bufferedConjugatedOverlap D₂ (Y₂ u.1) (generationPhysicalRay P Λ L₂ A₂ u.1) i j)) ∧
      (ci.1 ≠ cj.1 → storedMoser (Y₁ u.1) i false u.2 3 ≠ 0 ∧ storedMoser (Y₂ u.1) i false u.2 3 ≠ 0) ∧
      (ci.2 ≠ cj.2 → storedMoser (Y₁ u.1) i false u.2 4 ≠ 0 ∧ storedMoser (Y₂ u.1) i false u.2 4 ≠ 0) ∧
      (DifferentiableAt ℂ (hitTransition (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius P.physicalChart i j) (storedMoser (Y₁ u.1) i false u.2) ∧
       DifferentiableAt ℂ (hitTransition (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius P.physicalChart i j) (storedMoser (Y₂ u.1) i false u.2)) ∧
      (storedMoser (Y₁ u.1) j true (T₁ u) ∈ Um ∧ storedMoser (Y₂ u.1) j true (T₂ u) ∈ Um) ∧
      ((IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ u.1)) D₁ (Y₁ u.1) ∧
        IsLaunchChartNormalization P D₁ (Y₁ u.1) (generationPhysicalRay P Λ L₁ A₁ u.1) (norm₁ u.1) ∧
        IsStoredRayGeometry D₁ (Y₁ u.1) (norm₁ u.1) ∧
        IsActualCentralStorage D₁ (Y₁ u.1) (norm₁ u.1)) ∧
       (IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ u.1)) D₂ (Y₂ u.1) ∧
        IsLaunchChartNormalization P D₂ (Y₂ u.1) (generationPhysicalRay P Λ L₂ A₂ u.1) (norm₂ u.1) ∧
        IsStoredRayGeometry D₂ (Y₂ u.1) (norm₂ u.1) ∧
        IsActualCentralStorage D₂ (Y₂ u.1) (norm₂ u.1)) ∧
       (IsHitFlowData (L₁.metric u.1) (A₁.frame u.1) (A₁.geodesic u.1) A₁.ambientRadius A₁.chartRadius A₁.velocityBound A₁.timeRadius ∧
        IsHitTransition (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius P.physicalChart
          (hitTransition (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius P.physicalChart)) ∧
       (IsHitFlowData (L₂.metric u.1) (A₂.frame u.1) (A₂.geodesic u.1) A₂.ambientRadius A₂.chartRadius A₂.velocityBound A₂.timeRadius ∧
        IsHitTransition (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius P.physicalChart
          (hitTransition (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius P.physicalChart))) := by
    filter_upwards [hUm_ev, hψ_mem, hT1_eq_ev, hT2_eq_ev, hT_inv_ev, hsov1, hsov2, hM_ne3, hM_ne4, hphys_diff, hJm_ev, hEv_ev]
      with u h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨h1, h2, ⟨h3.2, h4.2⟩, h5, ⟨h6, h7⟩, h8, h9, h10, h11, h12⟩
  obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff_ball.mp hall
  let r_z := min η (min rε_m (min rε_inv rε_s))
  have hr_z : 0 < r_z := lt_min hη (lt_min hrε_m (lt_min hrε_inv hrε_s))
  have hsub : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ ball z₀ η, u ∈ ball ((0 : ℂ), z₀) η := fun u hu => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_left _ _), Metric.mem_ball.mp hu.2⟩
  exact ⟨r_z, η, {
    hr_z := hr_z
    hρ_z := hη
    hr_m := le_trans (min_le_right _ _) (min_le_left _ _)
    hr_inv := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    hr_s := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    hBz_subm := fun z hz => (hηb (0, z) (hsub (0, z) ⟨Metric.mem_ball_self hr_z, hz⟩)).1
    hψ_mem := fun u hu => (hηb u (hsub u hu)).2.1
    hT_eq := fun u hu => (hηb u (hsub u hu)).2.2.1
    hT_inv := fun u hu => (hηb u (hsub u hu)).2.2.2.1
    hsov := fun u hu => (hηb u (hsub u hu)).2.2.2.2.1
    hM_ne3 := fun u hu => (hηb u (hsub u hu)).2.2.2.2.2.1
    hM_ne4 := fun u hu => (hηb u (hsub u hu)).2.2.2.2.2.2.1
    hphys_diff := fun u hu => (hηb u (hsub u hu)).2.2.2.2.2.2.2.1
    hJm_ev := fun u hu => (hηb u (hsub u hu)).2.2.2.2.2.2.2.2.1
    hEv_on := fun u hu => (hηb u (hsub u hu)).2.2.2.2.2.2.2.2.2 }⟩

private def d4b1Step6Psi (P : GenerationPresentation) (Y : ℂ → StoredRayTuple ℂ)
    (i j : K5Chart) (u : ℂ × P9Pt) : Fin 6 → ℂ :=
  let ci := P.physicalChart i; let cj := P.physicalChart j
  let w := storedMoser (Y u.1) i false u.2
  Fin.append (d4b1PointEquiv.symm (hitBase ci w))
    ![rechartHitAngle ci.1 cj.1 (w 3), rechartHitAngle ci.2 cj.2 (w 4)]

private theorem d4b1_step6_psi_props
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {N d d_m : ℕ} (hdm : d + 1 + 2 * N ≤ d_m)
    (P : GenerationPresentation) (Λ : ℂ) (D₁ D₂ : GenerationDomains)
    (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
    (norm₁ norm₂ : ℂ → RayTuple K5Chart) (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    {rε_m δ_m R_m rε_inv δ_inv R_inv rε_s rPt_s R_z r_z ρ_z : ℝ}
    (i j : K5Chart) (z₀ : P9Pt)
    (hBox : D4b1Step6Nbhd P Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
      rε_m δ_m R_m rε_inv δ_inv R_inv rε_s rPt_s R_z i j z₀ r_z ρ_z)
    (hMosFi : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      (∀ z ∈ k5Tube δ_m R_m,
        storedMoser (Y₁ 0) i false z q = generationFlatToPhysical z q ∧
        storedMoser (Y₂ 0) i false z q = generationFlatToPhysical z q) ∧
      D4b1JetEq k5NormalIdx (k5Tube δ_m R_m) N d_m
        (fun u => storedMoser (Y₁ u.1) i false u.2 q)
        (fun u => storedMoser (Y₂ u.1) i false u.2 q)) :
    ∀ s : Fin 6,
      AnalyticOnNhd ℂ (fun u => d4b1Step6Psi P Y₁ i j u s) (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
      AnalyticOnNhd ℂ (fun u => d4b1Step6Psi P Y₂ i j u s) (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
      D4b1JetEq k5NormalIdx (ball z₀ ρ_z) N (d + 1 + 2 * N)
        (fun u => d4b1Step6Psi P Y₁ i j u s) (fun u => d4b1Step6Psi P Y₂ i j u s) := by
  let Bz : Set P9Pt := ball z₀ ρ_z
  let Um : Set P9Pt := k5Tube δ_m R_m
  have hBzO : IsOpen Bz := isOpen_ball
  have hUmO : IsOpen Um := d4b1_isOpen_k5Tube δ_m R_m
  let ci := P.physicalChart i; let cj := P.physicalChart j
  have hM_bz : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 r_z ×ˢ Bz) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 r_z ×ˢ Bz) ∧
      D4b1JetEq k5NormalIdx Bz N (d + 1 + 2 * N)
        (fun u => storedMoser (Y₁ u.1) i false u.2 q) (fun u => storedMoser (Y₂ u.1) i false u.2 q) := fun q =>
    ⟨fun u hu => (hMosFi q).1 u ⟨Metric.ball_subset_ball hBox.hr_m hu.1, hBox.hBz_subm hu.2⟩,
     fun u hu => (hMosFi q).2.1 u ⟨Metric.ball_subset_ball hBox.hr_m hu.1, hBox.hBz_subm hu.2⟩,
     d4b1_jet_restrict hId hUmO hBzO hBox.hBz_subm (d4b1_jet_mono hCalc hUmO hdm (hMosFi q).2.2.2)⟩
  intro s
  exact Fin.addCases (m := 4) (n := 2)
    (fun k => by
      have e1 : (fun u => d4b1Step6Psi P Y₁ i j u (Fin.castAdd 2 k)) = fun u => hitBase ci (storedMoser (Y₁ u.1) i false u.2) (finProdFinEquiv.symm k) :=
        funext fun u => by simp [d4b1Step6Psi, ci, Fin.append_left, d4b1_pointEquiv_symm_apply]
      have e2 : (fun u => d4b1Step6Psi P Y₂ i j u (Fin.castAdd 2 k)) = fun u => hitBase ci (storedMoser (Y₂ u.1) i false u.2) (finProdFinEquiv.symm k) :=
        funext fun u => by simp [d4b1Step6Psi, ci, Fin.append_left, d4b1_pointEquiv_symm_apply]
      rw [e1, e2]; unfold hitBase; split_ifs
      · exact ⟨analyticOnNhd_const, analyticOnNhd_const, fun l _ => by simpa [ampTaylorCoeff] using d4b1_ideal_zero hBzO _⟩
      · exact hM_bz 0
      · exact hM_bz 1
      · exact hM_bz 2)
    (fun b => by
      fin_cases b
      · change AnalyticOnNhd ℂ (fun u => d4b1Step6Psi P Y₁ i j u (Fin.natAdd 4 (0 : Fin 2))) _ ∧
          AnalyticOnNhd ℂ (fun u => d4b1Step6Psi P Y₂ i j u (Fin.natAdd 4 (0 : Fin 2))) _ ∧
          D4b1JetEq k5NormalIdx Bz N (d + 1 + 2 * N)
            (fun u => d4b1Step6Psi P Y₁ i j u (Fin.natAdd 4 (0 : Fin 2)))
            (fun u => d4b1Step6Psi P Y₂ i j u (Fin.natAdd 4 (0 : Fin 2)))
        have e1 : (fun u => d4b1Step6Psi P Y₁ i j u (Fin.natAdd 4 (0 : Fin 2))) = fun u => rechartHitAngle ci.1 cj.1 (storedMoser (Y₁ u.1) i false u.2 3) :=
          funext fun u => by dsimp only [d4b1Step6Psi, ci, cj]; exact Fin.append_right _ _ (0 : Fin 2)
        have e2 : (fun u => d4b1Step6Psi P Y₂ i j u (Fin.natAdd 4 (0 : Fin 2))) = fun u => rechartHitAngle ci.1 cj.1 (storedMoser (Y₂ u.1) i false u.2 3) :=
          funext fun u => by dsimp only [d4b1Step6Psi, ci, cj]; exact Fin.append_right _ _ (0 : Fin 2)
        rw [e1, e2]; unfold rechartHitAngle; split_ifs with heq
        · exact hM_bz 3
        · exact ⟨fun u hu => d4b1_an_inv ((hM_bz 3).1 u hu) (hBox.hM_ne3 u hu heq).1,
            fun u hu => d4b1_an_inv ((hM_bz 3).2.1 u hu) (hBox.hM_ne3 u hu heq).2,
            (hEng.1 5 k5NormalIdx Bz r_z N (d + 1 + 2 * N) hBzO hBox.hr_z).2.1 _ _ (hM_bz 3).1 (hM_bz 3).2.1
              (fun z hz => ⟨(hBox.hM_ne3 (0, z) ⟨Metric.mem_ball_self hBox.hr_z, hz⟩ heq).1,
                by rw [((hMosFi 3).2.2.1 z (hBox.hBz_subm hz)).1, ((hMosFi 3).2.2.1 z (hBox.hBz_subm hz)).2]⟩) (hM_bz 3).2.2⟩
      · change AnalyticOnNhd ℂ (fun u => d4b1Step6Psi P Y₁ i j u (Fin.natAdd 4 (1 : Fin 2))) _ ∧
          AnalyticOnNhd ℂ (fun u => d4b1Step6Psi P Y₂ i j u (Fin.natAdd 4 (1 : Fin 2))) _ ∧
          D4b1JetEq k5NormalIdx Bz N (d + 1 + 2 * N)
            (fun u => d4b1Step6Psi P Y₁ i j u (Fin.natAdd 4 (1 : Fin 2)))
            (fun u => d4b1Step6Psi P Y₂ i j u (Fin.natAdd 4 (1 : Fin 2)))
        have e1 : (fun u => d4b1Step6Psi P Y₁ i j u (Fin.natAdd 4 (1 : Fin 2))) = fun u => rechartHitAngle ci.2 cj.2 (storedMoser (Y₁ u.1) i false u.2 4) :=
          funext fun u => by dsimp only [d4b1Step6Psi, ci, cj]; exact Fin.append_right _ _ (1 : Fin 2)
        have e2 : (fun u => d4b1Step6Psi P Y₂ i j u (Fin.natAdd 4 (1 : Fin 2))) = fun u => rechartHitAngle ci.2 cj.2 (storedMoser (Y₂ u.1) i false u.2 4) :=
          funext fun u => by dsimp only [d4b1Step6Psi, ci, cj]; exact Fin.append_right _ _ (1 : Fin 2)
        rw [e1, e2]; unfold rechartHitAngle; split_ifs with heq
        · exact hM_bz 4
        · exact ⟨fun u hu => d4b1_an_inv ((hM_bz 4).1 u hu) (hBox.hM_ne4 u hu heq).1,
            fun u hu => d4b1_an_inv ((hM_bz 4).2.1 u hu) (hBox.hM_ne4 u hu heq).2,
            (hEng.1 5 k5NormalIdx Bz r_z N (d + 1 + 2 * N) hBzO hBox.hr_z).2.1 _ _ (hM_bz 4).1 (hM_bz 4).2.1
              (fun z hz => ⟨(hBox.hM_ne4 (0, z) ⟨Metric.mem_ball_self hBox.hr_z, hz⟩ heq).1,
                by rw [((hMosFi 4).2.2.1 z (hBox.hBz_subm hz)).1, ((hMosFi 4).2.2.1 z (hBox.hBz_subm hz)).2]⟩) (hM_bz 4).2.2⟩) s

private theorem d4b1_step6_T_compose
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {N d d_sky : ℕ} (hdsky : d + 1 + 2 * N ≤ d_sky)
    {r_z ρ_z rε_s rPt_s R_z : ℝ} (hr_z : 0 < r_z) (hr_s : r_z ≤ rε_s)
    (z₀ : P9Pt)
    (ψ₁ ψ₂ : ℂ × P9Pt → (Fin 6 → ℂ))
    (S₁ S₂ : ℂ × (Fin 6 → ℂ) → ℂ)
    (T₁q T₂q : ℂ × P9Pt → ℂ)
    (hψ_an1 : ∀ s : Fin 6, AnalyticOnNhd ℂ (fun u => ψ₁ u s) (ball 0 r_z ×ˢ ball z₀ ρ_z))
    (hψ_an2 : ∀ s : Fin 6, AnalyticOnNhd ℂ (fun u => ψ₂ u s) (ball 0 r_z ×ˢ ball z₀ ρ_z))
    (hψ_jet : ∀ s : Fin 6, D4b1JetEq k5NormalIdx (ball z₀ ρ_z) N (d + 1 + 2 * N)
      (fun u => ψ₁ u s) (fun u => ψ₂ u s))
    (hψ_mem : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ ball z₀ ρ_z,
      ψ₁ u ∈ ({w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}) ∧
      ψ₂ u ∈ ({w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}))
    (hψ0_eq : ∀ z ∈ ball z₀ ρ_z, ψ₁ (0, z) = ψ₂ (0, z))
    (hψ0_sky : ∀ z ∈ ball z₀ ρ_z, (∀ s ∈ k5NormalIdx, z s = 0) →
      ∀ k ∈ ({0, 1, 2, 3} : Finset (Fin 6)), ψ₁ (0, z) k = 0)
    (hS1 : AnalyticOnNhd ℂ S₁ (ball 0 rε_s ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}))
    (hS2 : AnalyticOnNhd ℂ S₂ (ball 0 rε_s ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}))
    (hS0 : ∀ w ∈ ({w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}), S₁ (0, w) = S₂ (0, w))
    (hSjet : D4b1JetEq ({0, 1, 2, 3} : Finset (Fin 6))
      {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z} N d_sky S₁ S₂)
    (hEq1 : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ ball z₀ ρ_z, T₁q u = S₁ (u.1, ψ₁ u))
    (hEq2 : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ ball z₀ ρ_z, T₂q u = S₂ (u.1, ψ₂ u)) :
    AnalyticOnNhd ℂ T₁q (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
    AnalyticOnNhd ℂ T₂q (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
    (∀ z ∈ ball z₀ ρ_z, T₁q (0, z) = T₂q (0, z)) ∧
    D4b1JetEq k5NormalIdx (ball z₀ ρ_z) N (d + 1 + N) T₁q T₂q := by
  let Bz : Set P9Pt := ball z₀ ρ_z
  let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
  have hBzO : IsOpen Bz := isOpen_ball
  have hU₆O : IsOpen U₆ := d4b1_isOpen_U6 rPt_s R_z
  have hc := hEng.2.2.1.2 5 6 k5NormalIdx ({0, 1, 2, 3} : Finset (Fin 6)) Bz U₆ r_z N (d + 1 + 2 * N) ψ₁ ψ₂ S₁ S₂
    hBzO hU₆O hr_z (by omega) hψ_an1 hψ_an2 hψ_mem hψ0_eq hψ0_sky hψ_jet
    (fun u hu => hS1 u ⟨Metric.ball_subset_ball hr_s hu.1, hu.2⟩)
    (fun u hu => hS2 u ⟨Metric.ball_subset_ball hr_s hu.1, hu.2⟩)
    (d4b1_jet_mono hCalc hU₆O hdsky hSjet)
  have hc' : D4b1JetEq k5NormalIdx Bz N (d + 1 + N) (fun u => S₁ (u.1, ψ₁ u)) (fun u => S₂ (u.1, ψ₂ u)) :=
    d4b1_jet_mono hCalc hBzO (K₁ := d + 1 + N) (K₂ := d + 1 + 2 * N - N) (by omega) hc
  refine ⟨fun u hu => (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_pi fun s => hψ_an1 s u hu))
      (hS1 (u.1, ψ₁ u) ⟨Metric.ball_subset_ball hr_s hu.1, (hψ_mem u hu).1⟩)).congr
      (Filter.Eventually.mono ((isOpen_ball.prod hBzO).mem_nhds hu) fun v hv => (hEq1 v hv).symm),
    fun u hu => (d4b1_an_comp_of (analyticAt_fst.prod (d4b1_an_pi fun s => hψ_an2 s u hu))
      (hS2 (u.1, ψ₂ u) ⟨Metric.ball_subset_ball hr_s hu.1, (hψ_mem u hu).2⟩)).congr
      (Filter.Eventually.mono ((isOpen_ball.prod hBzO).mem_nhds hu) fun v hv => (hEq2 v hv).symm),
    fun z hz => by
      rw [hEq1 (0, z) ⟨Metric.mem_ball_self hr_z, hz⟩, hEq2 (0, z) ⟨Metric.mem_ball_self hr_z, hz⟩, ← hψ0_eq z hz]
      exact hS0 (ψ₁ (0, z)) (hψ_mem (0, z) ⟨Metric.mem_ball_self hr_z, hz⟩).1,
    fun l hl => (hId 5 k5NormalIdx Bz hBzO).2.2.2.2.2.2.2.2.2.1 _ _ _
      (hc' l hl) fun z hz =>
        d4b1_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hr_z)) fun ε hε =>
          congrArg₂ (fun a b : ℂ => a - b) (hEq1 (ε, z) ⟨hε, hz⟩).symm (hEq2 (ε, z) ⟨hε, hz⟩).symm) l⟩

private theorem d4b1_step6_T_props
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {N d d_m d_sky : ℕ} (hdm : d + 1 + 2 * N ≤ d_m) (hdsky : d + 1 + 2 * N ≤ d_sky)
    (P : GenerationPresentation) (Λ : ℂ) (D₁ D₂ : GenerationDomains)
    (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
    (norm₁ norm₂ : ℂ → RayTuple K5Chart) (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    {rε_m δ_m R_m rε_inv δ_inv R_inv rε_s rPt_s R_z r_z ρ_z : ℝ}
    (i j : K5Chart) (z₀ : P9Pt)
    (hBox : D4b1Step6Nbhd P Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
      rε_m δ_m R_m rε_inv δ_inv R_inv rε_s rPt_s R_z i j z₀ r_z ρ_z)
    (hMosFi : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      (∀ z ∈ k5Tube δ_m R_m,
        storedMoser (Y₁ 0) i false z q = generationFlatToPhysical z q ∧
        storedMoser (Y₂ 0) i false z q = generationFlatToPhysical z q) ∧
      D4b1JetEq k5NormalIdx (k5Tube δ_m R_m) N d_m
        (fun u => storedMoser (Y₁ u.1) i false u.2 q)
        (fun u => storedMoser (Y₂ u.1) i false u.2 q))
    (hSkyBj : ∀ q : Fin 5,
      let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        (skyBranch (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart j) (u.2 4, u.2 5)).1 q)
        (ball 0 rε_s ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        (skyBranch (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart j) (u.2 4, u.2 5)).1 q)
        (ball 0 rε_s ×ˢ U₆) ∧
      (∀ w ∈ U₆,
        (skyBranch (A₁.frame 0) (A₁.geodesic 0) A₁.timeRadius A₁.chartRadius
          (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart j) (w 4, w 5)).1 q =
        (skyBranch (A₂.frame 0) (A₂.geodesic 0) A₂.timeRadius A₂.chartRadius
          (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart j) (w 4, w 5)).1 q) ∧
      D4b1JetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N d_sky
        (fun u => (skyBranch (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart j) (u.2 4, u.2 5)).1 q)
        (fun u => (skyBranch (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart j) (u.2 4, u.2 5)).1 q)) :
    ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => (generationPhysicalRay P Λ L₁ A₁ u.1).2.2.1 i j (storedMoser (Y₁ u.1) i false u.2) q) (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => (generationPhysicalRay P Λ L₂ A₂ u.1).2.2.1 i j (storedMoser (Y₂ u.1) i false u.2) q) (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
      (∀ z ∈ ball z₀ ρ_z,
        (generationPhysicalRay P Λ L₁ A₁ 0).2.2.1 i j (storedMoser (Y₁ 0) i false z) q =
        (generationPhysicalRay P Λ L₂ A₂ 0).2.2.1 i j (storedMoser (Y₂ 0) i false z) q) ∧
      D4b1JetEq k5NormalIdx (ball z₀ ρ_z) N (d + 1 + N)
        (fun u => (generationPhysicalRay P Λ L₁ A₁ u.1).2.2.1 i j (storedMoser (Y₁ u.1) i false u.2) q)
        (fun u => (generationPhysicalRay P Λ L₂ A₂ u.1).2.2.1 i j (storedMoser (Y₂ u.1) i false u.2) q) := by
  let ci := P.physicalChart i; let cj := P.physicalChart j
  have hψ_props := d4b1_step6_psi_props hCalc hEng hId hdm P Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂ i j z₀ hBox hMosFi
  have hψ0_eq : ∀ z ∈ ball z₀ ρ_z, d4b1Step6Psi P Y₁ i j (0, z) = d4b1Step6Psi P Y₂ i j (0, z) := fun z hz => by
    have hm1 : storedMoser (Y₁ 0) i false z = generationFlatToPhysical z := funext fun r => ((hMosFi r).2.2.1 z (hBox.hBz_subm hz)).1
    have hm2 : storedMoser (Y₂ 0) i false z = generationFlatToPhysical z := funext fun r => ((hMosFi r).2.2.1 z (hBox.hBz_subm hz)).2
    simp only [d4b1Step6Psi, hm1, hm2]
  have hψ0_sky : ∀ z ∈ ball z₀ ρ_z, (∀ s ∈ k5NormalIdx, z s = 0) →
      ∀ k ∈ ({0, 1, 2, 3} : Finset (Fin 6)), d4b1Step6Psi P Y₁ i j (0, z) k = 0 := fun z hz hz0 k => by
    have hm1 : storedMoser (Y₁ 0) i false z = generationFlatToPhysical z := funext fun r => ((hMosFi r).2.2.1 z (hBox.hBz_subm hz)).1
    have hsky : z ∈ k5Sky := ⟨hz0 0 (by decide), hz0 1 (by decide), hz0 3 (by decide)⟩
    exact Fin.addCases (m := 4) (n := 2)
      (fun a _ => by dsimp only [d4b1Step6Psi]; rw [hm1]; exact (Fin.append_left _ _ a).trans (by rw [d4b1_flat_to_phys_sky_hitBase ci z hsky, map_zero]; rfl))
      (fun b hb => by fin_cases b <;> exact absurd hb (by decide)) k
  intro q
  refine d4b1_step6_T_compose hCalc hEng hId hdsky hBox.hr_z hBox.hr_s z₀
    (d4b1Step6Psi P Y₁ i j) (d4b1Step6Psi P Y₂ i j)
    (fun u => (skyBranch (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) cj (u.2 4, u.2 5)).1 q)
    (fun u => (skyBranch (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) cj (u.2 4, u.2 5)).1 q)
    (fun u => (generationPhysicalRay P Λ L₁ A₁ u.1).2.2.1 i j (storedMoser (Y₁ u.1) i false u.2) q)
    (fun u => (generationPhysicalRay P Λ L₂ A₂ u.1).2.2.1 i j (storedMoser (Y₂ u.1) i false u.2) q)
    (fun s => (hψ_props s).1) (fun s => (hψ_props s).2.1) (fun s => (hψ_props s).2.2)
    hBox.hψ_mem hψ0_eq hψ0_sky (hSkyBj q).1 (hSkyBj q).2.1 (hSkyBj q).2.2.1 (hSkyBj q).2.2.2 ?_ ?_
  · intro u hu
    have hx : (fun idx => d4b1Step6Psi P Y₁ i j u (Fin.castAdd 2 (finProdFinEquiv idx))) = hitBase ci (storedMoser (Y₁ u.1) i false u.2) := by
      ext idx; simp [d4b1Step6Psi, ci, Fin.append_left, d4b1_pointEquiv_symm_apply]
    have h4 : d4b1Step6Psi P Y₁ i j u 4 = (rechartHitDirection ci cj (storedMoser (Y₁ u.1) i false u.2)).1 := Fin.append_right _ _ (0 : Fin 2)
    have h5 : d4b1Step6Psi P Y₁ i j u 5 = (rechartHitDirection ci cj (storedMoser (Y₁ u.1) i false u.2)).2 := Fin.append_right _ _ (1 : Fin 2)
    have hd : (d4b1Step6Psi P Y₁ i j u 4, d4b1Step6Psi P Y₁ i j u 5) = rechartHitDirection ci cj (storedMoser (Y₁ u.1) i false u.2) := Prod.ext h4 h5
    rw [congrFun (hBox.hT_eq u hu).1 q, hx, hd]
  · intro u hu
    have hx : (fun idx => d4b1Step6Psi P Y₂ i j u (Fin.castAdd 2 (finProdFinEquiv idx))) = hitBase ci (storedMoser (Y₂ u.1) i false u.2) := by
      ext idx; simp [d4b1Step6Psi, ci, Fin.append_left, d4b1_pointEquiv_symm_apply]
    have h4 : d4b1Step6Psi P Y₂ i j u 4 = (rechartHitDirection ci cj (storedMoser (Y₂ u.1) i false u.2)).1 := Fin.append_right _ _ (0 : Fin 2)
    have h5 : d4b1Step6Psi P Y₂ i j u 5 = (rechartHitDirection ci cj (storedMoser (Y₂ u.1) i false u.2)).2 := Fin.append_right _ _ (1 : Fin 2)
    have hd : (d4b1Step6Psi P Y₂ i j u 4, d4b1Step6Psi P Y₂ i j u 5) = rechartHitDirection ci cj (storedMoser (Y₂ u.1) i false u.2) := Prod.ext h4 h5
    rw [congrFun (hBox.hT_eq u hu).2 q, hx, hd]

private theorem d4b1_step6_contact_local
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hSkyCen : T_4_2_central_sky_branch_value)
    (hPhysOv : T_6_3_physical_overlap_germ_from_sky_gluing)
    (hStoredOv : T_6_3_stored_overlap_germ_of_marked_seed)
    (hMultRead : T_6_3_stored_interchart_multiplier_readout)
    (hRechart : T_6_3_rechart_hit_angle_analytic)
    (hHitBase : T_6_3_hit_base_analytic_at)
    {N d d_m d_inv d_sky : ℕ}
    (hdm : d + 1 + 2 * N ≤ d_m) (hdinv : d + 1 + N ≤ d_inv) (hdsky : d + 1 + 2 * N ≤ d_sky)
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (Λ : ℂ)
    (D₁ D₂ : GenerationDomains) (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
    (norm₁ norm₂ : ℂ → RayTuple K5Chart) (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hDom₁ : HasCommonSkyBuffer D₁) (hDom₂ : HasCommonSkyBuffer D₂)
    (hLT₁ : IsLaunchFiniteMetricTransport N P Λ D₁ L₁ A₁)
    (hLT₂ : IsLaunchFiniteMetricTransport N P Λ D₂ L₂ A₂)
    (hCen₁ : IsActualCentralStorage D₁ (Y₁ 0) (norm₁ 0))
    (hCen₂ : IsActualCentralStorage D₂ (Y₂ 0) (norm₂ 0))
    (hAn₁ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₁ (fun _ => Y₁) s)
    (hAn₂ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₂ (fun _ => Y₂) s)
    (hEv₁ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ ε)) D₁ (Y₁ ε) ∧
      IsLaunchChartNormalization P D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (norm₁ ε) ∧
      IsStoredRayGeometry D₁ (Y₁ ε) (norm₁ ε) ∧
      IsActualCentralStorage D₁ (Y₁ ε) (norm₁ ε))
    (hEv₂ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
      IsLaunchChartNormalization P D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsStoredRayGeometry D₂ (Y₂ ε) (norm₂ ε) ∧
      IsActualCentralStorage D₂ (Y₂ ε) (norm₂ ε))
    {rε_m δ_m R_m : ℝ} (hrε_m : 0 < rε_m) (hδ_m : 0 < δ_m) (h1R_m : 1 < R_m)
    {rε_inv δ_inv R_inv : ℝ} (hrε_inv : 0 < rε_inv) (hδ_inv : 0 < δ_inv) (h1R_inv : 1 < R_inv)
    {rε_s rPt_s R_z : ℝ} (hrε_s : 0 < rε_s) (hrPt_s : 0 < rPt_s) (h1R_z : 1 < R_z) (hRz54 : R_z < 5 / 4)
    (i j : K5Chart) (z₀ : P9Pt) (hz₀ : CompactModelSkyOverlap i j z₀)
    (hMosFi : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      (∀ z ∈ k5Tube δ_m R_m,
        storedMoser (Y₁ 0) i false z q = generationFlatToPhysical z q ∧
        storedMoser (Y₂ 0) i false z q = generationFlatToPhysical z q) ∧
      D4b1JetEq k5NormalIdx (k5Tube δ_m R_m) N d_m
        (fun u => storedMoser (Y₁ u.1) i false u.2 q)
        (fun u => storedMoser (Y₂ u.1) i false u.2 q))
    (hMosFj : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) j false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) j false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m))
    (hJtildej : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) j true (generationFlatToPhysical u.2) q) (ball 0 rε_inv ×ˢ k5Tube δ_inv R_inv) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) j true (generationFlatToPhysical u.2) q) (ball 0 rε_inv ×ˢ k5Tube δ_inv R_inv) ∧
      (∀ z ∈ k5Tube δ_inv R_inv,
        storedMoser (Y₁ 0) j true (generationFlatToPhysical z) q = z q ∧
        storedMoser (Y₂ 0) j true (generationFlatToPhysical z) q = z q) ∧
      D4b1JetEq k5NormalIdx (k5Tube δ_inv R_inv) N d_inv
        (fun u => storedMoser (Y₁ u.1) j true (generationFlatToPhysical u.2) q)
        (fun u => storedMoser (Y₂ u.1) j true (generationFlatToPhysical u.2) q))
    (hSkyBj : ∀ q : Fin 5,
      let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        (skyBranch (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart j) (u.2 4, u.2 5)).1 q)
        (ball 0 rε_s ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        (skyBranch (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart j) (u.2 4, u.2 5)).1 q)
        (ball 0 rε_s ×ˢ U₆) ∧
      (∀ w ∈ U₆,
        (skyBranch (A₁.frame 0) (A₁.geodesic 0) A₁.timeRadius A₁.chartRadius
          (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart j) (w 4, w 5)).1 q =
        (skyBranch (A₂.frame 0) (A₂.geodesic 0) A₂.timeRadius A₂.chartRadius
          (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart j) (w 4, w 5)).1 q) ∧
      D4b1JetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N d_sky
        (fun u => (skyBranch (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart j) (u.2 4, u.2 5)).1 q)
        (fun u => (skyBranch (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart j) (u.2 4, u.2 5)).1 q)) :
    ∃ r_z ρ_z : ℝ, 0 < r_z ∧ 0 < ρ_z ∧ ball z₀ ρ_z ⊆ (norm₁ 0).2.1 i j ∩ (norm₂ 0).2.1 i j ∧
      (∀ q : Fin 5,
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.contact i j q) u.2) (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.contact i j q) u.2) (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
        D4b1JetEq k5NormalIdx (ball z₀ ρ_z) N d
          (fun u => Y₁ u.1 (.contact i j q) u.2) (fun u => Y₂ u.1 (.contact i j q) u.2)) ∧
      (∀ inv : Bool,
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.multiplier i j inv) u.2) (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.multiplier i j inv) u.2) (ball 0 r_z ×ˢ ball z₀ ρ_z) ∧
        D4b1JetEq k5NormalIdx (ball z₀ ρ_z) N d
          (fun u => Y₁ u.1 (.multiplier i j inv) u.2) (fun u => Y₂ u.1 (.multiplier i j inv) u.2)) := by
  obtain ⟨r_z, ρ_z, hBox⟩ := d4b1_step6_contact_nbhd hSkyCen hPhysOv hStoredOv hRechart hHitBase
    P hP Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂ hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂
    hrε_m hδ_m h1R_m hrε_inv hδ_inv h1R_inv hrε_s hrPt_s h1R_z i j z₀ hz₀
    (fun q => ⟨(hMosFi q).1, (hMosFi q).2.1, (hMosFi q).2.2.1⟩)
    (fun q => ⟨(hJtildej q).1, (hJtildej q).2.1, (hJtildej q).2.2.1⟩)
    (fun q => ⟨(hSkyBj q).1, (hSkyBj q).2.1⟩)
  have hT_props := d4b1_step6_T_props hCalc hEng hId hdm hdsky P Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
    i j z₀ hBox hMosFi hSkyBj
  let Bz : Set P9Pt := ball z₀ ρ_z
  have hBzO : IsOpen Bz := isOpen_ball
  let T₁ : ℂ × P9Pt → P9Pt := fun u => (generationPhysicalRay P Λ L₁ A₁ u.1).2.2.1 i j (storedMoser (Y₁ u.1) i false u.2)
  let T₂ : ℂ × P9Pt → P9Pt := fun u => (generationPhysicalRay P Λ L₂ A₂ u.1).2.2.1 i j (storedMoser (Y₂ u.1) i false u.2)
  have hCont_eq : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ Bz,
      storedPoint (Y₁ u.1) i j u.2 = storedMoser (Y₁ u.1) j true (generationFlatToPhysical (generationFlatFromPhysical (T₁ u))) ∧
      storedPoint (Y₂ u.1) i j u.2 = storedMoser (Y₂ u.1) j true (generationFlatToPhysical (generationFlatFromPhysical (T₂ u))) := fun u hu => by
    have hEv := hBox.hEv_on u hu
    have hln1 := hEv.1.2.1.2.1 i j u.2 (hBox.hsov u hu).1.1
    have hln2 := hEv.2.1.2.1.2.1 i j u.2 (hBox.hsov u hu).2.1
    have hsg1 := hEv.1.2.2.1.2.2.2.2.2.2.2.2.2 i j u.2 (hBox.hsov u hu).1.1
    have hsg2 := hEv.2.1.2.2.1.2.2.2.2.2.2.2.2.2 i j u.2 (hBox.hsov u hu).2.1
    constructor
    · rw [← hsg1.1, hln1.2.2.1]; dsimp only [T₁]; rw [(d4b1_flat_to_from_phys _).2]; rfl
    · rw [← hsg2.1, hln2.2.2.1]; dsimp only [T₂]; rw [(d4b1_flat_to_from_phys _).2]; rfl
  have hTt0_sky : ∀ z ∈ Bz, (∀ s ∈ k5NormalIdx, z s = 0) → ∀ q ∈ k5NormalIdx, generationFlatFromPhysical (T₁ (0, z)) q = 0 := by
    intro z hz hz0 q hq
    have hm1 : storedMoser (Y₁ 0) i false z = generationFlatToPhysical z := funext fun r => ((hMosFi r).2.2.1 z (hBox.hBz_subm hz)).1
    have hsky : z ∈ k5Sky := ⟨hz0 0 (by decide), hz0 1 (by decide), hz0 3 (by decide)⟩
    have hT1_z := (hBox.hT_eq (0, z) ⟨Metric.mem_ball_self hBox.hr_z, hz⟩).1
    have hψ_in := (hBox.hψ_mem (0, z) ⟨Metric.mem_ball_self hBox.hr_z, hz⟩).1
    have hd1 : ‖(rechartHitDirection (P.physicalChart i) (P.physicalChart j) (storedMoser (Y₁ 0) i false z)).1‖ < 5 / 4 := by
      have e : (Fin.append (d4b1PointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₁ 0) i false z)))
          ![rechartHitAngle (P.physicalChart i).1 (P.physicalChart j).1 (storedMoser (Y₁ 0) i false z 3),
            rechartHitAngle (P.physicalChart i).2 (P.physicalChart j).2 (storedMoser (Y₁ 0) i false z 4)]) (Fin.natAdd 4 (0 : Fin 2)) =
          (rechartHitDirection (P.physicalChart i) (P.physicalChart j) (storedMoser (Y₁ 0) i false z)).1 := Fin.append_right _ _ (0 : Fin 2)
      rw [← e]; exact lt_trans hψ_in.2.1 hRz54
    have hd2 : ‖(rechartHitDirection (P.physicalChart i) (P.physicalChart j) (storedMoser (Y₁ 0) i false z)).2‖ < 5 / 4 := by
      have e : (Fin.append (d4b1PointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₁ 0) i false z)))
          ![rechartHitAngle (P.physicalChart i).1 (P.physicalChart j).1 (storedMoser (Y₁ 0) i false z 3),
            rechartHitAngle (P.physicalChart i).2 (P.physicalChart j).2 (storedMoser (Y₁ 0) i false z 4)]) (Fin.natAdd 4 (1 : Fin 2)) =
          (rechartHitDirection (P.physicalChart i) (P.physicalChart j) (storedMoser (Y₁ 0) i false z)).2 := Fin.append_right _ _ (1 : Fin 2)
      rw [← e]; exact lt_trans hψ_in.2.2 hRz54
    have hT0_eq : T₁ (0, z) = ![0, 0, 0,
        (rechartHitDirection (P.physicalChart i) (P.physicalChart j) (storedMoser (Y₁ 0) i false z)).1,
        (rechartHitDirection (P.physicalChart i) (P.physicalChart j) (storedMoser (Y₁ 0) i false z)).2] := by
      dsimp only [T₁]; rw [hT1_z, show hitBase (P.physicalChart i) (storedMoser (Y₁ 0) i false z) = 0 from by rw [hm1]; exact d4b1_flat_to_phys_sky_hitBase _ z hsky]
      exact congrArg Prod.fst (hSkyCen (L₁.metric 0) (A₁.frame 0) (A₁.geodesic 0) A₁.ambientRadius A₁.chartRadius A₁.velocityBound A₁.timeRadius
        (hLT₁.1.self_of_nhds).1 (P.physicalChart j) _ hd1 hd2)
    fin_cases q <;> simp [k5NormalIdx] at hq ⊢ <;> simp [hT0_eq, generationFlatFromPhysical]
  have hCont_props := d4b1_step6_contact_from_T hCalc hEng hId hdinv Y₁ Y₂ hBox.hr_z hBox.hr_inv i j z₀ T₁ T₂
    hJtildej hT_props hBox.hT_inv hCont_eq hTt0_sky
  have hmf_read : ∀ u ∈ ball (0 : ℂ) r_z ×ˢ Bz,
      Y₁ u.1 (.multiplier i j false) u.2 =
        (k5PD 0 (fun w => Y₁ u.1 (.contact i j 0) w) u.2 +
          Y₁ u.1 (.contact i j 2) u.2 * k5PD 0 (fun w => Y₁ u.1 (.contact i j 1) w) u.2 +
          Y₁ u.1 (.contact i j 3) u.2 * k5PD 0 (fun w => Y₁ u.1 (.contact i j 4) w) u.2) ∧
      Y₂ u.1 (.multiplier i j false) u.2 =
        (k5PD 0 (fun w => Y₂ u.1 (.contact i j 0) w) u.2 +
          Y₂ u.1 (.contact i j 2) u.2 * k5PD 0 (fun w => Y₂ u.1 (.contact i j 1) w) u.2 +
          Y₂ u.1 (.contact i j 3) u.2 * k5PD 0 (fun w => Y₂ u.1 (.contact i j 4) w) u.2) ∧
      Y₁ u.1 (.multiplier i j false) u.2 * Y₁ u.1 (.multiplier i j true) u.2 = 1 ∧
      Y₂ u.1 (.multiplier i j false) u.2 * Y₂ u.1 (.multiplier i j true) u.2 = 1 := by
    intro u hu
    have hEv := hBox.hEv_on u hu
    have hnb1 : ∀ᶠ w in 𝓝 u.2, w ∈ (norm₁ u.1).2.1 i j ∧ w ∈ bufferedConjugatedOverlap D₁ (Y₁ u.1) (generationPhysicalRay P Λ L₁ A₁ u.1) i j :=
      Filter.Eventually.mono (hBzO.mem_nhds hu.2) fun w hw => (hBox.hsov (u.1, w) ⟨hu.1, hw⟩).1
    have hnb2 : ∀ᶠ w in 𝓝 u.2, w ∈ (norm₂ u.1).2.1 i j ∧ w ∈ bufferedConjugatedOverlap D₂ (Y₂ u.1) (generationPhysicalRay P Λ L₂ A₂ u.1) i j :=
      Filter.Eventually.mono (hBzO.mem_nhds hu.2) fun w hw => (hBox.hsov (u.1, w) ⟨hu.1, hw⟩).2
    have hdM1i : DifferentiableAt ℂ (storedMoser (Y₁ u.1) i false) u.2 :=
      (d4b1_an_pi fun q => d4b1_an_slice_snd ((hMosFi q).1 u ⟨Metric.ball_subset_ball hBox.hr_m hu.1, hBox.hBz_subm hu.2⟩)).differentiableAt
    have hdM2i : DifferentiableAt ℂ (storedMoser (Y₂ u.1) i false) u.2 :=
      (d4b1_an_pi fun q => d4b1_an_slice_snd ((hMosFi q).2.1 u ⟨Metric.ball_subset_ball hBox.hr_m hu.1, hBox.hBz_subm hu.2⟩)).differentiableAt
    have hφ1_um : (norm₁ u.1).2.2.1 i j u.2 ∈ k5Tube δ_m R_m := by
      rw [(hEv.1.2.1.2.1 i j u.2 (hBox.hsov u hu).1.1).2.2.1]; exact (hBox.hJm_ev u hu).1
    have hφ2_um : (norm₂ u.1).2.2.1 i j u.2 ∈ k5Tube δ_m R_m := by
      rw [(hEv.2.1.2.1.2.1 i j u.2 (hBox.hsov u hu).2.1).2.2.1]; exact (hBox.hJm_ev u hu).2
    have hmr1 := hMultRead P (u.1 * Λ) (L₁.metric u.1) (A₁.frame u.1) (A₁.geodesic u.1) (A₁.parallelTractor u.1)
      hEv.2.2.1.1 hEv.2.2.1.2 D₁ (Y₁ u.1) (norm₁ u.1) hEv.1.1 hEv.1.2.1 hEv.1.2.2.1 i j u.2 hnb1
      hdM1i (hBox.hphys_diff u hu).1
      (d4b1_an_pi fun q => d4b1_an_slice_snd ((hMosFj q).1 (u.1, (norm₁ u.1).2.2.1 i j u.2) ⟨Metric.ball_subset_ball hBox.hr_m hu.1, hφ1_um⟩)).differentiableAt
    have hmr2 := hMultRead P (u.1 * Λ) (L₂.metric u.1) (A₂.frame u.1) (A₂.geodesic u.1) (A₂.parallelTractor u.1)
      hEv.2.2.2.1 hEv.2.2.2.2 D₂ (Y₂ u.1) (norm₂ u.1) hEv.2.1.1 hEv.2.1.2.1 hEv.2.1.2.2.1 i j u.2 hnb2
      hdM2i (hBox.hphys_diff u hu).2
      (d4b1_an_pi fun q => d4b1_an_slice_snd ((hMosFj q).2 (u.1, (norm₂ u.1).2.2.1 i j u.2) ⟨Metric.ball_subset_ball hBox.hr_m hu.1, hφ2_um⟩)).differentiableAt
    have hfd1 : ∀ q : Fin 5, fderiv ℂ (storedPoint (Y₁ u.1) i j) u.2 (Pi.single 0 1) q = k5PD 0 (fun w => Y₁ u.1 (.contact i j q) w) u.2 := fun q => by
      have hd : DifferentiableAt ℂ (storedPoint (Y₁ u.1) i j) u.2 :=
        (d4b1_an_pi fun r => d4b1_an_slice_snd ((hCont_props r).1 u hu)).differentiableAt
      have hc := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) q).hasFDerivAt (x := storedPoint (Y₁ u.1) i j u.2)).comp u.2 hd.hasFDerivAt
      exact (congrArg (fun L => L (Pi.single 0 1)) hc.fderiv).symm
    have hfd2 : ∀ q : Fin 5, fderiv ℂ (storedPoint (Y₂ u.1) i j) u.2 (Pi.single 0 1) q = k5PD 0 (fun w => Y₂ u.1 (.contact i j q) w) u.2 := fun q => by
      have hd : DifferentiableAt ℂ (storedPoint (Y₂ u.1) i j) u.2 :=
        (d4b1_an_pi fun r => d4b1_an_slice_snd ((hCont_props r).2.1 u hu)).differentiableAt
      have hc := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) q).hasFDerivAt (x := storedPoint (Y₂ u.1) i j u.2)).comp u.2 hd.hasFDerivAt
      exact (congrArg (fun L => L (Pi.single 0 1)) hc.fderiv).symm
    refine ⟨?_, ?_, hmr1.2, hmr2.2⟩
    · rw [hmr1.1]; simp [k5AlphaCLM, storedPoint, hfd1]
    · rw [hmr2.1]; simp [k5AlphaCLM, storedPoint, hfd2]
  exact ⟨r_z, ρ_z, hBox.hr_z, hBox.hρ_z,
    fun z hz => ⟨(hBox.hsov (0, z) ⟨Metric.mem_ball_self hBox.hr_z, hz⟩).1.1,
      (hBox.hsov (0, z) ⟨Metric.mem_ball_self hBox.hr_z, hz⟩).2.1⟩,
    fun q => ⟨(hCont_props q).1, (hCont_props q).2.1, d4b1_jet_mono hCalc hBzO (Nat.le_succ d) (hCont_props q).2.2.2⟩,
    d4b1_step6_mult_from_contact hCalc hEng hId Y₁ Y₂ hBox.hr_z i j z₀ hCont_props hmf_read⟩

/-! ## Section 7: Final Assembly (`S_5_9_normalizer_moser_contact_prefix_v1_v1`) -/

private theorem d4b1_contact_of_jet
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hBasic : T_5_jet_coeff_basic)
    {U : Set P9Pt} (hUO : IsOpen U) {r : ℝ} (hr : 0 < r) {N d : ℕ}
    {f₁ f₂ : ℂ × P9Pt → ℂ}
    (hf1 : AnalyticOnNhd ℂ f₁ (ball 0 r ×ˢ U)) (hf2 : AnalyticOnNhd ℂ f₂ (ball 0 r ×ˢ U))
    (hJet : D4b1JetEq k5NormalIdx U N d f₁ f₂) :
    ContactNormalJetEq N d U (fun z => jetTrunc N (fun ε => f₁ (ε, z))) (fun z => jetTrunc N (fun ε => f₂ (ε, z))) := by
  intro l hl
  refine (hId 5 k5NormalIdx U hUO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hJet l hl) fun z hz => ?_
  rw [d4b1_jetCoeff_sub hBasic N _ _ l, hTrunc N _ l, hTrunc N _ l]; simp only [hl, ↓reduceIte]
  exact d4b1_ampTaylorCoeff_sub_lin
    (d4b1_an_slice_fst (hf1 (0, z) ⟨Metric.mem_ball_self hr, hz⟩))
    (d4b1_an_slice_fst (hf2 (0, z) ⟨Metric.mem_ball_self hr, hz⟩)) l

private theorem d4b1_step6_glue_cover
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hBasic : T_5_jet_coeff_basic)
    {N d : ℕ} (Y₁ Y₂ : ℂ → StoredRayTuple ℂ) (O₁ O₂ : Set P9Pt) (i j : K5Chart)
    (hloc : ∀ z₀ : {z // CompactModelSkyOverlap i j z},
      ∃ r_z ρ_z : ℝ, 0 < r_z ∧ 0 < ρ_z ∧ ball z₀.1 ρ_z ⊆ O₁ ∩ O₂ ∧
        (∀ q : Fin 5,
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.contact i j q) u.2) (ball 0 r_z ×ˢ ball z₀.1 ρ_z) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.contact i j q) u.2) (ball 0 r_z ×ˢ ball z₀.1 ρ_z) ∧
          D4b1JetEq k5NormalIdx (ball z₀.1 ρ_z) N d
            (fun u => Y₁ u.1 (.contact i j q) u.2) (fun u => Y₂ u.1 (.contact i j q) u.2)) ∧
        (∀ inv : Bool,
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.multiplier i j inv) u.2) (ball 0 r_z ×ˢ ball z₀.1 ρ_z) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.multiplier i j inv) u.2) (ball 0 r_z ×ˢ ball z₀.1 ρ_z) ∧
          D4b1JetEq k5NormalIdx (ball z₀.1 ρ_z) N d
            (fun u => Y₁ u.1 (.multiplier i j inv) u.2) (fun u => Y₂ u.1 (.multiplier i j inv) u.2))) :
    ∃ U : Set P9Pt, IsOpen U ∧ {z | CompactModelSkyOverlap i j z} ⊆ U ∧ U ⊆ O₁ ∩ O₂ ∧
      (∀ q : Fin 5, ContactNormalJetEq N d U
        (fun z => jetTrunc N (fun ε => Y₁ ε (.contact i j q) z))
        (fun z => jetTrunc N (fun ε => Y₂ ε (.contact i j q) z))) ∧
      (∀ inv : Bool, ContactNormalJetEq N d U
        (fun z => jetTrunc N (fun ε => Y₁ ε (.multiplier i j inv) z))
        (fun z => jetTrunc N (fun ε => Y₂ ε (.multiplier i j inv) z))) := by
  classical
  choose r_z ρ_z hr_z hρ_z hsubN hC hM using hloc
  let U : Set P9Pt := ⋃ z₀ : {z // CompactModelSkyOverlap i j z}, ball z₀.1 (ρ_z z₀)
  have hUO : IsOpen U := isOpen_iUnion fun _ => isOpen_ball
  refine ⟨U, hUO, fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hρ_z ⟨z, hz⟩)⟩,
    Set.iUnion_subset hsubN, fun q l hl => ?_, fun inv l hl => ?_⟩
  · have hAn : AnalyticOnNhd ℂ (fun z : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.contact i j q) z) - jetTrunc N (fun ε => Y₂ ε (.contact i j q) z)) l) U := by
      intro z hz; obtain ⟨z₀, hz₀⟩ := Set.mem_iUnion.mp hz
      have hloc_an := d4b1_anOn_ampTaylorCoeff isOpen_ball (hr_z z₀) (fun u hu => d4b1_an_sub ((hC z₀ q).1 u hu) ((hC z₀ q).2.1 u hu)) l z hz₀
      refine hloc_an.congr (Filter.Eventually.mono (isOpen_ball.mem_nhds hz₀) fun w hw => ?_)
      dsimp only
      rw [d4b1_jetCoeff_sub hBasic N _ _ l, hTrunc N _ l, hTrunc N _ l]; simp only [hl, ↓reduceIte]
      exact d4b1_ampTaylorCoeff_sub_lin
        (d4b1_an_slice_fst ((hC z₀ q).1 (0, w) ⟨Metric.mem_ball_self (hr_z z₀), hw⟩))
        (d4b1_an_slice_fst ((hC z₀ q).2.1 (0, w) ⟨Metric.mem_ball_self (hr_z z₀), hw⟩)) l
    refine d4b1_locIdeal_of_open_cover hCalc hUO hAn fun z hz _ => ?_
    obtain ⟨z₀, hz₀⟩ := Set.mem_iUnion.mp hz
    exact ⟨ball z₀.1 (ρ_z z₀), isOpen_ball, hz₀,
      Set.subset_iUnion (fun x : {z // CompactModelSkyOverlap i j z} => ball x.1 (ρ_z x)) z₀,
      d4b1_contact_of_jet hId hTrunc hBasic isOpen_ball (hr_z z₀) (hC z₀ q).1 (hC z₀ q).2.1 (hC z₀ q).2.2 l hl⟩
  · have hAn : AnalyticOnNhd ℂ (fun z : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.multiplier i j inv) z) - jetTrunc N (fun ε => Y₂ ε (.multiplier i j inv) z)) l) U := by
      intro z hz; obtain ⟨z₀, hz₀⟩ := Set.mem_iUnion.mp hz
      have hloc_an := d4b1_anOn_ampTaylorCoeff isOpen_ball (hr_z z₀) (fun u hu => d4b1_an_sub ((hM z₀ inv).1 u hu) ((hM z₀ inv).2.1 u hu)) l z hz₀
      refine hloc_an.congr (Filter.Eventually.mono (isOpen_ball.mem_nhds hz₀) fun w hw => ?_)
      dsimp only
      rw [d4b1_jetCoeff_sub hBasic N _ _ l, hTrunc N _ l, hTrunc N _ l]; simp only [hl, ↓reduceIte]
      exact d4b1_ampTaylorCoeff_sub_lin
        (d4b1_an_slice_fst ((hM z₀ inv).1 (0, w) ⟨Metric.mem_ball_self (hr_z z₀), hw⟩))
        (d4b1_an_slice_fst ((hM z₀ inv).2.1 (0, w) ⟨Metric.mem_ball_self (hr_z z₀), hw⟩)) l
    refine d4b1_locIdeal_of_open_cover hCalc hUO hAn fun z hz _ => ?_
    obtain ⟨z₀, hz₀⟩ := Set.mem_iUnion.mp hz
    exact ⟨ball z₀.1 (ρ_z z₀), isOpen_ball, hz₀,
      Set.subset_iUnion (fun x : {z // CompactModelSkyOverlap i j z} => ball x.1 (ρ_z x)) z₀,
      d4b1_contact_of_jet hId hTrunc hBasic isOpen_ball (hr_z z₀) (hM z₀ inv).1 (hM z₀ inv).2.1 (hM z₀ inv).2.2 l hl⟩

private theorem d4b1_clause1_sub_tube {δ₁ R₁ δ₂ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂) :
    k5Tube δ₁ R₁ ⊆ k5Tube δ₂ R₂ := fun _ hz =>
  ⟨lt_of_lt_of_le hz.1 hδ, lt_of_lt_of_le hz.2.1 hδ, lt_of_lt_of_le hz.2.2.1 hδ,
   lt_of_lt_of_le hz.2.2.2.1 hR, lt_of_lt_of_le hz.2.2.2.2 hR⟩

private theorem d4b1_clause1_from_tube
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hBasic : T_5_jet_coeff_basic)
    {N d d' : ℕ} (hd : d ≤ d')
    {r₁ δ₁ R₁ r₂ δ₂ R₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂)
    {f₁ f₂ : ℂ × P9Pt → ℂ}
    (hf1 : AnalyticOnNhd ℂ f₁ (ball 0 r₂ ×ˢ k5Tube δ₂ R₂))
    (hf2 : AnalyticOnNhd ℂ f₂ (ball 0 r₂ ×ˢ k5Tube δ₂ R₂))
    (hJet : D4b1JetEq k5NormalIdx (k5Tube δ₂ R₂) N d' f₁ f₂) :
    ContactNormalJetEq N d (k5Tube δ₁ R₁)
      (fun z => jetTrunc N (fun ε => f₁ (ε, z)))
      (fun z => jetTrunc N (fun ε => f₂ (ε, z))) :=
  d4b1_contact_of_jet hId hTrunc hBasic (d4b1_isOpen_k5Tube δ₁ R₁) hr₁
    (fun u hu => hf1 u ⟨Metric.ball_subset_ball hr hu.1, d4b1_clause1_sub_tube hδ hR hu.2⟩)
    (fun u hu => hf2 u ⟨Metric.ball_subset_ball hr hu.1, d4b1_clause1_sub_tube hδ hR hu.2⟩)
    (d4b1_jet_restrict hId (d4b1_isOpen_k5Tube δ₂ R₂) (d4b1_isOpen_k5Tube δ₁ R₁) (d4b1_clause1_sub_tube hδ hR)
      (d4b1_jet_mono hCalc (d4b1_isOpen_k5Tube δ₂ R₂) hd hJet))

private theorem d4b1_build_clause1
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hBasic : T_5_jet_coeff_basic)
    {N d d_m d_inv : ℕ} (hd_m : d ≤ d_m) (hd_inv : d ≤ d_inv)
    (D₁ D₂ : GenerationDomains) (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    {rε_m δ_m R_m rε_mu δ_mu R_mu rε_inv δ_inv R_inv : ℝ}
    (hrε_mu : 0 < rε_mu) (hδ_mu : 0 < δ_mu) (h1R_mu : 1 < R_mu)
    (hrε_mu_le : rε_mu ≤ rε_m) (hδ_mu_le : δ_mu ≤ δ_m) (hR_mu_le : R_mu ≤ R_m)
    (hrε_inv : 0 < rε_inv) (hδ_inv : 0 < δ_inv) (h1R_inv : 1 < R_inv)
    (hTubeD : ∀ i, k5Tube δ_m R_m ⊆ D₁.chart i ∩ D₂.chart i)
    (hMosF : ∀ (i : K5Chart) (q : Fin 5),
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      D4b1JetEq k5NormalIdx (k5Tube δ_m R_m) N d_m
        (fun u => storedMoser (Y₁ u.1) i false u.2 q) (fun u => storedMoser (Y₂ u.1) i false u.2 q))
    (hMosMul : ∀ (i : K5Chart) (inv : Bool),
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.moserMultiplier i inv) u.2) (ball 0 rε_mu ×ˢ k5Tube δ_mu R_mu) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.moserMultiplier i inv) u.2) (ball 0 rε_mu ×ˢ k5Tube δ_mu R_mu) ∧
      D4b1JetEq k5NormalIdx (k5Tube δ_mu R_mu) N d
        (fun u => Y₁ u.1 (.moserMultiplier i inv) u.2) (fun u => Y₂ u.1 (.moserMultiplier i inv) u.2))
    (hJtilde : ∀ (i : K5Chart) (q : Fin 5),
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i true (generationFlatToPhysical u.2) q) (ball 0 rε_inv ×ˢ k5Tube δ_inv R_inv) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i true (generationFlatToPhysical u.2) q) (ball 0 rε_inv ×ˢ k5Tube δ_inv R_inv) ∧
      (∀ z ∈ k5Tube δ_inv R_inv,
        storedMoser (Y₁ 0) i true (generationFlatToPhysical z) q = z q ∧
        storedMoser (Y₂ 0) i true (generationFlatToPhysical z) q = z q) ∧
      D4b1JetEq k5NormalIdx (k5Tube δ_inv R_inv) N d_inv
        (fun u => storedMoser (Y₁ u.1) i true (generationFlatToPhysical u.2) q)
        (fun u => storedMoser (Y₂ u.1) i true (generationFlatToPhysical u.2) q)) :
    ∃ rε δ R : ℝ, 0 < rε ∧ 0 < δ ∧ 1 < R ∧ (∀ i, k5Tube δ R ⊆ D₁.chart i ∩ D₂.chart i) ∧
      (∀ i (q : Fin 5), ContactNormalJetEq N d (k5Tube δ R)
        (fun z => jetTrunc N (fun ε => Y₁ ε (.moser i false q) z))
        (fun z => jetTrunc N (fun ε => Y₂ ε (.moser i false q) z))) ∧
      (∀ i (inv : Bool), ContactNormalJetEq N d (k5Tube δ R)
        (fun z => jetTrunc N (fun ε => Y₁ ε (.moserMultiplier i inv) z))
        (fun z => jetTrunc N (fun ε => Y₂ ε (.moserMultiplier i inv) z))) ∧
      (∀ i (q : Fin 5),
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i true (generationFlatToPhysical u.2) q) (ball 0 rε ×ˢ k5Tube δ R) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i true (generationFlatToPhysical u.2) q) (ball 0 rε ×ˢ k5Tube δ R) ∧
        (∀ z ∈ k5Tube δ R,
          storedMoser (Y₁ 0) i true (generationFlatToPhysical z) q = z q ∧
          storedMoser (Y₂ 0) i true (generationFlatToPhysical z) q = z q) ∧
        ContactNormalJetEq N d (k5Tube δ R)
          (fun z => jetTrunc N (fun ε => storedMoser (Y₁ ε) i true (generationFlatToPhysical z) q))
          (fun z => jetTrunc N (fun ε => storedMoser (Y₂ ε) i true (generationFlatToPhysical z) q))) := by
  obtain ⟨rε_1, hrε_eq⟩ : ∃ r, r = min rε_mu rε_inv := ⟨_, rfl⟩
  obtain ⟨δ_1, hδ_eq⟩ : ∃ r, r = min δ_mu δ_inv := ⟨_, rfl⟩
  obtain ⟨R_1, hR_eq⟩ : ∃ r, r = min R_mu R_inv := ⟨_, rfl⟩
  have hrε_1 : 0 < rε_1 := hrε_eq ▸ lt_min hrε_mu hrε_inv
  have hδ_1 : 0 < δ_1 := hδ_eq ▸ lt_min hδ_mu hδ_inv
  have h1R_1 : 1 < R_1 := hR_eq ▸ lt_min h1R_mu h1R_inv
  have hr_mu : rε_1 ≤ rε_mu := hrε_eq ▸ min_le_left _ _
  have hδ_mu' : δ_1 ≤ δ_mu := hδ_eq ▸ min_le_left _ _
  have hR_mu' : R_1 ≤ R_mu := hR_eq ▸ min_le_left _ _
  have hr_inv : rε_1 ≤ rε_inv := hrε_eq ▸ min_le_right _ _
  have hδ_inv' : δ_1 ≤ δ_inv := hδ_eq ▸ min_le_right _ _
  have hR_inv' : R_1 ≤ R_inv := hR_eq ▸ min_le_right _ _
  have hrm : rε_1 ≤ rε_m := le_trans hr_mu hrε_mu_le
  have hδm : δ_1 ≤ δ_m := le_trans hδ_mu' hδ_mu_le
  have hRm : R_1 ≤ R_m := le_trans hR_mu' hR_mu_le
  refine ⟨rε_1, δ_1, R_1, hrε_1, hδ_1, h1R_1, fun i z hz => hTubeD i (d4b1_clause1_sub_tube hδm hRm hz), ?_, ?_, ?_⟩
  · intro i q
    have h1 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.moser i false q) u.2) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) := (hMosF i q).1
    have h2 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.moser i false q) u.2) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) := (hMosF i q).2.1
    have hj : D4b1JetEq k5NormalIdx (k5Tube δ_m R_m) N d_m
        (fun u : ℂ × P9Pt => Y₁ u.1 (.moser i false q) u.2)
        (fun u : ℂ × P9Pt => Y₂ u.1 (.moser i false q) u.2) := (hMosF i q).2.2
    exact d4b1_clause1_from_tube hCalc hId hTrunc hBasic hd_m hrε_1 hrm hδm hRm
      (f₁ := fun u : ℂ × P9Pt => Y₁ u.1 (.moser i false q) u.2)
      (f₂ := fun u : ℂ × P9Pt => Y₂ u.1 (.moser i false q) u.2) h1 h2 hj
  · intro i inv
    exact d4b1_clause1_from_tube hCalc hId hTrunc hBasic le_rfl hrε_1 hr_mu hδ_mu' hR_mu'
      (f₁ := fun u : ℂ × P9Pt => Y₁ u.1 (.moserMultiplier i inv) u.2)
      (f₂ := fun u : ℂ × P9Pt => Y₂ u.1 (.moserMultiplier i inv) u.2)
      (hMosMul i inv).1 (hMosMul i inv).2.1 (hMosMul i inv).2.2
  · intro i q
    exact ⟨fun u hu => (hJtilde i q).1 u ⟨Metric.ball_subset_ball hr_inv hu.1, d4b1_clause1_sub_tube hδ_inv' hR_inv' hu.2⟩,
      fun u hu => (hJtilde i q).2.1 u ⟨Metric.ball_subset_ball hr_inv hu.1, d4b1_clause1_sub_tube hδ_inv' hR_inv' hu.2⟩,
      fun z hz => (hJtilde i q).2.2.1 z (d4b1_clause1_sub_tube hδ_inv' hR_inv' hz),
      d4b1_clause1_from_tube hCalc hId hTrunc hBasic hd_inv hrε_1 hr_inv hδ_inv' hR_inv'
        (f₁ := fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i true (generationFlatToPhysical u.2) q)
        (f₂ := fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i true (generationFlatToPhysical u.2) q)
        (hJtilde i q).1 (hJtilde i q).2.1 (hJtilde i q).2.2.2⟩

private theorem d4b1_run_steps_4_5
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hBasic : T_5_jet_coeff_basic)
    (hPatch : T_6_3_actual_moser_patch_from_marked_metric)
    (hTimeComp : T_6_3_actual_moser_time_field_path_composition)
    (hStoredEq : T_6_3_stored_prescribed_moser_eq_actual_forward)
    (hBufTgt : T_6_3_actual_moser_buffered_target_germ)
    {N d d_m d_inv D_v D_f : ℕ}
    (hd_m_d : d + 1 ≤ d_m) (hd_m_N : d + N ≤ d_m) (hd_inv_m : d_inv + N * (N + 1) ≤ d_m)
    (hd_m_v : d_m + N * (N + 1) ≤ D_v) (hDv_Df : D_v + 1 ≤ D_f + 1) (hd_N_Df : d + N ≤ D_f + 1)
    (hd_inv_d : d ≤ d_inv)
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (Λ : ℂ)
    (D₁ D₂ : GenerationDomains) (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
    (norm₁ norm₂ : ℂ → RayTuple K5Chart) (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hDom₁ : HasCommonSkyBuffer D₁) (hDom₂ : HasCommonSkyBuffer D₂)
    (hCen₁ : IsActualCentralStorage D₁ (Y₁ 0) (norm₁ 0))
    (hCen₂ : IsActualCentralStorage D₂ (Y₂ 0) (norm₂ 0))
    (hAn₁ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₁ (fun _ => Y₁) s)
    (hAn₂ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₂ (fun _ => Y₂) s)
    (hEv₁ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ ε)) D₁ (Y₁ ε) ∧
      IsStoredRayGeometry D₁ (Y₁ ε) (norm₁ ε))
    (hEv₂ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
      IsStoredRayGeometry D₂ (Y₂ ε) (norm₂ ε))
    (hMetAn : ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => L₁.metric p.1 p.2 a b) (0, 0) ∧
      AnalyticAt ℂ (fun p : ℂ × MPt => L₂.metric p.1 p.2 a b) (0, 0))
    (hMetFlat : ∀ᶠ x in 𝓝 (0 : MPt), L₁.metric 0 x = FixedTangent.metric ∧ L₂.metric 0 x = FixedTangent.metric)
    {rε_f ρ_f : ℝ} (hrε_f : 0 < rε_f) (hρ_f : 0 < ρ_f)
    (hgflat : ∀ y ∈ ball (0 : Fin 4 → ℂ) ρ_f,
      L₁.metric 0 (d4b1PointEquiv y) = FixedTangent.metric ∧
      L₂.metric 0 (d4b1PointEquiv y) = FixedTangent.metric)
    (hFflat : ∀ y ∈ ball (0 : Fin 4 → ℂ) ρ_f,
      A₁.frame 0 (d4b1PointEquiv y) = 1 ∧ A₂.frame 0 (d4b1PointEquiv y) = 1)
    (hgjet : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => L₁.metric u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => L₂.metric u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      D4b1JetEq Finset.univ (ball 0 ρ_f) N (D_f + 1)
        (fun u => L₁.metric u.1 (d4b1PointEquiv u.2) a b)
        (fun u => L₂.metric u.1 (d4b1PointEquiv u.2) a b))
    (hFjet : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => A₁.frame u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => A₂.frame u.1 (d4b1PointEquiv u.2) a b) (ball 0 rε_f ×ˢ ball 0 ρ_f) ∧
      D4b1JetEq Finset.univ (ball 0 ρ_f) N (D_f + 1)
        (fun u => A₁.frame u.1 (d4b1PointEquiv u.2) a b)
        (fun u => A₂.frame u.1 (d4b1PointEquiv u.2) a b)) :
    (∃ rε_m δ_m R_m : ℝ, 0 < rε_m ∧ 0 < δ_m ∧ 1 < R_m ∧
      ∃ rε_inv δ_inv R_inv : ℝ, 0 < rε_inv ∧ 0 < δ_inv ∧ 1 < R_inv ∧
      (∀ (i : K5Chart) (q : Fin 5),
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i false u.2 q) (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
        (∀ z ∈ k5Tube δ_m R_m,
          storedMoser (Y₁ 0) i false z q = generationFlatToPhysical z q ∧
          storedMoser (Y₂ 0) i false z q = generationFlatToPhysical z q) ∧
        D4b1JetEq k5NormalIdx (k5Tube δ_m R_m) N d_m
          (fun u => storedMoser (Y₁ u.1) i false u.2 q)
          (fun u => storedMoser (Y₂ u.1) i false u.2 q)) ∧
      (∀ (i : K5Chart) (q : Fin 5),
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i true (generationFlatToPhysical u.2) q) (ball 0 rε_inv ×ˢ k5Tube δ_inv R_inv) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i true (generationFlatToPhysical u.2) q) (ball 0 rε_inv ×ˢ k5Tube δ_inv R_inv) ∧
        (∀ z ∈ k5Tube δ_inv R_inv,
          storedMoser (Y₁ 0) i true (generationFlatToPhysical z) q = z q ∧
          storedMoser (Y₂ 0) i true (generationFlatToPhysical z) q = z q) ∧
        D4b1JetEq k5NormalIdx (k5Tube δ_inv R_inv) N d_inv
          (fun u => storedMoser (Y₁ u.1) i true (generationFlatToPhysical u.2) q)
          (fun u => storedMoser (Y₂ u.1) i true (generationFlatToPhysical u.2) q)) ∧
      (∃ rε δ R : ℝ, 0 < rε ∧ 0 < δ ∧ 1 < R ∧ (∀ i, k5Tube δ R ⊆ D₁.chart i ∩ D₂.chart i) ∧
        (∀ i (q : Fin 5), ContactNormalJetEq N d (k5Tube δ R)
          (fun z => jetTrunc N (fun ε => Y₁ ε (.moser i false q) z))
          (fun z => jetTrunc N (fun ε => Y₂ ε (.moser i false q) z))) ∧
        (∀ i (inv : Bool), ContactNormalJetEq N d (k5Tube δ R)
          (fun z => jetTrunc N (fun ε => Y₁ ε (.moserMultiplier i inv) z))
          (fun z => jetTrunc N (fun ε => Y₂ ε (.moserMultiplier i inv) z))) ∧
        (∀ i (q : Fin 5),
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i true (generationFlatToPhysical u.2) q) (ball 0 rε ×ˢ k5Tube δ R) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i true (generationFlatToPhysical u.2) q) (ball 0 rε ×ˢ k5Tube δ R) ∧
          (∀ z ∈ k5Tube δ R,
            storedMoser (Y₁ 0) i true (generationFlatToPhysical z) q = z q ∧
            storedMoser (Y₂ 0) i true (generationFlatToPhysical z) q = z q) ∧
          ContactNormalJetEq N d (k5Tube δ R)
            (fun z => jetTrunc N (fun ε => storedMoser (Y₁ ε) i true (generationFlatToPhysical z) q))
            (fun z => jetTrunc N (fun ε => storedMoser (Y₂ ε) i true (generationFlatToPhysical z) q)))) ∧
      (∀ i (q : Fin 5) (l : ℕ), l ≤ N → ∀ w : P9Pt, w ∈ StoredSkyCore (.moser i true q) →
        AnalyticAt ℂ (fun y : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.moser i true q) y)) l) w ∧
        AnalyticAt ℂ (fun y : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.moser i true q) y)) l) w ∧
        ∀ m ≤ d, iteratedFDeriv ℂ m (fun y : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.moser i true q) y)) l) w =
          iteratedFDeriv ℂ m (fun y : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.moser i true q) y)) l) w)) := by
  obtain ⟨δ_g, R_g, hδ_g, h1R_g, hGap⟩ :=
    d4b1_step4a_hilbert_gap hEng hId (D_f := D_v + 1) P hP L₁.metric L₂.metric A₁.frame A₂.frame hrε_f hρ_f hgflat hFflat
      (fun a b => ⟨(hgjet a b).1, (hgjet a b).2.1, d4b1_jet_mono hCalc isOpen_ball hDv_Df (hgjet a b).2.2⟩)
      (fun a b => ⟨(hFjet a b).1, (hFjet a b).2.1, d4b1_jet_mono hCalc isOpen_ball hDv_Df (hFjet a b).2.2⟩)
  obtain ⟨rε_v, δ_v, R_v, hrε_v, hδ_v, h1R_v, _, _, _, hY_joint, hY_box⟩ :=
    d4b1_step4b_moser_field hCalc hEng hId P L₁.metric L₂.metric A₁.frame A₂.frame hrε_f hδ_g h1R_g (by omega : 1 ≤ D_v + 1)
      (fun i r => ⟨(hGap i r).1, (hGap i r).2.1, (hGap i r).2.2.1, (hGap i r).2.2.2⟩)
  obtain ⟨rε_m, δ_m, R_m, hrε_m, hδ_m, h1R_m, _, _, _, hTubeD, hMosF⟩ :=
    d4b1_step4c_moser_flow hCalc hEng hId hPatch hTimeComp hStoredEq (by omega : d_m + N * (N + 1) ≤ D_v + 1 - 1)
      P hP Λ D₁ D₂ L₁ L₂ A₁ A₂ Y₁ Y₂ hDom₁ hDom₂ (hEv₁.mono fun _ h => h.1) (hEv₂.mono fun _ h => h.1)
      hMetAn hMetFlat hrε_f hρ_f hFflat (fun a b => ⟨(hFjet a b).1, (hFjet a b).2.1⟩) hrε_v hδ_v h1R_v hY_joint hY_box
  obtain ⟨rε_mu, δ_mu, R_mu, hrε_mu, hδ_mu, h1R_mu, hrε_mu_le, hδ_mu_le, hR_mu_le, hMosMul⟩ :=
    d4b1_step4d_moser_mult hCalc hEng hId hd_m_d hd_m_N hd_N_Df
      P hP Λ D₁ D₂ L₁ L₂ A₁ A₂ Y₁ Y₂ (hEv₁.mono fun _ h => h.1) (hEv₂.mono fun _ h => h.1)
      hrε_f hρ_f hgflat hFflat hgjet hFjet hrε_m hδ_m h1R_m hTubeD hMosF
  obtain ⟨rε_inv, δ_inv, R_inv, hrε_inv, hδ_inv, h1R_inv, _, _, _, hJtilde, hClause2_raw⟩ :=
    d4b1_step5_moser_inv hCalc hEng hId hTrunc hBufTgt hd_inv_m
      P Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂ hDom₁ hDom₂ hCen₁ hCen₂ hAn₁ hAn₂
      hEv₁ hEv₂ hrε_m hδ_m h1R_m hMosF
  exact ⟨rε_m, δ_m, R_m, hrε_m, hδ_m, h1R_m, rε_inv, δ_inv, R_inv, hrε_inv, hδ_inv, h1R_inv,
    hMosF, hJtilde,
    d4b1_build_clause1 hCalc hId hTrunc hBasic (by omega) hd_inv_d D₁ D₂ Y₁ Y₂
      hrε_mu hδ_mu h1R_mu hrε_mu_le hδ_mu_le hR_mu_le hrε_inv hδ_inv h1R_inv hTubeD
      (fun i q => ⟨(hMosF i q).1, (hMosF i q).2.1, (hMosF i q).2.2.2⟩) hMosMul hJtilde,
    fun i q l hl w hw => ⟨(hClause2_raw i q l hl w hw).1, (hClause2_raw i q l hl w hw).2.1,
      fun m hm => (hClause2_raw i q l hl w hw).2.2 m (le_trans hm hd_inv_d)⟩⟩

theorem S_5_9_normalizer_moser_contact_prefix_v1_v1
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hBasic : T_5_jet_coeff_basic)
    (hRadJoint : T_4_2_actual_radial_frame_joint_of_metric_at_mark)
    (hGeoJoint : T_4_2_actual_geodesic_joint_on_small_box)
    (hSkyAn : T_4_2_actual_material_sky_branch_on_small_box)
    (hSkyB : T_4_2_sky_branch)
    (hSkyEst : T_4_2_sky_branch_estimates)
    (hSkyCen : T_4_2_central_sky_branch_value)
    (hPatch : T_6_3_actual_moser_patch_from_marked_metric)
    (hTimeComp : T_6_3_actual_moser_time_field_path_composition)
    (hStoredEq : T_6_3_stored_prescribed_moser_eq_actual_forward)
    (hBufTgt : T_6_3_actual_moser_buffered_target_germ)
    (hPhysOv : T_6_3_physical_overlap_germ_from_sky_gluing)
    (hStoredOv : T_6_3_stored_overlap_germ_of_marked_seed)
    (hMultRead : T_6_3_stored_interchart_multiplier_readout)
    (hRechart : T_6_3_rechart_hit_angle_analytic)
    (hHitBase : T_6_3_hit_base_analytic_at) :
    T_5_9_normalizer_moser_contact_prefix_v1 := by
  intro N d
  let N2 : ℕ := N * (N + 1)
  let d_inv : ℕ := max d (d + 1 + N)
  let d_m : ℕ := max (d_inv + N2) (max (d + 1 + N) (d + 1 + 2 * N))
  let D_v : ℕ := d_m + N2
  let d_sky : ℕ := max d (d + 1 + 2 * N)
  let D_tau : ℕ := d_sky + 2 * N
  let D_geo : ℕ := D_tau + N2 + N
  let D_conn : ℕ := max (D_geo + N2) (D_v + 1)
  let D_f : ℕ := max (D_conn + 1) (max (D_v + 1) (max (D_tau + N2 + N) (d + N)))
  refine ⟨D_f + 1, fun P hP Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
      hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂ hMetAn hMetFlat hMetJet => ?_⟩
  obtain ⟨rε_f, ρ_f, hrε_f, hρ_f, _, hdet_f, hgFflat, hgjet, hConn, hFjet⟩ :=
    d4b1_step1_frame hCalc hEng hId hTrunc hRadJoint (by omega : 1 ≤ D_f + 1)
      L₁.metric L₂.metric A₁.frame A₂.frame A₁.geodesic A₂.geodesic
      (hLT₁.1.mono fun _ h => h.1) (hLT₂.1.mono fun _ h => h.1) hMetAn hMetFlat hMetJet
  have hgflat : ∀ y ∈ ball (0 : Fin 4 → ℂ) ρ_f, L₁.metric 0 (d4b1PointEquiv y) = FixedTangent.metric ∧ L₂.metric 0 (d4b1PointEquiv y) = FixedTangent.metric :=
    fun y hy => ⟨(hgFflat y hy).1, (hgFflat y hy).2.1⟩
  have hFflat : ∀ y ∈ ball (0 : Fin 4 → ℂ) ρ_f, A₁.frame 0 (d4b1PointEquiv y) = 1 ∧ A₂.frame 0 (d4b1PointEquiv y) = 1 :=
    fun y hy => ⟨(hgFflat y hy).2.2.1, (hgFflat y hy).2.2.2⟩
  obtain ⟨rε_g, b_g, t_g, hrε_g, hb_g, ht_g, _, _, _, hGeoFlat, hGeo⟩ :=
    d4b1_step2_geodesic hEng hId hGeoJoint (by omega : N * (N + 1) ≤ D_conn)
      L₁.metric L₂.metric A₁.frame A₂.frame A₁.geodesic A₂.geodesic
      (hLT₁.1.mono fun _ h => h.1) (hLT₂.1.mono fun _ h => h.1) hMetAn hrε_f hρ_f hgflat
      (fun a b m => ⟨(hConn a b m).1, (hConn a b m).2.1, d4b1_jet_mono hCalc isOpen_ball (by omega) (hConn a b m).2.2⟩)
  obtain ⟨rε_s, rPt_s, R_z, hrε_s, hrPt_s, h1R_z, hRz54, hSkyRes⟩ :=
    d4b1_step3_skyBranch hCalc hEng hId hSkyAn hSkyB hSkyEst hSkyCen
      (D_sky := d_sky) (D_tau := D_tau) (D_geo := D_conn - N * (N + 1)) (D_f := D_f + 1)
      (by omega) (by omega) (by omega) (by omega)
      L₁.metric L₂.metric A₁.frame A₂.frame A₁.geodesic A₂.geodesic
      (hLT₁.1.mono fun _ h => h.1) (hLT₂.1.mono fun _ h => h.1) hMetAn hrε_f hρ_f
      (fun u hu => ⟨(hdet_f u hu).2.2.1, (hdet_f u hu).2.2.2⟩) hFflat hFjet
      hrε_g hb_g ht_g hGeoFlat hGeo
  obtain ⟨rε_m, δ_m, R_m, hrε_m, hδ_m, h1R_m, rε_inv, δ_inv, R_inv, hrε_inv, hδ_inv, h1R_inv,
      hMosF, hJtilde, hClause1, hClause2⟩ :=
    d4b1_run_steps_4_5 hCalc hEng hId hTrunc hBasic hPatch hTimeComp hStoredEq hBufTgt
      (d_m := d_m) (d_inv := d_inv) (D_v := D_v) (D_f := D_f)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (le_max_left _ _)
      P hP Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂ hDom₁ hDom₂ hCen₁ hCen₂ hAn₁ hAn₂
      (hEv₁.mono fun _ h => ⟨h.1, h.2.2.2.1⟩) (hEv₂.mono fun _ h => ⟨h.1, h.2.2.2.1⟩)
      hMetAn hMetFlat hrε_f hρ_f hgflat hFflat hgjet hFjet
  have hClause3 := fun i j => d4b1_step6_glue_cover hCalc hId hTrunc hBasic (N := N) (d := d) Y₁ Y₂
    ((norm₁ 0).2.1 i j) ((norm₂ 0).2.1 i j) i j fun z₀ =>
      d4b1_step6_contact_local hCalc hEng hId hSkyCen hPhysOv hStoredOv hMultRead hRechart hHitBase
        (N := N) (d := d) (d_m := d_m) (d_inv := d_inv) (d_sky := d_sky)
        (by omega) (by omega) (by omega) P hP Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
        hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂
        (hEv₁.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩)
        (hEv₂.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩)
        hrε_m hδ_m h1R_m hrε_inv hδ_inv h1R_inv hrε_s hrPt_s h1R_z hRz54 i j z₀.1 z₀.2
        (hMosF i) (fun q => ⟨(hMosF j q).1, (hMosF j q).2.1⟩) (hJtilde j)
        (fun q => ⟨(hSkyRes (P.physicalChart j) q).1, (hSkyRes (P.physicalChart j) q).2.1,
          (hSkyRes (P.physicalChart j) q).2.2.1, (hSkyRes (P.physicalChart j) q).2.2.2.2⟩)
  exact ⟨hClause1, hClause2, hClause3,
    ⟨rε_s, rPt_s, R_z, hrε_s, hrPt_s, h1R_z, fun i q =>
      ⟨(hSkyRes (P.physicalChart i) q).1, (hSkyRes (P.physicalChart i) q).2.1,
       (hSkyRes (P.physicalChart i) q).2.2.1, (hSkyRes (P.physicalChart i) q).2.2.2.1,
       d4b1_jet_mono hCalc (d4b1_isOpen_U6 rPt_s R_z) (le_max_left _ _) (hSkyRes (P.physicalChart i) q).2.2.2.2⟩⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
