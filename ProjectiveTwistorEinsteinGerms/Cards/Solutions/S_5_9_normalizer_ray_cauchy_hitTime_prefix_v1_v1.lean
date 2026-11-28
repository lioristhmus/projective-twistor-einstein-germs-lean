module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normalizer_ray_cauchy_hitTime_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normal_ideal_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_jet_ode_implicit_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normalizer_moser_contact_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normalizer_moser_graph_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_central_sky_branch_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_central_sky_branch_value
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_actual_material_sky_branch_on_small_box
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_hit_base_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_rechart_hit_angle_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_overlap_germ_from_sky_gluing
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_overlap_germ_of_marked_seed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_central_stored_angle_on_direction_ball
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_seed_of_central_direction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_label_at_mark_of_central_direction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr_launch_stored_ray_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_optics_ray_eq_on_stored_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to4_ray_eq_on_ball_of_flow_type0
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_launch_on_graph_finite
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_launch_finite_sky_labels_uniform
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_launch_cauchy_slope_finite
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Proof of Proposition 5.9 Block I-D Helper Card D4c-1 (`T_5_9_normalizer_ray_cauchy_hitTime_prefix_v1`)

First half of D4c (zero Cartan `W` or nonlinear Einstein solver dependencies).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-! ## Section 0: Analytic, Ideal, Coordinate, Identity-Theorem, and Algebraic Helpers -/

private abbrev D4cJetEq {p : ℕ} (S : Finset (Fin p)) (U : Set (Fin p → ℂ)) (N D : ℕ)
    (f g : ℂ × (Fin p → ℂ) → ℂ) : Prop :=
  ∀ l ≤ N, (fun x => ampTaylorCoeff (fun ε => f (ε, x) - g (ε, x)) l) ∈ k5LocIdeal S U (D + 1)

private theorem d4c_an_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f g : E → F} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : AnalyticAt ℂ (fun y => f y + g y) x :=
  (hf.add hg).congr (Eventually.of_forall fun _ => rfl)

private theorem d4c_an_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f g : E → F} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : AnalyticAt ℂ (fun y => f y - g y) x :=
  (hf.sub hg).congr (Eventually.of_forall fun _ => rfl)

private theorem d4c_an_neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x : E}
    (hf : AnalyticAt ℂ f x) : AnalyticAt ℂ (fun y => -f y) x :=
  hf.neg.congr (Eventually.of_forall fun _ => rfl)

private theorem d4c_an_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => f y * g y) x :=
  (hf.mul hg).congr (Eventually.of_forall fun _ => rfl)

private theorem d4c_an_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (h0 : f x ≠ 0) :
    AnalyticAt ℂ (fun y => (f y)⁻¹) x :=
  (hf.inv h0).congr (Eventually.of_forall fun _ => rfl)

private theorem d4c_an_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (h0 : g x ≠ 0) :
    AnalyticAt ℂ (fun y => f y / g y) x :=
  (hf.div hg h0).congr (Eventually.of_forall fun _ => rfl)

private theorem d4c_an_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {c : E → ℂ} {f : E → F}
    (hc : AnalyticAt ℂ c u) (hf : AnalyticAt ℂ f u) :
    AnalyticAt ℂ (fun v => c v • f v) u :=
  (hc.smul hf).congr (Eventually.of_forall fun _ => rfl)

private theorem d4c_an_comp_of {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : F → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g (f x)) : AnalyticAt ℂ (fun y => g (f y)) x :=
  (hg.comp hf).congr (Eventually.of_forall fun _ => rfl)

private theorem d4c_an_slice_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : ℂ × E → F} {a : ℂ} {x : E}
    (hg : AnalyticAt ℂ g (a, x)) : AnalyticAt ℂ (fun ε : ℂ => g (ε, x)) a :=
  d4c_an_comp_of (f := fun ε : ℂ => (ε, x)) (analyticAt_id.prod analyticAt_const) hg

private theorem d4c_an_slice_snd {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E × F → G} {a : E} {b : F}
    (hf : AnalyticAt ℂ f (a, b)) : AnalyticAt ℂ (fun y => f (a, y)) b :=
  d4c_an_comp_of (f := fun y : F => (a, y)) (analyticAt_const.prod analyticAt_id) hf

private theorem d4c_an_finset_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {ι : Type*} (s : Finset ι)
    (f : ι → E → F) {x : E} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (analyticAt_const (v := (0 : F)))
  | @insert a t ha ih =>
    refine (d4c_an_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))).congr (Eventually.of_forall fun v => ?_)
    simp [Finset.sum_insert ha]

private theorem d4c_an_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {f : E → ι → ℂ} {x : E}
    (hf : ∀ i : ι, AnalyticAt ℂ (fun y => f y i) x) : AnalyticAt ℂ f x := by
  refine (d4c_an_finset_sum Finset.univ
    (fun i v => f v i • Pi.single (M := fun _ : ι => ℂ) i (1 : ℂ))
    fun i _ => d4c_an_smul (hf i) analyticAt_const).congr (Eventually.of_forall fun v => ?_)
  funext j
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

private theorem d4c_an_pi_mat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {f : E → ι → κ → ℂ} {x : E}
    (hf : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) : AnalyticAt ℂ f x := by
  refine (d4c_an_finset_sum Finset.univ
    (fun (p : ι × κ) v => f v p.1 p.2 • Pi.single (M := fun _ : ι => κ → ℂ) p.1 (Pi.single (M := fun _ : κ => ℂ) p.2 (1 : ℂ)))
    fun p _ => d4c_an_smul (hf p.1 p.2) analyticAt_const).congr (Eventually.of_forall fun v => ?_)
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (a, b)]
  · simp
  · intro q _ hq
    by_cases h1 : a = q.1
    · subst h1
      have h2 : b ≠ q.2 := fun he => hq (Prod.ext rfl he.symm)
      simp [h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem d4c_an_proj {ι : Type*} [Fintype ι] (i : ι) (x : ι → ℂ) :
    AnalyticAt ℂ (fun v : ι → ℂ => v i) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt x).congr
    (Eventually.of_forall fun _ => rfl)

private theorem d4c_an_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : E → Matrix ι ι ℂ} {x : E}
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x) :
    AnalyticAt ℂ (fun y => (A y).det) x := by
  have heq : (fun y => (A y).det) =
      fun y => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i : ι, A y (σ i) i := by
    funext y; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine d4c_an_finset_sum Finset.univ _ fun σ _ => d4c_an_mul analyticAt_const ?_
  have hprod : ∀ s : Finset ι, AnalyticAt ℂ (fun y => ∏ i ∈ s, A y (σ i) i) x := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simpa using (analyticAt_const (v := (1 : ℂ)))
    | @insert a t ha ih =>
      refine (d4c_an_mul (hA (σ a) a) ih).congr (Eventually.of_forall fun y => ?_)
      simp [Finset.prod_insert ha]
  exact hprod Finset.univ

private theorem d4c_an_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : E → Matrix ι ι ℂ} {x : E}
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x) (hdet : (A x).det ≠ 0) (a b : ι) :
    AnalyticAt ℂ (fun y => (A y)⁻¹ a b) x := by
  have hrew : ∀ v, (A v)⁻¹ a b = ((A v).det)⁻¹ * (A v).adjugate a b := by
    intro v; simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  have hadj : AnalyticAt ℂ (fun v => (A v).adjugate a b) x := by
    have h1 : ∀ v, (A v).adjugate a b =
        (Matrix.updateRow (A v) b (Pi.single a (1 : ℂ))).det := by
      intro v; simp [Matrix.adjugate_apply]
    simp_rw [h1]
    refine d4c_an_matrix_det fun i j => ?_
    by_cases hib : i = b
    · subst hib; simp only [Matrix.updateRow_self]; exact analyticAt_const
    · simp only [Matrix.updateRow_ne hib]; exact hA i j
  exact (d4c_an_mul (d4c_an_inv (d4c_an_matrix_det hA) hdet) hadj).congr
    (Eventually.of_forall fun v => (hrew v).symm)

private theorem d4c_an_k5PD_joint {p : ℕ} {U : Set (Fin p → ℂ)} {r : ℝ}
    {f : ℂ × (Fin p → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) r ×ˢ U)) (j : Fin p) :
    AnalyticOnNhd ℂ (fun q : ℂ × (Fin p → ℂ) => k5PD j (fun y => f (q.1, y)) q.2)
      (ball (0 : ℂ) r ×ˢ U) := by
  intro q hq
  have hfd : AnalyticAt ℂ (fderiv ℂ f) q := (hf q hq).fderiv
  have hev : AnalyticAt ℂ (fun u : ℂ × (Fin p → ℂ) => fderiv ℂ f u (0, Pi.single j (1 : ℂ))) q :=
    (((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), Pi.single j (1 : ℂ))).analyticAt _).comp hfd).congr
      (Eventually.of_forall fun _ => rfl)
  refine hev.congr ?_
  filter_upwards [(hf q hq).eventually_analyticAt] with p' hp'
  have hlin : HasFDerivAt (fun y : Fin p → ℂ => (p'.1, y))
      (ContinuousLinearMap.inr ℂ ℂ (Fin p → ℂ)) p'.2 :=
    (hasFDerivAt_const p'.1 p'.2).prodMk (hasFDerivAt_id p'.2)
  have hcomp := hp'.differentiableAt.hasFDerivAt.comp p'.2 hlin
  change fderiv ℂ f p' (0, Pi.single j 1) = fderiv ℂ (f ∘ fun y => (p'.1, y)) p'.2 (Pi.single j 1)
  rw [hcomp.fderiv]; rfl

private theorem d4c_anOn_iteratedDeriv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {r : ℝ} (hU : IsOpen U) (hr : 0 < r)
    {f : ℂ × E → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) r ×ˢ U)) (l : ℕ) :
    AnalyticOnNhd ℂ (fun x : E => iteratedDeriv l (fun ε : ℂ => f (ε, x)) 0) U := by
  have hgen : ∀ n : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × E => iteratedDeriv n (fun ε : ℂ => f (ε, p.2)) p.1)
      (ball (0 : ℂ) r ×ˢ U) := by
    intro n; induction n with
    | zero => simpa [iteratedDeriv_zero] using hf
    | succ n ih =>
      intro q hq
      have hfd : AnalyticAt ℂ (fun p : ℂ × E =>
          fderiv ℂ (fun u => iteratedDeriv n (fun ε => f (ε, u.2)) u.1) p (1, 0)) q :=
        (((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : E))).analyticAt _).comp (ih q hq).fderiv).congr
          (Eventually.of_forall fun _ => rfl)
      refine hfd.congr (Filter.Eventually.mono ((isOpen_ball.prod hU).mem_nhds hq) fun p hp => ?_)
      have hcomp := (ih p hp).differentiableAt.hasFDerivAt.comp_hasDerivAt p.1
        (hasFDerivAt_prodMk_left p.1 p.2).hasDerivAt
      dsimp only; rw [iteratedDeriv_succ]; exact hcomp.deriv.symm
  intro x hx
  exact d4c_an_slice_snd (hgen l (0, x) ⟨Metric.mem_ball_self hr, hx⟩)

private theorem d4c_anOn_ampTaylorCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {r : ℝ} (hU : IsOpen U) (hr : 0 < r)
    {f : ℂ × E → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) r ×ˢ U)) (l : ℕ) :
    AnalyticOnNhd ℂ (fun x : E => ampTaylorCoeff (fun ε : ℂ => f (ε, x)) l) U := by
  intro x hx
  have h1 := d4c_anOn_iteratedDeriv_fst hU hr hf l x hx
  exact (d4c_an_mul (analyticAt_const (v := (l.factorial : ℂ)⁻¹)) h1).congr
    (Eventually.of_forall fun y => by simp [ampTaylorCoeff, smul_eq_mul])

private theorem d4c_ampTaylorCoeff_congr_eq {f g : ℂ → ℂ} (hfg : f =ᶠ[𝓝 (0 : ℂ)] g) (l : ℕ) :
    ampTaylorCoeff f l = ampTaylorCoeff g l := by
  unfold ampTaylorCoeff; rw [Filter.EventuallyEq.iteratedDeriv_eq l hfg]

private theorem d4c_ampTaylorCoeff_sub_lin {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (l : ℕ) :
    ampTaylorCoeff (fun ε => f ε - g ε) l = ampTaylorCoeff f l - ampTaylorCoeff g l := by
  unfold ampTaylorCoeff
  rw [show (fun ε => f ε - g ε) = f - g from rfl,
    iteratedDeriv_sub (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), smul_sub]

private theorem d4c_jetCoeff_sub (hBasic : T_5_jet_coeff_basic) (N : ℕ) (u v : JetAlgebra N) (l : ℕ) :
    jetCoeff N (u - v) l = jetCoeff N u l - jetCoeff N v l := by
  rw [sub_eq_add_neg, (hBasic N).1 u (-v) l]
  have hneg : jetCoeff N (-v) l = -jetCoeff N v l := by
    have := (hBasic N).2.1 (-1 : ℂ) v l
    simpa [neg_one_smul] using this
  rw [hneg, ← sub_eq_add_neg]

private theorem d4c_ideal_zero {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)}
    (hU : IsOpen U) (m : ℕ) : (fun _ : Fin p → ℂ => (0 : ℂ)) ∈ k5LocIdeal S U m := by
  intro x hx
  refine ⟨U, hU, hx, Subset.rfl, ?_⟩
  induction m with
  | zero => exact analyticOnNhd_const
  | succ k ih => exact ⟨fun _ _ => 0, fun _ _ => ih, fun _ _ => by simp⟩

private theorem d4c_ideal_restrict (hId : T_5_ideal_calculus)
    {p : ℕ} {S : Finset (Fin p)} {U V : Set (Fin p → ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {m : ℕ} {f : (Fin p → ℂ) → ℂ} (hf : f ∈ k5LocIdeal S U m) :
    f ∈ k5LocIdeal S V m :=
  (hId p S U hU).2.2.2.2.2.2.2.2.2.2.1 m f V hV hVU hf

private theorem d4c_jet_mono (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} (hU : IsOpen U)
    {N d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {f g : ℂ × (Fin p → ℂ) → ℂ}
    (h : D4cJetEq S U N d₂ f g) : D4cJetEq S U N d₁ f g :=
  fun l hl => hCalc.2.2.2.2.1 p S U hU _ (Nat.add_le_add_right hle 1) (h l hl)

private theorem d4c_jet_restrict (hId : T_5_ideal_calculus)
    {p : ℕ} {S : Finset (Fin p)} {U V : Set (Fin p → ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {N d : ℕ} {f g : ℂ × (Fin p → ℂ) → ℂ}
    (h : D4cJetEq S U N d f g) : D4cJetEq S V N d f g :=
  fun l hl => d4c_ideal_restrict hId hU hV hVU (h l hl)

private theorem d4c_jet_sum (hEng : T_5_9_jet_ode_implicit_prefix_v1) (hId : T_5_ideal_calculus)
    {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} {r : ℝ} {N D : ℕ}
    (hU : IsOpen U) (hr : 0 < r) {ι : Type*} (s : Finset ι)
    (f g : ι → ℂ × (Fin p → ℂ) → ℂ)
    (hf : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) (ball 0 r ×ˢ U))
    (hg : ∀ i ∈ s, AnalyticOnNhd ℂ (g i) (ball 0 r ×ˢ U))
    (hj : ∀ i ∈ s, D4cJetEq S U N D (f i) (g i)) :
    D4cJetEq S U N D (fun q => ∑ i ∈ s, f i q) (fun q => ∑ i ∈ s, g i q) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro l _
    refine (hId p S U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (d4c_ideal_zero hU _) fun y _ => ?_
    simp [ampTaylorCoeff]
  | @insert a t ha ih =>
    have hf_t : AnalyticOnNhd ℂ (fun q => ∑ i ∈ t, f i q) (ball 0 r ×ˢ U) :=
      fun q hq => d4c_an_finset_sum t (fun i => f i) fun i hi => hf i (Finset.mem_insert_of_mem hi) q hq
    have hg_t : AnalyticOnNhd ℂ (fun q => ∑ i ∈ t, g i q) (ball 0 r ×ˢ U) :=
      fun q hq => d4c_an_finset_sum t (fun i => g i) fun i hi => hg i (Finset.mem_insert_of_mem hi) q hq
    have hadd := ((hEng.1 p S U r N D hU hr).1 (f a) (g a)
      (fun q => ∑ i ∈ t, f i q) (fun q => ∑ i ∈ t, g i q)
      (hf a (Finset.mem_insert_self a t)) (hg a (Finset.mem_insert_self a t)) hf_t hg_t
      (hj a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg i (Finset.mem_insert_of_mem hi))
          (fun i hi => hj i (Finset.mem_insert_of_mem hi)))).1
    intro l hl
    refine (hId p S U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (hadd l hl) fun x _ => ?_
    congr 1; funext ε; simp only [Finset.sum_insert ha]

private def d4cToPoint : (Fin 4 → ℂ) →ₗ[ℂ] Point where
  toFun y idx := y (finProdFinEquiv idx)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def d4cFromPoint : Point →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x k := x (finProdFinEquiv.symm k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def d4cPointEquiv : (Fin 4 → ℂ) ≃ₗᵢ[ℂ] Point where
  toLinearMap := d4cToPoint
  invFun := d4cFromPoint
  left_inv y := by ext k; simp [d4cToPoint, d4cFromPoint]
  right_inv x := by ext idx; simp [d4cToPoint, d4cFromPoint]
  norm_map' y := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
      intro idx; exact norm_le_pi_norm y (finProdFinEquiv idx)
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro k
      have h := norm_le_pi_norm (d4cToPoint y) (finProdFinEquiv.symm k)
      simpa [d4cToPoint] using h

private theorem d4c_pointEquiv_apply (y : Fin 4 → ℂ) (idx : Index) :
    d4cPointEquiv y idx = y (finProdFinEquiv idx) := rfl

private theorem d4c_pointEquiv_symm_apply (x : Point) (k : Fin 4) :
    d4cPointEquiv.symm x k = x (finProdFinEquiv.symm k) := rfl

private theorem d4c_matrix_inv_reindex (A : Matrix Index Index ℂ) (hdet : A.det ≠ 0) :
    let B : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => A (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
    B.det ≠ 0 ∧ ∀ a b : Index, A⁻¹ a b = B⁻¹ (finProdFinEquiv a) (finProdFinEquiv b) := by
  intro B
  have hB_eq : B = Matrix.reindex finProdFinEquiv finProdFinEquiv A := by
    ext i j; rfl
  have hBdet : B.det ≠ 0 := by rw [hB_eq, Matrix.det_reindex_self]; exact hdet
  refine ⟨hBdet, fun a b => ?_⟩
  let C : Matrix Index Index ℂ := Matrix.of fun p q => (B⁻¹) (finProdFinEquiv p) (finProdFinEquiv q)
  have hAC : A * C = 1 := by
    ext p q
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hBdet))
      (finProdFinEquiv p)) (finProdFinEquiv q)
    simp only [Matrix.mul_apply, Matrix.one_apply] at hmul ⊢
    have hsum_eq : ∑ j : Index, A p j * C j q = ∑ k : Fin 4, B (finProdFinEquiv p) k * B⁻¹ k (finProdFinEquiv q) :=
      Fintype.sum_equiv finProdFinEquiv _ _ fun j => by
        simp only [B, C, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [hsum_eq, hmul]; simp [finProdFinEquiv.injective.eq_iff]
  rw [Matrix.inv_eq_right_inv hAC]; rfl

private theorem d4c_jacobian_eq_k5PD {f : Point → Point} {y : Fin 4 → ℂ}
    (hf : DifferentiableAt ℂ f (d4cPointEquiv y)) (a b : Index) :
    ActualNonlinearMetricPullback.jacobian f (d4cPointEquiv y) a b =
      k5PD (finProdFinEquiv b) (fun w : Fin 4 → ℂ => f (d4cPointEquiv w) a) y := by
  have h1 : ActualNonlinearMetricPullback.jacobian f (d4cPointEquiv y) a b =
      fderiv ℂ f (d4cPointEquiv y) (Pi.single b (1 : ℂ)) a := by
    unfold ActualNonlinearMetricPullback.jacobian
    rw [LinearMap.toMatrix'_apply]; rfl
  have h2 : fderiv ℂ (fun w : Fin 4 → ℂ => f (d4cPointEquiv w) a) y =
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).comp
        (fderiv ℂ f (d4cPointEquiv y))).comp d4cPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap := by
    have hhd := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp
      (d4cPointEquiv y) hf.hasFDerivAt).comp y d4cPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    exact hhd.fderiv
  have h3 : d4cPointEquiv (Pi.single (finProdFinEquiv b) (1 : ℂ)) = Pi.single b (1 : ℂ) := by
    ext idx; rw [d4c_pointEquiv_apply]
    by_cases h : idx = b
    · subst h; simp
    · have hne : finProdFinEquiv idx ≠ finProdFinEquiv b := fun he => h (finProdFinEquiv.injective he)
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne h]
  rw [h1]; unfold k5PD; rw [h2]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  change fderiv ℂ f (d4cPointEquiv y) (Pi.single b 1) a = fderiv ℂ f (d4cPointEquiv y) (d4cPointEquiv (Pi.single (finProdFinEquiv b) 1)) a
  rw [h3]

private theorem d4c_isOpen_k5Tube (δ R : ℝ) : IsOpen (k5Tube δ R) := by
  have hlt : ∀ i : Fin 5, ∀ c : ℝ, IsOpen {z : P9Pt | ‖z i‖ < c} := fun i c =>
    isOpen_lt (continuous_norm.comp (continuous_apply i)) continuous_const
  exact (hlt 0 δ).inter ((hlt 1 δ).inter ((hlt 3 δ).inter ((hlt 2 R).inter (hlt 4 R))))

private theorem d4c_isOpen_U6 (rPt R' : ℝ) :
    IsOpen {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'} := by
  have h1 : IsOpen {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt} := by
    rw [show {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt} =
      ⋂ k : Fin 4, {w : Fin 6 → ℂ | ‖w (Fin.castAdd 2 k)‖ < rPt} by ext; simp]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
  exact h1.inter ((isOpen_lt (continuous_norm.comp (continuous_apply (4 : Fin 6))) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_apply (5 : Fin 6))) continuous_const))

private theorem d4c_iteratedFDeriv_comp_clm {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L : E →L[ℂ] F) {f : F → G} {x : E} (hf : AnalyticAt ℂ f (L x)) (m : ℕ) :
    iteratedFDeriv ℂ m (f ∘ L) x =
      (iteratedFDeriv ℂ m f (L x)).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨r, hr, hAn⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  have hU : IsOpen (Metric.ball (L x) r) := Metric.isOpen_ball
  have hLU : IsOpen (L ⁻¹' Metric.ball (L x) r) := hU.preimage L.continuous
  have hx : x ∈ L ⁻¹' Metric.ball (L x) r := Metric.mem_ball_self hr
  have hg : ContDiffOn ℂ m f (Metric.ball (L x) r) :=
    fun y hy => (hAn y hy).contDiffAt.contDiffWithinAt.of_le le_top
  have key := L.iteratedFDerivWithin_comp_right hg hU.uniqueDiffOn hLU.uniqueDiffOn hx (i := m) le_rfl
  rwa [iteratedFDerivWithin_of_isOpen m hLU hx,
    iteratedFDerivWithin_of_isOpen m hU (Metric.mem_ball_self hr)] at key

private theorem d4c_ideal_of_spatial_fin4
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hTrunc : T_6_jet_coeff_trunc_formula)
    {N D : ℕ} {rε ρ : ℝ} (hrε : 0 < rε) (_hρ : 0 < ρ)
    {f₁ f₂ : ℂ × Point → ℂ}
    (hf₁ : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => f₁ (u.1, d4cPointEquiv u.2)) (ball 0 rε ×ˢ ball 0 ρ))
    (hf₂ : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => f₂ (u.1, d4cPointEquiv u.2)) (ball 0 rε ×ˢ ball 0 ρ))
    (hsp : SpatialJetEqAtMarkV2 N D
      (fun x => jetTrunc N (fun ε => f₁ (ε, x))) (fun x => jetTrunc N (fun ε => f₂ (ε, x)))) :
    D4cJetEq Finset.univ (ball (0 : Fin 4 → ℂ) ρ) N D
      (fun u => f₁ (u.1, d4cPointEquiv u.2)) (fun u => f₂ (u.1, d4cPointEquiv u.2)) := by
  intro l hl
  have hdiff_an : AnalyticOnNhd ℂ
      (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₁ (ε, d4cPointEquiv y) - f₂ (ε, d4cPointEquiv y)) l)
      (ball 0 ρ) :=
    d4c_anOn_ampTaylorCoeff isOpen_ball hrε (fun u hu => d4c_an_sub (hf₁ u hu) (hf₂ u hu)) l
  rw [hCalc.1 4 Finset.univ (ball 0 ρ) isOpen_ball (D + 1) _ hdiff_an]
  intro y hy hy0 L hL _
  have hy_eq : y = 0 := funext fun i => hy0 i (Finset.mem_univ i)
  subst hy_eq
  let v : Fin L.length → Fin 4 := fun r => L.get r
  have hv_eq : List.ofFn v = L := List.ofFn_get L
  rw [← hv_eq, ← hCalc.2.2.2.2.2.1 4 (ball 0 ρ) isOpen_ball _ hdiff_an L.length 0 hy v]
  have hfn_eq : (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₁ (ε, d4cPointEquiv y) - f₂ (ε, d4cPointEquiv y)) l) =ᶠ[𝓝 (0 : Fin 4 → ℂ)]
      ((fun y : Fin 4 → ℂ => jetCoeff N (jetTrunc N (fun ε => f₁ (ε, d4cPointEquiv y))) l) -
       (fun y : Fin 4 → ℂ => jetCoeff N (jetTrunc N (fun ε => f₂ (ε, d4cPointEquiv y))) l)) := by
    filter_upwards [isOpen_ball.mem_nhds hy] with y hy'
    have ha1 := d4c_an_slice_fst (hf₁ (0, y) ⟨Metric.mem_ball_self hrε, hy'⟩)
    have ha2 := d4c_an_slice_fst (hf₂ (0, y) ⟨Metric.mem_ball_self hrε, hy'⟩)
    change ampTaylorCoeff (fun ε => f₁ (ε, d4cPointEquiv y) - f₂ (ε, d4cPointEquiv y)) l =
      jetCoeff N (jetTrunc N (fun ε => f₁ (ε, d4cPointEquiv y))) l -
      jetCoeff N (jetTrunc N (fun ε => f₂ (ε, d4cPointEquiv y))) l
    rw [d4c_ampTaylorCoeff_sub_lin ha1 ha2 l, hTrunc N _ l, hTrunc N _ l]; simp [hl]
  rw [(Filter.EventuallyEq.iteratedFDeriv ℂ hfn_eq L.length).eq_of_nhds]
  have h1a : AnalyticAt ℂ (fun x : Point => jetCoeff N (jetTrunc N (fun ε => f₁ (ε, x))) l) (d4cPointEquiv 0) := by
    rw [map_zero]; exact (hsp.1 l hl).1
  have h2a : AnalyticAt ℂ (fun x : Point => jetCoeff N (jetTrunc N (fun ε => f₂ (ε, x))) l) (d4cPointEquiv 0) := by
    rw [map_zero]; exact (hsp.1 l hl).2
  have hsub_ifd : iteratedFDeriv ℂ L.length
      ((fun y : Fin 4 → ℂ => jetCoeff N (jetTrunc N (fun ε => f₁ (ε, d4cPointEquiv y))) l) -
       (fun y : Fin 4 → ℂ => jetCoeff N (jetTrunc N (fun ε => f₂ (ε, d4cPointEquiv y))) l)) 0 = 0 := by
    let hE : (Fin 4 → ℂ) →L[ℂ] Point := d4cPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap
    have hcd1 : ContDiffAt ℂ (L.length : WithTop ℕ∞) ((fun x : Point => jetCoeff N (jetTrunc N (fun ε => f₁ (ε, x))) l) ∘ hE) 0 :=
      (h1a.comp (hE.analyticAt 0)).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ (L.length : WithTop ℕ∞) ((fun x : Point => jetCoeff N (jetTrunc N (fun ε => f₂ (ε, x))) l) ∘ hE) 0 :=
      (h2a.comp (hE.analyticAt 0)).contDiffAt.of_le le_top
    change iteratedFDeriv ℂ L.length
      (((fun x : Point => jetCoeff N (jetTrunc N (fun ε => f₁ (ε, x))) l) ∘ hE) -
       ((fun x : Point => jetCoeff N (jetTrunc N (fun ε => f₂ (ε, x))) l) ∘ hE)) 0 = 0
    rw [iteratedFDeriv_sub_apply hcd1 hcd2,
      d4c_iteratedFDeriv_comp_clm hE h1a L.length,
      d4c_iteratedFDeriv_comp_clm hE h2a L.length]
    have hm : L.length ≤ D := Nat.lt_succ_iff.mp hL
    have heq := hsp.2 l hl L.length hm
    change (iteratedFDeriv ℂ L.length _ (d4cPointEquiv 0)).compContinuousLinearMap _ -
      (iteratedFDeriv ℂ L.length _ (d4cPointEquiv 0)).compContinuousLinearMap _ = 0
    rw [map_zero, heq, sub_self]
  rw [hsub_ifd]; rfl

private theorem d4c_locIdeal_of_open_cover
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} (hU : IsOpen U) {m : ℕ}
    {f : (Fin p → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hcov : ∀ x ∈ U, (∀ i ∈ S, x i = 0) → ∃ V : Set (Fin p → ℂ), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ f ∈ k5LocIdeal S V m) :
    f ∈ k5LocIdeal S U m := by
  rw [hCalc.1 p S U hU m f hf]
  intro x hx hx0 L hL hLS
  obtain ⟨V, hVO, hxV, hVU, hfV⟩ := hcov x hx hx0
  have h1 := (hCalc.1 p S V hVO m f (hf.mono hVU)).mp hfV x hxV hx0 L hL hLS
  exact h1

private theorem d4c_compact_sky_ball_cover
    {P : P9Pt → Prop} (hP : ∀ z, CompactModelSky z → ∃ ρ : ℝ, 0 < ρ ∧ ∀ w ∈ ball z ρ, P w) :
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧ ∀ w ∈ k5Tube δ R, P w := by
  let K : Set P9Pt := {z | CompactModelSky z}
  have hK_cpt : IsCompact K := by
    let e : (ℂ × ℂ) → P9Pt := fun p => ![0, 0, p.1, 0, p.2]
    have hcont : Continuous e := continuous_pi fun q => by
      fin_cases q <;> dsimp only [e]
      · exact continuous_const
      · exact continuous_const
      · exact continuous_fst
      · exact continuous_const
      · exact continuous_snd
    have himg : K = e '' (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) := by
      ext z; constructor
      · rintro ⟨⟨h0, h1, h3⟩, h2, h4⟩
        refine ⟨(z 2, z 4), ⟨by simpa using h2, by simpa using h4⟩, ?_⟩
        ext q; fin_cases q <;> simp [e, h0, h1, h3]
      · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
        exact ⟨⟨rfl, rfl, rfl⟩, by simpa [e] using h1, by simpa [e] using h2⟩
    rw [himg]
    exact ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).image hcont
  choose ρ hρ_pos hρ_P using hP
  have hcov : K ⊆ ⋃ z : {z // z ∈ K}, ball z.1 (ρ z.1 z.2 / 2) := fun z hz =>
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hρ_pos z hz))⟩
  obtain ⟨s, hs⟩ := hK_cpt.elim_finite_subcover (fun z : {z // z ∈ K} => ball z.1 (ρ z.1 z.2 / 2))
    (fun _ => isOpen_ball) hcov
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0K : (0 : P9Pt) ∈ K := ⟨⟨rfl, rfl, rfl⟩, by simp, by simp⟩
    have h0 := hs h0K; rw [hemp] at h0; simp at h0
  let ε : ℝ := s.inf' hne (fun z => ρ z.1 z.2 / 2)
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hne).mpr fun z _ => half_pos (hρ_pos z.1 z.2)
  refine ⟨ε, 1 + ε, hε_pos, by linarith, fun w hw => ?_⟩
  let pr : ℂ → ℂ := fun c => if ‖c‖ ≤ 1 then c else (1 / ‖c‖ : ℝ) • c
  have hpr_le : ∀ c : ℂ, ‖pr c‖ ≤ 1 := fun c => by
    dsimp only [pr]; split_ifs with hc
    · exact hc
    · have hpos : (0 : ℝ) < ‖c‖ := lt_trans zero_lt_one (not_le.mp hc)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp; rfl
  have hpr_dist : ∀ c : ℂ, ‖c‖ < 1 + ε → ‖c - pr c‖ < ε := fun c hc => by
    dsimp only [pr]; split_ifs with hle
    · rw [sub_self, norm_zero]; exact hε_pos
    · have h1 : (1 : ℝ) < ‖c‖ := not_le.mp hle
      have hpos : (0 : ℝ) < ‖c‖ := lt_trans zero_lt_one h1
      have hrew : c - (1 / ‖c‖ : ℝ) • c = ((1 : ℝ) - 1 / ‖c‖) • c := by rw [sub_smul, one_smul]
      rw [hrew, norm_smul, Real.norm_of_nonneg (by rw [sub_nonneg]; exact div_le_one_of_le₀ h1.le hpos.le)]
      have hmul : (1 - 1 / ‖c‖) * ‖c‖ = ‖c‖ - 1 := by field_simp
      rw [hmul]; linarith
  let z' : P9Pt := ![0, 0, pr (w 2), 0, pr (w 4)]
  have hz'K : z' ∈ K := ⟨⟨rfl, rfl, rfl⟩, hpr_le (w 2), hpr_le (w 4)⟩
  obtain ⟨z, hz_s, hzb⟩ := Set.mem_iUnion₂.mp (hs hz'K)
  have hε_le : ε ≤ ρ z.1 z.2 / 2 := Finset.inf'_le _ hz_s
  have hdist_wz' : dist w z' < ε := by
    rw [dist_eq_norm, pi_norm_lt_iff hε_pos]; intro q; fin_cases q
    · simpa [z'] using hw.1
    · simpa [z'] using hw.2.1
    · simpa [z'] using hpr_dist (w 2) hw.2.2.2.1
    · simpa [z'] using hw.2.2.1
    · simpa [z'] using hpr_dist (w 4) hw.2.2.2.2
  have hdw : w ∈ ball z.1 (ρ z.1 z.2) := by
    rw [Metric.mem_ball]; calc dist w z.1 ≤ dist w z' + dist z' z.1 := dist_triangle w z' z.1
      _ < ε + ρ z.1 z.2 / 2 := add_lt_add hdist_wz' (Metric.mem_ball.mp hzb)
      _ ≤ ρ z.1 z.2 / 2 + ρ z.1 z.2 / 2 := by linarith
      _ = ρ z.1 z.2 := add_halves _
  exact hρ_P z.1 z.2 w hdw

private theorem d4c_contact_of_jet
    (hTrunc : T_6_jet_coeff_trunc_formula) (hBasic : T_5_jet_coeff_basic)
    (hId : T_5_ideal_calculus)
    {U : Set P9Pt} {r : ℝ} {N d : ℕ} (hU : IsOpen U) (hr : 0 < r)
    {f₁ f₂ : ℂ × P9Pt → ℂ}
    (hf₁ : AnalyticOnNhd ℂ f₁ (ball 0 r ×ˢ U)) (hf₂ : AnalyticOnNhd ℂ f₂ (ball 0 r ×ˢ U))
    (hj : D4cJetEq k5NormalIdx U N d f₁ f₂) :
    ContactNormalJetEq N d U
      (fun z => jetTrunc N (fun ε => f₁ (ε, z))) (fun z => jetTrunc N (fun ε => f₂ (ε, z))) := by
  intro l hl
  have hrew : ∀ z ∈ U, jetCoeff N (jetTrunc N (fun ε => f₁ (ε, z)) - jetTrunc N (fun ε => f₂ (ε, z))) l =
      ampTaylorCoeff (fun ε => f₁ (ε, z) - f₂ (ε, z)) l := fun z hz => by
    rw [d4c_jetCoeff_sub hBasic N _ _ l, hTrunc N _ l, hTrunc N _ l]; simp only [hl, ↓reduceIte]
    have ha1 := d4c_an_slice_fst (hf₁ (0, z) ⟨Metric.mem_ball_self hr, hz⟩)
    have ha2 := d4c_an_slice_fst (hf₂ (0, z) ⟨Metric.mem_ball_self hr, hz⟩)
    exact (d4c_ampTaylorCoeff_sub_lin ha1 ha2 l).symm
  exact (hId 5 k5NormalIdx U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (hj l hl) fun z hz => (hrew z hz).symm

/-- Analytic identity theorem from vanishing of all `iteratedFDeriv ℂ m` at a point `x₀ ∈ ball x₀ r`. -/
private theorem d4c_analytic_eq_zero_of_iteratedFDeriv {d : ℕ} {x₀ : Fin d → ℂ} {r : ℝ}
    (hr : 0 < r) {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (ball x₀ r))
    (h0 : ∀ m : ℕ, iteratedFDeriv ℂ m f x₀ = 0) :
    ∀ y ∈ ball x₀ r, f y = 0 := by
  have hline_deriv : ∀ (v : Fin d → ℂ) (R : ℝ), (∀ t ∈ ball (0 : ℂ) R, x₀ + t • v ∈ ball x₀ r) →
      ∀ n : ℕ, ∀ t ∈ ball (0 : ℂ) R,
        iteratedDeriv n (fun s : ℂ => f (x₀ + s • v)) t =
          iteratedFDeriv ℂ n f (x₀ + t • v) (fun _ => v) := by
    intro v R hmap n
    induction n with
    | zero => intro t _; simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
    | succ n ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have hEv : iteratedDeriv n (fun s : ℂ => f (x₀ + s • v)) =ᶠ[𝓝 t]
          fun s => iteratedFDeriv ℂ n f (x₀ + s • v) (fun _ => v) :=
        Filter.Eventually.mono (isOpen_ball.mem_nhds ht) fun s hs => ih s hs
      rw [hEv.deriv_eq]
      have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) f (x₀ + t • v) := (hf _ (hmap t ht)).contDiffAt
      have hdiff_ifd : DifferentiableAt ℂ (iteratedFDeriv ℂ n f) (x₀ + t • v) :=
        hcd.differentiableAt_iteratedFDeriv (by simp)
      have hl : HasDerivAt (fun s : ℂ => x₀ + s • v) v t := by
        have h := (hasDerivAt_const t x₀).add ((hasDerivAt_id t).smul_const v)
        rw [zero_add, one_smul] at h; exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have hcomp := ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Fin d → ℂ) ℂ (fun _ => v)).hasFDerivAt.comp
        (x₀ + t • v) hdiff_ifd.hasFDerivAt).comp_hasDerivAt t hl
      change deriv (((⇑(ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Fin d → ℂ) ℂ (fun _ => v))) ∘
        iteratedFDeriv ℂ n f) ∘ fun s => x₀ + s • v) t = _
      rw [hcomp.deriv]
      change (fderiv ℂ (iteratedFDeriv ℂ n f) (x₀ + t • v) v) (fun _ => v) = _
      rw [iteratedFDeriv_succ_apply_left]; rfl
  intro y hy
  by_cases hyx : y = x₀
  · subst hyx
    have h := congrArg (fun M => M (Fin.elim0)) (h0 0)
    simpa [iteratedFDeriv_zero_apply] using h
  · let v : Fin d → ℂ := y - x₀
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    have hv_lt : ‖v‖ < r := by simpa [v, Metric.mem_ball, dist_eq_norm] using hy
    let R : ℝ := (1 + r / ‖v‖) / 2
    have h1R : 1 < R := by
      have : 1 < r / ‖v‖ := (one_lt_div hv_pos).mpr hv_lt
      dsimp only [R]; linarith
    have hR_mul : R * ‖v‖ < r := by
      have h1 : R * ‖v‖ = (‖v‖ + r) / 2 := by dsimp only [R]; field_simp
      rw [h1]; linarith
    have hmap : ∀ t ∈ ball (0 : ℂ) R, x₀ + t • v ∈ ball x₀ r := fun t ht => by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      have ht_lt : ‖t‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using ht
      exact lt_trans (mul_lt_mul_of_pos_right ht_lt hv_pos) hR_mul
    have hφ_diff : DifferentiableOn ℂ (fun s : ℂ => f (x₀ + s • v)) (ball (0 : ℂ) R) := fun s hs =>
      ((hf _ (hmap s hs)).differentiableAt.comp s
        ((differentiableAt_const x₀).add (differentiableAt_id.smul_const v))).differentiableWithinAt
    have h1b : (1 : ℂ) ∈ ball (0 : ℂ) R := by rw [Metric.mem_ball, dist_zero_right, norm_one]; exact h1R
    have hsum := Complex.hasSum_taylorSeries_on_ball hφ_diff h1b
    have hterm0 : ∀ n : ℕ, (n.factorial : ℂ)⁻¹ • ((1 : ℂ) - 0) ^ n •
        iteratedDeriv n (fun s : ℂ => f (x₀ + s • v)) 0 = 0 := fun n => by
      rw [hline_deriv v R hmap n 0 (Metric.mem_ball_self (lt_trans zero_lt_one h1R))]
      simp only [zero_smul, add_zero, h0 n, zero_apply, smul_zero]
    have hsum0 : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • ((1 : ℂ) - 0) ^ n •
        iteratedDeriv n (fun s : ℂ => f (x₀ + s • v)) 0) 0 := by
      simpa only [hterm0] using hasSum_zero
    have hφ1 : f (x₀ + (1 : ℂ) • v) = 0 := hsum.unique hsum0
    simpa [v] using hφ1

private theorem d4c_jetTrunc_zero_eq_of_jetTrunc_eq
    (hTrunc : T_6_jet_coeff_trunc_formula)
    {N : ℕ} {f g : ℂ → ℂ} (h : jetTrunc N f = jetTrunc N g) :
    jetTrunc 0 f = jetTrunc 0 g := by
  have h0 : ampTaylorCoeff f 0 = ampTaylorCoeff g 0 := by
    have h1 := congrArg (fun u => jetCoeff N u 0) h
    rw [hTrunc N f 0, hTrunc N g 0] at h1
    simpa using h1
  unfold jetTrunc jetTruncPoly
  congr 1; rw [Finset.sum_range_one, Finset.sum_range_one, h0]

private theorem d4c_jetTrunc_zero_eq_alg_of_jetTrunc_eq
    (hTrunc : T_6_jet_coeff_trunc_formula) (hBasic : T_5_jet_coeff_basic)
    {N : ℕ} {f : ℂ → ℂ} {c : ℂ} (h : jetTrunc N f = algebraMap ℂ (JetAlgebra N) c) :
    jetTrunc 0 f = algebraMap ℂ (JetAlgebra 0) c := by
  have h0 : ampTaylorCoeff f 0 = c := by
    have h1 := congrArg (fun u => jetCoeff N u 0) h
    rw [hTrunc N f 0] at h1; simp only [Nat.zero_le, ↓reduceIte] at h1
    have h2 : jetCoeff N (algebraMap ℂ (JetAlgebra N) c) 0 = c := by
      simpa using (hBasic N).2.2.2.1 c 0
    exact h1.trans h2
  have hconst : jetTrunc 0 (fun _ : ℂ => c) = algebraMap ℂ (JetAlgebra 0) c := by
    apply (hBasic 0).2.2.2.2.2
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rw [hTrunc 0 _ 0, (hBasic 0).2.2.2.1 c 0]
    simp [ampTaylorCoeff]
  rw [← hconst]; unfold jetTrunc jetTruncPoly
  congr 1; rw [Finset.sum_range_one, Finset.sum_range_one, h0]; simp [ampTaylorCoeff]

private theorem d4c_launchFiniteMetricTransport_zero
    (hTrunc : T_6_jet_coeff_trunc_formula) (hBasic : T_5_jet_coeff_basic)
    {N : ℕ} {P : GenerationPresentation} {Λ : ℂ} {D : GenerationDomains}
    {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow}
    (h : IsLaunchFiniteMetricTransport N P Λ D L A) :
    IsLaunchFiniteMetricTransport 0 P Λ D L A := by
  obtain ⟨h1, ⟨ρ, K, T, hρ, hK, hT, hgeo, hinv, h0, hdf⟩, hpb⟩ := h
  refine ⟨h1, ⟨ρ, K, T, hρ, hK, hT, hgeo, fun x hx q => ?_, fun q => ?_, fun v q => ?_⟩, fun x hx a b => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hinv x hx q
    exact ⟨d4c_jetTrunc_zero_eq_of_jetTrunc_eq hTrunc a1,
      d4c_jetTrunc_zero_eq_alg_of_jetTrunc_eq hTrunc hBasic a2,
      d4c_jetTrunc_zero_eq_alg_of_jetTrunc_eq hTrunc hBasic a3⟩
  · obtain ⟨a1, a2⟩ := h0 q
    exact ⟨by simpa using d4c_jetTrunc_zero_eq_alg_of_jetTrunc_eq hTrunc hBasic (c := 0) (by simpa using a1),
      by simpa using d4c_jetTrunc_zero_eq_alg_of_jetTrunc_eq hTrunc hBasic (c := 0) (by simpa using a2)⟩
  · obtain ⟨a1, a2⟩ := hdf v q
    exact ⟨d4c_jetTrunc_zero_eq_alg_of_jetTrunc_eq hTrunc hBasic a1,
      d4c_jetTrunc_zero_eq_alg_of_jetTrunc_eq hTrunc hBasic a2⟩
  · exact d4c_jetTrunc_zero_eq_of_jetTrunc_eq hTrunc (hpb x hx a b)

private theorem d4c_flat_to_phys_sky_hitBase (c : Bool × Bool) (z : P9Pt) (hz : z ∈ k5Sky) :
    hitBase c (generationFlatToPhysical z) = 0 := by
  ext a
  have h0 := hz.1; have h1 := hz.2.1; have h3 := hz.2.2
  unfold hitBase generationFlatToPhysical
  split_ifs <;> simp [h0, h1, h3]

private theorem d4c_flat_to_phys_k5Transition_sky (P : GenerationPresentation) (hP : IsGenerationPresentation P)
    (i j : K5Chart) (z : P9Pt) (hz : CompactModelSkyOverlap i j z) :
    let ci := P.physicalChart i; let cj := P.physicalChart j; let w := generationFlatToPhysical z
    physicalSkyOverlapBuffer 1 ci cj w ∧
      (![0, 0, 0, (rechartHitDirection ci cj w).1, (rechartHitDirection ci cj w).2] : P9Pt) =
        generationFlatToPhysical (k5Transition i j z) := by
  intro ci cj w
  have hci : ci = (!i.2, !i.1) := hP.2.2.2.1 i
  have hcj : cj = (!j.2, !j.1) := hP.2.2.2.1 j
  have hne1 : ci.1 ≠ cj.1 → w 3 ≠ 0 := fun hne => by
    rw [hci, hcj] at hne
    have hij2 : i.2 ≠ j.2 := fun h => hne (by simp [h])
    dsimp only [w, generationFlatToPhysical]; simp only [Matrix.cons_val]
    exact neg_ne_zero.mpr (hz.2.1.2 hij2)
  have hne2 : ci.2 ≠ cj.2 → w 4 ≠ 0 := fun hne => by
    rw [hci, hcj] at hne
    have hij1 : i.1 ≠ j.1 := fun h => hne (by simp [h])
    dsimp only [w, generationFlatToPhysical]; simp only [Matrix.cons_val]
    exact neg_ne_zero.mpr (hz.2.1.1 hij1)
  have hr1 : rechartHitAngle ci.1 cj.1 (w 3) = -(k5Transition i j z 2) := by
    rw [hci, hcj]
    rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
    cases i1 <;> cases j1 <;> cases i2 <;> cases j2 <;>
      simp [w, rechartHitAngle, generationFlatToPhysical, k5Transition, k5FlipPi, k5FlipKappa, inv_neg]
  have hr2 : rechartHitAngle ci.2 cj.2 (w 4) = -(k5Transition i j z 4) := by
    rw [hci, hcj]
    rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
    cases i1 <;> cases j1 <;> cases i2 <;> cases j2 <;>
      simp [w, rechartHitAngle, generationFlatToPhysical, k5Transition, k5FlipPi, k5FlipKappa, inv_neg]
  have hw0 : hitBase ci w = 0 := d4c_flat_to_phys_sky_hitBase ci z hz.1.1
  have hbuf : physicalSkyOverlapBuffer 1 ci cj w := by
    refine ⟨by rw [hw0, norm_zero]; norm_num, ?_, ?_, hne1, hne2, ?_, ?_⟩
    · dsimp only [w, generationFlatToPhysical]; simp only [Matrix.cons_val, norm_neg]; exact lt_of_le_of_lt hz.1.2.1 (by norm_num)
    · dsimp only [w, generationFlatToPhysical]; simp only [Matrix.cons_val, norm_neg]; exact lt_of_le_of_lt hz.1.2.2 (by norm_num)
    · dsimp only [rechartHitDirection]; rw [hr1, norm_neg]; exact lt_of_le_of_lt hz.2.2.2.1 (by norm_num)
    · dsimp only [rechartHitDirection]; rw [hr2, norm_neg]; exact lt_of_le_of_lt hz.2.2.2.2 (by norm_num)
  refine ⟨hbuf, ?_⟩
  ext q; fin_cases q <;> simp [generationFlatToPhysical, rechartHitDirection,
    hz.2.2.1.1, hz.2.2.1.2.1, hz.2.2.1.2.2, hr1, hr2]

/-- Pointwise identity: on the stored overlap, `.hit i j s` agrees identically with `.contact i j s`. -/
private theorem d4c_storedHit_eq_contact_of_fresh {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {S : RayTuple K5Chart} {g : MetricField}
    (hG : IsStoredRayGeometry D Y S) (hFr : IsLaunchFreshStoredOptics P D Y S g)
    (i j : K5Chart) (z : P9Pt) (hz : z ∈ S.2.1 i j) (s : Fin 5) :
    Y (.hit i j s) z = Y (.contact i j s) z := by
  obtain ⟨U, O, φ, α, c, Q, G1, G2, G3, G4, G5⟩ := S
  obtain ⟨-, -, -, -, -, -, -, hatlas, -, hrel⟩ := hG
  obtain ⟨hφ_eq, -⟩ := hrel i j z hz
  obtain ⟨A, B, x, w, e, f, V, G, F, unit, si, sj, htsg, hτV, -, -, -, -, -, -, hhit, -⟩ := hFr i j z hz
  have hτ_in := htsg.2.2.2.2.2.2 (Y (.hitTime i j) z) hτV
  have hin : (Q (x (Y (.hitTime i j) z)) A B (w (Y (.hitTime i j) z))).2 ∈
      O (Q (x (Y (.hitTime i j) z)) A B (w (Y (.hitTime i j) z))).1 i := hτ_in.1
  have hco : φ (Q (x (Y (.hitTime i j) z)) A B (w (Y (.hitTime i j) z))).1 i
      (Q (x (Y (.hitTime i j) z)) A B (w (Y (.hitTime i j) z))).2 = z := hτ_in.2.1
  have hcoc := hatlas.2.2.2.2.2.2.1 _ i j _ hin (by rwa [hco])
  rw [hhit s]; unfold atlasCoord
  rw [← hcoc.2, hco, hφ_eq]; rfl

private theorem d4c_p57Adapt_apply_zero_one {R : Type} [CommRing R] {Zi Zj : Type} (φ : Zj → Zi)
    (si : Zi → P57State R) (sj : Zj → P57State R) (B : Zj → P57Matrix R) (z : Zj) :
    p57Adapt φ si sj B z 0 1 =
      B z 0 1 * (((sj z).1⁻¹ : Rˣ) : R) * (((si (φ z)).1⁻¹ : Rˣ) : R) := by
  have key : ∀ a b c d a' b' c' d' : R, a = a' → b = b' → c = c' → d = d' →
      !![a, b; c, d] = !![a', b'; c', d'] := fun a b c d a' b' c' d' h1 h2 h3 h4 => by rw [h1, h2, h3, h4]
  have e01 : ∀ a b c d : R, !![a, b; c, d] 0 1 = b := fun _ _ _ _ => rfl
  have hinv : ∀ s : P57State R, (p57Frame s)⁻¹ = !![((s.1⁻¹ : Rˣ) : R), 0; -s.2, (s.1 : R)] := fun s => by
    apply Matrix.inv_eq_left_inv
    rw [p57Frame, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact key _ _ _ _ _ _ _ _ (by rw [Units.inv_mul]; ring) (by ring) (by ring) (by rw [Units.mul_inv]; ring)
  have h01 : ∀ (u v : Rˣ) (a b b00 b01 b10 b11 : R),
      (!![((u⁻¹ : Rˣ) : R), 0; -a, (u : R)] * !![b00, b01; b10, b11] *
        !![(v : R), 0; b, ((v⁻¹ : Rˣ) : R)]) 0 1 = b01 * ((v⁻¹ : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) := by
    intro u v a b b00 b01 b10 b11; rw [Matrix.mul_fin_two, Matrix.mul_fin_two, e01]; ring
  have h := h01 (si (φ z)).1 (sj z).1 (si (φ z)).2 (sj z).2 (B z 0 0) (B z 0 1) (B z 1 0) (B z 1 1)
  rw [← Matrix.eta_fin_two (B z)] at h
  unfold p57Adapt; rw [hinv]; exact h

/-- Pointwise formula for `.affine i j` from `IsLaunchFreshStoredOptics`. -/
private theorem d4c_storedAffine_formula {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {S : RayTuple K5Chart} {g : MetricField}
    (hG : IsStoredRayGeometry D Y S) (hFr : IsLaunchFreshStoredOptics P D Y S g)
    (i j : K5Chart) (z : P9Pt) (hz : z ∈ S.2.1 i j)
    (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) D.affineRadius) :
    (∀ q : Fin 5, Y (.affine i j q.castSucc) (z, t) = Y (.contact i j q) z) ∧
    Y (.affine i j (Fin.last 5)) (z, t) =
      (Y (.multiplier i j false) z)⁻¹ *
        (t - storedOptical Y i j false z 0 1 /
          (Y (.cauchy i 0) z * Y (.cauchy j 0) (storedPoint Y i j z))) ∧
    Y (.cauchy i 0) z ≠ 0 ∧ Y (.cauchy j 0) (storedPoint Y i j z) ≠ 0 := by
  obtain ⟨_, _, φ, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨-, -, -, -, -, -, -, -, -, hrel⟩ := hG
  obtain ⟨hφ, hc, -⟩ := hrel i j z hz
  obtain ⟨_, _, _, _, _, _, _, _, _, unit, si, sj, -, -, -, -, -, -, -, hunit, -, -, -,
    hsi, hsj, -, haff, -⟩ := hFr i j z hz
  obtain ⟨hpt, hlast⟩ := haff t ht
  have ha : ((si z).1 : ℂ) = Y (.cauchy i 0) z := by simpa [p57Column] using congrFun hsi 0
  have hb : ((sj (φ i j z)).1 : ℂ) = Y (.cauchy j 0) (storedPoint Y i j z) := by
    rw [← hφ]; simpa [p57Column] using congrFun hsj 0
  have hu : (unit : ℂ) = Y (.multiplier i j false) z := hunit.trans hc
  refine ⟨fun q => (hpt q).trans (congrFun hφ q), ?_, ?_, ?_⟩
  · rw [hlast]; simp only [p57AffineMap, p57Translation]
    rw [d4c_p57Adapt_apply_zero_one]; simp only [Units.val_inv_eq_inv_val, ha, hb, hu]; ring
  · rw [← ha]; exact Units.ne_zero _
  · rw [← hb]; exact Units.ne_zero _

private theorem d4c_compactSky_mem_chart {D : GenerationDomains} (hbuf : HasCommonSkyBuffer D)
    (i : K5Chart) {x : P9Pt} (hx : CompactModelSky x) : x ∈ D.chart i := by
  obtain ⟨-, hdr, -, -, ⟨δ, hδ, htube⟩, -⟩ := hbuf
  obtain ⟨⟨hs0, hs1, hs3⟩, h2, h4⟩ := hx
  exact htube i ⟨by rw [hs0, norm_zero]; exact hδ, by rw [hs1, norm_zero]; exact hδ,
    by rw [hs3, norm_zero]; exact hδ, lt_of_le_of_lt h2 hdr, lt_of_le_of_lt h4 hdr⟩

private theorem d4c_modelOverlap {D : GenerationDomains} (hdr : 1 < D.directionRadius)
    {i j : K5Chart} {x : P9Pt} (hx : CompactModelSkyOverlap i j x) : ModelSkyOverlap D i j x :=
  ⟨⟨hx.1.1, hx.1.2.1.trans_lt hdr, hx.1.2.2.trans_lt hdr⟩, hx.2.1,
    ⟨hx.2.2.1, hx.2.2.2.1.trans_lt hdr, hx.2.2.2.2.trans_lt hdr⟩⟩

private theorem d4c_compactSky_self_overlap (i : K5Chart) {z : P9Pt} (hz : CompactModelSky z) :
    CompactModelSkyOverlap i i z := by
  have hk : k5Transition i i z = z := by
    ext q; fin_cases q <;> simp [k5Transition]
  refine ⟨hz, ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩, ?_⟩
  rwa [hk]

private theorem d4c_core_sub_parent {D : GenerationDomains} (hDom : HasCommonSkyBuffer D)
    (s : StoredRayComponent) : D.core s ⊆ D.parent s :=
  (hDom.2.2.2.2.2.2.2.2.choose_spec.2 s).2.2.1

private theorem d4c_an_pull_fin4 {f : ℂ × Point → ℂ} (hf : AnalyticAt ℂ f ((0 : ℂ), (0 : Point))) :
    AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => f (u.1, d4cPointEquiv u.2)) ((0 : ℂ), (0 : Fin 4 → ℂ)) :=
  d4c_an_comp_of (f := fun u : ℂ × (Fin 4 → ℂ) => (u.1, d4cPointEquiv u.2)) (g := f)
    (analyticAt_fst.prod (d4c_an_comp_of analyticAt_snd (d4cPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0)))
    (by simpa [map_zero] using hf)

private theorem d4c_an_moser {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (i : K5Chart) (inv : Bool) (q : Fin 5) {x : P9Pt} (hx : x ∈ D.parent (.moser i inv q)) :
    AnalyticAt ℂ (fun e : ℂ × P9Pt => Y e.1 (.moser i inv q) e.2) ((0 : ℂ), x) :=
  d4c_an_comp_of (analyticAt_const.prod analyticAt_id)
    (hAn (.moser i inv q) ((0 : GenerationParam 0), (0 : ℂ), x) ⟨Set.mem_univ _, ⟨Metric.mem_closedBall_self le_rfl, hx⟩⟩)

private theorem d4c_an_contact {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (i j : K5Chart) (q : Fin 5) {x : P9Pt} (hx : x ∈ D.parent (.contact i j q)) :
    AnalyticAt ℂ (fun e : ℂ × P9Pt => Y e.1 (.contact i j q) e.2) ((0 : ℂ), x) :=
  d4c_an_comp_of (analyticAt_const.prod analyticAt_id)
    (hAn (.contact i j q) ((0 : GenerationParam 0), (0 : ℂ), x) ⟨Set.mem_univ _, ⟨Metric.mem_closedBall_self le_rfl, hx⟩⟩)

private theorem d4c_an_multiplier {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (i j : K5Chart) (inv : Bool) {x : P9Pt} (hx : x ∈ D.parent (.multiplier i j inv)) :
    AnalyticAt ℂ (fun e : ℂ × P9Pt => Y e.1 (.multiplier i j inv) e.2) ((0 : ℂ), x) :=
  d4c_an_comp_of (analyticAt_const.prod analyticAt_id)
    (hAn (.multiplier i j inv) ((0 : GenerationParam 0), (0 : ℂ), x) ⟨Set.mem_univ _, ⟨Metric.mem_closedBall_self le_rfl, hx⟩⟩)

private theorem d4c_an_evaluation {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (inv : Bool) (q : Index) {x : MPt} (hx : x ∈ D.parent (.evaluation inv q)) :
    AnalyticAt ℂ (fun e : ℂ × MPt => Y e.1 (.evaluation inv q) e.2) ((0 : ℂ), x) :=
  d4c_an_comp_of (analyticAt_const.prod analyticAt_id)
    (hAn (.evaluation inv q) ((0 : GenerationParam 0), (0 : ℂ), x) ⟨Set.mem_univ _, ⟨Metric.mem_closedBall_self le_rfl, hx⟩⟩)

private theorem d4c_an_density {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (inv : Bool) {x : MPt} (hx : x ∈ D.parent (.density inv)) :
    AnalyticAt ℂ (fun e : ℂ × MPt => Y e.1 (.density inv) e.2) ((0 : ℂ), x) :=
  d4c_an_comp_of (analyticAt_const.prod analyticAt_id)
    (hAn (.density inv) ((0 : GenerationParam 0), (0 : ℂ), x) ⟨Set.mem_univ _, ⟨Metric.mem_closedBall_self le_rfl, hx⟩⟩)

private theorem d4c_an_graph {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (i : K5Chart) {x : MPt × K5Dir} (hx : x ∈ D.parent (.graph i)) :
    AnalyticAt ℂ (fun e : ℂ × (MPt × K5Dir) => Y e.1 (.graph i) e.2) ((0 : ℂ), x) :=
  d4c_an_comp_of (analyticAt_const.prod analyticAt_id)
    (hAn (.graph i) ((0 : GenerationParam 0), (0 : ℂ), x) ⟨Set.mem_univ _, ⟨Metric.mem_closedBall_self le_rfl, hx⟩⟩)

private theorem d4c_an_graphDirectionInverse {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (i : K5Chart) (s : Fin 2) {x : MPt × K5Dir} (hx : x ∈ D.parent (.graphDirectionInverse i s)) :
    AnalyticAt ℂ (fun e : ℂ × (MPt × K5Dir) => Y e.1 (.graphDirectionInverse i s) e.2) ((0 : ℂ), x) :=
  d4c_an_comp_of (analyticAt_const.prod analyticAt_id)
    (hAn (.graphDirectionInverse i s) ((0 : GenerationParam 0), (0 : ℂ), x) ⟨Set.mem_univ _, ⟨Metric.mem_closedBall_self le_rfl, hx⟩⟩)

private theorem d4c_an_cauchy {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (i : K5Chart) (q : Fin 2) {x : P9Pt} (hx : x ∈ D.parent (.cauchy i q)) :
    AnalyticAt ℂ (fun e : ℂ × P9Pt => Y e.1 (.cauchy i q) e.2) ((0 : ℂ), x) :=
  d4c_an_comp_of (analyticAt_const.prod analyticAt_id)
    (hAn (.cauchy i q) ((0 : GenerationParam 0), (0 : ℂ), x) ⟨Set.mem_univ _, ⟨Metric.mem_closedBall_self le_rfl, hx⟩⟩)

private theorem d4c_an_hit {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (i j : K5Chart) (q : Fin 5) {x : P9Pt} (hx : x ∈ D.parent (.hit i j q)) :
    AnalyticAt ℂ (fun e : ℂ × P9Pt => Y e.1 (.hit i j q) e.2) ((0 : ℂ), x) :=
  d4c_an_comp_of (analyticAt_const.prod analyticAt_id)
    (hAn (.hit i j q) ((0 : GenerationParam 0), (0 : ℂ), x) ⟨Set.mem_univ _, ⟨Metric.mem_closedBall_self le_rfl, hx⟩⟩)

private theorem d4c_an_hitTime {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (i j : K5Chart) {x : P9Pt} (hx : x ∈ D.parent (.hitTime i j)) :
    AnalyticAt ℂ (fun e : ℂ × P9Pt => Y e.1 (.hitTime i j) e.2) ((0 : ℂ), x) :=
  d4c_an_comp_of (analyticAt_const.prod analyticAt_id)
    (hAn (.hitTime i j) ((0 : GenerationParam 0), (0 : ℂ), x) ⟨Set.mem_univ _, ⟨Metric.mem_closedBall_self le_rfl, hx⟩⟩)

private theorem d4c_an_optical {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (i j : K5Chart) (inv : Bool) (a b : Fin 2) {x : P9Pt} (hx : x ∈ D.parent (.optical i j inv a b)) :
    AnalyticAt ℂ (fun e : ℂ × P9Pt => Y e.1 (.optical i j inv a b) e.2) ((0 : ℂ), x) :=
  d4c_an_comp_of (analyticAt_const.prod analyticAt_id)
    (hAn (.optical i j inv a b) ((0 : GenerationParam 0), (0 : ℂ), x) ⟨Set.mem_univ _, ⟨Metric.mem_closedBall_self le_rfl, hx⟩⟩)

private theorem d4c_an_affine {D : GenerationDomains} {Y : ℂ → StoredRayTuple ℂ}
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (i j : K5Chart) (q : Fin 6) {x : P9Pt × ℂ} (hx : x ∈ D.parent (.affine i j q)) :
    AnalyticAt ℂ (fun e : ℂ × (P9Pt × ℂ) => Y e.1 (.affine i j q) e.2) ((0 : ℂ), x) :=
  d4c_an_comp_of (analyticAt_const.prod analyticAt_id)
    (hAn (.affine i j q) ((0 : GenerationParam 0), (0 : ℂ), x) ⟨Set.mem_univ _, ⟨Metric.mem_closedBall_self le_rfl, hx⟩⟩)

/-! ## Section 1: Flat-Slice (`ε = 0`) Identical Equalities via `D4b-1` & `D4b-2` at `N = 0` -/

private theorem d4c_step0_flat_slice_core
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hBasic : T_5_jet_coeff_basic)
    (_hD4b1 : T_5_9_normalizer_moser_contact_prefix_v1)
    (hD4b2 : T_5_9_normalizer_moser_graph_prefix_v1)
    {N : ℕ} (P : GenerationPresentation) (hP : IsGenerationPresentation P)
    (Λ : ℂ) (D₁ D₂ : GenerationDomains)
    (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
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
      IsPrescribedAuxiliaryMetric D₁ (Y₁ ε) (L₁.metric ε) ∧
      IsStoredRayGeometry D₁ (Y₁ ε) (norm₁ ε) ∧
      IsLaunchFreshStoredOptics P D₁ (Y₁ ε) (norm₁ ε) (L₁.metric ε) ∧
      IsActualCentralStorage D₁ (Y₁ ε) (norm₁ ε) ∧
      IsPushedForwardSkies D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (norm₁ ε) ∧
      IsConjugateNormalizedOverlaps D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (norm₁ ε) ∧
      CentralDirectionStorage (Y₁ ε) ∧ CentralHitTimeStorage D₁ (Y₁ ε))
    (hEv₂ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
      IsLaunchChartNormalization P D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsPrescribedAuxiliaryMetric D₂ (Y₂ ε) (L₂.metric ε) ∧
      IsStoredRayGeometry D₂ (Y₂ ε) (norm₂ ε) ∧
      IsLaunchFreshStoredOptics P D₂ (Y₂ ε) (norm₂ ε) (L₂.metric ε) ∧
      IsActualCentralStorage D₂ (Y₂ ε) (norm₂ ε) ∧
      IsPushedForwardSkies D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsConjugateNormalizedOverlaps D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      CentralDirectionStorage (Y₂ ε) ∧ CentralHitTimeStorage D₂ (Y₂ ε))
    (hMetAn : ∀ a b : Index,
      AnalyticAt ℂ (fun u : ℂ × Point => L₁.metric u.1 u.2 a b) (0, 0) ∧
      AnalyticAt ℂ (fun u : ℂ × Point => L₂.metric u.1 u.2 a b) (0, 0))
    (hMetFlat : ∀ᶠ x in 𝓝 (0 : Point), L₁.metric 0 x = FixedTangent.metric ∧ L₂.metric 0 x = FixedTangent.metric) :
    (∀ i (q : Fin 5) (z₀ : P9Pt), CompactModelSky z₀ →
      ∀ᶠ z in 𝓝 z₀, Y₁ 0 (.moser i false q) z = Y₂ 0 (.moser i false q) z) ∧
    (∀ i j (q : Fin 5) (z₀ : P9Pt), CompactModelSkyOverlap i j z₀ →
      ∀ᶠ z in 𝓝 z₀, Y₁ 0 (.contact i j q) z = Y₂ 0 (.contact i j q) z) ∧
    (∀ i j (inv : Bool) (z₀ : P9Pt), CompactModelSkyOverlap i j z₀ →
      ∀ᶠ z in 𝓝 z₀, Y₁ 0 (.multiplier i j inv) z = Y₂ 0 (.multiplier i j inv) z) ∧
    (∀ (inv : Bool) (q : Index),
      ∀ᶠ x : Point in 𝓝 (0 : Point), Y₁ 0 (.evaluation inv q) x = Y₂ 0 (.evaluation inv q) x) ∧
    (∀ inv : Bool,
      ∀ᶠ x : Point in 𝓝 (0 : Point), Y₁ 0 (.density inv) x = Y₂ 0 (.density inv) x) ∧
    (∀ i (q₀ : K5Dir), ‖q₀‖ ≤ 1 →
      ∀ᶠ w : MPt × K5Dir in 𝓝 ((0 : MPt), q₀), Y₁ 0 (.graph i) w = Y₂ 0 (.graph i) w) := by
  have hLT₁0 := d4c_launchFiniteMetricTransport_zero hTrunc hBasic hLT₁
  have hLT₂0 := d4c_launchFiniteMetricTransport_zero hTrunc hBasic hLT₂
  have hMetJet0 : ∀ D' : ℕ, ∀ a b : Index, SpatialJetEqAtMarkV2 0 D'
      (fun x => jetTrunc 0 (fun ε => L₁.metric ε x a b))
      (fun x => jetTrunc 0 (fun ε => L₂.metric ε x a b)) := fun D' a b => by
    have hrew1 : ∀ x : Point, jetCoeff 0 (jetTrunc 0 (fun ε => L₁.metric ε x a b)) 0 = L₁.metric 0 x a b := fun x => by
      rw [hTrunc 0 _ 0]; simp [ampTaylorCoeff]
    have hrew2 : ∀ x : Point, jetCoeff 0 (jetTrunc 0 (fun ε => L₂.metric ε x a b)) 0 = L₂.metric 0 x a b := fun x => by
      rw [hTrunc 0 _ 0]; simp [ampTaylorCoeff]
    have hEq_ev : (fun x : Point => jetCoeff 0 (jetTrunc 0 (fun ε => L₁.metric ε x a b)) 0) =ᶠ[𝓝 (0 : Point)]
        (fun x : Point => jetCoeff 0 (jetTrunc 0 (fun ε => L₂.metric ε x a b)) 0) :=
      hMetFlat.mono fun x hx => by simp only [hrew1, hrew2, hx.1, hx.2]
    refine ⟨fun l hl => ?_, fun l hl m _ => ?_⟩
    · have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl; subst hl0
      exact ⟨(d4c_an_slice_snd (hMetAn a b).1).congr (Eventually.of_forall fun x => (hrew1 x).symm),
        (d4c_an_slice_snd (hMetAn a b).2).congr (Eventually.of_forall fun x => (hrew2 x).symm)⟩
    · have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl; subst hl0
      exact (Filter.EventuallyEq.iteratedFDeriv ℂ hEq_ev m).eq_of_nhds
  have hcall2 : ∀ m : ℕ,
      (∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧ (∀ i, k5Tube δ R ⊆ D₁.chart i ∩ D₂.chart i) ∧
        (∀ i (q : Fin 5), ContactNormalJetEq 0 m (k5Tube δ R)
          (fun z => jetTrunc 0 (fun ε => Y₁ ε (.moser i false q) z))
          (fun z => jetTrunc 0 (fun ε => Y₂ ε (.moser i false q) z))) ∧
        (∀ i (inv : Bool), ContactNormalJetEq 0 m (k5Tube δ R)
          (fun z => jetTrunc 0 (fun ε => Y₁ ε (.moserMultiplier i inv) z))
          (fun z => jetTrunc 0 (fun ε => Y₂ ε (.moserMultiplier i inv) z)))) ∧
      (∀ i (q : Fin 5) (l : ℕ), l ≤ 0 → ∀ z : P9Pt, z ∈ StoredSkyCore (.moser i true q) →
        AnalyticAt ℂ (fun w : P9Pt => jetCoeff 0 (jetTrunc 0 (fun ε => Y₁ ε (.moser i true q) w)) l) z ∧
        AnalyticAt ℂ (fun w : P9Pt => jetCoeff 0 (jetTrunc 0 (fun ε => Y₂ ε (.moser i true q) w)) l) z ∧
        ∀ m' ≤ m, iteratedFDeriv ℂ m' (fun w : P9Pt => jetCoeff 0 (jetTrunc 0 (fun ε => Y₁ ε (.moser i true q) w)) l) z =
          iteratedFDeriv ℂ m' (fun w : P9Pt => jetCoeff 0 (jetTrunc 0 (fun ε => Y₂ ε (.moser i true q) w)) l) z) ∧
      (∀ i j, ∃ U : Set P9Pt, IsOpen U ∧ {z | CompactModelSkyOverlap i j z} ⊆ U ∧
        U ⊆ (norm₁ 0).2.1 i j ∩ (norm₂ 0).2.1 i j ∧
        (∀ q : Fin 5, ContactNormalJetEq 0 m U
          (fun z => jetTrunc 0 (fun ε => Y₁ ε (.contact i j q) z))
          (fun z => jetTrunc 0 (fun ε => Y₂ ε (.contact i j q) z))) ∧
        (∀ inv : Bool, ContactNormalJetEq 0 m U
          (fun z => jetTrunc 0 (fun ε => Y₁ ε (.multiplier i j inv) z))
          (fun z => jetTrunc 0 (fun ε => Y₂ ε (.multiplier i j inv) z)))) ∧
      (∃ rε rPt R' : ℝ, 0 < rε ∧ 0 < rPt ∧ 1 < R' ∧
        rPt ≤ min D₁.pointRadius D₂.pointRadius ∧ R' ≤ min D₁.directionRadius D₂.directionRadius ∧
        let U₆ : Set (Fin 6 → ℂ) :=
          {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}
        (∀ i, ∀ l ≤ 0,
          (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
            Y₁ ε (.graph i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]) -
            Y₂ ε (.graph i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) l) ∈
            k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6)) U₆ (m + 1) ∧
          (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
            Y₁ ε (.graphBeforeEvaluation i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]) -
            Y₂ ε (.graphBeforeEvaluation i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) l) ∈
            k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6)) U₆ (m + 1) ∧
          ∀ q' : Fin 2,
            (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
              Y₁ ε (.graphDirectionInverse i q') (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]) -
              Y₂ ε (.graphDirectionInverse i q') (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) l) ∈
              k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6)) U₆ (m + 1)) ∧
        (∀ i, ∀ q : K5Dir, ‖q‖ ≤ 1 →
          SpatialJetEqAtMarkV2 0 m (fun x => jetTrunc 0 (fun ε => Y₁ ε (.graph i) (x, q)))
            (fun x => jetTrunc 0 (fun ε => Y₂ ε (.graph i) (x, q))) ∧
          SpatialJetEqAtMarkV2 0 m (fun x => jetTrunc 0 (fun ε => Y₁ ε (.graphBeforeEvaluation i) (x, q)))
            (fun x => jetTrunc 0 (fun ε => Y₂ ε (.graphBeforeEvaluation i) (x, q))) ∧
          ∀ q' : Fin 2, SpatialJetEqAtMarkV2 0 m (fun x => jetTrunc 0 (fun ε => Y₁ ε (.graphDirectionInverse i q') (x, q)))
            (fun x => jetTrunc 0 (fun ε => Y₂ ε (.graphDirectionInverse i q') (x, q))))) ∧
      (∀ (inv : Bool) (q : Index), SpatialJetEqAtMarkV2 0 m
        (fun x => jetTrunc 0 (fun ε => Y₁ ε (.evaluation inv q) x))
        (fun x => jetTrunc 0 (fun ε => Y₂ ε (.evaluation inv q) x))) ∧
      (∀ inv : Bool, SpatialJetEqAtMarkV2 0 m
        (fun x => jetTrunc 0 (fun ε => Y₁ ε (.density inv) x))
        (fun x => jetTrunc 0 (fun ε => Y₂ ε (.density inv) x))) := fun m => by
    obtain ⟨D', h2⟩ := hD4b2 0 m
    exact h2 P hP Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
      hDom₁ hDom₂ hLT₁0 hLT₂0 hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂ hMetAn hMetFlat (hMetJet0 D')
  have hrew0 : ∀ (g : ℂ → ℂ), jetCoeff 0 (jetTrunc 0 g) 0 = g 0 :=
    fun g => by rw [hTrunc 0 g 0]; simp [ampTaylorCoeff]
  have hsub_zero_at : ∀ {p : ℕ} {x₀ : Fin p → ℂ} {f₁ f₂ : (Fin p → ℂ) → ℂ},
      AnalyticAt ℂ f₁ x₀ → AnalyticAt ℂ f₂ x₀ →
      (∀ m : ℕ, iteratedFDeriv ℂ m (fun x => f₁ x - f₂ x) x₀ = 0) →
      ∀ᶠ x in 𝓝 x₀, f₁ x = f₂ x := by
    intro p x₀ f₁ f₂ ha1 ha2 hifd
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (d4c_an_sub ha1 ha2).eventually_analyticAt
    refine Filter.Eventually.mono (Metric.ball_mem_nhds x₀ hr) fun x hx => ?_
    exact sub_eq_zero.mp (d4c_analytic_eq_zero_of_iteratedFDeriv hr hball hifd x hx)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `.moser i false q`
    intro i q z₀ hz₀
    have ha1 : AnalyticAt ℂ (fun z : P9Pt => Y₁ 0 (.moser i false q) z) z₀ :=
      d4c_an_slice_snd (d4c_an_moser hAn₁ i false q
        (d4c_core_sub_parent hDom₁ (.moser i false q) (hDom₁.2.2.2.2.2.1 i q (d4c_compactSky_mem_chart hDom₁ i hz₀))))
    have ha2 : AnalyticAt ℂ (fun z : P9Pt => Y₂ 0 (.moser i false q) z) z₀ :=
      d4c_an_slice_snd (d4c_an_moser hAn₂ i false q
        (d4c_core_sub_parent hDom₂ (.moser i false q) (hDom₂.2.2.2.2.2.1 i q (d4c_compactSky_mem_chart hDom₂ i hz₀))))
    refine hsub_zero_at ha1 ha2 fun m => ?_
    obtain ⟨δ, R, hδ, h1R, -, hmos, -⟩ := (hcall2 m).1
    have hmem : z₀ ∈ k5Tube δ R := ⟨by rw [hz₀.1.1, norm_zero]; exact hδ, by rw [hz₀.1.2.1, norm_zero]; exact hδ,
      by rw [hz₀.1.2.2, norm_zero]; exact hδ, lt_of_le_of_lt hz₀.2.1 h1R, lt_of_le_of_lt hz₀.2.2 h1R⟩
    have h0 := hCalc.2.2.2.2.2.2 5 k5NormalIdx (k5Tube δ R) (d4c_isOpen_k5Tube δ R) m _
      (hmos i q 0 le_rfl) z₀ hmem (fun s hs => by fin_cases s <;> simp [k5NormalIdx] at hs <;> [exact hz₀.1.1; exact hz₀.1.2.1; exact hz₀.1.2.2]) m le_rfl
    have hfun : (fun z : P9Pt => jetCoeff 0 (jetTrunc 0 (fun ε => Y₁ ε (.moser i false q) z) -
        jetTrunc 0 (fun ε => Y₂ ε (.moser i false q) z)) 0) =
        fun z => Y₁ 0 (.moser i false q) z - Y₂ 0 (.moser i false q) z := funext fun z => by
      rw [d4c_jetCoeff_sub hBasic 0 _ _ 0, hrew0, hrew0]
    rwa [hfun] at h0
  · -- (2) `.contact i j q`
    intro i j q z₀ hz₀
    have ha1 : AnalyticAt ℂ (fun z : P9Pt => Y₁ 0 (.contact i j q) z) z₀ :=
      d4c_an_slice_snd (d4c_an_contact hAn₁ i j q
        (d4c_core_sub_parent hDom₁ (.contact i j q) ((hEv₁.self_of_nhds).2.2.2.1.2.1 i j q (hCen₁.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀)).1).1))
    have ha2 : AnalyticAt ℂ (fun z : P9Pt => Y₂ 0 (.contact i j q) z) z₀ :=
      d4c_an_slice_snd (d4c_an_contact hAn₂ i j q
        (d4c_core_sub_parent hDom₂ (.contact i j q) ((hEv₂.self_of_nhds).2.2.2.1.2.1 i j q (hCen₂.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)).1).1))
    refine hsub_zero_at ha1 ha2 fun m => ?_
    obtain ⟨U, hUO, hsub, -, hcont, -⟩ := (hcall2 m).2.2.1 i j
    have h0 := hCalc.2.2.2.2.2.2 5 k5NormalIdx U hUO m _ (hcont q 0 le_rfl) z₀ (hsub hz₀)
      (fun s hs => by fin_cases s <;> simp [k5NormalIdx] at hs <;> [exact hz₀.1.1.1; exact hz₀.1.1.2.1; exact hz₀.1.1.2.2]) m le_rfl
    have hfun : (fun z : P9Pt => jetCoeff 0 (jetTrunc 0 (fun ε => Y₁ ε (.contact i j q) z) -
        jetTrunc 0 (fun ε => Y₂ ε (.contact i j q) z)) 0) =
        fun z => Y₁ 0 (.contact i j q) z - Y₂ 0 (.contact i j q) z := funext fun z => by
      rw [d4c_jetCoeff_sub hBasic 0 _ _ 0, hrew0, hrew0]
    rwa [hfun] at h0
  · -- (3) `.multiplier i j inv`
    intro i j inv z₀ hz₀
    have ha1 : AnalyticAt ℂ (fun z : P9Pt => Y₁ 0 (.multiplier i j inv) z) z₀ :=
      d4c_an_slice_snd (d4c_an_multiplier hAn₁ i j inv
        (d4c_core_sub_parent hDom₁ (.multiplier i j inv)
          ((hEv₁.self_of_nhds).2.2.2.1.2.2.2.1 i j inv (hCen₁.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀)).1)))
    have ha2 : AnalyticAt ℂ (fun z : P9Pt => Y₂ 0 (.multiplier i j inv) z) z₀ :=
      d4c_an_slice_snd (d4c_an_multiplier hAn₂ i j inv
        (d4c_core_sub_parent hDom₂ (.multiplier i j inv)
          ((hEv₂.self_of_nhds).2.2.2.1.2.2.2.1 i j inv (hCen₂.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)).1)))
    refine hsub_zero_at ha1 ha2 fun m => ?_
    obtain ⟨U, hUO, hsub, -, -, hmult⟩ := (hcall2 m).2.2.1 i j
    have h0 := hCalc.2.2.2.2.2.2 5 k5NormalIdx U hUO m _ (hmult inv 0 le_rfl) z₀ (hsub hz₀)
      (fun s hs => by fin_cases s <;> simp [k5NormalIdx] at hs <;> [exact hz₀.1.1.1; exact hz₀.1.1.2.1; exact hz₀.1.1.2.2]) m le_rfl
    have hfun : (fun z : P9Pt => jetCoeff 0 (jetTrunc 0 (fun ε => Y₁ ε (.multiplier i j inv) z) -
        jetTrunc 0 (fun ε => Y₂ ε (.multiplier i j inv) z)) 0) =
        fun z => Y₁ 0 (.multiplier i j inv) z - Y₂ 0 (.multiplier i j inv) z := funext fun z => by
      rw [d4c_jetCoeff_sub hBasic 0 _ _ 0, hrew0, hrew0]
    rwa [hfun] at h0
  · -- (4) `.evaluation inv q`
    intro inv q
    have ha1 : AnalyticAt ℂ (fun y : Fin 4 → ℂ => Y₁ 0 (.evaluation inv q) (d4cPointEquiv y)) 0 :=
      d4c_an_comp_of (d4cPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0)
        (by rw [map_zero]; exact d4c_an_slice_snd (d4c_an_evaluation hAn₁ inv q
              (d4c_core_sub_parent hDom₁ (.evaluation inv q) ((hDom₁.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₁.1)).1 inv q))))
    have ha2 : AnalyticAt ℂ (fun y : Fin 4 → ℂ => Y₂ 0 (.evaluation inv q) (d4cPointEquiv y)) 0 :=
      d4c_an_comp_of (d4cPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0)
        (by rw [map_zero]; exact d4c_an_slice_snd (d4c_an_evaluation hAn₂ inv q
              (d4c_core_sub_parent hDom₂ (.evaluation inv q) ((hDom₂.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₂.1)).1 inv q))))
    have hev4 := hsub_zero_at ha1 ha2 fun m => by
      have hsp := (hcall2 m).2.2.2.2.1 inv q
      let hE : (Fin 4 → ℂ) →L[ℂ] Point := d4cPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap
      have h1a : AnalyticAt ℂ (fun x : Point => jetCoeff 0 (jetTrunc 0 (fun ε => Y₁ ε (.evaluation inv q) x)) 0) (hE 0) := by
        rw [map_zero]; exact (hsp.1 0 le_rfl).1
      have h2a : AnalyticAt ℂ (fun x : Point => jetCoeff 0 (jetTrunc 0 (fun ε => Y₂ ε (.evaluation inv q) x)) 0) (hE 0) := by
        rw [map_zero]; exact (hsp.1 0 le_rfl).2
      have hfn : (fun y : Fin 4 → ℂ => Y₁ 0 (.evaluation inv q) (d4cPointEquiv y) - Y₂ 0 (.evaluation inv q) (d4cPointEquiv y)) =
          ((fun x : Point => jetCoeff 0 (jetTrunc 0 (fun ε => Y₁ ε (.evaluation inv q) x)) 0) ∘ hE) -
          ((fun x : Point => jetCoeff 0 (jetTrunc 0 (fun ε => Y₂ ε (.evaluation inv q) x)) 0) ∘ hE) :=
        funext fun y => by dsimp only [Function.comp_apply, Pi.sub_apply, hE]; rw [hrew0, hrew0]; rfl
      rw [hfn, iteratedFDeriv_sub_apply ((h1a.comp (hE.analyticAt 0)).contDiffAt.of_le le_top)
        ((h2a.comp (hE.analyticAt 0)).contDiffAt.of_le le_top),
        d4c_iteratedFDeriv_comp_clm hE h1a m, d4c_iteratedFDeriv_comp_clm hE h2a m,
        map_zero, hsp.2 0 le_rfl m le_rfl, sub_self]
    have hcont : ContinuousAt d4cPointEquiv.symm (0 : Point) := d4cPointEquiv.symm.continuous.continuousAt
    have hpre := hcont.tendsto.eventually (by rw [map_zero]; exact hev4)
    exact hpre.mono fun x hx => by simpa using hx
  · -- (5) `.density inv`
    intro inv
    have ha1 : AnalyticAt ℂ (fun y : Fin 4 → ℂ => Y₁ 0 (.density inv) (d4cPointEquiv y)) 0 :=
      d4c_an_comp_of (d4cPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0)
        (by rw [map_zero]; exact d4c_an_slice_snd (d4c_an_density hAn₁ inv
              (d4c_core_sub_parent hDom₁ (.density inv) ((hDom₁.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₁.1)).2.1 inv))))
    have ha2 : AnalyticAt ℂ (fun y : Fin 4 → ℂ => Y₂ 0 (.density inv) (d4cPointEquiv y)) 0 :=
      d4c_an_comp_of (d4cPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0)
        (by rw [map_zero]; exact d4c_an_slice_snd (d4c_an_density hAn₂ inv
              (d4c_core_sub_parent hDom₂ (.density inv) ((hDom₂.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₂.1)).2.1 inv))))
    have hev4 := hsub_zero_at ha1 ha2 fun m => by
      have hsp := (hcall2 m).2.2.2.2.2 inv
      let hE : (Fin 4 → ℂ) →L[ℂ] Point := d4cPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap
      have h1a : AnalyticAt ℂ (fun x : Point => jetCoeff 0 (jetTrunc 0 (fun ε => Y₁ ε (.density inv) x)) 0) (hE 0) := by
        rw [map_zero]; exact (hsp.1 0 le_rfl).1
      have h2a : AnalyticAt ℂ (fun x : Point => jetCoeff 0 (jetTrunc 0 (fun ε => Y₂ ε (.density inv) x)) 0) (hE 0) := by
        rw [map_zero]; exact (hsp.1 0 le_rfl).2
      have hfn : (fun y : Fin 4 → ℂ => Y₁ 0 (.density inv) (d4cPointEquiv y) - Y₂ 0 (.density inv) (d4cPointEquiv y)) =
          ((fun x : Point => jetCoeff 0 (jetTrunc 0 (fun ε => Y₁ ε (.density inv) x)) 0) ∘ hE) -
          ((fun x : Point => jetCoeff 0 (jetTrunc 0 (fun ε => Y₂ ε (.density inv) x)) 0) ∘ hE) :=
        funext fun y => by dsimp only [Function.comp_apply, Pi.sub_apply, hE]; rw [hrew0, hrew0]; rfl
      rw [hfn, iteratedFDeriv_sub_apply ((h1a.comp (hE.analyticAt 0)).contDiffAt.of_le le_top)
        ((h2a.comp (hE.analyticAt 0)).contDiffAt.of_le le_top),
        d4c_iteratedFDeriv_comp_clm hE h1a m, d4c_iteratedFDeriv_comp_clm hE h2a m,
        map_zero, hsp.2 0 le_rfl m le_rfl, sub_self]
    have hcont : ContinuousAt d4cPointEquiv.symm (0 : Point) := d4cPointEquiv.symm.continuous.continuousAt
    have hpre := hcont.tendsto.eventually (by rw [map_zero]; exact hev4)
    exact hpre.mono fun x hx => by simpa using hx
  · -- (6) `.graph i` at `(0, q₀)`
    intro i q₀ hq₀
    let w₀ : Fin 6 → ℂ := Fin.append (0 : Fin 4 → ℂ) q₀
    let to6 : (Fin 6 → ℂ) → MPt × K5Dir := fun w => (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])
    let from6 : MPt × K5Dir → (Fin 6 → ℂ) := fun p => Fin.append (d4cPointEquiv.symm p.1) p.2
    have hto6_w0 : to6 w₀ = ((0 : MPt), q₀) := by
      ext1
      · ext idx; simp [to6, w₀, Fin.append_left]
      · ext k; fin_cases k
        · change Fin.append (0 : Fin 4 → ℂ) q₀ (Fin.natAdd 4 (0 : Fin 2)) = q₀ 0; exact Fin.append_right _ _ 0
        · change Fin.append (0 : Fin 4 → ℂ) q₀ (Fin.natAdd 4 (1 : Fin 2)) = q₀ 1; exact Fin.append_right _ _ 1
    have hto6_an : ∀ w : Fin 6 → ℂ, AnalyticAt ℂ to6 w := fun w =>
      (d4c_an_pi fun idx => d4c_an_proj (Fin.castAdd 2 (finProdFinEquiv idx)) w).prod
        (d4c_an_pi fun k => by fin_cases k; exact d4c_an_proj 4 w; exact d4c_an_proj 5 w)
    have ha1 : AnalyticAt ℂ (fun w : Fin 6 → ℂ => Y₁ 0 (.graph i) (to6 w)) w₀ :=
      d4c_an_comp_of (hto6_an w₀) (by rw [hto6_w0]; exact d4c_an_slice_snd (d4c_an_graph hAn₁ i
                                        (d4c_core_sub_parent hDom₁ (.graph i) ((hDom₁.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₁.1)).2.2 i q₀ (lt_of_le_of_lt hq₀ hDom₁.2.1)).1)))
    have ha2 : AnalyticAt ℂ (fun w : Fin 6 → ℂ => Y₂ 0 (.graph i) (to6 w)) w₀ :=
      d4c_an_comp_of (hto6_an w₀) (by rw [hto6_w0]; exact d4c_an_slice_snd (d4c_an_graph hAn₂ i
                                        (d4c_core_sub_parent hDom₂ (.graph i) ((hDom₂.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₂.1)).2.2 i q₀ (lt_of_le_of_lt hq₀ hDom₂.2.1)).1)))
    have hev6 := hsub_zero_at ha1 ha2 fun m => by
      obtain ⟨rε, rPt, R', hrε, hrPt, h1R', -, -, hgr, -⟩ := (hcall2 m).2.2.2.1
      let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}
      have hw0_in : w₀ ∈ U₆ := ⟨fun k => by simp [w₀, Fin.append_left, hrPt],
        by change ‖Fin.append (0 : Fin 4 → ℂ) q₀ (Fin.natAdd 4 (0 : Fin 2))‖ < R'; rw [Fin.append_right]; exact lt_of_le_of_lt ((norm_le_pi_norm q₀ 0).trans hq₀) h1R',
        by change ‖Fin.append (0 : Fin 4 → ℂ) q₀ (Fin.natAdd 4 (1 : Fin 2))‖ < R'; rw [Fin.append_right]; exact lt_of_le_of_lt ((norm_le_pi_norm q₀ 1).trans hq₀) h1R'⟩
      have h0 := hCalc.2.2.2.2.2.2 6 ({0, 1, 2, 3} : Finset (Fin 6)) U₆ (d4c_isOpen_U6 rPt R') m _
        (hgr i 0 le_rfl).1 w₀ hw0_in (fun s hs => by
          fin_cases s <;> simp at hs <;> [exact Fin.append_left _ _ (0 : Fin 4); exact Fin.append_left _ _ (1 : Fin 4);
            exact Fin.append_left _ _ (2 : Fin 4); exact Fin.append_left _ _ (3 : Fin 4)]) m le_rfl
      have hfun : (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε => Y₁ ε (.graph i) (to6 w) - Y₂ ε (.graph i) (to6 w)) 0) =
          fun w => Y₁ 0 (.graph i) (to6 w) - Y₂ 0 (.graph i) (to6 w) := funext fun w => by simp [ampTaylorCoeff]
      rwa [hfun] at h0
    have hcont : ContinuousAt from6 ((0 : MPt), q₀) := by
      refine (continuous_pi fun s => ?_).continuousAt
      refine Fin.addCases (m := 4) (n := 2)
        (fun k => by
          simp only [from6, Fin.append_left, d4c_pointEquiv_symm_apply]
          exact (continuous_apply (finProdFinEquiv.symm k : Index)).comp continuous_fst)
        (fun b => by
          simp only [from6, Fin.append_right]
          exact (continuous_apply b).comp continuous_snd) s
    have hfrom0 : from6 ((0 : MPt), q₀) = w₀ := by
      ext s; refine Fin.addCases (m := 4) (n := 2)
        (fun k => by simp [from6, w₀, Fin.append_left, d4c_pointEquiv_symm_apply])
        (fun b => by simp [from6, w₀, Fin.append_right]) s
    have hpre := hcont.tendsto.eventually (by rw [hfrom0]; exact hev6)
    exact hpre.mono fun p hp => by
      have htf : to6 (from6 p) = p := by
        ext1
        · ext idx; simp [to6, from6, Fin.append_left, d4c_pointEquiv_symm_apply]
        · ext k; fin_cases k
          · change Fin.append (d4cPointEquiv.symm p.1) p.2 (Fin.natAdd 4 (0 : Fin 2)) = p.2 0; exact Fin.append_right _ _ 0
          · change Fin.append (d4cPointEquiv.symm p.1) p.2 (Fin.natAdd 4 (1 : Fin 2)) = p.2 1; exact Fin.append_right _ _ 1
      simpa only [htf] using hp

/-! ## Section 2: Auxiliary Metric, Launch Ray Field, and Non-Vanishing at the Mark -/

private theorem d4c_step1a_aux_metric
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus) (hTrunc : T_6_jet_coeff_trunc_formula)
    {N d_aux : ℕ} (D₁ D₂ : GenerationDomains) (L₁ L₂ : FiniteSourceMetricLift)
    (norm₁ norm₂ : ℂ → RayTuple K5Chart) (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hDom₁ : HasCommonSkyBuffer D₁) (hDom₂ : HasCommonSkyBuffer D₂)
    (hCen₁ : IsActualCentralStorage D₁ (Y₁ 0) (norm₁ 0))
    (hCen₂ : IsActualCentralStorage D₂ (Y₂ 0) (norm₂ 0))
    (hAn₁ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₁ (fun _ => Y₁) s)
    (hAn₂ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₂ (fun _ => Y₂) s)
    (hAuxMet0 : IsPrescribedAuxiliaryMetric D₁ (Y₁ 0) (L₁.metric 0) ∧ IsPrescribedAuxiliaryMetric D₂ (Y₂ 0) (L₂.metric 0))
    (hMetAn : ∀ a b : Index,
      AnalyticAt ℂ (fun u : ℂ × Point => L₁.metric u.1 u.2 a b) (0, 0) ∧
      AnalyticAt ℂ (fun u : ℂ × Point => L₂.metric u.1 u.2 a b) (0, 0))
    (hMetFlat : ∀ᶠ x in 𝓝 (0 : Point), L₁.metric 0 x = FixedTangent.metric ∧ L₂.metric 0 x = FixedTangent.metric)
    (hMetJet : ∀ a b : Index, SpatialJetEqAtMarkV2 N (d_aux + N)
      (fun x => jetTrunc N (fun ε => L₁.metric ε x a b))
      (fun x => jetTrunc N (fun ε => L₂.metric ε x a b)))
    (hEvJet : ∀ (inv : Bool) (q : Index), SpatialJetEqAtMarkV2 N (d_aux + N + 1)
      (fun x => jetTrunc N (fun ε => Y₁ ε (.evaluation inv q) x))
      (fun x => jetTrunc N (fun ε => Y₂ ε (.evaluation inv q) x)))
    (hDenJet : ∀ inv : Bool, SpatialJetEqAtMarkV2 N d_aux
      (fun x => jetTrunc N (fun ε => Y₁ ε (.density inv) x))
      (fun x => jetTrunc N (fun ε => Y₂ ε (.density inv) x)))
    (hEv0 : ∀ (inv : Bool) (q : Index), ∀ᶠ x : Point in 𝓝 (0 : Point),
      Y₁ 0 (.evaluation inv q) x = Y₂ 0 (.evaluation inv q) x)
    (hDen0 : ∀ inv : Bool, ∀ᶠ x : Point in 𝓝 (0 : Point),
      Y₁ 0 (.density inv) x = Y₂ 0 (.density inv) x) :
    ∃ rε rPt : ℝ, 0 < rε ∧ 0 < rPt ∧ rPt ≤ min D₁.pointRadius D₂.pointRadius ∧
      (∀ u ∈ ball (0 : ℂ) rε ×ˢ ball (0 : Fin 4 → ℂ) rPt,
        (generationAuxMetric (Y₁ u.1) (L₁.metric u.1) (d4cPointEquiv u.2)).det ≠ 0 ∧
        (generationAuxMetric (Y₂ u.1) (L₂.metric u.1) (d4cPointEquiv u.2)).det ≠ 0) ∧
      (∀ y ∈ ball (0 : Fin 4 → ℂ) rPt,
        generationAuxMetric (Y₁ 0) (L₁.metric 0) (d4cPointEquiv y) =
          generationAuxMetric (Y₂ 0) (L₂.metric 0) (d4cPointEquiv y)) ∧
      (∀ a b : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationAuxMetric (Y₁ u.1) (L₁.metric u.1) (d4cPointEquiv u.2) a b)
          (ball 0 rε ×ˢ ball 0 rPt) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationAuxMetric (Y₂ u.1) (L₂.metric u.1) (d4cPointEquiv u.2) a b)
          (ball 0 rε ×ˢ ball 0 rPt) ∧
        D4cJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) N d_aux
          (fun u => generationAuxMetric (Y₁ u.1) (L₁.metric u.1) (d4cPointEquiv u.2) a b)
          (fun u => generationAuxMetric (Y₂ u.1) (L₂.metric u.1) (d4cPointEquiv u.2) a b)) := by
  have hMetAn4 : ∀ a b : Index,
      AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => L₁.metric u.1 (d4cPointEquiv u.2) a b) (0, 0) ∧
      AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => L₂.metric u.1 (d4cPointEquiv u.2) a b) (0, 0) := fun a b =>
    ⟨d4c_an_pull_fin4 (hMetAn a b).1, d4c_an_pull_fin4 (hMetAn a b).2⟩
  have hEvAn4 : ∀ a : Index,
      AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₁ u.1) true (d4cPointEquiv u.2) a) (0, 0) ∧
      AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₂ u.1) true (d4cPointEquiv u.2) a) (0, 0) := fun a =>
    ⟨d4c_an_pull_fin4 (d4c_an_evaluation hAn₁ true a
        (d4c_core_sub_parent hDom₁ (.evaluation true a) ((hDom₁.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₁.1)).1 true a))),
     d4c_an_pull_fin4 (d4c_an_evaluation hAn₂ true a
        (d4c_core_sub_parent hDom₂ (.evaluation true a) ((hDom₂.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₂.1)).1 true a)))⟩
  have hDenAn4 : AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => Y₁ u.1 (.density false) (d4cPointEquiv u.2)) (0, 0) ∧
      AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => Y₂ u.1 (.density false) (d4cPointEquiv u.2)) (0, 0) :=
    ⟨d4c_an_pull_fin4 (d4c_an_density hAn₁ false
        (d4c_core_sub_parent hDom₁ (.density false) ((hDom₁.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₁.1)).2.1 false))),
     d4c_an_pull_fin4 (d4c_an_density hAn₂ false
        (d4c_core_sub_parent hDom₂ (.density false) ((hDom₂.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₂.1)).2.1 false)))⟩
  -- Shrink to a common ball `r_m` where `L_k.metric` is analytic & flat at `ε = 0`
  have hMet_ev : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
      (∀ a b, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => L₁.metric q.1 (d4cPointEquiv q.2) a b) u ∧
        AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => L₂.metric q.1 (d4cPointEquiv q.2) a b) u) ∧
      L₁.metric 0 (d4cPointEquiv u.2) = FixedTangent.metric ∧ L₂.metric 0 (d4cPointEquiv u.2) = FixedTangent.metric := by
    have h1 := Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
      (hMetAn4 a b).1.eventually_analyticAt.and (hMetAn4 a b).2.eventually_analyticAt
    have h2 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
        L₁.metric 0 (d4cPointEquiv u.2) = FixedTangent.metric ∧ L₂.metric 0 (d4cPointEquiv u.2) = FixedTangent.metric :=
      ((d4cPointEquiv.continuous.comp continuous_snd).continuousAt (x := ((0 : ℂ), (0 : Fin 4 → ℂ)))).tendsto.eventually
        (by dsimp only [Function.comp_apply]; rw [map_zero]; exact hMetFlat)
    exact h1.and h2
  obtain ⟨r_m, hr_m, hMetB⟩ := Metric.eventually_nhds_iff_ball.mp hMet_ev
  have hMetB_on : ∀ u ∈ ball (0 : ℂ) r_m ×ˢ ball (0 : Fin 4 → ℂ) r_m,
      (∀ a b, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => L₁.metric q.1 (d4cPointEquiv q.2) a b) u ∧
        AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => L₂.metric q.1 (d4cPointEquiv q.2) a b) u) ∧
      L₁.metric 0 (d4cPointEquiv u.2) = FixedTangent.metric ∧ L₂.metric 0 (d4cPointEquiv u.2) = FixedTangent.metric :=
    fun u hu => hMetB u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hu.1, Metric.mem_ball.mp hu.2⟩)
  -- Common box for `storedEval true`, `density false`, `E_k(u) ∈ ball 0 r_m`, and `ε = 0` agreement
  have hBox_ev : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
      (∀ a, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => storedEval (Y₁ q.1) true (d4cPointEquiv q.2) a) u ∧
        AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => storedEval (Y₂ q.1) true (d4cPointEquiv q.2) a) u) ∧
      AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => Y₁ q.1 (.density false) (d4cPointEquiv q.2)) u ∧
      AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => Y₂ q.1 (.density false) (d4cPointEquiv q.2)) u ∧
      d4cPointEquiv.symm (storedEval (Y₁ u.1) true (d4cPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) r_m ∧
      d4cPointEquiv.symm (storedEval (Y₂ u.1) true (d4cPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) r_m ∧
      storedEval (Y₁ 0) true (d4cPointEquiv u.2) = storedEval (Y₂ 0) true (d4cPointEquiv u.2) ∧
      Y₁ 0 (.density false) (d4cPointEquiv u.2) = Y₂ 0 (.density false) (d4cPointEquiv u.2) := by
    have ha := Filter.eventually_all.mpr fun a => (hEvAn4 a).1.eventually_analyticAt.and (hEvAn4 a).2.eventually_analyticAt
    have hd := hDenAn4.1.eventually_analyticAt.and hDenAn4.2.eventually_analyticAt
    have he1 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
        d4cPointEquiv.symm (storedEval (Y₁ u.1) true (d4cPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) r_m :=
      (d4c_an_pi fun k => (hEvAn4 (finProdFinEquiv.symm k)).1).continuousAt.preimage_mem_nhds
        ((isOpen_ball (x := (0 : Fin 4 → ℂ)) (ε := r_m)).mem_nhds
          (by
            show (fun k => storedEval (Y₁ 0) true (d4cPointEquiv 0) (finProdFinEquiv.symm k)) ∈ ball 0 r_m
            rw [map_zero, hCen₁.2.1]; exact Metric.mem_ball_self hr_m))
    have he2 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
        d4cPointEquiv.symm (storedEval (Y₂ u.1) true (d4cPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) r_m :=
      (d4c_an_pi fun k => (hEvAn4 (finProdFinEquiv.symm k)).2).continuousAt.preimage_mem_nhds
        ((isOpen_ball (x := (0 : Fin 4 → ℂ)) (ε := r_m)).mem_nhds
          (by
            show (fun k => storedEval (Y₂ 0) true (d4cPointEquiv 0) (finProdFinEquiv.symm k)) ∈ ball 0 r_m
            rw [map_zero, hCen₂.2.1]; exact Metric.mem_ball_self hr_m))
    have h0e : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
        storedEval (Y₁ 0) true (d4cPointEquiv u.2) = storedEval (Y₂ 0) true (d4cPointEquiv u.2) :=
      ((d4cPointEquiv.continuous.comp continuous_snd).continuousAt (x := ((0 : ℂ), (0 : Fin 4 → ℂ)))).tendsto.eventually
        (by dsimp only [Function.comp_apply]; rw [map_zero]; exact (Filter.eventually_all.mpr fun q => hEv0 true q).mono fun x hx => funext hx)
    have h0d : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
        Y₁ 0 (.density false) (d4cPointEquiv u.2) = Y₂ 0 (.density false) (d4cPointEquiv u.2) :=
      ((d4cPointEquiv.continuous.comp continuous_snd).continuousAt (x := ((0 : ℂ), (0 : Fin 4 → ℂ)))).tendsto.eventually
        (by dsimp only [Function.comp_apply]; rw [map_zero]; exact hDen0 false)
    filter_upwards [ha, hd, he1, he2, h0e, h0d] with u h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2.1, h2.2, h3, h4, h5, h6⟩
  obtain ⟨r₀, hr₀, hBox⟩ := Metric.eventually_nhds_iff_ball.mp hBox_ev
  let r₁ : ℝ := min r₀ (min r_m (min D₁.pointRadius D₂.pointRadius))
  have hr₁ : 0 < r₁ := lt_min hr₀ (lt_min hr_m (lt_min hDom₁.1 hDom₂.1))
  have hBox_on : ∀ u ∈ ball (0 : ℂ) r₁ ×ˢ ball (0 : Fin 4 → ℂ) r₁,
      (∀ a, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => storedEval (Y₁ q.1) true (d4cPointEquiv q.2) a) u ∧
        AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => storedEval (Y₂ q.1) true (d4cPointEquiv q.2) a) u) ∧
      AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => Y₁ q.1 (.density false) (d4cPointEquiv q.2)) u ∧
      AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => Y₂ q.1 (.density false) (d4cPointEquiv q.2)) u ∧
      d4cPointEquiv.symm (storedEval (Y₁ u.1) true (d4cPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) r_m ∧
      d4cPointEquiv.symm (storedEval (Y₂ u.1) true (d4cPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) r_m ∧
      storedEval (Y₁ 0) true (d4cPointEquiv u.2) = storedEval (Y₂ 0) true (d4cPointEquiv u.2) ∧
      Y₁ 0 (.density false) (d4cPointEquiv u.2) = Y₂ 0 (.density false) (d4cPointEquiv u.2) :=
    fun u hu => hBox u (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_left _ _),
        lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (min_le_left _ _)⟩)
  -- Analyticity and `D4cJetEq` of `g_k (E_k(u))` and `J_k(u)` on `ball 0 r₁ ×ˢ ball 0 r₁`
  have hMet_j : ∀ a b : Index, D4cJetEq Finset.univ (ball (0 : Fin 4 → ℂ) r_m) N (d_aux + N)
      (fun u => L₁.metric u.1 (d4cPointEquiv u.2) a b) (fun u => L₂.metric u.1 (d4cPointEquiv u.2) a b) :=
    fun a b => d4c_ideal_of_spatial_fin4 hCalc hTrunc hr_m hr_m
      (f₁ := fun u => L₁.metric u.1 u.2 a b) (f₂ := fun u => L₂.metric u.1 u.2 a b)
      (fun u hu => ((hMetB_on u hu).1 a b).1) (fun u hu => ((hMetB_on u hu).1 a b).2) (hMetJet a b)
  have hEv_j : ∀ a : Index, D4cJetEq Finset.univ (ball (0 : Fin 4 → ℂ) r₁) N (d_aux + N + 1)
      (fun u => storedEval (Y₁ u.1) true (d4cPointEquiv u.2) a)
      (fun u => storedEval (Y₂ u.1) true (d4cPointEquiv u.2) a) := fun a =>
    d4c_ideal_of_spatial_fin4 hCalc hTrunc hr₁ hr₁
      (f₁ := fun u => Y₁ u.1 (.evaluation true a) u.2) (f₂ := fun u => Y₂ u.1 (.evaluation true a) u.2)
      (fun u hu => ((hBox_on u hu).1 a).1) (fun u hu => ((hBox_on u hu).1 a).2) (hEvJet true a)
  have hDen_j : D4cJetEq Finset.univ (ball (0 : Fin 4 → ℂ) r₁) N d_aux
      (fun u => Y₁ u.1 (.density false) (d4cPointEquiv u.2))
      (fun u => Y₂ u.1 (.density false) (d4cPointEquiv u.2)) :=
    d4c_ideal_of_spatial_fin4 hCalc hTrunc hr₁ hr₁
      (f₁ := fun u => Y₁ u.1 (.density false) u.2) (f₂ := fun u => Y₂ u.1 (.density false) u.2)
      (fun u hu => (hBox_on u hu).2.1) (fun u hu => (hBox_on u hu).2.2.1) (hDenJet false)
  let E1 : ℂ × (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun u k => storedEval (Y₁ u.1) true (d4cPointEquiv u.2) (finProdFinEquiv.symm k)
  let E2 : ℂ × (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun u k => storedEval (Y₂ u.1) true (d4cPointEquiv u.2) (finProdFinEquiv.symm k)
  have hE1_eq : ∀ u, d4cPointEquiv (E1 u) = storedEval (Y₁ u.1) true (d4cPointEquiv u.2) := fun u => by
    ext idx; rw [d4c_pointEquiv_apply]; dsimp only [E1]; rw [Equiv.symm_apply_apply]
  have hE2_eq : ∀ u, d4cPointEquiv (E2 u) = storedEval (Y₂ u.1) true (d4cPointEquiv u.2) := fun u => by
    ext idx; rw [d4c_pointEquiv_apply]; dsimp only [E2]; rw [Equiv.symm_apply_apply]
  have hG_comp : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => L₁.metric u.1 (storedEval (Y₁ u.1) true (d4cPointEquiv u.2)) a b)
        (ball 0 r₁ ×ˢ ball 0 r₁) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => L₂.metric u.1 (storedEval (Y₂ u.1) true (d4cPointEquiv u.2)) a b)
        (ball 0 r₁ ×ˢ ball 0 r₁) ∧
      D4cJetEq Finset.univ (ball (0 : Fin 4 → ℂ) r₁) N d_aux
        (fun u => L₁.metric u.1 (storedEval (Y₁ u.1) true (d4cPointEquiv u.2)) a b)
        (fun u => L₂.metric u.1 (storedEval (Y₂ u.1) true (d4cPointEquiv u.2)) a b) := fun a b => by
    have hr₁m : r₁ ≤ r_m := le_trans (min_le_right _ _) (min_le_left _ _)
    have hc := hEng.2.2.1.2 4 4 Finset.univ Finset.univ (ball 0 r₁) (ball 0 r_m) r₁ N (d_aux + N) E1 E2
      (fun q => L₁.metric q.1 (d4cPointEquiv q.2) a b) (fun q => L₂.metric q.1 (d4cPointEquiv q.2) a b)
      isOpen_ball isOpen_ball hr₁ (Nat.le_add_left N _)
      (fun k u hu => ((hBox_on u hu).1 _).1) (fun k u hu => ((hBox_on u hu).1 _).2)
      (fun u hu => ⟨(hBox_on u hu).2.2.2.1, (hBox_on u hu).2.2.2.2.1⟩)
      (fun y hy => by ext k; dsimp only [E1, E2]; rw [(hBox_on (0, y) ⟨Metric.mem_ball_self hr₁, hy⟩).2.2.2.2.2.1])
      (fun y _ hy0 k _ => by
        have hyz : y = 0 := funext fun j => hy0 j (Finset.mem_univ j)
        subst hyz; dsimp only [E1]; rw [map_zero, hCen₁.2.1]; rfl)
      (fun k => d4c_jet_mono hCalc isOpen_ball (by omega) (hEv_j _))
      (fun q hq => ((hMetB_on q ⟨Metric.ball_subset_ball hr₁m hq.1, hq.2⟩).1 a b).1)
      (fun q hq => ((hMetB_on q ⟨Metric.ball_subset_ball hr₁m hq.1, hq.2⟩).1 a b).2)
      (hMet_j a b)
    rw [Nat.add_sub_cancel] at hc
    exact ⟨fun u hu => (d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun k => ((hBox_on u hu).1 _).1))
        ((hMetB_on (u.1, E1 u) ⟨Metric.ball_subset_ball hr₁m hu.1, (hBox_on u hu).2.2.2.1⟩).1 a b).1).congr
        (Eventually.of_forall fun p => by dsimp only; rw [hE1_eq]),
      fun u hu => (d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun k => ((hBox_on u hu).1 _).2))
        ((hMetB_on (u.1, E2 u) ⟨Metric.ball_subset_ball hr₁m hu.1, (hBox_on u hu).2.2.2.2.1⟩).1 a b).2).congr
        (Eventually.of_forall fun p => by dsimp only; rw [hE2_eq]),
      fun l hl => (hId 4 Finset.univ (ball 0 r₁) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (hc l hl) fun y _ => by
        congr 1; funext ε; dsimp only; rw [hE1_eq, hE2_eq]⟩
  have hJ_comp : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4cPointEquiv u.2) a b)
        (ball 0 r₁ ×ˢ ball 0 r₁) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4cPointEquiv u.2) a b)
        (ball 0 r₁ ×ˢ ball 0 r₁) ∧
      D4cJetEq Finset.univ (ball (0 : Fin 4 → ℂ) r₁) N d_aux
        (fun u => ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4cPointEquiv u.2) a b)
        (fun u => ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4cPointEquiv u.2) a b) := fun a b => by
    have hpd_j := (hEng.2.1 4 Finset.univ (ball 0 r₁) r₁ N (d_aux + 1)
      (fun u => storedEval (Y₁ u.1) true (d4cPointEquiv u.2) a)
      (fun u => storedEval (Y₂ u.1) true (d4cPointEquiv u.2) a)
      isOpen_ball hr₁
      (fun u hu => ((hBox_on u hu).1 a).1) (fun u hu => ((hBox_on u hu).1 a).2)
      (d4c_jet_mono hCalc isOpen_ball (d₁ := d_aux + 1) (by omega) (hEv_j a))).2 (by omega) (finProdFinEquiv b)
    rw [Nat.add_sub_cancel] at hpd_j
    have hrew1 : ∀ u ∈ ball (0 : ℂ) r₁ ×ˢ ball (0 : Fin 4 → ℂ) r₁,
        ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4cPointEquiv u.2) a b =
        k5PD (finProdFinEquiv b) (fun w => storedEval (Y₁ u.1) true (d4cPointEquiv w) a) u.2 := fun u hu => by
      have hd : DifferentiableAt ℂ (storedEval (Y₁ u.1) true) (d4cPointEquiv u.2) := by
        have h1 : DifferentiableAt ℂ (fun y : Fin 4 → ℂ => storedEval (Y₁ u.1) true (d4cPointEquiv y))
            (d4cPointEquiv.symm (d4cPointEquiv u.2)) := by
          rw [d4cPointEquiv.symm_apply_apply]
          exact (d4c_an_pi fun c => d4c_an_slice_snd ((hBox_on u hu).1 c).1).differentiableAt
        have hcomp := h1.comp (d4cPointEquiv u.2)
          d4cPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt
        exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)
      exact d4c_jacobian_eq_k5PD hd a b
    have hrew2 : ∀ u ∈ ball (0 : ℂ) r₁ ×ˢ ball (0 : Fin 4 → ℂ) r₁,
        ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4cPointEquiv u.2) a b =
        k5PD (finProdFinEquiv b) (fun w => storedEval (Y₂ u.1) true (d4cPointEquiv w) a) u.2 := fun u hu => by
      have hd : DifferentiableAt ℂ (storedEval (Y₂ u.1) true) (d4cPointEquiv u.2) := by
        have h1 : DifferentiableAt ℂ (fun y : Fin 4 → ℂ => storedEval (Y₂ u.1) true (d4cPointEquiv y))
            (d4cPointEquiv.symm (d4cPointEquiv u.2)) := by
          rw [d4cPointEquiv.symm_apply_apply]
          exact (d4c_an_pi fun c => d4c_an_slice_snd ((hBox_on u hu).1 c).2).differentiableAt
        have hcomp := h1.comp (d4cPointEquiv u.2)
          d4cPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt
        exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)
      exact d4c_jacobian_eq_k5PD hd a b
    exact ⟨fun u hu => (d4c_an_k5PD_joint (fun q hq => ((hBox_on q hq).1 a).1) (finProdFinEquiv b) u hu).congr
        (Filter.Eventually.mono ((isOpen_ball.prod isOpen_ball).mem_nhds hu) fun q hq => (hrew1 q hq).symm),
      fun u hu => (d4c_an_k5PD_joint (fun q hq => ((hBox_on q hq).1 a).2) (finProdFinEquiv b) u hu).congr
        (Filter.Eventually.mono ((isOpen_ball.prod isOpen_ball).mem_nhds hu) fun q hq => (hrew2 q hq).symm),
      fun l hl => (hId 4 Finset.univ (ball 0 r₁) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (hpd_j l hl) fun y hy =>
        d4c_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁)) fun ε hε => by
          dsimp only; rw [hrew1 (ε, y) ⟨hε, hy⟩, hrew2 (ε, y) ⟨hε, hy⟩]) l⟩
  -- Combine `generationAuxMetric = (σ²) • Jᵀ * g(E) * J` via Engine Clause 1
  have halg := (hEng.1 4 Finset.univ (ball 0 r₁) r₁ N d_aux isOpen_ball hr₁).1
  have hAux_on : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationAuxMetric (Y₁ u.1) (L₁.metric u.1) (d4cPointEquiv u.2) a b)
        (ball 0 r₁ ×ˢ ball 0 r₁) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationAuxMetric (Y₂ u.1) (L₂.metric u.1) (d4cPointEquiv u.2) a b)
        (ball 0 r₁ ×ˢ ball 0 r₁) ∧
      D4cJetEq Finset.univ (ball (0 : Fin 4 → ℂ) r₁) N d_aux
        (fun u => generationAuxMetric (Y₁ u.1) (L₁.metric u.1) (d4cPointEquiv u.2) a b)
        (fun u => generationAuxMetric (Y₂ u.1) (L₂.metric u.1) (d4cPointEquiv u.2) a b) := by
    have hσ2_an1 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => Y₁ u.1 (.density false) (d4cPointEquiv u.2) ^ 2) (ball 0 r₁ ×ˢ ball 0 r₁) :=
      fun u hu => by simpa [sq] using d4c_an_mul (hBox_on u hu).2.1 (hBox_on u hu).2.1
    have hσ2_an2 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => Y₂ u.1 (.density false) (d4cPointEquiv u.2) ^ 2) (ball 0 r₁ ×ˢ ball 0 r₁) :=
      fun u hu => by simpa [sq] using d4c_an_mul (hBox_on u hu).2.2.1 (hBox_on u hu).2.2.1
    have hσ2_j : D4cJetEq Finset.univ (ball 0 r₁) N d_aux
        (fun u => Y₁ u.1 (.density false) (d4cPointEquiv u.2) ^ 2)
        (fun u => Y₂ u.1 (.density false) (d4cPointEquiv u.2) ^ 2) := by
      have hmul := (halg _ _ _ _ (fun u hu => (hBox_on u hu).2.1) (fun u hu => (hBox_on u hu).2.2.1)
        (fun u hu => (hBox_on u hu).2.1) (fun u hu => (hBox_on u hu).2.2.1) hDen_j hDen_j).2.2
      simpa only [sq] using hmul
    intro a b
    have hpb_eq : ∀ (Y : StoredRayTuple ℂ) (g : MetricField) (x : Point),
        generationAuxMetric Y g x a b = Y (.density false) x ^ 2 *
          ∑ p : Index, ∑ q : Index, ActualNonlinearMetricPullback.jacobian (storedEval Y true) x p a *
            (g (storedEval Y true x) p q * ActualNonlinearMetricPullback.jacobian (storedEval Y true) x q b) := fun Y g x => by
      simp only [generationAuxMetric, ActualNonlinearMetricPullback.pullback, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]
    have hterm_j : ∀ p q : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
          ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4cPointEquiv u.2) p a *
            (L₁.metric u.1 (storedEval (Y₁ u.1) true (d4cPointEquiv u.2)) p q *
              ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4cPointEquiv u.2) q b)) (ball 0 r₁ ×ˢ ball 0 r₁) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
          ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4cPointEquiv u.2) p a *
            (L₂.metric u.1 (storedEval (Y₂ u.1) true (d4cPointEquiv u.2)) p q *
              ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4cPointEquiv u.2) q b)) (ball 0 r₁ ×ˢ ball 0 r₁) ∧
        D4cJetEq Finset.univ (ball 0 r₁) N d_aux
          (fun u => ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4cPointEquiv u.2) p a *
            (L₁.metric u.1 (storedEval (Y₁ u.1) true (d4cPointEquiv u.2)) p q *
              ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4cPointEquiv u.2) q b))
          (fun u => ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4cPointEquiv u.2) p a *
            (L₂.metric u.1 (storedEval (Y₂ u.1) true (d4cPointEquiv u.2)) p q *
              ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4cPointEquiv u.2) q b)) := fun p q => by
      have hm1 := (halg _ _ _ _ (hG_comp p q).1 (hG_comp p q).2.1 (hJ_comp q b).1 (hJ_comp q b).2.1
        (hG_comp p q).2.2 (hJ_comp q b).2.2).2.2
      have hm2 := (halg _ _ _ _ (hJ_comp p a).1 (hJ_comp p a).2.1
        (fun u hu => d4c_an_mul ((hG_comp p q).1 u hu) ((hJ_comp q b).1 u hu))
        (fun u hu => d4c_an_mul ((hG_comp p q).2.1 u hu) ((hJ_comp q b).2.1 u hu))
        (hJ_comp p a).2.2 hm1).2.2
      exact ⟨fun u hu => d4c_an_mul ((hJ_comp p a).1 u hu) (d4c_an_mul ((hG_comp p q).1 u hu) ((hJ_comp q b).1 u hu)),
        fun u hu => d4c_an_mul ((hJ_comp p a).2.1 u hu) (d4c_an_mul ((hG_comp p q).2.1 u hu) ((hJ_comp q b).2.1 u hu)), hm2⟩
    have hsum_j := d4c_jet_sum hEng hId isOpen_ball hr₁ Finset.univ
      (fun p u => ∑ q : Index, ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4cPointEquiv u.2) p a *
        (L₁.metric u.1 (storedEval (Y₁ u.1) true (d4cPointEquiv u.2)) p q * ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4cPointEquiv u.2) q b))
      (fun p u => ∑ q : Index, ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4cPointEquiv u.2) p a *
        (L₂.metric u.1 (storedEval (Y₂ u.1) true (d4cPointEquiv u.2)) p q * ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4cPointEquiv u.2) q b))
      (fun p _ u hu => d4c_an_finset_sum Finset.univ _ fun q _ => (hterm_j p q).1 u hu)
      (fun p _ u hu => d4c_an_finset_sum Finset.univ _ fun q _ => (hterm_j p q).2.1 u hu)
      (fun p _ => d4c_jet_sum hEng hId isOpen_ball hr₁ Finset.univ _ _
        (fun q _ => (hterm_j p q).1) (fun q _ => (hterm_j p q).2.1) (fun q _ => (hterm_j p q).2.2))
    have hsum_an1 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => ∑ p : Index, ∑ q : Index,
        ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4cPointEquiv u.2) p a *
          (L₁.metric u.1 (storedEval (Y₁ u.1) true (d4cPointEquiv u.2)) p q *
            ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4cPointEquiv u.2) q b)) (ball 0 r₁ ×ˢ ball 0 r₁) :=
      fun u hu => d4c_an_finset_sum Finset.univ _ fun p _ => d4c_an_finset_sum Finset.univ _ fun q _ => (hterm_j p q).1 u hu
    have hsum_an2 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => ∑ p : Index, ∑ q : Index,
        ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4cPointEquiv u.2) p a *
          (L₂.metric u.1 (storedEval (Y₂ u.1) true (d4cPointEquiv u.2)) p q *
            ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4cPointEquiv u.2) q b)) (ball 0 r₁ ×ˢ ball 0 r₁) :=
      fun u hu => d4c_an_finset_sum Finset.univ _ fun p _ => d4c_an_finset_sum Finset.univ _ fun q _ => (hterm_j p q).2.1 u hu
    have htot := (halg _ _ _ _ hσ2_an1 hσ2_an2 hsum_an1 hsum_an2 hσ2_j hsum_j).2.2
    refine ⟨fun u hu => (d4c_an_mul (hσ2_an1 u hu) (hsum_an1 u hu)).congr (Eventually.of_forall fun p => (hpb_eq _ _ _).symm),
      fun u hu => (d4c_an_mul (hσ2_an2 u hu) (hsum_an2 u hu)).congr (Eventually.of_forall fun p => (hpb_eq _ _ _).symm),
      fun l hl => (hId 4 Finset.univ (ball 0 r₁) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (htot l hl) fun y _ => by
        congr 1; funext ε; simp only [hpb_eq]⟩
  -- Non-vanishing determinant at `(0, 0)` from `IsPrescribedAuxiliaryMetric`
  have hdet_ev : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
      (generationAuxMetric (Y₁ u.1) (L₁.metric u.1) (d4cPointEquiv u.2)).det ≠ 0 ∧
      (generationAuxMetric (Y₂ u.1) (L₂.metric u.1) (d4cPointEquiv u.2)).det ≠ 0 := by
    have h1 := (d4c_an_matrix_det fun a b => (hAux_on a b).1 (0, 0) ⟨Metric.mem_ball_self hr₁, Metric.mem_ball_self hr₁⟩).continuousAt.eventually_ne
      (by show (generationAuxMetric (Y₁ 0) (L₁.metric 0) (d4cPointEquiv 0)).det ≠ 0; rw [map_zero]; exact (hAuxMet0.1 0 (Metric.mem_ball_self hDom₁.1)).1)
    have h2 := (d4c_an_matrix_det fun a b => (hAux_on a b).2.1 (0, 0) ⟨Metric.mem_ball_self hr₁, Metric.mem_ball_self hr₁⟩).continuousAt.eventually_ne
      (by show (generationAuxMetric (Y₂ 0) (L₂.metric 0) (d4cPointEquiv 0)).det ≠ 0; rw [map_zero]; exact (hAuxMet0.2 0 (Metric.mem_ball_self hDom₂.1)).1)
    exact h1.and h2
  obtain ⟨r₂, hr₂, hdetB⟩ := Metric.eventually_nhds_iff_ball.mp hdet_ev
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  refine ⟨r, r, hr, hr, le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)),
    fun u hu => hdetB u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_right _ _), lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (min_le_right _ _)⟩),
    fun y hy => ?_, fun a b => ?_⟩
  · have hy₁ : y ∈ ball (0 : Fin 4 → ℂ) r₁ := Metric.ball_subset_ball (min_le_left _ _) hy
    have hb := hBox_on (0, y) ⟨Metric.mem_ball_self hr₁, hy₁⟩
    have hEeq_ev : storedEval (Y₁ 0) true =ᶠ[𝓝 (d4cPointEquiv y)] storedEval (Y₂ 0) true := by
      have hpre := (d4cPointEquiv.symm.continuous.continuousAt (x := d4cPointEquiv y)).preimage_mem_nhds
        ((isOpen_ball (x := (0 : Fin 4 → ℂ)) (ε := r₁)).mem_nhds (by rw [d4cPointEquiv.symm_apply_apply]; exact hy₁))
      exact Filter.Eventually.mono hpre fun x hx => by
        have h := (hBox_on (0, d4cPointEquiv.symm x) ⟨Metric.mem_ball_self hr₁, hx⟩).2.2.2.2.2.1
        simpa using h
    have hJeq : ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ 0) true) (d4cPointEquiv y) =
        ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ 0) true) (d4cPointEquiv y) := by
      unfold ActualNonlinearMetricPullback.jacobian; rw [hEeq_ev.fderiv_eq]
    have hmeq : L₁.metric 0 (storedEval (Y₁ 0) true (d4cPointEquiv y)) = L₂.metric 0 (storedEval (Y₂ 0) true (d4cPointEquiv y)) := by
      rw [← hb.2.2.2.2.2.1]
      have hm1 := (hMetB_on (0, d4cPointEquiv.symm (storedEval (Y₁ 0) true (d4cPointEquiv y))) ⟨Metric.mem_ball_self hr_m, hb.2.2.2.1⟩).2
      simpa using hm1.1.trans hm1.2.symm
    unfold generationAuxMetric ActualNonlinearMetricPullback.pullback
    rw [hb.2.2.2.2.2.2, hJeq, hmeq]
  · exact ⟨(hAux_on a b).1.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) (Metric.ball_subset_ball (min_le_left _ _))),
      (hAux_on a b).2.1.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) (Metric.ball_subset_ball (min_le_left _ _))),
      d4c_jet_restrict hId isOpen_ball isOpen_ball (Metric.ball_subset_ball (min_le_left _ _)) (hAux_on a b).2.2⟩

private theorem d4c_step1b_ray_field
    (_hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {N d_field : ℕ} (_D₁ _D₂ : GenerationDomains) (L₁ L₂ : FiniteSourceMetricLift)
    (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    {rε_a rPt_a : ℝ} (hrε_a : 0 < rε_a) (hrPt_a : 0 < rPt_a)
    (hAuxDet : ∀ u ∈ ball (0 : ℂ) rε_a ×ˢ ball (0 : Fin 4 → ℂ) rPt_a,
      (generationAuxMetric (Y₁ u.1) (L₁.metric u.1) (d4cPointEquiv u.2)).det ≠ 0 ∧
      (generationAuxMetric (Y₂ u.1) (L₂.metric u.1) (d4cPointEquiv u.2)).det ≠ 0)
    (hAux0 : ∀ y ∈ ball (0 : Fin 4 → ℂ) rPt_a,
      generationAuxMetric (Y₁ 0) (L₁.metric 0) (d4cPointEquiv y) =
        generationAuxMetric (Y₂ 0) (L₂.metric 0) (d4cPointEquiv y))
    (hAuxJet : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationAuxMetric (Y₁ u.1) (L₁.metric u.1) (d4cPointEquiv u.2) a b)
        (ball 0 rε_a ×ˢ ball 0 rPt_a) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationAuxMetric (Y₂ u.1) (L₂.metric u.1) (d4cPointEquiv u.2) a b)
        (ball 0 rε_a ×ˢ ball 0 rPt_a) ∧
      D4cJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt_a) N d_field
        (fun u => generationAuxMetric (Y₁ u.1) (L₁.metric u.1) (d4cPointEquiv u.2) a b)
        (fun u => generationAuxMetric (Y₂ u.1) (L₂.metric u.1) (d4cPointEquiv u.2) a b))
    {rε_g rPt_g R'_g : ℝ} (hrε_g : 0 < rε_g) (hrPt_g : 0 < rPt_g) (_h1R'_g : 1 < R'_g)
    (hGraphAn : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_g) ∧ ‖w 4‖ < R'_g ∧ ‖w 5‖ < R'_g}
      ∀ i, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => Y₁ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) (ball 0 rε_g ×ˢ U₆) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => Y₂ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) (ball 0 rε_g ×ˢ U₆))
    (hGraphJet : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_g) ∧ ‖w 4‖ < R'_g ∧ ‖w 5‖ < R'_g}
      ∀ i, D4cJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N (d_field + 1)
        (fun u => Y₁ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
        (fun u => Y₂ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))) :
    let rε := min rε_a rε_g
    let rPt := min rPt_a rPt_g
    let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R'_g ∧ ‖w 5‖ < R'_g}
    0 < rε ∧ 0 < rPt ∧
      ∀ (i : K5Chart) (a : Index),
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
          launchRayField (Y₁ u.1) (L₁.metric u.1) i ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a)
          (ball 0 rε ×ˢ U₆) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
          launchRayField (Y₂ u.1) (L₂.metric u.1) i ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a)
          (ball 0 rε ×ˢ U₆) ∧
        D4cJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N d_field
          (fun u => launchRayField (Y₁ u.1) (L₁.metric u.1) i ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a)
          (fun u => launchRayField (Y₂ u.1) (L₂.metric u.1) i ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a) := by
  intro rε rPt U₆
  have hrε : 0 < rε := lt_min hrε_a hrε_g
  have hrPt : 0 < rPt := lt_min hrPt_a hrPt_g
  have hU₆O : IsOpen U₆ := d4c_isOpen_U6 rPt R'_g
  let S6 : Finset (Fin 6) := {0, 1, 2, 3}
  let pr4 : (Fin 6 → ℂ) → (Fin 4 → ℂ) := fun w k => w (Fin.castAdd 2 k)
  have hpr4_mem : ∀ w ∈ U₆, pr4 w ∈ ball (0 : Fin 4 → ℂ) rPt_a := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hrPt_a]; intro k; exact lt_of_lt_of_le (hw.1 k) (min_le_left _ _)
  -- Invert `g_auxᵀ` on `ball 0 rε_a ×ˢ ball 0 rPt_a` via Engine Clause 1
  let B₁ : ℂ × (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun u =>
    Matrix.of fun p q => (Matrix.transpose (generationAuxMetric (Y₁ u.1) (L₁.metric u.1) (d4cPointEquiv u.2))) (finProdFinEquiv.symm p) (finProdFinEquiv.symm q)
  let B₂ : ℂ × (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun u =>
    Matrix.of fun p q => (Matrix.transpose (generationAuxMetric (Y₂ u.1) (L₂.metric u.1) (d4cPointEquiv u.2))) (finProdFinEquiv.symm p) (finProdFinEquiv.symm q)
  have hBinv := (hEng.1 4 Finset.univ (ball 0 rPt_a) rε_a N d_field isOpen_ball hrε_a).2.2 4 B₁ B₂
    (fun p q => (hAuxJet _ _).1) (fun p q => (hAuxJet _ _).2.1)
    (fun y hy => ⟨by
        have hdet : (Matrix.transpose (generationAuxMetric (Y₁ 0) (L₁.metric 0) (d4cPointEquiv y))).det ≠ 0 := by
          rw [Matrix.det_transpose]; exact (hAuxDet (0, y) ⟨Metric.mem_ball_self hrε_a, hy⟩).1
        exact (d4c_matrix_inv_reindex _ hdet).1,
      by ext p q; simp [B₁, B₂, hAux0 y hy]⟩)
    (fun p q => (hAuxJet _ _).2.2)
  have hInv4 : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => (Matrix.transpose (generationAuxMetric (Y₁ u.1) (L₁.metric u.1) (d4cPointEquiv u.2)))⁻¹ a b)
        (ball 0 rε_a ×ˢ ball 0 rPt_a) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => (Matrix.transpose (generationAuxMetric (Y₂ u.1) (L₂.metric u.1) (d4cPointEquiv u.2)))⁻¹ a b)
        (ball 0 rε_a ×ˢ ball 0 rPt_a) ∧
      D4cJetEq Finset.univ (ball 0 rPt_a) N d_field
        (fun u => (Matrix.transpose (generationAuxMetric (Y₁ u.1) (L₁.metric u.1) (d4cPointEquiv u.2)))⁻¹ a b)
        (fun u => (Matrix.transpose (generationAuxMetric (Y₂ u.1) (L₂.metric u.1) (d4cPointEquiv u.2)))⁻¹ a b) := fun a b =>
    ⟨fun u hu => d4c_an_matrix_inv (E := ℂ × (Fin 4 → ℂ)) (ι := Index)
        (A := fun v : ℂ × (Fin 4 → ℂ) => Matrix.transpose (generationAuxMetric (Y₁ v.1) (L₁.metric v.1) (d4cPointEquiv v.2)))
        (fun p q => (hAuxJet q p).1 u hu) (by rw [Matrix.det_transpose]; exact (hAuxDet u hu).1) a b,
     fun u hu => d4c_an_matrix_inv (E := ℂ × (Fin 4 → ℂ)) (ι := Index)
        (A := fun v : ℂ × (Fin 4 → ℂ) => Matrix.transpose (generationAuxMetric (Y₂ v.1) (L₂.metric v.1) (d4cPointEquiv v.2)))
        (fun p q => (hAuxJet q p).2.1 u hu) (by rw [Matrix.det_transpose]; exact (hAuxDet u hu).2) a b,
     fun l hl => (hId 4 Finset.univ (ball 0 rPt_a) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _
       (hBinv (finProdFinEquiv a) (finProdFinEquiv b) l hl) fun y hy =>
         d4c_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_a)) fun ε hε => by
           have hd1 : (Matrix.transpose (generationAuxMetric (Y₁ ε) (L₁.metric ε) (d4cPointEquiv y))).det ≠ 0 := by
             rw [Matrix.det_transpose]; exact (hAuxDet (ε, y) ⟨hε, hy⟩).1
           have hd2 : (Matrix.transpose (generationAuxMetric (Y₂ ε) (L₂.metric ε) (d4cPointEquiv y))).det ≠ 0 := by
             rw [Matrix.det_transpose]; exact (hAuxDet (ε, y) ⟨hε, hy⟩).2
           dsimp only [B₁, B₂]; rw [← (d4c_matrix_inv_reindex _ hd1).2 a b, ← (d4c_matrix_inv_reindex _ hd2).2 a b]) l⟩
  -- Pull `(g_auxᵀ)⁻¹` to `U₆` via Engine Clause 3a (0 degree loss)
  have hInv6 : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => (Matrix.transpose (generationAuxMetric (Y₁ u.1) (L₁.metric u.1) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))))⁻¹ a b)
        (ball 0 rε ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => (Matrix.transpose (generationAuxMetric (Y₂ u.1) (L₂.metric u.1) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))))⁻¹ a b)
        (ball 0 rε ×ˢ U₆) ∧
      D4cJetEq S6 U₆ N d_field
        (fun u => (Matrix.transpose (generationAuxMetric (Y₁ u.1) (L₁.metric u.1) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))))⁻¹ a b)
        (fun u => (Matrix.transpose (generationAuxMetric (Y₂ u.1) (L₂.metric u.1) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))))⁻¹ a b) := fun a b =>
    ⟨fun u hu => d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun k => d4c_an_comp_of analyticAt_snd (d4c_an_proj (Fin.castAdd 2 k) u.2)))
        ((hInv4 a b).1 (u.1, pr4 u.2) ⟨Metric.ball_subset_ball (min_le_left _ _) hu.1, hpr4_mem u.2 hu.2⟩),
     fun u hu => d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun k => d4c_an_comp_of analyticAt_snd (d4c_an_proj (Fin.castAdd 2 k) u.2)))
        ((hInv4 a b).2.1 (u.1, pr4 u.2) ⟨Metric.ball_subset_ball (min_le_left _ _) hu.1, hpr4_mem u.2 hu.2⟩),
     fun l hl => hEng.2.2.1.1 6 4 S6 Finset.univ U₆ (ball 0 rPt_a) pr4 (d_field + 1) _
       hU₆O isOpen_ball (fun k w _ => d4c_an_proj (Fin.castAdd 2 k) w) hpr4_mem
       (fun w _ hw0 k _ => hw0 (Fin.castAdd 2 k) (by fin_cases k <;> decide)) ((hInv4 a b).2.2 l hl)⟩
  refine ⟨hrε, hrPt, fun i a => ?_⟩
  let U₆g : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_g) ∧ ‖w 4‖ < R'_g ∧ ‖w 5‖ < R'_g}
  have hU₆_sub : U₆ ⊆ U₆g := fun w hw => ⟨fun k => lt_of_lt_of_le (hw.1 k) (min_le_right _ _), hw.2⟩
  -- Spatial gradient `∂_x f_i` via Engine Clause 2 (`k5PD`)
  have hGrad : ∀ b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => fderiv ℂ (fun y : MPt => Y₁ u.1 (.graph i) (y, ![u.2 4, u.2 5]))
        (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (Pi.single b 1)) (ball 0 rε ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => fderiv ℂ (fun y : MPt => Y₂ u.1 (.graph i) (y, ![u.2 4, u.2 5]))
        (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (Pi.single b 1)) (ball 0 rε ×ˢ U₆) ∧
      D4cJetEq S6 U₆ N d_field
        (fun u => fderiv ℂ (fun y : MPt => Y₁ u.1 (.graph i) (y, ![u.2 4, u.2 5]))
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (Pi.single b 1))
        (fun u => fderiv ℂ (fun y : MPt => Y₂ u.1 (.graph i) (y, ![u.2 4, u.2 5]))
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (Pi.single b 1)) := fun b => by
    have hpd := (hEng.2.1 6 S6 U₆ rε N (d_field + 1)
      (fun u => Y₁ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
      (fun u => Y₂ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
      hU₆O hrε
      ((hGraphAn i).1.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _)) hU₆_sub))
      ((hGraphAn i).2.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _)) hU₆_sub))
      (d4c_jet_restrict hId (d4c_isOpen_U6 rPt_g R'_g) hU₆O hU₆_sub (hGraphJet i))).2 (by omega) (Fin.castAdd 2 (finProdFinEquiv b))
    rw [Nat.add_sub_cancel] at hpd
    have hrew : ∀ (Y : StoredRayTuple ℂ) (w : Fin 6 → ℂ),
        AnalyticAt ℂ (fun v : Fin 6 → ℂ => Y (.graph i) (fun idx => v (Fin.castAdd 2 (finProdFinEquiv idx)), ![v 4, v 5])) w →
        fderiv ℂ (fun y : MPt => Y (.graph i) (y, ![w 4, w 5]))
          (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) (Pi.single b 1) =
        k5PD (Fin.castAdd 2 (finProdFinEquiv b))
          (fun v : Fin 6 → ℂ => Y (.graph i) (fun idx => v (Fin.castAdd 2 (finProdFinEquiv idx)), ![v 4, v 5])) w := fun Y w han => by
      let emb : MPt → (Fin 6 → ℂ) := fun y => Fin.append (d4cPointEquiv.symm y) ![w 4, w 5]
      let e6 : Fin 6 → ℂ := Pi.single (Fin.castAdd 2 (finProdFinEquiv b)) (1 : ℂ)
      let eb : MPt := Pi.single b (1 : ℂ)
      have hline : (fun t : ℂ => Y (.graph i) ((fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) + t • eb, ![w 4, w 5])) =
          (fun t : ℂ => Y (.graph i) (fun idx => (w + t • e6) (Fin.castAdd 2 (finProdFinEquiv idx)), ![(w + t • e6) 4, (w + t • e6) 5])) := by
        funext t; congr 1
        refine Prod.ext (funext fun idx => ?_) (funext fun s => ?_)
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eb, e6]
          by_cases h : idx = b
          · subst h; simp
          · have hne : Fin.castAdd 2 (finProdFinEquiv idx) ≠ Fin.castAdd 2 (finProdFinEquiv b) :=
              fun he => h (finProdFinEquiv.injective (Fin.ext (by have := congrArg Fin.val he; simp at this; exact this)))
            rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
        · fin_cases s
          · have hne : (4 : Fin 6) ≠ Fin.castAdd 2 (finProdFinEquiv b) := fun he => by have := congrArg Fin.val he; simp at this; omega
            simp [e6, Pi.single_eq_of_ne hne]
          · have hne : (5 : Fin 6) ≠ Fin.castAdd 2 (finProdFinEquiv b) := fun he => by have := congrArg Fin.val he; simp at this; omega
            simp [e6, Pi.single_eq_of_ne hne]
      have hd1 : HasDerivAt (fun t : ℂ => Y (.graph i) (fun idx => (w + t • e6) (Fin.castAdd 2 (finProdFinEquiv idx)), ![(w + t • e6) 4, (w + t • e6) 5]))
          (k5PD (Fin.castAdd 2 (finProdFinEquiv b)) (fun v => Y (.graph i) (fun idx => v (Fin.castAdd 2 (finProdFinEquiv idx)), ![v 4, v 5])) w) 0 := by
        have hl : HasDerivAt (fun t : ℂ => w + t • e6) e6 0 := by
          have h1 := (hasDerivAt_const (0 : ℂ) w).add ((hasDerivAt_id (0 : ℂ)).smul_const e6)
          rw [zero_add, one_smul] at h1; exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        have hfd : HasFDerivAt (fun v => Y (.graph i) (fun idx => v (Fin.castAdd 2 (finProdFinEquiv idx)), ![v 4, v 5]))
            (fderiv ℂ (fun v => Y (.graph i) (fun idx => v (Fin.castAdd 2 (finProdFinEquiv idx)), ![v 4, v 5])) w) (w + (0 : ℂ) • e6) := by
          rw [zero_smul, add_zero]; exact han.differentiableAt.hasFDerivAt
        exact (hfd.comp_hasDerivAt 0 hl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have hemb_w : emb (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) = w := by
        ext s; refine Fin.addCases (m := 4) (n := 2)
          (fun k => by simp [emb, Fin.append_left, d4c_pointEquiv_symm_apply])
          (fun r => by fin_cases r; exact Fin.append_right _ _ (0 : Fin 2); exact Fin.append_right _ _ (1 : Fin 2)) s
      have han_y : AnalyticAt ℂ (fun y : MPt => Y (.graph i) (y, ![w 4, w 5]))
          (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) := by
        have hemb_an : AnalyticAt ℂ emb (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) :=
          d4c_an_pi fun s => Fin.addCases (m := 4) (n := 2)
            (fun k => by
              have e : (fun y => emb y (Fin.castAdd 2 k)) = fun y => y (finProdFinEquiv.symm k) :=
                funext fun y => by simp [emb, Fin.append_left, d4c_pointEquiv_symm_apply]
              rw [e]; exact d4c_an_proj _ _)
            (fun r => by
              have e : (fun y => emb y (Fin.natAdd 4 r)) = fun _ => (![w 4, w 5] : K5Dir) r :=
                funext fun y => Fin.append_right _ _ r
              rw [e]; exact analyticAt_const) s
        have hcomp := d4c_an_comp_of hemb_an (by rw [hemb_w]; exact han)
        exact hcomp.congr (Eventually.of_forall fun y => by
          dsimp only; congr 1
          refine Prod.ext (funext fun idx => by simp [emb, Fin.append_left, d4c_pointEquiv_symm_apply])
            (funext fun r => by
              fin_cases r
              · change emb y (Fin.natAdd 4 (0 : Fin 2)) = w 4; exact Fin.append_right (d4cPointEquiv.symm y) ![w 4, w 5] (0 : Fin 2)
              · change emb y (Fin.natAdd 4 (1 : Fin 2)) = w 5; exact Fin.append_right (d4cPointEquiv.symm y) ![w 4, w 5] (1 : Fin 2)))
      have hd2 : HasDerivAt (fun t : ℂ => Y (.graph i) ((fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) + t • eb, ![w 4, w 5]))
          (fderiv ℂ (fun y : MPt => Y (.graph i) (y, ![w 4, w 5])) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) eb) 0 := by
        have hl : HasDerivAt (fun t : ℂ => (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) + t • eb) eb 0 := by
          have h1 := (hasDerivAt_const (0 : ℂ) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))).add ((hasDerivAt_id (0 : ℂ)).smul_const eb)
          rw [zero_add, one_smul] at h1; exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        have hfd : HasFDerivAt (fun y : MPt => Y (.graph i) (y, ![w 4, w 5]))
            (fderiv ℂ (fun y : MPt => Y (.graph i) (y, ![w 4, w 5])) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))))
            ((fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) + (0 : ℂ) • eb) := by
          rw [zero_smul, add_zero]; exact han_y.differentiableAt.hasFDerivAt
        exact (hfd.comp_hasDerivAt 0 hl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      rw [hline] at hd2; exact hd2.unique hd1
    have hpd_an1 := d4c_an_k5PD_joint ((hGraphAn i).1.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_right rε_a rε_g)) hU₆_sub)) (Fin.castAdd 2 (finProdFinEquiv b))
    have hpd_an2 := d4c_an_k5PD_joint ((hGraphAn i).2.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_right rε_a rε_g)) hU₆_sub)) (Fin.castAdd 2 (finProdFinEquiv b))
    refine ⟨fun u hu => (hpd_an1 u hu).congr (Filter.Eventually.mono ((isOpen_ball.prod hU₆O).mem_nhds hu) fun q hq =>
        (hrew (Y₁ q.1) q.2 (d4c_an_slice_snd ((hGraphAn i).1 q ⟨Metric.ball_subset_ball (min_le_right rε_a rε_g) hq.1, hU₆_sub hq.2⟩))).symm),
      fun u hu => (hpd_an2 u hu).congr (Filter.Eventually.mono ((isOpen_ball.prod hU₆O).mem_nhds hu) fun q hq =>
        (hrew (Y₂ q.1) q.2 (d4c_an_slice_snd ((hGraphAn i).2 q ⟨Metric.ball_subset_ball (min_le_right rε_a rε_g) hq.1, hU₆_sub hq.2⟩))).symm),
      fun l hl => (hId 6 S6 U₆ hU₆O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hpd l hl) fun w hw =>
        d4c_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε)) fun ε hε => by
          dsimp only
          rw [hrew (Y₁ ε) w (d4c_an_slice_snd ((hGraphAn i).1 (ε, w) ⟨Metric.ball_subset_ball (min_le_right rε_a rε_g) hε, hU₆_sub hw⟩)),
              hrew (Y₂ ε) w (d4c_an_slice_snd ((hGraphAn i).2 (ε, w) ⟨Metric.ball_subset_ball (min_le_right rε_a rε_g) hε, hU₆_sub hw⟩))]) l⟩
  have halg6 := (hEng.1 6 S6 U₆ rε N d_field hU₆O hrε).1
  have hterm : ∀ b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        (Matrix.transpose (generationAuxMetric (Y₁ u.1) (L₁.metric u.1) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))))⁻¹ a b *
          fderiv ℂ (fun y : MPt => Y₁ u.1 (.graph i) (y, ![u.2 4, u.2 5])) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (Pi.single b 1))
        (ball 0 rε ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        (Matrix.transpose (generationAuxMetric (Y₂ u.1) (L₂.metric u.1) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))))⁻¹ a b *
          fderiv ℂ (fun y : MPt => Y₂ u.1 (.graph i) (y, ![u.2 4, u.2 5])) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (Pi.single b 1))
        (ball 0 rε ×ˢ U₆) ∧
      D4cJetEq S6 U₆ N d_field
        (fun u => (Matrix.transpose (generationAuxMetric (Y₁ u.1) (L₁.metric u.1) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))))⁻¹ a b *
          fderiv ℂ (fun y : MPt => Y₁ u.1 (.graph i) (y, ![u.2 4, u.2 5])) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (Pi.single b 1))
        (fun u => (Matrix.transpose (generationAuxMetric (Y₂ u.1) (L₂.metric u.1) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))))⁻¹ a b *
          fderiv ℂ (fun y : MPt => Y₂ u.1 (.graph i) (y, ![u.2 4, u.2 5])) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (Pi.single b 1)) := fun b =>
    ⟨fun u hu => d4c_an_mul ((hInv6 a b).1 u hu) ((hGrad b).1 u hu),
     fun u hu => d4c_an_mul ((hInv6 a b).2.1 u hu) ((hGrad b).2.1 u hu),
     (halg6 _ _ _ _ (hInv6 a b).1 (hInv6 a b).2.1 (hGrad b).1 (hGrad b).2.1 (hInv6 a b).2.2 (hGrad b).2.2).2.2⟩
  have hsum := d4c_jet_sum hEng hId hU₆O hrε Finset.univ _ _
    (fun b _ => (hterm b).1) (fun b _ => (hterm b).2.1) (fun b _ => (hterm b).2.2)
  exact ⟨fun u hu => (d4c_an_finset_sum Finset.univ _ fun b _ => (hterm b).1 u hu).congr
      (Eventually.of_forall fun p => by simp [launchRayField, Matrix.mulVec, dotProduct]),
    fun u hu => (d4c_an_finset_sum Finset.univ _ fun b _ => (hterm b).2.1 u hu).congr
      (Eventually.of_forall fun p => by simp [launchRayField, Matrix.mulVec, dotProduct]),
    fun l hl => hsum l hl⟩

/-- Non-vanishing of `launchRayField` at `(ε = 0, x = 0)` for `‖q‖ ≤ 1`, proved directly from
`T_4_2_central_sky_branch_readout`, `T_4_2_central_sky_branch_value`, `T_6_3_central_stored_angle_on_direction_ball`,
and `T_6_3_launch_seed_of_central_direction` (ZERO Cartan `W` dependencies). -/
private theorem d4c_launchRayField_ne_zero
    (hSkyB : T_4_2_sky_branch) (hSkyLoc : T_4_2_sky_local)
    (hCenRead : T_4_2_central_sky_branch_readout) (hCenVal : T_4_2_central_sky_branch_value)
    (hCenAng : T_6_3_central_stored_angle_on_direction_ball)
    (hSeed : T_6_3_launch_seed_of_central_direction)
    {N : ℕ} (P : GenerationPresentation) (Λ : ℂ) (D : GenerationDomains)
    (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
    (norm : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ)
    (hDom : HasCommonSkyBuffer D)
    (hLT : IsLaunchFiniteMetricTransport N P Λ D L A)
    (hCen : IsActualCentralStorage D (Y 0) (norm 0))
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (hEv0 : IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L A 0)) D (Y 0) ∧
      IsLaunchChartNormalization P D (Y 0) (generationPhysicalRay P Λ L A 0) (norm 0) ∧
      IsPrescribedAuxiliaryMetric D (Y 0) (L.metric 0) ∧
      IsStoredRayGeometry D (Y 0) (norm 0) ∧
      CentralDirectionStorage (Y 0))
    (_hMetFlat0 : L.metric 0 0 = FixedTangent.metric)
    (i : K5Chart) (q : K5Dir) (hq : ‖q‖ ≤ 1) :
    launchRayField (Y 0) (L.metric 0) i q 0 ≠ 0 := by
  let e := P.physicalChart; let c := e i
  have hflow := (hLT.1.self_of_nhds).1
  have htr := (hLT.1.self_of_nhds).2.2
  have hseed := hSeed hDom hEv0.2.2.2.2 i
  have hang : centralStoredAngle (Y 0) i q = -q :=
    (hCenAng Set.univ (0 : GenerationParam 0) (Set.mem_univ _) 0 le_rfl P D (fun _ => Y) (norm 0) Λ
      (L.metric 0) (A.frame 0) (A.geodesic 0) (A.parallelTractor 0) A.ambientRadius A.chartRadius A.velocityBound A.timeRadius
      hflow htr hDom hEv0.2.1 hCen hEv0.2.2.2.1 hAn i hseed q (hq.trans_lt hDom.2.1)).1
  have hregM : ∀ s (z : P9Pt), z ∈ D.core (.moser i false s) → DifferentiableAt ℂ (fun u : P9Pt => Y 0 (.moser i false s) u) z :=
    fun s z hz => (d4c_an_slice_snd (d4c_an_moser hAn i false s
      (d4c_core_sub_parent hDom (.moser i false s) hz))).differentiableAt
  have hregJ : ∀ s (z : P9Pt), z ∈ D.core (.moser i true s) → DifferentiableAt ℂ (fun u : P9Pt => Y 0 (.moser i true s) u) z :=
    fun s z hz => (d4c_an_slice_snd (d4c_an_moser hAn i true s
      (d4c_core_sub_parent hDom (.moser i true s) hz))).differentiableAt
  have hregW : ∀ s (y : MPt × K5Dir), y ∈ D.core (.graphDirectionInverse i s) →
      DifferentiableAt ℂ (fun u : MPt × K5Dir => Y 0 (.graphDirectionInverse i s) u) y :=
    fun s y hy => (d4c_an_slice_snd (d4c_an_graphDirectionInverse hAn i s
      (d4c_core_sub_parent hDom (.graphDirectionInverse i s) hy))).differentiableAt
  have hother_ne : ∀ a : Bool, p1Other a ≠ p1Hat a := fun a => by cases a <;> decide
  have hhat_ne : ∀ a : Bool, p1Hat a ≠ p1Other a := fun a h => hother_ne a h.symm
  have hgrad : ∀ v : MPt, fderiv ℂ (fun x => Y 0 (.graph i) (x, q)) 0 v = tvGraphCovector c q v := by
    intro v
    let X := storedEval (Y 0) true
    let U : MPt → ℂ × ℂ := fun x => (Y 0 (.graphDirectionInverse i 0) (x, q), Y 0 (.graphDirectionInverse i 1) (x, q))
    let w : MPt → P9Pt := fun x => atlasCoord (hitTransition (A.frame 0) (A.geodesic 0) A.timeRadius A.chartRadius e)
      (skyFamily (A.frame 0) (A.geodesic 0) A.timeRadius A.chartRadius e (X x) c.1 c.2 (U x)) i
    obtain ⟨rpos, ang, _, chartOpen, tube, moserCore, _, pointCores, _⟩ := hDom
    have hq' : ‖q‖ < D.directionRadius := hq.trans_lt ang
    have absU (j : Fin 2) : ‖q j‖ ≤ 1 := (norm_le_pi_norm _ _).trans hq
    have hn (j : Fin 2) : ‖q j‖ < D.directionRadius := (norm_le_pi_norm _ _).trans_lt hq'
    have zeroIn : (0 : MPt) ∈ Metric.ball 0 D.pointRadius := Metric.mem_ball_self rpos
    have U0 : U 0 = (-q 0, -q 1) := by
      have h0 : Y 0 (.graphDirectionInverse i 0) (0, q) = -q 0 := congrFun hang 0
      have h1 : Y 0 (.graphDirectionInverse i 1) (0, q) = -q 1 := congrFun hang 1
      simp only [U, h0, h1]
    have u₁ : ‖(U 0).1‖ ≤ 1 := by rw [U0, norm_neg]; exact absU 0
    have u₂ : ‖(U 0).2‖ ≤ 1 := by rw [U0, norm_neg]; exact absU 1
    have dU : DifferentiableAt ℂ U 0 :=
      (DifferentiableAt.comp (0 : MPt) (hregW 0 (0, q) (((pointCores 0 zeroIn).2.2 i q hq').2.2 0))
        (hasFDerivAt_prodMk_left (𝕜 := ℂ) (0 : MPt) q).differentiableAt).prodMk
      (DifferentiableAt.comp (0 : MPt) (hregW 1 (0, q) (((pointCores 0 zeroIn).2.2 i q hq').2.2 1))
        (hasFDerivAt_prodMk_left (𝕜 := ℂ) (0 : MPt) q).differentiableAt)
    let zq : P9Pt := ![0, 0, q 0, 0, q 1]
    have zSky : ModelSkyIn D zq := ⟨⟨rfl, rfl, rfl⟩, hn 0, hn 1⟩
    have zIn : zq ∈ D.chart i := by
      obtain ⟨δ, hδ, hTube⟩ := tube
      exact hTube i ⟨by simpa [zq] using hδ, by simpa [zq] using hδ, by simpa [zq] using hδ, hn 0, hn 1⟩
    rcases hnorm0 : norm 0 with ⟨Uₛ, Oₛ, φₛ, αₛ, cₛ, Qₛ, Gₛ, Hₛ, Iₛ, Yₛ, Tₛ⟩
    rw [hnorm0] at hEv0 hCen
    dsimp only [generationPhysicalRay, generationRayTupleWithFrame] at hEv0
    obtain ⟨_, X0, _, dX, _, moser0, _⟩ := hCen
    change X 0 = 0 at X0; change HasFDerivAt X (ContinuousLinearMap.id ℂ MPt) 0 at dX
    have hUₛ : Uₛ = D.chart := hEv0.2.2.2.1.1
    obtain ⟨m0, j0, dm0, _⟩ := moser0 i zq (by rwa [hUₛ]) zSky
    obtain ⟨_, _, hStored⟩ := hEv0.2.1
    have hw : ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius,
        storedMoser (Y 0) i true (w x) = k5Jet1 (fun q' => Y 0 (.graph i) (x, q')) q := fun x hx =>
      ((hStored x hx).2.2.2.2 i q hq').2.2.2.2.2.2
    have hflatRead : ∀ (f : K5Dir → ℂ), tvHitForm q (generationFlatToPhysical (k5Jet1 f q)) = f q := fun f => by
      simp [tvHitForm, generationFlatToPhysical, k5Jet1]; ring
    have hf : (fun x => Y 0 (.graph i) (x, q)) =ᶠ[𝓝 0]
        fun x => tvHitForm q (generationFlatToPhysical (storedMoser (Y 0) i true (w x))) :=
      Filter.Eventually.mono (Metric.ball_mem_nhds (0 : MPt) rpos) fun x hx => by
        dsimp only; rw [hw x hx]; exact (hflatRead (fun q' => Y 0 (.graph i) (x, q'))).symm
    obtain ⟨-, branchDiff⟩ := hSkyB (L.metric 0) (A.frame 0) (A.geodesic 0) A.ambientRadius A.chartRadius A.velocityBound A.timeRadius
      A.chartRadius A.timeRadius hflow hflow.1 le_rfl hflow.2.1 le_rfl
    have branchGerm : w =ᶠ[𝓝 (0 : MPt)] fun y => (skyBranch (A.frame 0) (A.geodesic 0) A.timeRadius A.chartRadius (X y) c (U y)).1 := by
      have onB := (hSkyLoc (L.metric 0) (A.frame 0) (A.geodesic 0) A.ambientRadius A.chartRadius A.velocityBound A.timeRadius
        A.chartRadius A.timeRadius K5Chart e (hitTransition (A.frame 0) (A.geodesic 0) A.timeRadius A.chartRadius e)
        hflow hflow.1 le_rfl hflow.2.1 le_rfl htr 0 c.1 c.2 (U 0) (by simp; linarith [hflow.1])).2
      have paired := (dX.continuousAt.prodMk dU.continuousAt).tendsto; rw [X0] at paired
      have hc : skyChart c.1 c.2 (U 0) = c := by simp [skyChart, p1Normal, u₁, u₂]
      filter_upwards [paired.eventually onB] with y hy
      have hsame := hy.2.2.2; rw [hc] at hsame
      simp only [c, Equiv.symm_apply_apply, ↓reduceIte] at hsame
      exact hsame.2
    have hopen : IsOpen {p : MPt × (ℂ × ℂ) | ‖p.1‖ < A.chartRadius / 5 ∧ ‖p.2.1‖ < 5 / 4 ∧ ‖p.2.2‖ < 5 / 4} :=
      (isOpen_lt continuous_fst.norm continuous_const).inter
        ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
          (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
    have hq₁ : ‖(U 0).1‖ < 5 / 4 := u₁.trans_lt (by norm_num)
    have hq₂ : ‖(U 0).2‖ < 5 / 4 := u₂.trans_lt (by norm_num)
    have hmem : (X 0, U 0) ∈ {p : MPt × (ℂ × ℂ) | ‖p.1‖ < A.chartRadius / 5 ∧ ‖p.2.1‖ < 5 / 4 ∧ ‖p.2.2‖ < 5 / 4} :=
      ⟨by rw [X0, norm_zero]; linarith [hflow.1], hq₁, hq₂⟩
    have dw : DifferentiableAt ℂ w 0 :=
      (DifferentiableAt.comp (0 : MPt) ((branchDiff c _ hmem).differentiableAt (hopen.mem_nhds hmem))
        (dX.differentiableAt.prodMk dU)).fst.congr_of_eventuallyEq branchGerm
    have w0 : w 0 = generationFlatToPhysical zq := by
      have hv := hCenVal (L.metric 0) (A.frame 0) (A.geodesic 0) A.ambientRadius A.chartRadius A.velocityBound A.timeRadius
        hflow c (-q 0, -q 1) (by rw [norm_neg]; exact (absU 0).trans_lt (by norm_num))
        (by rw [norm_neg]; exact (absU 1).trans_lt (by norm_num))
      have flat0 : generationFlatToPhysical zq = ![0, 0, 0, -q 0, -q 1] := by simp [generationFlatToPhysical, zq]
      rw [branchGerm.self_of_nhds]; dsimp only; rw [X0, U0, flat0]; exact congrArg Prod.fst hv
    obtain ⟨_, _, hmos⟩ := hEv0.1
    have dM : DifferentiableAt ℂ (storedMoser (Y 0) i false) zq := differentiableAt_pi.mpr fun s => hregM s zq (moserCore i s zIn)
    have dJ : DifferentiableAt ℂ (storedMoser (Y 0) i true) (generationFlatToPhysical zq) :=
      differentiableAt_pi.mpr fun s => hregJ s (generationFlatToPhysical zq) (by rw [← m0]; exact (hmos i zq zIn).2.2.2.2.2.1 s)
    have leftInv : (storedMoser (Y 0) i true ∘ storedMoser (Y 0) i false) =ᶠ[𝓝 zq] id :=
      Filter.Eventually.mono ((chartOpen i).mem_nhds zIn) fun y hy => (hmos i y hy).2.2.1
    have hJM : (fderiv ℂ (storedMoser (Y 0) i true) (generationFlatToPhysical zq)).comp
        (fderiv ℂ generationFlatToPhysical zq) = ContinuousLinearMap.id ℂ P9Pt := by
      have dJ' : DifferentiableAt ℂ (storedMoser (Y 0) i true) (storedMoser (Y 0) i false zq) := by rw [m0]; exact dJ
      have h := (dJ'.hasFDerivAt.comp zq dM.hasFDerivAt).fderiv
      rw [leftInv.fderiv_eq, fderiv_id] at h; rw [m0, dm0] at h; exact h.symm
    have hAB (u : P9Pt) : fderiv ℂ generationFlatToPhysical zq
        (fderiv ℂ (storedMoser (Y 0) i true) (generationFlatToPhysical zq) u) = u := by
      have hlin : ((fderiv ℂ (storedMoser (Y 0) i true) (generationFlatToPhysical zq) : P9Pt →ₗ[ℂ] P9Pt) ∘ₗ
          (fderiv ℂ generationFlatToPhysical zq : P9Pt →ₗ[ℂ] P9Pt)) = LinearMap.id :=
        LinearMap.ext fun u' => by simpa using DFunLike.congr_fun hJM u'
      simpa using LinearMap.congr_fun ((LinearMap.comp_eq_id_comm ℂ P9Pt).mpr hlin) u
    have hΦH : (tvHitForm q).comp ((fderiv ℂ generationFlatToPhysical zq).comp
        (fderiv ℂ (storedMoser (Y 0) i true) (generationFlatToPhysical zq))) = tvHitForm q :=
      ContinuousLinearMap.ext fun u => by simp [hAB u]
    have hFlatDiff : DifferentiableAt ℂ generationFlatToPhysical zq :=
      differentiableAt_pi.mpr fun k => by fin_cases k <;> simp [generationFlatToPhysical] <;> fun_prop
    have hΦ : HasFDerivAt (fun u => tvHitForm q (generationFlatToPhysical (storedMoser (Y 0) i true u))) (tvHitForm q) (w 0) := by
      have hFlat : HasFDerivAt generationFlatToPhysical (fderiv ℂ generationFlatToPhysical zq)
          (storedMoser (Y 0) i true (generationFlatToPhysical zq)) := by rw [j0]; exact hFlatDiff.hasFDerivAt
      have hc := (tvHitForm q).hasFDerivAt.comp (generationFlatToPhysical zq)
        (hFlat.comp (generationFlatToPhysical zq) dJ.hasFDerivAt)
      rw [hΦH] at hc; rw [w0]; exact hc
    have hfd : HasFDerivAt (fun x => Y 0 (.graph i) (x, q)) ((tvHitForm q).comp (fderiv ℂ w 0)) 0 :=
      (hΦ.comp (0 : MPt) dw.hasFDerivAt).congr_of_eventuallyEq hf
    have htv_hit : ∀ w' : P9Pt, tvHitForm q w' = tvGraphCovector c q (hitBase c w') := fun w' => by
      change w' 2 + q 0 * w' 1 + q 1 * w' 0 = hitBase c w' (p1Other c.1, p1Other c.2) +
        q 0 * hitBase c w' (p1Hat c.1, p1Other c.2) + q 1 * hitBase c w' (p1Other c.1, p1Hat c.2) +
        q 0 * q 1 * hitBase c w' (p1Hat c.1, p1Hat c.2)
      simp [hitBase, hother_ne, hhat_ne]
    have kills : tvGraphCovector c q (nullDir c (U 0)) = 0 := by
      rw [U0]
      change nullDir c (-q 0, -q 1) (p1Other c.1, p1Other c.2) +
        q 0 * nullDir c (-q 0, -q 1) (p1Hat c.1, p1Other c.2) +
        q 1 * nullDir c (-q 0, -q 1) (p1Other c.1, p1Hat c.2) +
        q 0 * q 1 * nullDir c (-q 0, -q 1) (p1Hat c.1, p1Hat c.2) = 0
      simp [nullDir, p1Spinor, hother_ne]; ring
    have hRead := hCenRead (L.metric 0) (A.frame 0) (A.geodesic 0) A.ambientRadius A.chartRadius A.velocityBound A.timeRadius
      hflow c X U X0 dX dU hq₁ hq₂ (tvGraphCovector c q) kills v
    have hHw : (fun x => tvHitForm q (w x)) =ᶠ[𝓝 0]
        fun x => tvGraphCovector c q (hitBase c (skyBranch (A.frame 0) (A.geodesic 0) A.timeRadius A.chartRadius (X x) c (U x)).1) :=
      branchGerm.mono fun y hy => by dsimp only; rw [htv_hit, hy]
    have e1 : fderiv ℂ (fun x => tvHitForm q (w x)) 0 = (tvHitForm q).comp (fderiv ℂ w 0) :=
      ((tvHitForm q).hasFDerivAt.comp (0 : MPt) dw.hasFDerivAt).fderiv
    rw [hfd.fderiv, ← e1, hHw.fderiv_eq]; exact hRead
  -- Show gradient ≠ 0 and `(g_aux 0)ᵀ` is invertible (`= FixedTangent.metric`)
  have hgrad_ne : (fun k : Index => fderiv ℂ (fun y : MPt => Y 0 (.graph i) (y, q)) 0 (Pi.single k 1)) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (p1Other c.1, p1Other c.2)
    rw [hgrad] at h1
    have hval : tvGraphCovector c q (Pi.single (p1Other c.1, p1Other c.2) 1) = 1 := by
      change (Pi.single (p1Other c.1, p1Other c.2) (1 : ℂ) : MPt) (p1Other c.1, p1Other c.2) +
        q 0 * (Pi.single (p1Other c.1, p1Other c.2) (1 : ℂ) : MPt) (p1Hat c.1, p1Other c.2) +
        q 1 * (Pi.single (p1Other c.1, p1Other c.2) (1 : ℂ) : MPt) (p1Other c.1, p1Hat c.2) +
        q 0 * q 1 * (Pi.single (p1Other c.1, p1Other c.2) (1 : ℂ) : MPt) (p1Hat c.1, p1Hat c.2) = 1
      have h1' : (p1Hat c.1, p1Other c.2) ≠ (p1Other c.1, p1Other c.2) := fun h => hhat_ne c.1 (congrArg Prod.fst h)
      have h2' : (p1Other c.1, p1Hat c.2) ≠ (p1Other c.1, p1Other c.2) := fun h => hhat_ne c.2 (congrArg Prod.snd h)
      have h3' : (p1Hat c.1, p1Hat c.2) ≠ (p1Other c.1, p1Other c.2) := fun h => hhat_ne c.1 (congrArg Prod.fst h)
      rw [Pi.single_eq_same, Pi.single_eq_of_ne h1', Pi.single_eq_of_ne h2', Pi.single_eq_of_ne h3']; ring
    rw [hval] at h1; exact one_ne_zero h1
  have hAuxDet0 : (generationAuxMetric (Y 0) (L.metric 0) 0).det ≠ 0 :=
    (hEv0.2.2.1 0 (Metric.mem_ball_self hDom.1)).1
  intro hzero
  apply hgrad_ne
  unfold launchRayField at hzero
  let A₀ := Matrix.transpose (generationAuxMetric (Y 0) (L.metric 0) 0)
  have hU : IsUnit A₀.det := by dsimp only [A₀]; rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hAuxDet0
  calc (fun k => fderiv ℂ (fun y : MPt => Y 0 (.graph i) (y, q)) 0 (Pi.single k 1))
      = (A₀ * A₀⁻¹).mulVec _ := by rw [Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
    _ = A₀.mulVec (A₀⁻¹.mulVec _) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by dsimp only [A₀]; rw [hzero]; ext a; simp [Matrix.mulVec, dotProduct]

/-! ## Section 3: Stored Ray Start (`launchRayStart`) and `.cauchy` Prefix Propagation -/

private theorem d4c_step2a_launch_start
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus) (hTrunc : T_6_jet_coeff_trunc_formula) (hBasic : T_5_jet_coeff_basic) (hHitBase : T_6_3_hit_base_analytic_at)
    {N d_start : ℕ} (P : GenerationPresentation) (D₁ D₂ : GenerationDomains)
    (norm₁ norm₂ : ℂ → RayTuple K5Chart) (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hDom₁ : HasCommonSkyBuffer D₁) (hDom₂ : HasCommonSkyBuffer D₂)
    (hCen₁ : IsActualCentralStorage D₁ (Y₁ 0) (norm₁ 0))
    (hCen₂ : IsActualCentralStorage D₂ (Y₂ 0) (norm₂ 0))
    (hAn₁ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₁ (fun _ => Y₁) s)
    (hAn₂ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₂ (fun _ => Y₂) s)
    (hG0₁ : IsStoredRayGeometry D₁ (Y₁ 0) (norm₁ 0))
    (hG0₂ : IsStoredRayGeometry D₂ (Y₂ 0) (norm₂ 0))
    {δ_m R_m : ℝ} (hδ_m : 0 < δ_m) (h1R_m : 1 < R_m)
    (hMosSub : ∀ i, k5Tube δ_m R_m ⊆ D₁.chart i ∩ D₂.chart i)
    (hMosJet : ∀ i (q : Fin 5), ContactNormalJetEq N (d_start + N) (k5Tube δ_m R_m)
      (fun z => jetTrunc N (fun ε => Y₁ ε (.moser i false q) z))
      (fun z => jetTrunc N (fun ε => Y₂ ε (.moser i false q) z)))
    (hEvJet : ∀ q : Index, SpatialJetEqAtMarkV2 N (d_start + N)
      (fun x => jetTrunc N (fun ε => Y₁ ε (.evaluation false q) x))
      (fun x => jetTrunc N (fun ε => Y₂ ε (.evaluation false q) x)))
    (hMos0 : ∀ i (q : Fin 5) (z₀ : P9Pt), CompactModelSky z₀ → ∀ᶠ z in 𝓝 z₀, Y₁ 0 (.moser i false q) z = Y₂ 0 (.moser i false q) z)
    (hEv0 : ∀ q : Index, ∀ᶠ x : Point in 𝓝 (0 : Point), Y₁ 0 (.evaluation false q) x = Y₂ 0 (.evaluation false q) x) :
    ∃ rε_s δ_s R_s : ℝ, 0 < rε_s ∧ 0 < δ_s ∧ 1 < R_s ∧ δ_s ≤ δ_m ∧ R_s ≤ R_m ∧
      ∀ (i : K5Chart),
        (∀ z ∈ k5Tube δ_s R_s, launchRayStart P (Y₁ 0) i z = launchRayStart P (Y₂ 0) i z) ∧
        (∀ z ∈ k5Tube δ_s R_s, z ∈ k5Sky → launchRayStart P (Y₁ 0) i z = 0) ∧
        ∀ (a : Index),
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₁ u.1) i u.2 a) (ball 0 rε_s ×ˢ k5Tube δ_s R_s) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₂ u.1) i u.2 a) (ball 0 rε_s ×ˢ k5Tube δ_s R_s) ∧
          D4cJetEq k5NormalIdx (k5Tube δ_s R_s) N d_start
            (fun u => launchRayStart P (Y₁ u.1) i u.2 a) (fun u => launchRayStart P (Y₂ u.1) i u.2 a) := by
  -- Box around `(0, 0)` for `storedEval false`
  have hEvAn4 : ∀ a : Index,
      AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₁ u.1) false (d4cPointEquiv u.2) a) (0, 0) ∧
      AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₂ u.1) false (d4cPointEquiv u.2) a) (0, 0) := fun a =>
    ⟨d4c_an_pull_fin4 (d4c_an_evaluation hAn₁ false a
        (d4c_core_sub_parent hDom₁ (.evaluation false a) ((hDom₁.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₁.1)).1 false a))),
     d4c_an_pull_fin4 (d4c_an_evaluation hAn₂ false a
        (d4c_core_sub_parent hDom₂ (.evaluation false a) ((hDom₂.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₂.1)).1 false a)))⟩
  have hEv_ev : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
      (∀ a, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => storedEval (Y₁ q.1) false (d4cPointEquiv q.2) a) u ∧
        AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => storedEval (Y₂ q.1) false (d4cPointEquiv q.2) a) u) ∧
      storedEval (Y₁ 0) false (d4cPointEquiv u.2) = storedEval (Y₂ 0) false (d4cPointEquiv u.2) := by
    have h1 := Filter.eventually_all.mpr fun a => (hEvAn4 a).1.eventually_analyticAt.and (hEvAn4 a).2.eventually_analyticAt
    have h2 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
        storedEval (Y₁ 0) false (d4cPointEquiv u.2) = storedEval (Y₂ 0) false (d4cPointEquiv u.2) :=
      ((d4cPointEquiv.continuous.comp continuous_snd).continuousAt (x := ((0 : ℂ), (0 : Fin 4 → ℂ)))).tendsto.eventually
        (by dsimp only [Function.comp_apply]; rw [map_zero]; exact (Filter.eventually_all.mpr hEv0).mono fun x hx => funext hx)
    exact h1.and h2
  obtain ⟨r_e, hr_e, hEvB⟩ := Metric.eventually_nhds_iff_ball.mp hEv_ev
  have hEvB_on : ∀ u ∈ ball (0 : ℂ) r_e ×ˢ ball (0 : Fin 4 → ℂ) r_e,
      (∀ a, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => storedEval (Y₁ q.1) false (d4cPointEquiv q.2) a) u ∧
        AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => storedEval (Y₂ q.1) false (d4cPointEquiv q.2) a) u) ∧
      storedEval (Y₁ 0) false (d4cPointEquiv u.2) = storedEval (Y₂ 0) false (d4cPointEquiv u.2) :=
    fun u hu => hEvB u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hu.1, Metric.mem_ball.mp hu.2⟩)
  have hEv_j : ∀ a : Index, D4cJetEq Finset.univ (ball (0 : Fin 4 → ℂ) r_e) N (d_start + N)
      (fun u => storedEval (Y₁ u.1) false (d4cPointEquiv u.2) a)
      (fun u => storedEval (Y₂ u.1) false (d4cPointEquiv u.2) a) := fun a =>
    d4c_ideal_of_spatial_fin4 hCalc hTrunc hr_e hr_e
      (f₁ := fun u => Y₁ u.1 (.evaluation false a) u.2) (f₂ := fun u => Y₂ u.1 (.evaluation false a) u.2)
      (fun u hu => ((hEvB_on u hu).1 a).1) (fun u hu => ((hEvB_on u hu).1 a).2) (hEvJet a)
  -- Local balls around each `z₀ ∈ CompactModelSky` where `storedMoser i false` & `hitBase` map into `ball 0 r_e`
  have hloc : ∀ z₀, CompactModelSky z₀ → ∃ ρ : ℝ, 0 < ρ ∧
      ∃ rε_z : ℝ, 0 < rε_z ∧ rε_z ≤ r_e ∧ ball z₀ ρ ⊆ k5Tube δ_m R_m ∧
      ∀ i : K5Chart,
        (∀ u ∈ ball (0 : ℂ) rε_z ×ˢ ball z₀ ρ,
          (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.moser i false q) v.2) u ∧
            AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.moser i false q) v.2) u) ∧
          d4cPointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₁ u.1) i false u.2)) ∈ ball (0 : Fin 4 → ℂ) r_e ∧
          d4cPointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₂ u.1) i false u.2)) ∈ ball (0 : Fin 4 → ℂ) r_e) ∧
        ∀ z ∈ ball z₀ ρ, storedMoser (Y₁ 0) i false z = storedMoser (Y₂ 0) i false z := by
    intro z₀ hz₀
    have hz₀_m : z₀ ∈ k5Tube δ_m R_m := ⟨by rw [hz₀.1.1, norm_zero]; exact hδ_m, by rw [hz₀.1.2.1, norm_zero]; exact hδ_m,
      by rw [hz₀.1.2.2, norm_zero]; exact hδ_m, lt_of_le_of_lt hz₀.2.1 h1R_m, lt_of_le_of_lt hz₀.2.2 h1R_m⟩
    have hM_ev : ∀ i : K5Chart, ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
        (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.moser i false q) v.2) u ∧
          AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.moser i false q) v.2) u) ∧
        d4cPointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₁ u.1) i false u.2)) ∈ ball (0 : Fin 4 → ℂ) r_e ∧
        d4cPointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₂ u.1) i false u.2)) ∈ ball (0 : Fin 4 → ℂ) r_e ∧
        storedMoser (Y₁ 0) i false u.2 = storedMoser (Y₂ 0) i false u.2 := fun i => by
      have ha1 : ∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.moser i false q) v.2) (0, z₀) := fun q =>
        d4c_an_moser hAn₁ i false q
          (d4c_core_sub_parent hDom₁ (.moser i false q) (hDom₁.2.2.2.2.2.1 i q (hMosSub i hz₀_m).1))
      have ha2 : ∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.moser i false q) v.2) (0, z₀) := fun q =>
        d4c_an_moser hAn₂ i false q
          (d4c_core_sub_parent hDom₂ (.moser i false q) (hDom₂.2.2.2.2.2.1 i q (hMosSub i hz₀_m).2))
      have hm10 : storedMoser (Y₁ 0) i false z₀ = generationFlatToPhysical z₀ :=
        (hCen₁.2.2.2.2.2.1 i z₀ (by rw [hG0₁.1]; exact (hMosSub i hz₀_m).1)
          ⟨hz₀.1, lt_of_le_of_lt hz₀.2.1 hDom₁.2.1, lt_of_le_of_lt hz₀.2.2 hDom₁.2.1⟩).1
      have hm20 : storedMoser (Y₂ 0) i false z₀ = generationFlatToPhysical z₀ :=
        (hCen₂.2.2.2.2.2.1 i z₀ (by rw [hG0₂.1]; exact (hMosSub i hz₀_m).2)
          ⟨hz₀.1, lt_of_le_of_lt hz₀.2.1 hDom₂.2.1, lt_of_le_of_lt hz₀.2.2 hDom₂.2.1⟩).1
      have hhb1 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
          d4cPointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₁ u.1) i false u.2)) ∈ ball (0 : Fin 4 → ℂ) r_e :=
        (d4c_an_comp_of (d4c_an_comp_of (d4c_an_pi ha1) (hHitBase (P.physicalChart i) _))
          (d4cPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _)).continuousAt.preimage_mem_nhds
          ((isOpen_ball (x := (0 : Fin 4 → ℂ)) (ε := r_e)).mem_nhds
            (by change d4cPointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₁ 0) i false z₀)) ∈ ball (0 : Fin 4 → ℂ) r_e
                rw [hm10, d4c_flat_to_phys_sky_hitBase _ z₀ hz₀.1, map_zero]; exact Metric.mem_ball_self hr_e))
      have hhb2 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
          d4cPointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₂ u.1) i false u.2)) ∈ ball (0 : Fin 4 → ℂ) r_e :=
        (d4c_an_comp_of (d4c_an_comp_of (d4c_an_pi ha2) (hHitBase (P.physicalChart i) _))
          (d4cPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _)).continuousAt.preimage_mem_nhds
          ((isOpen_ball (x := (0 : Fin 4 → ℂ)) (ε := r_e)).mem_nhds
            (by change d4cPointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₂ 0) i false z₀)) ∈ ball (0 : Fin 4 → ℂ) r_e
                rw [hm20, d4c_flat_to_phys_sky_hitBase _ z₀ hz₀.1, map_zero]; exact Metric.mem_ball_self hr_e))
      have h0e : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), storedMoser (Y₁ 0) i false u.2 = storedMoser (Y₂ 0) i false u.2 :=
        continuous_snd.continuousAt.tendsto.eventually
          ((Filter.eventually_all.mpr fun q => hMos0 i q z₀ hz₀).mono fun z hz => funext hz)
      have han := Filter.eventually_all.mpr fun q => (ha1 q).eventually_analyticAt.and (ha2 q).eventually_analyticAt
      filter_upwards [han, hhb1, hhb2, h0e] with u h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
    have hall := (Filter.eventually_all.mpr hM_ev).and
      (continuous_snd.continuousAt.preimage_mem_nhds ((d4c_isOpen_k5Tube δ_m R_m).mem_nhds hz₀_m))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
    let r' := min r r_e
    have hr' : 0 < r' := lt_min hr hr_e
    refine ⟨r', hr', r', hr', min_le_right _ _, fun z hz => (hball (0, z) (by rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff]; exact ⟨hr, lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)⟩)).2, fun i => ⟨fun u hu => ?_, fun z hz => ?_⟩⟩
    · have h := (hball u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_left _ _), lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (min_le_left _ _)⟩)).1 i
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    · exact ((hball (0, z) (by rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff]; exact ⟨hr, lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)⟩)).1 i).2.2.2
  -- Extract a uniform tube `k5Tube δ_s R_s` and amplitude radius `rε_s` via compactness of `CompactModelSky`!
  let K : Set P9Pt := {z | CompactModelSky z}
  have hK_cpt : IsCompact K := by
    let e : (ℂ × ℂ) → P9Pt := fun p => ![0, 0, p.1, 0, p.2]
    have hcont : Continuous e := continuous_pi fun q => by fin_cases q <;> [exact continuous_const; exact continuous_const; exact continuous_fst; exact continuous_const; exact continuous_snd]
    have himg : K = e '' (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) := by
      ext z; constructor
      · rintro ⟨⟨h0, h1, h3⟩, h2, h4⟩; exact ⟨(z 2, z 4), ⟨by simpa using h2, by simpa using h4⟩, by ext q; fin_cases q <;> simp [e, h0, h1, h3]⟩
      · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨rfl, rfl, rfl⟩, by simpa [e] using h1, by simpa [e] using h2⟩
    rw [himg]; exact ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).image hcont
  choose ρ hρ_pos rε_z hrε_z hrε_le hsub_z hprop_z using hloc
  have hcov : K ⊆ ⋃ z : {z // z ∈ K}, ball z.1 (ρ z.1 z.2 / 2) := fun z hz =>
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hρ_pos z hz))⟩
  obtain ⟨s, hs⟩ := hK_cpt.elim_finite_subcover (fun z : {z // z ∈ K} => ball z.1 (ρ z.1 z.2 / 2)) (fun _ => isOpen_ball) hcov
  have hne : s.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0K : (0 : P9Pt) ∈ K := ⟨⟨rfl, rfl, rfl⟩, by simp, by simp⟩
    have := hs h0K; rw [hemp] at this; simp at this
  let rε_s : ℝ := s.inf' hne (fun z => rε_z z.1 z.2)
  have hrε_s : 0 < rε_s := (Finset.lt_inf'_iff hne).mpr fun z _ => hrε_z z.1 z.2
  have hrε_s_e : rε_s ≤ r_e := by
    obtain ⟨z, hz⟩ := hne; exact le_trans (Finset.inf'_le _ hz) (hrε_le z.1 z.2)
  let ε : ℝ := s.inf' hne (fun z => ρ z.1 z.2 / 2)
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hne).mpr fun z _ => half_pos (hρ_pos z.1 z.2)
  let δ_s : ℝ := min ε δ_m
  let R_s : ℝ := min (1 + ε) (min R_m (min D₁.directionRadius D₂.directionRadius))
  have hδ_s : 0 < δ_s := lt_min hε_pos hδ_m
  have h1R_s : 1 < R_s := lt_min (by linarith) (lt_min h1R_m (lt_min hDom₁.2.1 hDom₂.2.1))
  let Us : Set P9Pt := k5Tube δ_s R_s
  have hUsO : IsOpen Us := d4c_isOpen_k5Tube δ_s R_s
  have hUs_cover : ∀ w ∈ Us, ∃ z ∈ s, w ∈ ball z.1 (ρ z.1 z.2) := fun w hw => by
    let pr : ℂ → ℂ := fun c => if ‖c‖ ≤ 1 then c else (1 / ‖c‖ : ℝ) • c
    have hpr_le : ∀ c : ℂ, ‖pr c‖ ≤ 1 := fun c => by
      dsimp only [pr]; split_ifs with hc; · exact hc
      · have hpos : (0 : ℝ) < ‖c‖ := lt_trans zero_lt_one (not_le.mp hc)
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp; rfl
    have hpr_dist : ∀ c : ℂ, ‖c‖ < 1 + ε → ‖c - pr c‖ < ε := fun c hc => by
      dsimp only [pr]; split_ifs with hle; · rw [sub_self, norm_zero]; exact hε_pos
      · have h1 : (1 : ℝ) < ‖c‖ := not_le.mp hle
        have hpos : (0 : ℝ) < ‖c‖ := lt_trans zero_lt_one h1
        have hrew : c - (1 / ‖c‖ : ℝ) • c = ((1 : ℝ) - 1 / ‖c‖) • c := by rw [sub_smul, one_smul]
        rw [hrew, norm_smul, Real.norm_of_nonneg (by rw [sub_nonneg]; exact div_le_one_of_le₀ h1.le hpos.le)]
        have hmul : (1 - 1 / ‖c‖) * ‖c‖ = ‖c‖ - 1 := by field_simp
        rw [hmul]; linarith
    let z' : P9Pt := ![0, 0, pr (w 2), 0, pr (w 4)]
    have hz'K : z' ∈ K := ⟨⟨rfl, rfl, rfl⟩, hpr_le (w 2), hpr_le (w 4)⟩
    obtain ⟨z, hz_s, hzb⟩ := Set.mem_iUnion₂.mp (hs hz'K)
    have hε_le : ε ≤ ρ z.1 z.2 / 2 := Finset.inf'_le _ hz_s
    have hdist_wz' : dist w z' < ε := by
      rw [dist_eq_norm, pi_norm_lt_iff hε_pos]; intro q; fin_cases q
      · simpa [z'] using lt_of_lt_of_le hw.1 (min_le_left _ _)
      · simpa [z'] using lt_of_lt_of_le hw.2.1 (min_le_left _ _)
      · simpa [z'] using hpr_dist (w 2) (lt_of_lt_of_le hw.2.2.2.1 (min_le_left _ _))
      · simpa [z'] using lt_of_lt_of_le hw.2.2.1 (min_le_left _ _)
      · simpa [z'] using hpr_dist (w 4) (lt_of_lt_of_le hw.2.2.2.2 (min_le_left _ _))
    refine ⟨z, hz_s, ?_⟩
    rw [Metric.mem_ball]; calc dist w z.1 ≤ dist w z' + dist z' z.1 := dist_triangle w z' z.1
      _ < ε + ρ z.1 z.2 / 2 := add_lt_add hdist_wz' (Metric.mem_ball.mp hzb)
      _ ≤ ρ z.1 z.2 / 2 + ρ z.1 z.2 / 2 := by linarith
      _ = ρ z.1 z.2 := add_halves _
  have hUs_sub_m : Us ⊆ k5Tube δ_m R_m := fun w hw =>
    ⟨lt_of_lt_of_le hw.1 (min_le_right _ _), lt_of_lt_of_le hw.2.1 (min_le_right _ _),
     lt_of_lt_of_le hw.2.2.1 (min_le_right _ _),
     lt_of_lt_of_le hw.2.2.2.1 (le_trans (min_le_right _ _) (min_le_left _ _)),
     lt_of_lt_of_le hw.2.2.2.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  refine ⟨rε_s, δ_s, R_s, hrε_s, hδ_s, h1R_s, min_le_right _ _, le_trans (min_le_right _ _) (min_le_left _ _), fun i => ?_⟩
  have hMos_an : ∀ q : Fin 5, AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.moser i false q) u.2) (ball 0 rε_s ×ˢ Us) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.moser i false q) u.2) (ball 0 rε_s ×ˢ Us) := fun q =>
    ⟨fun u hu => by obtain ⟨z, hz, hwb⟩ := hUs_cover u.2 hu.2; exact ((hprop_z z.1 z.2 i).1 u ⟨Metric.ball_subset_ball (Finset.inf'_le _ hz) hu.1, hwb⟩).1 q |>.1,
     fun u hu => by obtain ⟨z, hz, hwb⟩ := hUs_cover u.2 hu.2; exact ((hprop_z z.1 z.2 i).1 u ⟨Metric.ball_subset_ball (Finset.inf'_le _ hz) hu.1, hwb⟩).1 q |>.2⟩
  have hMos0_Us : ∀ z ∈ Us, storedMoser (Y₁ 0) i false z = storedMoser (Y₂ 0) i false z := fun z hz => by
    obtain ⟨z₀, _, hwb⟩ := hUs_cover z hz; exact (hprop_z z₀.1 z₀.2 i).2 z hwb
  have hHB_mem : ∀ u ∈ ball (0 : ℂ) rε_s ×ˢ Us,
      d4cPointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₁ u.1) i false u.2)) ∈ ball (0 : Fin 4 → ℂ) r_e ∧
      d4cPointEquiv.symm (hitBase (P.physicalChart i) (storedMoser (Y₂ u.1) i false u.2)) ∈ ball (0 : Fin 4 → ℂ) r_e := fun u hu => by
    obtain ⟨z, hz, hwb⟩ := hUs_cover u.2 hu.2
    have h := (hprop_z z.1 z.2 i).1 u ⟨Metric.ball_subset_ball (Finset.inf'_le _ hz) hu.1, hwb⟩
    exact ⟨h.2.1, h.2.2⟩
  have hMos_jet_s : ∀ q : Fin 5, D4cJetEq k5NormalIdx Us N (d_start + N)
      (fun u => Y₁ u.1 (.moser i false q) u.2) (fun u => Y₂ u.1 (.moser i false q) u.2) := fun q l hl => by
    have hres := d4c_ideal_restrict hId (d4c_isOpen_k5Tube δ_m R_m) hUsO hUs_sub_m (hMosJet i q l hl)
    refine (hId 5 k5NormalIdx Us hUsO).2.2.2.2.2.2.2.2.2.1 _ _ _ hres fun z hz => ?_
    have ha1 := d4c_an_comp_of (analyticAt_id.prod analyticAt_const) ((hMos_an q).1 (0, z) ⟨Metric.mem_ball_self hrε_s, hz⟩)
    have ha2 := d4c_an_comp_of (analyticAt_id.prod analyticAt_const) ((hMos_an q).2 (0, z) ⟨Metric.mem_ball_self hrε_s, hz⟩)
    rw [d4c_jetCoeff_sub hBasic N _ _ l, hTrunc N _ l, hTrunc N _ l]; simp only [hl, ↓reduceIte]
    exact (d4c_ampTaylorCoeff_sub_lin ha1 ha2 l).symm
  let φ₁ : ℂ × P9Pt → (Fin 4 → ℂ) := fun u k => hitBase (P.physicalChart i) (storedMoser (Y₁ u.1) i false u.2) (finProdFinEquiv.symm k)
  let φ₂ : ℂ × P9Pt → (Fin 4 → ℂ) := fun u k => hitBase (P.physicalChart i) (storedMoser (Y₂ u.1) i false u.2) (finProdFinEquiv.symm k)
  have hφ1_eq : ∀ u, d4cPointEquiv (φ₁ u) = hitBase (P.physicalChart i) (storedMoser (Y₁ u.1) i false u.2) := fun u => by
    ext idx; rw [d4c_pointEquiv_apply]; dsimp only [φ₁]; rw [Equiv.symm_apply_apply]
  have hφ2_eq : ∀ u, d4cPointEquiv (φ₂ u) = hitBase (P.physicalChart i) (storedMoser (Y₂ u.1) i false u.2) := fun u => by
    ext idx; rw [d4c_pointEquiv_apply]; dsimp only [φ₂]; rw [Equiv.symm_apply_apply]
  have hφ_props : ∀ k : Fin 4, AnalyticOnNhd ℂ (fun u => φ₁ u k) (ball 0 rε_s ×ˢ Us) ∧
      AnalyticOnNhd ℂ (fun u => φ₂ u k) (ball 0 rε_s ×ˢ Us) ∧
      D4cJetEq k5NormalIdx Us N (d_start + N) (fun u => φ₁ u k) (fun u => φ₂ u k) := fun k => by
    dsimp only [φ₁, φ₂]; unfold hitBase; split_ifs
    · exact ⟨analyticOnNhd_const, analyticOnNhd_const, fun l _ => by simpa [ampTaylorCoeff] using d4c_ideal_zero hUsO _⟩
    · exact ⟨(hMos_an 0).1, (hMos_an 0).2, hMos_jet_s 0⟩
    · exact ⟨(hMos_an 1).1, (hMos_an 1).2, hMos_jet_s 1⟩
    · exact ⟨(hMos_an 2).1, (hMos_an 2).2, hMos_jet_s 2⟩
  refine ⟨fun z hz => ?_, fun z hz hsky => ?_, fun a => ?_⟩
  · have hm := hMos0_Us z hz
    have hmem := (hHB_mem (0, z) ⟨Metric.mem_ball_self hrε_s, hz⟩).1
    have he := (hEvB_on (0, φ₁ (0, z)) ⟨Metric.mem_ball_self hr_e, hmem⟩).2
    rw [hφ1_eq] at he; unfold launchRayStart; rw [← hm]; exact he
  · have hmod : ModelSkyIn D₁ z := ⟨hsky, lt_of_lt_of_le hz.2.2.2.1 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))),
      lt_of_lt_of_le hz.2.2.2.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))⟩
    have hm := (hCen₁.2.2.2.2.2.1 i z (by rw [hG0₁.1]; exact (hMosSub i (hUs_sub_m hz)).1) hmod).1
    unfold launchRayStart; rw [hm, d4c_flat_to_phys_sky_hitBase _ z hsky, hCen₁.1]
  · have hcomp := hEng.2.2.1.2 5 4 k5NormalIdx Finset.univ Us (ball 0 r_e) rε_s N (d_start + N) φ₁ φ₂
      (fun q => storedEval (Y₁ q.1) false (d4cPointEquiv q.2) a)
      (fun q => storedEval (Y₂ q.1) false (d4cPointEquiv q.2) a)
      hUsO isOpen_ball hrε_s (Nat.le_add_left N _) (fun k => (hφ_props k).1) (fun k => (hφ_props k).2.1)
      hHB_mem (fun z hz => by ext k; dsimp only [φ₁, φ₂]; rw [hMos0_Us z hz])
      (fun z hz hz0 k _ => by
        have hsky : z ∈ k5Sky := ⟨hz0 0 (by decide), hz0 1 (by decide), hz0 3 (by decide)⟩
        have hmod : ModelSkyIn D₁ z := ⟨hsky, lt_of_lt_of_le hz.2.2.2.1 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))),
          lt_of_lt_of_le hz.2.2.2.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))⟩
        have hm := (hCen₁.2.2.2.2.2.1 i z (by rw [hG0₁.1]; exact (hMosSub i (hUs_sub_m hz)).1) hmod).1
        dsimp only [φ₁]; rw [hm, d4c_flat_to_phys_sky_hitBase _ z hsky]; rfl)
      (fun k => (hφ_props k).2.2)
      (fun q hq => ((hEvB_on q ⟨Metric.ball_subset_ball hrε_s_e hq.1, hq.2⟩).1 a).1)
      (fun q hq => ((hEvB_on q ⟨Metric.ball_subset_ball hrε_s_e hq.1, hq.2⟩).1 a).2)
      (hEv_j a)
    rw [Nat.add_sub_cancel] at hcomp
    exact ⟨fun u hu => (d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun k => (hφ_props k).1 u hu))
        (((hEvB_on (u.1, φ₁ u) ⟨Metric.ball_subset_ball hrε_s_e hu.1, (hHB_mem u hu).1⟩).1 a).1)).congr
        (Eventually.of_forall fun p => by dsimp only [launchRayStart]; rw [hφ1_eq]),
      fun u hu => (d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun k => (hφ_props k).2.1 u hu))
        (((hEvB_on (u.1, φ₂ u) ⟨Metric.ball_subset_ball hrε_s_e hu.1, (hHB_mem u hu).2⟩).1 a).2)).congr
        (Eventually.of_forall fun p => by dsimp only [launchRayStart]; rw [hφ2_eq]),
      fun l hl => (hId 5 k5NormalIdx Us hUsO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hcomp l hl) fun z _ => by
        congr 1; funext ε; dsimp only [launchRayStart]; rw [hφ1_eq, hφ2_eq]⟩

/-- Helper: joint overlap neighborhood germ `∀ᶠ u in 𝓝 (0, z₀), u.2 ∈ (norm_k u.1).2.1 i j`. -/
private theorem d4c_overlap_germ_one
    (hSkyAn : T_4_2_actual_material_sky_branch_on_small_box)
    (hSkyCen : T_4_2_central_sky_branch_value)
    (hHitBase : T_6_3_hit_base_analytic_at)
    (hRechart : T_6_3_rechart_hit_angle_analytic)
    (hPhysOv : T_6_3_physical_overlap_germ_from_sky_gluing)
    (hStoredOv : T_6_3_stored_overlap_germ_of_marked_seed)
    {N : ℕ} (P : GenerationPresentation) (hP : IsGenerationPresentation P)
    (Λ : ℂ) (D : GenerationDomains) (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
    (norm : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ)
    (hDom : HasCommonSkyBuffer D) (hLT : IsLaunchFiniteMetricTransport N P Λ D L A)
    (hCen : IsActualCentralStorage D (Y 0) (norm 0))
    (hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (hEv : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L A ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (generationPhysicalRay P Λ L A ε) (norm ε) ∧
      IsStoredRayGeometry D (Y ε) (norm ε) ∧
      IsActualCentralStorage D (Y ε) (norm ε))
    (hMetAn : ∀ a b : Index, AnalyticAt ℂ (fun u : ℂ × Point => L.metric u.1 u.2 a b) (0, 0))
    (i j : K5Chart) (z₀ : P9Pt) (hz₀ : CompactModelSkyOverlap i j z₀) :
    ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), u.2 ∈ (norm u.1).2.1 i j := by
  let w₀ : P9Pt := generationFlatToPhysical z₀
  let ci := P.physicalChart i; let cj := P.physicalChart j
  have hbuf := d4c_flat_to_phys_k5Transition_sky P hP i j z₀ hz₀
  have hbufA : physicalSkyOverlapBuffer A.chartRadius ci cj w₀ :=
    ⟨by rw [d4c_flat_to_phys_sky_hitBase _ z₀ hz₀.1.1, norm_zero]; exact div_pos (hLT.1.self_of_nhds).1.1 (by norm_num),
     hbuf.1.2.1, hbuf.1.2.2.1, hbuf.1.2.2.2.1, hbuf.1.2.2.2.2.1, hbuf.1.2.2.2.2.2.1, hbuf.1.2.2.2.2.2.2⟩
  have hpov := hPhysOv L.metric A.frame A.geodesic A.ambientRadius A.chartRadius A.velocityBound A.timeRadius
    P.physicalChart (fun ε => hitTransition (A.frame ε) (A.geodesic ε) A.timeRadius A.chartRadius P.physicalChart)
    (hLT.1.mono fun ε h => ⟨h.1, h.2.2⟩) i j w₀ hbufA
  obtain ⟨a_s, r_s, ha_s, hr_s, hsb_an⟩ := hSkyAn L.metric A.frame A.geodesic
    (hLT.1.mono fun _ h => h.1) hMetAn
  have hM0 : storedMoser (Y 0) i false z₀ = w₀ :=
    (hCen.2.2.2.2.2.1 i z₀ (by rw [(hEv.self_of_nhds).2.2.1.1]; exact d4c_compactSky_mem_chart hDom i hz₀.1)
      ⟨hz₀.1.1, lt_of_le_of_lt hz₀.1.2.1 hDom.2.1, lt_of_le_of_lt hz₀.1.2.2 hDom.2.1⟩).1
  have hMa0 : AnalyticAt ℂ (fun u : ℂ × P9Pt => storedMoser (Y u.1) i false u.2) (0, z₀) :=
    d4c_an_pi fun q => d4c_an_moser hAn i false q
      (d4c_core_sub_parent hDom (.moser i false q) (hDom.2.2.2.2.2.1 i q (d4c_compactSky_mem_chart hDom i hz₀.1)))
  have hMc : Tendsto (fun u : ℂ × P9Pt => (u.1, storedMoser (Y u.1) i false u.2)) (𝓝 ((0 : ℂ), z₀)) (𝓝 ((0 : ℂ), w₀)) := by
    rw [← hM0]; exact continuousAt_fst.prodMk hMa0.continuousAt
  let T : ℂ × P9Pt → P9Pt := fun u => (generationPhysicalRay P Λ L A u.1).2.2.1 i j (storedMoser (Y u.1) i false u.2)
  have hTeq : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      storedMoser (Y u.1) i false u.2 ∈ (generationPhysicalRay P Λ L A u.1).2.1 i j ∧
      T u = (skyBranch (A.frame u.1) (A.geodesic u.1) A.timeRadius A.chartRadius
        (hitBase ci (storedMoser (Y u.1) i false u.2)) cj (rechartHitDirection ci cj (storedMoser (Y u.1) i false u.2))).1 :=
    hMc.eventually hpov
  have hT0 : T (0, z₀) = generationFlatToPhysical (k5Transition i j z₀) := by
    rw [(hTeq.self_of_nhds).2, hM0, d4c_flat_to_phys_sky_hitBase _ z₀ hz₀.1.1,
      hSkyCen (L.metric 0) (A.frame 0) (A.geodesic 0) A.ambientRadius A.chartRadius A.velocityBound A.timeRadius
        (hLT.1.self_of_nhds).1 cj _ hbuf.1.2.2.2.2.2.1 hbuf.1.2.2.2.2.2.2, hbuf.2]
  have hTan0 : AnalyticAt ℂ T (0, z₀) := by
    have hmap_an : AnalyticAt ℂ (fun u : ℂ × P9Pt =>
        (u.1, (hitBase ci (storedMoser (Y u.1) i false u.2), rechartHitDirection ci cj (storedMoser (Y u.1) i false u.2)))) (0, z₀) :=
      analyticAt_fst.prod ((d4c_an_comp_of hMa0 (hHitBase ci _)).prod
        ((d4c_an_comp_of (d4c_an_comp_of hMa0 (d4c_an_proj 3 _)) (hRechart ci.1 cj.1 _ (by intro h; rw [hM0]; exact hbuf.1.2.2.2.1 h))).prod
         (d4c_an_comp_of (d4c_an_comp_of hMa0 (d4c_an_proj 4 _)) (hRechart ci.2 cj.2 _ (by intro h; rw [hM0]; exact hbuf.1.2.2.2.2.1 h)))))
    have hmem_s : ((0 : ℂ), (hitBase ci (storedMoser (Y 0) i false z₀), rechartHitDirection ci cj (storedMoser (Y 0) i false z₀))) ∈
        materialSkyDomain (ball (0 : ℂ) a_s) r_s := by
      rw [hM0, d4c_flat_to_phys_sky_hitBase _ z₀ hz₀.1.1]
      exact ⟨Metric.mem_ball_self ha_s, by simp [hr_s], hbuf.1.2.2.2.2.2.1, hbuf.1.2.2.2.2.2.2⟩
    exact (d4c_an_comp_of (d4c_an_comp_of hmap_an (hsb_an cj _ hmem_s)) analyticAt_fst).congr
      (hTeq.mono fun u hu => hu.2.symm)
  have hseed : ∀ᶠ ε in 𝓝 (0 : ℂ), z₀ ∈ (norm ε).2.1 i j :=
    hEv.mono fun ε h => (h.2.2.2.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom.2.1 hz₀)).1
  exact (hStoredOv Set.univ (0 : GenerationParam 0) (Set.mem_univ _) 0 le_rfl P D (fun _ => Y)
    (generationPhysicalRay P Λ L A) norm hDom hAn hCen (hEv.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    i j z₀ hz₀ hseed (hTeq.mono fun _ h => h.1) hT0 hTan0).mono fun _ h => h.1

private theorem d4c_step2_cauchy
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus) (hTrunc : T_6_jet_coeff_trunc_formula)
    (hSkyAn : T_4_2_actual_material_sky_branch_on_small_box)
    (hSkyCen : T_4_2_central_sky_branch_value)
    (hHitBase : T_6_3_hit_base_analytic_at)
    (hRechart : T_6_3_rechart_hit_angle_analytic)
    (hPhysOv : T_6_3_physical_overlap_germ_from_sky_gluing)
    (hStoredOv : T_6_3_stored_overlap_germ_of_marked_seed)
    (hAtMark : T_6_3_launch_label_at_mark_of_central_direction)
    (hSlope : T_6_3_to7_launch_cauchy_slope_finite)
    {N d_cauchy : ℕ} (P : GenerationPresentation) (hP : IsGenerationPresentation P)
    (Λ : ℂ) (D₁ D₂ : GenerationDomains) (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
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
      IsPrescribedAuxiliaryMetric D₁ (Y₁ ε) (L₁.metric ε) ∧
      IsStoredRayGeometry D₁ (Y₁ ε) (norm₁ ε) ∧
      IsLaunchFreshStoredOptics P D₁ (Y₁ ε) (norm₁ ε) (L₁.metric ε) ∧
      IsActualCentralStorage D₁ (Y₁ ε) (norm₁ ε) ∧
      IsPushedForwardSkies D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (norm₁ ε) ∧
      IsConjugateNormalizedOverlaps D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (norm₁ ε) ∧
      CentralDirectionStorage (Y₁ ε) ∧ CentralHitTimeStorage D₁ (Y₁ ε))
    (hEv₂ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
      IsLaunchChartNormalization P D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsPrescribedAuxiliaryMetric D₂ (Y₂ ε) (L₂.metric ε) ∧
      IsStoredRayGeometry D₂ (Y₂ ε) (norm₂ ε) ∧
      IsLaunchFreshStoredOptics P D₂ (Y₂ ε) (norm₂ ε) (L₂.metric ε) ∧
      IsActualCentralStorage D₂ (Y₂ ε) (norm₂ ε) ∧
      IsPushedForwardSkies D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsConjugateNormalizedOverlaps D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      CentralDirectionStorage (Y₂ ε) ∧ CentralHitTimeStorage D₂ (Y₂ ε))
    (hMetAn : ∀ a b : Index, AnalyticAt ℂ (fun u : ℂ × Point => L₁.metric u.1 u.2 a b) (0, 0) ∧
      AnalyticAt ℂ (fun u : ℂ × Point => L₂.metric u.1 u.2 a b) (0, 0))
    (hDenJet : SpatialJetEqAtMarkV2 N (d_cauchy + N + 1)
      (fun x => jetTrunc N (fun ε => Y₁ ε (.density false) x))
      (fun x => jetTrunc N (fun ε => Y₂ ε (.density false) x)))
    (hDen0 : ∀ᶠ x : Point in 𝓝 (0 : Point), Y₁ 0 (.density false) x = Y₂ 0 (.density false) x)
    {rε_s δ_s R_s : ℝ} (hrε_s : 0 < rε_s) (hδ_s : 0 < δ_s) (h1R_s : 1 < R_s)
    (hStart : ∀ (i : K5Chart),
      (∀ z ∈ k5Tube δ_s R_s, launchRayStart P (Y₁ 0) i z = launchRayStart P (Y₂ 0) i z) ∧
      (∀ z ∈ k5Tube δ_s R_s, z ∈ k5Sky → launchRayStart P (Y₁ 0) i z = 0) ∧
      ∀ (a : Index),
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₁ u.1) i u.2 a) (ball 0 rε_s ×ˢ k5Tube δ_s R_s) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₂ u.1) i u.2 a) (ball 0 rε_s ×ˢ k5Tube δ_s R_s) ∧
        D4cJetEq k5NormalIdx (k5Tube δ_s R_s) N (d_cauchy + N)
          (fun u => launchRayStart P (Y₁ u.1) i u.2 a) (fun u => launchRayStart P (Y₂ u.1) i u.2 a))
    {rε_f rPt_f R'_f : ℝ} (hrε_f : 0 < rε_f) (hrPt_f : 0 < rPt_f) (h1R'_f : 1 < R'_f)
    (hField : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_f) ∧ ‖w 4‖ < R'_f ∧ ‖w 5‖ < R'_f}
      ∀ (i : K5Chart) (a : Index),
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
          launchRayField (Y₁ u.1) (L₁.metric u.1) i ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a)
          (ball 0 rε_f ×ˢ U₆) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
          launchRayField (Y₂ u.1) (L₂.metric u.1) i ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a)
          (ball 0 rε_f ×ˢ U₆) ∧
        D4cJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N (d_cauchy + N)
          (fun u => launchRayField (Y₁ u.1) (L₁.metric u.1) i ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a)
          (fun u => launchRayField (Y₂ u.1) (L₂.metric u.1) i ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a)) :
    ∃ rε_c δ_c R_c : ℝ, 0 < rε_c ∧ 0 < δ_c ∧ 1 < R_c ∧
      (∀ i, ∀ z ∈ k5Tube δ_c R_c, Y₁ 0 (.cauchy i 0) z = Y₂ 0 (.cauchy i 0) z) ∧
      ∀ i (q : Fin 2),
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.cauchy i q) u.2) (ball 0 rε_c ×ˢ k5Tube δ_c R_c) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.cauchy i q) u.2) (ball 0 rε_c ×ˢ k5Tube δ_c R_c) ∧
        D4cJetEq k5NormalIdx (k5Tube δ_c R_c) N d_cauchy
          (fun u => Y₁ u.1 (.cauchy i q) u.2) (fun u => Y₂ u.1 (.cauchy i q) u.2) := by
  have hAt1 : ∀ i (q : K5Dir), ‖q‖ < D₁.directionRadius → generationLaunchLabel (Y₁ 0) i 0 q = (q 0, q 1) :=
    hAtMark P D₁ Y₁ (norm₁ 0) Λ (L₁.metric 0) (A₁.frame 0) (A₁.geodesic 0) (A₁.parallelTractor 0)
      A₁.ambientRadius A₁.chartRadius A₁.velocityBound A₁.timeRadius
      (hLT₁.1.self_of_nhds).1 (hLT₁.1.self_of_nhds).2.2 hDom₁ (hEv₁.self_of_nhds).2.1 hCen₁ (hEv₁.self_of_nhds).2.2.2.1
      hAn₁ (hEv₁.self_of_nhds).2.2.2.2.2.2.2.2.1
  have hAt2 : ∀ i (q : K5Dir), ‖q‖ < D₂.directionRadius → generationLaunchLabel (Y₂ 0) i 0 q = (q 0, q 1) :=
    hAtMark P D₂ Y₂ (norm₂ 0) Λ (L₂.metric 0) (A₂.frame 0) (A₂.geodesic 0) (A₂.parallelTractor 0)
      A₂.ambientRadius A₂.chartRadius A₂.velocityBound A₂.timeRadius
      (hLT₂.1.self_of_nhds).1 (hLT₂.1.self_of_nhds).2.2 hDom₂ (hEv₂.self_of_nhds).2.1 hCen₂ (hEv₂.self_of_nhds).2.2.2.1
      hAn₂ (hEv₂.self_of_nhds).2.2.2.2.2.2.2.2.1
  -- Density ball `r_d` and its partial derivatives `k5PD` to order `d_cauchy + N`
  have hDenAn4 : AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => Y₁ u.1 (.density false) (d4cPointEquiv u.2)) (0, 0) ∧
      AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => Y₂ u.1 (.density false) (d4cPointEquiv u.2)) (0, 0) :=
    ⟨d4c_an_pull_fin4 (d4c_an_density hAn₁ false
              (d4c_core_sub_parent hDom₁ (.density false) ((hDom₁.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₁.1)).2.1 false))),
     d4c_an_pull_fin4 (d4c_an_density hAn₂ false
              (d4c_core_sub_parent hDom₂ (.density false) ((hDom₂.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₂.1)).2.1 false)))⟩
  have hDen0_4 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
      Y₁ 0 (.density false) (d4cPointEquiv u.2) = Y₂ 0 (.density false) (d4cPointEquiv u.2) :=
    ((d4cPointEquiv.continuous.comp continuous_snd).continuousAt (x := ((0 : ℂ), (0 : Fin 4 → ℂ)))).tendsto.eventually (by dsimp only [Function.comp_apply]; rw [map_zero]; exact hDen0)
  obtain ⟨r_d0, hr_d0, hDenB⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hDenAn4.1.eventually_analyticAt.and hDenAn4.2.eventually_analyticAt).and hDen0_4)
  let r_d : ℝ := min r_d0 (min rPt_f (min (D₁.pointRadius / 2) (D₂.pointRadius / 2)))
  have hr_d : 0 < r_d := lt_min hr_d0 (lt_min hrPt_f (lt_min (half_pos hDom₁.1) (half_pos hDom₂.1)))
  have hDen_on : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => Y₁ u.1 (.density false) (d4cPointEquiv u.2)) (ball 0 r_d ×ˢ ball 0 r_d) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => Y₂ u.1 (.density false) (d4cPointEquiv u.2)) (ball 0 r_d ×ˢ ball 0 r_d) :=
    ⟨fun u hu => (hDenB u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_left _ _), lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (min_le_left _ _)⟩)).1.1,
     fun u hu => (hDenB u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_left _ _), lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (min_le_left _ _)⟩)).1.2⟩
  have hDen0_on : ∀ x : MPt, ‖x‖ < r_d → Y₁ 0 (.density false) x = Y₂ 0 (.density false) x := fun x hx => by
    have h := (hDenB (0, d4cPointEquiv.symm x) (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_zero_right, d4cPointEquiv.symm.norm_map, max_lt_iff]
      exact ⟨hr_d0, lt_of_lt_of_le hx (min_le_left _ _)⟩)).2
    simpa using h
  have hDen_j : D4cJetEq Finset.univ (ball (0 : Fin 4 → ℂ) r_d) N (d_cauchy + N + 1)
      (fun u => Y₁ u.1 (.density false) (d4cPointEquiv u.2)) (fun u => Y₂ u.1 (.density false) (d4cPointEquiv u.2)) :=
    d4c_ideal_of_spatial_fin4 hCalc hTrunc hr_d hr_d
      (f₁ := fun u => Y₁ u.1 (.density false) u.2) (f₂ := fun u => Y₂ u.1 (.density false) u.2) hDen_on.1 hDen_on.2 hDenJet
  have hDen_pd : ∀ a : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => fderiv ℂ (fun y : MPt => Y₁ u.1 (.density false) y) (d4cPointEquiv u.2) (Pi.single a 1)) (ball 0 r_d ×ˢ ball 0 r_d) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => fderiv ℂ (fun y : MPt => Y₂ u.1 (.density false) y) (d4cPointEquiv u.2) (Pi.single a 1)) (ball 0 r_d ×ˢ ball 0 r_d) ∧
      D4cJetEq Finset.univ (ball (0 : Fin 4 → ℂ) r_d) N (d_cauchy + N)
        (fun u => fderiv ℂ (fun y : MPt => Y₁ u.1 (.density false) y) (d4cPointEquiv u.2) (Pi.single a 1))
        (fun u => fderiv ℂ (fun y : MPt => Y₂ u.1 (.density false) y) (d4cPointEquiv u.2) (Pi.single a 1)) := fun a => by
    have hpd := (hEng.2.1 4 Finset.univ (ball 0 r_d) r_d N (d_cauchy + N + 1)
      _ _ isOpen_ball hr_d hDen_on.1 hDen_on.2 hDen_j).2 (by omega) (finProdFinEquiv a)
    rw [Nat.add_sub_cancel] at hpd
    have hrew : ∀ (Y : StoredRayTuple ℂ) (y : Fin 4 → ℂ),
        AnalyticAt ℂ (fun w : Fin 4 → ℂ => Y (.density false) (d4cPointEquiv w)) y →
        fderiv ℂ (fun x : MPt => Y (.density false) x) (d4cPointEquiv y) (Pi.single a 1) =
        k5PD (finProdFinEquiv a) (fun w : Fin 4 → ℂ => Y (.density false) (d4cPointEquiv w)) y := fun Y y han => by
      have hd : DifferentiableAt ℂ (fun x : MPt => Y (.density false) x) (d4cPointEquiv y) := by
        have h1 : DifferentiableAt ℂ (fun w : Fin 4 → ℂ => Y (.density false) (d4cPointEquiv w))
            (d4cPointEquiv.symm (d4cPointEquiv y)) := by
          rw [d4cPointEquiv.symm_apply_apply]; exact han.differentiableAt
        exact (h1.comp (d4cPointEquiv y) d4cPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt).congr_of_eventuallyEq
          (Eventually.of_forall fun x => by simp)
      have hfd : fderiv ℂ (fun w : Fin 4 → ℂ => Y (.density false) (d4cPointEquiv w)) y =
          (fderiv ℂ (fun x : MPt => Y (.density false) x) (d4cPointEquiv y)).comp
            d4cPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap :=
        (hd.hasFDerivAt.comp y d4cPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
      have hs : d4cPointEquiv (Pi.single (finProdFinEquiv a) (1 : ℂ)) = Pi.single a (1 : ℂ) := by
        ext idx; rw [d4c_pointEquiv_apply]
        by_cases h : idx = a
        · subst h; simp
        · have hne : finProdFinEquiv idx ≠ finProdFinEquiv a := fun he => h (finProdFinEquiv.injective he)
          rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne h]
      unfold k5PD; rw [hfd]; simp only [ContinuousLinearMap.comp_apply]
      change fderiv ℂ (fun x : MPt => Y (.density false) x) (d4cPointEquiv y) (Pi.single a 1) =
        fderiv ℂ (fun x : MPt => Y (.density false) x) (d4cPointEquiv y) (d4cPointEquiv (Pi.single (finProdFinEquiv a) 1))
      rw [hs]
    refine ⟨fun u hu => (d4c_an_k5PD_joint hDen_on.1 (finProdFinEquiv a) u hu).congr
        (Filter.Eventually.mono ((isOpen_ball.prod isOpen_ball).mem_nhds hu) fun q hq => (hrew (Y₁ q.1) q.2 (d4c_an_slice_snd (hDen_on.1 q hq))).symm),
      fun u hu => (d4c_an_k5PD_joint hDen_on.2 (finProdFinEquiv a) u hu).congr
        (Filter.Eventually.mono ((isOpen_ball.prod isOpen_ball).mem_nhds hu) fun q hq => (hrew (Y₂ q.1) q.2 (d4c_an_slice_snd (hDen_on.2 q hq))).symm),
      fun l hl => (hId 4 Finset.univ (ball 0 r_d) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (hpd l hl) fun y hy =>
        d4c_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hr_d)) fun ε hε => by
          dsimp only; rw [hrew (Y₁ ε) y (d4c_an_slice_snd (hDen_on.1 (ε, y) ⟨hε, hy⟩)),
            hrew (Y₂ ε) y (d4c_an_slice_snd (hDen_on.2 (ε, y) ⟨hε, hy⟩))]) l⟩
  -- For each `z₀ ∈ CompactModelSky`, find local ball where `.cauchy i 0` and `.cauchy i 1` match the formulas!
  have hloc : ∀ z₀, CompactModelSky z₀ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ rε_z : ℝ, 0 < rε_z ∧
      rε_z ≤ min rε_s (min rε_f r_d) ∧ ball z₀ ρ ⊆ k5Tube δ_s R_s ∧
      ∀ i : K5Chart,
        (∀ u ∈ ball (0 : ℂ) rε_z ×ˢ ball z₀ ρ,
          (∀ q : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.cauchy i q) v.2) u ∧
            AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.cauchy i q) v.2) u) ∧
          ‖launchRayStart P (Y₁ u.1) i u.2‖ < r_d ∧ ‖launchRayStart P (Y₂ u.1) i u.2‖ < r_d ∧
          ‖u.2 2‖ < R'_f ∧ ‖u.2 4‖ < R'_f ∧
          Y₁ u.1 (.cauchy i 0) u.2 = Y₁ u.1 (.density false) (launchRayStart P (Y₁ u.1) i u.2) ∧
          Y₂ u.1 (.cauchy i 0) u.2 = Y₂ u.1 (.density false) (launchRayStart P (Y₂ u.1) i u.2) ∧
          Y₁ u.1 (.cauchy i 1) u.2 = ∑ a : Index,
            fderiv ℂ (fun y : MPt => Y₁ u.1 (.density false) y) (launchRayStart P (Y₁ u.1) i u.2) (Pi.single a 1) *
              launchRayField (Y₁ u.1) (L₁.metric u.1) i (launchRayAngle u.2) (launchRayStart P (Y₁ u.1) i u.2) a ∧
          Y₂ u.1 (.cauchy i 1) u.2 = ∑ a : Index,
            fderiv ℂ (fun y : MPt => Y₂ u.1 (.density false) y) (launchRayStart P (Y₂ u.1) i u.2) (Pi.single a 1) *
              launchRayField (Y₂ u.1) (L₂.metric u.1) i (launchRayAngle u.2) (launchRayStart P (Y₂ u.1) i u.2) a) := by
    intro z₀ hz₀
    have hz₀_s : z₀ ∈ k5Tube δ_s R_s := ⟨by rw [hz₀.1.1, norm_zero]; exact hδ_s, by rw [hz₀.1.2.1, norm_zero]; exact hδ_s,
      by rw [hz₀.1.2.2, norm_zero]; exact hδ_s, lt_of_le_of_lt hz₀.2.1 h1R_s, lt_of_le_of_lt hz₀.2.2 h1R_s⟩
    have hPer : ∀ i : K5Chart, ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
        (∀ q : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.cauchy i q) v.2) u ∧
          AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.cauchy i q) v.2) u) ∧
        ‖launchRayStart P (Y₁ u.1) i u.2‖ < r_d ∧ ‖launchRayStart P (Y₂ u.1) i u.2‖ < r_d ∧
        ‖u.2 2‖ < R'_f ∧ ‖u.2 4‖ < R'_f ∧
        Y₁ u.1 (.cauchy i 0) u.2 = Y₁ u.1 (.density false) (launchRayStart P (Y₁ u.1) i u.2) ∧
        Y₂ u.1 (.cauchy i 0) u.2 = Y₂ u.1 (.density false) (launchRayStart P (Y₂ u.1) i u.2) ∧
        Y₁ u.1 (.cauchy i 1) u.2 = ∑ a : Index,
          fderiv ℂ (fun y : MPt => Y₁ u.1 (.density false) y) (launchRayStart P (Y₁ u.1) i u.2) (Pi.single a 1) *
            launchRayField (Y₁ u.1) (L₁.metric u.1) i (launchRayAngle u.2) (launchRayStart P (Y₁ u.1) i u.2) a ∧
        Y₂ u.1 (.cauchy i 1) u.2 = ∑ a : Index,
          fderiv ℂ (fun y : MPt => Y₂ u.1 (.density false) y) (launchRayStart P (Y₂ u.1) i u.2) (Pi.single a 1) *
            launchRayField (Y₂ u.1) (L₂.metric u.1) i (launchRayAngle u.2) (launchRayStart P (Y₂ u.1) i u.2) a := fun i => by
      have hc_an : ∀ q : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.cauchy i q) v.2) (0, z₀) ∧
          AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.cauchy i q) v.2) (0, z₀) := fun q =>
        ⟨d4c_an_cauchy hAn₁ i q (d4c_core_sub_parent hDom₁ (.cauchy i q) ((hEv₁.self_of_nhds).2.2.2.1.2.2.2.2.2.1 i q (by rw [(hEv₁.self_of_nhds).2.2.2.1.1]; exact d4c_compactSky_mem_chart hDom₁ i hz₀))),
         d4c_an_cauchy hAn₂ i q (d4c_core_sub_parent hDom₂ (.cauchy i q) ((hEv₂.self_of_nhds).2.2.2.1.2.2.2.2.2.1 i q (by rw [(hEv₂.self_of_nhds).2.2.2.1.1]; exact d4c_compactSky_mem_chart hDom₂ i hz₀)))⟩
      have hst10 : launchRayStart P (Y₁ 0) i z₀ = 0 := (hStart i).2.1 z₀ hz₀_s hz₀.1
      have hst20 : launchRayStart P (Y₂ 0) i z₀ = 0 := ((hStart i).1 z₀ hz₀_s).symm.trans hst10
      have hst_an1 : AnalyticAt ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₁ u.1) i u.2) (0, z₀) :=
        d4c_an_pi fun a => ((hStart i).2.2 a).1 (0, z₀) ⟨Metric.mem_ball_self hrε_s, hz₀_s⟩
      have hst_an2 : AnalyticAt ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₂ u.1) i u.2) (0, z₀) :=
        d4c_an_pi fun a => ((hStart i).2.2 a).2.1 (0, z₀) ⟨Metric.mem_ball_self hrε_s, hz₀_s⟩
      have hst1_lt : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ‖launchRayStart P (Y₁ u.1) i u.2‖ < r_d :=
        (continuous_norm.continuousAt.comp hst_an1.continuousAt).eventually
          (isOpen_lt continuous_id continuous_const |>.mem_nhds (by dsimp; rw [hst10, norm_zero]; exact hr_d))
      have hst2_lt : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ‖launchRayStart P (Y₂ u.1) i u.2‖ < r_d :=
        (continuous_norm.continuousAt.comp hst_an2.continuousAt).eventually
          (isOpen_lt continuous_id continuous_const |>.mem_nhds (by dsimp; rw [hst20, norm_zero]; exact hr_d))
      have h2_lt : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ‖u.2 2‖ < R'_f :=
        ((continuous_norm.comp ((continuous_apply (2 : Fin 5) : Continuous fun z : P9Pt => z 2).comp continuous_snd)).continuousAt (x := ((0 : ℂ), z₀))).eventually
          (isOpen_lt continuous_id continuous_const |>.mem_nhds (lt_of_le_of_lt hz₀.2.1 h1R'_f))
      have h4_lt : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ‖u.2 4‖ < R'_f :=
        ((continuous_norm.comp ((continuous_apply (4 : Fin 5) : Continuous fun z : P9Pt => z 4).comp continuous_snd)).continuousAt (x := ((0 : ℂ), z₀))).eventually
          (isOpen_lt continuous_id continuous_const |>.mem_nhds (lt_of_le_of_lt hz₀.2.2 h1R'_f))
      have hov1 := d4c_overlap_germ_one hSkyAn hSkyCen hHitBase hRechart hPhysOv hStoredOv P hP Λ D₁ L₁ A₁ norm₁ Y₁
        hDom₁ hLT₁ hCen₁ hAn₁ (hEv₁.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩) (fun a b => (hMetAn a b).1)
        i i z₀ (d4c_compactSky_self_overlap i hz₀)
      have hov2 := d4c_overlap_germ_one hSkyAn hSkyCen hHitBase hRechart hPhysOv hStoredOv P hP Λ D₂ L₂ A₂ norm₂ Y₂
        hDom₂ hLT₂ hCen₂ hAn₂ (hEv₂.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩) (fun a b => (hMetAn a b).2)
        i i z₀ (d4c_compactSky_self_overlap i hz₀)
      have hsl1 := hSlope hLT₁ hDom₁ hCen₁ (hEv₁.self_of_nhds).2.2.2.1 hAn₁ hEv₁ i (hAt1 i) hz₀
      have hsl2 := hSlope hLT₂ hDom₂ hCen₂ (hEv₂.self_of_nhds).2.2.2.1 hAn₂ hEv₂ i (hAt2 i) hz₀
      have hst_pt1 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), storedPoint (Y₁ u.1) i i u.2 = u.2 :=
        (continuous_fst.continuousAt.eventually hEv₁).and hov1 |>.mono fun u ⟨he, ho⟩ => by
          have hrel := he.2.2.2.1.2.2.2.2.2.2.2.2.2 i i u.2 ho
          have hself := (he.2.2.2.1.2.2.2.2.2.2.2.1.2.2.1 i).2 u.2 ((he.2.2.2.1.2.2.2.2.2.2.2.1.2.1 i i).2 ho)
          exact hrel.1.symm.trans hself
      have hst_pt2 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), storedPoint (Y₂ u.1) i i u.2 = u.2 :=
        (continuous_fst.continuousAt.eventually hEv₂).and hov2 |>.mono fun u ⟨he, ho⟩ => by
          have hrel := he.2.2.2.1.2.2.2.2.2.2.2.2.2 i i u.2 ho
          have hself := (he.2.2.2.1.2.2.2.2.2.2.2.1.2.2.1 i).2 u.2 ((he.2.2.2.1.2.2.2.2.2.2.2.1.2.1 i i).2 ho)
          exact hrel.1.symm.trans hself
      have hc0_1 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), Y₁ u.1 (.cauchy i 0) u.2 = Y₁ u.1 (.density false) (launchRayStart P (Y₁ u.1) i u.2) := by
        filter_upwards [continuous_fst.continuousAt.eventually hEv₁, hov1, hst1_lt, hst_pt1] with u he ho hlt hpt
        obtain ⟨_, _, x, _, _, _, V, _, F, _, si, _, -, -, -, hFund, hx0, -, -, -, -, -, hsi1, hsi2, -, -, -, hconf⟩ :=
          he.2.2.2.2.1 i i u.2 ho
        have hlt2 : ‖launchRayStart P (Y₁ u.1) i u.2‖ < D₁.pointRadius / 2 :=
          lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
        have hφ_id : (norm₁ u.1).2.2.1 i i u.2 = u.2 := (he.2.2.2.1.2.2.2.2.2.2.2.2.2 i i u.2 ho).1.trans hpt
        have hball := (hconf hlt2 (by rw [hφ_id]; exact hlt2)).2 0 hFund.2.1
        have hx0_eq : x 0 = launchRayStart P (Y₁ u.1) i u.2 := by
          unfold launchRayStart; rw [← hx0]; exact ((he.2.1.2.2 (x 0) hball).1).symm
        have h0 : Y₁ u.1 (.cauchy i 0) u.2 = Y₁ u.1 (.density false) (x 0) := congrFun (hsi2.symm.trans hsi1) 0
        rwa [hx0_eq] at h0
      have hc0_2 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), Y₂ u.1 (.cauchy i 0) u.2 = Y₂ u.1 (.density false) (launchRayStart P (Y₂ u.1) i u.2) := by
        filter_upwards [continuous_fst.continuousAt.eventually hEv₂, hov2, hst2_lt, hst_pt2] with u he ho hlt hpt
        obtain ⟨_, _, x, _, _, _, V, _, F, _, si, _, -, -, -, hFund, hx0, -, -, -, -, -, hsi1, hsi2, -, -, -, hconf⟩ :=
          he.2.2.2.2.1 i i u.2 ho
        have hlt2 : ‖launchRayStart P (Y₂ u.1) i u.2‖ < D₂.pointRadius / 2 :=
          lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
        have hφ_id : (norm₂ u.1).2.2.1 i i u.2 = u.2 := (he.2.2.2.1.2.2.2.2.2.2.2.2.2 i i u.2 ho).1.trans hpt
        have hball := (hconf hlt2 (by rw [hφ_id]; exact hlt2)).2 0 hFund.2.1
        have hx0_eq : x 0 = launchRayStart P (Y₂ u.1) i u.2 := by
          unfold launchRayStart; rw [← hx0]; exact ((he.2.1.2.2 (x 0) hball).1).symm
        have h0 : Y₂ u.1 (.cauchy i 0) u.2 = Y₂ u.1 (.density false) (x 0) := congrFun (hsi2.symm.trans hsi1) 0
        rwa [hx0_eq] at h0
      have hlin_expand : ∀ (L : MPt →L[ℂ] ℂ) (v : MPt), L v = ∑ a : Index, L (Pi.single a 1) * v a := fun L v => by
        have hv : v = ∑ a : Index, v a • (Pi.single a (1 : ℂ) : MPt) := by
          ext b; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        rw [map_sum]; refine Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]
      have hc1_1 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), Y₁ u.1 (.cauchy i 1) u.2 = ∑ a : Index,
          fderiv ℂ (fun y : MPt => Y₁ u.1 (.density false) y) (launchRayStart P (Y₁ u.1) i u.2) (Pi.single a 1) *
            launchRayField (Y₁ u.1) (L₁.metric u.1) i (launchRayAngle u.2) (launchRayStart P (Y₁ u.1) i u.2) a :=
        hsl1.mono fun u hu => hu.trans (hlin_expand _ _)
      have hc1_2 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), Y₂ u.1 (.cauchy i 1) u.2 = ∑ a : Index,
          fderiv ℂ (fun y : MPt => Y₂ u.1 (.density false) y) (launchRayStart P (Y₂ u.1) i u.2) (Pi.single a 1) *
            launchRayField (Y₂ u.1) (L₂.metric u.1) i (launchRayAngle u.2) (launchRayStart P (Y₂ u.1) i u.2) a :=
        hsl2.mono fun u hu => hu.trans (hlin_expand _ _)
      have han_ev := Filter.eventually_all.mpr fun q : Fin 2 => (hc_an q).1.eventually_analyticAt.and (hc_an q).2.eventually_analyticAt
      filter_upwards [han_ev, hst1_lt, hst2_lt, h2_lt, h4_lt, hc0_1, hc0_2, hc1_1, hc1_2] with u h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have hall := (Filter.eventually_all.mpr hPer).and
      (continuous_snd.continuousAt.preimage_mem_nhds ((d4c_isOpen_k5Tube δ_s R_s).mem_nhds hz₀_s))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
    let r' := min r (min rε_s (min rε_f r_d))
    have hr' : 0 < r' := lt_min hr (lt_min hrε_s (lt_min hrε_f hr_d))
    refine ⟨r', hr', r', hr', min_le_right _ _, fun z hz => (hball (0, z) (by rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff]; exact ⟨hr, lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)⟩)).2,
      fun i u hu => (hball u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_left _ _), lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (min_le_left _ _)⟩)).1 i⟩
  -- Cover `CompactModelSky` with finitely many balls to get a uniform tube `k5Tube δ_c R_c` & `rε_c`!
  let K : Set P9Pt := {z | CompactModelSky z}
  have hK_cpt : IsCompact K := by
    let e : (ℂ × ℂ) → P9Pt := fun p => ![0, 0, p.1, 0, p.2]
    have hcont : Continuous e := continuous_pi fun q => by fin_cases q <;> [exact continuous_const; exact continuous_const; exact continuous_fst; exact continuous_const; exact continuous_snd]
    have himg : K = e '' (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) := by
      ext z; constructor
      · rintro ⟨⟨h0, h1, h3⟩, h2, h4⟩; exact ⟨(z 2, z 4), ⟨by simpa using h2, by simpa using h4⟩, by ext q; fin_cases q <;> simp [e, h0, h1, h3]⟩
      · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨rfl, rfl, rfl⟩, by simpa [e] using h1, by simpa [e] using h2⟩
    rw [himg]; exact ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).image hcont
  choose ρ hρ_pos rε_z hrε_z hrε_le hsub_z hprop_z using hloc
  have hcov : K ⊆ ⋃ z : {z // z ∈ K}, ball z.1 (ρ z.1 z.2 / 2) := fun z hz =>
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hρ_pos z hz))⟩
  obtain ⟨s, hs⟩ := hK_cpt.elim_finite_subcover (fun z : {z // z ∈ K} => ball z.1 (ρ z.1 z.2 / 2)) (fun _ => isOpen_ball) hcov
  have hne : s.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0K : (0 : P9Pt) ∈ K := ⟨⟨rfl, rfl, rfl⟩, by simp, by simp⟩
    have := hs h0K; rw [hemp] at this; simp at this
  let rε_c : ℝ := s.inf' hne (fun z => rε_z z.1 z.2)
  have hrε_c : 0 < rε_c := (Finset.lt_inf'_iff hne).mpr fun z _ => hrε_z z.1 z.2
  have hrε_c_le : rε_c ≤ min rε_s (min rε_f r_d) := by
    obtain ⟨z, hz⟩ := hne; exact le_trans (Finset.inf'_le _ hz) (hrε_le z.1 z.2)
  let ε : ℝ := s.inf' hne (fun z => ρ z.1 z.2 / 2)
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hne).mpr fun z _ => half_pos (hρ_pos z.1 z.2)
  let δ_c : ℝ := min ε δ_s
  let R_c : ℝ := min (1 + ε) (min R_s R'_f)
  have hδ_c : 0 < δ_c := lt_min hε_pos hδ_s
  have h1R_c : 1 < R_c := lt_min (by linarith) (lt_min h1R_s h1R'_f)
  let Uc : Set P9Pt := k5Tube δ_c R_c
  have hUcO : IsOpen Uc := d4c_isOpen_k5Tube δ_c R_c
  have hUc_sub_s : Uc ⊆ k5Tube δ_s R_s := fun w hw =>
    ⟨lt_of_lt_of_le hw.1 (min_le_right _ _), lt_of_lt_of_le hw.2.1 (min_le_right _ _),
     lt_of_lt_of_le hw.2.2.1 (min_le_right _ _),
     lt_of_lt_of_le hw.2.2.2.1 (le_trans (min_le_right _ _) (min_le_left _ _)),
     lt_of_lt_of_le hw.2.2.2.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  have hUc_prop : ∀ i, ∀ u ∈ ball (0 : ℂ) rε_c ×ˢ Uc,
      (∀ q : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.cauchy i q) v.2) u ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.cauchy i q) v.2) u) ∧
      ‖launchRayStart P (Y₁ u.1) i u.2‖ < r_d ∧ ‖launchRayStart P (Y₂ u.1) i u.2‖ < r_d ∧
      ‖u.2 2‖ < R'_f ∧ ‖u.2 4‖ < R'_f ∧
      Y₁ u.1 (.cauchy i 0) u.2 = Y₁ u.1 (.density false) (launchRayStart P (Y₁ u.1) i u.2) ∧
      Y₂ u.1 (.cauchy i 0) u.2 = Y₂ u.1 (.density false) (launchRayStart P (Y₂ u.1) i u.2) ∧
      Y₁ u.1 (.cauchy i 1) u.2 = ∑ a : Index,
        fderiv ℂ (fun y : MPt => Y₁ u.1 (.density false) y) (launchRayStart P (Y₁ u.1) i u.2) (Pi.single a 1) *
          launchRayField (Y₁ u.1) (L₁.metric u.1) i (launchRayAngle u.2) (launchRayStart P (Y₁ u.1) i u.2) a ∧
      Y₂ u.1 (.cauchy i 1) u.2 = ∑ a : Index,
        fderiv ℂ (fun y : MPt => Y₂ u.1 (.density false) y) (launchRayStart P (Y₂ u.1) i u.2) (Pi.single a 1) *
          launchRayField (Y₂ u.1) (L₂.metric u.1) i (launchRayAngle u.2) (launchRayStart P (Y₂ u.1) i u.2) a := by
    intro i u hu
    let pr : ℂ → ℂ := fun c => if ‖c‖ ≤ 1 then c else (1 / ‖c‖ : ℝ) • c
    have hpr_le : ∀ c : ℂ, ‖pr c‖ ≤ 1 := fun c => by
      dsimp only [pr]; split_ifs with hc; · exact hc
      · have hpos : (0 : ℝ) < ‖c‖ := lt_trans zero_lt_one (not_le.mp hc)
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp; rfl
    have hpr_dist : ∀ c : ℂ, ‖c‖ < 1 + ε → ‖c - pr c‖ < ε := fun c hc => by
      dsimp only [pr]; split_ifs with hle; · rw [sub_self, norm_zero]; exact hε_pos
      · have h1 : (1 : ℝ) < ‖c‖ := not_le.mp hle
        have hpos : (0 : ℝ) < ‖c‖ := lt_trans zero_lt_one h1
        have hrew : c - (1 / ‖c‖ : ℝ) • c = ((1 : ℝ) - 1 / ‖c‖) • c := by rw [sub_smul, one_smul]
        rw [hrew, norm_smul, Real.norm_of_nonneg (by rw [sub_nonneg]; exact div_le_one_of_le₀ h1.le hpos.le)]
        have hmul : (1 - 1 / ‖c‖) * ‖c‖ = ‖c‖ - 1 := by field_simp
        rw [hmul]; linarith
    let z' : P9Pt := ![0, 0, pr (u.2 2), 0, pr (u.2 4)]
    have hz'K : z' ∈ K := ⟨⟨rfl, rfl, rfl⟩, hpr_le (u.2 2), hpr_le (u.2 4)⟩
    obtain ⟨z, hz_s, hzb⟩ := Set.mem_iUnion₂.mp (hs hz'K)
    have hε_le : ε ≤ ρ z.1 z.2 / 2 := Finset.inf'_le _ hz_s
    have hdist : dist u.2 z' < ε := by
      rw [dist_eq_norm, pi_norm_lt_iff hε_pos]; intro q; fin_cases q
      · simpa [z'] using lt_of_lt_of_le hu.2.1 (min_le_left _ _)
      · simpa [z'] using lt_of_lt_of_le hu.2.2.1 (min_le_left _ _)
      · simpa [z'] using hpr_dist (u.2 2) (lt_of_lt_of_le hu.2.2.2.2.1 (min_le_left _ _))
      · simpa [z'] using lt_of_lt_of_le hu.2.2.2.1 (min_le_left _ _)
      · simpa [z'] using hpr_dist (u.2 4) (lt_of_lt_of_le hu.2.2.2.2.2 (min_le_left _ _))
    have hwb : u.2 ∈ ball z.1 (ρ z.1 z.2) := by
      rw [Metric.mem_ball]; calc dist u.2 z.1 ≤ dist u.2 z' + dist z' z.1 := dist_triangle _ _ _
        _ < ε + ρ z.1 z.2 / 2 := add_lt_add hdist (Metric.mem_ball.mp hzb)
        _ ≤ ρ z.1 z.2 / 2 + ρ z.1 z.2 / 2 := by linarith
        _ = ρ z.1 z.2 := add_halves _
    exact hprop_z z.1 z.2 i u ⟨Metric.ball_subset_ball (Finset.inf'_le _ hz_s) hu.1, hwb⟩
  -- Propagate `.cauchy i 0` and `.cauchy i 1` on `Uc` via Engine Clauses 1 & 3b!
  let U₆f : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_f) ∧ ‖w 4‖ < R'_f ∧ ‖w 5‖ < R'_f}
  have hU₆fO : IsOpen U₆f := d4c_isOpen_U6 rPt_f R'_f
  refine ⟨rε_c, δ_c, R_c, hrε_c, hδ_c, h1R_c, fun i z hz => ?_, fun i q => ?_⟩
  · have hp := hUc_prop i (0, z) ⟨Metric.mem_ball_self hrε_c, hz⟩
    rw [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, (hStart i).1 z (hUc_sub_s hz)]
    exact hDen0_on _ hp.2.2.1
  let st₁ : ℂ × P9Pt → (Fin 4 → ℂ) := fun u k => launchRayStart P (Y₁ u.1) i u.2 (finProdFinEquiv.symm k)
  let st₂ : ℂ × P9Pt → (Fin 4 → ℂ) := fun u k => launchRayStart P (Y₂ u.1) i u.2 (finProdFinEquiv.symm k)
  have hst1_eq : ∀ u, d4cPointEquiv (st₁ u) = launchRayStart P (Y₁ u.1) i u.2 := fun u => by
    ext idx; rw [d4c_pointEquiv_apply]; dsimp only [st₁]; rw [Equiv.symm_apply_apply]
  have hst2_eq : ∀ u, d4cPointEquiv (st₂ u) = launchRayStart P (Y₂ u.1) i u.2 := fun u => by
    ext idx; rw [d4c_pointEquiv_apply]; dsimp only [st₂]; rw [Equiv.symm_apply_apply]
  have hst_mem : ∀ u ∈ ball (0 : ℂ) rε_c ×ˢ Uc, st₁ u ∈ ball (0 : Fin 4 → ℂ) r_d ∧ st₂ u ∈ ball (0 : Fin 4 → ℂ) r_d := fun u hu =>
    ⟨by rw [Metric.mem_ball, dist_zero_right, ← d4cPointEquiv.norm_map, hst1_eq]; exact (hUc_prop i u hu).2.1,
     by rw [Metric.mem_ball, dist_zero_right, ← d4cPointEquiv.norm_map, hst2_eq]; exact (hUc_prop i u hu).2.2.1⟩
  have hst_an1 : ∀ k : Fin 4, AnalyticOnNhd ℂ (fun u => st₁ u k) (ball 0 rε_c ×ˢ Uc) := fun k u hu =>
    ((hStart i).2.2 _).1 u ⟨Metric.ball_subset_ball (le_trans hrε_c_le (min_le_left _ _)) hu.1, hUc_sub_s hu.2⟩
  have hst_an2 : ∀ k : Fin 4, AnalyticOnNhd ℂ (fun u => st₂ u k) (ball 0 rε_c ×ˢ Uc) := fun k u hu =>
    ((hStart i).2.2 _).2.1 u ⟨Metric.ball_subset_ball (le_trans hrε_c_le (min_le_left _ _)) hu.1, hUc_sub_s hu.2⟩
  have hst_jet : ∀ k : Fin 4, D4cJetEq k5NormalIdx Uc N (d_cauchy + N) (fun u => st₁ u k) (fun u => st₂ u k) := fun k =>
    d4c_jet_restrict hId (d4c_isOpen_k5Tube δ_s R_s) hUcO hUc_sub_s ((hStart i).2.2 _).2.2
  have hst0_eq : ∀ z ∈ Uc, st₁ (0, z) = st₂ (0, z) := fun z hz => by
    ext k; dsimp only [st₁, st₂]; rw [(hStart i).1 z (hUc_sub_s hz)]
  have hst0_sky : ∀ z ∈ Uc, (∀ s ∈ k5NormalIdx, z s = 0) → ∀ k ∈ (Finset.univ : Finset (Fin 4)), st₁ (0, z) k = 0 := fun z hz hz0 k _ => by
    have hsky : z ∈ k5Sky := ⟨hz0 0 (by decide), hz0 1 (by decide), hz0 3 (by decide)⟩
    dsimp only [st₁]; rw [(hStart i).2.1 z (hUc_sub_s hz) hsky]; rfl
  refine ⟨fun u hu => ((hUc_prop i u hu).1 q).1, fun u hu => ((hUc_prop i u hu).1 q).2, ?_⟩
  fin_cases q
  · -- `.cauchy i 0`
    have hc0 := hEng.2.2.1.2 5 4 k5NormalIdx Finset.univ Uc (ball 0 r_d) rε_c N (d_cauchy + N) st₁ st₂
      (fun p => Y₁ p.1 (.density false) (d4cPointEquiv p.2))
      (fun p => Y₂ p.1 (.density false) (d4cPointEquiv p.2))
      hUcO isOpen_ball hrε_c (Nat.le_add_left N _) hst_an1 hst_an2 hst_mem hst0_eq hst0_sky hst_jet
      (hDen_on.1.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans hrε_c_le (le_trans (min_le_right _ _) (min_le_right _ _)))) Subset.rfl))
      (hDen_on.2.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans hrε_c_le (le_trans (min_le_right _ _) (min_le_right _ _)))) Subset.rfl))
      (d4c_jet_mono hCalc isOpen_ball (by omega) hDen_j)
    rw [Nat.add_sub_cancel] at hc0
    intro l hl
    refine (hId 5 k5NormalIdx Uc hUcO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hc0 l hl) fun z hz =>
      d4c_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_c)) fun ε hε => by
        have hp := hUc_prop i (ε, z) ⟨hε, hz⟩
        dsimp only; rw [hst1_eq, hst2_eq, ← hp.2.2.2.2.2.1, ← hp.2.2.2.2.2.2.1]; rfl) l
  · -- `.cauchy i 1`
    let φ₁ : ℂ × P9Pt → (Fin 6 → ℂ) := fun u => Fin.append (st₁ u) (launchRayAngle u.2)
    let φ₂ : ℂ × P9Pt → (Fin 6 → ℂ) := fun u => Fin.append (st₂ u) (launchRayAngle u.2)
    have hφ_mem : ∀ u ∈ ball (0 : ℂ) rε_c ×ˢ Uc, φ₁ u ∈ U₆f ∧ φ₂ u ∈ U₆f := fun u hu => by
      have hp := hUc_prop i u hu
      have hrd_f : r_d ≤ rPt_f := le_trans (min_le_right _ _) (min_le_left _ _)
      refine ⟨⟨fun k => by rw [show φ₁ u (Fin.castAdd 2 k) = st₁ u k from Fin.append_left _ _ k]; exact lt_of_le_of_lt (norm_le_pi_norm (st₁ u) k) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using (hst_mem u hu).1) hrd_f),
          by rw [show φ₁ u 4 = u.2 2 from Fin.append_right _ _ (0 : Fin 2)]; exact hp.2.2.2.1,
          by rw [show φ₁ u 5 = u.2 4 from Fin.append_right _ _ (1 : Fin 2)]; exact hp.2.2.2.2.1⟩,
        ⟨fun k => by rw [show φ₂ u (Fin.castAdd 2 k) = st₂ u k from Fin.append_left _ _ k]; exact lt_of_le_of_lt (norm_le_pi_norm (st₂ u) k) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using (hst_mem u hu).2) hrd_f),
          by rw [show φ₂ u 4 = u.2 2 from Fin.append_right _ _ (0 : Fin 2)]; exact hp.2.2.2.1,
          by rw [show φ₂ u 5 = u.2 4 from Fin.append_right _ _ (1 : Fin 2)]; exact hp.2.2.2.2.1⟩⟩
    have hφ_props : ∀ j : Fin 6, AnalyticOnNhd ℂ (fun u => φ₁ u j) (ball 0 rε_c ×ˢ Uc) ∧
        AnalyticOnNhd ℂ (fun u => φ₂ u j) (ball 0 rε_c ×ˢ Uc) ∧
        D4cJetEq k5NormalIdx Uc N (d_cauchy + N) (fun u => φ₁ u j) (fun u => φ₂ u j) := fun j =>
      Fin.addCases (m := 4) (n := 2)
        (fun k => by simp only [φ₁, φ₂, Fin.append_left]; exact ⟨hst_an1 k, hst_an2 k, hst_jet k⟩)
        (fun b => by
          simp only [φ₁, φ₂, Fin.append_right]
          fin_cases b
          · change AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => u.2 2) _ ∧ AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => u.2 2) _ ∧
              D4cJetEq k5NormalIdx Uc N (d_cauchy + N) (fun u => u.2 2) (fun u => u.2 2)
            have hsnd : ∀ u : ℂ × P9Pt, AnalyticAt ℂ (fun v : ℂ × P9Pt => v.2) u := fun _ => analyticAt_snd
            exact ⟨fun u _ => d4c_an_comp_of (hsnd u) (d4c_an_proj 2 u.2),
              fun u _ => d4c_an_comp_of (hsnd u) (d4c_an_proj 2 u.2),
              fun l _ => by simpa [ampTaylorCoeff] using d4c_ideal_zero hUcO _⟩
          · change AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => u.2 4) _ ∧ AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => u.2 4) _ ∧
              D4cJetEq k5NormalIdx Uc N (d_cauchy + N) (fun u => u.2 4) (fun u => u.2 4)
            have hsnd : ∀ u : ℂ × P9Pt, AnalyticAt ℂ (fun v : ℂ × P9Pt => v.2) u := fun _ => analyticAt_snd
            exact ⟨fun u _ => d4c_an_comp_of (hsnd u) (d4c_an_proj 4 u.2),
              fun u _ => d4c_an_comp_of (hsnd u) (d4c_an_proj 4 u.2),
              fun l _ => by simpa [ampTaylorCoeff] using d4c_ideal_zero hUcO _⟩) j
    have hφ1_eq : ∀ u, (fun idx => φ₁ u (Fin.castAdd 2 (finProdFinEquiv idx))) = launchRayStart P (Y₁ u.1) i u.2 ∧ ![φ₁ u 4, φ₁ u 5] = launchRayAngle u.2 := fun u =>
      ⟨by ext idx; rw [show φ₁ u (Fin.castAdd 2 (finProdFinEquiv idx)) = st₁ u (finProdFinEquiv idx) from Fin.append_left _ _ _]; dsimp only [st₁]; rw [Equiv.symm_apply_apply],
       by ext b; fin_cases b
          · change φ₁ u (Fin.natAdd 4 (0 : Fin 2)) = u.2 2; exact Fin.append_right (st₁ u) (launchRayAngle u.2) (0 : Fin 2)
          · change φ₁ u (Fin.natAdd 4 (1 : Fin 2)) = u.2 4; exact Fin.append_right (st₁ u) (launchRayAngle u.2) (1 : Fin 2)⟩
    have hφ2_eq : ∀ u, (fun idx => φ₂ u (Fin.castAdd 2 (finProdFinEquiv idx))) = launchRayStart P (Y₂ u.1) i u.2 ∧ ![φ₂ u 4, φ₂ u 5] = launchRayAngle u.2 := fun u =>
      ⟨by ext idx; rw [show φ₂ u (Fin.castAdd 2 (finProdFinEquiv idx)) = st₂ u (finProdFinEquiv idx) from Fin.append_left _ _ _]; dsimp only [st₂]; rw [Equiv.symm_apply_apply],
       by ext b; fin_cases b
          · change φ₂ u (Fin.natAdd 4 (0 : Fin 2)) = u.2 2; exact Fin.append_right (st₂ u) (launchRayAngle u.2) (0 : Fin 2)
          · change φ₂ u (Fin.natAdd 4 (1 : Fin 2)) = u.2 4; exact Fin.append_right (st₂ u) (launchRayAngle u.2) (1 : Fin 2)⟩
    have halg := (hEng.1 5 k5NormalIdx Uc rε_c N d_cauchy hUcO hrε_c).1
    have hterm : ∀ a : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt =>
          fderiv ℂ (fun y : MPt => Y₁ u.1 (.density false) y) (launchRayStart P (Y₁ u.1) i u.2) (Pi.single a 1) *
            launchRayField (Y₁ u.1) (L₁.metric u.1) i (launchRayAngle u.2) (launchRayStart P (Y₁ u.1) i u.2) a) (ball 0 rε_c ×ˢ Uc) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt =>
          fderiv ℂ (fun y : MPt => Y₂ u.1 (.density false) y) (launchRayStart P (Y₂ u.1) i u.2) (Pi.single a 1) *
            launchRayField (Y₂ u.1) (L₂.metric u.1) i (launchRayAngle u.2) (launchRayStart P (Y₂ u.1) i u.2) a) (ball 0 rε_c ×ˢ Uc) ∧
        D4cJetEq k5NormalIdx Uc N d_cauchy
          (fun u => fderiv ℂ (fun y : MPt => Y₁ u.1 (.density false) y) (launchRayStart P (Y₁ u.1) i u.2) (Pi.single a 1) *
            launchRayField (Y₁ u.1) (L₁.metric u.1) i (launchRayAngle u.2) (launchRayStart P (Y₁ u.1) i u.2) a)
          (fun u => fderiv ℂ (fun y : MPt => Y₂ u.1 (.density false) y) (launchRayStart P (Y₂ u.1) i u.2) (Pi.single a 1) *
            launchRayField (Y₂ u.1) (L₂.metric u.1) i (launchRayAngle u.2) (launchRayStart P (Y₂ u.1) i u.2) a) := fun a => by
      have hd_c := hEng.2.2.1.2 5 4 k5NormalIdx Finset.univ Uc (ball 0 r_d) rε_c N (d_cauchy + N) st₁ st₂
        (fun p => fderiv ℂ (fun y : MPt => Y₁ p.1 (.density false) y) (d4cPointEquiv p.2) (Pi.single a 1))
        (fun p => fderiv ℂ (fun y : MPt => Y₂ p.1 (.density false) y) (d4cPointEquiv p.2) (Pi.single a 1))
        hUcO isOpen_ball hrε_c (Nat.le_add_left N _) hst_an1 hst_an2 hst_mem hst0_eq hst0_sky hst_jet
        ((hDen_pd a).1.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans hrε_c_le (le_trans (min_le_right _ _) (min_le_right _ _)))) Subset.rfl))
        ((hDen_pd a).2.1.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans hrε_c_le (le_trans (min_le_right _ _) (min_le_right _ _)))) Subset.rfl))
        (hDen_pd a).2.2
      rw [Nat.add_sub_cancel] at hd_c
      have hf_c := hEng.2.2.1.2 5 6 k5NormalIdx ({0, 1, 2, 3} : Finset (Fin 6)) Uc U₆f rε_c N (d_cauchy + N) φ₁ φ₂
        (fun p => launchRayField (Y₁ p.1) (L₁.metric p.1) i ![p.2 4, p.2 5] (fun idx => p.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a)
        (fun p => launchRayField (Y₂ p.1) (L₂.metric p.1) i ![p.2 4, p.2 5] (fun idx => p.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a)
        hUcO hU₆fO hrε_c (Nat.le_add_left N _) (fun j => (hφ_props j).1) (fun j => (hφ_props j).2.1) hφ_mem
        (fun z hz => by ext j; dsimp only [φ₁, φ₂]; rw [hst0_eq z hz])
        (fun z hz hz0 j hj => by fin_cases j <;> simp at hj <;> [exact (Fin.append_left _ _ (0 : Fin 4)).trans (hst0_sky z hz hz0 0 (Finset.mem_univ _));
          exact (Fin.append_left _ _ (1 : Fin 4)).trans (hst0_sky z hz hz0 1 (Finset.mem_univ _));
          exact (Fin.append_left _ _ (2 : Fin 4)).trans (hst0_sky z hz hz0 2 (Finset.mem_univ _));
          exact (Fin.append_left _ _ (3 : Fin 4)).trans (hst0_sky z hz hz0 3 (Finset.mem_univ _))])
        (fun j => (hφ_props j).2.2)
        ((hField i a).1.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans hrε_c_le (le_trans (min_le_right _ _) (min_le_left _ _)))) Subset.rfl))
        ((hField i a).2.1.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans hrε_c_le (le_trans (min_le_right _ _) (min_le_left _ _)))) Subset.rfl))
        (hField i a).2.2
      rw [Nat.add_sub_cancel] at hf_c
      have hd_an1 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => fderiv ℂ (fun y : MPt => Y₁ u.1 (.density false) y) (launchRayStart P (Y₁ u.1) i u.2) (Pi.single a 1)) (ball 0 rε_c ×ˢ Uc) :=
        fun u hu => (d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun k => hst_an1 k u hu))
          ((hDen_pd a).1 (u.1, st₁ u) ⟨Metric.ball_subset_ball (le_trans hrε_c_le (le_trans (min_le_right _ _) (min_le_right _ _))) hu.1, (hst_mem u hu).1⟩)).congr
          (Eventually.of_forall fun p => by dsimp only; rw [hst1_eq])
      have hd_an2 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => fderiv ℂ (fun y : MPt => Y₂ u.1 (.density false) y) (launchRayStart P (Y₂ u.1) i u.2) (Pi.single a 1)) (ball 0 rε_c ×ˢ Uc) :=
        fun u hu => (d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun k => hst_an2 k u hu))
          ((hDen_pd a).2.1 (u.1, st₂ u) ⟨Metric.ball_subset_ball (le_trans hrε_c_le (le_trans (min_le_right _ _) (min_le_right _ _))) hu.1, (hst_mem u hu).2⟩)).congr
          (Eventually.of_forall fun p => by dsimp only; rw [hst2_eq])
      have hf_an1 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayField (Y₁ u.1) (L₁.metric u.1) i (launchRayAngle u.2) (launchRayStart P (Y₁ u.1) i u.2) a) (ball 0 rε_c ×ˢ Uc) :=
        fun u hu => (d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun j => (hφ_props j).1 u hu))
          ((hField i a).1 (u.1, φ₁ u) ⟨Metric.ball_subset_ball (le_trans hrε_c_le (le_trans (min_le_right _ _) (min_le_left _ _))) hu.1, (hφ_mem u hu).1⟩)).congr
          (Eventually.of_forall fun p => by dsimp only; rw [(hφ1_eq p).1, (hφ1_eq p).2])
      have hf_an2 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayField (Y₂ u.1) (L₂.metric u.1) i (launchRayAngle u.2) (launchRayStart P (Y₂ u.1) i u.2) a) (ball 0 rε_c ×ˢ Uc) :=
        fun u hu => (d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun j => (hφ_props j).2.1 u hu))
          ((hField i a).2.1 (u.1, φ₂ u) ⟨Metric.ball_subset_ball (le_trans hrε_c_le (le_trans (min_le_right _ _) (min_le_left _ _))) hu.1, (hφ_mem u hu).2⟩)).congr
          (Eventually.of_forall fun p => by dsimp only; rw [(hφ2_eq p).1, (hφ2_eq p).2])
      have hd_j : D4cJetEq k5NormalIdx Uc N d_cauchy
          (fun u => fderiv ℂ (fun y : MPt => Y₁ u.1 (.density false) y) (launchRayStart P (Y₁ u.1) i u.2) (Pi.single a 1))
          (fun u => fderiv ℂ (fun y : MPt => Y₂ u.1 (.density false) y) (launchRayStart P (Y₂ u.1) i u.2) (Pi.single a 1)) :=
        fun l hl => (hId 5 k5NormalIdx Uc hUcO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hd_c l hl) fun z _ => by congr 1; funext ε; dsimp only; rw [hst1_eq, hst2_eq]
      have hf_j : D4cJetEq k5NormalIdx Uc N d_cauchy
          (fun u => launchRayField (Y₁ u.1) (L₁.metric u.1) i (launchRayAngle u.2) (launchRayStart P (Y₁ u.1) i u.2) a)
          (fun u => launchRayField (Y₂ u.1) (L₂.metric u.1) i (launchRayAngle u.2) (launchRayStart P (Y₂ u.1) i u.2) a) :=
        fun l hl => (hId 5 k5NormalIdx Uc hUcO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hf_c l hl) fun z _ => by
          congr 1; funext ε; dsimp only; rw [(hφ1_eq (ε, z)).1, (hφ1_eq (ε, z)).2, (hφ2_eq (ε, z)).1, (hφ2_eq (ε, z)).2]
      exact ⟨fun u hu => d4c_an_mul (hd_an1 u hu) (hf_an1 u hu), fun u hu => d4c_an_mul (hd_an2 u hu) (hf_an2 u hu),
        (halg _ _ _ _ hd_an1 hd_an2 hf_an1 hf_an2 hd_j hf_j).2.2⟩
    have hsum := d4c_jet_sum hEng hId hUcO hrε_c Finset.univ _ _ (fun a _ => (hterm a).1) (fun a _ => (hterm a).2.1) (fun a _ => (hterm a).2.2)
    intro l hl
    refine (hId 5 k5NormalIdx Uc hUcO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hsum l hl) fun z hz =>
      d4c_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_c)) fun ε hε => by
        have hp := hUc_prop i (ε, z) ⟨hε, hz⟩
        dsimp only; rw [← hp.2.2.2.2.2.2.2.1, ← hp.2.2.2.2.2.2.2.2]; rfl) l

/-! ## Section 4: Stored Ray (`X_k`) and Hit-Time (`.hitTime`) Prefix Propagation -/

private theorem d4c_isOpen_W6 (z₀ : P9Pt) (r_z ρ : ℝ) :
    IsOpen {w : Fin 6 → ℂ | Fin.init w ∈ ball z₀ r_z ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ} :=
  (isOpen_ball.preimage (continuous_pi fun k : Fin 5 => (continuous_apply k.castSucc : Continuous fun w : Fin 6 → ℂ => w k.castSucc))).inter
    (isOpen_ball.preimage (continuous_apply (Fin.last 5) : Continuous fun w : Fin 6 → ℂ => w (Fin.last 5)))

private theorem d4c_eventually_modelSkyOverlap {D : GenerationDomains} (hdr : 1 < D.directionRadius)
    {i j : K5Chart} {z₀ : P9Pt} (hz₀ : CompactModelSkyOverlap i j z₀) :
    ∀ᶠ z : P9Pt in 𝓝 z₀, z ∈ k5Sky → ModelSkyOverlap D i j z := by
  have h2 : ∀ᶠ z : P9Pt in 𝓝 z₀, ‖z 2‖ < D.directionRadius :=
    ((continuous_norm.comp (continuous_apply (2 : Fin 5) : Continuous fun z : P9Pt => z 2)).continuousAt (x := z₀)).eventually
      ((isOpen_lt continuous_id continuous_const).mem_nhds (lt_of_le_of_lt hz₀.1.2.1 hdr))
  have h4 : ∀ᶠ z : P9Pt in 𝓝 z₀, ‖z 4‖ < D.directionRadius :=
    ((continuous_norm.comp (continuous_apply (4 : Fin 5) : Continuous fun z : P9Pt => z 4)).continuousAt (x := z₀)).eventually
      ((isOpen_lt continuous_id continuous_const).mem_nhds (lt_of_le_of_lt hz₀.1.2.2 hdr))
  have hne4 : ∀ᶠ z : P9Pt in 𝓝 z₀, i.1 ≠ j.1 → z 4 ≠ 0 := by
    by_cases h : i.1 = j.1
    · exact Eventually.of_forall fun _ hc => absurd h hc
    · exact (((continuous_apply (4 : Fin 5) : Continuous fun z : P9Pt => z 4).continuousAt (x := z₀)).eventually_ne (hz₀.2.1.1 h)).mono fun _ hz _ => hz
  have hne2 : ∀ᶠ z : P9Pt in 𝓝 z₀, i.2 ≠ j.2 → z 2 ≠ 0 := by
    by_cases h : i.2 = j.2
    · exact Eventually.of_forall fun _ hc => absurd h hc
    · exact (((continuous_apply (2 : Fin 5) : Continuous fun z : P9Pt => z 2).continuousAt (x := z₀)).eventually_ne (hz₀.2.1.2 h)).mono fun _ hz _ => hz
  have htz2 : ∀ᶠ z : P9Pt in 𝓝 z₀, ‖if i.2 = j.2 then z 2 else (z 2)⁻¹‖ < D.directionRadius := by
    by_cases h : i.2 = j.2
    · exact h2.mono fun z hz => by simp [h, hz]
    · have hc : ContinuousAt (fun z : P9Pt => ‖(z 2)⁻¹‖) z₀ :=
        continuous_norm.continuousAt.comp (((continuous_apply (2 : Fin 5) : Continuous fun z : P9Pt => z 2).continuousAt (x := z₀)).inv₀ (hz₀.2.1.2 h))
      have h0 : ‖(z₀ 2)⁻¹‖ < D.directionRadius := by
        have hkt : k5Transition i j z₀ 2 = (z₀ 2)⁻¹ := by
          unfold k5Transition; split_ifs <;> simp [k5FlipPi, k5FlipKappa] at *
        rw [← hkt]; exact lt_of_le_of_lt hz₀.2.2.2.1 hdr
      exact (hc.eventually ((isOpen_lt continuous_id continuous_const).mem_nhds h0)).mono fun z hz => by simpa [h] using hz
  have htz4 : ∀ᶠ z : P9Pt in 𝓝 z₀, ‖if i.1 = j.1 then z 4 else (z 4)⁻¹‖ < D.directionRadius := by
    by_cases h : i.1 = j.1
    · exact h4.mono fun z hz => by simp [h, hz]
    · have hc : ContinuousAt (fun z : P9Pt => ‖(z 4)⁻¹‖) z₀ :=
        continuous_norm.continuousAt.comp (((continuous_apply (4 : Fin 5) : Continuous fun z : P9Pt => z 4).continuousAt (x := z₀)).inv₀ (hz₀.2.1.1 h))
      have h0 : ‖(z₀ 4)⁻¹‖ < D.directionRadius := by
        have hkt : k5Transition i j z₀ 4 = (z₀ 4)⁻¹ := by
          unfold k5Transition; split_ifs <;> simp [k5FlipPi, k5FlipKappa] at *
        rw [← hkt]; exact lt_of_le_of_lt hz₀.2.2.2.2 hdr
      exact (hc.eventually ((isOpen_lt continuous_id continuous_const).mem_nhds h0)).mono fun z hz => by simpa [h] using hz
  filter_upwards [h2, h4, hne4, hne2, htz2, htz4] with z hz2 hz4 h4ne h2ne ht2 ht4 hsky
  have ht_sky : k5Transition i j z ∈ k5Sky := by
    rcases hsky with ⟨h0, h1, h3⟩
    unfold k5Transition; split_ifs <;> simp [k5Sky, k5FlipPi, k5FlipKappa, h0, h1, h3]
  have ht2_eq : k5Transition i j z 2 = if i.2 = j.2 then z 2 else (z 2)⁻¹ := by
    unfold k5Transition; split_ifs <;> simp [k5FlipPi, k5FlipKappa]
  have ht4_eq : k5Transition i j z 4 = if i.1 = j.1 then z 4 else (z 4)⁻¹ := by
    unfold k5Transition; split_ifs <;> simp [k5FlipPi, k5FlipKappa]
  exact ⟨⟨hsky, hz2, hz4⟩, ⟨h4ne, h2ne⟩, ⟨ht_sky, by rw [ht2_eq]; exact ht2, by rw [ht4_eq]; exact ht4⟩⟩

private theorem d4c_local_inj_eq {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [TopologicalSpace X]
    {F : E → E} {L : E ≃L[ℂ] E} {a : E} (hF : HasStrictFDerivAt F (L : E →L[ℂ] E) a)
    {y₁ y₂ : X → E} {x₀ : X}
    (hy₁ : ContinuousAt y₁ x₀) (hy₂ : ContinuousAt y₂ x₀)
    (h0₁ : y₁ x₀ = a) (h0₂ : y₂ x₀ = a)
    (hEq : ∀ᶠ x in 𝓝 x₀, F (y₁ x) = F (y₂ x)) :
    ∀ᶠ x in 𝓝 x₀, y₁ x = y₂ x := by
  have hli := hF.eventually_left_inverse
  have h1 : ∀ᶠ x in 𝓝 x₀, hF.localInverse F L a (F (y₁ x)) = y₁ x :=
    (h0₁ ▸ hy₁.tendsto).eventually hli
  have h2 : ∀ᶠ x in 𝓝 x₀, hF.localInverse F L a (F (y₂ x)) = y₂ x :=
    (h0₂ ▸ hy₂.tendsto).eventually hli
  filter_upwards [h1, h2, hEq] with x hx1 hx2 hfx
  rw [← hx1, ← hx2, hfx]

private theorem d4c_step3a_ode_flat
    (hOdeUniq : T_6_3_to4_ray_eq_on_ball_of_flow_type0)
    (P : GenerationPresentation) (Y₁ Y₂ : ℂ → StoredRayTuple ℂ) (L₁ L₂ : FiniteSourceMetricLift)
    (i : K5Chart) (z₀ : P9Pt) (X₁ X₂ : ℂ → P9Pt → ℂ → MPt)
    {K_lip : NNReal} {W_lip : Set (K5Dir × MPt)} {r_zx ρ_x δ_s R_s : ℝ}
    (hLip_bd : ∀ (q : K5Dir) (x₁ x₂ : MPt), (q, x₁) ∈ W_lip → (q, x₂) ∈ W_lip →
      dist (launchRayField (Y₁ 0) (L₁.metric 0) i q x₁) (launchRayField (Y₁ 0) (L₁.metric 0) i q x₂) ≤
        (K_lip : ℝ) * dist x₁ x₂)
    (hStart0 : ∀ z ∈ k5Tube δ_s R_s, launchRayStart P (Y₁ 0) i z = launchRayStart P (Y₂ 0) i z)
    (hRay0 : ∀ z ∈ ball z₀ r_zx,
      IsLaunchStoredRay P (Y₁ 0) (L₁.metric 0) i z ρ_x (X₁ 0 z) ∧
      IsLaunchStoredRay P (Y₂ 0) (L₂.metric 0) i z ρ_x (X₂ 0 z) ∧
      z ∈ k5Tube δ_s R_s)
    (hLipOn : ∀ z ∈ ball z₀ r_zx, ∀ t ∈ ball (0 : ℂ) ρ_x,
      (launchRayAngle z, X₁ 0 z t) ∈ W_lip ∧
      (launchRayAngle z, X₂ 0 z t) ∈ W_lip ∧
      launchRayField (Y₁ 0) (L₁.metric 0) i (launchRayAngle z) (X₂ 0 z t) =
        launchRayField (Y₂ 0) (L₂.metric 0) i (launchRayAngle z) (X₂ 0 z t)) :
    ∀ z ∈ ball z₀ r_zx, ∀ u ∈ ball (0 : ℂ) ρ_x, X₁ 0 z u = X₂ 0 z u := fun z hz u hu => by
  have hray := hRay0 z hz
  let Wz : Set MPt := {x | (launchRayAngle z, x) ∈ W_lip}
  have hLz : LipschitzOnWith K_lip (launchRayField (Y₁ 0) (L₁.metric 0) i (launchRayAngle z)) Wz :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => hLip_bd (launchRayAngle z) x y hx hy
  have h1 : ∀ t ∈ ball (0 : ℂ) ρ_x, X₁ 0 z t ∈ Wz ∧
      HasDerivAt (X₁ 0 z) (launchRayField (Y₁ 0) (L₁.metric 0) i (launchRayAngle z) (X₁ 0 z t)) t := fun t ht =>
    ⟨(hLipOn z hz t ht).1, hray.1.2 t ht⟩
  have h2 : ∀ t ∈ ball (0 : ℂ) ρ_x, X₂ 0 z t ∈ Wz ∧
      HasDerivAt (X₂ 0 z) (launchRayField (Y₁ 0) (L₁.metric 0) i (launchRayAngle z) (X₂ 0 z t)) t := fun t ht => by
    have hb := hLipOn z hz t ht
    have hd := hray.2.1.2 t ht
    rw [← hb.2.2] at hd
    exact ⟨hb.2.1, hd⟩
  have h0eq : X₁ 0 z 0 = X₂ 0 z 0 := (hray.1.1.trans (hStart0 z hray.2.2)).trans hray.2.1.1.symm
  exact hOdeUniq hLz h1 h2 h0eq hu

private theorem d4c_step3a_ode_jet
    (_hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {N d_X : ℕ} (P : GenerationPresentation) (Y₁ Y₂ : ℂ → StoredRayTuple ℂ) (L₁ L₂ : FiniteSourceMetricLift)
    (i : K5Chart) (z₀ : P9Pt) (X₁ X₂ : ℂ → P9Pt → ℂ → MPt)
    {δ_s R_s rε_f rPt_f R'_f rε_x r_zx ρ_x : ℝ}
    (hrε_x : 0 < rε_x) (hρ_x : 0 < ρ_x) (hrε_xf : rε_x ≤ rε_f)
    (hStartSky : ∀ z ∈ k5Tube δ_s R_s, z ∈ k5Sky → launchRayStart P (Y₁ 0) i z = 0)
    (hStartJet : ∀ a : Index, D4cJetEq k5NormalIdx (k5Tube δ_s R_s) N (d_X + N * (N + 1))
      (fun u => launchRayStart P (Y₁ u.1) i u.2 a) (fun u => launchRayStart P (Y₂ u.1) i u.2 a))
    (hField : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_f) ∧ ‖w 4‖ < R'_f ∧ ‖w 5‖ < R'_f}
      ∀ a : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => launchRayField (Y₁ u.1) (L₁.metric u.1) i ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a) (ball 0 rε_f ×ˢ U₆) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => launchRayField (Y₂ u.1) (L₂.metric u.1) i ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a) (ball 0 rε_f ×ˢ U₆) ∧
        D4cJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N (d_X + N * (N + 1))
          (fun u => launchRayField (Y₁ u.1) (L₁.metric u.1) i ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a)
          (fun u => launchRayField (Y₂ u.1) (L₂.metric u.1) i ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a))
    (hRayOn : ∀ u ∈ ball (0 : ℂ) rε_x ×ˢ ball z₀ r_zx,
      IsLaunchStoredRay P (Y₁ u.1) (L₁.metric u.1) i u.2 ρ_x (X₁ u.1 u.2) ∧
      IsLaunchStoredRay P (Y₂ u.1) (L₂.metric u.1) i u.2 ρ_x (X₂ u.1 u.2) ∧
      u.2 ∈ k5Tube δ_s R_s)
    (hXAnBox : ∀ q ∈ ball (0 : ℂ) rε_x ×ˢ {w : Fin 6 → ℂ | Fin.init w ∈ ball z₀ r_zx ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x},
      AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => X₁ y.1 y.2.1 y.2.2) (q.1, Fin.init q.2, q.2 5) ∧
      AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => X₂ y.1 y.2.1 y.2.2) (q.1, Fin.init q.2, q.2 5) ∧
      ‖X₁ q.1 (Fin.init q.2) (q.2 5)‖ < rPt_f ∧ ‖X₂ q.1 (Fin.init q.2) (q.2 5)‖ < rPt_f ∧
      ‖q.2 2‖ < R'_f ∧ ‖q.2 4‖ < R'_f)
    (hX0_eq : ∀ z ∈ ball z₀ r_zx, ∀ u ∈ ball (0 : ℂ) ρ_x, X₁ 0 z u = X₂ 0 z u) :
    let W₆x : Set (Fin 6 → ℂ) := {w | Fin.init w ∈ ball z₀ r_zx ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x}
    ∀ a : Index,
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => X₁ q.1 (Fin.init q.2) (q.2 5) a) (ball 0 rε_x ×ˢ W₆x) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => X₂ q.1 (Fin.init q.2) (q.2 5) a) (ball 0 rε_x ×ˢ W₆x) ∧
      D4cJetEq ({0, 1, 3, 5} : Finset (Fin 6)) W₆x N d_X
        (fun q => X₁ q.1 (Fin.init q.2) (q.2 5) a) (fun q => X₂ q.1 (Fin.init q.2) (q.2 5) a) := by
  let U₆f : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_f) ∧ ‖w 4‖ < R'_f ∧ ‖w 5‖ < R'_f}
  have hU₆fO : IsOpen U₆f := d4c_isOpen_U6 rPt_f R'_f
  let W₆x : Set (Fin 6 → ℂ) := {w | Fin.init w ∈ ball z₀ r_zx ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x}
  have hW₆xO : IsOpen W₆x := d4c_isOpen_W6 z₀ r_zx ρ_x
  let V10 : Set (Fin 10 → ℂ) := {v | (∀ k : Fin 4, ‖v (Fin.natAdd 6 k)‖ < rPt_f) ∧ ‖v 2‖ < R'_f ∧ ‖v 4‖ < R'_f}
  have hV10O : IsOpen V10 := by
    have h1 : IsOpen {v : Fin 10 → ℂ | ∀ k : Fin 4, ‖v (Fin.natAdd 6 k)‖ < rPt_f} := by
      rw [show {v : Fin 10 → ℂ | ∀ k : Fin 4, ‖v (Fin.natAdd 6 k)‖ < rPt_f} = ⋂ k : Fin 4, {v | ‖v (Fin.natAdd 6 k)‖ < rPt_f} by ext; simp]
      exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
    exact h1.inter ((isOpen_lt (continuous_norm.comp (continuous_apply (2 : Fin 10))) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply (4 : Fin 10))) continuous_const))
  let T10 : Finset (Fin 10) := {6, 7, 8, 9}
  let prF6 : (Fin 10 → ℂ) → (Fin 6 → ℂ) := fun v => Fin.append (fun k : Fin 4 => v (Fin.natAdd 6 k)) ![v 2, v 4]
  have hprF6_mem : ∀ v ∈ V10, prF6 v ∈ U₆f := fun v hv =>
    ⟨fun k => by rw [show prF6 v (Fin.castAdd 2 k) = v (Fin.natAdd 6 k) from Fin.append_left _ _ k]; exact hv.1 k,
     by rw [show prF6 v 4 = v 2 from Fin.append_right _ _ (0 : Fin 2)]; exact hv.2.1,
     by rw [show prF6 v 5 = v 4 from Fin.append_right _ _ (1 : Fin 2)]; exact hv.2.2⟩
  let W₁ : ℂ × (Fin 10 → ℂ) → (Fin 4 → ℂ) := fun q a =>
    launchRayField (Y₁ q.1) (L₁.metric q.1) i ![q.2 2, q.2 4] (fun idx => q.2 (Fin.natAdd 6 (finProdFinEquiv idx))) (finProdFinEquiv.symm a)
  let W₂ : ℂ × (Fin 10 → ℂ) → (Fin 4 → ℂ) := fun q a =>
    launchRayField (Y₂ q.1) (L₂.metric q.1) i ![q.2 2, q.2 4] (fun idx => q.2 (Fin.natAdd 6 (finProdFinEquiv idx))) (finProdFinEquiv.symm a)
  let u₁ : ℂ × (Fin 6 → ℂ) → (Fin 4 → ℂ) := fun q a => X₁ q.1 (Fin.init q.2) (q.2 5) (finProdFinEquiv.symm a)
  let u₂ : ℂ × (Fin 6 → ℂ) → (Fin 4 → ℂ) := fun q a => X₂ q.1 (Fin.init q.2) (q.2 5) (finProdFinEquiv.symm a)
  have hprF6_eq : ∀ v : Fin 10 → ℂ, (fun idx : Index => prF6 v (Fin.castAdd 2 (finProdFinEquiv idx))) = (fun idx : Index => v (Fin.natAdd 6 (finProdFinEquiv idx))) ∧
      ![prF6 v 4, prF6 v 5] = ![v 2, v 4] := fun v =>
    ⟨funext fun idx => by dsimp only [prF6]; exact Fin.append_left _ _ _,
     by ext b; fin_cases b
        · change prF6 v (Fin.natAdd 4 (0 : Fin 2)) = v 2; dsimp only [prF6]; exact Fin.append_right _ _ (0 : Fin 2)
        · change prF6 v (Fin.natAdd 4 (1 : Fin 2)) = v 4; dsimp only [prF6]; exact Fin.append_right _ _ (1 : Fin 2)⟩
  have hprF6_an : ∀ j : Fin 6, AnalyticOnNhd ℂ (fun v : Fin 10 → ℂ => prF6 v j) V10 := fun j =>
    Fin.addCases (m := 4) (n := 2)
      (fun k v _ => by simp only [prF6, Fin.append_left]; exact d4c_an_proj (Fin.natAdd 6 k) v)
      (fun b v _ => by simp only [prF6, Fin.append_right]; fin_cases b; exact d4c_an_proj 2 v; exact d4c_an_proj 4 v) j
  have hW_props : ∀ a : Fin 4, AnalyticOnNhd ℂ (fun q => W₁ q a) (ball 0 rε_x ×ˢ V10) ∧
      AnalyticOnNhd ℂ (fun q => W₂ q a) (ball 0 rε_x ×ˢ V10) ∧
      D4cJetEq T10 V10 N (d_X + N * (N + 1)) (fun q => W₁ q a) (fun q => W₂ q a) := fun a =>
    ⟨fun q hq => (d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun j => d4c_an_comp_of analyticAt_snd (hprF6_an j q.2 hq.2)))
        ((hField (finProdFinEquiv.symm a)).1 (q.1, prF6 q.2) ⟨Metric.ball_subset_ball hrε_xf hq.1, hprF6_mem q.2 hq.2⟩)).congr
        (Eventually.of_forall fun p => by dsimp only [W₁]; rw [(hprF6_eq p.2).1, (hprF6_eq p.2).2]),
      fun q hq => (d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun j => d4c_an_comp_of analyticAt_snd (hprF6_an j q.2 hq.2)))
        ((hField (finProdFinEquiv.symm a)).2.1 (q.1, prF6 q.2) ⟨Metric.ball_subset_ball hrε_xf hq.1, hprF6_mem q.2 hq.2⟩)).congr
        (Eventually.of_forall fun p => by dsimp only [W₂]; rw [(hprF6_eq p.2).1, (hprF6_eq p.2).2]),
      fun l hl => by
        have hp := hEng.2.2.1.1 10 6 T10 ({0, 1, 2, 3} : Finset (Fin 6)) V10 U₆f prF6 (d_X + N * (N + 1) + 1) _
          hV10O hU₆fO hprF6_an hprF6_mem
          (fun v _ hv0 j hj => by fin_cases j <;> simp at hj <;> [exact (Fin.append_left _ _ (0 : Fin 4)).trans (hv0 6 (by decide));
            exact (Fin.append_left _ _ (1 : Fin 4)).trans (hv0 7 (by decide));
            exact (Fin.append_left _ _ (2 : Fin 4)).trans (hv0 8 (by decide));
            exact (Fin.append_left _ _ (3 : Fin 4)).trans (hv0 9 (by decide))])
          ((hField (finProdFinEquiv.symm a)).2.2 l hl)
        refine (hId 10 T10 V10 hV10O).2.2.2.2.2.2.2.2.2.1 _ _ _ hp fun v _ => by
          congr 1; funext ε; dsimp only [W₁, W₂]; rw [(hprF6_eq v).1, (hprF6_eq v).2]⟩
  have hto3_an : ∀ q : ℂ × (Fin 6 → ℂ), AnalyticAt ℂ (fun p : ℂ × (Fin 6 → ℂ) => (p.1, Fin.init p.2, p.2 5)) q := fun q =>
    analyticAt_fst.prod ((d4c_an_pi fun k : Fin 5 => d4c_an_comp_of analyticAt_snd (d4c_an_proj k.castSucc q.2)).prod
      (d4c_an_comp_of analyticAt_snd (d4c_an_proj 5 q.2)))
  have hu_an : ∀ a : Fin 4, AnalyticOnNhd ℂ (fun q => u₁ q a) (ball 0 rε_x ×ˢ W₆x) ∧
      AnalyticOnNhd ℂ (fun q => u₂ q a) (ball 0 rε_x ×ˢ W₆x) := fun a =>
    ⟨fun q hq => d4c_an_comp_of (d4c_an_comp_of (hto3_an q) (hXAnBox q hq).1) (d4c_an_proj _ _),
     fun q hq => d4c_an_comp_of (d4c_an_comp_of (hto3_an q) (hXAnBox q hq).2.1) (d4c_an_proj _ _)⟩
  have hu_jet := hEng.2.2.2.2.1 5 4 k5NormalIdx T10 (ball z₀ r_zx) ρ_x V10 rε_x N (d_X + N * (N + 1)) W₁ W₂ u₁ u₂
    isOpen_ball hρ_x hV10O hrε_x (Nat.le_add_left _ _)
    (fun a => (hW_props a).1) (fun a => (hW_props a).2.1) (fun a => (hW_props a).2.2)
    (fun a => (hu_an a).1) (fun a => (hu_an a).2)
    (fun q hq => by
      have hb := hXAnBox q hq
      exact ⟨⟨fun k => by rw [show Fin.append q.2 (u₁ q) (Fin.natAdd 6 k) = u₁ q k from Fin.append_right _ _ k]; exact lt_of_le_of_lt (norm_le_pi_norm (X₁ q.1 (Fin.init q.2) (q.2 5)) _) hb.2.2.1,
          by rw [show Fin.append q.2 (u₁ q) 2 = q.2 2 from Fin.append_left _ _ (2 : Fin 6)]; exact hb.2.2.2.2.1,
          by rw [show Fin.append q.2 (u₁ q) 4 = q.2 4 from Fin.append_left _ _ (4 : Fin 6)]; exact hb.2.2.2.2.2⟩,
        ⟨fun k => by rw [show Fin.append q.2 (u₂ q) (Fin.natAdd 6 k) = u₂ q k from Fin.append_right _ _ k]; exact lt_of_le_of_lt (norm_le_pi_norm (X₂ q.1 (Fin.init q.2) (q.2 5)) _) hb.2.2.2.1,
          by rw [show Fin.append q.2 (u₂ q) 2 = q.2 2 from Fin.append_left _ _ (2 : Fin 6)]; exact hb.2.2.2.2.1,
          by rw [show Fin.append q.2 (u₂ q) 4 = q.2 4 from Fin.append_left _ _ (4 : Fin 6)]; exact hb.2.2.2.2.2⟩⟩)
    (fun w hw => funext fun a => congrFun (hX0_eq (Fin.init w) hw.1 (w 5) hw.2) _)
    (fun w hw hw0 j hj => by
      have hsky : Fin.init w ∈ k5Sky := ⟨hw0 0 (by decide), hw0 1 (by decide), hw0 3 (by decide)⟩
      have hw5 : w 5 = 0 := hw0 (Fin.last 5) (Finset.mem_insert_self _ _)
      have hray := hRayOn (0, Fin.init w) ⟨Metric.mem_ball_self hrε_x, hw.1⟩
      have hX0 : X₁ 0 (Fin.init w) (w 5) = 0 := by rw [hw5, hray.1.1, hStartSky _ hray.2.2 hsky]
      fin_cases j <;> simp [T10] at hj ⊢
      · rw [show (6 : Fin 10) = Fin.natAdd 6 (0 : Fin 4) from rfl, Fin.append_right]; dsimp only [u₁]; rw [hX0]; rfl
      · rw [show (7 : Fin 10) = Fin.natAdd 6 (1 : Fin 4) from rfl, Fin.append_right]; dsimp only [u₁]; rw [hX0]; rfl
      · rw [show (8 : Fin 10) = Fin.natAdd 6 (2 : Fin 4) from rfl, Fin.append_right]; dsimp only [u₁]; rw [hX0]; rfl
      · rw [show (9 : Fin 10) = Fin.natAdd 6 (3 : Fin 4) from rfl, Fin.append_right]; dsimp only [u₁]; rw [hX0]; rfl)
    (fun a l hl => by
      have hsub : ball z₀ r_zx ⊆ k5Tube δ_s R_s := fun z hz => (hRayOn (0, z) ⟨Metric.mem_ball_self hrε_x, hz⟩).2.2
      have hres := d4c_ideal_restrict hId (d4c_isOpen_k5Tube δ_s R_s) isOpen_ball hsub (hStartJet (finProdFinEquiv.symm a) l hl)
      refine (hId 5 k5NormalIdx (ball z₀ r_zx) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ hres fun z hz =>
        d4c_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_x)) fun ε hε => by
          have hray := hRayOn (ε, z) ⟨hε, hz⟩
          have h5 : Fin.snoc (α := fun _ => ℂ) z (0 : ℂ) (5 : Fin 6) = 0 :=
            Fin.snoc_last (α := fun _ => ℂ) (0 : ℂ) z
          have hi : Fin.init (Fin.snoc (α := fun _ => ℂ) z (0 : ℂ)) = z :=
            Fin.init_snoc (α := fun _ => ℂ) (0 : ℂ) z
          dsimp only [u₁, u₂]; rw [hi, h5, hray.1.1, hray.2.1.1]) l)
    (fun q hq a => by
      have hray := hRayOn (q.1, Fin.init q.2) ⟨hq.1, hq.2.1⟩
      have hone : ∀ (X : ℂ → P9Pt → ℂ → MPt) (Y : ℂ → StoredRayTuple ℂ) (L : FiniteSourceMetricLift),
          IsLaunchStoredRay P (Y q.1) (L.metric q.1) i (Fin.init q.2) ρ_x (X q.1 (Fin.init q.2)) →
          AnalyticAt ℂ (fun w : Fin 6 → ℂ => X q.1 (Fin.init w) (w 5) (finProdFinEquiv.symm a)) q.2 →
          k5PD (Fin.last 5) (fun w => X q.1 (Fin.init w) (w 5) (finProdFinEquiv.symm a)) q.2 =
            launchRayField (Y q.1) (L.metric q.1) i ![q.2 2, q.2 4] (X q.1 (Fin.init q.2) (q.2 5)) (finProdFinEquiv.symm a) := by
        intro X Y L hR han
        let e5 : Fin 6 → ℂ := Pi.single (Fin.last 5) (1 : ℂ)
        have hline : (fun t : ℂ => X q.1 (Fin.init (q.2 + t • e5)) ((q.2 + t • e5) 5) (finProdFinEquiv.symm a)) =
            (fun t : ℂ => X q.1 (Fin.init q.2) (q.2 5 + t) (finProdFinEquiv.symm a)) := by
          funext t
          have hi : Fin.init (q.2 + t • e5) = Fin.init q.2 := by
            ext k; have hne : k.castSucc ≠ Fin.last 5 := Fin.castSucc_ne_last k
            change q.2 k.castSucc + t * e5 k.castSucc = q.2 k.castSucc
            simp only [e5, Pi.single_eq_of_ne hne, mul_zero, add_zero]
          have h5 : (q.2 + t • e5) 5 = q.2 5 + t := by simp [e5]
          rw [hi, h5]
        have hd1 : HasDerivAt (fun t : ℂ => X q.1 (Fin.init q.2) (q.2 5 + t) (finProdFinEquiv.symm a))
            (k5PD (Fin.last 5) (fun w => X q.1 (Fin.init w) (w 5) (finProdFinEquiv.symm a)) q.2) 0 := by
          rw [← hline]
          have hl : HasDerivAt (fun t : ℂ => q.2 + t • e5) e5 0 := by
            have h1 := (hasDerivAt_const (0 : ℂ) q.2).add ((hasDerivAt_id (0 : ℂ)).smul_const e5)
            rw [zero_add, one_smul] at h1; exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
          have hfd : HasFDerivAt (fun w => X q.1 (Fin.init w) (w 5) (finProdFinEquiv.symm a))
              (fderiv ℂ (fun w => X q.1 (Fin.init w) (w 5) (finProdFinEquiv.symm a)) q.2) (q.2 + (0 : ℂ) • e5) := by
            rw [zero_smul, add_zero]; exact han.differentiableAt.hasFDerivAt
          exact (hfd.comp_hasDerivAt 0 hl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        have hd_ode := hR.2 (q.2 5) hq.2.2
        have hadd : HasDerivAt (fun t : ℂ => q.2 5 + t) 1 (0 : ℂ) := by
          have h := (hasDerivAt_const (0 : ℂ) (q.2 5)).add (hasDerivAt_id (0 : ℂ)); rw [zero_add] at h; exact h
        have hout : HasDerivAt (fun s : ℂ => X q.1 (Fin.init q.2) s (finProdFinEquiv.symm a))
            (launchRayField (Y q.1) (L.metric q.1) i (launchRayAngle (Fin.init q.2)) (X q.1 (Fin.init q.2) (q.2 5)) (finProdFinEquiv.symm a)) (q.2 5 + (0 : ℂ)) := by
          rw [add_zero]; exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (finProdFinEquiv.symm a)).hasFDerivAt.comp_hasDerivAt (q.2 5) hd_ode
        have hd2 := hout.comp (0 : ℂ) hadd; rw [mul_one] at hd2
        have heq := hd1.unique hd2
        have hang : launchRayAngle (Fin.init q.2) = ![q.2 2, q.2 4] := rfl
        rwa [hang] at heq
      have h1 := hone X₁ Y₁ L₁ hray.1 (d4c_an_slice_snd ((hu_an a).1 q hq))
      have h2 := hone X₂ Y₂ L₂ hray.2.1 (d4c_an_slice_snd ((hu_an a).2 q hq))
      have hrew1 : (fun idx => Fin.append q.2 (u₁ q) (Fin.natAdd 6 (finProdFinEquiv idx))) = X₁ q.1 (Fin.init q.2) (q.2 5) := by
        ext idx; rw [Fin.append_right]; dsimp only [u₁]; rw [Equiv.symm_apply_apply]
      have hrew2 : (fun idx => Fin.append q.2 (u₂ q) (Fin.natAdd 6 (finProdFinEquiv idx))) = X₂ q.1 (Fin.init q.2) (q.2 5) := by
        ext idx; rw [Fin.append_right]; dsimp only [u₂]; rw [Equiv.symm_apply_apply]
      have h2a : Fin.append q.2 (u₁ q) 2 = q.2 2 := Fin.append_left _ _ (2 : Fin 6)
      have h4a : Fin.append q.2 (u₁ q) 4 = q.2 4 := Fin.append_left _ _ (4 : Fin 6)
      have h2b : Fin.append q.2 (u₂ q) 2 = q.2 2 := Fin.append_left _ _ (2 : Fin 6)
      have h4b : Fin.append q.2 (u₂ q) 4 = q.2 4 := Fin.append_left _ _ (4 : Fin 6)
      dsimp only [W₁, W₂]; rw [hrew1, hrew2, h2a, h4a, h2b, h4b]; exact ⟨h1, h2⟩)
  rw [Nat.add_sub_cancel] at hu_jet
  have hS6_eq : insert (Fin.last 5) (k5NormalIdx.map ⟨Fin.castSucc, Fin.castSucc_injective 5⟩) = ({0, 1, 3, 5} : Finset (Fin 6)) := by
    ext s; fin_cases s <;> decide
  exact fun a => ⟨fun q hq => ((hu_an (finProdFinEquiv a)).1 q hq).congr (Eventually.of_forall fun p => by dsimp only [u₁]; rw [Equiv.symm_apply_apply]),
    fun q hq => ((hu_an (finProdFinEquiv a)).2 q hq).congr (Eventually.of_forall fun p => by dsimp only [u₂]; rw [Equiv.symm_apply_apply]),
    fun l hl => (hId 6 ({0, 1, 3, 5} : Finset (Fin 6)) W₆x hW₆xO).2.2.2.2.2.2.2.2.2.1 _ _ _
      (hS6_eq ▸ hu_jet (finProdFinEquiv a) l hl)
      fun w _ => d4c_ampTaylorCoeff_congr_eq (Eventually.of_forall fun ε => by dsimp only [u₁, u₂]; rw [Equiv.symm_apply_apply]) l⟩

private theorem d4c_step3a_stored_ray
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hAtMark : T_6_3_launch_label_at_mark_of_central_direction)
    (hRayEx : T_6_3_tr_launch_stored_ray_exists)
    (hRayEq : T_6_3_tr3_optics_ray_eq_on_stored_ray)
    (hOdeUniq : T_6_3_to4_ray_eq_on_ball_of_flow_type0)
    (hOnGr : T_6_3_to6_launch_on_graph_finite)
    (hSkyUnif : T_6_3_to7_launch_finite_sky_labels_uniform)
    {N d_X : ℕ}
    (P : GenerationPresentation) (Λ : ℂ) (D₁ D₂ : GenerationDomains)
    (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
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
      IsPrescribedAuxiliaryMetric D₁ (Y₁ ε) (L₁.metric ε) ∧
      IsStoredRayGeometry D₁ (Y₁ ε) (norm₁ ε) ∧
      IsLaunchFreshStoredOptics P D₁ (Y₁ ε) (norm₁ ε) (L₁.metric ε) ∧
      IsActualCentralStorage D₁ (Y₁ ε) (norm₁ ε) ∧
      IsPushedForwardSkies D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (norm₁ ε) ∧
      IsConjugateNormalizedOverlaps D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (norm₁ ε) ∧
      CentralDirectionStorage (Y₁ ε) ∧ CentralHitTimeStorage D₁ (Y₁ ε))
    (hEv₂ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
      IsLaunchChartNormalization P D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsPrescribedAuxiliaryMetric D₂ (Y₂ ε) (L₂.metric ε) ∧
      IsStoredRayGeometry D₂ (Y₂ ε) (norm₂ ε) ∧
      IsLaunchFreshStoredOptics P D₂ (Y₂ ε) (norm₂ ε) (L₂.metric ε) ∧
      IsActualCentralStorage D₂ (Y₂ ε) (norm₂ ε) ∧
      IsPushedForwardSkies D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsConjugateNormalizedOverlaps D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      CentralDirectionStorage (Y₂ ε) ∧ CentralHitTimeStorage D₂ (Y₂ ε))
    {rε_s δ_s R_s : ℝ} (hrε_s : 0 < rε_s) (hδ_s : 0 < δ_s) (h1R_s : 1 < R_s)
    (hStart : ∀ c : K5Chart,
      (∀ z ∈ k5Tube δ_s R_s, launchRayStart P (Y₁ 0) c z = launchRayStart P (Y₂ 0) c z) ∧
      (∀ z ∈ k5Tube δ_s R_s, z ∈ k5Sky → launchRayStart P (Y₁ 0) c z = 0) ∧
      ∀ a : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₁ u.1) c u.2 a) (ball 0 rε_s ×ˢ k5Tube δ_s R_s) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₂ u.1) c u.2 a) (ball 0 rε_s ×ˢ k5Tube δ_s R_s) ∧
        D4cJetEq k5NormalIdx (k5Tube δ_s R_s) N (d_X + N * (N + 1))
          (fun u => launchRayStart P (Y₁ u.1) c u.2 a) (fun u => launchRayStart P (Y₂ u.1) c u.2 a))
    {rε_f rPt_f R'_f : ℝ} (hrε_f : 0 < rε_f) (hrPt_f : 0 < rPt_f) (h1R'_f : 1 < R'_f)
    (hField : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_f) ∧ ‖w 4‖ < R'_f ∧ ‖w 5‖ < R'_f}
      ∀ (c : K5Chart) (a : Index),
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
          launchRayField (Y₁ u.1) (L₁.metric u.1) c ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a)
          (ball 0 rε_f ×ˢ U₆) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
          launchRayField (Y₂ u.1) (L₂.metric u.1) c ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a)
          (ball 0 rε_f ×ˢ U₆) ∧
        D4cJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N (d_X + N * (N + 1))
          (fun u => launchRayField (Y₁ u.1) (L₁.metric u.1) c ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a)
          (fun u => launchRayField (Y₂ u.1) (L₂.metric u.1) c ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a))
    (hAux0 : ∀ᶠ x : MPt in 𝓝 0, generationAuxMetric (Y₁ 0) (L₁.metric 0) x = generationAuxMetric (Y₂ 0) (L₂.metric 0) x)
    (hGraph0 : ∀ c : K5Chart, ∀ q : K5Dir, ‖q‖ ≤ 1 → ∀ᶠ w : MPt × K5Dir in 𝓝 ((0 : MPt), q), Y₁ 0 (.graph c) w = Y₂ 0 (.graph c) w)
    (i : K5Chart) (z₀ : P9Pt) (hz₀ : CompactModelSky z₀) :
    ∃ rε_x r_zx ρ_x : ℝ, ∃ X₁ X₂ : ℂ → P9Pt → ℂ → MPt,
      0 < rε_x ∧ 0 < r_zx ∧ 0 < ρ_x ∧ rε_x ≤ min rε_s rε_f ∧
      AnalyticAt ℂ (fun p : (ℂ × K5Dir) × MPt => launchRayField (Y₁ p.1.1) (L₁.metric p.1.1) i p.1.2 p.2) (((0 : ℂ), launchRayAngle z₀), (0 : MPt)) ∧
      AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => X₁ y.1 y.2.1 y.2.2) ((0 : ℂ), z₀, (0 : ℂ)) ∧
      (∀ u ∈ ball (0 : ℂ) rε_x ×ˢ ball z₀ r_zx,
        IsLaunchStoredRay P (Y₁ u.1) (L₁.metric u.1) i u.2 ρ_x (X₁ u.1 u.2) ∧
        IsLaunchStoredRay P (Y₂ u.1) (L₂.metric u.1) i u.2 ρ_x (X₂ u.1 u.2) ∧
        u.2 ∈ k5Tube δ_s R_s) ∧
      (∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
        IsLaunchStoredRay P (Y₁ y.1) (L₁.metric y.1) i y.2 ρ_x (X₁ y.1 y.2) ∧
        IsLaunchStoredRay P (Y₂ y.1) (L₂.metric y.1) i y.2 ρ_x (X₂ y.1 y.2) ∧
        (∀ x U, IsLaunchOpticsRay P (Y₁ y.1) (norm₁ y.1) (L₁.metric y.1) i y.2 x U → ∀ t ∈ U ∩ ball (0 : ℂ) ρ_x, x t = X₁ y.1 y.2 t) ∧
        (∀ x U, IsLaunchOpticsRay P (Y₂ y.1) (norm₂ y.1) (L₂.metric y.1) i y.2 x U → ∀ t ∈ U ∩ ball (0 : ℂ) ρ_x, x t = X₂ y.1 y.2 t)) ∧
      (let W₆ : Set (Fin 6 → ℂ) := {w | Fin.init w ∈ ball z₀ r_zx ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x};
        (∀ w ∈ W₆, X₁ 0 (Fin.init w) (w 5) = X₂ 0 (Fin.init w) (w 5)) ∧
        (∀ w ∈ W₆, (∀ s ∈ ({0, 1, 3, 5} : Finset (Fin 6)), w s = 0) → X₁ 0 (Fin.init w) (w 5) = 0) ∧
        ∀ a : Index,
          AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => X₁ q.1 (Fin.init q.2) (q.2 5) a) (ball 0 rε_x ×ˢ W₆) ∧
          AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => X₂ q.1 (Fin.init q.2) (q.2 5) a) (ball 0 rε_x ×ˢ W₆) ∧
          D4cJetEq ({0, 1, 3, 5} : Finset (Fin 6)) W₆ N d_X
            (fun q => X₁ q.1 (Fin.init q.2) (q.2 5) a) (fun q => X₂ q.1 (Fin.init q.2) (q.2 5) a)) := by
  let U₆f : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_f) ∧ ‖w 4‖ < R'_f ∧ ‖w 5‖ < R'_f}
  have hU₆fO : IsOpen U₆f := d4c_isOpen_U6 rPt_f R'_f
  have hz₀_s : z₀ ∈ k5Tube δ_s R_s := ⟨by rw [hz₀.1.1, norm_zero]; exact hδ_s, by rw [hz₀.1.2.1, norm_zero]; exact hδ_s,
    by rw [hz₀.1.2.2, norm_zero]; exact hδ_s, lt_of_le_of_lt hz₀.2.1 h1R_s, lt_of_le_of_lt hz₀.2.2 h1R_s⟩
  have hst10 : launchRayStart P (Y₁ 0) i z₀ = 0 := (hStart i).2.1 z₀ hz₀_s hz₀.1
  have hst20 : launchRayStart P (Y₂ 0) i z₀ = 0 := ((hStart i).1 z₀ hz₀_s).symm.trans hst10
  have hq0_le1 : ‖launchRayAngle z₀‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => by fin_cases k; exact hz₀.2.1; exact hz₀.2.2
  have hq0_lt1 : ‖launchRayAngle z₀‖ < D₁.directionRadius := lt_of_le_of_lt hq0_le1 hDom₁.2.1
  have hq0_lt2 : ‖launchRayAngle z₀‖ < D₂.directionRadius := lt_of_le_of_lt hq0_le1 hDom₂.2.1
  -- Analyticity of `launchRayField` at `((0, launchRayAngle z₀), 0)`
  let toF6 : ((ℂ × K5Dir) × MPt) → ℂ × (Fin 6 → ℂ) := fun p => (p.1.1, Fin.append (d4cPointEquiv.symm p.2) p.1.2)
  have htoF6_an : ∀ p, AnalyticAt ℂ toF6 p := fun p =>
    (d4c_an_comp_of analyticAt_fst analyticAt_fst).prod (d4c_an_pi fun s => Fin.addCases (m := 4) (n := 2)
      (fun k => by
        have e : (fun q : (ℂ × K5Dir) × MPt => (toF6 q).2 (Fin.castAdd 2 k)) = fun q => q.2 (finProdFinEquiv.symm k) :=
          funext fun q => by rw [show (toF6 q).2 (Fin.castAdd 2 k) = d4cPointEquiv.symm q.2 k from Fin.append_left _ _ k, d4c_pointEquiv_symm_apply]
        rw [e]; exact d4c_an_comp_of analyticAt_snd (d4c_an_proj _ p.2))
      (fun b => by
        have e : (fun q : (ℂ × K5Dir) × MPt => (toF6 q).2 (Fin.natAdd 4 b)) = fun q => q.1.2 b :=
          funext fun q => Fin.append_right _ _ b
        rw [e]; exact d4c_an_comp_of (d4c_an_comp_of analyticAt_fst analyticAt_snd) (d4c_an_proj b p.1.2)) s)
  have hp0_mem : toF6 (((0 : ℂ), launchRayAngle z₀), (0 : MPt)) ∈ ball (0 : ℂ) rε_f ×ˢ U₆f :=
    ⟨Metric.mem_ball_self hrε_f, ⟨fun k => by simp [toF6, Fin.append_left, hrPt_f],
      by change ‖Fin.append (d4cPointEquiv.symm (0 : MPt)) (launchRayAngle z₀) (Fin.natAdd 4 (0 : Fin 2))‖ < R'_f; rw [Fin.append_right]; exact lt_of_le_of_lt hz₀.2.1 h1R'_f,
      by change ‖Fin.append (d4cPointEquiv.symm (0 : MPt)) (launchRayAngle z₀) (Fin.natAdd 4 (1 : Fin 2))‖ < R'_f; rw [Fin.append_right]; exact lt_of_le_of_lt hz₀.2.2 h1R'_f⟩⟩
  have hF1_an0 : AnalyticAt ℂ (fun p : (ℂ × K5Dir) × MPt => launchRayField (Y₁ p.1.1) (L₁.metric p.1.1) i p.1.2 p.2) (((0 : ℂ), launchRayAngle z₀), (0 : MPt)) :=
    d4c_an_pi fun a => (d4c_an_comp_of (htoF6_an _) ((hField i a).1 _ hp0_mem)).congr (Eventually.of_forall fun p => by
      dsimp only [toF6]
      have hx : (fun idx => Fin.append (d4cPointEquiv.symm p.2) p.1.2 (Fin.castAdd 2 (finProdFinEquiv idx))) = p.2 := by
        ext idx; simp [Fin.append_left, d4c_pointEquiv_symm_apply]
      have hq : ![Fin.append (d4cPointEquiv.symm p.2) p.1.2 4, Fin.append (d4cPointEquiv.symm p.2) p.1.2 5] = p.1.2 := by
        ext b; fin_cases b
        · change Fin.append (d4cPointEquiv.symm p.2) p.1.2 (Fin.natAdd 4 (0 : Fin 2)) = p.1.2 0; exact Fin.append_right _ _ (0 : Fin 2)
        · change Fin.append (d4cPointEquiv.symm p.2) p.1.2 (Fin.natAdd 4 (1 : Fin 2)) = p.1.2 1; exact Fin.append_right _ _ (1 : Fin 2)
      rw [hx, hq])
  have hF2_an0 : AnalyticAt ℂ (fun p : (ℂ × K5Dir) × MPt => launchRayField (Y₂ p.1.1) (L₂.metric p.1.1) i p.1.2 p.2) (((0 : ℂ), launchRayAngle z₀), (0 : MPt)) :=
    d4c_an_pi fun a => (d4c_an_comp_of (htoF6_an _) ((hField i a).2.1 _ hp0_mem)).congr (Eventually.of_forall fun p => by
      dsimp only [toF6]
      have hx : (fun idx => Fin.append (d4cPointEquiv.symm p.2) p.1.2 (Fin.castAdd 2 (finProdFinEquiv idx))) = p.2 := by
        ext idx; simp [Fin.append_left, d4c_pointEquiv_symm_apply]
      have hq : ![Fin.append (d4cPointEquiv.symm p.2) p.1.2 4, Fin.append (d4cPointEquiv.symm p.2) p.1.2 5] = p.1.2 := by
        ext b; fin_cases b
        · change Fin.append (d4cPointEquiv.symm p.2) p.1.2 (Fin.natAdd 4 (0 : Fin 2)) = p.1.2 0; exact Fin.append_right _ _ (0 : Fin 2)
        · change Fin.append (d4cPointEquiv.symm p.2) p.1.2 (Fin.natAdd 4 (1 : Fin 2)) = p.1.2 1; exact Fin.append_right _ _ (1 : Fin 2)
      rw [hx, hq])
  have hSt1_an0 : AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (Y₁ v.1) i v.2) (0, z₀) :=
    d4c_an_pi fun a => ((hStart i).2.2 a).1 (0, z₀) ⟨Metric.mem_ball_self hrε_s, hz₀_s⟩
  have hSt2_an0 : AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (Y₂ v.1) i v.2) (0, z₀) :=
    d4c_an_pi fun a => ((hStart i).2.2 a).2.1 (0, z₀) ⟨Metric.mem_ball_self hrε_s, hz₀_s⟩
  obtain ⟨ρ₁, X₁, hρ₁, hX₁_ray, hX₁_an⟩ := hRayEx (by rw [hst10]; exact hF1_an0) hSt1_an0
  obtain ⟨ρ₂, X₂, hρ₂, hX₂_ray, hX₂_an⟩ := hRayEx (by rw [hst20]; exact hF2_an0) hSt2_an0
  -- Identify optical rays with stored rays via `hRayEq`
  have hAt1 := hAtMark P D₁ Y₁ (norm₁ 0) Λ (L₁.metric 0) (A₁.frame 0) (A₁.geodesic 0) (A₁.parallelTractor 0)
    A₁.ambientRadius A₁.chartRadius A₁.velocityBound A₁.timeRadius
    (hLT₁.1.self_of_nhds).1 (hLT₁.1.self_of_nhds).2.2 hDom₁ (hEv₁.self_of_nhds).2.1 hCen₁ (hEv₁.self_of_nhds).2.2.2.1
    hAn₁ (hEv₁.self_of_nhds).2.2.2.2.2.2.2.2.1
  have hAt2 := hAtMark P D₂ Y₂ (norm₂ 0) Λ (L₂.metric 0) (A₂.frame 0) (A₂.geodesic 0) (A₂.parallelTractor 0)
    A₂.ambientRadius A₂.chartRadius A₂.velocityBound A₂.timeRadius
    (hLT₂.1.self_of_nhds).1 (hLT₂.1.self_of_nhds).2.2 hDom₂ (hEv₂.self_of_nhds).2.1 hCen₂ (hEv₂.self_of_nhds).2.2.2.1
    hAn₂ (hEv₂.self_of_nhds).2.2.2.2.2.2.2.2.1
  have hOn1 := hOnGr hLT₁ hDom₁ hCen₁ (hEv₁.self_of_nhds).2.2.2.1 hAn₁ hEv₁ i (hAt1 i) hz₀
  have hOn2 := hOnGr hLT₂ hDom₂ hCen₂ (hEv₂.self_of_nhds).2.2.2.1 hAn₂ hEv₂ i (hAt2 i) hz₀
  have hK1_1 := hSkyUnif hDom₁ hLT₁ hEv₁
    (d4c_an_pi fun a => d4c_an_evaluation hAn₁ true a
      (d4c_core_sub_parent hDom₁ (.evaluation true a) ((hDom₁.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₁.1)).1 true a))).continuousAt
    hCen₁.2.1
  have hK1_2 := hSkyUnif hDom₂ hLT₂ hEv₂
    (d4c_an_pi fun a => d4c_an_evaluation hAn₂ true a
      (d4c_core_sub_parent hDom₂ (.evaluation true a) ((hDom₂.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₂.1)).1 true a))).continuousAt
    hCen₂.2.1
  have hGr1_an : AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y₁ v.1 (.graph i) v.2) ((0 : ℂ), ((0 : MPt), launchRayAngle z₀)) :=
    d4c_an_graph hAn₁ i (d4c_core_sub_parent hDom₁ (.graph i) ((hDom₁.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₁.1)).2.2 i _ hq0_lt1).1)
  have hGr2_an : AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y₂ v.1 (.graph i) v.2) ((0 : ℂ), ((0 : MPt), launchRayAngle z₀)) :=
    d4c_an_graph hAn₂ i (d4c_core_sub_parent hDom₂ (.graph i) ((hDom₂.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₂.1)).2.2 i _ hq0_lt2).1)
  have hW1_an : ∀ s : Fin 2, AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y₁ v.1 (.graphDirectionInverse i s) v.2) ((0 : ℂ), ((0 : MPt), launchRayAngle z₀)) := fun s =>
    d4c_an_graphDirectionInverse hAn₁ i s (d4c_core_sub_parent hDom₁ (.graphDirectionInverse i s) (((hDom₁.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₁.1)).2.2 i _ hq0_lt1).2.2 s))
  have hW2_an : ∀ s : Fin 2, AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y₂ v.1 (.graphDirectionInverse i s) v.2) ((0 : ℂ), ((0 : MPt), launchRayAngle z₀)) := fun s =>
    d4c_an_graphDirectionInverse hAn₂ i s (d4c_core_sub_parent hDom₂ (.graphDirectionInverse i s) (((hDom₂.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₂.1)).2.2 i _ hq0_lt2).2.2 s))
  have hId1 := hRayEq i (hEv₁.mono fun _ h => ⟨h.2.1, h.2.2.2.1, h.2.2.1⟩) hDom₁.1 hq0_lt1
    (by have h := hSt1_an0.continuousAt.tendsto; rwa [hst10] at h) hGr1_an hW1_an (hAt1 i) hOn1 hK1_1 hF1_an0 hρ₁ hX₁_ray
  have hId2 := hRayEq i (hEv₂.mono fun _ h => ⟨h.2.1, h.2.2.2.1, h.2.2.1⟩) hDom₂.1 hq0_lt2
    (by have h := hSt2_an0.continuousAt.tendsto; rwa [hst20] at h) hGr2_an hW2_an (hAt2 i) hOn2 hK1_2 hF2_an0 hρ₂ hX₂_ray
  -- Flat slice `ε = 0`: `launchRayField (Y₁ 0) = launchRayField (Y₂ 0)` near `(0, launchRayAngle z₀)` → `X₁ 0 = X₂ 0` by `hOdeUniq`!
  have hV0_eq : ∀ᶠ p : K5Dir × MPt in 𝓝 (launchRayAngle z₀, (0 : MPt)),
      launchRayField (Y₁ 0) (L₁.metric 0) i p.1 p.2 = launchRayField (Y₂ 0) (L₂.metric 0) i p.1 p.2 := by
    have haux : ∀ᶠ p : K5Dir × MPt in 𝓝 (launchRayAngle z₀, (0 : MPt)), generationAuxMetric (Y₁ 0) (L₁.metric 0) p.2 = generationAuxMetric (Y₂ 0) (L₂.metric 0) p.2 := (continuous_snd.continuousAt (x := (launchRayAngle z₀, (0 : MPt)))).eventually hAux0
    have hgr := ((continuous_snd.prodMk continuous_fst).continuousAt (x := (launchRayAngle z₀, (0 : MPt)))).eventually
      (hGraph0 i (launchRayAngle z₀) hq0_le1).eventually_nhds
    filter_upwards [haux, hgr] with p hp_aux hp_gr
    unfold launchRayField; rw [hp_aux]; congr 1; ext k
    have hslice : (fun y : MPt => Y₁ 0 (.graph i) (y, p.1)) =ᶠ[𝓝 p.2] (fun y : MPt => Y₂ 0 (.graph i) (y, p.1)) :=
      ((continuous_id.prodMk continuous_const).continuousAt (x := p.2)).eventually hp_gr
    rw [hslice.fderiv_eq]
  -- Pick small box `rε₁, r_z₁, ρ₁'` where `X₁, X₂` are analytic, stay in `ball 0 rPt_f`, solve ODEs, AND `X₁ 0 = X₂ 0`!
  have hX1_00 : X₁ 0 z₀ 0 = 0 := (hX₁_ray.self_of_nhds).1.trans hst10
  have hX2_00 : X₂ 0 z₀ 0 = 0 := (hX₂_ray.self_of_nhds).1.trans hst20
  have hX1_an0 := hX₁_an 0 (Metric.mem_ball_self hρ₁)
  have hX2_an0 := hX₂_an 0 (Metric.mem_ball_self hρ₂)
  have hLip : ∃ K : NNReal, ∃ W_lip : Set (K5Dir × MPt), W_lip ∈ 𝓝 (launchRayAngle z₀, (0 : MPt)) ∧
      ∀ (q : K5Dir) (x₁ x₂ : MPt), (q, x₁) ∈ W_lip → (q, x₂) ∈ W_lip →
        dist (launchRayField (Y₁ 0) (L₁.metric 0) i q x₁) (launchRayField (Y₁ 0) (L₁.metric 0) i q x₂) ≤
          (K : ℝ) * dist x₁ x₂ := by
    have hmap : AnalyticAt ℂ (fun p : K5Dir × MPt => (((0 : ℂ), p.1), p.2)) (launchRayAngle z₀, (0 : MPt)) :=
      ((analyticAt_const (v := (0 : ℂ))).prod analyticAt_fst).prod analyticAt_snd
    have hF0_an : AnalyticAt ℂ (fun p : K5Dir × MPt => launchRayField (Y₁ 0) (L₁.metric 0) i p.1 p.2) (launchRayAngle z₀, (0 : MPt)) :=
      d4c_an_comp_of hmap hF1_an0
    obtain ⟨K, W_lip, hW, hL⟩ := hF0_an.hasStrictFDerivAt.exists_lipschitzOnWith
    refine ⟨K, W_lip, hW, fun q x₁ x₂ hp₁ hp₂ => ?_⟩
    have h := hL.dist_le_mul (q, x₁) hp₁ (q, x₂) hp₂
    have hd : dist (q, x₁) (q, x₂) = dist x₁ x₂ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    rwa [hd] at h
  obtain ⟨K_lip, W_lip, hW_lip, hLip_bd⟩ := hLip
  have hBox3_ev : ∀ᶠ p : ℂ × P9Pt × ℂ in 𝓝 ((0 : ℂ), z₀, (0 : ℂ)),
      AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => X₁ y.1 y.2.1 y.2.2) p ∧
      AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => X₂ y.1 y.2.1 y.2.2) p ∧
      ‖X₁ p.1 p.2.1 p.2.2‖ < rPt_f ∧ ‖X₂ p.1 p.2.1 p.2.2‖ < rPt_f ∧
      (launchRayAngle p.2.1, X₁ 0 p.2.1 p.2.2) ∈ W_lip ∧
      (launchRayAngle p.2.1, X₂ 0 p.2.1 p.2.2) ∈ W_lip ∧
      launchRayField (Y₁ 0) (L₁.metric 0) i (launchRayAngle p.2.1) (X₂ 0 p.2.1 p.2.2) =
        launchRayField (Y₂ 0) (L₂.metric 0) i (launchRayAngle p.2.1) (X₂ 0 p.2.1 p.2.2) ∧
      ‖p.2.1 2‖ < R'_f ∧ ‖p.2.1 4‖ < R'_f := by
    have hA_cont : Continuous launchRayAngle := continuous_pi fun k => by fin_cases k; exact continuous_apply 2; exact continuous_apply 4
    have h1 := hX1_an0.eventually_analyticAt.and hX2_an0.eventually_analyticAt
    have h2 : ∀ᶠ p : ℂ × P9Pt × ℂ in 𝓝 ((0 : ℂ), z₀, (0 : ℂ)), ‖X₁ p.1 p.2.1 p.2.2‖ < rPt_f :=
      (continuous_norm.continuousAt.comp hX1_an0.continuousAt).eventually
        (isOpen_lt continuous_id continuous_const |>.mem_nhds (by dsimp; rw [hX1_00, norm_zero]; exact hrPt_f))
    have h3 : ∀ᶠ p : ℂ × P9Pt × ℂ in 𝓝 ((0 : ℂ), z₀, (0 : ℂ)), ‖X₂ p.1 p.2.1 p.2.2‖ < rPt_f :=
      (continuous_norm.continuousAt.comp hX2_an0.continuousAt).eventually
        (isOpen_lt continuous_id continuous_const |>.mem_nhds (by dsimp; rw [hX2_00, norm_zero]; exact hrPt_f))
    have h0snd : ContinuousAt (fun p : ℂ × P9Pt × ℂ => ((0 : ℂ), p.2)) ((0 : ℂ), z₀, (0 : ℂ)) :=
      continuousAt_const.prodMk continuousAt_snd
    have hX10_c : ContinuousAt (fun p : ℂ × P9Pt × ℂ => X₁ 0 p.2.1 p.2.2) ((0 : ℂ), z₀, (0 : ℂ)) :=
      ContinuousAt.comp (g := fun y : ℂ × P9Pt × ℂ => X₁ y.1 y.2.1 y.2.2) (f := fun p : ℂ × P9Pt × ℂ => ((0 : ℂ), p.2))
        hX1_an0.continuousAt h0snd
    have hX20_c : ContinuousAt (fun p : ℂ × P9Pt × ℂ => X₂ 0 p.2.1 p.2.2) ((0 : ℂ), z₀, (0 : ℂ)) :=
      ContinuousAt.comp (g := fun y : ℂ × P9Pt × ℂ => X₂ y.1 y.2.1 y.2.2) (f := fun p : ℂ × P9Pt × ℂ => ((0 : ℂ), p.2))
        hX2_an0.continuousAt h0snd
    have hq_c : ContinuousAt (fun p : ℂ × P9Pt × ℂ => launchRayAngle p.2.1) ((0 : ℂ), z₀, (0 : ℂ)) :=
      (hA_cont.comp (continuous_fst.comp continuous_snd)).continuousAt
    have h4 : ∀ᶠ p : ℂ × P9Pt × ℂ in 𝓝 ((0 : ℂ), z₀, (0 : ℂ)), (launchRayAngle p.2.1, X₁ 0 p.2.1 p.2.2) ∈ W_lip :=
      (hq_c.prodMk hX10_c).tendsto.eventually (by dsimp only; rw [hX1_00]; exact hW_lip)
    have h5 : ∀ᶠ p : ℂ × P9Pt × ℂ in 𝓝 ((0 : ℂ), z₀, (0 : ℂ)), (launchRayAngle p.2.1, X₂ 0 p.2.1 p.2.2) ∈ W_lip :=
      (hq_c.prodMk hX20_c).tendsto.eventually (by dsimp only; rw [hX2_00]; exact hW_lip)
    have h6 : ∀ᶠ p : ℂ × P9Pt × ℂ in 𝓝 ((0 : ℂ), z₀, (0 : ℂ)),
        launchRayField (Y₁ 0) (L₁.metric 0) i (launchRayAngle p.2.1) (X₂ 0 p.2.1 p.2.2) =
          launchRayField (Y₂ 0) (L₂.metric 0) i (launchRayAngle p.2.1) (X₂ 0 p.2.1 p.2.2) :=
      (hq_c.prodMk hX20_c).tendsto.eventually (by dsimp only; rw [hX2_00]; exact hV0_eq)
    have h7 : ∀ᶠ p : ℂ × P9Pt × ℂ in 𝓝 ((0 : ℂ), z₀, (0 : ℂ)), ‖p.2.1 2‖ < R'_f ∧ ‖p.2.1 4‖ < R'_f :=
      ((continuous_norm.comp ((continuous_apply (2 : Fin 5) : Continuous fun z : P9Pt => z 2).comp (continuous_fst.comp continuous_snd))).continuousAt (x := ((0 : ℂ), z₀, (0 : ℂ)))).eventually
        (isOpen_lt continuous_id continuous_const |>.mem_nhds (lt_of_le_of_lt hz₀.2.1 h1R'_f)) |>.and
      (((continuous_norm.comp ((continuous_apply (4 : Fin 5) : Continuous fun z : P9Pt => z 4).comp (continuous_fst.comp continuous_snd))).continuousAt (x := ((0 : ℂ), z₀, (0 : ℂ)))).eventually
        (isOpen_lt continuous_id continuous_const |>.mem_nhds (lt_of_le_of_lt hz₀.2.2 h1R'_f)))
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with p ha hb hc hd he hf hg
    exact ⟨ha.1, ha.2, hb, hc, hd, he, hf, hg.1, hg.2⟩
  obtain ⟨r3, hr3, hB3⟩ := Metric.eventually_nhds_iff_ball.mp hBox3_ev
  obtain ⟨r_ray, hr_ray, hB_ray⟩ := Metric.eventually_nhds_iff_ball.mp
    (hX₁_ray.and (hX₂_ray.and (continuous_snd.continuousAt.preimage_mem_nhds ((d4c_isOpen_k5Tube δ_s R_s).mem_nhds hz₀_s))))
  let rε_x : ℝ := min r3 (min r_ray (min rε_s rε_f))
  let r_zx : ℝ := min r3 r_ray
  let ρ_x : ℝ := min r3 (min ρ₁ ρ₂)
  have hrε_x : 0 < rε_x := lt_min hr3 (lt_min hr_ray (lt_min hrε_s hrε_f))
  have hr_zx : 0 < r_zx := lt_min hr3 hr_ray
  have hρ_x : 0 < ρ_x := lt_min hr3 (lt_min hρ₁ hρ₂)
  have hRayOn : ∀ u ∈ ball (0 : ℂ) rε_x ×ˢ ball z₀ r_zx,
      IsLaunchStoredRay P (Y₁ u.1) (L₁.metric u.1) i u.2 ρ_x (X₁ u.1 u.2) ∧
      IsLaunchStoredRay P (Y₂ u.1) (L₂.metric u.1) i u.2 ρ_x (X₂ u.1 u.2) ∧
      u.2 ∈ k5Tube δ_s R_s := fun u hu => by
    have hray := hB_ray u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (le_trans (min_le_right _ _) (min_le_left _ _)), lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (min_le_right _ _)⟩)
    exact ⟨⟨hray.1.1, fun t ht => hray.1.2 t (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) ht)⟩,
      ⟨hray.2.1.1, fun t ht => hray.2.1.2 t (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) ht)⟩,
      hray.2.2⟩
  have hX0_eq : ∀ z ∈ ball z₀ r_zx, ∀ u ∈ ball (0 : ℂ) ρ_x, X₁ 0 z u = X₂ 0 z u :=
    d4c_step3a_ode_flat hOdeUniq P Y₁ Y₂ L₁ L₂ i z₀ X₁ X₂ hLip_bd (hStart i).1
      (fun z hz => hRayOn (0, z) ⟨Metric.mem_ball_self hrε_x, hz⟩)
      (fun z hz t ht => by
        have hb := hB3 ((0 : ℂ), z, t) (by
          rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, dist_self]
          exact max_lt hr3 (max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))
            (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _))))
        exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1⟩)
  have hX_jet_a := d4c_step3a_ode_jet hCalc hEng hId (d_X := d_X) P Y₁ Y₂ L₁ L₂ i z₀ X₁ X₂
    hrε_x hρ_x (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    (hStart i).2.1 (fun a => ((hStart i).2.2 a).2.2) (hField i) hRayOn
    (fun q hq => by
      have hb := hB3 (q.1, Fin.init q.2, q.2 5) (by
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (min_le_left _ _))
          (max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hq.2.1) (min_le_left _ _))
            (lt_of_lt_of_le (Metric.mem_ball.mp hq.2.2) (min_le_left _ _))))
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2⟩)
    hX0_eq
  refine ⟨rε_x, r_zx, ρ_x, X₁, X₂, hrε_x, hr_zx, hρ_x, le_trans (min_le_right _ _) (min_le_right _ _),
    hF1_an0, hX1_an0, hRayOn, ?_, ?_⟩
  · filter_upwards [hX₁_ray, hX₂_ray, hId1, hId2] with y h1 h2 hi1 hi2
    exact ⟨⟨h1.1, fun t ht => h1.2 t (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) ht)⟩,
      ⟨h2.1, fun t ht => h2.2 t (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) ht)⟩,
      fun x U hopt t ht => hi1 x U hopt ⟨ht.1, Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) ht.2⟩,
      fun x U hopt t ht => hi2 x U hopt ⟨ht.1, Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) ht.2⟩⟩
  · dsimp only
    exact ⟨fun w hw => hX0_eq (Fin.init w) hw.1 (w 5) hw.2,
      fun w hw hw0 => by
        have hsky : Fin.init w ∈ k5Sky := ⟨hw0 0 (by decide), hw0 1 (by decide), hw0 3 (by decide)⟩
        have hw5 : w 5 = 0 := hw0 5 (by decide)
        have hray := hRayOn (0, Fin.init w) ⟨Metric.mem_ball_self hrε_x, hw.1⟩
        rw [hw5, hray.1.1, (hStart i).2.1 _ hray.2.2 hsky],
      hX_jet_a⟩

private theorem d4c_step3b_target_jet
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus) (hTrunc : T_6_jet_coeff_trunc_formula) (hBasic : T_5_jet_coeff_basic)
    {N d_X d_τ : ℕ} (hD_tau : d_τ + N * (N + 1) ≤ d_X)
    (P : GenerationPresentation) (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (i j : K5Chart) (z₀ : P9Pt) (idx₀ : Index)
    {rε_s δ_s R_s rε_ht r_z_ht : ℝ}
    (hrε_ht : 0 < rε_ht) (hrε_ht_s : rε_ht ≤ rε_s)
    (hStartJ_an1 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₁ u.1) j u.2 idx₀) (ball 0 rε_s ×ˢ k5Tube δ_s R_s))
    (hStartJ_an2 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₂ u.1) j u.2 idx₀) (ball 0 rε_s ×ˢ k5Tube δ_s R_s))
    (hStartJ_jet : D4cJetEq k5NormalIdx (k5Tube δ_s R_s) N (d_X + N * (N + 1) + N)
      (fun u => launchRayStart P (Y₁ u.1) j u.2 idx₀) (fun u => launchRayStart P (Y₂ u.1) j u.2 idx₀))
    {U_c : Set P9Pt} (hU_cO : IsOpen U_c)
    (hContJet : ∀ q : Fin 5, ContactNormalJetEq N (d_τ + N * (N + 1) + N) U_c
      (fun z => jetTrunc N (fun ε => Y₁ ε (.contact i j q) z))
      (fun z => jetTrunc N (fun ε => Y₂ ε (.contact i j q) z)))
    (hContAn : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.contact i j q) u.2) (ball 0 rε_ht ×ˢ ball z₀ r_z_ht) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.contact i j q) u.2) (ball 0 rε_ht ×ˢ ball z₀ r_z_ht))
    (hContMem : ∀ u ∈ ball (0 : ℂ) rε_ht ×ˢ ball z₀ r_z_ht,
      storedPoint (Y₁ u.1) i j u.2 ∈ k5Tube δ_s R_s ∧ storedPoint (Y₂ u.1) i j u.2 ∈ k5Tube δ_s R_s)
    (hSubUc : ball z₀ r_z_ht ⊆ U_c)
    (hCont0 : ∀ z ∈ ball z₀ r_z_ht, storedPoint (Y₁ 0) i j z = storedPoint (Y₂ 0) i j z)
    (hContSky : ∀ z ∈ ball z₀ r_z_ht, z ∈ k5Sky → storedPoint (Y₁ 0) i j z ∈ k5Sky) :
    AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₁ u.1) j (storedPoint (Y₁ u.1) i j u.2) idx₀) (ball 0 rε_ht ×ˢ ball z₀ r_z_ht) ∧
    AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₂ u.1) j (storedPoint (Y₂ u.1) i j u.2) idx₀) (ball 0 rε_ht ×ˢ ball z₀ r_z_ht) ∧
    D4cJetEq k5NormalIdx (ball z₀ r_z_ht) N (d_τ + N * (N + 1))
      (fun u => launchRayStart P (Y₁ u.1) j (storedPoint (Y₁ u.1) i j u.2) idx₀)
      (fun u => launchRayStart P (Y₂ u.1) j (storedPoint (Y₂ u.1) i j u.2) idx₀) := by
  have hCont_jet_b : ∀ q : Fin 5, D4cJetEq k5NormalIdx (ball z₀ r_z_ht) N (d_τ + N * (N + 1) + N)
      (fun u => Y₁ u.1 (.contact i j q) u.2) (fun u => Y₂ u.1 (.contact i j q) u.2) := fun q l hl => by
    have hres := d4c_ideal_restrict hId hU_cO isOpen_ball hSubUc (hContJet q l hl)
    refine (hId 5 k5NormalIdx (ball z₀ r_z_ht) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ hres fun z hz => ?_
    have ha1 := d4c_an_slice_fst ((hContAn q).1 (0, z) ⟨Metric.mem_ball_self hrε_ht, hz⟩)
    have ha2 := d4c_an_slice_fst ((hContAn q).2 (0, z) ⟨Metric.mem_ball_self hrε_ht, hz⟩)
    rw [d4c_jetCoeff_sub hBasic N _ _ l, hTrunc N _ l, hTrunc N _ l]; simp only [hl, ↓reduceIte]
    exact (d4c_ampTaylorCoeff_sub_lin ha1 ha2 l).symm
  have hR_comp := hEng.2.2.1.2 5 5 k5NormalIdx k5NormalIdx (ball z₀ r_z_ht) (k5Tube δ_s R_s) rε_ht N (d_τ + N * (N + 1) + N)
    (fun u => storedPoint (Y₁ u.1) i j u.2) (fun u => storedPoint (Y₂ u.1) i j u.2)
    (fun q => launchRayStart P (Y₁ q.1) j q.2 idx₀) (fun q => launchRayStart P (Y₂ q.1) j q.2 idx₀)
    isOpen_ball (d4c_isOpen_k5Tube δ_s R_s) hrε_ht (Nat.le_add_left N _)
    (fun q => (hContAn q).1) (fun q => (hContAn q).2) hContMem hCont0
    (fun z hz hz0 s hs => by
      have hsky : z ∈ k5Sky := ⟨hz0 0 (by decide), hz0 1 (by decide), hz0 3 (by decide)⟩
      have hφs := hContSky z hz hsky
      fin_cases s <;> simp [k5NormalIdx] at hs
      · exact hφs.1
      · exact hφs.2.1
      · exact hφs.2.2)
    hCont_jet_b
    (hStartJ_an1.mono (Set.prod_mono (Metric.ball_subset_ball hrε_ht_s) Subset.rfl))
    (hStartJ_an2.mono (Set.prod_mono (Metric.ball_subset_ball hrε_ht_s) Subset.rfl))
    (d4c_jet_mono hCalc (d4c_isOpen_k5Tube δ_s R_s) (d₁ := d_τ + N * (N + 1) + N) (by omega) hStartJ_jet)
  rw [Nat.add_sub_cancel] at hR_comp
  exact ⟨fun u hu => d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun q => (hContAn q).1 u hu))
      (hStartJ_an1 (u.1, storedPoint (Y₁ u.1) i j u.2) ⟨Metric.ball_subset_ball hrε_ht_s hu.1, (hContMem u hu).1⟩),
    fun u hu => d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun q => (hContAn q).2 u hu))
      (hStartJ_an2 (u.1, storedPoint (Y₂ u.1) i j u.2) ⟨Metric.ball_subset_ball hrε_ht_s hu.1, (hContMem u hu).2⟩),
    hR_comp⟩

private theorem d4c_step3b_hitTime_jet
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {N d_X d_τ : ℕ} (hD_tau : d_τ + N * (N + 1) ≤ d_X)
    (P : GenerationPresentation) (Y₁ Y₂ : ℂ → StoredRayTuple ℂ) (L₁ : FiniteSourceMetricLift)
    (X₁ X₂ : ℂ → P9Pt → ℂ → MPt) (R₁ R₂ : ℂ × P9Pt → ℂ)
    (i j : K5Chart) (z₀ : P9Pt) (idx₀ : Index)
    {rε_x r_zx ρ_x rε_ht r_z_ht : ℝ}
    (hrε_ht : 0 < rε_ht) (hrε_ht_x : rε_ht ≤ rε_x) (hr_z_le : r_z_ht ≤ r_zx)
    (hR_an1 : AnalyticOnNhd ℂ R₁ (ball 0 rε_ht ×ˢ ball z₀ r_z_ht))
    (hR_an2 : AnalyticOnNhd ℂ R₂ (ball 0 rε_ht ×ˢ ball z₀ r_z_ht))
    (hR_comp : D4cJetEq k5NormalIdx (ball z₀ r_z_ht) N (d_τ + N * (N + 1)) R₁ R₂)
    (hX_an1 : AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => X₁ q.1 (Fin.init q.2) (q.2 5) idx₀)
      (ball 0 rε_x ×ˢ {w : Fin 6 → ℂ | Fin.init w ∈ ball z₀ r_zx ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x}))
    (hX_an2 : AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => X₂ q.1 (Fin.init q.2) (q.2 5) idx₀)
      (ball 0 rε_x ×ˢ {w : Fin 6 → ℂ | Fin.init w ∈ ball z₀ r_zx ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x}))
    (hX_jet : D4cJetEq ({0, 1, 3, 5} : Finset (Fin 6))
      {w : Fin 6 → ℂ | Fin.init w ∈ ball z₀ r_zx ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x} N d_X
      (fun q => X₁ q.1 (Fin.init q.2) (q.2 5) idx₀) (fun q => X₂ q.1 (Fin.init q.2) (q.2 5) idx₀))
    (hRay1_0 : ∀ z ∈ ball z₀ r_z_ht, IsLaunchStoredRay P (Y₁ 0) (L₁.metric 0) i z ρ_x (X₁ 0 z))
    (hτ_an1 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.hitTime i j) u.2) (ball 0 rε_ht ×ˢ ball z₀ r_z_ht))
    (hτ_an2 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.hitTime i j) u.2) (ball 0 rε_ht ×ˢ ball z₀ r_z_ht))
    (hτ_mem : ∀ u ∈ ball (0 : ℂ) rε_ht ×ˢ ball z₀ r_z_ht,
      Y₁ u.1 (.hitTime i j) u.2 ∈ ball (0 : ℂ) ρ_x ∧ Y₂ u.1 (.hitTime i j) u.2 ∈ ball (0 : ℂ) ρ_x)
    (hτ_eq_R : ∀ u ∈ ball (0 : ℂ) rε_ht ×ˢ ball z₀ r_z_ht,
      X₁ u.1 u.2 (Y₁ u.1 (.hitTime i j) u.2) idx₀ = R₁ u ∧ X₂ u.1 u.2 (Y₂ u.1 (.hitTime i j) u.2) idx₀ = R₂ u)
    (hτ_0 : ∀ z ∈ ball z₀ r_z_ht, Y₁ 0 (.hitTime i j) z = Y₂ 0 (.hitTime i j) z)
    (hτ_sky : ∀ z ∈ ball z₀ r_z_ht, z ∈ k5Sky → Y₁ 0 (.hitTime i j) z = 0)
    (hNe0 : ∀ z ∈ ball z₀ r_z_ht,
      launchRayField (Y₁ 0) (L₁.metric 0) i (launchRayAngle z) (X₁ 0 z (Y₁ 0 (.hitTime i j) z)) idx₀ ≠ 0) :
    D4cJetEq k5NormalIdx (ball z₀ r_z_ht) N d_τ
      (fun u => Y₁ u.1 (.hitTime i j) u.2) (fun u => Y₂ u.1 (.hitTime i j) u.2) := by
  let W₆x : Set (Fin 6 → ℂ) := {w | Fin.init w ∈ ball z₀ r_zx ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x}
  let V₆ : Set (Fin 6 → ℂ) := {w | Fin.init w ∈ ball z₀ r_z_ht ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x}
  have hW₆xO : IsOpen W₆x := d4c_isOpen_W6 z₀ r_zx ρ_x
  have hV₆O : IsOpen V₆ := d4c_isOpen_W6 z₀ r_z_ht ρ_x
  have hV₆_sub : V₆ ⊆ W₆x := fun w hw => ⟨Metric.ball_subset_ball hr_z_le hw.1, hw.2⟩
  let T₆ : Finset (Fin 6) := {0, 1, 3, 5}
  have hinit_an : ∀ k : Fin 5, AnalyticOnNhd ℂ (fun w : Fin 6 → ℂ => Fin.init w k) V₆ := fun k w _ => d4c_an_proj k.castSucc w
  have hR_lift1 : AnalyticOnNhd ℂ (fun p : ℂ × (Fin 6 → ℂ) => R₁ (p.1, Fin.init p.2)) (ball 0 rε_ht ×ˢ V₆) :=
    fun p hp => d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun k => d4c_an_comp_of analyticAt_snd (d4c_an_proj k.castSucc p.2)))
      (hR_an1 (p.1, Fin.init p.2) ⟨hp.1, hp.2.1⟩)
  have hR_lift2 : AnalyticOnNhd ℂ (fun p : ℂ × (Fin 6 → ℂ) => R₂ (p.1, Fin.init p.2)) (ball 0 rε_ht ×ˢ V₆) :=
    fun p hp => d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun k => d4c_an_comp_of analyticAt_snd (d4c_an_proj k.castSucc p.2)))
      (hR_an2 (p.1, Fin.init p.2) ⟨hp.1, hp.2.1⟩)
  have hX_lift1 : AnalyticOnNhd ℂ (fun p : ℂ × (Fin 6 → ℂ) => X₁ p.1 (Fin.init p.2) (p.2 5) idx₀) (ball 0 rε_ht ×ˢ V₆) :=
    fun p hp => hX_an1 p ⟨Metric.ball_subset_ball hrε_ht_x hp.1, hV₆_sub hp.2⟩
  have hX_lift2 : AnalyticOnNhd ℂ (fun p : ℂ × (Fin 6 → ℂ) => X₂ p.1 (Fin.init p.2) (p.2 5) idx₀) (ball 0 rε_ht ×ˢ V₆) :=
    fun p hp => hX_an2 p ⟨Metric.ball_subset_ball hrε_ht_x hp.1, hV₆_sub hp.2⟩
  let F₁ : ℂ × (Fin 6 → ℂ) → (Fin 1 → ℂ) := fun p _ => X₁ p.1 (Fin.init p.2) (p.2 5) idx₀ - R₁ (p.1, Fin.init p.2)
  let F₂ : ℂ × (Fin 6 → ℂ) → (Fin 1 → ℂ) := fun p _ => X₂ p.1 (Fin.init p.2) (p.2 5) idx₀ - R₂ (p.1, Fin.init p.2)
  have hF_an1 : ∀ a : Fin 1, AnalyticOnNhd ℂ (fun p => F₁ p a) (ball 0 rε_ht ×ˢ V₆) := fun _ p hp => d4c_an_sub (hX_lift1 p hp) (hR_lift1 p hp)
  have hF_an2 : ∀ a : Fin 1, AnalyticOnNhd ℂ (fun p => F₂ p a) (ball 0 rε_ht ×ˢ V₆) := fun _ p hp => d4c_an_sub (hX_lift2 p hp) (hR_lift2 p hp)
  have hX_jV : D4cJetEq T₆ V₆ N (d_τ + N * (N + 1))
      (fun p => X₁ p.1 (Fin.init p.2) (p.2 5) idx₀) (fun p => X₂ p.1 (Fin.init p.2) (p.2 5) idx₀) :=
    d4c_jet_restrict hId hW₆xO hV₆O hV₆_sub (d4c_jet_mono hCalc hW₆xO (d₁ := d_τ + N * (N + 1)) hD_tau hX_jet)
  have hR_jV : D4cJetEq T₆ V₆ N (d_τ + N * (N + 1))
      (fun p => R₁ (p.1, Fin.init p.2)) (fun p => R₂ (p.1, Fin.init p.2)) := fun l hl =>
    hEng.2.2.1.1 6 5 T₆ k5NormalIdx V₆ (ball z₀ r_z_ht) Fin.init _ _ hV₆O isOpen_ball hinit_an
      (fun _ hw => hw.1) (fun w _ hw0 s hs => by fin_cases s <;> simp [k5NormalIdx] at hs <;> [exact hw0 0 (by decide); exact hw0 1 (by decide); exact hw0 3 (by decide)])
      (hR_comp l hl)
  have hF_j : ∀ a : Fin 1, D4cJetEq T₆ V₆ N (d_τ + N * (N + 1)) (fun p => F₁ p a) (fun p => F₂ p a) := fun _ =>
    ((hEng.1 6 T₆ V₆ rε_ht N (d_τ + N * (N + 1)) hV₆O hrε_ht).1 _ _ _ _ hX_lift1 hX_lift2 hR_lift1 hR_lift2 hX_jV hR_jV).2.1
  let y₁ : ℂ × P9Pt → (Fin 1 → ℂ) := fun u _ => Y₁ u.1 (.hitTime i j) u.2
  let y₂ : ℂ × P9Pt → (Fin 1 → ℂ) := fun u _ => Y₂ u.1 (.hitTime i j) u.2
  have hApp_eq : ∀ (z : P9Pt) (y : Fin 1 → ℂ),
      Fin.init (Fin.append z y) = z ∧ Fin.append z y (Fin.last 5) = y 0 := fun z y =>
    ⟨by ext k; exact Fin.append_left z y k, Fin.append_right z y (0 : Fin 1)⟩
  have hτ_raw := hEng.2.2.2.1 5 1 k5NormalIdx T₆ (ball z₀ r_z_ht) V₆ rε_ht N (d_τ + N * (N + 1)) F₁ F₂ y₁ y₂
    isOpen_ball hV₆O hrε_ht (Nat.le_add_left _ _)
    hF_an1 hF_an2 hF_j (fun _ => hτ_an1) (fun _ => hτ_an2)
    (fun u hu => ⟨⟨by rw [(hApp_eq u.2 (y₁ u)).1]; exact hu.2, by rw [(hApp_eq u.2 (y₁ u)).2]; exact (hτ_mem u hu).1⟩,
      ⟨by rw [(hApp_eq u.2 (y₂ u)).1]; exact hu.2, by rw [(hApp_eq u.2 (y₂ u)).2]; exact (hτ_mem u hu).2⟩⟩)
    (fun z hz => by ext _; exact hτ_0 z hz)
    (fun z hz hz0 s hs => by
      have hsky : z ∈ k5Sky := ⟨hz0 0 (by decide), hz0 1 (by decide), hz0 3 (by decide)⟩
      have hτ0 : Y₁ 0 (.hitTime i j) z = 0 := hτ_sky z hz hsky
      fin_cases s <;> simp [T₆] at hs
      · exact (Fin.append_left z (y₁ (0, z)) (0 : Fin 5)).trans (hz0 0 (by decide))
      · exact (Fin.append_left z (y₁ (0, z)) (1 : Fin 5)).trans (hz0 1 (by decide))
      · exact (Fin.append_left z (y₁ (0, z)) (3 : Fin 5)).trans (hz0 3 (by decide))
      · exact (Fin.append_right z (y₁ (0, z)) (0 : Fin 1)).trans hτ0)
    (fun u hu => by
      ext _; dsimp only [F₁, F₂]
      have ha1 := hApp_eq u.2 (y₁ u); have ha2 := hApp_eq u.2 (y₂ u)
      change X₁ u.1 (Fin.init (Fin.append u.2 (y₁ u))) (Fin.append u.2 (y₁ u) (Fin.last 5)) idx₀ - R₁ (u.1, Fin.init (Fin.append u.2 (y₁ u))) =
        X₂ u.1 (Fin.init (Fin.append u.2 (y₂ u))) (Fin.append u.2 (y₂ u) (Fin.last 5)) idx₀ - R₂ (u.1, Fin.init (Fin.append u.2 (y₂ u)))
      rw [ha1.1, ha1.2, ha2.1, ha2.2]; dsimp only [y₁, y₂]
      rw [(hτ_eq_R u hu).1, (hτ_eq_R u hu).2, sub_self, sub_self])
    (fun z hz => by
      rw [Matrix.det_fin_one]
      let w₀ : Fin 6 → ℂ := Fin.append z (y₁ (0, z))
      have hw₀V : w₀ ∈ V₆ := ⟨by dsimp only [w₀]; rw [(hApp_eq z (y₁ (0, z))).1]; exact hz,
        by dsimp only [w₀]; rw [(hApp_eq z (y₁ (0, z))).2]; exact (hτ_mem (0, z) ⟨Metric.mem_ball_self hrε_ht, hz⟩).1⟩
      have hray := hRay1_0 z hz
      have hpd_eq : k5PD (Fin.natAdd 5 (0 : Fin 1)) (fun w => F₁ (0, w) 0) w₀ =
          launchRayField (Y₁ 0) (L₁.metric 0) i (launchRayAngle z) (X₁ 0 z (Y₁ 0 (.hitTime i j) z)) idx₀ := by
        let e5 : Fin 6 → ℂ := Pi.single (Fin.last 5) (1 : ℂ)
        have hline : (fun t : ℂ => F₁ (0, w₀ + t • e5) 0) = fun t : ℂ => X₁ 0 z (Y₁ 0 (.hitTime i j) z + t) idx₀ - R₁ (0, z) := by
          funext t
          have hi : Fin.init (w₀ + t • e5) = z := by
            ext k; have hne5 : k.castSucc ≠ Fin.last 5 := Fin.castSucc_ne_last k
            change w₀ k.castSucc + t * e5 k.castSucc = z k
            simp only [e5, Pi.single_eq_of_ne hne5, mul_zero, add_zero, w₀]
            exact Fin.append_left z (y₁ (0, z)) k
          have h5 : (w₀ + t • e5) 5 = Y₁ 0 (.hitTime i j) z + t := by
            change w₀ (Fin.last 5) + t * e5 (Fin.last 5) = Y₁ 0 (.hitTime i j) z + t
            simp only [e5, Pi.single_eq_same, mul_one, w₀]
            rw [(hApp_eq z (y₁ (0, z))).2]
          dsimp only [F₁]; rw [hi, h5]
        have hd1 : HasDerivAt (fun t : ℂ => F₁ (0, w₀ + t • e5) 0) (k5PD (Fin.natAdd 5 (0 : Fin 1)) (fun w => F₁ (0, w) 0) w₀) 0 := by
          have hl : HasDerivAt (fun t : ℂ => w₀ + t • e5) e5 0 := by
            have h := (hasDerivAt_const (0 : ℂ) w₀).add ((hasDerivAt_id (0 : ℂ)).smul_const e5)
            rw [zero_add, one_smul] at h; exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
          have hfd : HasFDerivAt (fun w => F₁ (0, w) 0) (fderiv ℂ (fun w => F₁ (0, w) 0) w₀) (w₀ + (0 : ℂ) • e5) := by
            rw [zero_smul, add_zero]
            exact (d4c_an_slice_snd (hF_an1 0 (0, w₀) ⟨Metric.mem_ball_self hrε_ht, hw₀V⟩)).differentiableAt.hasFDerivAt
          exact (hfd.comp_hasDerivAt 0 hl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        have hd_ode := hray.2 (Y₁ 0 (.hitTime i j) z) (hτ_mem (0, z) ⟨Metric.mem_ball_self hrε_ht, hz⟩).1
        have hd_proj := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) idx₀).hasFDerivAt.comp_hasDerivAt _ hd_ode
        have hadd : HasDerivAt (fun t : ℂ => Y₁ 0 (.hitTime i j) z + t) 1 (0 : ℂ) := by
          have h := (hasDerivAt_const (0 : ℂ) (Y₁ 0 (.hitTime i j) z)).add (hasDerivAt_id (0 : ℂ)); rw [zero_add] at h; exact h
        have hd_proj' : HasDerivAt (fun s : ℂ => X₁ 0 z s idx₀) (launchRayField (Y₁ 0) (L₁.metric 0) i (launchRayAngle z) (X₁ 0 z (Y₁ 0 (.hitTime i j) z)) idx₀) (Y₁ 0 (.hitTime i j) z + 0) := by
          rw [add_zero]; exact hd_proj
        have hd2 := (hd_proj'.comp (0 : ℂ) hadd).sub (hasDerivAt_const (0 : ℂ) (R₁ (0, z)))
        rw [mul_one, sub_zero] at hd2
        rw [hline] at hd1; exact hd1.unique hd2
      change k5PD (Fin.natAdd 5 (0 : Fin 1)) (fun w => F₁ (0, w) 0) w₀ ≠ 0
      rw [hpd_eq]; exact hNe0 z hz) 0
  rw [Nat.add_sub_cancel] at hτ_raw
  exact hτ_raw

private theorem d4c_step3_stored_ray_and_hitTime
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus) (hTrunc : T_6_jet_coeff_trunc_formula) (hBasic : T_5_jet_coeff_basic)
    (hSkyB : T_4_2_sky_branch) (hSkyLoc : T_4_2_sky_local)
    (hCenRead : T_4_2_central_sky_branch_readout) (hCenVal : T_4_2_central_sky_branch_value)
    (hCenAng : T_6_3_central_stored_angle_on_direction_ball)
    (hSeed : T_6_3_launch_seed_of_central_direction)
    (hAtMark : T_6_3_launch_label_at_mark_of_central_direction)
    (hRayEx : T_6_3_tr_launch_stored_ray_exists)
    (hRayEq : T_6_3_tr3_optics_ray_eq_on_stored_ray)
    (hOdeUniq : T_6_3_to4_ray_eq_on_ball_of_flow_type0)
    (hOnGr : T_6_3_to6_launch_on_graph_finite)
    (hSkyUnif : T_6_3_to7_launch_finite_sky_labels_uniform)
    {N d_X d_τ : ℕ} (hD_tau : d_τ + N * (N + 1) ≤ d_X)
    (P : GenerationPresentation) (Λ : ℂ) (D₁ D₂ : GenerationDomains)
    (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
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
      IsPrescribedAuxiliaryMetric D₁ (Y₁ ε) (L₁.metric ε) ∧
      IsStoredRayGeometry D₁ (Y₁ ε) (norm₁ ε) ∧
      IsLaunchFreshStoredOptics P D₁ (Y₁ ε) (norm₁ ε) (L₁.metric ε) ∧
      IsActualCentralStorage D₁ (Y₁ ε) (norm₁ ε) ∧
      IsPushedForwardSkies D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (norm₁ ε) ∧
      IsConjugateNormalizedOverlaps D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (norm₁ ε) ∧
      CentralDirectionStorage (Y₁ ε) ∧ CentralHitTimeStorage D₁ (Y₁ ε))
    (hEv₂ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
      IsLaunchChartNormalization P D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsPrescribedAuxiliaryMetric D₂ (Y₂ ε) (L₂.metric ε) ∧
      IsStoredRayGeometry D₂ (Y₂ ε) (norm₂ ε) ∧
      IsLaunchFreshStoredOptics P D₂ (Y₂ ε) (norm₂ ε) (L₂.metric ε) ∧
      IsActualCentralStorage D₂ (Y₂ ε) (norm₂ ε) ∧
      IsPushedForwardSkies D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsConjugateNormalizedOverlaps D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      CentralDirectionStorage (Y₂ ε) ∧ CentralHitTimeStorage D₂ (Y₂ ε))
    (hMetFlat0 : L₁.metric 0 0 = FixedTangent.metric ∧ L₂.metric 0 0 = FixedTangent.metric)
    {rε_s δ_s R_s : ℝ} (hrε_s : 0 < rε_s) (hδ_s : 0 < δ_s) (h1R_s : 1 < R_s)
    (hStart : ∀ (k : K5Chart),
      (∀ z ∈ k5Tube δ_s R_s, launchRayStart P (Y₁ 0) k z = launchRayStart P (Y₂ 0) k z) ∧
      (∀ z ∈ k5Tube δ_s R_s, z ∈ k5Sky → launchRayStart P (Y₁ 0) k z = 0) ∧
      ∀ (a : Index),
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₁ u.1) k u.2 a) (ball 0 rε_s ×ˢ k5Tube δ_s R_s) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₂ u.1) k u.2 a) (ball 0 rε_s ×ˢ k5Tube δ_s R_s) ∧
        D4cJetEq k5NormalIdx (k5Tube δ_s R_s) N (d_X + N * (N + 1) + N)
          (fun u => launchRayStart P (Y₁ u.1) k u.2 a) (fun u => launchRayStart P (Y₂ u.1) k u.2 a))
    {rε_f rPt_f R'_f : ℝ} (hrε_f : 0 < rε_f) (hrPt_f : 0 < rPt_f) (h1R'_f : 1 < R'_f)
    (hField : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_f) ∧ ‖w 4‖ < R'_f ∧ ‖w 5‖ < R'_f}
      ∀ (k : K5Chart) (a : Index),
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
          launchRayField (Y₁ u.1) (L₁.metric u.1) k ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a)
          (ball 0 rε_f ×ˢ U₆) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
          launchRayField (Y₂ u.1) (L₂.metric u.1) k ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a)
          (ball 0 rε_f ×ˢ U₆) ∧
        D4cJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N (d_X + N * (N + 1))
          (fun u => launchRayField (Y₁ u.1) (L₁.metric u.1) k ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a)
          (fun u => launchRayField (Y₂ u.1) (L₂.metric u.1) k ![u.2 4, u.2 5] (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) a))
    (hAux0 : ∀ᶠ x : MPt in 𝓝 (0 : MPt), generationAuxMetric (Y₁ 0) (L₁.metric 0) x = generationAuxMetric (Y₂ 0) (L₂.metric 0) x)
    (hGraph0 : ∀ (k : K5Chart) (q₀ : K5Dir), ‖q₀‖ ≤ 1 →
      ∀ᶠ w : MPt × K5Dir in 𝓝 ((0 : MPt), q₀), Y₁ 0 (.graph k) w = Y₂ 0 (.graph k) w)
    (i j : K5Chart) (z₀ : P9Pt) (hz₀ : CompactModelSkyOverlap i j z₀)
    {U_c : Set P9Pt} (hU_cO : IsOpen U_c) (hz₀_c : z₀ ∈ U_c)
    (hContJet : ∀ q : Fin 5, ContactNormalJetEq N (d_τ + N * (N + 1) + N) U_c
      (fun z => jetTrunc N (fun ε => Y₁ ε (.contact i j q) z))
      (fun z => jetTrunc N (fun ε => Y₂ ε (.contact i j q) z)))
    (hCont0 : ∀ q : Fin 5, ∀ᶠ z in 𝓝 z₀, Y₁ 0 (.contact i j q) z = Y₂ 0 (.contact i j q) z)
    (hOv1 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), u.2 ∈ (norm₁ u.1).2.1 i j)
    (hOv2 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), u.2 ∈ (norm₂ u.1).2.1 i j) :
    ∃ (rε r_z ρ_u : ℝ) (X₁ X₂ : ℂ → P9Pt → ℂ → MPt),
      0 < rε ∧ 0 < r_z ∧ 0 < ρ_u ∧
      (∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
        IsLaunchStoredRay P (Y₁ y.1) (L₁.metric y.1) i y.2 ρ_u (X₁ y.1 y.2) ∧
        IsLaunchStoredRay P (Y₂ y.1) (L₂.metric y.1) i y.2 ρ_u (X₂ y.1 y.2) ∧
        (∀ (x : ℂ → MPt) (U : Set ℂ), IsLaunchOpticsRay P (Y₁ y.1) (norm₁ y.1) (L₁.metric y.1) i y.2 x U →
          Set.EqOn x (X₁ y.1 y.2) (U ∩ ball (0 : ℂ) ρ_u)) ∧
        (∀ (x : ℂ → MPt) (U : Set ℂ), IsLaunchOpticsRay P (Y₂ y.1) (norm₂ y.1) (L₂.metric y.1) i y.2 x U →
          Set.EqOn x (X₂ y.1 y.2) (U ∩ ball (0 : ℂ) ρ_u))) ∧
      (let W₆ : Set (Fin 6 → ℂ) := {w | Fin.init w ∈ ball z₀ r_z ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_u};
        (∀ w ∈ W₆, X₁ 0 (Fin.init w) (w 5) = X₂ 0 (Fin.init w) (w 5)) ∧
        (∀ w ∈ W₆, (∀ s ∈ ({0, 1, 3, 5} : Finset (Fin 6)), w s = 0) → X₁ 0 (Fin.init w) (w 5) = 0) ∧
        ∀ a : Index,
          AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => X₁ q.1 (Fin.init q.2) (q.2 5) a) (ball 0 rε ×ˢ W₆) ∧
          AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => X₂ q.1 (Fin.init q.2) (q.2 5) a) (ball 0 rε ×ˢ W₆) ∧
          D4cJetEq ({0, 1, 3, 5} : Finset (Fin 6)) W₆ N d_X
            (fun q => X₁ q.1 (Fin.init q.2) (q.2 5) a) (fun q => X₂ q.1 (Fin.init q.2) (q.2 5) a)) ∧
      (∀ z ∈ ball z₀ r_z, Y₁ 0 (.hitTime i j) z = Y₂ 0 (.hitTime i j) z) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.hitTime i j) u.2) (ball 0 rε ×ˢ ball z₀ r_z) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.hitTime i j) u.2) (ball 0 rε ×ˢ ball z₀ r_z) ∧
      D4cJetEq k5NormalIdx (ball z₀ r_z) N d_τ
        (fun u => Y₁ u.1 (.hitTime i j) u.2) (fun u => Y₂ u.1 (.hitTime i j) u.2) := by
  have hz₀_s : z₀ ∈ k5Tube δ_s R_s := ⟨by rw [hz₀.1.1.1, norm_zero]; exact hδ_s, by rw [hz₀.1.1.2.1, norm_zero]; exact hδ_s,
    by rw [hz₀.1.1.2.2, norm_zero]; exact hδ_s, lt_of_le_of_lt hz₀.1.2.1 h1R_s, lt_of_le_of_lt hz₀.1.2.2 h1R_s⟩
  have htz₀_s : k5Transition i j z₀ ∈ k5Tube δ_s R_s := ⟨by rw [hz₀.2.2.1.1, norm_zero]; exact hδ_s, by rw [hz₀.2.2.1.2.1, norm_zero]; exact hδ_s,
    by rw [hz₀.2.2.1.2.2, norm_zero]; exact hδ_s, lt_of_le_of_lt hz₀.2.2.2.1 h1R_s, lt_of_le_of_lt hz₀.2.2.2.2 h1R_s⟩
  have hst10 : launchRayStart P (Y₁ 0) i z₀ = 0 := (hStart i).2.1 z₀ hz₀_s hz₀.1.1
  have hst20 : launchRayStart P (Y₂ 0) i z₀ = 0 := ((hStart i).1 z₀ hz₀_s).symm.trans hst10
  have hq0_le1 : ‖launchRayAngle z₀‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => by fin_cases k; exact hz₀.1.2.1; exact hz₀.1.2.2
  have hSt1_an0 : AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (Y₁ v.1) i v.2) (0, z₀) :=
    d4c_an_pi fun a => ((hStart i).2.2 a).1 (0, z₀) ⟨Metric.mem_ball_self hrε_s, hz₀_s⟩
  have hSt2_an0 : AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (Y₂ v.1) i v.2) (0, z₀) :=
    d4c_an_pi fun a => ((hStart i).2.2 a).2.1 (0, z₀) ⟨Metric.mem_ball_self hrε_s, hz₀_s⟩
  obtain ⟨rε_x, r_zx, ρ_x, X₁, X₂, hrε_x, hr_zx, hρ_x, hrε_x_le, hF1_an0, hX1_an0, hX_ray_on, hX_ray_ev, hX_jet_raw⟩ :=
    d4c_step3a_stored_ray hCalc hEng hId hAtMark hRayEx hRayEq hOdeUniq hOnGr hSkyUnif
      P Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂ hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂
      hrε_s hδ_s h1R_s (fun c => ⟨(hStart c).1, (hStart c).2.1, fun a => ⟨((hStart c).2.2 a).1, ((hStart c).2.2 a).2.1,
        d4c_jet_mono hCalc (d4c_isOpen_k5Tube δ_s R_s) (by omega) ((hStart c).2.2 a).2.2⟩⟩)
      hrε_f hrPt_f h1R'_f hField hAux0 hGraph0 i z₀ hz₀.1
  let W₆x : Set (Fin 6 → ℂ) := {w | Fin.init w ∈ ball z₀ r_zx ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x}
  have hW₆xO : IsOpen W₆x := d4c_isOpen_W6 z₀ r_zx ρ_x
  have hX0_eq : ∀ z ∈ ball z₀ r_zx, ∀ u ∈ ball (0 : ℂ) ρ_x, X₁ 0 z u = X₂ 0 z u := fun z hz u hu => by
    have h := hX_jet_raw.1 (Fin.snoc (α := fun _ => ℂ) z u) ⟨by rw [Fin.init_snoc]; exact hz, by rw [Fin.snoc_last]; exact hu⟩
    rwa [Fin.init_snoc, show Fin.snoc (α := fun _ => ℂ) z u (5 : Fin 6) = u from Fin.snoc_last _ _] at h
  have hX1_00 : X₁ 0 z₀ 0 = 0 := (hX_ray_on (0, z₀) ⟨Metric.mem_ball_self hrε_x, Metric.mem_ball_self hr_zx⟩).1.1.trans hst10
  have hId1 := hX_ray_ev.mono fun _ h => h.2.2.1
  have hId2 := hX_ray_ev.mono fun _ h => h.2.2.2
  -- Now solve `X_k(ε, z, τ_k) idx₀ - launchRayStart_j(ε, φ_k(ε, z)) idx₀ = 0` for `τ_k = .hitTime i j` via Engine Clause 4!
  have hVne0 : launchRayField (Y₁ 0) (L₁.metric 0) i (launchRayAngle z₀) 0 ≠ 0 :=
    d4c_launchRayField_ne_zero hSkyB hSkyLoc hCenRead hCenVal hCenAng hSeed P Λ D₁ L₁ A₁ norm₁ Y₁
      hDom₁ hLT₁ hCen₁ hAn₁ ⟨(hEv₁.self_of_nhds).1, (hEv₁.self_of_nhds).2.1, (hEv₁.self_of_nhds).2.2.1,
        (hEv₁.self_of_nhds).2.2.2.1, (hEv₁.self_of_nhds).2.2.2.2.2.2.2.2.1⟩ hMetFlat0.1 i (launchRayAngle z₀) hq0_le1
  have hex_idx : ∃ idx₀ : Index, launchRayField (Y₁ 0) (L₁.metric 0) i (launchRayAngle z₀) 0 idx₀ ≠ 0 := by
    by_contra hall; exact hVne0 (funext fun idx => Classical.byContradiction fun hne => hall ⟨idx, hne⟩)
  obtain ⟨idx₀, hidx₀⟩ := hex_idx
  -- Build target `R_k(ε, z) = launchRayStart P (Y_k ε) j (storedPoint (Y_k ε) i j z) idx₀` near `(0, z₀)`
  have hτ_an0 : AnalyticAt ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.hitTime i j) u.2) (0, z₀) ∧
      AnalyticAt ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.hitTime i j) u.2) (0, z₀) :=
    ⟨d4c_an_hitTime hAn₁ i j (d4c_core_sub_parent hDom₁ (.hitTime i j) ((hEv₁.self_of_nhds).2.2.2.1.2.2.1 i j (hCen₁.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀)).1)),
     d4c_an_hitTime hAn₂ i j (d4c_core_sub_parent hDom₂ (.hitTime i j) ((hEv₂.self_of_nhds).2.2.2.1.2.2.1 i j (hCen₂.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)).1))⟩
  have hτ0_val : Y₁ 0 (.hitTime i j) z₀ = 0 ∧ Y₂ 0 (.hitTime i j) z₀ = 0 :=
    ⟨(hEv₁.self_of_nhds).2.2.2.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀),
     (hEv₂.self_of_nhds).2.2.2.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)⟩
  have hφ_an0 : ∀ q : Fin 5, AnalyticAt ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.contact i j q) u.2) (0, z₀) ∧
      AnalyticAt ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.contact i j q) u.2) (0, z₀) := fun q =>
    ⟨d4c_an_contact hAn₁ i j q (d4c_core_sub_parent hDom₁ (.contact i j q) ((hEv₁.self_of_nhds).2.2.2.1.2.1 i j q (hCen₁.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀)).1).1),
     d4c_an_contact hAn₂ i j q (d4c_core_sub_parent hDom₂ (.contact i j q) ((hEv₂.self_of_nhds).2.2.2.1.2.1 i j q (hCen₂.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)).1).1)⟩
  have hφ10 : storedPoint (Y₁ 0) i j z₀ = k5Transition i j z₀ := by
    have hO := (hCen₁.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀))
    exact ((hEv₁.self_of_nhds).2.2.2.1.2.2.2.2.2.2.2.2.2 i j z₀ hO.1).1.symm.trans hO.2
  have hφ20 : storedPoint (Y₂ 0) i j z₀ = k5Transition i j z₀ := by
    have hO := (hCen₂.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀))
    exact ((hEv₂.self_of_nhds).2.2.2.1.2.2.2.2.2.2.2.2.2 i j z₀ hO.1).1.symm.trans hO.2
  -- Fresh-optics hit equation `X_k(ε, z, τ_k(ε, z)) = launchRayStart P (Y_k ε) j (storedPoint (Y_k ε) i j z)` near `(0, z₀)`!
  have hHitEq1 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      X₁ u.1 u.2 (Y₁ u.1 (.hitTime i j) u.2) = launchRayStart P (Y₁ u.1) j (storedPoint (Y₁ u.1) i j u.2) := by
    have hst_j0 : launchRayStart P (Y₁ 0) j (storedPoint (Y₁ 0) i j z₀) = 0 := by
      rw [hφ10]; exact (hStart j).2.1 _ htz₀_s hz₀.2.2.1
    have hst_j_c : ContinuousAt (fun u : ℂ × P9Pt => launchRayStart P (Y₁ u.1) j (storedPoint (Y₁ u.1) i j u.2)) (0, z₀) :=
      ((d4c_an_pi fun a => ((hStart j).2.2 a).1 (0, k5Transition i j z₀) ⟨Metric.mem_ball_self hrε_s, htz₀_s⟩).continuousAt).comp_of_eq
        (continuousAt_fst.prodMk (d4c_an_pi fun q => (hφ_an0 q).1).continuousAt) (Prod.ext rfl hφ10)
    have hlt1 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ‖launchRayStart P (Y₁ u.1) i u.2‖ < D₁.pointRadius / 2 :=
      (continuous_norm.continuousAt.comp hSt1_an0.continuousAt).eventually
        (isOpen_lt continuous_id continuous_const |>.mem_nhds (by dsimp; rw [hst10, norm_zero]; exact half_pos hDom₁.1))
    have hlt2 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ‖launchRayStart P (Y₁ u.1) j (storedPoint (Y₁ u.1) i j u.2)‖ < D₁.pointRadius / 2 :=
      (continuous_norm.continuousAt.comp hst_j_c).eventually
        (isOpen_lt continuous_id continuous_const |>.mem_nhds (by dsimp; rw [hst_j0, norm_zero]; exact half_pos hDom₁.1))
    have hτ_b : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), Y₁ u.1 (.hitTime i j) u.2 ∈ ball (0 : ℂ) ρ_x :=
      hτ_an0.1.continuousAt.preimage_mem_nhds ((isOpen_ball (x := (0 : ℂ)) (ε := ρ_x)).mem_nhds (by rw [hτ0_val.1]; exact Metric.mem_ball_self hρ_x))
    filter_upwards [continuous_fst.continuousAt.eventually hEv₁, hOv1, hId1, hlt1, hlt2, hτ_b] with u he ho hid hl1 hl2 hτb
    obtain ⟨A, B, x, w, e, f, U, G, F, unit, si, sj, htsg, hτU, -, hFund, hx0, hxτ, hode, -, -, -, -, -, -, -, -, hconf⟩ :=
      he.2.2.2.2.1 i j u.2 ho
    have hφeq : (norm₁ u.1).2.2.1 i j u.2 = storedPoint (Y₁ u.1) i j u.2 := (he.2.2.2.1.2.2.2.2.2.2.2.2.2 i j u.2 ho).1
    obtain ⟨hcvx, hin⟩ := hconf hl1 (by rw [hφeq]; exact hl2)
    have hx0' : x 0 = launchRayStart P (Y₁ u.1) i u.2 := by
      unfold launchRayStart; rw [← hx0]; exact ((he.2.1.2.2 (x 0) (hin 0 hFund.2.1)).1).symm
    have hxτ' : x (Y₁ u.1 (.hitTime i j) u.2) = launchRayStart P (Y₁ u.1) j (storedPoint (Y₁ u.1) i j u.2) := by
      unfold launchRayStart; rw [← hφeq, ← hxτ]; exact ((he.2.1.2.2 (x _) (hin _ hτU)).1).symm
    have hopt : IsLaunchOpticsRay P (Y₁ u.1) (norm₁ u.1) (L₁.metric u.1) i u.2 x U :=
      ⟨A, B, w, e, f, G, htsg, hFund.2.1, hcvx, hx0', hode⟩
    rw [← hid x U hopt _ ⟨hτU, hτb⟩, hxτ']
  have hHitEq2 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      X₂ u.1 u.2 (Y₂ u.1 (.hitTime i j) u.2) = launchRayStart P (Y₂ u.1) j (storedPoint (Y₂ u.1) i j u.2) := by
    have hst_j0 : launchRayStart P (Y₂ 0) j (storedPoint (Y₂ 0) i j z₀) = 0 := by
      rw [hφ20]; exact ((hStart j).1 _ htz₀_s).symm.trans ((hStart j).2.1 _ htz₀_s hz₀.2.2.1)
    have hst_j_c : ContinuousAt (fun u : ℂ × P9Pt => launchRayStart P (Y₂ u.1) j (storedPoint (Y₂ u.1) i j u.2)) (0, z₀) :=
      ((d4c_an_pi fun a => ((hStart j).2.2 a).2.1 (0, k5Transition i j z₀) ⟨Metric.mem_ball_self hrε_s, htz₀_s⟩).continuousAt).comp_of_eq
        (continuousAt_fst.prodMk (d4c_an_pi fun q => (hφ_an0 q).2).continuousAt) (Prod.ext rfl hφ20)
    have hlt1 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ‖launchRayStart P (Y₂ u.1) i u.2‖ < D₂.pointRadius / 2 :=
      (continuous_norm.continuousAt.comp hSt2_an0.continuousAt).eventually
        (isOpen_lt continuous_id continuous_const |>.mem_nhds (by dsimp; rw [hst20, norm_zero]; exact half_pos hDom₂.1))
    have hlt2 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ‖launchRayStart P (Y₂ u.1) j (storedPoint (Y₂ u.1) i j u.2)‖ < D₂.pointRadius / 2 :=
      (continuous_norm.continuousAt.comp hst_j_c).eventually
        (isOpen_lt continuous_id continuous_const |>.mem_nhds (by dsimp; rw [hst_j0, norm_zero]; exact half_pos hDom₂.1))
    have hτ_b : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), Y₂ u.1 (.hitTime i j) u.2 ∈ ball (0 : ℂ) ρ_x :=
      hτ_an0.2.continuousAt.preimage_mem_nhds ((isOpen_ball (x := (0 : ℂ)) (ε := ρ_x)).mem_nhds (by rw [hτ0_val.2]; exact Metric.mem_ball_self hρ_x))
    filter_upwards [continuous_fst.continuousAt.eventually hEv₂, hOv2, hId2, hlt1, hlt2, hτ_b] with u he ho hid hl1 hl2 hτb
    obtain ⟨A, B, x, w, e, f, U, G, F, unit, si, sj, htsg, hτU, -, hFund, hx0, hxτ, hode, -, -, -, -, -, -, -, -, hconf⟩ :=
      he.2.2.2.2.1 i j u.2 ho
    have hφeq : (norm₂ u.1).2.2.1 i j u.2 = storedPoint (Y₂ u.1) i j u.2 := (he.2.2.2.1.2.2.2.2.2.2.2.2.2 i j u.2 ho).1
    obtain ⟨hcvx, hin⟩ := hconf hl1 (by rw [hφeq]; exact hl2)
    have hx0' : x 0 = launchRayStart P (Y₂ u.1) i u.2 := by
      unfold launchRayStart; rw [← hx0]; exact ((he.2.1.2.2 (x 0) (hin 0 hFund.2.1)).1).symm
    have hxτ' : x (Y₂ u.1 (.hitTime i j) u.2) = launchRayStart P (Y₂ u.1) j (storedPoint (Y₂ u.1) i j u.2) := by
      unfold launchRayStart; rw [← hφeq, ← hxτ]; exact ((he.2.1.2.2 (x _) (hin _ hτU)).1).symm
    have hopt : IsLaunchOpticsRay P (Y₂ u.1) (norm₂ u.1) (L₂.metric u.1) i u.2 x U :=
      ⟨A, B, w, e, f, G, htsg, hFund.2.1, hcvx, hx0', hode⟩
    rw [← hid x U hopt _ ⟨hτU, hτb⟩, hxτ']
  -- Flat slice `Y₁ 0 (.hitTime i j) z = Y₂ 0 (.hitTime i j) z` near `z₀` via local injectivity of `(z, u) ↦ (z, X₁ 0 z u idx₀)`!
  have hτ0_eq : ∀ᶠ z in 𝓝 z₀, Y₁ 0 (.hitTime i j) z = Y₂ 0 (.hitTime i j) z := by
    let Ψ : P9Pt × ℂ → P9Pt × ℂ := fun p => (p.1, X₁ 0 p.1 p.2 idx₀)
    have hX1_0_an : AnalyticAt ℂ (fun p : P9Pt × ℂ => X₁ 0 p.1 p.2 idx₀) (z₀, 0) :=
      d4c_an_comp_of ((analyticAt_const (v := (0 : ℂ))).prod analyticAt_id) (d4c_an_comp_of hX1_an0 (d4c_an_proj idx₀ _))
    have hΨ_strict : HasStrictFDerivAt Ψ (fderiv ℂ Ψ (z₀, 0)) (z₀, 0) :=
      (analyticAt_fst.prod hX1_0_an).hasStrictFDerivAt
    have hdu : fderiv ℂ (fun p : P9Pt × ℂ => X₁ 0 p.1 p.2 idx₀) (z₀, 0) (0, 1) =
        launchRayField (Y₁ 0) (L₁.metric 0) i (launchRayAngle z₀) 0 idx₀ := by
      have hd1 := (hX1_0_an.differentiableAt.hasFDerivAt.comp (0 : ℂ) (hasFDerivAt_prodMk_right z₀ (0 : ℂ))).hasDerivAt
      have hd2 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) idx₀).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
        ((hX_ray_on (0, z₀) ⟨Metric.mem_ball_self hrε_x, Metric.mem_ball_self hr_zx⟩).1.2 0 (Metric.mem_ball_self hρ_x))
      rw [hX1_00] at hd2
      have h := hd1.unique hd2
      simpa using h
    have hker : LinearMap.ker (fderiv ℂ Ψ (z₀, 0)).toLinearMap = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro v hv
      have hfd : fderiv ℂ Ψ (z₀, 0) = (ContinuousLinearMap.fst ℂ P9Pt ℂ).prod (fderiv ℂ (fun p : P9Pt × ℂ => X₁ 0 p.1 p.2 idx₀) (z₀, 0)) :=
        ((hasFDerivAt_fst (𝕜 := ℂ)).prodMk hX1_0_an.differentiableAt.hasFDerivAt).fderiv
      have h0 : (v.1, fderiv ℂ (fun p : P9Pt × ℂ => X₁ 0 p.1 p.2 idx₀) (z₀, 0) v) = 0 := by
        have := hv; change fderiv ℂ Ψ (z₀, 0) v = 0 at this; rwa [hfd] at this
      have hv1 : v.1 = 0 := congrArg Prod.fst h0
      have hv2_eq : v = v.2 • ((0 : P9Pt), (1 : ℂ)) := by ext; simp [hv1]; simp
      have h02 : fderiv ℂ (fun p : P9Pt × ℂ => X₁ 0 p.1 p.2 idx₀) (z₀, 0) v = 0 := congrArg Prod.snd h0
      rw [hv2_eq, map_smul, smul_eq_mul, hdu, mul_eq_zero] at h02
      have hv2 : v.2 = 0 := h02.resolve_right hidx₀
      exact Prod.ext hv1 hv2
    have hinj_lin : Function.Injective (fderiv ℂ Ψ (z₀, 0)) := LinearMap.ker_eq_bot.mp hker
    have hrange : LinearMap.range (fderiv ℂ Ψ (z₀, 0)).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj_lin)
    let L_eq : (P9Pt × ℂ) ≃L[ℂ] (P9Pt × ℂ) := ContinuousLinearEquiv.ofBijective (fderiv ℂ Ψ (z₀, 0)) hker hrange
    have hL_eq : (L_eq : (P9Pt × ℂ) →L[ℂ] (P9Pt × ℂ)) = fderiv ℂ Ψ (z₀, 0) :=
      ContinuousLinearMap.ext fun _ => rfl
    have hst' : HasStrictFDerivAt Ψ (L_eq : (P9Pt × ℂ) →L[ℂ] (P9Pt × ℂ)) (z₀, 0) := by
      rwa [hL_eq]
    have hτ1_c : ContinuousAt (fun z => (z, Y₁ 0 (.hitTime i j) z)) z₀ := continuousAt_id.prodMk (d4c_an_slice_snd hτ_an0.1).continuousAt
    have hτ2_c : ContinuousAt (fun z => (z, Y₂ 0 (.hitTime i j) z)) z₀ := continuousAt_id.prodMk (d4c_an_slice_snd hτ_an0.2).continuousAt
    have hτ2_rx : ∀ᶠ z in 𝓝 z₀, Y₂ 0 (.hitTime i j) z ∈ ball (0 : ℂ) ρ_x :=
      (d4c_an_slice_snd hτ_an0.2).continuousAt.preimage_mem_nhds ((isOpen_ball (x := (0 : ℂ)) (ε := ρ_x)).mem_nhds (by rw [hτ0_val.2]; exact Metric.mem_ball_self hρ_x))
    have hφ1_s : ∀ᶠ z in 𝓝 z₀, storedPoint (Y₁ 0) i j z ∈ k5Tube δ_s R_s :=
      (d4c_an_pi fun q => d4c_an_slice_snd (hφ_an0 q).1).continuousAt.preimage_mem_nhds
        ((d4c_isOpen_k5Tube δ_s R_s).mem_nhds (by change storedPoint (Y₁ 0) i j z₀ ∈ k5Tube δ_s R_s; rw [hφ10]; exact htz₀_s))
    have hφeq0 : ∀ᶠ z in 𝓝 z₀, storedPoint (Y₁ 0) i j z = storedPoint (Y₂ 0) i j z :=
      (Filter.eventually_all.mpr hCont0).mono fun z hz => funext hz
    have he1 : ∀ᶠ z in 𝓝 z₀, X₁ 0 z (Y₁ 0 (.hitTime i j) z) = launchRayStart P (Y₁ 0) j (storedPoint (Y₁ 0) i j z) :=
      (continuousAt_const.prodMk continuousAt_id).eventually hHitEq1
    have he2 : ∀ᶠ z in 𝓝 z₀, X₂ 0 z (Y₂ 0 (.hitTime i j) z) = launchRayStart P (Y₂ 0) j (storedPoint (Y₂ 0) i j z) :=
      (continuousAt_const.prodMk continuousAt_id).eventually hHitEq2
    have hΨ_ev : ∀ᶠ z in 𝓝 z₀, Ψ (z, Y₁ 0 (.hitTime i j) z) = Ψ (z, Y₂ 0 (.hitTime i j) z) := by
      filter_upwards [Metric.ball_mem_nhds z₀ hr_zx, hτ2_rx, hφ1_s, hφeq0, he1, he2] with z hzb hτ2b hφ1s hφe hE1 hE2
      refine Prod.ext rfl ?_
      dsimp only [Ψ]; rw [hE1, hX0_eq z hzb _ hτ2b, hE2, ← hφe, (hStart j).1 _ hφ1s]
    exact (d4c_local_inj_eq hst' hτ1_c hτ2_c (Prod.ext rfl hτ0_val.1) (Prod.ext rfl hτ0_val.2) hΨ_ev).mono
      fun z hz => congrArg Prod.snd hz
  -- Shrink to a common ball `(ball 0 rε_ht, ball z₀ r_z_ht, ball 0 ρ_x)` for Engine Clause 4!
  have hHtBox_ev : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.hitTime i j) v.2) u ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.hitTime i j) v.2) u ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.contact i j q) v.2) u ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.contact i j q) v.2) u) ∧
      storedPoint (Y₁ u.1) i j u.2 ∈ k5Tube δ_s R_s ∧
      storedPoint (Y₂ u.1) i j u.2 ∈ k5Tube δ_s R_s ∧
      Y₁ u.1 (.hitTime i j) u.2 ∈ ball (0 : ℂ) ρ_x ∧
      Y₂ u.1 (.hitTime i j) u.2 ∈ ball (0 : ℂ) ρ_x ∧
      X₁ u.1 u.2 (Y₁ u.1 (.hitTime i j) u.2) = launchRayStart P (Y₁ u.1) j (storedPoint (Y₁ u.1) i j u.2) ∧
      X₂ u.1 u.2 (Y₂ u.1 (.hitTime i j) u.2) = launchRayStart P (Y₂ u.1) j (storedPoint (Y₂ u.1) i j u.2) ∧
      u.2 ∈ U_c ∧
      Y₁ 0 (.hitTime i j) u.2 = Y₂ 0 (.hitTime i j) u.2 ∧
      storedPoint (Y₁ 0) i j u.2 = storedPoint (Y₂ 0) i j u.2 ∧
      (u.2 ∈ k5Sky → ModelSkyOverlap D₁ i j u.2) ∧
      launchRayField (Y₁ 0) (L₁.metric 0) i (launchRayAngle u.2) (X₁ 0 u.2 (Y₁ 0 (.hitTime i j) u.2)) idx₀ ≠ 0 := by
    have h1 := hτ_an0.1.eventually_analyticAt.and hτ_an0.2.eventually_analyticAt
    have h2 := Filter.eventually_all.mpr fun q => (hφ_an0 q).1.eventually_analyticAt.and (hφ_an0 q).2.eventually_analyticAt
    have h3 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), storedPoint (Y₁ u.1) i j u.2 ∈ k5Tube δ_s R_s :=
      (d4c_an_pi fun q => (hφ_an0 q).1).continuousAt.preimage_mem_nhds ((d4c_isOpen_k5Tube δ_s R_s).mem_nhds (by change storedPoint (Y₁ 0) i j z₀ ∈ k5Tube δ_s R_s; rw [hφ10]; exact htz₀_s))
    have h4 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), storedPoint (Y₂ u.1) i j u.2 ∈ k5Tube δ_s R_s :=
      (d4c_an_pi fun q => (hφ_an0 q).2).continuousAt.preimage_mem_nhds ((d4c_isOpen_k5Tube δ_s R_s).mem_nhds (by change storedPoint (Y₂ 0) i j z₀ ∈ k5Tube δ_s R_s; rw [hφ20]; exact htz₀_s))
    have h5 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), Y₁ u.1 (.hitTime i j) u.2 ∈ ball (0 : ℂ) ρ_x :=
      hτ_an0.1.continuousAt.preimage_mem_nhds ((isOpen_ball (x := (0 : ℂ)) (ε := ρ_x)).mem_nhds (by rw [hτ0_val.1]; exact Metric.mem_ball_self hρ_x))
    have h6 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), Y₂ u.1 (.hitTime i j) u.2 ∈ ball (0 : ℂ) ρ_x :=
      hτ_an0.2.continuousAt.preimage_mem_nhds ((isOpen_ball (x := (0 : ℂ)) (ε := ρ_x)).mem_nhds (by rw [hτ0_val.2]; exact Metric.mem_ball_self hρ_x))
    have hsnd_c : ContinuousAt (Prod.snd : ℂ × P9Pt → P9Pt) ((0 : ℂ), z₀) := continuous_snd.continuousAt
    have h7 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), u.2 ∈ U_c := hsnd_c.preimage_mem_nhds (hU_cO.mem_nhds hz₀_c)
    have h8 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), Y₁ 0 (.hitTime i j) u.2 = Y₂ 0 (.hitTime i j) u.2 :=
      hsnd_c.eventually (p := fun z => Y₁ 0 (.hitTime i j) z = Y₂ 0 (.hitTime i j) z) hτ0_eq
    have h9 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), storedPoint (Y₁ 0) i j u.2 = storedPoint (Y₂ 0) i j u.2 :=
      hsnd_c.eventually (p := fun z => storedPoint (Y₁ 0) i j z = storedPoint (Y₂ 0) i j z) ((Filter.eventually_all.mpr hCont0).mono fun z hz => funext hz)
    have hmo_ev : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), u.2 ∈ k5Sky → ModelSkyOverlap D₁ i j u.2 :=
      hsnd_c.eventually (p := fun z => z ∈ k5Sky → ModelSkyOverlap D₁ i j z) (d4c_eventually_modelSkyOverlap hDom₁.2.1 hz₀)
    have hA_cont : Continuous launchRayAngle := continuous_pi fun k => by fin_cases k; exact continuous_apply (2 : Fin 5); exact continuous_apply (4 : Fin 5)
    have h10 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
        launchRayField (Y₁ 0) (L₁.metric 0) i (launchRayAngle u.2) (X₁ 0 u.2 (Y₁ 0 (.hitTime i j) u.2)) idx₀ ≠ 0 := by
      have hτ_c : ContinuousAt (fun u : ℂ × P9Pt => Y₁ 0 (.hitTime i j) u.2) ((0 : ℂ), z₀) :=
        (d4c_an_slice_snd hτ_an0.1).continuousAt.comp hsnd_c
      have harg_c : ContinuousAt (fun u : ℂ × P9Pt => ((0 : ℂ), u.2, Y₁ 0 (.hitTime i j) u.2)) ((0 : ℂ), z₀) :=
        continuousAt_const.prodMk (hsnd_c.prodMk hτ_c)
      have hX_c : ContinuousAt (fun u : ℂ × P9Pt => X₁ 0 u.2 (Y₁ 0 (.hitTime i j) u.2)) ((0 : ℂ), z₀) :=
        hX1_an0.continuousAt.comp_of_eq harg_c (by dsimp only; rw [hτ0_val.1])
      have hcomp_c : ContinuousAt (fun u : ℂ × P9Pt => (((0 : ℂ), launchRayAngle u.2), X₁ 0 u.2 (Y₁ 0 (.hitTime i j) u.2))) ((0 : ℂ), z₀) :=
        (continuousAt_const.prodMk (hA_cont.comp continuous_snd).continuousAt).prodMk hX_c
      have hne := ((continuous_apply idx₀).continuousAt.comp hF1_an0.continuousAt).comp_of_eq hcomp_c
        (by dsimp; rw [hτ0_val.1, hX1_00])
      exact hne.eventually_ne (by dsimp only [Function.comp_apply]; rw [hτ0_val.1, hX1_00]; exact hidx₀)
    filter_upwards [h1, h2, h3, h4, h5, h6, hHitEq1, hHitEq2, h7, h8, h9, hmo_ev, h10] with u a b c d e f g h k l m mo n
    exact ⟨a.1, a.2, b, c, d, e, f, g, h, k, l, m, mo, n⟩
  obtain ⟨r_ht0, hr_ht0, hHtB⟩ := Metric.eventually_nhds_iff_ball.mp hHtBox_ev
  let rε_ht : ℝ := min r_ht0 rε_x
  let r_z_ht : ℝ := min r_ht0 r_zx
  have hrε_ht : 0 < rε_ht := lt_min hr_ht0 hrε_x
  have hr_z_ht : 0 < r_z_ht := lt_min hr_ht0 hr_zx
  have hHt_on : ∀ u ∈ ball (0 : ℂ) rε_ht ×ˢ ball z₀ r_z_ht,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.hitTime i j) v.2) u ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.hitTime i j) v.2) u ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.contact i j q) v.2) u ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.contact i j q) v.2) u) ∧
      storedPoint (Y₁ u.1) i j u.2 ∈ k5Tube δ_s R_s ∧
      storedPoint (Y₂ u.1) i j u.2 ∈ k5Tube δ_s R_s ∧
      Y₁ u.1 (.hitTime i j) u.2 ∈ ball (0 : ℂ) ρ_x ∧
      Y₂ u.1 (.hitTime i j) u.2 ∈ ball (0 : ℂ) ρ_x ∧
      X₁ u.1 u.2 (Y₁ u.1 (.hitTime i j) u.2) = launchRayStart P (Y₁ u.1) j (storedPoint (Y₁ u.1) i j u.2) ∧
      X₂ u.1 u.2 (Y₂ u.1 (.hitTime i j) u.2) = launchRayStart P (Y₂ u.1) j (storedPoint (Y₂ u.1) i j u.2) ∧
      u.2 ∈ U_c ∧
      Y₁ 0 (.hitTime i j) u.2 = Y₂ 0 (.hitTime i j) u.2 ∧
      storedPoint (Y₁ 0) i j u.2 = storedPoint (Y₂ 0) i j u.2 ∧
      (u.2 ∈ k5Sky → ModelSkyOverlap D₁ i j u.2) ∧
      launchRayField (Y₁ 0) (L₁.metric 0) i (launchRayAngle u.2) (X₁ 0 u.2 (Y₁ 0 (.hitTime i j) u.2)) idx₀ ≠ 0 :=
    fun u hu => hHtB u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_left _ _), lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (min_le_left _ _)⟩)
  let V₆ : Set (Fin 6 → ℂ) := {w | Fin.init w ∈ ball z₀ r_z_ht ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x}
  have hV₆O : IsOpen V₆ := d4c_isOpen_W6 _ _ _
  have hV₆_sub : V₆ ⊆ W₆x := fun w hw => ⟨Metric.ball_subset_ball (min_le_right _ _) hw.1, hw.2⟩
  have hR_res := d4c_step3b_target_jet hCalc hEng hId hTrunc hBasic hD_tau P Y₁ Y₂ i j z₀ idx₀
    hrε_ht (le_trans (min_le_right _ _) (le_trans hrε_x_le (min_le_left _ _)))
    ((hStart j).2.2 idx₀).1 ((hStart j).2.2 idx₀).2.1 ((hStart j).2.2 idx₀).2.2 hU_cO hContJet
    (fun q => ⟨fun u hu => ((hHt_on u hu).2.2.1 q).1, fun u hu => ((hHt_on u hu).2.2.1 q).2⟩)
    (fun u hu => ⟨(hHt_on u hu).2.2.2.1, (hHt_on u hu).2.2.2.2.1⟩)
    (fun z hz => (hHt_on (0, z) ⟨Metric.mem_ball_self hrε_ht, hz⟩).2.2.2.2.2.2.2.2.2.1)
    (fun z hz => (hHt_on (0, z) ⟨Metric.mem_ball_self hrε_ht, hz⟩).2.2.2.2.2.2.2.2.2.2.2.1)
    (fun z hz hsky => by
      have hmo := (hHt_on (0, z) ⟨Metric.mem_ball_self hrε_ht, hz⟩).2.2.2.2.2.2.2.2.2.2.2.2.1 hsky
      have hO := hCen₁.2.2.2.2.2.2 i j z hmo
      have hφeq : storedPoint (Y₁ 0) i j z = k5Transition i j z :=
        ((hEv₁.self_of_nhds).2.2.2.1.2.2.2.2.2.2.2.2.2 i j z hO.1).1.symm.trans hO.2
      rw [hφeq]; exact hmo.2.2.1)
  have hτ_raw : D4cJetEq k5NormalIdx (ball z₀ r_z_ht) N d_τ
      (fun u => Y₁ u.1 (.hitTime i j) u.2) (fun u => Y₂ u.1 (.hitTime i j) u.2) :=
    d4c_step3b_hitTime_jet hCalc hEng hId hD_tau P Y₁ Y₂ L₁ X₁ X₂
      (fun u => launchRayStart P (Y₁ u.1) j (storedPoint (Y₁ u.1) i j u.2) idx₀)
      (fun u => launchRayStart P (Y₂ u.1) j (storedPoint (Y₂ u.1) i j u.2) idx₀)
      i j z₀ idx₀ hrε_ht (min_le_right _ _) (min_le_right _ _)
      hR_res.1 hR_res.2.1 hR_res.2.2
      (hX_jet_raw.2.2 idx₀).1 (hX_jet_raw.2.2 idx₀).2.1 (hX_jet_raw.2.2 idx₀).2.2
      (fun z hz => (hX_ray_on (0, z) ⟨Metric.mem_ball_self hrε_x, Metric.ball_subset_ball (min_le_right _ _) hz⟩).1)
      (fun u hu => (hHt_on u hu).1) (fun u hu => (hHt_on u hu).2.1)
      (fun u hu => ⟨(hHt_on u hu).2.2.2.2.2.1, (hHt_on u hu).2.2.2.2.2.2.1⟩)
      (fun u hu => ⟨congrFun (hHt_on u hu).2.2.2.2.2.2.2.1 idx₀, congrFun (hHt_on u hu).2.2.2.2.2.2.2.2.1 idx₀⟩)
      (fun z hz => (hHt_on (0, z) ⟨Metric.mem_ball_self hrε_ht, hz⟩).2.2.2.2.2.2.2.2.2.2.1)
      (fun z hz hsky => (hEv₁.self_of_nhds).2.2.2.2.2.2.2.2.2 i j z
        ((hHt_on (0, z) ⟨Metric.mem_ball_self hrε_ht, hz⟩).2.2.2.2.2.2.2.2.2.2.2.2.1 hsky))
      (fun z hz => (hHt_on (0, z) ⟨Metric.mem_ball_self hrε_ht, hz⟩).2.2.2.2.2.2.2.2.2.2.2.2.2)
  refine ⟨rε_ht, r_z_ht, ρ_x, X₁, X₂, hrε_ht, hr_z_ht, hρ_x, hX_ray_ev, ?_, ?_, ?_, ?_, hτ_raw⟩
  · dsimp only
    refine ⟨fun w hw => hX_jet_raw.1 w (hV₆_sub hw),
      fun w hw hw0 => hX_jet_raw.2.1 w (hV₆_sub hw) hw0,
      fun a => ⟨fun q hq => (hX_jet_raw.2.2 a).1 q ⟨Metric.ball_subset_ball (min_le_right _ _) hq.1, hV₆_sub hq.2⟩,
        fun q hq => (hX_jet_raw.2.2 a).2.1 q ⟨Metric.ball_subset_ball (min_le_right _ _) hq.1, hV₆_sub hq.2⟩,
        d4c_jet_restrict hId hW₆xO hV₆O hV₆_sub (hX_jet_raw.2.2 a).2.2⟩⟩
  · exact fun z hz => (hHt_on (0, z) ⟨Metric.mem_ball_self hrε_ht, hz⟩).2.2.2.2.2.2.2.2.2.2.1
  · exact fun u hu => (hHt_on u hu).1
  · exact fun u hu => (hHt_on u hu).2.1

/-! ## Section 5: Final Assembly (`S_5_9_normalizer_ray_cauchy_hitTime_prefix_v1_v1`) -/

theorem S_5_9_normalizer_ray_cauchy_hitTime_prefix_v1_v1
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hD4b1 : T_5_9_normalizer_moser_contact_prefix_v1)
    (hD4b2 : T_5_9_normalizer_moser_graph_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hBasic : T_5_jet_coeff_basic)
    (hSkyB : T_4_2_sky_branch)
    (hSkyLoc : T_4_2_sky_local)
    (hCenRead : T_4_2_central_sky_branch_readout)
    (hCenVal : T_4_2_central_sky_branch_value)
    (hSkyAn : T_4_2_actual_material_sky_branch_on_small_box)
    (hHitBase : T_6_3_hit_base_analytic_at)
    (hRechart : T_6_3_rechart_hit_angle_analytic)
    (hPhysOv : T_6_3_physical_overlap_germ_from_sky_gluing)
    (hStoredOv : T_6_3_stored_overlap_germ_of_marked_seed)
    (hCenAng : T_6_3_central_stored_angle_on_direction_ball)
    (hSeed : T_6_3_launch_seed_of_central_direction)
    (hAtMark : T_6_3_launch_label_at_mark_of_central_direction)
    (hRayEx : T_6_3_tr_launch_stored_ray_exists)
    (hRayEq : T_6_3_tr3_optics_ray_eq_on_stored_ray)
    (hOdeUniq : T_6_3_to4_ray_eq_on_ball_of_flow_type0)
    (hOnGr : T_6_3_to6_launch_on_graph_finite)
    (hSkyUnif : T_6_3_to7_launch_finite_sky_labels_uniform)
    (hSlope : T_6_3_to7_launch_cauchy_slope_finite) :
    T_5_9_normalizer_ray_cauchy_hitTime_prefix_v1 := by
  intro N d
  let d_cauchy : ℕ := d + N
  let d_τ : ℕ := d + N
  let d_X : ℕ := d + N + N * (N + 1) + 3 + N
  let d_field : ℕ := max (d_X + N * (N + 1)) (d_cauchy + N)
  let d_start : ℕ := max (d_X + N * (N + 1) + N) (d_cauchy + N)
  let D_base : ℕ := max (max (d_field + N + 1) (d_start + N)) (max (d_τ + N * (N + 1) + N) (d_cauchy + N + 1))
  refine ⟨D_base, ?_⟩
  intro P hP Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
    hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂ hMetAn hMetFlat hMetJet
    hMosIn hContIn hGraphIn hEvIn hDenIn
  have hMetJet_mono : ∀ K ≤ D_base, ∀ a b : Index, SpatialJetEqAtMarkV2 N K
      (fun x => jetTrunc N (fun ε => L₁.metric ε x a b)) (fun x => jetTrunc N (fun ε => L₂.metric ε x a b)) :=
    fun K hK a b => ⟨(hMetJet a b).1, fun l hl m hm => (hMetJet a b).2 l hl m (le_trans hm hK)⟩
  have hEvJet_mono : ∀ K ≤ D_base, ∀ (inv : Bool) (q : Index), SpatialJetEqAtMarkV2 N K
      (fun x => jetTrunc N (fun ε => Y₁ ε (.evaluation inv q) x)) (fun x => jetTrunc N (fun ε => Y₂ ε (.evaluation inv q) x)) :=
    fun K hK inv q => ⟨(hEvIn inv q).1, fun l hl m hm => (hEvIn inv q).2 l hl m (le_trans hm hK)⟩
  have hDenJet_mono : ∀ K ≤ D_base, ∀ (inv : Bool), SpatialJetEqAtMarkV2 N K
      (fun x => jetTrunc N (fun ε => Y₁ ε (.density inv) x)) (fun x => jetTrunc N (fun ε => Y₂ ε (.density inv) x)) :=
    fun K hK inv => ⟨(hDenIn inv).1, fun l hl m hm => (hDenIn inv).2 l hl m (le_trans hm hK)⟩
  obtain ⟨hMos0, hCont0, hMult0, hEv0, hDen0, hGraph0⟩ :=
    d4c_step0_flat_slice_core hCalc hTrunc hBasic hD4b1 hD4b2 P hP Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
      hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂ hMetAn hMetFlat
  obtain ⟨rε_a, rPt_a, hrε_a, hrPt_a, -, hAuxDet, hAux0, hAuxJet⟩ :=
    d4c_step1a_aux_metric hCalc hEng hId hTrunc (d_aux := d_field) D₁ D₂ L₁ L₂ norm₁ norm₂ Y₁ Y₂
      hDom₁ hDom₂ hCen₁ hCen₂ hAn₁ hAn₂ ⟨(hEv₁.self_of_nhds).2.2.1, (hEv₂.self_of_nhds).2.2.1⟩ hMetAn hMetFlat
      (hMetJet_mono (d_field + N) (by omega)) (hEvJet_mono (d_field + N + 1) (by omega))
      (hDenJet_mono d_field (by omega)) hEv0 hDen0
  -- Shrink graph domain `(rε_g, rPt_g, R'_g)` so `.graph i` is jointly analytic on `ball 0 rε_g ×ˢ U₆g`
  obtain ⟨rε_gi, rPt_gi, R'_gi, hrε_gi, hrPt_gi, h1R'_gi, hrPt_le, hR'_le, hGr_in_j⟩ := hGraphIn
  have hGrAn_dom : ∃ rε_g rPt_g R'_g : ℝ, 0 < rε_g ∧ 0 < rPt_g ∧ 1 < R'_g ∧ rPt_g ≤ rPt_gi ∧ R'_g ≤ R'_gi ∧
      let U₆g : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_g) ∧ ‖w 4‖ < R'_g ∧ ‖w 5‖ < R'_g}
      ∀ k : K5Chart,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => Y₁ u.1 (.graph k) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) (ball 0 rε_g ×ˢ U₆g) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => Y₂ u.1 (.graph k) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) (ball 0 rε_g ×ˢ U₆g) := by
    let rPt_g := rPt_gi / 2
    let R'_g := (1 + R'_gi) / 2
    have hrPt_g : 0 < rPt_g := half_pos hrPt_gi
    have h1R'_g : 1 < R'_g := by dsimp only [R'_g]; linarith
    have hR'_g_lt : R'_g < R'_gi := by dsimp only [R'_g]; linarith
    have hK_cpt : IsCompact (closedBall (0 : Fin 6 → ℂ) (max rPt_g R'_g)) := isCompact_closedBall _ _
    let K6 : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ ≤ rPt_g) ∧ ‖w 4‖ ≤ R'_g ∧ ‖w 5‖ ≤ R'_g}
    have hK6_cpt : IsCompact K6 := by
      refine hK_cpt.of_isClosed_subset ?_ fun w hw => by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_trans (le_of_lt hrPt_g) (le_max_left _ _))]
        intro s; refine Fin.addCases (m := 4) (n := 2) (fun k => le_trans (hw.1 k) (le_max_left _ _))
          (fun b => by fin_cases b; exact le_trans hw.2.1 (le_max_right _ _); exact le_trans hw.2.2 (le_max_right _ _)) s
      have h1 : IsClosed {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ ≤ rPt_g} := by
        rw [show {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ ≤ rPt_g} = ⋂ k : Fin 4, {w | ‖w (Fin.castAdd 2 k)‖ ≤ rPt_g} by ext; simp]
        exact isClosed_iInter fun k => isClosed_le (continuous_norm.comp (continuous_apply _)) continuous_const
      exact h1.inter ((isClosed_le (continuous_norm.comp (continuous_apply (4 : Fin 6))) continuous_const).inter
        (isClosed_le (continuous_norm.comp (continuous_apply (5 : Fin 6))) continuous_const))
    have hloc6 : ∀ w ∈ K6, ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ∈ ball ((0 : ℂ), w) ρ, ∀ k : K5Chart,
        AnalyticAt ℂ (fun u : ℂ × (Fin 6 → ℂ) => Y₁ u.1 (.graph k) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) p ∧
        AnalyticAt ℂ (fun u : ℂ × (Fin 6 → ℂ) => Y₂ u.1 (.graph k) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) p := by
      intro w hw
      have hto_an : ∀ p : ℂ × (Fin 6 → ℂ), AnalyticAt ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
          (u.1, ((fun idx : Index => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))), ![u.2 4, u.2 5]))) p := fun p =>
        analyticAt_fst.prod ((d4c_an_pi fun idx => d4c_an_comp_of analyticAt_snd (d4c_an_proj _ p.2)).prod
          (d4c_an_pi fun b => by
            fin_cases b
            · exact (d4c_an_comp_of analyticAt_snd (d4c_an_proj 4 p.2)).congr (Eventually.of_forall fun _ => rfl)
            · exact (d4c_an_comp_of analyticAt_snd (d4c_an_proj 5 p.2)).congr (Eventually.of_forall fun _ => rfl)))
      have hx1 : ‖(fun idx : Index => w (Fin.castAdd 2 (finProdFinEquiv idx)))‖ < D₁.pointRadius := by
        rw [pi_norm_lt_iff hDom₁.1]; intro idx; exact lt_of_le_of_lt (hw.1 _) (lt_of_lt_of_le (half_lt_self hrPt_gi) (le_trans hrPt_le (min_le_left _ _)))
      have hx2 : ‖(fun idx : Index => w (Fin.castAdd 2 (finProdFinEquiv idx)))‖ < D₂.pointRadius := by
        rw [pi_norm_lt_iff hDom₂.1]; intro idx; exact lt_of_le_of_lt (hw.1 _) (lt_of_lt_of_le (half_lt_self hrPt_gi) (le_trans hrPt_le (min_le_right _ _)))
      have hq1 : ‖(![w 4, w 5] : K5Dir)‖ < D₁.directionRadius := by
        rw [pi_norm_lt_iff (lt_trans zero_lt_one hDom₁.2.1)]; intro b; fin_cases b
        · exact lt_of_le_of_lt hw.2.1 (lt_of_lt_of_le hR'_g_lt (le_trans hR'_le (min_le_left _ _)))
        · exact lt_of_le_of_lt hw.2.2 (lt_of_lt_of_le hR'_g_lt (le_trans hR'_le (min_le_left _ _)))
      have hq2 : ‖(![w 4, w 5] : K5Dir)‖ < D₂.directionRadius := by
        rw [pi_norm_lt_iff (lt_trans zero_lt_one hDom₂.2.1)]; intro b; fin_cases b
        · exact lt_of_le_of_lt hw.2.1 (lt_of_lt_of_le hR'_g_lt (le_trans hR'_le (min_le_right _ _)))
        · exact lt_of_le_of_lt hw.2.2 (lt_of_lt_of_le hR'_g_lt (le_trans hR'_le (min_le_right _ _)))
      have han : ∀ k : K5Chart,
          AnalyticAt ℂ (fun u : ℂ × (Fin 6 → ℂ) => Y₁ u.1 (.graph k) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) (0, w) ∧
          AnalyticAt ℂ (fun u : ℂ × (Fin 6 → ℂ) => Y₂ u.1 (.graph k) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) (0, w) := fun k =>
        ⟨d4c_an_comp_of (hto_an (0, w)) (d4c_an_graph hAn₁ k (d4c_core_sub_parent hDom₁ (.graph k)
            ((hDom₁.2.2.2.2.2.2.2.1 _ (by simpa [Metric.mem_ball, dist_zero_right] using hx1)).2.2 k _ hq1).1)),
         d4c_an_comp_of (hto_an (0, w)) (d4c_an_graph hAn₂ k (d4c_core_sub_parent hDom₂ (.graph k)
            ((hDom₂.2.2.2.2.2.2.2.1 _ (by simpa [Metric.mem_ball, dist_zero_right] using hx2)).2.2 k _ hq2).1))⟩
      exact Metric.eventually_nhds_iff_ball.mp (Filter.eventually_all.mpr fun k => (han k).1.eventually_analyticAt.and (han k).2.eventually_analyticAt)
    choose ρ hρ_pos hρ_an using hloc6
    have hcov : K6 ⊆ ⋃ w : {w // w ∈ K6}, ball w.1 (ρ w.1 w.2) := fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hρ_pos w hw)⟩
    obtain ⟨s, hs⟩ := hK6_cpt.elim_finite_subcover (fun w : {w // w ∈ K6} => ball w.1 (ρ w.1 w.2)) (fun _ => isOpen_ball) hcov
    have hne : s.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : (0 : Fin 6 → ℂ) ∈ K6 := ⟨fun _ => by simp [hrPt_g.le], by simp [le_of_lt (lt_trans zero_lt_one h1R'_g)], by simp [le_of_lt (lt_trans zero_lt_one h1R'_g)]⟩
      have := hs h0; rw [hemp] at this; simp at this
    let rε_g := s.inf' hne fun w => ρ w.1 w.2
    have hrε_g : 0 < rε_g := (Finset.lt_inf'_iff hne).mpr fun w _ => hρ_pos w.1 w.2
    refine ⟨rε_g, rPt_g, R'_g, hrε_g, hrPt_g, h1R'_g, half_le_self hrPt_gi.le, hR'_g_lt.le, fun k => ?_⟩
    have hsub_K : ∀ w : Fin 6 → ℂ, (∀ r : Fin 4, ‖w (Fin.castAdd 2 r)‖ < rPt_g) ∧ ‖w 4‖ < R'_g ∧ ‖w 5‖ < R'_g → w ∈ K6 :=
      fun w hw => ⟨fun r => (hw.1 r).le, hw.2.1.le, hw.2.2.le⟩
    exact ⟨fun p hp => by
        obtain ⟨w, hws, hwb⟩ := Set.mem_iUnion₂.mp (hs (hsub_K p.2 hp.2))
        exact (hρ_an w.1 w.2 p (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hp.1) (Finset.inf'_le _ hws), Metric.mem_ball.mp hwb⟩) k).1,
      fun p hp => by
        obtain ⟨w, hws, hwb⟩ := Set.mem_iUnion₂.mp (hs (hsub_K p.2 hp.2))
        exact (hρ_an w.1 w.2 p (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hp.1) (Finset.inf'_le _ hws), Metric.mem_ball.mp hwb⟩) k).2⟩
  obtain ⟨rε_g, rPt_g, R'_g, hrε_g, hrPt_g, h1R'_g, hrPt_g_le, hR'_g_le, hGrAn⟩ := hGrAn_dom
  let U₆g : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_g) ∧ ‖w 4‖ < R'_g ∧ ‖w 5‖ < R'_g}
  have hU₆g_sub : U₆g ⊆ {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_gi) ∧ ‖w 4‖ < R'_gi ∧ ‖w 5‖ < R'_gi} :=
    fun w hw => ⟨fun k => lt_of_lt_of_le (hw.1 k) hrPt_g_le, lt_of_lt_of_le hw.2.1 hR'_g_le, lt_of_lt_of_le hw.2.2 hR'_g_le⟩
  have hGrJet_g : ∀ k : K5Chart, D4cJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆g N (D_base)
      (fun u => Y₁ u.1 (.graph k) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
      (fun u => Y₂ u.1 (.graph k) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) := fun k l hl =>
    d4c_ideal_restrict hId (d4c_isOpen_U6 rPt_gi R'_gi) (d4c_isOpen_U6 rPt_g R'_g) hU₆g_sub (hGr_in_j k l hl).1
  -- Step 1B: `launchRayField` at order `d_field`
  have hStep1b := d4c_step1b_ray_field hCalc hEng hId (d_field := d_field) D₁ D₂ L₁ L₂ Y₁ Y₂
    hrε_a hrPt_a hAuxDet hAux0 hAuxJet hrε_g hrPt_g h1R'_g hGrAn
    (fun k => d4c_jet_mono hCalc (d4c_isOpen_U6 rPt_g R'_g) (d₁ := d_field + 1) (by omega) (hGrJet_g k))
  let rε_f := min rε_a rε_g; let rPt_f := min rPt_a rPt_g
  have hrε_f : 0 < rε_f := hStep1b.1
  have hrPt_f : 0 < rPt_f := hStep1b.2.1
  have hField := hStep1b.2.2
  -- Step 2A: `launchRayStart` at order `d_start`
  obtain ⟨δ_m, R_m, hδ_m, h1R_m, hMosSub, hMosJet_in⟩ := hMosIn
  obtain ⟨rε_s, δ_s, R_s, hrε_s, hδ_s, h1R_s, -, -, hStart⟩ :=
    d4c_step2a_launch_start hCalc hEng hId hTrunc hBasic hHitBase (d_start := d_start) P D₁ D₂ norm₁ norm₂ Y₁ Y₂
      hDom₁ hDom₂ hCen₁ hCen₂ hAn₁ hAn₂ (hEv₁.self_of_nhds).2.2.2.1 (hEv₂.self_of_nhds).2.2.2.1
      hδ_m h1R_m hMosSub
      (fun k q l hl => hCalc.2.2.2.2.1 5 k5NormalIdx (k5Tube δ_m R_m) (d4c_isOpen_k5Tube δ_m R_m) _ (by omega) (hMosJet_in k q l hl))
      (hEvJet_mono (d_start + N) (by omega) false) hMos0 (hEv0 false)
  -- Step 2B: `.cauchy` at order `d_cauchy = d + N` on `k5Tube δ_c R_c`!
  obtain ⟨rε_c, δ_c, R_c, hrε_c, hδ_c, h1R_c, hCauchy0, hCauchy⟩ :=
    d4c_step2_cauchy hCalc hEng hId hTrunc hSkyAn hCenVal hHitBase hRechart hPhysOv hStoredOv hAtMark hSlope
      (d_cauchy := d_cauchy) P hP Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
      hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂ hMetAn
      (hDenJet_mono (d_cauchy + N + 1) (by omega) false) (hDen0 false) hrε_s hδ_s h1R_s
      (fun k => ⟨(hStart k).1, (hStart k).2.1, fun a => ⟨((hStart k).2.2 a).1, ((hStart k).2.2 a).2.1,
        d4c_jet_mono hCalc (d4c_isOpen_k5Tube δ_s R_s) (d₁ := d_cauchy + N) (by omega) ((hStart k).2.2 a).2.2⟩⟩)
      hrε_f hrPt_f h1R'_g
      (fun k a => ⟨(hField k a).1, (hField k a).2.1,
        d4c_jet_mono hCalc (d4c_isOpen_U6 rPt_f R'_g) (d₁ := d_cauchy + N) (by omega) (hField k a).2.2⟩)
  -- Step 3–5 per overlap `(i, j)` and point `z₀ ∈ CompactModelSkyOverlap i j`!
  have hAux0_ev : ∀ᶠ x : MPt in 𝓝 (0 : MPt), generationAuxMetric (Y₁ 0) (L₁.metric 0) x = generationAuxMetric (Y₂ 0) (L₂.metric 0) x := by
    filter_upwards [Metric.ball_mem_nhds (0 : MPt) hrPt_a] with x hx
    have h := hAux0 (d4cPointEquiv.symm x) (by rw [Metric.mem_ball, dist_zero_right, d4cPointEquiv.symm.norm_map]; simpa [Metric.mem_ball, dist_zero_right] using hx)
    simpa using h
  have hOv_all : ∀ (i j : K5Chart) (z₀ : P9Pt), CompactModelSkyOverlap i j z₀ →
      (∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), u.2 ∈ (norm₁ u.1).2.1 i j) ∧
      (∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), u.2 ∈ (norm₂ u.1).2.1 i j) := fun i j z₀ hz₀ =>
    ⟨d4c_overlap_germ_one hSkyAn hCenVal hHitBase hRechart hPhysOv hStoredOv P hP Λ D₁ L₁ A₁ norm₁ Y₁
      hDom₁ hLT₁ hCen₁ hAn₁ (hEv₁.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩) (fun a b => (hMetAn a b).1) i j z₀ hz₀,
     d4c_overlap_germ_one hSkyAn hCenVal hHitBase hRechart hPhysOv hStoredOv P hP Λ D₂ L₂ A₂ norm₂ Y₂
      hDom₂ hLT₂ hCen₂ hAn₂ (hEv₂.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩) (fun a b => (hMetAn a b).2) i j z₀ hz₀⟩
  refine ⟨⟨rε_c, δ_c, R_c, hrε_c, hδ_c, h1R_c, hCauchy0, hCauchy⟩,
    ⟨rε_s, δ_s, R_s, hrε_s, hδ_s, h1R_s, fun k => ⟨(hStart k).1, (hStart k).2.1, fun a => ⟨((hStart k).2.2 a).1, ((hStart k).2.2 a).2.1⟩⟩⟩,
    ⟨rε_g, rPt_g, R'_g, hrε_g, hrPt_g, h1R'_g, fun k => ⟨(hGrAn k).1, (hGrAn k).2,
      d4c_jet_mono hCalc (d4c_isOpen_U6 rPt_g R'_g) (d₁ := d_X) (by omega) (hGrJet_g k)⟩⟩,
    ⟨hCont0, hMult0, hGraph0, hOv_all⟩, ?_⟩
  intro i j z₀ hz₀
  obtain ⟨U_c, hU_cO, hU_c_sub, -, hContJet_ij⟩ := hContIn i j
  have hOv := hOv_all i j z₀ hz₀
  exact d4c_step3_stored_ray_and_hitTime hCalc hEng hId hTrunc hBasic hSkyB hSkyLoc hCenRead hCenVal hCenAng hSeed hAtMark
    hRayEx hRayEq hOdeUniq hOnGr hSkyUnif (d_X := d_X) (d_τ := d_τ) (by omega)
    P Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂ hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂
    hMetFlat.self_of_nhds hrε_s hδ_s h1R_s
    (fun k => ⟨(hStart k).1, (hStart k).2.1, fun a => ⟨((hStart k).2.2 a).1, ((hStart k).2.2 a).2.1,
      d4c_jet_mono hCalc (d4c_isOpen_k5Tube δ_s R_s) (d₁ := d_X + N * (N + 1) + N) (by omega) ((hStart k).2.2 a).2.2⟩⟩)
    hrε_f hrPt_f h1R'_g
    (fun k a => ⟨(hField k a).1, (hField k a).2.1,
      d4c_jet_mono hCalc (d4c_isOpen_U6 rPt_f R'_g) (d₁ := d_X + N * (N + 1)) (by omega) (hField k a).2.2⟩)
    hAux0_ev hGraph0 i j z₀ hz₀ hU_cO (hU_c_sub hz₀)
    (fun q l hl => hCalc.2.2.2.2.1 5 k5NormalIdx U_c hU_cO _ (by omega) (hContJet_ij q l hl))
    (fun q => hCont0 i j q z₀ hz₀) hOv.1 hOv.2

end ProjectiveTwistorEinsteinGerms.Cards

end
