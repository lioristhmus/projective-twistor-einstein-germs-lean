module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normalizer_ray_optics_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normalizer_ray_cauchy_hitTime_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normal_ideal_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_jet_ode_implicit_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normalizer_moser_contact_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_label_at_mark_of_central_direction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_launch_on_graph_finite
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_launch_finite_sky_labels_uniform
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp4_native_family_side
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp_tangent_graph_native_frame_change_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp_fundamental_eq_on_of_frame_change
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp_convex_inter_is_preconnected
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Proof of Proposition 5.9 Block I-D Helper Card D4c (`T_5_9_normalizer_ray_optics_prefix_v1`)

Second half of D4c: consumes `T_5_9_normalizer_ray_cauchy_hitTime_prefix_v1` (D4c-1) and
`T_5_9_normalizer_moser_contact_prefix_v1` (D4b-1) to propagate `.optical`, `.hit`, and `.affine`,
and glues all overlap components onto open neighborhoods of `CompactModelSkyOverlap i j`.
Zero Cartan `W` or nonlinear Einstein solver dependencies.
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

private theorem d4c_isOpen_W6 (z₀ : P9Pt) (r_z ρ : ℝ) :
    IsOpen {w : Fin 6 → ℂ | Fin.init w ∈ ball z₀ r_z ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ} :=
  (isOpen_ball.preimage (continuous_pi fun k : Fin 5 => (continuous_apply k.castSucc : Continuous fun w : Fin 6 → ℂ => w k.castSucc))).inter
    (isOpen_ball.preimage (continuous_apply (Fin.last 5) : Continuous fun w : Fin 6 → ℂ => w (Fin.last 5)))

/-! ## Section 5: Native Optical Fundamental Matrix (`Fm`) and `.optical` Prefix Propagation -/

private theorem d4c_tp4_fundamental_entry_analytic {D : Set ℂ} {κ : ℂ → ℂ}
    {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (h : IsOpticalFundamentalOn D κ F) (a b : Fin 2) :
    AnalyticOnNhd ℂ (fun s => F s a b) D := by
  have hd : DifferentiableOn ℂ (fun s => F s a b) D := by
    intro t ht
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · exact ((h.2.2.2 t ht b).1.differentiableAt).differentiableWithinAt
    · exact ((h.2.2.2 t ht b).2.differentiableAt).differentiableWithinAt
  exact hd.analyticOnNhd h.1

private theorem d4c_tp4_witness_fundamental_eqOn
    (hConvPre : T_6_3_tp_convex_inter_is_preconnected)
    (hFundEq : T_6_3_tp_fundamental_eq_on_of_frame_change)
    (hFrameCore : T_6_3_tp_tangent_graph_native_frame_change_core)
    {O : K5Chart → K5Chart → Set (Fin 5 → ℂ)}
    {φ : K5Chart → K5Chart → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : K5Chart → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {Q : MPt → Bool → Bool → ℂ × ℂ → K5Chart × (Fin 5 → ℂ)} {i : K5Chart} {z : P9Pt}
    {A B : Bool} {x : ℂ → MPt} {w : ℂ → ℂ × ℂ} {e f : Fin 2 → P9Pt} {U V : Set ℂ}
    {G T : ℂ → Fin 2 → Fin 2 → ℂ} {F Fc : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hα : α i z = k5AlphaCLM z)
    (hW : IsTangentSkyGraph O φ α Q i z A B x w e f U G)
    (hFw : IsOpticalFundamentalOn U (opticalPotential G) F)
    (hU : Convex ℝ U) (hVo : IsOpen V) (hV : Convex ℝ V) (hTd : DifferentiableOn ℂ T V)
    (hTdet : ∀ u ∈ V, (matDeriv 1 T u).det ≠ 0)
    (hFc : IsOpticalFundamentalOn V (opticalPotential T) Fc)
    (hread : ∀ᶠ u in 𝓝 (0 : ℂ), (∀ k l, T u k l = T u l k) ∧ ∀ t : ℂ × ℂ, ∃ c : Fin 2 → ℂ,
      fderiv ℂ (fun w' => atlasCoord φ (Q (x u) A B w') i) (w u) t =
        ∑ k, c k • (nativeOpticalE z k + ∑ l, T u k l • nativeOpticalF z l)) :
    Set.EqOn F Fc (U ∩ V) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hread
  have h0U : (0 : ℂ) ∈ U := hFw.2.1
  have h0V : (0 : ℂ) ∈ V := hFc.2.1
  have hUo : IsOpen U := hFw.1
  set W : Set ℂ := V ∩ Metric.ball (0 : ℂ) δ
  have hWo : IsOpen W := hVo.inter Metric.isOpen_ball
  have h0W : (0 : ℂ) ∈ W := ⟨h0V, Metric.mem_ball_self hδ⟩
  obtain ⟨A', B', C', D', hrel⟩ := hFrameCore (U := U) (V := W) hα hW
    (fun u hu => (hball u hu.2).1) (fun u hu => (hball u hu.2).2)
  have hFcW : IsOpticalFundamentalOn W (opticalPotential T) Fc :=
    ⟨hWo, h0W, hFc.2.2.1, fun t ht => hFc.2.2.2 t ht.1⟩
  have hGd : DifferentiableOn ℂ G U := hW.2.2.2.2.2.1
  have hdw : ∀ u ∈ U ∩ W, IsUnit (matDeriv 1 G u).det := fun u hu =>
    isUnit_iff_ne_zero.mpr (hW.2.2.2.2.2.2 u hu.1).2.2.2.1
  have heq : Set.EqOn F Fc (U ∩ W) := hFundEq A' B' C' D' hFw hFcW
    (hConvPre hU (hV.inter (convex_ball (0 : ℂ) δ))) hGd (hTd.mono Set.inter_subset_left) hdw
    (fun u hu => isUnit_iff_ne_zero.mpr (hTdet u hu.2.1))
    (fun u hu => (hrel u hu).1) (fun u hu => (hrel u hu).2)
  have hnb : U ∩ W ∈ 𝓝 (0 : ℂ) := (hUo.inter hWo).mem_nhds ⟨h0U, h0W⟩
  have hext : ∀ a b, Set.EqOn (fun s => F s a b) (fun s => Fc s a b) (U ∩ V) := by
    intro a b
    have hFa := (d4c_tp4_fundamental_entry_analytic hFw a b).mono (Set.inter_subset_left (t := V))
    have hFca := (d4c_tp4_fundamental_entry_analytic hFc a b).mono (Set.inter_subset_right (s := U))
    refine hFa.eqOn_of_preconnected_of_eventuallyEq hFca (hConvPre hU hV) ⟨h0U, h0V⟩ ?_
    filter_upwards [hnb] with s hs
    exact congrFun (congrFun (heq hs) a) b
  intro s hs
  exact Matrix.ext fun a b => hext a b hs

private theorem d4c_storedOptical_formula
    (hConvPre : T_6_3_tp_convex_inter_is_preconnected)
    (hFundEq : T_6_3_tp_fundamental_eq_on_of_frame_change)
    (hFrameCore : T_6_3_tp_tangent_graph_native_frame_change_core)
    {P : GenerationPresentation} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {phys S : RayTuple K5Chart} {g : MetricField}
    (hN : IsLaunchChartNormalization P D Y phys S) (hG : IsStoredRayGeometry D Y S)
    (hFr : IsLaunchFreshStoredOptics P D Y S g) (i j : K5Chart) (z : P9Pt)
    (hz : z ∈ S.2.1 i j) (hzc : z ∈ D.chart i)
    (h1 : ‖storedEval Y false (hitBase (P.physicalChart i) (storedMoser Y i false z))‖ < D.pointRadius / 2)
    (h2 : ‖storedEval Y false (hitBase (P.physicalChart j) (storedMoser Y j false (storedPoint Y i j z)))‖ < D.pointRadius / 2)
    {V : Set ℂ} {T : ℂ → Fin 2 → Fin 2 → ℂ} {Fc : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hVo : IsOpen V) (hV : Convex ℝ V) (hTd : DifferentiableOn ℂ T V)
    (hTdet : ∀ u ∈ V, (matDeriv 1 T u).det ≠ 0)
    (hFc : IsOpticalFundamentalOn V (opticalPotential T) Fc)
    (hτV : Y (.hitTime i j) z ∈ V)
    (hread : TP4NativeReadsNear P Y g S.2.1 S.2.2.1 S.2.2.2.1 S.2.2.2.2.2.1 i z T) :
    storedOptical Y i j false z = !![1, 0; 0, Y (.multiplier i j false) z] * Fc (Y (.hitTime i j) z) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := phys
  obtain ⟨U₀, O, φ, α, c, Q, _, _, _, _, _⟩ := S
  obtain ⟨hα, -, hball⟩ := hN
  obtain ⟨hU, -, -, -, -, -, -, -, -, hrel⟩ := hG
  obtain ⟨hφ, hc, -⟩ := hrel i j z hz
  have hzU : z ∈ U₀ i := by rw [hU]; exact hzc
  obtain ⟨A, B, x, w, e, f, U, G, F, unit, si, sj, htsg, hτ, -, hFw, h0, -, hode, hunit, -,
    hopt, -, -, -, -, -, hconf⟩ := hFr i j z hz
  obtain ⟨hUc, hin⟩ := hconf h1 (by rw [hφ]; exact h2)
  have h0U : (0 : ℂ) ∈ U := hFw.2.1
  have hx0 : x 0 = launchRayStart P Y i z := by
    rw [launchRayStart, ← h0]; exact ((hball (x 0) (hin 0 h0U)).1).symm
  have hr := hread A B x w e f U G htsg h0U hUc hx0 hode
  have hEq := d4c_tp4_witness_fundamental_eqOn hConvPre hFundEq hFrameCore (hα i z hzU) htsg hFw hUc hVo hV hTd hTdet hFc hr
  rw [hopt]
  show !![1, 0; 0, (unit : ℂ)] * F (Y (.hitTime i j) z) = !![1, 0; 0, Y (.multiplier i j false) z] * Fc (Y (.hitTime i j) z)
  rw [hEq ⟨hτ, hτV⟩, hunit, hc]

private theorem d4c_k5PD_last_eq_deriv {U : Set (Fin 6 → ℂ)} (_hUO : IsOpen U) {f : (Fin 6 → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {w : Fin 6 → ℂ} (hw : w ∈ U) :
    k5PD (Fin.last 5) f w = deriv (fun u : ℂ => f (Fin.snoc (α := fun _ => ℂ) (Fin.init w) u)) (w (Fin.last 5)) := by
  let e5 : Fin 6 → ℂ := Pi.single (Fin.last 5) (1 : ℂ)
  have hline : (fun t : ℂ => f (w + t • e5)) = fun t : ℂ => f (Fin.snoc (α := fun _ => ℂ) (Fin.init w) (w (Fin.last 5) + t)) := by
    funext t; congr 1; ext k
    refine Fin.lastCases ?_ (fun r => ?_) k
    · change w (Fin.last 5) + t * e5 (Fin.last 5) = Fin.snoc (α := fun _ => ℂ) (Fin.init w) (w (Fin.last 5) + t) (Fin.last 5)
      rw [Fin.snoc_last]; simp [e5]
    · have hne : r.castSucc ≠ Fin.last 5 := Fin.castSucc_ne_last r
      change w r.castSucc + t * e5 r.castSucc = Fin.snoc (α := fun _ => ℂ) (Fin.init w) (w (Fin.last 5) + t) r.castSucc
      rw [Fin.snoc_castSucc]; change w r.castSucc + t * e5 r.castSucc = w r.castSucc
      simp only [e5, Pi.single_eq_of_ne hne, mul_zero, add_zero]
  have hd1 : HasDerivAt (fun t : ℂ => f (w + t • e5)) (k5PD (Fin.last 5) f w) 0 := by
    have hl : HasDerivAt (fun t : ℂ => w + t • e5) e5 0 := by
      have h := (hasDerivAt_const (0 : ℂ) w).add ((hasDerivAt_id (0 : ℂ)).smul_const e5)
      rw [zero_add, one_smul] at h; exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hfd : HasFDerivAt f (fderiv ℂ f w) (w + (0 : ℂ) • e5) := by
      rw [zero_smul, add_zero]; exact (hf w hw).differentiableAt.hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hsn : Fin.snoc (α := fun _ => ℂ) (Fin.init w) (w (Fin.last 5)) = w := by
    ext k; refine Fin.lastCases (Fin.snoc_last _ _) (fun r => Fin.snoc_castSucc _ _ _) k
  have hda : DifferentiableAt ℂ (fun u : ℂ => f (Fin.snoc (α := fun _ => ℂ) (Fin.init w) u)) (w (Fin.last 5)) := by
    have hsn_d : DifferentiableAt ℂ (fun u : ℂ => Fin.snoc (α := fun _ => ℂ) (Fin.init w) u) (w (Fin.last 5)) :=
      differentiableAt_pi.mpr fun k => by
        refine Fin.lastCases ?_ (fun r => ?_) k
        · have e : (fun u : ℂ => Fin.snoc (α := fun _ => ℂ) (Fin.init w) u (Fin.last 5)) = id := funext fun u => Fin.snoc_last _ _
          rw [e]; exact differentiableAt_id
        · have e : (fun u : ℂ => Fin.snoc (α := fun _ => ℂ) (Fin.init w) u r.castSucc) = fun _ => Fin.init w r := funext fun u => Fin.snoc_castSucc _ _ _
          rw [e]; exact differentiableAt_const (Fin.init w r)
    have hfw : DifferentiableAt ℂ f (Fin.snoc (α := fun _ => ℂ) (Fin.init w) (w (Fin.last 5))) := by
      rw [hsn]; exact (hf w hw).differentiableAt
    exact hfw.comp (w (Fin.last 5)) hsn_d
  have hadd : HasDerivAt (fun t : ℂ => w (Fin.last 5) + t) 1 (0 : ℂ) := by
    have h := (hasDerivAt_const (0 : ℂ) (w (Fin.last 5))).add (hasDerivAt_id (0 : ℂ)); rw [zero_add] at h; exact h
  have hda' : HasDerivAt (fun u : ℂ => f (Fin.snoc (α := fun _ => ℂ) (Fin.init w) u)) (deriv (fun u : ℂ => f (Fin.snoc (α := fun _ => ℂ) (Fin.init w) u)) (w (Fin.last 5))) (w (Fin.last 5) + 0) := by
    rw [add_zero]; exact hda.hasDerivAt
  have hd2 := hda'.comp (0 : ℂ) hadd
  rw [mul_one] at hd2
  rw [hline] at hd1; exact hd1.unique hd2

private theorem d4c_an_iteratedDeriv {f : ℂ → ℂ} {v : ℂ} (hf : AnalyticAt ℂ f v) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) v := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem d4c_iteratedDeriv_eval_matrix {S : ℂ → Fin 2 → Fin 2 → ℂ} {U : Set ℂ} (hUO : IsOpen U)
    (hS : ∀ a b : Fin 2, AnalyticOnNhd ℂ (fun u => S u a b) U) (n : ℕ) {u : ℂ} (hu : u ∈ U) (a b : Fin 2) :
    iteratedDeriv n S u a b = iteratedDeriv n (fun t => S t a b) u := by
  induction n generalizing u a b with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hda : DifferentiableAt ℂ (iteratedDeriv n S) u := by
      have hpa : AnalyticOnNhd ℂ (iteratedDeriv n S) U := by
        intro v hv
        refine d4c_an_pi_mat fun p q => ?_
        have hcon : (fun t => iteratedDeriv n S t p q) =ᶠ[𝓝 v] fun t => iteratedDeriv n (fun s => S s p q) t :=
          Filter.Eventually.mono (hUO.mem_nhds hv) fun t ht => ih ht p q
        exact (d4c_an_iteratedDeriv (hS p q v hv) n).congr (hcon.mono fun _ h => h.symm)
      exact (hpa u hu).differentiableAt
    have h1 : HasDerivAt (fun t => iteratedDeriv n S t a b) (deriv (iteratedDeriv n S) u a b) u :=
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) b).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) a)).hasFDerivAt).comp_hasDerivAt u hda.hasDerivAt
    have h2 : HasDerivAt (fun t => iteratedDeriv n S t a b) (deriv (fun t => iteratedDeriv n (fun s => S s a b) t) u) u := by
      have hcon : (fun t => iteratedDeriv n S t a b) =ᶠ[𝓝 u] fun t => iteratedDeriv n (fun s => S s a b) t :=
        Filter.Eventually.mono (hUO.mem_nhds hu) fun t ht => ih ht a b
      exact ((d4c_an_iteratedDeriv (hS a b u hu) n).differentiableAt.hasDerivAt).congr_of_eventuallyEq hcon
    exact h1.unique h2

private theorem d4c_step4a_tp4T_and_potential
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {N d_κ : ℕ} (Y₁ Y₂ : ℂ → StoredRayTuple ℂ) (X₁ X₂ : ℂ → P9Pt → ℂ → MPt)
    (i : K5Chart) (z₀ : P9Pt) (hz₀ : CompactModelSky z₀)
    {rε_g rPt_g R'_g : ℝ} (hrε_g : 0 < rε_g) (hrPt_g : 0 < rPt_g) (h1R'_g : 1 < R'_g)
    (hGraphAn : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_g) ∧ ‖w 4‖ < R'_g ∧ ‖w 5‖ < R'_g}
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => Y₁ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) (ball 0 rε_g ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => Y₂ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) (ball 0 rε_g ×ˢ U₆))
    (hGraphJet : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_g) ∧ ‖w 4‖ < R'_g ∧ ‖w 5‖ < R'_g}
      D4cJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N (d_κ + 3 + N)
        (fun u => Y₁ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
        (fun u => Y₂ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])))
    (hGraph0 : ∀ᶠ w : MPt × K5Dir in 𝓝 ((0 : MPt), launchRayAngle z₀), Y₁ 0 (.graph i) w = Y₂ 0 (.graph i) w)
    {rε_x r_zx ρ_x : ℝ} (hrε_x : 0 < rε_x) (hr_zx : 0 < r_zx) (hρ_x : 0 < ρ_x)
    (hX : let W₆ : Set (Fin 6 → ℂ) := {w | Fin.init w ∈ ball z₀ r_zx ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x}
      (∀ w ∈ W₆, X₁ 0 (Fin.init w) (w 5) = X₂ 0 (Fin.init w) (w 5)) ∧
      (∀ w ∈ W₆, (∀ s ∈ ({0, 1, 3, 5} : Finset (Fin 6)), w s = 0) → X₁ 0 (Fin.init w) (w 5) = 0) ∧
      ∀ a : Index,
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => X₁ q.1 (Fin.init q.2) (q.2 5) a) (ball 0 rε_x ×ˢ W₆) ∧
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => X₂ q.1 (Fin.init q.2) (q.2 5) a) (ball 0 rε_x ×ˢ W₆) ∧
        D4cJetEq ({0, 1, 3, 5} : Finset (Fin 6)) W₆ N (d_κ + 3 + N)
          (fun q => X₁ q.1 (Fin.init q.2) (q.2 5) a) (fun q => X₂ q.1 (Fin.init q.2) (q.2 5) a))
    {r_det : ℝ} (hr_det : 0 < r_det)
    (hDet : ∀ ε ∈ ball (0 : ℂ) r_det, ∀ z ∈ ball z₀ r_det, ∀ u ∈ ball (0 : ℂ) r_det,
      (matDeriv 1 (tp4T Y₁ X₁ i ε z) u).det ≠ 0 ∧ (matDeriv 1 (tp4T Y₂ X₂ i ε z) u).det ≠ 0) :
    ∃ rε_t r_zt ρ_t : ℝ, 0 < rε_t ∧ 0 < r_zt ∧ 0 < ρ_t ∧ rε_t ≤ r_det ∧ r_zt ≤ r_det ∧ ρ_t ≤ r_det ∧
      let W₆ : Set (Fin 6 → ℂ) := {w | Fin.init w ∈ ball z₀ r_zt ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_t}
      (∀ w ∈ W₆, tp4T Y₁ X₁ i 0 (Fin.init w) (w 5) = tp4T Y₂ X₂ i 0 (Fin.init w) (w 5)) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => opticalPotential (tp4T Y₁ X₁ i q.1 (Fin.init q.2)) (q.2 5)) (ball 0 rε_t ×ˢ W₆) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => opticalPotential (tp4T Y₂ X₂ i q.1 (Fin.init q.2)) (q.2 5)) (ball 0 rε_t ×ˢ W₆) ∧
      D4cJetEq ({0, 1, 3, 5} : Finset (Fin 6)) W₆ N d_κ
        (fun q => opticalPotential (tp4T Y₁ X₁ i q.1 (Fin.init q.2)) (q.2 5))
        (fun q => opticalPotential (tp4T Y₂ X₂ i q.1 (Fin.init q.2)) (q.2 5)) := by
  let U₆g : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_g) ∧ ‖w 4‖ < R'_g ∧ ‖w 5‖ < R'_g}
  have hU₆gO : IsOpen U₆g := d4c_isOpen_U6 rPt_g R'_g
  let S6 : Finset (Fin 6) := {0, 1, 2, 3}
  let G₁ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => Y₁ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])
  let G₂ : ℂ × (Fin 6 → ℂ) → ℂ := fun u => Y₂ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])
  -- Second angular partial derivatives `H_k a b` on `U₆g` via tangential Engine Clause 2a (zero loss!)
  let H₁ : Fin 2 → Fin 2 → ℂ × (Fin 6 → ℂ) → ℂ := fun a b u =>
    k5PD (Fin.natAdd 4 a) (fun w => k5PD (Fin.natAdd 4 b) (fun w' => G₁ (u.1, w')) w) u.2
  let H₂ : Fin 2 → Fin 2 → ℂ × (Fin 6 → ℂ) → ℂ := fun a b u =>
    k5PD (Fin.natAdd 4 a) (fun w => k5PD (Fin.natAdd 4 b) (fun w' => G₂ (u.1, w')) w) u.2
  have hH_props : ∀ a b : Fin 2,
      AnalyticOnNhd ℂ (H₁ a b) (ball 0 rε_g ×ˢ U₆g) ∧
      AnalyticOnNhd ℂ (H₂ a b) (ball 0 rε_g ×ˢ U₆g) ∧
      D4cJetEq S6 U₆g N (d_κ + 3 + N) (H₁ a b) (H₂ a b) := fun a b => by
    have hnb : Fin.natAdd 4 b ∉ S6 := by fin_cases b <;> decide
    have hna : Fin.natAdd 4 a ∉ S6 := by fin_cases a <;> decide
    have h1 := (hEng.2.1 6 S6 U₆g rε_g N (d_κ + 3 + N) G₁ G₂ hU₆gO hrε_g hGraphAn.1 hGraphAn.2 hGraphJet).1 _ hnb
    have ha1 := d4c_an_k5PD_joint hGraphAn.1 (Fin.natAdd 4 b)
    have ha2 := d4c_an_k5PD_joint hGraphAn.2 (Fin.natAdd 4 b)
    have h2 := (hEng.2.1 6 S6 U₆g rε_g N (d_κ + 3 + N) _ _ hU₆gO hrε_g ha1 ha2 h1).1 _ hna
    exact ⟨d4c_an_k5PD_joint ha1 (Fin.natAdd 4 a), d4c_an_k5PD_joint ha2 (Fin.natAdd 4 a), h2⟩
  have hH_eq_hess : ∀ (Y : StoredRayTuple ℂ) (a b : Fin 2) (x : MPt) (q : K5Dir),
      let w := Fin.append (d4cPointEquiv.symm x) q
      w ∈ U₆g →
      AnalyticOnNhd ℂ (fun w' : Fin 6 → ℂ => Y (.graph i) (fun idx => w' (Fin.castAdd 2 (finProdFinEquiv idx)), ![w' 4, w' 5])) U₆g →
      k5PD (Fin.natAdd 4 a) (fun w' => k5PD (Fin.natAdd 4 b) (fun w'' =>
        Y (.graph i) (fun idx => w'' (Fin.castAdd 2 (finProdFinEquiv idx)), ![w'' 4, w'' 5])) w') w =
        nativeAngleHessian (fun q' => Y (.graph i) (x, q')) q a b := by
    intro Y a b x q w hwU hAn
    let ι : K5Dir → (Fin 6 → ℂ) := fun q' => Fin.append (d4cPointEquiv.symm x) q'
    let L : K5Dir →L[ℂ] (Fin 6 → ℂ) := ContinuousLinearMap.pi fun s => Fin.addCases (m := 4) (n := 2)
      (fun _ => (0 : K5Dir →L[ℂ] ℂ)) (fun r => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) r) s
    have hι_fd : ∀ q' : K5Dir, HasFDerivAt ι L q' := fun q' => by
      rw [hasFDerivAt_pi]; intro s; refine Fin.addCases (m := 4) (n := 2) (fun k => ?_) (fun r => ?_) s
      · have he : (fun u => ι u (Fin.castAdd 2 k)) = fun _ => d4cPointEquiv.symm x k := funext fun u => Fin.append_left _ _ k
        rw [he, Fin.addCases_left]; exact hasFDerivAt_const _ q'
      · have he : (fun u => ι u (Fin.natAdd 4 r)) = fun u => u r := funext fun u => Fin.append_right _ _ r
        rw [he, Fin.addCases_right]; exact hasFDerivAt_apply r q'
    have hL_single : ∀ r : Fin 2, L (Pi.single r (1 : ℂ)) = Pi.single (Fin.natAdd 4 r) (1 : ℂ) := fun r => by
      ext s; refine Fin.addCases (m := 4) (n := 2) (fun k => ?_) (fun t => ?_) s
      · have hne : Fin.castAdd 2 k ≠ Fin.natAdd 4 r := fun h => by have := congrArg Fin.val h; simp at this; omega
        simp [L, Pi.single_eq_of_ne hne]
      · by_cases htr : t = r
        · subst htr; simp [L]
        · have hne : Fin.natAdd 4 t ≠ Fin.natAdd 4 r := fun h => htr (by have := congrArg Fin.val h; simp at this; omega)
          simp [L, Pi.single_eq_of_ne htr, Pi.single_eq_of_ne hne]
    have hcomp_eq : ∀ q' : K5Dir,
        Y (.graph i) (fun idx => ι q' (Fin.castAdd 2 (finProdFinEquiv idx)), ![ι q' 4, ι q' 5]) =
          Y (.graph i) (x, q') := fun q' => by
      have hx : (fun idx => ι q' (Fin.castAdd 2 (finProdFinEquiv idx))) = x := by
        ext idx; simp [ι, Fin.append_left, d4c_pointEquiv_symm_apply]
      have hq : ![ι q' 4, ι q' 5] = q' := by
        ext r; fin_cases r
        · change ι q' (Fin.natAdd 4 (0 : Fin 2)) = q' 0; exact Fin.append_right _ _ (0 : Fin 2)
        · change ι q' (Fin.natAdd 4 (1 : Fin 2)) = q' 1; exact Fin.append_right _ _ (1 : Fin 2)
      rw [hx, hq]
    have h1_ev : ∀ᶠ q' in 𝓝 q,
        k5PD (Fin.natAdd 4 b) (fun w'' => Y (.graph i) (fun idx => w'' (Fin.castAdd 2 (finProdFinEquiv idx)), ![w'' 4, w'' 5])) (ι q') =
          fderiv ℂ (fun v => Y (.graph i) (x, v)) q' (Pi.single b 1) := by
      have hι_mem : ∀ᶠ q' in 𝓝 q, ι q' ∈ U₆g := (hι_fd q).continuousAt.preimage_mem_nhds (hU₆gO.mem_nhds hwU)
      filter_upwards [hι_mem] with q' hq'
      have hc := (hAn (ι q') hq').differentiableAt.hasFDerivAt.comp q' (hι_fd q')
      have hcf : fderiv ℂ (fun v => Y (.graph i) (x, v)) q' =
          (fderiv ℂ (fun w'' => Y (.graph i) (fun idx => w'' (Fin.castAdd 2 (finProdFinEquiv idx)), ![w'' 4, w'' 5])) (ι q')).comp L := by
        have h' := hc.congr_of_eventuallyEq (Eventually.of_forall fun q'' => (hcomp_eq q'').symm)
        exact h'.fderiv
      rw [hcf, ContinuousLinearMap.comp_apply, hL_single b]; rfl
    have hpd_an : AnalyticAt ℂ (fun w' => k5PD (Fin.natAdd 4 b) (fun w'' =>
        Y (.graph i) (fun idx => w'' (Fin.castAdd 2 (finProdFinEquiv idx)), ![w'' 4, w'' 5])) w') w := by
      have heq : ∀ᶠ p' in 𝓝 w, k5PD (Fin.natAdd 4 b) (fun w'' =>
          Y (.graph i) (fun idx => w'' (Fin.castAdd 2 (finProdFinEquiv idx)), ![w'' 4, w'' 5])) p' =
          fderiv ℂ (fun w'' => Y (.graph i) (fun idx => w'' (Fin.castAdd 2 (finProdFinEquiv idx)), ![w'' 4, w'' 5])) p' (Pi.single (Fin.natAdd 4 b) 1) :=
        Eventually.of_forall fun _ => rfl
      exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single (Fin.natAdd 4 b) (1 : ℂ))).analyticAt _ |>.comp (hAn w hwU).fderiv)
    have hc2 := (hpd_an.differentiableAt.hasFDerivAt.comp q (hι_fd q)).congr_of_eventuallyEq (h1_ev.mono fun _ h => h.symm)
    unfold nativeAngleHessian k5PD
    rw [hc2.fderiv, ContinuousLinearMap.comp_apply, hL_single a]; rfl
  -- Shrink `(rε_t, r_zt, ρ_t)` so `Φ_k` maps into `U₆g`, stays inside `ball 0 r_det`, and `Y₁ 0 (.graph i) = Y₂ 0 (.graph i)` on the flat slice!
  have hW₆xO : IsOpen {w : Fin 6 → ℂ | Fin.init w ∈ ball z₀ r_zx ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x} :=
    d4c_isOpen_W6 _ _ _
  have hw0_in : Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ) ∈ {w : Fin 6 → ℂ | Fin.init w ∈ ball z₀ r_zx ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x} :=
    ⟨by rw [Fin.init_snoc]; exact Metric.mem_ball_self hr_zx, by rw [Fin.snoc_last]; exact Metric.mem_ball_self hρ_x⟩
  have hX0_0 : X₁ 0 z₀ 0 = 0 ∧ X₂ 0 z₀ 0 = 0 := by
    have h1 := hX.2.1 (Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ)) hw0_in (fun s hs => by
      fin_cases s <;> simp at hs
      · exact (Fin.snoc_castSucc (α := fun _ => ℂ) (0 : ℂ) z₀ (0 : Fin 5)).trans hz₀.1.1
      · exact (Fin.snoc_castSucc (α := fun _ => ℂ) (0 : ℂ) z₀ (1 : Fin 5)).trans hz₀.1.2.1
      · exact (Fin.snoc_castSucc (α := fun _ => ℂ) (0 : ℂ) z₀ (3 : Fin 5)).trans hz₀.1.2.2
      · exact Fin.snoc_last (α := fun _ => ℂ) (0 : ℂ) z₀)
    have h2 := hX.1 (Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ)) hw0_in
    rw [Fin.init_snoc, show Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ) (5 : Fin 6) = 0 from Fin.snoc_last _ _] at h1 h2
    exact ⟨h1, h2.symm.trans h1⟩
  let Φ₁ : ℂ × (Fin 6 → ℂ) → (Fin 6 → ℂ) := fun q => Fin.append (d4cPointEquiv.symm (X₁ q.1 (Fin.init q.2) (q.2 5))) ![q.2 2, q.2 4]
  let Φ₂ : ℂ × (Fin 6 → ℂ) → (Fin 6 → ℂ) := fun q => Fin.append (d4cPointEquiv.symm (X₂ q.1 (Fin.init q.2) (q.2 5))) ![q.2 2, q.2 4]
  have hΦ_an0 : AnalyticAt ℂ Φ₁ (0, Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ)) ∧
      AnalyticAt ℂ Φ₂ (0, Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ)) :=
    ⟨d4c_an_pi fun s => Fin.addCases (m := 4) (n := 2)
        (fun k => by
          have he : (fun q => Φ₁ q (Fin.castAdd 2 k)) = fun q => X₁ q.1 (Fin.init q.2) (q.2 5) (finProdFinEquiv.symm k) :=
            funext fun q => by simp [Φ₁, Fin.append_left, d4c_pointEquiv_symm_apply]
          rw [he]; exact (hX.2.2 _).1 _ ⟨Metric.mem_ball_self hrε_x, hw0_in⟩)
        (fun r => by
          fin_cases r
          · change AnalyticAt ℂ (fun q => Φ₁ q (Fin.natAdd 4 (0 : Fin 2))) _
            have he : (fun q => Φ₁ q (Fin.natAdd 4 (0 : Fin 2))) = fun q => q.2 2 := funext fun q => Fin.append_right _ _ (0 : Fin 2)
            rw [he]; exact d4c_an_comp_of analyticAt_snd (d4c_an_proj 2 _)
          · change AnalyticAt ℂ (fun q => Φ₁ q (Fin.natAdd 4 (1 : Fin 2))) _
            have he : (fun q => Φ₁ q (Fin.natAdd 4 (1 : Fin 2))) = fun q => q.2 4 := funext fun q => Fin.append_right _ _ (1 : Fin 2)
            rw [he]; exact d4c_an_comp_of analyticAt_snd (d4c_an_proj 4 _)) s,
     d4c_an_pi fun s => Fin.addCases (m := 4) (n := 2)
        (fun k => by
          have he : (fun q => Φ₂ q (Fin.castAdd 2 k)) = fun q => X₂ q.1 (Fin.init q.2) (q.2 5) (finProdFinEquiv.symm k) :=
            funext fun q => by simp [Φ₂, Fin.append_left, d4c_pointEquiv_symm_apply]
          rw [he]; exact (hX.2.2 _).2.1 _ ⟨Metric.mem_ball_self hrε_x, hw0_in⟩)
        (fun r => by
          fin_cases r
          · change AnalyticAt ℂ (fun q => Φ₂ q (Fin.natAdd 4 (0 : Fin 2))) _
            have he : (fun q => Φ₂ q (Fin.natAdd 4 (0 : Fin 2))) = fun q => q.2 2 := funext fun q => Fin.append_right _ _ (0 : Fin 2)
            rw [he]; exact d4c_an_comp_of analyticAt_snd (d4c_an_proj 2 _)
          · change AnalyticAt ℂ (fun q => Φ₂ q (Fin.natAdd 4 (1 : Fin 2))) _
            have he : (fun q => Φ₂ q (Fin.natAdd 4 (1 : Fin 2))) = fun q => q.2 4 := funext fun q => Fin.append_right _ _ (1 : Fin 2)
            rw [he]; exact d4c_an_comp_of analyticAt_snd (d4c_an_proj 4 _)) s⟩
  have hΦ0_mem : Φ₁ (0, Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ)) ∈ U₆g ∧
      Φ₂ (0, Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ)) ∈ U₆g := by
    have h2 : Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ) (2 : Fin 6) = z₀ 2 := Fin.snoc_castSucc _ _ (2 : Fin 5)
    have h4 : Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ) (4 : Fin 6) = z₀ 4 := Fin.snoc_castSucc _ _ (4 : Fin 5)
    have h5 : Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ) (5 : Fin 6) = 0 := Fin.snoc_last (α := fun _ => ℂ) (0 : ℂ) z₀
    refine ⟨⟨fun k => by simp [Φ₁, Fin.append_left, Fin.init_snoc, h5, hX0_0.1, hrPt_g],
        by dsimp only [Φ₁]; rw [show (4 : Fin 6) = Fin.natAdd 4 (0 : Fin 2) from rfl, Fin.append_right]; simpa [h2] using lt_of_le_of_lt hz₀.2.1 h1R'_g,
        by dsimp only [Φ₁]; rw [show (5 : Fin 6) = Fin.natAdd 4 (1 : Fin 2) from rfl, Fin.append_right]; simpa [h4] using lt_of_le_of_lt hz₀.2.2 h1R'_g⟩,
      ⟨fun k => by simp [Φ₂, Fin.append_left, Fin.init_snoc, h5, hX0_0.2, hrPt_g],
        by dsimp only [Φ₂]; rw [show (4 : Fin 6) = Fin.natAdd 4 (0 : Fin 2) from rfl, Fin.append_right]; simpa [h2] using lt_of_le_of_lt hz₀.2.1 h1R'_g,
        by dsimp only [Φ₂]; rw [show (5 : Fin 6) = Fin.natAdd 4 (1 : Fin 2) from rfl, Fin.append_right]; simpa [h4] using lt_of_le_of_lt hz₀.2.2 h1R'_g⟩⟩
  obtain ⟨ρ_g0, hρ_g0, hGraph0_ball⟩ := Metric.eventually_nhds_iff_ball.mp hGraph0
  have hBox_ev : ∀ᶠ q : ℂ × (Fin 6 → ℂ) in 𝓝 ((0 : ℂ), Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ)),
      Φ₁ q ∈ U₆g ∧ Φ₂ q ∈ U₆g ∧
      dist (X₁ 0 (Fin.init q.2) (q.2 5)) 0 < ρ_g0 ∧ dist (launchRayAngle (Fin.init q.2)) (launchRayAngle z₀) < ρ_g0 := by
    have h1 := hΦ_an0.1.continuousAt.preimage_mem_nhds (hU₆gO.mem_nhds hΦ0_mem.1)
    have h2 := hΦ_an0.2.continuousAt.preimage_mem_nhds (hU₆gO.mem_nhds hΦ0_mem.2)
    have h3 : ∀ᶠ q : ℂ × (Fin 6 → ℂ) in 𝓝 ((0 : ℂ), Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ)),
        dist (X₁ 0 (Fin.init q.2) (q.2 5)) 0 < ρ_g0 := by
      have hc : ContinuousAt (fun q : ℂ × (Fin 6 → ℂ) => X₁ 0 (Fin.init q.2) (q.2 5)) (0, Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ)) :=
        (d4c_an_pi fun a => d4c_an_comp_of ((analyticAt_const (v := (0 : ℂ)) (x := ((0 : ℂ), Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ)))).prod analyticAt_snd) ((hX.2.2 a).1 (0, Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ)) ⟨Metric.mem_ball_self hrε_x, hw0_in⟩)).continuousAt
      exact hc.preimage_mem_nhds ((isOpen_ball (x := (0 : MPt)) (ε := ρ_g0)).mem_nhds (by
        dsimp only; rw [Fin.init_snoc, show Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ) (5 : Fin 6) = 0 from Fin.snoc_last _ _, hX0_0.1]
        exact Metric.mem_ball_self hρ_g0))
    have h4 : ∀ᶠ q : ℂ × (Fin 6 → ℂ) in 𝓝 ((0 : ℂ), Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ)),
        dist (launchRayAngle (Fin.init q.2)) (launchRayAngle z₀) < ρ_g0 := by
      have hc : Continuous (fun q : ℂ × (Fin 6 → ℂ) => launchRayAngle (Fin.init q.2)) :=
        continuous_pi fun r => by fin_cases r; exact (continuous_apply (2 : Fin 6)).comp continuous_snd; exact (continuous_apply (4 : Fin 6)).comp continuous_snd
      exact hc.continuousAt.preimage_mem_nhds ((isOpen_ball (x := launchRayAngle z₀) (ε := ρ_g0)).mem_nhds (by
        rw [Fin.init_snoc]; exact Metric.mem_ball_self hρ_g0))
    filter_upwards [h1, h2, h3, h4] with q a b c d; exact ⟨a, b, c, d⟩
  obtain ⟨r_t0, hr_t0, hBt⟩ := Metric.eventually_nhds_iff_ball.mp hBox_ev
  let rε_t : ℝ := min r_t0 (min rε_g (min rε_x r_det))
  let r_zt : ℝ := min r_t0 (min r_zx r_det)
  let ρ_t : ℝ := min r_t0 (min ρ_x r_det)
  have hrε_t : 0 < rε_t := lt_min hr_t0 (lt_min hrε_g (lt_min hrε_x hr_det))
  have hr_zt : 0 < r_zt := lt_min hr_t0 (lt_min hr_zx hr_det)
  have hρ_t : 0 < ρ_t := lt_min hr_t0 (lt_min hρ_x hr_det)
  let W₆ : Set (Fin 6 → ℂ) := {w | Fin.init w ∈ ball z₀ r_zt ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_t}
  have hW₆O : IsOpen W₆ :=
    d4c_isOpen_W6 _ _ _
  have hW₆_sub_x : W₆ ⊆ {w | Fin.init w ∈ ball z₀ r_zx ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x} := fun w hw =>
    ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hw.1,
     Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hw.2⟩
  have hBt_on : ∀ q ∈ ball (0 : ℂ) rε_t ×ˢ W₆,
      Φ₁ q ∈ U₆g ∧ Φ₂ q ∈ U₆g ∧
      dist (X₁ 0 (Fin.init q.2) (q.2 5)) 0 < ρ_g0 ∧ dist (launchRayAngle (Fin.init q.2)) (launchRayAngle z₀) < ρ_g0 := fun q hq => by
    refine hBt q ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (min_le_left _ _), ?_⟩
    rw [dist_pi_lt_iff hr_t0]; intro k; refine Fin.lastCases ?_ (fun r => ?_) k
    · change dist (q.2 (Fin.last 5)) (Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ) (Fin.last 5)) < r_t0
      rw [Fin.snoc_last]; exact lt_of_lt_of_le (Metric.mem_ball.mp hq.2.2) (min_le_left _ _)
    · change dist (q.2 r.castSucc) (Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ) r.castSucc) < r_t0
      rw [Fin.snoc_castSucc]; exact lt_of_le_of_lt (dist_le_pi_dist (Fin.init q.2) z₀ r) (lt_of_lt_of_le (Metric.mem_ball.mp hq.2.1) (min_le_left _ _))
  -- Compose `H_k a b` with `Φ_k` via Engine Clause 3b to get `tp4T` at order `d_κ + 3`!
  let T₆ : Finset (Fin 6) := {0, 1, 3, 5}
  have hΦ_props : ∀ s : Fin 6,
      AnalyticOnNhd ℂ (fun q => Φ₁ q s) (ball 0 rε_t ×ˢ W₆) ∧
      AnalyticOnNhd ℂ (fun q => Φ₂ q s) (ball 0 rε_t ×ˢ W₆) ∧
      D4cJetEq T₆ W₆ N (d_κ + 3 + N) (fun q => Φ₁ q s) (fun q => Φ₂ q s) :=
    Fin.addCases (m := 4) (n := 2)
      (fun k => by
        have e1 : (fun q => Φ₁ q (Fin.castAdd 2 k)) = fun q => X₁ q.1 (Fin.init q.2) (q.2 5) (finProdFinEquiv.symm k) :=
          funext fun q => by simp [Φ₁, Fin.append_left, d4c_pointEquiv_symm_apply]
        have e2 : (fun q => Φ₂ q (Fin.castAdd 2 k)) = fun q => X₂ q.1 (Fin.init q.2) (q.2 5) (finProdFinEquiv.symm k) :=
          funext fun q => by simp [Φ₂, Fin.append_left, d4c_pointEquiv_symm_apply]
        rw [e1, e2]
        exact ⟨((hX.2.2 _).1).mono (Set.prod_mono (Metric.ball_subset_ball (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))) hW₆_sub_x),
          ((hX.2.2 _).2.1).mono (Set.prod_mono (Metric.ball_subset_ball (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))) hW₆_sub_x),
          d4c_jet_restrict hId hW₆xO hW₆O hW₆_sub_x (hX.2.2 _).2.2⟩)
      (fun r => by
        fin_cases r
        · change AnalyticOnNhd ℂ (fun q => Φ₁ q (Fin.natAdd 4 (0 : Fin 2))) _ ∧ AnalyticOnNhd ℂ (fun q => Φ₂ q (Fin.natAdd 4 (0 : Fin 2))) _ ∧
            D4cJetEq T₆ W₆ N (d_κ + 3 + N) (fun q => Φ₁ q (Fin.natAdd 4 (0 : Fin 2))) (fun q => Φ₂ q (Fin.natAdd 4 (0 : Fin 2)))
          have e1 : (fun q => Φ₁ q (Fin.natAdd 4 (0 : Fin 2))) = fun q => q.2 2 := funext fun q => Fin.append_right _ _ (0 : Fin 2)
          have e2 : (fun q => Φ₂ q (Fin.natAdd 4 (0 : Fin 2))) = fun q => q.2 2 := funext fun q => Fin.append_right _ _ (0 : Fin 2)
          rw [e1, e2]; exact ⟨fun q _ => d4c_an_comp_of analyticAt_snd (d4c_an_proj 2 q.2), fun q _ => d4c_an_comp_of analyticAt_snd (d4c_an_proj 2 q.2),
            fun l _ => by simpa [ampTaylorCoeff] using d4c_ideal_zero hW₆O _⟩
        · change AnalyticOnNhd ℂ (fun q => Φ₁ q (Fin.natAdd 4 (1 : Fin 2))) _ ∧ AnalyticOnNhd ℂ (fun q => Φ₂ q (Fin.natAdd 4 (1 : Fin 2))) _ ∧
            D4cJetEq T₆ W₆ N (d_κ + 3 + N) (fun q => Φ₁ q (Fin.natAdd 4 (1 : Fin 2))) (fun q => Φ₂ q (Fin.natAdd 4 (1 : Fin 2)))
          have e1 : (fun q => Φ₁ q (Fin.natAdd 4 (1 : Fin 2))) = fun q => q.2 4 := funext fun q => Fin.append_right _ _ (1 : Fin 2)
          have e2 : (fun q => Φ₂ q (Fin.natAdd 4 (1 : Fin 2))) = fun q => q.2 4 := funext fun q => Fin.append_right _ _ (1 : Fin 2)
          rw [e1, e2]; exact ⟨fun q _ => d4c_an_comp_of analyticAt_snd (d4c_an_proj 4 q.2), fun q _ => d4c_an_comp_of analyticAt_snd (d4c_an_proj 4 q.2),
            fun l _ => by simpa [ampTaylorCoeff] using d4c_ideal_zero hW₆O _⟩)
  have htp4_eq_H : ∀ (a b : Fin 2), ∀ q ∈ ball (0 : ℂ) rε_t ×ˢ W₆,
      tp4T Y₁ X₁ i q.1 (Fin.init q.2) (q.2 5) a b = H₁ a b (q.1, Φ₁ q) ∧
      tp4T Y₂ X₂ i q.1 (Fin.init q.2) (q.2 5) a b = H₂ a b (q.1, Φ₂ q) := fun a b q hq => by
    have hang : ![q.2 2, q.2 4] = launchRayAngle (Fin.init q.2) := rfl
    have h1 := hH_eq_hess (Y₁ q.1) a b (X₁ q.1 (Fin.init q.2) (q.2 5)) (launchRayAngle (Fin.init q.2))
      (by simpa [Φ₁, hang] using (hBt_on q hq).1)
      (fun w' hw' => d4c_an_slice_snd (hGraphAn.1 (q.1, w') ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hq.1, hw'⟩))
    have h2 := hH_eq_hess (Y₂ q.1) a b (X₂ q.1 (Fin.init q.2) (q.2 5)) (launchRayAngle (Fin.init q.2))
      (by simpa [Φ₂, hang] using (hBt_on q hq).2.1)
      (fun w' hw' => d4c_an_slice_snd (hGraphAn.2 (q.1, w') ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hq.1, hw'⟩))
    exact ⟨h1.symm, h2.symm⟩
  have hT_props : ∀ a b : Fin 2,
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => tp4T Y₁ X₁ i q.1 (Fin.init q.2) (q.2 5) a b) (ball 0 rε_t ×ˢ W₆) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => tp4T Y₂ X₂ i q.1 (Fin.init q.2) (q.2 5) a b) (ball 0 rε_t ×ˢ W₆) ∧
      D4cJetEq T₆ W₆ N (d_κ + 3)
        (fun q => tp4T Y₁ X₁ i q.1 (Fin.init q.2) (q.2 5) a b)
        (fun q => tp4T Y₂ X₂ i q.1 (Fin.init q.2) (q.2 5) a b) := fun a b => by
    have hc := hEng.2.2.1.2 6 6 T₆ S6 W₆ U₆g rε_t N (d_κ + 3 + N) Φ₁ Φ₂ (H₁ a b) (H₂ a b)
      hW₆O hU₆gO hrε_t (Nat.le_add_left N _)
      (fun s => (hΦ_props s).1) (fun s => (hΦ_props s).2.1)
      (fun q hq => ⟨(hBt_on q hq).1, (hBt_on q hq).2.1⟩)
      (fun w hw => by dsimp only [Φ₁, Φ₂]; rw [hX.1 w (hW₆_sub_x hw)])
      (fun w hw hw0 s hs => by
        have hx0 := hX.2.1 w (hW₆_sub_x hw) hw0
        fin_cases s <;> simp [S6] at hs <;> [exact (Fin.append_left _ _ (0 : Fin 4)).trans (by simp [hx0]);
          exact (Fin.append_left _ _ (1 : Fin 4)).trans (by simp [hx0]);
          exact (Fin.append_left _ _ (2 : Fin 4)).trans (by simp [hx0]);
          exact (Fin.append_left _ _ (3 : Fin 4)).trans (by simp [hx0])])
      (fun s => (hΦ_props s).2.2)
      ((hH_props a b).1.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))) Subset.rfl))
      ((hH_props a b).2.1.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))) Subset.rfl))
      (hH_props a b).2.2
    rw [Nat.add_sub_cancel] at hc
    refine ⟨fun q hq => (d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun s => (hΦ_props s).1 q hq))
        ((hH_props a b).1 (q.1, Φ₁ q) ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hq.1, (hBt_on q hq).1⟩)).congr
        (Filter.Eventually.mono ((isOpen_ball.prod hW₆O).mem_nhds hq) fun p hp => (htp4_eq_H a b p hp).1.symm),
      fun q hq => (d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun s => (hΦ_props s).2.1 q hq))
        ((hH_props a b).2.1 (q.1, Φ₂ q) ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hq.1, (hBt_on q hq).2.1⟩)).congr
        (Filter.Eventually.mono ((isOpen_ball.prod hW₆O).mem_nhds hq) fun p hp => (htp4_eq_H a b p hp).2.symm),
      fun l hl => (hId 6 T₆ W₆ hW₆O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hc l hl) fun w hw =>
        d4c_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_t)) fun ε hε => by
          dsimp only; rw [(htp4_eq_H a b (ε, w) ⟨hε, hw⟩).1, (htp4_eq_H a b (ε, w) ⟨hε, hw⟩).2]) l⟩
  have hT0_eq : ∀ w ∈ W₆, tp4T Y₁ X₁ i 0 (Fin.init w) (w 5) = tp4T Y₂ X₂ i 0 (Fin.init w) (w 5) := fun w hw => by
    have hbt := hBt_on (0, w) ⟨Metric.mem_ball_self hrε_t, hw⟩
    have hx := hX.1 w (hW₆_sub_x hw)
    have hgr_ev : (fun q' : K5Dir => Y₁ 0 (.graph i) (X₁ 0 (Fin.init w) (w 5), q')) =ᶠ[𝓝 (launchRayAngle (Fin.init w))]
        fun q' => Y₂ 0 (.graph i) (X₂ 0 (Fin.init w) (w 5), q') := by
      have hmem : (X₁ 0 (Fin.init w) (w 5), launchRayAngle (Fin.init w)) ∈ ball ((0 : MPt), launchRayAngle z₀) ρ_g0 := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hbt.2.2.1, hbt.2.2.2⟩
      have hev := (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (isOpen_ball.mem_nhds hmem)
      filter_upwards [hev] with q' hq'
      rw [← hx]; exact hGraph0_ball _ hq'
    ext a b; unfold tp4T nativeAngleHessian
    have hf1 : fderiv ℂ (fun q' => Y₁ 0 (.graph i) (X₁ 0 (Fin.init w) (w 5), q')) =ᶠ[𝓝 (launchRayAngle (Fin.init w))]
        fderiv ℂ (fun q' => Y₂ 0 (.graph i) (X₂ 0 (Fin.init w) (w 5), q')) := hgr_ev.fderiv
    have hf2 : (fun v => fderiv ℂ (fun q' => Y₁ 0 (.graph i) (X₁ 0 (Fin.init w) (w 5), q')) v (Pi.single b 1)) =ᶠ[𝓝 (launchRayAngle (Fin.init w))]
        fun v => fderiv ℂ (fun q' => Y₂ 0 (.graph i) (X₂ 0 (Fin.init w) (w 5), q')) v (Pi.single b 1) :=
      hf1.mono fun v hv => congrArg (fun L => L (Pi.single b 1)) hv
    rw [hf2.fderiv_eq]
  -- Propagate `matDeriv 1, 2, 3 (tp4T)` via Engine Clause 2b (3 times)
  have hMD : ∀ (n : ℕ), n ≤ 3 → ∀ a b : Fin 2,
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => matDeriv n (tp4T Y₁ X₁ i q.1 (Fin.init q.2)) (q.2 5) a b) (ball 0 rε_t ×ˢ W₆) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => matDeriv n (tp4T Y₂ X₂ i q.1 (Fin.init q.2)) (q.2 5) a b) (ball 0 rε_t ×ˢ W₆) ∧
      (∀ w ∈ W₆, matDeriv n (tp4T Y₁ X₁ i 0 (Fin.init w)) (w 5) a b = matDeriv n (tp4T Y₂ X₂ i 0 (Fin.init w)) (w 5) a b) ∧
      D4cJetEq T₆ W₆ N (d_κ + 3 - n)
        (fun q => matDeriv n (tp4T Y₁ X₁ i q.1 (Fin.init q.2)) (q.2 5) a b)
        (fun q => matDeriv n (tp4T Y₂ X₂ i q.1 (Fin.init q.2)) (q.2 5) a b) := by
    intro n; induction n with
    | zero =>
      intro _ a b
      exact ⟨(hT_props a b).1, (hT_props a b).2.1, fun w hw => by simpa [matDeriv] using congrFun (congrFun (hT0_eq w hw) a) b,
        fun l hl => (hId 6 T₆ W₆ hW₆O).2.2.2.2.2.2.2.2.2.1 _ _ _ ((hT_props a b).2.2 l hl) fun w _ => by
          dsimp only [matDeriv, Matrix.of_apply, iteratedDeriv_zero]; rfl⟩
    | succ n ih =>
      intro hn a b
      have hprev := ih (Nat.le_of_succ_le hn) a b
      have hpd := (hEng.2.1 6 T₆ W₆ rε_t N (d_κ + 3 - n) _ _ hW₆O hrε_t hprev.1 hprev.2.1 hprev.2.2.2).2 (by omega) (Fin.last 5)
      have hstep : ∀ (Y : ℂ → StoredRayTuple ℂ) (X : ℂ → P9Pt → ℂ → MPt) (ε : ℂ) (w : Fin 6 → ℂ),
          ε ∈ ball (0 : ℂ) rε_t → w ∈ W₆ →
          (∀ p q : Fin 2, AnalyticOnNhd ℂ (fun q' : ℂ × (Fin 6 → ℂ) => tp4T Y X i q'.1 (Fin.init q'.2) (q'.2 5) p q) (ball 0 rε_t ×ˢ W₆)) →
          AnalyticOnNhd ℂ (fun q' : ℂ × (Fin 6 → ℂ) => matDeriv n (tp4T Y X i q'.1 (Fin.init q'.2)) (q'.2 5) a b) (ball 0 rε_t ×ˢ W₆) →
          matDeriv (n + 1) (tp4T Y X i ε (Fin.init w)) (w 5) a b =
            k5PD (Fin.last 5) (fun w' => matDeriv n (tp4T Y X i ε (Fin.init w')) (w' 5) a b) w := fun Y X ε w hε hw hTa hMa => by
        have hS_an : ∀ p q : Fin 2, AnalyticOnNhd ℂ (fun u : ℂ => tp4T Y X i ε (Fin.init w) u p q) (ball (0 : ℂ) ρ_t) := fun p q u hu => by
          have hsn_an : AnalyticAt ℂ (fun t : ℂ => (ε, Fin.snoc (α := fun _ => ℂ) (Fin.init w) t)) u :=
            (analyticAt_const (v := ε)).prod (d4c_an_pi fun k => by
              refine Fin.lastCases ?_ (fun r => ?_) k
              · have e : (fun t : ℂ => Fin.snoc (α := fun _ => ℂ) (Fin.init w) t (Fin.last 5)) = id := funext fun t => Fin.snoc_last _ _
                rw [e]; exact analyticAt_id
              · have e : (fun t : ℂ => Fin.snoc (α := fun _ => ℂ) (Fin.init w) t r.castSucc) = fun _ => Fin.init w r := funext fun t => Fin.snoc_castSucc _ _ _
                rw [e]; exact analyticAt_const (v := Fin.init w r))
          have hmem : (ε, Fin.snoc (α := fun _ => ℂ) (Fin.init w) u) ∈ ball (0 : ℂ) rε_t ×ˢ W₆ :=
            ⟨hε, by change Fin.init (Fin.snoc (α := fun _ => ℂ) (Fin.init w) u) ∈ ball z₀ r_zt; rw [Fin.init_snoc]; exact hw.1,
              by change Fin.snoc (α := fun _ => ℂ) (Fin.init w) u (Fin.last 5) ∈ ball (0 : ℂ) ρ_t; rw [Fin.snoc_last]; exact hu⟩
          exact (d4c_an_comp_of hsn_an (hTa p q _ hmem)).congr (Eventually.of_forall fun t => by
            dsimp only; rw [Fin.init_snoc, show Fin.snoc (α := fun _ => ℂ) (Fin.init w) t (5 : Fin 6) = t from Fin.snoc_last _ _])
        have heq_line : (fun u : ℂ => matDeriv n (tp4T Y X i ε (Fin.init (Fin.snoc (α := fun _ => ℂ) (Fin.init w) u)))
            (Fin.snoc (α := fun _ => ℂ) (Fin.init w) u 5) a b) =ᶠ[𝓝 (w (Fin.last 5))]
            fun u => iteratedDeriv n (fun t => tp4T Y X i ε (Fin.init w) t a b) u := by
          filter_upwards [isOpen_ball.mem_nhds hw.2] with u hu
          rw [Fin.init_snoc, show Fin.snoc (α := fun _ => ℂ) (Fin.init w) u (5 : Fin 6) = u from Fin.snoc_last _ _]
          exact d4c_iteratedDeriv_eval_matrix isOpen_ball hS_an n hu a b
        rw [d4c_k5PD_last_eq_deriv hW₆O (fun w' hw' => d4c_an_slice_snd (hMa (ε, w') ⟨hε, hw'⟩)) hw]
        change iteratedDeriv (n + 1) (tp4T Y X i ε (Fin.init w)) (w (Fin.last 5)) a b = _
        rw [d4c_iteratedDeriv_eval_matrix isOpen_ball hS_an (n + 1) hw.2 a b, iteratedDeriv_succ]
        exact heq_line.deriv_eq.symm
      have h1_an : AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => matDeriv (n + 1) (tp4T Y₁ X₁ i q.1 (Fin.init q.2)) (q.2 5) a b) (ball 0 rε_t ×ˢ W₆) :=
        fun q hq => (d4c_an_k5PD_joint hprev.1 (Fin.last 5) q hq).congr
          (Filter.Eventually.mono ((isOpen_ball.prod hW₆O).mem_nhds hq) fun p hp =>
            (hstep Y₁ X₁ p.1 p.2 hp.1 hp.2 (fun r s => (hT_props r s).1) hprev.1).symm)
      have h2_an : AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => matDeriv (n + 1) (tp4T Y₂ X₂ i q.1 (Fin.init q.2)) (q.2 5) a b) (ball 0 rε_t ×ˢ W₆) :=
        fun q hq => (d4c_an_k5PD_joint hprev.2.1 (Fin.last 5) q hq).congr
          (Filter.Eventually.mono ((isOpen_ball.prod hW₆O).mem_nhds hq) fun p hp =>
            (hstep Y₂ X₂ p.1 p.2 hp.1 hp.2 (fun r s => (hT_props r s).2.1) hprev.2.1).symm)
      have h0_eq : ∀ w ∈ W₆, matDeriv (n + 1) (tp4T Y₁ X₁ i 0 (Fin.init w)) (w 5) a b =
          matDeriv (n + 1) (tp4T Y₂ X₂ i 0 (Fin.init w)) (w 5) a b := fun w hw => by
        rw [hstep Y₁ X₁ 0 w (Metric.mem_ball_self hrε_t) hw (fun r s => (hT_props r s).1) hprev.1,
            hstep Y₂ X₂ 0 w (Metric.mem_ball_self hrε_t) hw (fun r s => (hT_props r s).2.1) hprev.2.1]
        have hev : (fun w' => matDeriv n (tp4T Y₁ X₁ i 0 (Fin.init w')) (w' 5) a b) =ᶠ[𝓝 w]
            fun w' => matDeriv n (tp4T Y₂ X₂ i 0 (Fin.init w')) (w' 5) a b :=
          Filter.Eventually.mono (hW₆O.mem_nhds hw) fun w' hw' => hprev.2.2.1 w' hw'
        unfold k5PD; rw [hev.fderiv_eq]
      have hjet_eq : D4cJetEq T₆ W₆ N (d_κ + 3 - (n + 1))
          (fun q => matDeriv (n + 1) (tp4T Y₁ X₁ i q.1 (Fin.init q.2)) (q.2 5) a b)
          (fun q => matDeriv (n + 1) (tp4T Y₂ X₂ i q.1 (Fin.init q.2)) (q.2 5) a b) := by
        have hsub_n : d_κ + 3 - n - 1 = d_κ + 3 - (n + 1) := by omega
        rw [hsub_n] at hpd
        intro l hl
        refine (hId 6 T₆ W₆ hW₆O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hpd l hl) fun w hw =>
          d4c_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_t)) fun ε hε => by
            dsimp only
            rw [hstep Y₁ X₁ ε w hε hw (fun r s => (hT_props r s).1) hprev.1,
                hstep Y₂ X₂ ε w hε hw (fun r s => (hT_props r s).2.1) hprev.2.1]) l
      exact ⟨h1_an, h2_an, h0_eq, hjet_eq⟩
  -- Assemble `opticalPotential (tp4T)` at order `d_κ` via Engine Clause 1!
  have hM1 := fun a b => hMD 1 (by omega) a b
  have hM2 := fun a b => hMD 2 (by omega) a b
  have hM3 := fun a b => hMD 3 (by omega) a b
  have hM1_j : ∀ a b : Fin 2, D4cJetEq T₆ W₆ N d_κ
      (fun q => matDeriv 1 (tp4T Y₁ X₁ i q.1 (Fin.init q.2)) (q.2 5) a b)
      (fun q => matDeriv 1 (tp4T Y₂ X₂ i q.1 (Fin.init q.2)) (q.2 5) a b) := fun a b =>
    d4c_jet_mono hCalc hW₆O (d₁ := d_κ) (by omega) (hM1 a b).2.2.2
  have hM2_j : ∀ a b : Fin 2, D4cJetEq T₆ W₆ N d_κ
      (fun q => matDeriv 2 (tp4T Y₁ X₁ i q.1 (Fin.init q.2)) (q.2 5) a b)
      (fun q => matDeriv 2 (tp4T Y₂ X₂ i q.1 (Fin.init q.2)) (q.2 5) a b) := fun a b =>
    d4c_jet_mono hCalc hW₆O (d₁ := d_κ) (by omega) (hM2 a b).2.2.2
  have hM3_j : ∀ a b : Fin 2, D4cJetEq T₆ W₆ N d_κ
      (fun q => matDeriv 3 (tp4T Y₁ X₁ i q.1 (Fin.init q.2)) (q.2 5) a b)
      (fun q => matDeriv 3 (tp4T Y₂ X₂ i q.1 (Fin.init q.2)) (q.2 5) a b) := fun a b =>
    d4c_jet_mono hCalc hW₆O (d₁ := d_κ) (by omega) (hM3 a b).2.2.2
  have hDet_on : ∀ q ∈ ball (0 : ℂ) rε_t ×ˢ W₆,
      (matDeriv 1 (tp4T Y₁ X₁ i q.1 (Fin.init q.2)) (q.2 5)).det ≠ 0 ∧
      (matDeriv 1 (tp4T Y₂ X₂ i q.1 (Fin.init q.2)) (q.2 5)).det ≠ 0 := fun q hq =>
    hDet q.1 (Metric.ball_subset_ball (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) hq.1)
      (Fin.init q.2) (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hq.2.1)
      (q.2 5) (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hq.2.2)
  have hInv_j := (hEng.1 6 T₆ W₆ rε_t N d_κ hW₆O hrε_t).2.2 2
    (fun q => matDeriv 1 (tp4T Y₁ X₁ i q.1 (Fin.init q.2)) (q.2 5))
    (fun q => matDeriv 1 (tp4T Y₂ X₂ i q.1 (Fin.init q.2)) (q.2 5))
    (fun a b => (hM1 a b).1) (fun a b => (hM1 a b).2.1)
    (fun w hw => ⟨(hDet_on (0, w) ⟨Metric.mem_ball_self hrε_t, hw⟩).1, Matrix.ext fun a b => (hM1 a b).2.2.1 w hw⟩)
    hM1_j
  have hInv_an : ∀ a b : Fin 2,
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => (matDeriv 1 (tp4T Y₁ X₁ i q.1 (Fin.init q.2)) (q.2 5))⁻¹ a b) (ball 0 rε_t ×ˢ W₆) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => (matDeriv 1 (tp4T Y₂ X₂ i q.1 (Fin.init q.2)) (q.2 5))⁻¹ a b) (ball 0 rε_t ×ˢ W₆) :=
    fun a b => ⟨fun q hq => d4c_an_matrix_inv (E := ℂ × (Fin 6 → ℂ)) (ι := Fin 2)
        (A := fun v : ℂ × (Fin 6 → ℂ) => matDeriv 1 (tp4T Y₁ X₁ i v.1 (Fin.init v.2)) (v.2 5))
        (fun r s => (hM1 r s).1 q hq) (hDet_on q hq).1 a b,
      fun q hq => d4c_an_matrix_inv (E := ℂ × (Fin 6 → ℂ)) (ι := Fin 2)
        (A := fun v : ℂ × (Fin 6 → ℂ) => matDeriv 1 (tp4T Y₂ X₂ i v.1 (Fin.init v.2)) (v.2 5))
        (fun r s => (hM1 r s).2.1 q hq) (hDet_on q hq).2 a b⟩
  have halg := (hEng.1 6 T₆ W₆ rε_t N d_κ hW₆O hrε_t).1
  have hMatMul : ∀ (A₁ A₂ B₁ B₂ : ℂ × (Fin 6 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ a b, AnalyticOnNhd ℂ (fun q => A₁ q a b) (ball 0 rε_t ×ˢ W₆)) →
      (∀ a b, AnalyticOnNhd ℂ (fun q => A₂ q a b) (ball 0 rε_t ×ˢ W₆)) →
      (∀ a b, AnalyticOnNhd ℂ (fun q => B₁ q a b) (ball 0 rε_t ×ˢ W₆)) →
      (∀ a b, AnalyticOnNhd ℂ (fun q => B₂ q a b) (ball 0 rε_t ×ˢ W₆)) →
      (∀ a b, D4cJetEq T₆ W₆ N d_κ (fun q => A₁ q a b) (fun q => A₂ q a b)) →
      (∀ a b, D4cJetEq T₆ W₆ N d_κ (fun q => B₁ q a b) (fun q => B₂ q a b)) →
      ∀ a b, AnalyticOnNhd ℂ (fun q => (A₁ q * B₁ q) a b) (ball 0 rε_t ×ˢ W₆) ∧
        AnalyticOnNhd ℂ (fun q => (A₂ q * B₂ q) a b) (ball 0 rε_t ×ˢ W₆) ∧
        D4cJetEq T₆ W₆ N d_κ (fun q => (A₁ q * B₁ q) a b) (fun q => (A₂ q * B₂ q) a b) := by
    intro A₁ A₂ B₁ B₂ hA1 hA2 hB1 hB2 hAj hBj a b
    have hsum := d4c_jet_sum hEng hId hW₆O hrε_t Finset.univ
      (fun r q => A₁ q a r * B₁ q r b) (fun r q => A₂ q a r * B₂ q r b)
      (fun r _ q hq => d4c_an_mul (hA1 a r q hq) (hB1 r b q hq))
      (fun r _ q hq => d4c_an_mul (hA2 a r q hq) (hB2 r b q hq))
      (fun r _ => (halg _ _ _ _ (hA1 a r) (hA2 a r) (hB1 r b) (hB2 r b) (hAj a r) (hBj r b)).2.2)
    refine ⟨fun q hq => d4c_an_finset_sum Finset.univ _ fun r _ => d4c_an_mul (hA1 a r q hq) (hB1 r b q hq),
      fun q hq => d4c_an_finset_sum Finset.univ _ fun r _ => d4c_an_mul (hA2 a r q hq) (hB2 r b q hq),
      fun l hl => (hId 6 T₆ W₆ hW₆O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hsum l hl) fun w _ =>
        d4c_ampTaylorCoeff_congr_eq (Eventually.of_forall fun ε => by simp [Matrix.mul_apply]) l⟩
  have hP13 := hMatMul _ _ _ _ (fun a b => (hInv_an a b).1) (fun a b => (hInv_an a b).2)
    (fun a b => (hM3 a b).1) (fun a b => (hM3 a b).2.1) hInv_j hM3_j
  have hP12 := hMatMul _ _ _ _ (fun a b => (hInv_an a b).1) (fun a b => (hInv_an a b).2)
    (fun a b => (hM2 a b).1) (fun a b => (hM2 a b).2.1) hInv_j hM2_j
  have hP12_sq := hMatMul _ _ _ _ (fun a b => (hP12 a b).1) (fun a b => (hP12 a b).2.1)
    (fun a b => (hP12 a b).1) (fun a b => (hP12 a b).2.1) (fun a b => (hP12 a b).2.2) (fun a b => (hP12 a b).2.2)
  have hconst_j : ∀ c : ℂ, D4cJetEq T₆ W₆ N d_κ (fun _ => c) (fun _ => c) := fun c l _ => by
    simpa [ampTaylorCoeff] using d4c_ideal_zero hW₆O _
  have hSchw : ∀ a : Fin 2,
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => matrixSchwarzian (tp4T Y₁ X₁ i q.1 (Fin.init q.2)) (q.2 5) a a) (ball 0 rε_t ×ˢ W₆) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => matrixSchwarzian (tp4T Y₂ X₂ i q.1 (Fin.init q.2)) (q.2 5) a a) (ball 0 rε_t ×ˢ W₆) ∧
      D4cJetEq T₆ W₆ N d_κ
        (fun q => matrixSchwarzian (tp4T Y₁ X₁ i q.1 (Fin.init q.2)) (q.2 5) a a)
        (fun q => matrixSchwarzian (tp4T Y₂ X₂ i q.1 (Fin.init q.2)) (q.2 5) a a) := fun a => by
    have hm1 := (halg (fun _ => (1 / 2 : ℂ)) (fun _ => (1 / 2 : ℂ)) _ _ analyticOnNhd_const analyticOnNhd_const
      (hP13 a a).1 (hP13 a a).2.1 (hconst_j (1 / 2)) (hP13 a a).2.2).2.2
    have hm2 := (halg (fun _ => (3 / 4 : ℂ)) (fun _ => (3 / 4 : ℂ)) _ _ analyticOnNhd_const analyticOnNhd_const
      (hP12_sq a a).1 (hP12_sq a a).2.1 (hconst_j (3 / 4)) (hP12_sq a a).2.2).2.2
    have hsub := (halg _ _ _ _ (fun q hq => d4c_an_mul analyticAt_const ((hP13 a a).1 q hq))
      (fun q hq => d4c_an_mul analyticAt_const ((hP13 a a).2.1 q hq))
      (fun q hq => d4c_an_mul analyticAt_const ((hP12_sq a a).1 q hq))
      (fun q hq => d4c_an_mul analyticAt_const ((hP12_sq a a).2.1 q hq)) hm1 hm2).2.1
    exact ⟨fun q hq => d4c_an_sub (d4c_an_mul analyticAt_const ((hP13 a a).1 q hq)) (d4c_an_mul analyticAt_const ((hP12_sq a a).1 q hq)),
      fun q hq => d4c_an_sub (d4c_an_mul analyticAt_const ((hP13 a a).2.1 q hq)) (d4c_an_mul analyticAt_const ((hP12_sq a a).2.1 q hq)),
      fun l hl => (hId 6 T₆ W₆ hW₆O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hsub l hl) fun w _ =>
        d4c_ampTaylorCoeff_congr_eq (Eventually.of_forall fun ε => by simp [matrixSchwarzian, smul_eq_mul]) l⟩
  have htr_j := d4c_jet_sum hEng hId hW₆O hrε_t Finset.univ
    (fun a q => matrixSchwarzian (tp4T Y₁ X₁ i q.1 (Fin.init q.2)) (q.2 5) a a)
    (fun a q => matrixSchwarzian (tp4T Y₂ X₂ i q.1 (Fin.init q.2)) (q.2 5) a a)
    (fun a _ => (hSchw a).1) (fun a _ => (hSchw a).2.1) (fun a _ => (hSchw a).2.2)
  have hκ_j := (halg (fun _ => (1 / 2 : ℂ)) (fun _ => (1 / 2 : ℂ)) _ _ analyticOnNhd_const analyticOnNhd_const
    (fun q hq => d4c_an_finset_sum Finset.univ _ fun a _ => (hSchw a).1 q hq)
    (fun q hq => d4c_an_finset_sum Finset.univ _ fun a _ => (hSchw a).2.1 q hq)
    (hconst_j (1 / 2)) htr_j).2.2
  refine ⟨rε_t, r_zt, ρ_t, hrε_t, hr_zt, hρ_t,
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)),
    le_trans (min_le_right _ _) (min_le_right _ _),
    le_trans (min_le_right _ _) (min_le_right _ _),
    hT0_eq,
    fun q hq => d4c_an_mul analyticAt_const (d4c_an_finset_sum Finset.univ _ fun a _ => (hSchw a).1 q hq),
    fun q hq => d4c_an_mul analyticAt_const (d4c_an_finset_sum Finset.univ _ fun a _ => (hSchw a).2.1 q hq),
    fun l hl => (hId 6 T₆ W₆ hW₆O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hκ_j l hl) fun w _ =>
      d4c_ampTaylorCoeff_congr_eq (Eventually.of_forall fun ε => by simp [opticalPotential, Matrix.trace, Matrix.diag]) l⟩

private theorem d4c_step4_optical_local
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus) (hTrunc : T_6_jet_coeff_trunc_formula) (hBasic : T_5_jet_coeff_basic)
    (hAtMark : T_6_3_launch_label_at_mark_of_central_direction)
    (hOnGr : T_6_3_to6_launch_on_graph_finite)
    (hSkyUnif : T_6_3_to7_launch_finite_sky_labels_uniform)
    (hNatSide : T_6_3_tp4_native_family_side)
    (hConvPre : T_6_3_tp_convex_inter_is_preconnected)
    (hFundEq : T_6_3_tp_fundamental_eq_on_of_frame_change)
    (hFrameCore : T_6_3_tp_tangent_graph_native_frame_change_core)
    {N d : ℕ} (P : GenerationPresentation) (Λ : ℂ) (D₁ D₂ : GenerationDomains)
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
    (i j : K5Chart) (z₀ : P9Pt) (hz₀ : CompactModelSkyOverlap i j z₀)
    {rε_s δ_s R_s : ℝ} (hrε_s : 0 < rε_s) (hδ_s : 0 < δ_s) (h1R_s : 1 < R_s)
    (hStart : ∀ (k : K5Chart),
      (∀ z ∈ k5Tube δ_s R_s, launchRayStart P (Y₁ 0) k z = launchRayStart P (Y₂ 0) k z) ∧
      (∀ z ∈ k5Tube δ_s R_s, z ∈ k5Sky → launchRayStart P (Y₁ 0) k z = 0) ∧
      ∀ (a : Index),
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₁ u.1) k u.2 a) (ball 0 rε_s ×ˢ k5Tube δ_s R_s) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₂ u.1) k u.2 a) (ball 0 rε_s ×ˢ k5Tube δ_s R_s))
    {rε_g rPt_g R'_g : ℝ} (hrε_g : 0 < rε_g) (hrPt_g : 0 < rPt_g) (h1R'_g : 1 < R'_g)
    (hGraphAn : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_g) ∧ ‖w 4‖ < R'_g ∧ ‖w 5‖ < R'_g}
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => Y₁ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) (ball 0 rε_g ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => Y₂ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) (ball 0 rε_g ×ˢ U₆))
    (hGraphJet : let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_g) ∧ ‖w 4‖ < R'_g ∧ ‖w 5‖ < R'_g}
      D4cJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N (d + N + N * (N + 1) + 3 + N)
        (fun u => Y₁ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
        (fun u => Y₂ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])))
    (hGraph0 : ∀ᶠ w : MPt × K5Dir in 𝓝 ((0 : MPt), launchRayAngle z₀), Y₁ 0 (.graph i) w = Y₂ 0 (.graph i) w)
    {rε_x r_zx ρ_x : ℝ} (hrε_x : 0 < rε_x) (hr_zx : 0 < r_zx) (hρ_x : 0 < ρ_x)
    (X₁ X₂ : ℂ → P9Pt → ℂ → MPt)
    (hX_ray : ∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      IsLaunchStoredRay P (Y₁ y.1) (L₁.metric y.1) i y.2 ρ_x (X₁ y.1 y.2) ∧
      IsLaunchStoredRay P (Y₂ y.1) (L₂.metric y.1) i y.2 ρ_x (X₂ y.1 y.2) ∧
      (∀ (x : ℂ → MPt) (U : Set ℂ), IsLaunchOpticsRay P (Y₁ y.1) (norm₁ y.1) (L₁.metric y.1) i y.2 x U →
        Set.EqOn x (X₁ y.1 y.2) (U ∩ ball (0 : ℂ) ρ_x)) ∧
      (∀ (x : ℂ → MPt) (U : Set ℂ), IsLaunchOpticsRay P (Y₂ y.1) (norm₂ y.1) (L₂.metric y.1) i y.2 x U →
        Set.EqOn x (X₂ y.1 y.2) (U ∩ ball (0 : ℂ) ρ_x)))
    (hX_jet : let W₆ : Set (Fin 6 → ℂ) := {w | Fin.init w ∈ ball z₀ r_zx ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x}
      (∀ w ∈ W₆, X₁ 0 (Fin.init w) (w 5) = X₂ 0 (Fin.init w) (w 5)) ∧
      (∀ w ∈ W₆, (∀ s ∈ ({0, 1, 3, 5} : Finset (Fin 6)), w s = 0) → X₁ 0 (Fin.init w) (w 5) = 0) ∧
      ∀ a : Index,
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => X₁ q.1 (Fin.init q.2) (q.2 5) a) (ball 0 rε_x ×ˢ W₆) ∧
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => X₂ q.1 (Fin.init q.2) (q.2 5) a) (ball 0 rε_x ×ˢ W₆) ∧
        D4cJetEq ({0, 1, 3, 5} : Finset (Fin 6)) W₆ N (d + N + N * (N + 1) + 3 + N)
          (fun q => X₁ q.1 (Fin.init q.2) (q.2 5) a) (fun q => X₂ q.1 (Fin.init q.2) (q.2 5) a))
    (hτ0_eq : ∀ z ∈ ball z₀ r_zx, Y₁ 0 (.hitTime i j) z = Y₂ 0 (.hitTime i j) z)
    (hτ_an1 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.hitTime i j) u.2) (ball 0 rε_x ×ˢ ball z₀ r_zx))
    (hτ_an2 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.hitTime i j) u.2) (ball 0 rε_x ×ˢ ball z₀ r_zx))
    (hτ_jet : D4cJetEq k5NormalIdx (ball z₀ r_zx) N (d + N)
      (fun u => Y₁ u.1 (.hitTime i j) u.2) (fun u => Y₂ u.1 (.hitTime i j) u.2))
    {U_m : Set P9Pt} (hU_mO : IsOpen U_m) (hz₀_m : z₀ ∈ U_m)
    (hMultJet : ContactNormalJetEq N d U_m
      (fun z => jetTrunc N (fun ε => Y₁ ε (.multiplier i j false) z))
      (fun z => jetTrunc N (fun ε => Y₂ ε (.multiplier i j false) z)))
    (hMult0 : ∀ᶠ z in 𝓝 z₀, Y₁ 0 (.multiplier i j false) z = Y₂ 0 (.multiplier i j false) z)
    (hOv1 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), u.2 ∈ (norm₁ u.1).2.1 i j)
    (hOv2 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), u.2 ∈ (norm₂ u.1).2.1 i j) :
    ∃ rε r_z : ℝ, 0 < rε ∧ 0 < r_z ∧
      ∀ (inv : Bool) (a b : Fin 2),
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.optical i j inv a b) u.2) (ball 0 rε ×ˢ ball z₀ r_z) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.optical i j inv a b) u.2) (ball 0 rε ×ˢ ball z₀ r_z) ∧
        D4cJetEq k5NormalIdx (ball z₀ r_z) N d
          (fun u => Y₁ u.1 (.optical i j inv a b) u.2) (fun u => Y₂ u.1 (.optical i j inv a b) u.2) := by
  have hz₀_s : z₀ ∈ k5Tube δ_s R_s := ⟨by rw [hz₀.1.1.1, norm_zero]; exact hδ_s, by rw [hz₀.1.1.2.1, norm_zero]; exact hδ_s,
    by rw [hz₀.1.1.2.2, norm_zero]; exact hδ_s, lt_of_le_of_lt hz₀.1.2.1 h1R_s, lt_of_le_of_lt hz₀.1.2.2 h1R_s⟩
  have htz₀_s : k5Transition i j z₀ ∈ k5Tube δ_s R_s := ⟨by rw [hz₀.2.2.1.1, norm_zero]; exact hδ_s, by rw [hz₀.2.2.1.2.1, norm_zero]; exact hδ_s,
    by rw [hz₀.2.2.1.2.2, norm_zero]; exact hδ_s, lt_of_le_of_lt hz₀.2.2.2.1 h1R_s, lt_of_le_of_lt hz₀.2.2.2.2 h1R_s⟩
  have hq0_le1 : ‖launchRayAngle z₀‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => by fin_cases k; exact hz₀.1.2.1; exact hz₀.1.2.2
  -- Call `T_6_3_tp4_native_family_side` on each side!
  have hSideOne : ∀ (D : GenerationDomains) (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
      (norm : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ) (X : ℂ → P9Pt → ℂ → MPt),
      HasCommonSkyBuffer D → IsLaunchFiniteMetricTransport N P Λ D L A →
      IsActualCentralStorage D (Y 0) (norm 0) →
      (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s) →
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L A ε)) D (Y ε) ∧
        IsLaunchChartNormalization P D (Y ε) (generationPhysicalRay P Λ L A ε) (norm ε) ∧
        IsPrescribedAuxiliaryMetric D (Y ε) (L.metric ε) ∧
        IsStoredRayGeometry D (Y ε) (norm ε) ∧
        IsLaunchFreshStoredOptics P D (Y ε) (norm ε) (L.metric ε) ∧
        IsActualCentralStorage D (Y ε) (norm ε) ∧
        IsPushedForwardSkies D (Y ε) (generationPhysicalRay P Λ L A ε) (norm ε) ∧
        IsConjugateNormalizedOverlaps D (Y ε) (generationPhysicalRay P Λ L A ε) (norm ε) ∧
        CentralDirectionStorage (Y ε) ∧ CentralHitTimeStorage D (Y ε)) →
      (launchRayStart P (Y 0) i z₀ = 0) →
      (launchRayStart P (Y 0) j (k5Transition i j z₀) = 0) →
      (∀ a : Index, AnalyticAt ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y u.1) i u.2 a) (0, z₀)) →
      (IsLaunchStoredRay P (Y 0) (L.metric 0) i z₀ ρ_x (X 0 z₀)) →
      (∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ∀ (x : ℂ → MPt) (U : Set ℂ),
        IsLaunchOpticsRay P (Y y.1) (norm y.1) (L.metric y.1) i y.2 x U →
        Set.EqOn x (X y.1 y.2) (U ∩ ball (0 : ℂ) ρ_x)) →
      (AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => X y.1 y.2.1 y.2.2) ((0 : ℂ), z₀, (0 : ℂ))) →
      ∃ r : ℝ, 0 < r ∧ ∃ Fm : ℂ → P9Pt → ℂ → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ m n, AnalyticAt ℂ (fun q : ℂ × P9Pt × ℂ => Fm q.1 q.2.1 q.2.2 m n) ((0 : ℂ), z₀, (0 : ℂ))) ∧
        ∀ r' : ℝ, 0 < r' → r' ≤ r → ∀ (ε : ℂ) (y : P9Pt), ‖ε‖ < r' → dist y z₀ < r' →
          TP4NativeReads P (Y ε) (norm ε) (L.metric ε) i y (ball (0 : ℂ) r') (tp4T Y X i ε y) (Fm ε y) := by
    intro D L A norm Y X hDom hLT hCen hAn hEv hst0i hst0j hstAn hX0r hIdX hXa
    have hq0_lt : ‖launchRayAngle z₀‖ < D.directionRadius := lt_of_le_of_lt hq0_le1 hDom.2.1
    have hAt : ∀ q : K5Dir, ‖q‖ < D.directionRadius → generationLaunchLabel (Y 0) i 0 q = (q 0, q 1) :=
      hAtMark P D Y (norm 0) Λ (L.metric 0) (A.frame 0) (A.geodesic 0) (A.parallelTractor 0)
        A.ambientRadius A.chartRadius A.velocityBound A.timeRadius
        (hLT.1.self_of_nhds).1 (hLT.1.self_of_nhds).2.2 hDom (hEv.self_of_nhds).2.1 hCen (hEv.self_of_nhds).2.2.2.1
        hAn (hEv.self_of_nhds).2.2.2.2.2.2.2.2.1 i
    have hOn := hOnGr hLT hDom hCen (hEv.self_of_nhds).2.2.2.1 hAn hEv i hAt hz₀.1
    have hEvT_an : AnalyticAt ℂ (fun v : ℂ × MPt => storedEval (Y v.1) true v.2) (0, 0) :=
      d4c_an_pi fun a => d4c_an_evaluation hAn true a
        (d4c_core_sub_parent hDom (.evaluation true a) ((hDom.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom.1)).1 true a))
    have hK1 := hSkyUnif hDom hLT hEv hEvT_an.continuousAt hCen.2.1
    have hGr_an : AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graph i) v.2) (0, (0, launchRayAngle z₀)) :=
      d4c_an_graph hAn i (d4c_core_sub_parent hDom (.graph i)
        ((hDom.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom.1)).2.2 i (launchRayAngle z₀) hq0_lt).1)
    have hW_an : ∀ s : Fin 2, AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graphDirectionInverse i s) v.2) (0, (0, launchRayAngle z₀)) := fun s =>
      d4c_an_graphDirectionInverse hAn i s (d4c_core_sub_parent hDom (.graphDirectionInverse i s)
        (((hDom.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom.1)).2.2 i (launchRayAngle z₀) hq0_lt).2.2 s))
    have hstart_t : Tendsto (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) i v.2) (𝓝 ((0 : ℂ), z₀)) (𝓝 0) := by
      have h := (d4c_an_pi hstAn).continuousAt.tendsto; rwa [hst0i] at h
    have hray0 : ∃ (x' : ℂ → MPt) (U : Set ℂ), IsLaunchOpticsRay P (Y 0) (norm 0) (L.metric 0) i z₀ x' U := by
      have hO := hCen.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom.2.1 hz₀)
      have he0 := hEv.self_of_nhds
      obtain ⟨A', B', x', w', e', f', U', G', _, _, _, _, htsg, -, -, hFund, h0, -, hode, -, -, -, -, -, -, -, -, hconf⟩ :=
        he0.2.2.2.2.1 i j z₀ hO.1
      have h1 : ‖launchRayStart P (Y 0) i z₀‖ < D.pointRadius / 2 := by rw [hst0i, norm_zero]; exact half_pos hDom.1
      have h2 : ‖launchRayStart P (Y 0) j ((norm 0).2.2.1 i j z₀)‖ < D.pointRadius / 2 := by
        rw [hO.2, hst0j, norm_zero]; exact half_pos hDom.1
      obtain ⟨hcvx, hin⟩ := hconf h1 h2
      have hx0 : x' 0 = launchRayStart P (Y 0) i z₀ := by
        rw [launchRayStart, ← h0]; exact ((he0.2.1.2.2 (x' 0) (hin 0 hFund.2.1)).1).symm
      exact ⟨x', U', A', B', w', e', f', G', htsg, hFund.2.1, hcvx, hx0, hode⟩
    have hα0 : (norm 0).2.2.2.1 i =ᶠ[𝓝 z₀] k5AlphaCLM := by
      have hxc := d4c_compactSky_mem_chart hDom i hz₀.1
      filter_upwards [(hDom.2.2.2.1 i).mem_nhds hxc] with z hz
      exact (hEv.self_of_nhds).2.1.1 i z (by rw [(hEv.self_of_nhds).2.2.2.1.1]; exact hz)
    obtain ⟨r, hr, Fm, hFmAn, hFmR⟩ := hNatSide i (hEv.mono fun _ h => ⟨h.2.1, h.2.2.2.1⟩) hDom.1 hq0_lt
      hstart_t hGr_an hW_an hAt hOn hK1 hρ_x hIdX hst0i hX0r.1 hXa hray0 hα0
    exact ⟨r, hr, Fm, hFmAn, fun r' hr' hle ε y hε hy => (hFmR r' hr' hle ε y hε hy).1⟩
  have hX_an_prod : AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => X₁ y.1 y.2.1 y.2.2) (0, z₀, 0) ∧
      AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => X₂ y.1 y.2.1 y.2.2) (0, z₀, 0) := by
    let to6 : (ℂ × P9Pt × ℂ) → ℂ × (Fin 6 → ℂ) := fun y => (y.1, Fin.snoc (α := fun _ => ℂ) y.2.1 y.2.2)
    have hto6_an : AnalyticAt ℂ to6 (0, z₀, 0) :=
      analyticAt_fst.prod (d4c_an_pi fun s => by
        refine Fin.lastCases ?_ (fun k => ?_) s
        · have e : (fun y : ℂ × P9Pt × ℂ => (to6 y).2 (Fin.last 5)) = fun y => y.2.2 :=
            funext fun y => by dsimp only [to6]; exact Fin.snoc_last _ _
          rw [e]; exact d4c_an_comp_of analyticAt_snd analyticAt_snd
        · have e : (fun y : ℂ × P9Pt × ℂ => (to6 y).2 k.castSucc) = fun y => y.2.1 k :=
            funext fun y => by dsimp only [to6]; exact Fin.snoc_castSucc _ _ _
          rw [e]
          have hsnd : AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => y.2) (0, z₀, 0) := analyticAt_snd
          have hfst : AnalyticAt ℂ (fun p : P9Pt × ℂ => p.1) (z₀, (0 : ℂ)) := analyticAt_fst
          exact d4c_an_comp_of (d4c_an_comp_of hsnd hfst) (d4c_an_proj k z₀))
    have hmem : to6 (0, z₀, 0) ∈ ball (0 : ℂ) rε_x ×ˢ {w : Fin 6 → ℂ | Fin.init w ∈ ball z₀ r_zx ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x} :=
      ⟨Metric.mem_ball_self hrε_x,
        by change Fin.init (Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ)) ∈ ball z₀ r_zx; rw [Fin.init_snoc]; exact Metric.mem_ball_self hr_zx,
        by change Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ) (Fin.last 5) ∈ ball (0 : ℂ) ρ_x; rw [Fin.snoc_last]; exact Metric.mem_ball_self hρ_x⟩
    exact ⟨d4c_an_pi fun a => (d4c_an_comp_of hto6_an ((hX_jet.2.2 a).1 _ hmem)).congr
        (Eventually.of_forall fun y => by dsimp only [to6]; rw [Fin.init_snoc, show Fin.snoc (α := fun _ => ℂ) y.2.1 y.2.2 (5 : Fin 6) = y.2.2 from Fin.snoc_last _ _]),
      d4c_an_pi fun a => (d4c_an_comp_of hto6_an ((hX_jet.2.2 a).2.1 _ hmem)).congr
        (Eventually.of_forall fun y => by dsimp only [to6]; rw [Fin.init_snoc, show Fin.snoc (α := fun _ => ℂ) y.2.1 y.2.2 (5 : Fin 6) = y.2.2 from Fin.snoc_last _ _])⟩
  obtain ⟨r_opt₁, hr_opt₁, Fm₁, hFm₁_an0, hFm₁_reads⟩ := hSideOne D₁ L₁ A₁ norm₁ Y₁ X₁
    hDom₁ hLT₁ hCen₁ hAn₁ hEv₁ ((hStart i).2.1 z₀ hz₀_s hz₀.1.1) ((hStart j).2.1 _ htz₀_s hz₀.2.2.1)
    (fun a => ((hStart i).2.2 a).1 (0, z₀) ⟨Metric.mem_ball_self hrε_s, hz₀_s⟩)
    (hX_ray.self_of_nhds).1 (hX_ray.mono fun _ h => h.2.2.1) hX_an_prod.1
  obtain ⟨r_opt₂, hr_opt₂, Fm₂, hFm₂_an0, hFm₂_reads⟩ := hSideOne D₂ L₂ A₂ norm₂ Y₂ X₂
    hDom₂ hLT₂ hCen₂ hAn₂ hEv₂ (((hStart i).1 z₀ hz₀_s).symm.trans ((hStart i).2.1 z₀ hz₀_s hz₀.1.1))
    (((hStart j).1 _ htz₀_s).symm.trans ((hStart j).2.1 _ htz₀_s hz₀.2.2.1))
    (fun a => ((hStart i).2.2 a).2 (0, z₀) ⟨Metric.mem_ball_self hrε_s, hz₀_s⟩)
    (hX_ray.self_of_nhds).2.1 (hX_ray.mono fun _ h => h.2.2.2) hX_an_prod.2
  let r_det : ℝ := min r_opt₁ r_opt₂
  have hr_det : 0 < r_det := lt_min hr_opt₁ hr_opt₂
  have hDet : ∀ ε ∈ ball (0 : ℂ) r_det, ∀ z ∈ ball z₀ r_det, ∀ u ∈ ball (0 : ℂ) r_det,
      (matDeriv 1 (tp4T Y₁ X₁ i ε z) u).det ≠ 0 ∧ (matDeriv 1 (tp4T Y₂ X₂ i ε z) u).det ≠ 0 := fun ε hε z hz u hu =>
    ⟨(hFm₁_reads r_det hr_det (min_le_left _ _) ε z (by simpa [Metric.mem_ball, dist_zero_right] using hε) (Metric.mem_ball.mp hz)).2.1 u hu,
     (hFm₂_reads r_det hr_det (min_le_right _ _) ε z (by simpa [Metric.mem_ball, dist_zero_right] using hε) (Metric.mem_ball.mp hz)).2.1 u hu⟩
  -- Step 4A: `tp4T` and `opticalPotential (tp4T)` at order `d_κ = (d + N) + N*(N+1)`!
  obtain ⟨rε_t, r_zt, ρ_t, hrε_t, hr_zt, hρ_t, hrε_det, hr_z_det, hρ_det, hT0_eq, hκ1_an, hκ2_an, hκ_jet⟩ :=
    d4c_step4a_tp4T_and_potential hCalc hEng hId (d_κ := d + N + N * (N + 1)) Y₁ Y₂ X₁ X₂ i z₀ hz₀.1
      hrε_g hrPt_g h1R'_g hGraphAn hGraphJet hGraph0 hrε_x hr_zx hρ_x hX_jet hr_det hDet
  -- Step 4B: `Fm₁, Fm₂` analyticity, flat-slice equality, and ODE propagation via Engine Clause 5 (`p = 5, m = 4`)!
  have hFm_ev : ∀ᶠ q : ℂ × P9Pt × ℂ in 𝓝 ((0 : ℂ), z₀, (0 : ℂ)),
      ∀ a b : Fin 2, AnalyticAt ℂ (fun p : ℂ × P9Pt × ℂ => Fm₁ p.1 p.2.1 p.2.2 a b) q ∧
        AnalyticAt ℂ (fun p : ℂ × P9Pt × ℂ => Fm₂ p.1 p.2.1 p.2.2 a b) q :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
      (hFm₁_an0 a b).eventually_analyticAt.and (hFm₂_an0 a b).eventually_analyticAt
  obtain ⟨r_fm0, hr_fm0, hFmB⟩ := Metric.eventually_nhds_iff_ball.mp hFm_ev
  let r_o : ℝ := min r_fm0 (min rε_t (min r_zt ρ_t))
  have hr_o : 0 < r_o := lt_min hr_fm0 (lt_min hrε_t (lt_min hr_zt hρ_t))
  let W₆o : Set (Fin 6 → ℂ) := {w | Fin.init w ∈ ball z₀ r_o ∧ w (Fin.last 5) ∈ ball (0 : ℂ) r_o}
  have hW₆oO : IsOpen W₆o :=
    d4c_isOpen_W6 _ _ _
  have hW₆o_sub : W₆o ⊆ {w | Fin.init w ∈ ball z₀ r_zt ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_t} := fun w hw =>
    ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))) hw.1,
     Metric.ball_subset_ball (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) hw.2⟩
  have hro_det : r_o ≤ r_det := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hrε_det)
  have hFm_reads_o : ∀ ε ∈ ball (0 : ℂ) r_o, ∀ z ∈ ball z₀ r_o,
      TP4NativeReads P (Y₁ ε) (norm₁ ε) (L₁.metric ε) i z (ball (0 : ℂ) r_o) (tp4T Y₁ X₁ i ε z) (Fm₁ ε z) ∧
      TP4NativeReads P (Y₂ ε) (norm₂ ε) (L₂.metric ε) i z (ball (0 : ℂ) r_o) (tp4T Y₂ X₂ i ε z) (Fm₂ ε z) := fun ε hε z hz =>
    ⟨hFm₁_reads r_o hr_o (le_trans hro_det (min_le_left _ _)) ε z (by simpa [Metric.mem_ball, dist_zero_right] using hε) (Metric.mem_ball.mp hz),
     hFm₂_reads r_o hr_o (le_trans hro_det (min_le_right _ _)) ε z (by simpa [Metric.mem_ball, dist_zero_right] using hε) (Metric.mem_ball.mp hz)⟩
  have hFm0_eq : ∀ z ∈ ball z₀ r_o, ∀ u ∈ ball (0 : ℂ) r_o, Fm₁ 0 z u = Fm₂ 0 z u := fun z hz u hu => by
    have hR := hFm_reads_o 0 (Metric.mem_ball_self hr_o) z hz
    have hEq := hFundEq (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 1 hR.1.2.2.1 hR.2.2.2.1
      (hConvPre (convex_ball (0 : ℂ) r_o) (convex_ball (0 : ℂ) r_o))
      hR.1.1 hR.2.1
      (fun t ht => isUnit_iff_ne_zero.mpr (hR.1.2.1 t ht.1))
      (fun t ht => isUnit_iff_ne_zero.mpr (hR.2.2.1 t ht.2))
      (fun _ _ => by simp)
      (fun t ht => by
        have hte : tp4T Y₁ X₁ i 0 z t = tp4T Y₂ X₂ i 0 z t := by
          have hw : Fin.snoc (α := fun _ => ℂ) z t ∈ {w : Fin 6 → ℂ | Fin.init w ∈ ball z₀ r_zt ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_t} :=
            hW₆o_sub ⟨by change Fin.init (Fin.snoc (α := fun _ => ℂ) z t) ∈ ball z₀ r_o; rw [Fin.init_snoc]; exact hz,
              by change Fin.snoc (α := fun _ => ℂ) z t (Fin.last 5) ∈ ball (0 : ℂ) r_o; rw [Fin.snoc_last]; exact ht.1⟩
          have h := hT0_eq _ hw
          rwa [Fin.init_snoc, show Fin.snoc (α := fun _ => ℂ) z t (5 : Fin 6) = t from Fin.snoc_last _ _] at h
        simp [hte])
    exact hEq ⟨hu, hu⟩
  -- Run Engine Clause 5 (`p = 5, m = 4`, `T10 = {0, 1, 3, 5}`) for `Fm₁, Fm₂`!
  let T10 : Finset (Fin 10) := {0, 1, 3, 5}
  let V10 : Set (Fin 10 → ℂ) := {v | (fun k : Fin 6 => v (Fin.castAdd 4 k)) ∈ W₆o}
  have hV10O : IsOpen V10 := hW₆oO.preimage (continuous_pi fun k => continuous_apply (Fin.castAdd 4 k))
  let W₁ : ℂ × (Fin 10 → ℂ) → (Fin 4 → ℂ) := fun q a =>
    let idx : Fin 2 × Fin 2 := finProdFinEquiv.symm a
    if idx.1 = 0 then q.2 (Fin.natAdd 6 (finProdFinEquiv ((1 : Fin 2), idx.2)))
    else -(opticalPotential (tp4T Y₁ X₁ i q.1 (Fin.init (fun k => q.2 (Fin.castAdd 4 k)))) (q.2 (Fin.castAdd 4 5)) *
      q.2 (Fin.natAdd 6 (finProdFinEquiv ((0 : Fin 2), idx.2))))
  let W₂ : ℂ × (Fin 10 → ℂ) → (Fin 4 → ℂ) := fun q a =>
    let idx : Fin 2 × Fin 2 := finProdFinEquiv.symm a
    if idx.1 = 0 then q.2 (Fin.natAdd 6 (finProdFinEquiv ((1 : Fin 2), idx.2)))
    else -(opticalPotential (tp4T Y₂ X₂ i q.1 (Fin.init (fun k => q.2 (Fin.castAdd 4 k)))) (q.2 (Fin.castAdd 4 5)) *
      q.2 (Fin.natAdd 6 (finProdFinEquiv ((0 : Fin 2), idx.2))))
  let u₁ : ℂ × (Fin 6 → ℂ) → (Fin 4 → ℂ) := fun q a =>
    let idx : Fin 2 × Fin 2 := finProdFinEquiv.symm a
    Fm₁ q.1 (Fin.init q.2) (q.2 5) idx.1 idx.2
  let u₂ : ℂ × (Fin 6 → ℂ) → (Fin 4 → ℂ) := fun q a =>
    let idx : Fin 2 × Fin 2 := finProdFinEquiv.symm a
    Fm₂ q.1 (Fin.init q.2) (q.2 5) idx.1 idx.2
  have hto3_an : ∀ q : ℂ × (Fin 6 → ℂ), AnalyticAt ℂ (fun p : ℂ × (Fin 6 → ℂ) => (p.1, Fin.init p.2, p.2 5)) q := fun q =>
    analyticAt_fst.prod ((d4c_an_pi fun k : Fin 5 => d4c_an_comp_of analyticAt_snd (d4c_an_proj k.castSucc q.2)).prod
      (d4c_an_comp_of analyticAt_snd (d4c_an_proj 5 q.2)))
  have hu_an : ∀ a : Fin 4, AnalyticOnNhd ℂ (fun q => u₁ q a) (ball 0 r_o ×ˢ W₆o) ∧
      AnalyticOnNhd ℂ (fun q => u₂ q a) (ball 0 r_o ×ˢ W₆o) := fun a =>
    ⟨fun q hq => d4c_an_comp_of (hto3_an q) ((hFmB (q.1, Fin.init q.2, q.2 5) (by
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (min_le_left _ _))
          (max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hq.2.1) (min_le_left _ _))
            (lt_of_lt_of_le (Metric.mem_ball.mp hq.2.2) (min_le_left _ _)))) _ _).1),
     fun q hq => d4c_an_comp_of (hto3_an q) ((hFmB (q.1, Fin.init q.2, q.2 5) (by
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (min_le_left _ _))
          (max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hq.2.1) (min_le_left _ _))
            (lt_of_lt_of_le (Metric.mem_ball.mp hq.2.2) (min_le_left _ _)))) _ _).2)⟩
  have hκ_V10 : AnalyticOnNhd ℂ (fun q : ℂ × (Fin 10 → ℂ) => opticalPotential (tp4T Y₁ X₁ i q.1 (Fin.init (fun k => q.2 (Fin.castAdd 4 k)))) (q.2 (Fin.castAdd 4 5))) (ball 0 r_o ×ˢ V10) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 10 → ℂ) => opticalPotential (tp4T Y₂ X₂ i q.1 (Fin.init (fun k => q.2 (Fin.castAdd 4 k)))) (q.2 (Fin.castAdd 4 5))) (ball 0 r_o ×ˢ V10) ∧
      D4cJetEq T10 V10 N (d + N + N * (N + 1))
        (fun q => opticalPotential (tp4T Y₁ X₁ i q.1 (Fin.init (fun k => q.2 (Fin.castAdd 4 k)))) (q.2 (Fin.castAdd 4 5)))
        (fun q => opticalPotential (tp4T Y₂ X₂ i q.1 (Fin.init (fun k => q.2 (Fin.castAdd 4 k)))) (q.2 (Fin.castAdd 4 5))) := by
    have hpr_an : ∀ k : Fin 6, AnalyticOnNhd ℂ (fun v : Fin 10 → ℂ => v (Fin.castAdd 4 k)) V10 := fun k v _ => d4c_an_proj _ v
    have hproj_an : ∀ q : ℂ × (Fin 10 → ℂ),
        AnalyticAt ℂ (fun x : ℂ × (Fin 10 → ℂ) => (x.1, fun k : Fin 6 => x.2 (Fin.castAdd 4 k))) q := fun q =>
      analyticAt_fst.prod (d4c_an_pi fun k => d4c_an_comp_of analyticAt_snd (d4c_an_proj (Fin.castAdd 4 k) q.2))
    refine ⟨fun q hq => d4c_an_comp_of
        (f := fun x : ℂ × (Fin 10 → ℂ) => (x.1, fun k : Fin 6 => x.2 (Fin.castAdd 4 k)))
        (g := fun p : ℂ × (Fin 6 → ℂ) => opticalPotential (tp4T Y₁ X₁ i p.1 (Fin.init p.2)) (p.2 5))
        (hproj_an q)
        (hκ1_an (q.1, fun k => q.2 (Fin.castAdd 4 k)) ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hq.1, hW₆o_sub hq.2⟩),
      fun q hq => d4c_an_comp_of
        (f := fun x : ℂ × (Fin 10 → ℂ) => (x.1, fun k : Fin 6 => x.2 (Fin.castAdd 4 k)))
        (g := fun p : ℂ × (Fin 6 → ℂ) => opticalPotential (tp4T Y₂ X₂ i p.1 (Fin.init p.2)) (p.2 5))
        (hproj_an q)
        (hκ2_an (q.1, fun k => q.2 (Fin.castAdd 4 k)) ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hq.1, hW₆o_sub hq.2⟩),
      fun l hl => hEng.2.2.1.1 10 6 T10 ({0, 1, 3, 5} : Finset (Fin 6)) V10 _ (fun v k => v (Fin.castAdd 4 k)) _ _ hV10O
        (d4c_isOpen_W6 _ _ _)
        hpr_an (fun v hv => hW₆o_sub hv)
        (fun v _ hv0 s hs => by fin_cases s <;> simp at hs <;> [exact hv0 0 (by decide); exact hv0 1 (by decide); exact hv0 3 (by decide); exact hv0 5 (by decide)])
        (hκ_jet l hl)⟩
  have hW_props : ∀ a : Fin 4, AnalyticOnNhd ℂ (fun q => W₁ q a) (ball 0 r_o ×ˢ V10) ∧
      AnalyticOnNhd ℂ (fun q => W₂ q a) (ball 0 r_o ×ˢ V10) ∧
      D4cJetEq T10 V10 N (d + N + N * (N + 1)) (fun q => W₁ q a) (fun q => W₂ q a) := fun a => by
    have halg10 := (hEng.1 10 T10 V10 r_o N (d + N + N * (N + 1)) hV10O hr_o).1
    let idx : Fin 2 × Fin 2 := finProdFinEquiv.symm a
    have hzero10 : ∀ (f : ℂ × (Fin 10 → ℂ) → ℂ), D4cJetEq T10 V10 N (d + N + N * (N + 1)) f f := fun f l _ => by
      have hz : (fun v : Fin 10 → ℂ => ampTaylorCoeff (fun ε => f (ε, v) - f (ε, v)) l) = 0 := by
        funext v; cases l <;> simp [ampTaylorCoeff]
      rw [hz]; exact d4c_ideal_zero hV10O _
    dsimp only [W₁, W₂]; change AnalyticOnNhd ℂ (fun q => if idx.1 = 0 then _ else _) _ ∧ _ ∧ _; split_ifs
    · exact ⟨fun q _ => d4c_an_comp_of analyticAt_snd (d4c_an_proj (Fin.natAdd 6 (finProdFinEquiv ((1 : Fin 2), idx.2))) q.2),
        fun q _ => d4c_an_comp_of analyticAt_snd (d4c_an_proj (Fin.natAdd 6 (finProdFinEquiv ((1 : Fin 2), idx.2))) q.2),
        hzero10 (fun q => q.2 (Fin.natAdd 6 (finProdFinEquiv ((1 : Fin 2), idx.2))))⟩
    · have hvp : AnalyticOnNhd ℂ (fun q : ℂ × (Fin 10 → ℂ) => q.2 (Fin.natAdd 6 (finProdFinEquiv ((0 : Fin 2), idx.2)))) (ball 0 r_o ×ˢ V10) :=
        fun q _ => d4c_an_comp_of analyticAt_snd (d4c_an_proj (Fin.natAdd 6 (finProdFinEquiv ((0 : Fin 2), idx.2))) q.2)
      have hm := (halg10 _ _ _ _ hκ_V10.1 hκ_V10.2.1 hvp hvp hκ_V10.2.2
        (hzero10 (fun q => q.2 (Fin.natAdd 6 (finProdFinEquiv ((0 : Fin 2), idx.2)))))).2.2
      have hneg := (halg10 (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) _ _ analyticOnNhd_const analyticOnNhd_const
        (fun q hq => d4c_an_mul (hκ_V10.1 q hq) (hvp q hq)) (fun q hq => d4c_an_mul (hκ_V10.2.1 q hq) (hvp q hq))
        (hzero10 (fun _ => (0 : ℂ))) hm).2.1
      exact ⟨fun q hq => d4c_an_neg (d4c_an_mul (hκ_V10.1 q hq) (hvp q hq)),
        fun q hq => d4c_an_neg (d4c_an_mul (hκ_V10.2.1 q hq) (hvp q hq)),
        fun l hl => (hId 10 T10 V10 hV10O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hneg l hl) fun v _ =>
          d4c_ampTaylorCoeff_congr_eq (Eventually.of_forall fun ε => by ring) l⟩
  have hFm_ode := hEng.2.2.2.2.1 5 4 k5NormalIdx T10 (ball z₀ r_o) r_o V10 r_o N (d + N + N * (N + 1)) W₁ W₂ u₁ u₂
    isOpen_ball hr_o hV10O hr_o (Nat.le_add_left _ _)
    (fun a => (hW_props a).1) (fun a => (hW_props a).2.1) (fun a => (hW_props a).2.2)
    (fun a => (hu_an a).1) (fun a => (hu_an a).2)
    (fun q hq =>
      ⟨by
        change (fun k : Fin 6 => Fin.append q.2 (u₁ q) (Fin.castAdd 4 k)) ∈ W₆o
        have he : (fun k : Fin 6 => Fin.append q.2 (u₁ q) (Fin.castAdd 4 k)) = q.2 := funext fun k => Fin.append_left _ _ k
        rw [he]; exact hq.2,
       by
        change (fun k : Fin 6 => Fin.append q.2 (u₂ q) (Fin.castAdd 4 k)) ∈ W₆o
        have he : (fun k : Fin 6 => Fin.append q.2 (u₂ q) (Fin.castAdd 4 k)) = q.2 := funext fun k => Fin.append_left _ _ k
        rw [he]; exact hq.2⟩)
    (fun w hw => funext fun a => congrFun (congrFun (hFm0_eq (Fin.init w) hw.1 (w 5) hw.2) _) _)
    (fun w _ hw0 s hs => by
      fin_cases s <;> simp [T10] at hs
      · exact (Fin.append_left w (u₁ (0, w)) (0 : Fin 6)).trans (hw0 0 (by decide))
      · exact (Fin.append_left w (u₁ (0, w)) (1 : Fin 6)).trans (hw0 1 (by decide))
      · exact (Fin.append_left w (u₁ (0, w)) (3 : Fin 6)).trans (hw0 3 (by decide))
      · exact (Fin.append_left w (u₁ (0, w)) (5 : Fin 6)).trans (hw0 (Fin.last 5) (Finset.mem_insert_self _ _)))
    (fun a l _ => by
      refine (hId 5 k5NormalIdx (ball z₀ r_o) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (d4c_ideal_zero isOpen_ball _) fun z hz => ?_
      have h0 : ampTaylorCoeff (fun ε => u₁ (ε, Fin.snoc (α := fun _ => ℂ) z (0 : ℂ)) a - u₂ (ε, Fin.snoc (α := fun _ => ℂ) z (0 : ℂ)) a) l =
          ampTaylorCoeff (fun _ : ℂ => (0 : ℂ)) l :=
        d4c_ampTaylorCoeff_congr_eq
          (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hr_o)) fun ε hε => by
            have hR := hFm_reads_o ε hε z hz
            have h5 : Fin.snoc (α := fun _ => ℂ) z (0 : ℂ) (5 : Fin 6) = 0 := Fin.snoc_last (α := fun _ => ℂ) (0 : ℂ) z
            have hi : Fin.init (Fin.snoc (α := fun _ => ℂ) z (0 : ℂ)) = z := Fin.init_snoc (α := fun _ => ℂ) (0 : ℂ) z
            dsimp only [u₁, u₂]; rw [hi, h5, hR.1.2.2.1.2.2.1, hR.2.2.2.1.2.2.1, sub_self]) l
      change (0 : ℂ) = ampTaylorCoeff (fun ε => u₁ (ε, Fin.snoc (α := fun _ => ℂ) z (0 : ℂ)) a - u₂ (ε, Fin.snoc (α := fun _ => ℂ) z (0 : ℂ)) a) l
      rw [h0]; cases l <;> simp [ampTaylorCoeff])
    (fun q hq a => by
      have hR := hFm_reads_o q.1 hq.1 (Fin.init q.2) hq.2.1
      let idx : Fin 2 × Fin 2 := finProdFinEquiv.symm a
      have hone : ∀ (Fm : ℂ → P9Pt → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (Y : ℂ → StoredRayTuple ℂ) (X : ℂ → P9Pt → ℂ → MPt),
          IsOpticalFundamentalOn (ball (0 : ℂ) r_o) (opticalPotential (tp4T Y X i q.1 (Fin.init q.2))) (Fm q.1 (Fin.init q.2)) →
          AnalyticOnNhd ℂ (fun w => Fm q.1 (Fin.init w) (w 5) idx.1 idx.2) W₆o →
          k5PD (Fin.last 5) (fun w => Fm q.1 (Fin.init w) (w 5) idx.1 idx.2) q.2 =
            if idx.1 = 0 then Fm q.1 (Fin.init q.2) (q.2 5) 1 idx.2
            else -(opticalPotential (tp4T Y X i q.1 (Fin.init q.2)) (q.2 5) * Fm q.1 (Fin.init q.2) (q.2 5) 0 idx.2) := by
        intro Fm Y X hFund hAnW
        rw [d4c_k5PD_last_eq_deriv hW₆oO hAnW hq.2]
        have hline : (fun u : ℂ => Fm q.1 (Fin.init (Fin.snoc (α := fun _ => ℂ) (Fin.init q.2) u))
            (Fin.snoc (α := fun _ => ℂ) (Fin.init q.2) u 5) idx.1 idx.2) =
            fun u => Fm q.1 (Fin.init q.2) u idx.1 idx.2 :=
          funext fun u => by rw [Fin.init_snoc, show Fin.snoc (α := fun _ => ℂ) (Fin.init q.2) u (5 : Fin 6) = u from Fin.snoc_last _ _]
        rw [hline]
        have hd := hFund.2.2.2 (q.2 5) hq.2.2 idx.2
        have h10 : idx.1 = 0 ∨ idx.1 = 1 := by omega
        rcases h10 with h0 | h1
        · simp [h0, hd.1.deriv]
        · simp [h1, hd.2.deriv]
      have h1 := hone Fm₁ Y₁ X₁ hR.1.2.2.1 (fun w hw => d4c_an_slice_snd ((hu_an a).1 (q.1, w) ⟨hq.1, hw⟩))
      have h2 := hone Fm₂ Y₂ X₂ hR.2.2.2.1 (fun w hw => d4c_an_slice_snd ((hu_an a).2 (q.1, w) ⟨hq.1, hw⟩))
      have hL1 : (fun k : Fin 6 => Fin.append q.2 (u₁ q) (Fin.castAdd 4 k)) = q.2 := funext fun k => Fin.append_left _ _ k
      have hL2 : (fun k : Fin 6 => Fin.append q.2 (u₂ q) (Fin.castAdd 4 k)) = q.2 := funext fun k => Fin.append_left _ _ k
      dsimp only [W₁, W₂]
      rw [hL1, hL2, show Fin.append q.2 (u₁ q) (Fin.castAdd 4 5) = q.2 5 from Fin.append_left _ _ (5 : Fin 6),
        show Fin.append q.2 (u₂ q) (Fin.castAdd 4 5) = q.2 5 from Fin.append_left _ _ (5 : Fin 6),
        Fin.append_right, Fin.append_right, Fin.append_right, Fin.append_right]
      dsimp only [u₁, u₂]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact ⟨h1, h2⟩)
  rw [Nat.add_sub_cancel] at hFm_ode
  have hS6_eq : insert (Fin.last 5) (k5NormalIdx.map ⟨Fin.castSucc, Fin.castSucc_injective 5⟩) = ({0, 1, 3, 5} : Finset (Fin 6)) := by
    ext s; fin_cases s <;> decide
  -- Step 4C: Compose `Fm_k` with `τ_k = Y_k (.hitTime i j)` via Engine Clause 3b (`d + N` -> `d`), multiply by `diag(1, c_ij)` -> `.optical false`, invert -> `.optical true`!
  have hOpt_an0 : ∀ (inv : Bool) (a b : Fin 2),
      AnalyticAt ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.optical i j inv a b) u.2) (0, z₀) ∧
      AnalyticAt ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.optical i j inv a b) u.2) (0, z₀) := fun inv a b =>
    ⟨d4c_an_optical hAn₁ i j inv a b (d4c_core_sub_parent hDom₁ (.optical i j inv a b)
        ((hEv₁.self_of_nhds).2.2.2.1.2.2.2.2.1 i j inv a b (hCen₁.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀)).1)),
     d4c_an_optical hAn₂ i j inv a b (d4c_core_sub_parent hDom₂ (.optical i j inv a b)
        ((hEv₂.self_of_nhds).2.2.2.1.2.2.2.2.1 i j inv a b (hCen₂.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)).1))⟩
  have hMult_an0 : AnalyticAt ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.multiplier i j false) u.2) (0, z₀) ∧
      AnalyticAt ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.multiplier i j false) u.2) (0, z₀) :=
    ⟨d4c_an_multiplier hAn₁ i j false (d4c_core_sub_parent hDom₁ (.multiplier i j false)
        ((hEv₁.self_of_nhds).2.2.2.1.2.2.2.1 i j false (hCen₁.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀)).1)),
     d4c_an_multiplier hAn₂ i j false (d4c_core_sub_parent hDom₂ (.multiplier i j false)
        ((hEv₂.self_of_nhds).2.2.2.1.2.2.2.1 i j false (hCen₂.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)).1))⟩
  have hφ_an0 : ∀ q : Fin 5, AnalyticAt ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.contact i j q) u.2) (0, z₀) ∧
      AnalyticAt ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.contact i j q) u.2) (0, z₀) := fun q =>
    ⟨d4c_an_contact hAn₁ i j q (d4c_core_sub_parent hDom₁ (.contact i j q)
        ((hEv₁.self_of_nhds).2.2.2.1.2.1 i j q (hCen₁.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀)).1).1),
     d4c_an_contact hAn₂ i j q (d4c_core_sub_parent hDom₂ (.contact i j q)
        ((hEv₂.self_of_nhds).2.2.2.1.2.1 i j q (hCen₂.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)).1).1)⟩
  have hφ10 : storedPoint (Y₁ 0) i j z₀ = k5Transition i j z₀ :=
    ((hEv₁.self_of_nhds).2.2.2.1.2.2.2.2.2.2.2.2.2 i j z₀ (hCen₁.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀)).1).1.symm.trans
      (hCen₁.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀)).2
  have hφ20 : storedPoint (Y₂ 0) i j z₀ = k5Transition i j z₀ :=
    ((hEv₂.self_of_nhds).2.2.2.1.2.2.2.2.2.2.2.2.2 i j z₀ (hCen₂.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)).1).1.symm.trans
      (hCen₂.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)).2
  have hOptBox_ev : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      (∀ inv a b, AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.optical i j inv a b) v.2) u ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.optical i j inv a b) v.2) u) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.multiplier i j false) v.2) u ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.multiplier i j false) v.2) u ∧
      Y₁ u.1 (.hitTime i j) u.2 ∈ ball (0 : ℂ) r_o ∧
      Y₂ u.1 (.hitTime i j) u.2 ∈ ball (0 : ℂ) r_o ∧
      u.2 ∈ U_m ∧ u.2 ∈ D₁.chart i ∧ u.2 ∈ D₂.chart i ∧
      u.2 ∈ (norm₁ u.1).2.1 i j ∧ u.2 ∈ (norm₂ u.1).2.1 i j ∧
      ‖launchRayStart P (Y₁ u.1) i u.2‖ < D₁.pointRadius / 2 ∧
      ‖launchRayStart P (Y₁ u.1) j (storedPoint (Y₁ u.1) i j u.2)‖ < D₁.pointRadius / 2 ∧
      ‖launchRayStart P (Y₂ u.1) i u.2‖ < D₂.pointRadius / 2 ∧
      ‖launchRayStart P (Y₂ u.1) j (storedPoint (Y₂ u.1) i j u.2)‖ < D₂.pointRadius / 2 ∧
      Y₁ 0 (.multiplier i j false) u.2 = Y₂ 0 (.multiplier i j false) u.2 ∧
      (u.2 ∈ k5Sky → ModelSkyOverlap D₁ i j u.2) ∧
      IsLaunchChartNormalization P D₁ (Y₁ u.1) (generationPhysicalRay P Λ L₁ A₁ u.1) (norm₁ u.1) ∧
      IsStoredRayGeometry D₁ (Y₁ u.1) (norm₁ u.1) ∧
      IsLaunchFreshStoredOptics P D₁ (Y₁ u.1) (norm₁ u.1) (L₁.metric u.1) ∧
      IsLaunchChartNormalization P D₂ (Y₂ u.1) (generationPhysicalRay P Λ L₂ A₂ u.1) (norm₂ u.1) ∧
      IsStoredRayGeometry D₂ (Y₂ u.1) (norm₂ u.1) ∧
      IsLaunchFreshStoredOptics P D₂ (Y₂ u.1) (norm₂ u.1) (L₂.metric u.1) := by
    have h1 := Filter.eventually_all.mpr fun inv => Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
      (hOpt_an0 inv a b).1.eventually_analyticAt.and (hOpt_an0 inv a b).2.eventually_analyticAt
    have h2 := hMult_an0.1.eventually_analyticAt.and hMult_an0.2.eventually_analyticAt
    have hτ10 : Y₁ 0 (.hitTime i j) z₀ = 0 := (hEv₁.self_of_nhds).2.2.2.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀)
    have hτ20 : Y₂ 0 (.hitTime i j) z₀ = 0 := (hEv₂.self_of_nhds).2.2.2.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)
    have h3 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), Y₁ u.1 (.hitTime i j) u.2 ∈ ball (0 : ℂ) r_o :=
      (hτ_an1 (0, z₀) ⟨Metric.mem_ball_self hrε_x, Metric.mem_ball_self hr_zx⟩).continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (by rw [hτ10]; exact Metric.mem_ball_self hr_o))
    have h4 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), Y₂ u.1 (.hitTime i j) u.2 ∈ ball (0 : ℂ) r_o :=
      (hτ_an2 (0, z₀) ⟨Metric.mem_ball_self hrε_x, Metric.mem_ball_self hr_zx⟩).continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (by rw [hτ20]; exact Metric.mem_ball_self hr_o))
    have hsnd_c : ContinuousAt (Prod.snd : ℂ × P9Pt → P9Pt) ((0 : ℂ), z₀) := continuous_snd.continuousAt
    have hfst_c : ContinuousAt (Prod.fst : ℂ × P9Pt → ℂ) ((0 : ℂ), z₀) := continuous_fst.continuousAt
    have h5 := hsnd_c.preimage_mem_nhds (hU_mO.mem_nhds hz₀_m)
    have h6 := hsnd_c.preimage_mem_nhds ((hDom₁.2.2.2.1 i).mem_nhds (d4c_compactSky_mem_chart hDom₁ i hz₀.1))
    have h7 := hsnd_c.preimage_mem_nhds ((hDom₂.2.2.2.1 i).mem_nhds (d4c_compactSky_mem_chart hDom₂ i hz₀.1))
    have hst1i_0 : launchRayStart P (Y₁ 0) i z₀ = 0 := (hStart i).2.1 z₀ hz₀_s hz₀.1.1
    have hst2i_0 : launchRayStart P (Y₂ 0) i z₀ = 0 := ((hStart i).1 z₀ hz₀_s).symm.trans hst1i_0
    have hst1j_0 : launchRayStart P (Y₁ 0) j (storedPoint (Y₁ 0) i j z₀) = 0 := by rw [hφ10]; exact (hStart j).2.1 _ htz₀_s hz₀.2.2.1
    have hst2j_0 : launchRayStart P (Y₂ 0) j (storedPoint (Y₂ 0) i j z₀) = 0 := by rw [hφ20]; exact ((hStart j).1 _ htz₀_s).symm.trans ((hStart j).2.1 _ htz₀_s hz₀.2.2.1)
    have hlt1i : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ‖launchRayStart P (Y₁ u.1) i u.2‖ < D₁.pointRadius / 2 :=
      (continuous_norm.continuousAt.comp (d4c_an_pi fun a => ((hStart i).2.2 a).1 (0, z₀) ⟨Metric.mem_ball_self hrε_s, hz₀_s⟩).continuousAt).eventually
        ((isOpen_lt continuous_id continuous_const).mem_nhds (by dsimp; rw [hst1i_0, norm_zero]; exact half_pos hDom₁.1))
    have hlt2i : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ‖launchRayStart P (Y₂ u.1) i u.2‖ < D₂.pointRadius / 2 :=
      (continuous_norm.continuousAt.comp (d4c_an_pi fun a => ((hStart i).2.2 a).2 (0, z₀) ⟨Metric.mem_ball_self hrε_s, hz₀_s⟩).continuousAt).eventually
        ((isOpen_lt continuous_id continuous_const).mem_nhds (by dsimp; rw [hst2i_0, norm_zero]; exact half_pos hDom₂.1))
    have hlt1j : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ‖launchRayStart P (Y₁ u.1) j (storedPoint (Y₁ u.1) i j u.2)‖ < D₁.pointRadius / 2 :=
      (continuous_norm.continuousAt.comp (((d4c_an_pi fun a => ((hStart j).2.2 a).1 (0, k5Transition i j z₀) ⟨Metric.mem_ball_self hrε_s, htz₀_s⟩).continuousAt).comp_of_eq
        (continuousAt_fst.prodMk (d4c_an_pi fun q => (hφ_an0 q).1).continuousAt) (Prod.ext rfl hφ10))).eventually
        ((isOpen_lt continuous_id continuous_const).mem_nhds (by change ‖launchRayStart P (Y₁ 0) j (storedPoint (Y₁ 0) i j z₀)‖ < D₁.pointRadius / 2; rw [hst1j_0, norm_zero]; exact half_pos hDom₁.1))
    have hlt2j : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ‖launchRayStart P (Y₂ u.1) j (storedPoint (Y₂ u.1) i j u.2)‖ < D₂.pointRadius / 2 :=
      (continuous_norm.continuousAt.comp (((d4c_an_pi fun a => ((hStart j).2.2 a).2 (0, k5Transition i j z₀) ⟨Metric.mem_ball_self hrε_s, htz₀_s⟩).continuousAt).comp_of_eq
        (continuousAt_fst.prodMk (d4c_an_pi fun q => (hφ_an0 q).2).continuousAt) (Prod.ext rfl hφ20))).eventually
        ((isOpen_lt continuous_id continuous_const).mem_nhds (by change ‖launchRayStart P (Y₂ 0) j (storedPoint (Y₂ 0) i j z₀)‖ < D₂.pointRadius / 2; rw [hst2j_0, norm_zero]; exact half_pos hDom₂.1))
    have h8 := hsnd_c.eventually hMult0
    have h9 := hsnd_c.eventually (d4c_eventually_modelSkyOverlap hDom₁.2.1 hz₀)
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, hOv1, hOv2, hlt1i, hlt1j, hlt2i, hlt2j, h8, h9,
      hfst_c.eventually hEv₁, hfst_c.eventually hEv₂] with
      u a b c d e f g o1 o2 l1i l1j l2i l2j m0 mo e1 e2
    exact ⟨a, b.1, b.2, c, d, e, f, g, o1, o2, l1i, l1j, l2i, l2j, m0, mo,
      e1.2.1, e1.2.2.2.1, e1.2.2.2.2.1, e2.2.1, e2.2.2.2.1, e2.2.2.2.2.1⟩
  obtain ⟨r_b0, hr_b0, hOptB⟩ := Metric.eventually_nhds_iff_ball.mp hOptBox_ev
  let rε_f : ℝ := min r_b0 (min r_o rε_x)
  let r_zf : ℝ := min r_b0 (min r_o r_zx)
  have hrε_f : 0 < rε_f := lt_min hr_b0 (lt_min hr_o hrε_x)
  have hr_zf : 0 < r_zf := lt_min hr_b0 (lt_min hr_o hr_zx)
  have hOpt_on : ∀ u ∈ ball (0 : ℂ) rε_f ×ˢ ball z₀ r_zf,
      (∀ inv a b, AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.optical i j inv a b) v.2) u ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.optical i j inv a b) v.2) u) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.multiplier i j false) v.2) u ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.multiplier i j false) v.2) u ∧
      Y₁ u.1 (.hitTime i j) u.2 ∈ ball (0 : ℂ) r_o ∧
      Y₂ u.1 (.hitTime i j) u.2 ∈ ball (0 : ℂ) r_o ∧
      u.2 ∈ U_m ∧ u.2 ∈ D₁.chart i ∧ u.2 ∈ D₂.chart i ∧
      u.2 ∈ (norm₁ u.1).2.1 i j ∧ u.2 ∈ (norm₂ u.1).2.1 i j ∧
      ‖launchRayStart P (Y₁ u.1) i u.2‖ < D₁.pointRadius / 2 ∧
      ‖launchRayStart P (Y₁ u.1) j (storedPoint (Y₁ u.1) i j u.2)‖ < D₁.pointRadius / 2 ∧
      ‖launchRayStart P (Y₂ u.1) i u.2‖ < D₂.pointRadius / 2 ∧
      ‖launchRayStart P (Y₂ u.1) j (storedPoint (Y₂ u.1) i j u.2)‖ < D₂.pointRadius / 2 ∧
      Y₁ 0 (.multiplier i j false) u.2 = Y₂ 0 (.multiplier i j false) u.2 ∧
      (u.2 ∈ k5Sky → ModelSkyOverlap D₁ i j u.2) ∧
      IsLaunchChartNormalization P D₁ (Y₁ u.1) (generationPhysicalRay P Λ L₁ A₁ u.1) (norm₁ u.1) ∧
      IsStoredRayGeometry D₁ (Y₁ u.1) (norm₁ u.1) ∧
      IsLaunchFreshStoredOptics P D₁ (Y₁ u.1) (norm₁ u.1) (L₁.metric u.1) ∧
      IsLaunchChartNormalization P D₂ (Y₂ u.1) (generationPhysicalRay P Λ L₂ A₂ u.1) (norm₂ u.1) ∧
      IsStoredRayGeometry D₂ (Y₂ u.1) (norm₂ u.1) ∧
      IsLaunchFreshStoredOptics P D₂ (Y₂ u.1) (norm₂ u.1) (L₂.metric u.1) := fun u hu =>
    hOptB u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_left _ _), lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (min_le_left _ _)⟩)
  -- Compose `Fm_k` at `u = τ_k` via Engine Clause 3b
  let ψ₁ : ℂ × P9Pt → (Fin 6 → ℂ) := fun u => Fin.snoc (α := fun _ => ℂ) u.2 (Y₁ u.1 (.hitTime i j) u.2)
  let ψ₂ : ℂ × P9Pt → (Fin 6 → ℂ) := fun u => Fin.snoc (α := fun _ => ℂ) u.2 (Y₂ u.1 (.hitTime i j) u.2)
  have hψ_props : ∀ s : Fin 6, AnalyticOnNhd ℂ (fun u => ψ₁ u s) (ball 0 rε_f ×ˢ ball z₀ r_zf) ∧
      AnalyticOnNhd ℂ (fun u => ψ₂ u s) (ball 0 rε_f ×ˢ ball z₀ r_zf) ∧
      D4cJetEq k5NormalIdx (ball z₀ r_zf) N (d + N) (fun u => ψ₁ u s) (fun u => ψ₂ u s) :=
    Fin.lastCases
      (by
        have e1 : (fun u => ψ₁ u (Fin.last 5)) = fun u => Y₁ u.1 (.hitTime i j) u.2 := funext fun u => Fin.snoc_last _ _
        have e2 : (fun u => ψ₂ u (Fin.last 5)) = fun u => Y₂ u.1 (.hitTime i j) u.2 := funext fun u => Fin.snoc_last _ _
        rw [e1, e2]
        exact ⟨hτ_an1.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _))) (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)))),
          hτ_an2.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _))) (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)))),
          d4c_jet_restrict hId isOpen_ball isOpen_ball (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _))) hτ_jet⟩)
      (fun k => by
        have e1 : (fun u => ψ₁ u k.castSucc) = fun u => u.2 k := funext fun u => Fin.snoc_castSucc _ _ _
        have e2 : (fun u => ψ₂ u k.castSucc) = fun u => u.2 k := funext fun u => Fin.snoc_castSucc _ _ _
        rw [e1, e2]
        exact ⟨fun u _ => d4c_an_comp_of analyticAt_snd (d4c_an_proj k u.2), fun u _ => d4c_an_comp_of analyticAt_snd (d4c_an_proj k u.2),
          fun l _ => by
            have hz : (fun z : P9Pt => ampTaylorCoeff (fun _ : ℂ => z k - z k) l) = 0 := by
              funext z; cases l <;> simp [ampTaylorCoeff]
            rw [hz]; exact d4c_ideal_zero isOpen_ball _⟩)
  have hFm_hit : ∀ a b : Fin 2,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Fm₁ u.1 u.2 (Y₁ u.1 (.hitTime i j) u.2) a b) (ball 0 rε_f ×ˢ ball z₀ r_zf) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Fm₂ u.1 u.2 (Y₂ u.1 (.hitTime i j) u.2) a b) (ball 0 rε_f ×ˢ ball z₀ r_zf) ∧
      D4cJetEq k5NormalIdx (ball z₀ r_zf) N d
        (fun u => Fm₁ u.1 u.2 (Y₁ u.1 (.hitTime i j) u.2) a b)
        (fun u => Fm₂ u.1 u.2 (Y₂ u.1 (.hitTime i j) u.2) a b) := fun a b => by
    have hc := hEng.2.2.1.2 5 6 k5NormalIdx ({0, 1, 3, 5} : Finset (Fin 6)) (ball z₀ r_zf) W₆o rε_f N (d + N) ψ₁ ψ₂
      (fun q => u₁ q (finProdFinEquiv (a, b))) (fun q => u₂ q (finProdFinEquiv (a, b)))
      isOpen_ball hW₆oO hrε_f (Nat.le_add_left N _)
      (fun s => (hψ_props s).1) (fun s => (hψ_props s).2.1)
      (fun u hu => ⟨⟨by dsimp only [ψ₁]; rw [Fin.init_snoc]; exact Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hu.2,
          by dsimp only [ψ₁]; rw [Fin.snoc_last]; exact (hOpt_on u hu).2.2.2.1⟩,
        ⟨by dsimp only [ψ₂]; rw [Fin.init_snoc]; exact Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hu.2,
          by dsimp only [ψ₂]; rw [Fin.snoc_last]; exact (hOpt_on u hu).2.2.2.2.1⟩⟩)
      (fun z hz => by dsimp only [ψ₁, ψ₂]; rw [hτ0_eq z (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hz)])
      (fun z hz hz0 s hs => by
        have hsky : z ∈ k5Sky := ⟨hz0 0 (by decide), hz0 1 (by decide), hz0 3 (by decide)⟩
        have hmo := (hOpt_on (0, z) ⟨Metric.mem_ball_self hrε_f, hz⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsky
        have hτ0 := (hEv₁.self_of_nhds).2.2.2.2.2.2.2.2.2 i j z hmo
        fin_cases s <;> simp at hs
        · exact (Fin.snoc_castSucc (α := fun _ => ℂ) _ z (0 : Fin 5)).trans (hz0 0 (by decide))
        · exact (Fin.snoc_castSucc (α := fun _ => ℂ) _ z (1 : Fin 5)).trans (hz0 1 (by decide))
        · exact (Fin.snoc_castSucc (α := fun _ => ℂ) _ z (3 : Fin 5)).trans (hz0 3 (by decide))
        · exact (Fin.snoc_last (α := fun _ => ℂ) _ z).trans hτ0)
      (fun s => (hψ_props s).2.2)
      ((hu_an (finProdFinEquiv (a, b))).1.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))) Subset.rfl))
      ((hu_an (finProdFinEquiv (a, b))).2.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))) Subset.rfl))
      (hS6_eq ▸ hFm_ode (finProdFinEquiv (a, b)))
    rw [Nat.add_sub_cancel] at hc
    have hrew1 : ∀ u : ℂ × P9Pt, u₁ (u.1, ψ₁ u) (finProdFinEquiv (a, b)) = Fm₁ u.1 u.2 (Y₁ u.1 (.hitTime i j) u.2) a b := fun u => by
      dsimp only [u₁, ψ₁]; rw [Fin.init_snoc, show Fin.snoc (α := fun _ => ℂ) u.2 _ (5 : Fin 6) = Y₁ u.1 (.hitTime i j) u.2 from Fin.snoc_last _ _, Equiv.symm_apply_apply]
    have hrew2 : ∀ u : ℂ × P9Pt, u₂ (u.1, ψ₂ u) (finProdFinEquiv (a, b)) = Fm₂ u.1 u.2 (Y₂ u.1 (.hitTime i j) u.2) a b := fun u => by
      dsimp only [u₂, ψ₂]; rw [Fin.init_snoc, show Fin.snoc (α := fun _ => ℂ) u.2 _ (5 : Fin 6) = Y₂ u.1 (.hitTime i j) u.2 from Fin.snoc_last _ _, Equiv.symm_apply_apply]
    exact ⟨fun u hu => (d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun s => (hψ_props s).1 u hu))
        ((hu_an (finProdFinEquiv (a, b))).1 (u.1, ψ₁ u) ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hu.1,
          by dsimp only [ψ₁]; rw [Fin.init_snoc]; exact Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hu.2,
          by dsimp only [ψ₁]; rw [Fin.snoc_last]; exact (hOpt_on u hu).2.2.2.1⟩)).congr (Eventually.of_forall hrew1),
      fun u hu => (d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun s => (hψ_props s).2.1 u hu))
        ((hu_an (finProdFinEquiv (a, b))).2 (u.1, ψ₂ u) ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hu.1,
          by dsimp only [ψ₂]; rw [Fin.init_snoc]; exact Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hu.2,
          by dsimp only [ψ₂]; rw [Fin.snoc_last]; exact (hOpt_on u hu).2.2.2.2.1⟩)).congr (Eventually.of_forall hrew2),
      fun l hl => (hId 5 k5NormalIdx (ball z₀ r_zf) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (hc l hl) fun z _ =>
        d4c_ampTaylorCoeff_congr_eq (Eventually.of_forall fun ε => by dsimp only; rw [hrew1 (ε, z), hrew2 (ε, z)]) l⟩
  -- Match `storedOptical Y_k i j false` with `diag(1, mult) * Fm_k(τ_k)` via `d4c_storedOptical_formula`!
  have hOptF_eq : ∀ u ∈ ball (0 : ℂ) rε_f ×ˢ ball z₀ r_zf,
      storedOptical (Y₁ u.1) i j false u.2 = !![1, 0; 0, Y₁ u.1 (.multiplier i j false) u.2] * Fm₁ u.1 u.2 (Y₁ u.1 (.hitTime i j) u.2) ∧
      storedOptical (Y₂ u.1) i j false u.2 = !![1, 0; 0, Y₂ u.1 (.multiplier i j false) u.2] * Fm₂ u.1 u.2 (Y₂ u.1 (.hitTime i j) u.2) := fun u hu => by
    have ho := hOpt_on u hu
    have hR := hFm_reads_o u.1 (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hu.1)
      u.2 (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hu.2)
    refine ⟨d4c_storedOptical_formula hConvPre hFundEq hFrameCore ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        i j u.2 ho.2.2.2.2.2.2.2.2.1 ho.2.2.2.2.2.2.1 ho.2.2.2.2.2.2.2.2.2.2.1 ho.2.2.2.2.2.2.2.2.2.2.2.1
        isOpen_ball (convex_ball _ _) hR.1.1 hR.1.2.1 hR.1.2.2.1 ho.2.2.2.1 hR.1.2.2.2,
      d4c_storedOptical_formula hConvPre hFundEq hFrameCore ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        i j u.2 ho.2.2.2.2.2.2.2.2.2.1 ho.2.2.2.2.2.2.2.1 ho.2.2.2.2.2.2.2.2.2.2.2.2.1 ho.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        isOpen_ball (convex_ball _ _) hR.2.1 hR.2.2.1 hR.2.2.2.1 ho.2.2.2.2.1 hR.2.2.2.2⟩
  have hMult_j : D4cJetEq k5NormalIdx (ball z₀ r_zf) N d
      (fun u => Y₁ u.1 (.multiplier i j false) u.2) (fun u => Y₂ u.1 (.multiplier i j false) u.2) := fun l hl => by
    have hsub : ball z₀ r_zf ⊆ U_m := fun z hz => (hOpt_on (0, z) ⟨Metric.mem_ball_self hrε_f, hz⟩).2.2.2.2.2.1
    have hres := d4c_ideal_restrict hId hU_mO isOpen_ball hsub (hMultJet l hl)
    refine (hId 5 k5NormalIdx (ball z₀ r_zf) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ hres fun z hz => ?_
    have ha1 := d4c_an_comp_of (analyticAt_id.prod (analyticAt_const (v := z))) ((hOpt_on (0, z) ⟨Metric.mem_ball_self hrε_f, hz⟩).2.1)
    have ha2 := d4c_an_comp_of (analyticAt_id.prod (analyticAt_const (v := z))) ((hOpt_on (0, z) ⟨Metric.mem_ball_self hrε_f, hz⟩).2.2.1)
    rw [d4c_jetCoeff_sub hBasic N _ _ l, hTrunc N _ l, hTrunc N _ l]; simp only [hl, ↓reduceIte]; exact (d4c_ampTaylorCoeff_sub_lin ha1 ha2 l).symm
  have hOptF_j : ∀ a b : Fin 2, D4cJetEq k5NormalIdx (ball z₀ r_zf) N d
      (fun u => Y₁ u.1 (.optical i j false a b) u.2) (fun u => Y₂ u.1 (.optical i j false a b) u.2) := fun a b => by
    have halg5 := (hEng.1 5 k5NormalIdx (ball z₀ r_zf) rε_f N d isOpen_ball hrε_f).1
    fin_cases a
    · intro l hl
      refine (hId 5 k5NormalIdx (ball z₀ r_zf) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ ((hFm_hit 0 b).2.2 l hl) fun z hz =>
        d4c_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_f)) fun ε hε => by
          have he := hOptF_eq (ε, z) ⟨hε, hz⟩
          have e1 := congrFun (congrFun he.1 0) b; have e2 := congrFun (congrFun he.2 0) b
          simp only [storedOptical, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero] at e1 e2
          dsimp only; rw [← e1, ← e2]; rfl) l
    · have hm := (halg5 _ _ _ _ (fun u hu => (hOpt_on u hu).2.1) (fun u hu => (hOpt_on u hu).2.2.1)
        (hFm_hit 1 b).1 (hFm_hit 1 b).2.1 hMult_j (hFm_hit 1 b).2.2).2.2
      intro l hl
      refine (hId 5 k5NormalIdx (ball z₀ r_zf) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (hm l hl) fun z hz =>
        d4c_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_f)) fun ε hε => by
          have he := hOptF_eq (ε, z) ⟨hε, hz⟩
          have e1 := congrFun (congrFun he.1 1) b; have e2 := congrFun (congrFun he.2 1) b
          simp only [storedOptical, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add] at e1 e2
          dsimp only; rw [← e1, ← e2]; rfl) l
  -- `.optical i j true` = `(storedOptical Y_k i j false)⁻¹` via Engine Clause 1 matrix inverse!
  have hOptT_j : ∀ a b : Fin 2, D4cJetEq k5NormalIdx (ball z₀ r_zf) N d
      (fun u => Y₁ u.1 (.optical i j true a b) u.2) (fun u => Y₂ u.1 (.optical i j true a b) u.2) := by
    have hInv := (hEng.1 5 k5NormalIdx (ball z₀ r_zf) rε_f N d isOpen_ball hrε_f).2.2 2
      (fun u => storedOptical (Y₁ u.1) i j false u.2) (fun u => storedOptical (Y₂ u.1) i j false u.2)
      (fun a b u hu => ((hOpt_on u hu).1 false a b).1) (fun a b u hu => ((hOpt_on u hu).1 false a b).2)
      (fun z hz => by
        have ho := hOpt_on (0, z) ⟨Metric.mem_ball_self hrε_f, hz⟩
        have hrel1 := ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2 i j z ho.2.2.2.2.2.2.2.2.1
        have hdet : (storedOptical (Y₁ 0) i j false z).det ≠ 0 := by
          rw [hrel1.2.2.2.2.2, hrel1.2.1]; intro h0; have hm := hrel1.2.2.1; rw [h0, zero_mul] at hm; exact zero_ne_one hm
        have he0 := hOptF_eq (0, z) ⟨Metric.mem_ball_self hrε_f, hz⟩
        have hEq0 : storedOptical (Y₁ 0) i j false z = storedOptical (Y₂ 0) i j false z := by
          rw [he0.1, he0.2, ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hτ0_eq z (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hz),
            hFm0_eq z (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hz) _ ho.2.2.2.2.1]
        exact ⟨hdet, hEq0⟩)
      hOptF_j
    intro a b l hl
    refine (hId 5 k5NormalIdx (ball z₀ r_zf) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (hInv a b l hl) fun z hz =>
      d4c_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_f)) fun ε hε => by
        have ho := hOpt_on (ε, z) ⟨hε, hz⟩
        have hr1 := ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2 i j z ho.2.2.2.2.2.2.2.2.1
        have hr2 := ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2 i j z ho.2.2.2.2.2.2.2.2.2.1
        have e1 := congrFun (congrFun hr1.2.2.2.1 a) b
        have e2 := congrFun (congrFun hr2.2.2.2.1 a) b
        dsimp only; rw [← e1, ← e2]; rfl) l
  refine ⟨rε_f, r_zf, hrε_f, hr_zf, fun inv a b => ?_⟩
  cases inv
  · exact ⟨fun u hu => ((hOpt_on u hu).1 false a b).1, fun u hu => ((hOpt_on u hu).1 false a b).2, hOptF_j a b⟩
  · exact ⟨fun u hu => ((hOpt_on u hu).1 true a b).1, fun u hu => ((hOpt_on u hu).1 true a b).2, hOptT_j a b⟩

/-! ## Section 6: Affine Transport (`.affine`) Local Jet Propagation -/

private def d4cAffineToProd : (Fin 6 → ℂ) →ₗ[ℂ] (P9Pt × ℂ) where
  toFun w := (Fin.init w, w (Fin.last 5))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def d4cAffineFromProd : (P9Pt × ℂ) →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun p := Fin.snoc (α := fun _ => ℂ) p.1 p.2
  map_add' p q := by
    ext s; refine Fin.lastCases ?_ (fun k => ?_) s
    · change Fin.snoc (α := fun _ => ℂ) (p.1 + q.1) (p.2 + q.2) (Fin.last 5) =
        Fin.snoc (α := fun _ => ℂ) p.1 p.2 (Fin.last 5) + Fin.snoc (α := fun _ => ℂ) q.1 q.2 (Fin.last 5)
      rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]
    · change Fin.snoc (α := fun _ => ℂ) (p.1 + q.1) (p.2 + q.2) k.castSucc =
        Fin.snoc (α := fun _ => ℂ) p.1 p.2 k.castSucc + Fin.snoc (α := fun _ => ℂ) q.1 q.2 k.castSucc
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
  map_smul' c p := by
    ext s; refine Fin.lastCases ?_ (fun k => ?_) s
    · change Fin.snoc (α := fun _ => ℂ) (c • p.1) (c • p.2) (Fin.last 5) = c • Fin.snoc (α := fun _ => ℂ) p.1 p.2 (Fin.last 5)
      rw [Fin.snoc_last, Fin.snoc_last]
    · change Fin.snoc (α := fun _ => ℂ) (c • p.1) (c • p.2) k.castSucc = c • Fin.snoc (α := fun _ => ℂ) p.1 p.2 k.castSucc
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

private def d4cAffineEquiv : (Fin 6 → ℂ) ≃ₗᵢ[ℂ] (P9Pt × ℂ) where
  toLinearMap := d4cAffineToProd
  invFun := d4cAffineFromProd
  left_inv w := by
    ext s; refine Fin.lastCases ?_ (fun k => ?_) s
    · change Fin.snoc (α := fun _ => ℂ) (Fin.init w) (w (Fin.last 5)) (Fin.last 5) = w (Fin.last 5)
      exact Fin.snoc_last _ _
    · change Fin.snoc (α := fun _ => ℂ) (Fin.init w) (w (Fin.last 5)) k.castSucc = w k.castSucc
      exact Fin.snoc_castSucc _ _ _
  right_inv p := Prod.ext (Fin.init_snoc (α := fun _ => ℂ) p.2 p.1) (Fin.snoc_last (α := fun _ => ℂ) p.2 p.1)
  norm_map' w := by
    rw [Prod.norm_def, Pi.norm_def, Pi.norm_def]
    change (((Finset.univ.sup fun k : Fin 5 => ‖w k.castSucc‖₊) ⊔ ‖w (Fin.last 5)‖₊ : NNReal) : ℝ) =
      ((Finset.univ.sup fun i : Fin 6 => ‖w i‖₊ : NNReal) : ℝ)
    have h : (Finset.univ.sup fun i : Fin 6 => ‖w i‖₊) =
        (Finset.univ.sup fun k : Fin 5 => ‖w k.castSucc‖₊) ⊔ ‖w (Fin.last 5)‖₊ := by
      apply le_antisymm
      · refine Finset.sup_le fun s _ => ?_
        refine Fin.lastCases (le_sup_right) (fun k => le_trans (Finset.le_sup (f := fun k : Fin 5 => ‖w k.castSucc‖₊) (Finset.mem_univ k)) le_sup_left) s
      · refine sup_le (Finset.sup_le fun k _ => Finset.le_sup (f := fun s : Fin 6 => ‖w s‖₊) (Finset.mem_univ k.castSucc))
          (Finset.le_sup (f := fun s : Fin 6 => ‖w s‖₊) (Finset.mem_univ (Fin.last 5)))
    rw [h]

private theorem d4c_step5b_affine_transfer
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus) (hTrunc : T_6_jet_coeff_trunc_formula)
    {N d : ℕ} (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (slope₁ slope₂ shift₁ shift₂ : ℂ × P9Pt → ℂ)
    (i j : K5Chart) (z₀ : P9Pt) (hz₀ : CompactModelSkyOverlap i j z₀)
    {rε_a r_za r_ta : ℝ} (hrε_a : 0 < rε_a) (hr_za : 0 < r_za) (hr_ta : 0 < r_ta)
    (hAff_an6 : ∀ q : Fin 6,
      AnalyticOnNhd ℂ (fun p : ℂ × (Fin 6 → ℂ) => Y₁ p.1 (.affine i j q) (d4cAffineEquiv p.2))
        (ball 0 rε_a ×ˢ {w : Fin 6 → ℂ | Fin.init w ∈ ball z₀ r_za ∧ w (Fin.last 5) ∈ ball (0 : ℂ) r_ta}) ∧
      AnalyticOnNhd ℂ (fun p : ℂ × (Fin 6 → ℂ) => Y₂ p.1 (.affine i j q) (d4cAffineEquiv p.2))
        (ball 0 rε_a ×ˢ {w : Fin 6 → ℂ | Fin.init w ∈ ball z₀ r_za ∧ w (Fin.last 5) ∈ ball (0 : ℂ) r_ta}))
    (hSlope_an1 : AnalyticOnNhd ℂ slope₁ (ball 0 rε_a ×ˢ ball z₀ r_za))
    (hSlope_an2 : AnalyticOnNhd ℂ slope₂ (ball 0 rε_a ×ˢ ball z₀ r_za))
    (hSlope_jet : D4cJetEq k5NormalIdx (ball z₀ r_za) N d slope₁ slope₂)
    (hShift_an1 : AnalyticOnNhd ℂ shift₁ (ball 0 rε_a ×ˢ ball z₀ r_za))
    (hShift_an2 : AnalyticOnNhd ℂ shift₂ (ball 0 rε_a ×ˢ ball z₀ r_za))
    (hShift_jet : D4cJetEq k5NormalIdx (ball z₀ r_za) N d shift₁ shift₂)
    (hCont_jet : ∀ r : Fin 5, D4cJetEq k5NormalIdx (ball z₀ r_za) N d
      (fun u => Y₁ u.1 (.contact i j r) u.2) (fun u => Y₂ u.1 (.contact i j r) u.2))
    (hAff_eq5 : ∀ ε ∈ ball (0 : ℂ) rε_a, ∀ w ∈ {w : Fin 6 → ℂ | Fin.init w ∈ ball z₀ r_za ∧ w (Fin.last 5) ∈ ball (0 : ℂ) r_ta},
      Y₁ ε (.affine i j (Fin.last 5)) (d4cAffineEquiv w) = slope₁ (ε, Fin.init w) * w (Fin.last 5) - shift₁ (ε, Fin.init w) ∧
      Y₂ ε (.affine i j (Fin.last 5)) (d4cAffineEquiv w) = slope₂ (ε, Fin.init w) * w (Fin.last 5) - shift₂ (ε, Fin.init w))
    (hAff_eqc : ∀ (r : Fin 5), ∀ ε ∈ ball (0 : ℂ) rε_a, ∀ w ∈ {w : Fin 6 → ℂ | Fin.init w ∈ ball z₀ r_za ∧ w (Fin.last 5) ∈ ball (0 : ℂ) r_ta},
      Y₁ ε (.affine i j r.castSucc) (d4cAffineEquiv w) = Y₁ ε (.contact i j r) (Fin.init w) ∧
      Y₂ ε (.affine i j r.castSucc) (d4cAffineEquiv w) = Y₂ ε (.contact i j r) (Fin.init w)) :
    ∀ (q : Fin 6) (l : ℕ), l ≤ N →
      AnalyticAt ℂ (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.affine i j q) u)) l) (z₀, 0) ∧
      AnalyticAt ℂ (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.affine i j q) u)) l) (z₀, 0) ∧
      ∀ m ≤ d,
        iteratedFDeriv ℂ m (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.affine i j q) u)) l) (z₀, 0) =
          iteratedFDeriv ℂ m (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.affine i j q) u)) l) (z₀, 0) := by
  let U₆a : Set (Fin 6 → ℂ) := {w | Fin.init w ∈ ball z₀ r_za ∧ w (Fin.last 5) ∈ ball (0 : ℂ) r_ta}
  have hU₆aO : IsOpen U₆a := d4c_isOpen_W6 z₀ r_za r_ta
  let S₆a : Finset (Fin 6) := {0, 1, 3}
  have hAff_j6 : ∀ q : Fin 6, D4cJetEq S₆a U₆a N d
      (fun p => Y₁ p.1 (.affine i j q) (d4cAffineEquiv p.2))
      (fun p => Y₂ p.1 (.affine i j q) (d4cAffineEquiv p.2)) := fun q => by
    have hinit_an : ∀ k : Fin 5, AnalyticOnNhd ℂ (fun w : Fin 6 → ℂ => Fin.init w k) U₆a := fun k w _ => d4c_an_proj k.castSucc w
    refine Fin.lastCases ?_ (fun r => ?_) q
    · have hpull_sl : D4cJetEq S₆a U₆a N d
          (fun p => slope₁ (p.1, Fin.init p.2)) (fun p => slope₂ (p.1, Fin.init p.2)) := fun l hl =>
        hEng.2.2.1.1 6 5 S₆a k5NormalIdx U₆a (ball z₀ r_za) Fin.init _ _ hU₆aO isOpen_ball hinit_an
          (fun _ hw => hw.1) (fun w _ hw0 s hs => by fin_cases s <;> simp [k5NormalIdx] at hs <;> [exact hw0 0 (by decide); exact hw0 1 (by decide); exact hw0 3 (by decide)])
          (hSlope_jet l hl)
      have hpull_sh : D4cJetEq S₆a U₆a N d
          (fun p => shift₁ (p.1, Fin.init p.2)) (fun p => shift₂ (p.1, Fin.init p.2)) := fun l hl =>
        hEng.2.2.1.1 6 5 S₆a k5NormalIdx U₆a (ball z₀ r_za) Fin.init _ _ hU₆aO isOpen_ball hinit_an
          (fun _ hw => hw.1) (fun w _ hw0 s hs => by fin_cases s <;> simp [k5NormalIdx] at hs <;> [exact hw0 0 (by decide); exact hw0 1 (by decide); exact hw0 3 (by decide)])
          (hShift_jet l hl)
      have hzero_t : D4cJetEq S₆a U₆a N d
          (fun p : ℂ × (Fin 6 → ℂ) => p.2 (Fin.last 5)) (fun p : ℂ × (Fin 6 → ℂ) => p.2 (Fin.last 5)) := fun l _ => by
        have hz : (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun _ : ℂ => w (Fin.last 5) - w (Fin.last 5)) l) = 0 := by
          funext w; cases l <;> simp [ampTaylorCoeff]
        rw [hz]; exact d4c_ideal_zero hU₆aO _
      have hsl_an1 : AnalyticOnNhd ℂ (fun p : ℂ × (Fin 6 → ℂ) => slope₁ (p.1, Fin.init p.2)) (ball 0 rε_a ×ˢ U₆a) :=
        fun p hp => d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun k => d4c_an_comp_of analyticAt_snd (d4c_an_proj k.castSucc p.2))) (hSlope_an1 (p.1, Fin.init p.2) ⟨hp.1, hp.2.1⟩)
      have hsl_an2 : AnalyticOnNhd ℂ (fun p : ℂ × (Fin 6 → ℂ) => slope₂ (p.1, Fin.init p.2)) (ball 0 rε_a ×ˢ U₆a) :=
        fun p hp => d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun k => d4c_an_comp_of analyticAt_snd (d4c_an_proj k.castSucc p.2))) (hSlope_an2 (p.1, Fin.init p.2) ⟨hp.1, hp.2.1⟩)
      have hsh_an1 : AnalyticOnNhd ℂ (fun p : ℂ × (Fin 6 → ℂ) => shift₁ (p.1, Fin.init p.2)) (ball 0 rε_a ×ˢ U₆a) :=
        fun p hp => d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun k => d4c_an_comp_of analyticAt_snd (d4c_an_proj k.castSucc p.2))) (hShift_an1 (p.1, Fin.init p.2) ⟨hp.1, hp.2.1⟩)
      have hsh_an2 : AnalyticOnNhd ℂ (fun p : ℂ × (Fin 6 → ℂ) => shift₂ (p.1, Fin.init p.2)) (ball 0 rε_a ×ˢ U₆a) :=
        fun p hp => d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun k => d4c_an_comp_of analyticAt_snd (d4c_an_proj k.castSucc p.2))) (hShift_an2 (p.1, Fin.init p.2) ⟨hp.1, hp.2.1⟩)
      have ht_an : AnalyticOnNhd ℂ (fun p : ℂ × (Fin 6 → ℂ) => p.2 (Fin.last 5)) (ball 0 rε_a ×ˢ U₆a) :=
        fun p _ => d4c_an_comp_of analyticAt_snd (d4c_an_proj (Fin.last 5) p.2)
      have halg6 := (hEng.1 6 S₆a U₆a rε_a N d hU₆aO hrε_a).1
      have hmul_t := (halg6 _ _ _ _ hsl_an1 hsl_an2 ht_an ht_an hpull_sl hzero_t).2.2
      have hsub_t := (halg6 _ _ _ _
        (fun p hp => d4c_an_mul (hsl_an1 p hp) (ht_an p hp))
        (fun p hp => d4c_an_mul (hsl_an2 p hp) (ht_an p hp))
        hsh_an1 hsh_an2 hmul_t hpull_sh).2.1
      intro l hl
      refine (hId 6 S₆a U₆a hU₆aO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hsub_t l hl) fun w hw =>
        d4c_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_a)) fun ε hε => by
          have h5 := hAff_eq5 ε hε w hw
          dsimp only; rw [h5.1, h5.2]) l
    · have hpull : D4cJetEq S₆a U₆a N d
          (fun p => Y₁ p.1 (.contact i j r) (Fin.init p.2)) (fun p => Y₂ p.1 (.contact i j r) (Fin.init p.2)) := fun l hl =>
        hEng.2.2.1.1 6 5 S₆a k5NormalIdx U₆a (ball z₀ r_za) Fin.init _ _ hU₆aO isOpen_ball hinit_an
          (fun _ hw => hw.1) (fun w _ hw0 s hs => by fin_cases s <;> simp [k5NormalIdx] at hs <;> [exact hw0 0 (by decide); exact hw0 1 (by decide); exact hw0 3 (by decide)])
          (hCont_jet r l hl)
      intro l hl
      refine (hId 6 S₆a U₆a hU₆aO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hpull l hl) fun w hw =>
        d4c_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_a)) fun ε hε => by
          have hc := hAff_eqc r ε hε w hw
          dsimp only; rw [hc.1, hc.2]) l
  intro q l hl
  let w₀ : Fin 6 → ℂ := d4cAffineEquiv.symm (z₀, (0 : ℂ))
  have hw₀_mem : w₀ ∈ U₆a := ⟨by change Fin.init (Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ)) ∈ ball z₀ r_za; rw [Fin.init_snoc]; exact Metric.mem_ball_self hr_za,
    by change Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ) (Fin.last 5) ∈ ball (0 : ℂ) r_ta; rw [Fin.snoc_last]; exact Metric.mem_ball_self hr_ta⟩
  have hw₀_zero : ∀ s ∈ S₆a, w₀ s = 0 := fun s hs => by
    fin_cases s <;> simp [S₆a] at hs
    · change Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ) (0 : Fin 5).castSucc = 0
      exact (Fin.snoc_castSucc (α := fun _ => ℂ) (0 : ℂ) z₀ (0 : Fin 5)).trans hz₀.1.1.1
    · change Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ) (1 : Fin 5).castSucc = 0
      exact (Fin.snoc_castSucc (α := fun _ => ℂ) (0 : ℂ) z₀ (1 : Fin 5)).trans hz₀.1.1.2.1
    · change Fin.snoc (α := fun _ => ℂ) z₀ (0 : ℂ) (3 : Fin 5).castSucc = 0
      exact (Fin.snoc_castSucc (α := fun _ => ℂ) (0 : ℂ) z₀ (3 : Fin 5)).trans hz₀.1.1.2.2
  have h1_an : AnalyticOnNhd ℂ (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε => Y₁ ε (.affine i j q) (d4cAffineEquiv w)) l) U₆a :=
    d4c_anOn_ampTaylorCoeff hU₆aO hrε_a (hAff_an6 q).1 l
  have h2_an : AnalyticOnNhd ℂ (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε => Y₂ ε (.affine i j q) (d4cAffineEquiv w)) l) U₆a :=
    d4c_anOn_ampTaylorCoeff hU₆aO hrε_a (hAff_an6 q).2 l
  have hrew1 : ∀ u : P9Pt × ℂ, jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.affine i j q) u)) l =
      ampTaylorCoeff (fun ε => Y₁ ε (.affine i j q) (d4cAffineEquiv (d4cAffineEquiv.symm u))) l := fun u => by
    rw [hTrunc N _ l]; simp only [hl, ↓reduceIte, LinearIsometryEquiv.apply_symm_apply]
  have hrew2 : ∀ u : P9Pt × ℂ, jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.affine i j q) u)) l =
      ampTaylorCoeff (fun ε => Y₂ ε (.affine i j q) (d4cAffineEquiv (d4cAffineEquiv.symm u))) l := fun u => by
    rw [hTrunc N _ l]; simp only [hl, ↓reduceIte, LinearIsometryEquiv.apply_symm_apply]
  have hAnP1 : AnalyticAt ℂ (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.affine i j q) u)) l) (z₀, 0) :=
    (d4c_an_comp_of (d4cAffineEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (z₀, 0)) (h1_an w₀ hw₀_mem)).congr
      (Eventually.of_forall fun u => (hrew1 u).symm)
  have hAnP2 : AnalyticAt ℂ (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.affine i j q) u)) l) (z₀, 0) :=
    (d4c_an_comp_of (d4cAffineEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (z₀, 0)) (h2_an w₀ hw₀_mem)).congr
      (Eventually.of_forall fun u => (hrew2 u).symm)
  refine ⟨hAnP1, hAnP2, fun m hm => ?_⟩
  have hdiff0 : iteratedFDeriv ℂ m (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
      Y₁ ε (.affine i j q) (d4cAffineEquiv w) - Y₂ ε (.affine i j q) (d4cAffineEquiv w)) l) w₀ = 0 :=
    hCalc.2.2.2.2.2.2 6 S₆a U₆a hU₆aO d _ (hAff_j6 q l hl) w₀ hw₀_mem hw₀_zero m hm
  have hsub_ev : (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
      Y₁ ε (.affine i j q) (d4cAffineEquiv w) - Y₂ ε (.affine i j q) (d4cAffineEquiv w)) l) =ᶠ[𝓝 w₀]
      ((fun w => ampTaylorCoeff (fun ε => Y₁ ε (.affine i j q) (d4cAffineEquiv w)) l) -
       (fun w => ampTaylorCoeff (fun ε => Y₂ ε (.affine i j q) (d4cAffineEquiv w)) l)) :=
    Filter.Eventually.mono (hU₆aO.mem_nhds hw₀_mem) fun w hw =>
      d4c_ampTaylorCoeff_sub_lin (d4c_an_slice_fst ((hAff_an6 q).1 (0, w) ⟨Metric.mem_ball_self hrε_a, hw⟩))
        (d4c_an_slice_fst ((hAff_an6 q).2 (0, w) ⟨Metric.mem_ball_self hrε_a, hw⟩)) l
  rw [(Filter.EventuallyEq.iteratedFDeriv ℂ hsub_ev m).eq_of_nhds] at hdiff0
  rw [iteratedFDeriv_sub_apply ((h1_an w₀ hw₀_mem).contDiffAt.of_le le_top) ((h2_an w₀ hw₀_mem).contDiffAt.of_le le_top)] at hdiff0
  have hEq_w : iteratedFDeriv ℂ m (fun w => ampTaylorCoeff (fun ε => Y₁ ε (.affine i j q) (d4cAffineEquiv w)) l) w₀ =
      iteratedFDeriv ℂ m (fun w => ampTaylorCoeff (fun ε => Y₂ ε (.affine i j q) (d4cAffineEquiv w)) l) w₀ :=
    sub_eq_zero.mp hdiff0
  let hAinv : (P9Pt × ℂ) →L[ℂ] (Fin 6 → ℂ) := d4cAffineEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hfun1 : (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.affine i j q) u)) l) =
      (fun w => ampTaylorCoeff (fun ε => Y₁ ε (.affine i j q) (d4cAffineEquiv w)) l) ∘ hAinv :=
    funext hrew1
  have hfun2 : (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.affine i j q) u)) l) =
      (fun w => ampTaylorCoeff (fun ε => Y₂ ε (.affine i j q) (d4cAffineEquiv w)) l) ∘ hAinv :=
    funext hrew2
  rw [hfun1, hfun2,
    d4c_iteratedFDeriv_comp_clm hAinv (by change AnalyticAt ℂ _ w₀; exact h1_an w₀ hw₀_mem) m,
    d4c_iteratedFDeriv_comp_clm hAinv (by change AnalyticAt ℂ _ w₀; exact h2_an w₀ hw₀_mem) m]
  change (iteratedFDeriv ℂ m _ w₀).compContinuousLinearMap _ = (iteratedFDeriv ℂ m _ w₀).compContinuousLinearMap _
  rw [hEq_w]

private theorem d4c_step5_affine_local
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus) (hTrunc : T_6_jet_coeff_trunc_formula) (hBasic : T_5_jet_coeff_basic)
    {N d : ℕ} (P : GenerationPresentation) (_Λ : ℂ) (D₁ D₂ : GenerationDomains)
    (L₁ L₂ : FiniteSourceMetricLift) (_A₁ _A₂ : FinitePhysicalRayFlow)
    (norm₁ norm₂ : ℂ → RayTuple K5Chart) (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hDom₁ : HasCommonSkyBuffer D₁) (hDom₂ : HasCommonSkyBuffer D₂)
    (hCen₁ : IsActualCentralStorage D₁ (Y₁ 0) (norm₁ 0))
    (hCen₂ : IsActualCentralStorage D₂ (Y₂ 0) (norm₂ 0))
    (hAn₁ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₁ (fun _ => Y₁) s)
    (hAn₂ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₂ (fun _ => Y₂) s)
    (hEv₁ : ∀ᶠ ε in 𝓝 (0 : ℂ), IsStoredRayGeometry D₁ (Y₁ ε) (norm₁ ε) ∧ IsLaunchFreshStoredOptics P D₁ (Y₁ ε) (norm₁ ε) (L₁.metric ε))
    (hEv₂ : ∀ᶠ ε in 𝓝 (0 : ℂ), IsStoredRayGeometry D₂ (Y₂ ε) (norm₂ ε) ∧ IsLaunchFreshStoredOptics P D₂ (Y₂ ε) (norm₂ ε) (L₂.metric ε))
    (i j : K5Chart) (z₀ : P9Pt) (hz₀ : CompactModelSkyOverlap i j z₀)
    {rε_c δ_c R_c : ℝ} (hrε_c : 0 < rε_c) (hδ_c : 0 < δ_c) (h1R_c : 1 < R_c)
    (hCauchy0 : ∀ k, ∀ z ∈ k5Tube δ_c R_c, Y₁ 0 (.cauchy k 0) z = Y₂ 0 (.cauchy k 0) z)
    (hCauchy : ∀ k,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.cauchy k 0) u.2) (ball 0 rε_c ×ˢ k5Tube δ_c R_c) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.cauchy k 0) u.2) (ball 0 rε_c ×ˢ k5Tube δ_c R_c) ∧
      D4cJetEq k5NormalIdx (k5Tube δ_c R_c) N (d + N)
        (fun u => Y₁ u.1 (.cauchy k 0) u.2) (fun u => Y₂ u.1 (.cauchy k 0) u.2))
    {U_c : Set P9Pt} (hU_cO : IsOpen U_c) (hz₀_c : z₀ ∈ U_c)
    (hContJet : ∀ q : Fin 5, ContactNormalJetEq N (d + N) U_c
      (fun z => jetTrunc N (fun ε => Y₁ ε (.contact i j q) z))
      (fun z => jetTrunc N (fun ε => Y₂ ε (.contact i j q) z)))
    (hCont0 : ∀ q : Fin 5, ∀ᶠ z in 𝓝 z₀, Y₁ 0 (.contact i j q) z = Y₂ 0 (.contact i j q) z)
    {U_m : Set P9Pt} (hU_mO : IsOpen U_m) (hz₀_m : z₀ ∈ U_m)
    (hMultJet : ContactNormalJetEq N d U_m
      (fun z => jetTrunc N (fun ε => Y₁ ε (.multiplier i j false) z))
      (fun z => jetTrunc N (fun ε => Y₂ ε (.multiplier i j false) z)))
    (hMult0 : ∀ᶠ z in 𝓝 z₀, Y₁ 0 (.multiplier i j false) z = Y₂ 0 (.multiplier i j false) z)
    {U_o : Set P9Pt} (hU_oO : IsOpen U_o) (hz₀_o : z₀ ∈ U_o)
    (hOptJet : ContactNormalJetEq N d U_o
      (fun z => jetTrunc N (fun ε => Y₁ ε (.optical i j false 0 1) z))
      (fun z => jetTrunc N (fun ε => Y₂ ε (.optical i j false 0 1) z)))
    (hOv1 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), u.2 ∈ (norm₁ u.1).2.1 i j)
    (hOv2 : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), u.2 ∈ (norm₂ u.1).2.1 i j) :
    ∀ (q : Fin 6) (l : ℕ), l ≤ N →
      AnalyticAt ℂ (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.affine i j q) u)) l) (z₀, 0) ∧
      AnalyticAt ℂ (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.affine i j q) u)) l) (z₀, 0) ∧
      ∀ m ≤ d,
        iteratedFDeriv ℂ m (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.affine i j q) u)) l) (z₀, 0) =
          iteratedFDeriv ℂ m (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.affine i j q) u)) l) (z₀, 0) := by
  have hz₀_t : z₀ ∈ k5Tube δ_c R_c := ⟨by rw [hz₀.1.1.1, norm_zero]; exact hδ_c, by rw [hz₀.1.1.2.1, norm_zero]; exact hδ_c,
    by rw [hz₀.1.1.2.2, norm_zero]; exact hδ_c, lt_of_le_of_lt hz₀.1.2.1 h1R_c, lt_of_le_of_lt hz₀.1.2.2 h1R_c⟩
  have htz₀_t : k5Transition i j z₀ ∈ k5Tube δ_c R_c := ⟨by rw [hz₀.2.2.1.1, norm_zero]; exact hδ_c, by rw [hz₀.2.2.1.2.1, norm_zero]; exact hδ_c,
    by rw [hz₀.2.2.1.2.2, norm_zero]; exact hδ_c, lt_of_le_of_lt hz₀.2.2.2.1 h1R_c, lt_of_le_of_lt hz₀.2.2.2.2 h1R_c⟩
  have hAff_an0 : ∀ q : Fin 6,
      AnalyticAt ℂ (fun u : ℂ × (P9Pt × ℂ) => Y₁ u.1 (.affine i j q) u.2) (0, (z₀, 0)) ∧
      AnalyticAt ℂ (fun u : ℂ × (P9Pt × ℂ) => Y₂ u.1 (.affine i j q) u.2) (0, (z₀, 0)) := fun q =>
    ⟨d4c_an_affine hAn₁ i j q (d4c_core_sub_parent hDom₁ (.affine i j q)
        ((hEv₁.self_of_nhds).1.2.2.2.2.2.2.1 i j z₀ (hCen₁.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀)).1 0 (Metric.mem_ball_self hDom₁.2.2.1) q)),
     d4c_an_affine hAn₂ i j q (d4c_core_sub_parent hDom₂ (.affine i j q)
        ((hEv₂.self_of_nhds).1.2.2.2.2.2.2.1 i j z₀ (hCen₂.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)).1 0 (Metric.mem_ball_self hDom₂.2.2.1) q))⟩
  have hφ_an0 : ∀ r : Fin 5, AnalyticAt ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.contact i j r) u.2) (0, z₀) ∧
      AnalyticAt ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.contact i j r) u.2) (0, z₀) := fun r =>
    ⟨d4c_an_contact hAn₁ i j r (d4c_core_sub_parent hDom₁ (.contact i j r)
        ((hEv₁.self_of_nhds).1.2.1 i j r (hCen₁.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀)).1).1),
     d4c_an_contact hAn₂ i j r (d4c_core_sub_parent hDom₂ (.contact i j r)
        ((hEv₂.self_of_nhds).1.2.1 i j r (hCen₂.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)).1).1)⟩
  have hMult_an0 : AnalyticAt ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.multiplier i j false) u.2) (0, z₀) ∧
      AnalyticAt ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.multiplier i j false) u.2) (0, z₀) :=
    ⟨d4c_an_multiplier hAn₁ i j false (d4c_core_sub_parent hDom₁ (.multiplier i j false)
        ((hEv₁.self_of_nhds).1.2.2.2.1 i j false (hCen₁.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀)).1)),
     d4c_an_multiplier hAn₂ i j false (d4c_core_sub_parent hDom₂ (.multiplier i j false)
        ((hEv₂.self_of_nhds).1.2.2.2.1 i j false (hCen₂.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)).1))⟩
  have hOpt_an0 : AnalyticAt ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.optical i j false 0 1) u.2) (0, z₀) ∧
      AnalyticAt ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.optical i j false 0 1) u.2) (0, z₀) :=
    ⟨d4c_an_optical hAn₁ i j false 0 1 (d4c_core_sub_parent hDom₁ (.optical i j false 0 1)
        ((hEv₁.self_of_nhds).1.2.2.2.2.1 i j false 0 1 (hCen₁.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀)).1)),
     d4c_an_optical hAn₂ i j false 0 1 (d4c_core_sub_parent hDom₂ (.optical i j false 0 1)
        ((hEv₂.self_of_nhds).1.2.2.2.2.1 i j false 0 1 (hCen₂.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)).1))⟩
  have hφ10 : storedPoint (Y₁ 0) i j z₀ = k5Transition i j z₀ :=
    ((hEv₁.self_of_nhds).1.2.2.2.2.2.2.2.2.2 i j z₀ (hCen₁.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀)).1).1.symm.trans
      (hCen₁.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀)).2
  have hφ20 : storedPoint (Y₂ 0) i j z₀ = k5Transition i j z₀ :=
    ((hEv₂.self_of_nhds).1.2.2.2.2.2.2.2.2.2 i j z₀ (hCen₂.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)).1).1.symm.trans
      (hCen₂.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)).2
  have hsnd_c : ContinuousAt (Prod.snd : ℂ × P9Pt → P9Pt) ((0 : ℂ), z₀) := continuous_snd.continuousAt
  have hfst_c : ContinuousAt (Prod.fst : ℂ × P9Pt → ℂ) ((0 : ℂ), z₀) := continuous_fst.continuousAt
  have hBox_ev : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      (∀ r : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.contact i j r) v.2) u ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.contact i j r) v.2) u) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.multiplier i j false) v.2) u ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.multiplier i j false) v.2) u ∧
      u.2 ∈ U_c ∧ u.2 ∈ U_m ∧ u.2 ∈ k5Tube δ_c R_c ∧
      storedPoint (Y₁ u.1) i j u.2 ∈ k5Tube δ_c R_c ∧
      storedPoint (Y₂ u.1) i j u.2 ∈ k5Tube δ_c R_c ∧
      u.2 ∈ (norm₁ u.1).2.1 i j ∧ u.2 ∈ (norm₂ u.1).2.1 i j ∧
      storedPoint (Y₁ 0) i j u.2 = storedPoint (Y₂ 0) i j u.2 ∧
      Y₁ 0 (.multiplier i j false) u.2 = Y₂ 0 (.multiplier i j false) u.2 ∧
      (u.2 ∈ k5Sky → ModelSkyOverlap D₁ i j u.2) ∧
      (IsStoredRayGeometry D₁ (Y₁ u.1) (norm₁ u.1) ∧ IsLaunchFreshStoredOptics P D₁ (Y₁ u.1) (norm₁ u.1) (L₁.metric u.1)) ∧
      (IsStoredRayGeometry D₂ (Y₂ u.1) (norm₂ u.1) ∧ IsLaunchFreshStoredOptics P D₂ (Y₂ u.1) (norm₂ u.1) (L₂.metric u.1)) := by
    have h1 := Filter.eventually_all.mpr fun r => (hφ_an0 r).1.eventually_analyticAt.and (hφ_an0 r).2.eventually_analyticAt
    have h2 := hMult_an0.1.eventually_analyticAt.and hMult_an0.2.eventually_analyticAt
    have h3 := hsnd_c.preimage_mem_nhds (hU_cO.mem_nhds hz₀_c)
    have h4 := hsnd_c.preimage_mem_nhds (hU_mO.mem_nhds hz₀_m)
    have h5 := hsnd_c.preimage_mem_nhds ((d4c_isOpen_k5Tube δ_c R_c).mem_nhds hz₀_t)
    have h6 := (d4c_an_pi fun r => (hφ_an0 r).1).continuousAt.preimage_mem_nhds ((d4c_isOpen_k5Tube δ_c R_c).mem_nhds (by change storedPoint (Y₁ 0) i j z₀ ∈ k5Tube δ_c R_c; rw [hφ10]; exact htz₀_t))
    have h7 := (d4c_an_pi fun r => (hφ_an0 r).2).continuousAt.preimage_mem_nhds ((d4c_isOpen_k5Tube δ_c R_c).mem_nhds (by change storedPoint (Y₂ 0) i j z₀ ∈ k5Tube δ_c R_c; rw [hφ20]; exact htz₀_t))
    have h8 := hsnd_c.eventually ((Filter.eventually_all.mpr hCont0).mono fun z hz => funext hz)
    have h9 := hsnd_c.eventually hMult0
    have h10 := hsnd_c.eventually (d4c_eventually_modelSkyOverlap hDom₁.2.1 hz₀)
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, hOv1, hOv2, h8, h9, h10,
      hfst_c.eventually hEv₁, hfst_c.eventually hEv₂] with
      u a b c d e f g o1 o2 h8' h9' h10' e1 e2
    exact ⟨a, b.1, b.2, c, d, e, f, g, o1, o2, h8', h9', h10', e1, e2⟩
  have hOpt_ev : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.optical i j false 0 1) v.2) u ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.optical i j false 0 1) v.2) u ∧
      u.2 ∈ U_o := by
    filter_upwards [hOpt_an0.1.eventually_analyticAt, hOpt_an0.2.eventually_analyticAt, hsnd_c.preimage_mem_nhds (hU_oO.mem_nhds hz₀_o)] with u a1 a2 ho
    exact ⟨a1, a2, ho⟩
  obtain ⟨r_z0, hr_z0, hBz⟩ := Metric.eventually_nhds_iff_ball.mp hBox_ev
  obtain ⟨r_o0, hr_o0, hBo⟩ := Metric.eventually_nhds_iff_ball.mp hOpt_ev
  obtain ⟨r_a0, hr_a0, hBa⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.eventually_all.mpr fun q : Fin 6 => (hAff_an0 q).1.eventually_analyticAt.and (hAff_an0 q).2.eventually_analyticAt)
  let rε_a : ℝ := min (min r_z0 r_o0) (min r_a0 rε_c)
  let r_za : ℝ := min (min r_z0 r_o0) r_a0
  let r_ta : ℝ := min r_a0 (min D₁.affineRadius D₂.affineRadius)
  have hrε_a : 0 < rε_a := lt_min (lt_min hr_z0 hr_o0) (lt_min hr_a0 hrε_c)
  have hr_za : 0 < r_za := lt_min (lt_min hr_z0 hr_o0) hr_a0
  have hr_ta : 0 < r_ta := lt_min hr_a0 (lt_min hDom₁.2.2.1 hDom₂.2.2.1)
  have hBz_on : ∀ u ∈ ball (0 : ℂ) rε_a ×ˢ ball z₀ r_za,
      (∀ r : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.contact i j r) v.2) u ∧
        AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.contact i j r) v.2) u) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.multiplier i j false) v.2) u ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.multiplier i j false) v.2) u ∧
      u.2 ∈ U_c ∧ u.2 ∈ U_m ∧ u.2 ∈ k5Tube δ_c R_c ∧
      storedPoint (Y₁ u.1) i j u.2 ∈ k5Tube δ_c R_c ∧
      storedPoint (Y₂ u.1) i j u.2 ∈ k5Tube δ_c R_c ∧
      u.2 ∈ (norm₁ u.1).2.1 i j ∧ u.2 ∈ (norm₂ u.1).2.1 i j ∧
      storedPoint (Y₁ 0) i j u.2 = storedPoint (Y₂ 0) i j u.2 ∧
      Y₁ 0 (.multiplier i j false) u.2 = Y₂ 0 (.multiplier i j false) u.2 ∧
      (u.2 ∈ k5Sky → ModelSkyOverlap D₁ i j u.2) ∧
      (IsStoredRayGeometry D₁ (Y₁ u.1) (norm₁ u.1) ∧ IsLaunchFreshStoredOptics P D₁ (Y₁ u.1) (norm₁ u.1) (L₁.metric u.1)) ∧
      (IsStoredRayGeometry D₂ (Y₂ u.1) (norm₂ u.1) ∧ IsLaunchFreshStoredOptics P D₂ (Y₂ u.1) (norm₂ u.1) (L₂.metric u.1)) := fun u hu =>
    hBz u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (le_trans (min_le_left _ _) (min_le_left _ _)), lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (le_trans (min_le_left _ _) (min_le_left _ _))⟩)
  have hBo_on : ∀ u ∈ ball (0 : ℂ) rε_a ×ˢ ball z₀ r_za,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.optical i j false 0 1) v.2) u ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.optical i j false 0 1) v.2) u ∧
      u.2 ∈ U_o := fun u hu =>
    hBo u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (le_trans (min_le_left _ _) (min_le_right _ _)), lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (le_trans (min_le_left _ _) (min_le_right _ _))⟩)
  have hCont_j : ∀ r : Fin 5, D4cJetEq k5NormalIdx (ball z₀ r_za) N (d + N)
      (fun u => Y₁ u.1 (.contact i j r) u.2) (fun u => Y₂ u.1 (.contact i j r) u.2) := fun r l hl => by
    have hsub : ball z₀ r_za ⊆ U_c := fun z hz => (hBz_on (0, z) ⟨Metric.mem_ball_self hrε_a, hz⟩).2.2.2.1
    refine (hId 5 k5NormalIdx (ball z₀ r_za) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (d4c_ideal_restrict hId hU_cO isOpen_ball hsub (hContJet r l hl)) fun z hz => ?_
    have ha1 := d4c_an_comp_of (analyticAt_id.prod (analyticAt_const (v := z))) (((hBz_on (0, z) ⟨Metric.mem_ball_self hrε_a, hz⟩).1 r).1)
    have ha2 := d4c_an_comp_of (analyticAt_id.prod (analyticAt_const (v := z))) (((hBz_on (0, z) ⟨Metric.mem_ball_self hrε_a, hz⟩).1 r).2)
    rw [d4c_jetCoeff_sub hBasic N _ _ l, hTrunc N _ l, hTrunc N _ l]; simp only [hl, ↓reduceIte]; exact (d4c_ampTaylorCoeff_sub_lin ha1 ha2 l).symm
  have hMult_j : D4cJetEq k5NormalIdx (ball z₀ r_za) N d
      (fun u => Y₁ u.1 (.multiplier i j false) u.2) (fun u => Y₂ u.1 (.multiplier i j false) u.2) := fun l hl => by
    have hsub : ball z₀ r_za ⊆ U_m := fun z hz => (hBz_on (0, z) ⟨Metric.mem_ball_self hrε_a, hz⟩).2.2.2.2.1
    refine (hId 5 k5NormalIdx (ball z₀ r_za) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (d4c_ideal_restrict hId hU_mO isOpen_ball hsub (hMultJet l hl)) fun z hz => ?_
    have ha1 := d4c_an_comp_of (analyticAt_id.prod (analyticAt_const (v := z))) ((hBz_on (0, z) ⟨Metric.mem_ball_self hrε_a, hz⟩).2.1)
    have ha2 := d4c_an_comp_of (analyticAt_id.prod (analyticAt_const (v := z))) ((hBz_on (0, z) ⟨Metric.mem_ball_self hrε_a, hz⟩).2.2.1)
    rw [d4c_jetCoeff_sub hBasic N _ _ l, hTrunc N _ l, hTrunc N _ l]; simp only [hl, ↓reduceIte]; exact (d4c_ampTaylorCoeff_sub_lin ha1 ha2 l).symm
  have hOpt01_j : D4cJetEq k5NormalIdx (ball z₀ r_za) N d
      (fun u => Y₁ u.1 (.optical i j false 0 1) u.2) (fun u => Y₂ u.1 (.optical i j false 0 1) u.2) := fun l hl => by
    have hsub : ball z₀ r_za ⊆ U_o := fun z hz => (hBo_on (0, z) ⟨Metric.mem_ball_self hrε_a, hz⟩).2.2
    refine (hId 5 k5NormalIdx (ball z₀ r_za) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (d4c_ideal_restrict hId hU_oO isOpen_ball hsub (hOptJet l hl)) fun z hz => ?_
    have ha1 := d4c_an_comp_of (analyticAt_id.prod (analyticAt_const (v := z))) ((hBo_on (0, z) ⟨Metric.mem_ball_self hrε_a, hz⟩).1)
    have ha2 := d4c_an_comp_of (analyticAt_id.prod (analyticAt_const (v := z))) ((hBo_on (0, z) ⟨Metric.mem_ball_self hrε_a, hz⟩).2.1)
    rw [d4c_jetCoeff_sub hBasic N _ _ l, hTrunc N _ l, hTrunc N _ l]; simp only [hl, ↓reduceIte]; exact (d4c_ampTaylorCoeff_sub_lin ha1 ha2 l).symm
  have hCj_comp := hEng.2.2.1.2 5 5 k5NormalIdx k5NormalIdx (ball z₀ r_za) (k5Tube δ_c R_c) rε_a N (d + N)
    (fun u => storedPoint (Y₁ u.1) i j u.2) (fun u => storedPoint (Y₂ u.1) i j u.2)
    (fun u => Y₁ u.1 (.cauchy j 0) u.2) (fun u => Y₂ u.1 (.cauchy j 0) u.2)
    isOpen_ball (d4c_isOpen_k5Tube δ_c R_c) hrε_a (Nat.le_add_left N _)
    (fun r u hu => ((hBz_on u hu).1 r).1) (fun r u hu => ((hBz_on u hu).1 r).2)
    (fun u hu => ⟨(hBz_on u hu).2.2.2.2.2.2.1, (hBz_on u hu).2.2.2.2.2.2.2.1⟩)
    (fun z hz => (hBz_on (0, z) ⟨Metric.mem_ball_self hrε_a, hz⟩).2.2.2.2.2.2.2.2.2.2.1)
    (fun z hz hz0 s hs => by
      have hsky : z ∈ k5Sky := ⟨hz0 0 (by decide), hz0 1 (by decide), hz0 3 (by decide)⟩
      have hmo := (hBz_on (0, z) ⟨Metric.mem_ball_self hrε_a, hz⟩).2.2.2.2.2.2.2.2.2.2.2.2.1 hsky
      have hO := hCen₁.2.2.2.2.2.2 i j z hmo
      have hφeq : storedPoint (Y₁ 0) i j z = k5Transition i j z :=
        ((hEv₁.self_of_nhds).1.2.2.2.2.2.2.2.2.2 i j z hO.1).1.symm.trans hO.2
      rw [hφeq]; fin_cases s <;> simp [k5NormalIdx] at hs
      · exact hmo.2.2.1.1
      · exact hmo.2.2.1.2.1
      · exact hmo.2.2.1.2.2)
    hCont_j
    ((hCauchy j).1.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _))) Subset.rfl))
    ((hCauchy j).2.1.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _))) Subset.rfl))
    (hCauchy j).2.2
  rw [Nat.add_sub_cancel] at hCj_comp
  have hCj_an : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.cauchy j 0) (storedPoint (Y₁ u.1) i j u.2)) (ball 0 rε_a ×ˢ ball z₀ r_za) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.cauchy j 0) (storedPoint (Y₂ u.1) i j u.2)) (ball 0 rε_a ×ˢ ball z₀ r_za) :=
    ⟨fun u hu => d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun r => ((hBz_on u hu).1 r).1))
        ((hCauchy j).1 (u.1, storedPoint (Y₁ u.1) i j u.2) ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hu.1, (hBz_on u hu).2.2.2.2.2.2.1⟩),
     fun u hu => d4c_an_comp_of (analyticAt_fst.prod (d4c_an_pi fun r => ((hBz_on u hu).1 r).2))
        ((hCauchy j).2.1 (u.1, storedPoint (Y₂ u.1) i j u.2) ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hu.1, (hBz_on u hu).2.2.2.2.2.2.2.1⟩)⟩
  have hCi_an : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.cauchy i 0) u.2) (ball 0 rε_a ×ˢ ball z₀ r_za) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.cauchy i 0) u.2) (ball 0 rε_a ×ˢ ball z₀ r_za) :=
    ⟨fun u hu => (hCauchy i).1 u ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hu.1, (hBz_on u hu).2.2.2.2.2.1⟩,
     fun u hu => (hCauchy i).2.1 u ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hu.1, (hBz_on u hu).2.2.2.2.2.1⟩⟩
  have hCi_j : D4cJetEq k5NormalIdx (ball z₀ r_za) N d
      (fun u => Y₁ u.1 (.cauchy i 0) u.2) (fun u => Y₂ u.1 (.cauchy i 0) u.2) :=
    d4c_jet_mono hCalc isOpen_ball (d₁ := d) (Nat.le_add_right d N)
      (d4c_jet_restrict hId (d4c_isOpen_k5Tube δ_c R_c) isOpen_ball (fun z hz => (hBz_on (0, z) ⟨Metric.mem_ball_self hrε_a, hz⟩).2.2.2.2.2.1) (hCauchy i).2.2)
  have hCiCj_ne0 : ∀ u ∈ ball (0 : ℂ) rε_a ×ˢ ball z₀ r_za,
      Y₁ u.1 (.cauchy i 0) u.2 * Y₁ u.1 (.cauchy j 0) (storedPoint (Y₁ u.1) i j u.2) ≠ 0 ∧
      Y₂ u.1 (.cauchy i 0) u.2 * Y₂ u.1 (.cauchy j 0) (storedPoint (Y₂ u.1) i j u.2) ≠ 0 := fun u hu => by
    have hb := hBz_on u hu
    have hf1 := d4c_storedAffine_formula hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 i j u.2 hb.2.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₁.2.2.1)
    have hf2 := d4c_storedAffine_formula hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i j u.2 hb.2.2.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₂.2.2.1)
    exact ⟨mul_ne_zero hf1.2.2.1 hf1.2.2.2, mul_ne_zero hf2.2.2.1 hf2.2.2.2⟩
  have hMult_ne0 : ∀ u ∈ ball (0 : ℂ) rε_a ×ˢ ball z₀ r_za, Y₁ u.1 (.multiplier i j false) u.2 ≠ 0 ∧ Y₂ u.1 (.multiplier i j false) u.2 ≠ 0 := fun u hu => by
    have hb := hBz_on u hu
    have hm1 := (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.2.2.2.2 i j u.2 hb.2.2.2.2.2.2.2.2.1).2.2.1
    have hm2 := (hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2 i j u.2 hb.2.2.2.2.2.2.2.2.2.1).2.2.1
    exact ⟨fun h0 => by rw [h0, zero_mul] at hm1; exact zero_ne_one hm1, fun h0 => by rw [h0, zero_mul] at hm2; exact zero_ne_one hm2⟩
  have halg5 := (hEng.1 5 k5NormalIdx (ball z₀ r_za) rε_a N d isOpen_ball hrε_a).1
  have hMult_inv := (hEng.1 5 k5NormalIdx (ball z₀ r_za) rε_a N d isOpen_ball hrε_a).2.1 _ _
    (fun u hu => (hBz_on u hu).2.1) (fun u hu => (hBz_on u hu).2.2.1)
    (fun z hz => ⟨(hMult_ne0 (0, z) ⟨Metric.mem_ball_self hrε_a, hz⟩).1, (hBz_on (0, z) ⟨Metric.mem_ball_self hrε_a, hz⟩).2.2.2.2.2.2.2.2.2.2.2.1⟩) hMult_j
  have hCiCj_an1 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.cauchy i 0) u.2 * Y₁ u.1 (.cauchy j 0) (storedPoint (Y₁ u.1) i j u.2)) (ball 0 rε_a ×ˢ ball z₀ r_za) :=
    fun u hu => d4c_an_mul (hCi_an.1 u hu) (hCj_an.1 u hu)
  have hCiCj_an2 : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.cauchy i 0) u.2 * Y₂ u.1 (.cauchy j 0) (storedPoint (Y₂ u.1) i j u.2)) (ball 0 rε_a ×ˢ ball z₀ r_za) :=
    fun u hu => d4c_an_mul (hCi_an.2 u hu) (hCj_an.2 u hu)
  have hCiCj_j := (halg5 _ _ _ _ hCi_an.1 hCi_an.2 hCj_an.1 hCj_an.2 hCi_j hCj_comp).2.2
  have hCiCj_inv := (hEng.1 5 k5NormalIdx (ball z₀ r_za) rε_a N d isOpen_ball hrε_a).2.1 _ _ hCiCj_an1 hCiCj_an2
    (fun z hz => by
      have hb := hBz_on (0, z) ⟨Metric.mem_ball_self hrε_a, hz⟩
      refine ⟨(hCiCj_ne0 (0, z) ⟨Metric.mem_ball_self hrε_a, hz⟩).1, ?_⟩
      rw [hCauchy0 i z hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hCauchy0 j _ hb.2.2.2.2.2.2.2.1])
    hCiCj_j
  have hOptDiv_j := (halg5 _ _ _ _
    (fun u hu => (hBo_on u hu).1) (fun u hu => (hBo_on u hu).2.1)
    (fun u hu => d4c_an_inv (hCiCj_an1 u hu) (hCiCj_ne0 u hu).1)
    (fun u hu => d4c_an_inv (hCiCj_an2 u hu) (hCiCj_ne0 u hu).2)
    hOpt01_j hCiCj_inv).2.2
  have hShift_j := (halg5 _ _ _ _
    (fun u hu => d4c_an_inv (hBz_on u hu).2.1 (hMult_ne0 u hu).1)
    (fun u hu => d4c_an_inv (hBz_on u hu).2.2.1 (hMult_ne0 u hu).2)
    (fun u hu => d4c_an_mul (hBo_on u hu).1 (d4c_an_inv (hCiCj_an1 u hu) (hCiCj_ne0 u hu).1))
    (fun u hu => d4c_an_mul (hBo_on u hu).2.1 (d4c_an_inv (hCiCj_an2 u hu) (hCiCj_ne0 u hu).2))
    hMult_inv hOptDiv_j).2.2
  let U₆a : Set (Fin 6 → ℂ) := {w | Fin.init w ∈ ball z₀ r_za ∧ w (Fin.last 5) ∈ ball (0 : ℂ) r_ta}
  have hAff_an6 : ∀ q : Fin 6,
      AnalyticOnNhd ℂ (fun p : ℂ × (Fin 6 → ℂ) => Y₁ p.1 (.affine i j q) (d4cAffineEquiv p.2)) (ball 0 rε_a ×ˢ U₆a) ∧
      AnalyticOnNhd ℂ (fun p : ℂ × (Fin 6 → ℂ) => Y₂ p.1 (.affine i j q) (d4cAffineEquiv p.2)) (ball 0 rε_a ×ˢ U₆a) := fun q => by
    have hmem : ∀ p ∈ ball (0 : ℂ) rε_a ×ˢ U₆a, (p.1, d4cAffineEquiv p.2) ∈ ball ((0 : ℂ), (z₀, (0 : ℂ))) r_a0 := fun p hp => by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hp.1) (le_trans (min_le_right _ _) (min_le_left _ _)))
        (max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hp.2.1) (min_le_right _ _))
          (lt_of_lt_of_le (Metric.mem_ball.mp hp.2.2) (min_le_left _ _)))
    exact ⟨fun p hp => d4c_an_comp_of (analyticAt_fst.prod (d4c_an_comp_of analyticAt_snd (d4cAffineEquiv.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt p.2)))
        ((hBa _ (hmem p hp) q).1),
      fun p hp => d4c_an_comp_of (analyticAt_fst.prod (d4c_an_comp_of analyticAt_snd (d4cAffineEquiv.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt p.2)))
        ((hBa _ (hmem p hp) q).2)⟩
  exact d4c_step5b_affine_transfer hCalc hEng hId hTrunc Y₁ Y₂
    (fun u => (Y₁ u.1 (.multiplier i j false) u.2)⁻¹)
    (fun u => (Y₂ u.1 (.multiplier i j false) u.2)⁻¹)
    (fun u => (Y₁ u.1 (.multiplier i j false) u.2)⁻¹ * (Y₁ u.1 (.optical i j false 0 1) u.2 * (Y₁ u.1 (.cauchy i 0) u.2 * Y₁ u.1 (.cauchy j 0) (storedPoint (Y₁ u.1) i j u.2))⁻¹))
    (fun u => (Y₂ u.1 (.multiplier i j false) u.2)⁻¹ * (Y₂ u.1 (.optical i j false 0 1) u.2 * (Y₂ u.1 (.cauchy i 0) u.2 * Y₂ u.1 (.cauchy j 0) (storedPoint (Y₂ u.1) i j u.2))⁻¹))
    i j z₀ hz₀ hrε_a hr_za hr_ta hAff_an6
    (fun u hu => d4c_an_inv (hBz_on u hu).2.1 (hMult_ne0 u hu).1)
    (fun u hu => d4c_an_inv (hBz_on u hu).2.2.1 (hMult_ne0 u hu).2)
    hMult_inv
    (fun u hu => d4c_an_mul (d4c_an_inv (hBz_on u hu).2.1 (hMult_ne0 u hu).1) (d4c_an_mul (hBo_on u hu).1 (d4c_an_inv (hCiCj_an1 u hu) (hCiCj_ne0 u hu).1)))
    (fun u hu => d4c_an_mul (d4c_an_inv (hBz_on u hu).2.2.1 (hMult_ne0 u hu).2) (d4c_an_mul (hBo_on u hu).2.1 (d4c_an_inv (hCiCj_an2 u hu) (hCiCj_ne0 u hu).2)))
    hShift_j
    (fun r => d4c_jet_mono hCalc isOpen_ball (d₁ := d) (Nat.le_add_right d N) (hCont_j r))
    (fun ε hε w hw => by
      have hb := hBz_on (ε, Fin.init w) ⟨hε, hw.1⟩
      have hf1 := (d4c_storedAffine_formula hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 i j (Fin.init w) hb.2.2.2.2.2.2.2.2.1
        (w (Fin.last 5)) (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hw.2)).2.1
      have hf2 := (d4c_storedAffine_formula hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i j (Fin.init w) hb.2.2.2.2.2.2.2.2.2.1
        (w (Fin.last 5)) (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hw.2)).2.1
      refine ⟨?_, ?_⟩
      · change Y₁ ε (.affine i j (Fin.last 5)) (Fin.init w, w (Fin.last 5)) = _
        rw [hf1, div_eq_mul_inv]; dsimp only [storedOptical, Matrix.of_apply]; ring
      · change Y₂ ε (.affine i j (Fin.last 5)) (Fin.init w, w (Fin.last 5)) = _
        rw [hf2, div_eq_mul_inv]; dsimp only [storedOptical, Matrix.of_apply]; ring)
    (fun r ε hε w hw => by
      have hb := hBz_on (ε, Fin.init w) ⟨hε, hw.1⟩
      have hf1 := (d4c_storedAffine_formula hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 i j (Fin.init w) hb.2.2.2.2.2.2.2.2.1
        (w (Fin.last 5)) (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hw.2)).1 r
      have hf2 := (d4c_storedAffine_formula hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i j (Fin.init w) hb.2.2.2.2.2.2.2.2.2.1
        (w (Fin.last 5)) (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hw.2)).1 r
      exact ⟨hf1, hf2⟩)

/-! ## Section 7: Final Assembly (`S_5_9_normalizer_ray_optics_prefix_v1_v1`) -/

private theorem d4c_glue_overlap_cover
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hBasic : T_5_jet_coeff_basic)
    {N d : ℕ} {i j : K5Chart}
    {rε_p r_zp : (z : P9Pt) → CompactModelSkyOverlap i j z → ℝ}
    (hrε_p : ∀ z hz, 0 < rε_p z hz)
    (f₁ f₂ : ℂ → P9Pt → ℂ)
    (hp : ∀ p : {z // CompactModelSkyOverlap i j z},
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => f₁ u.1 u.2) (ball 0 (rε_p p.1 p.2) ×ˢ ball p.1 (r_zp p.1 p.2)) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => f₂ u.1 u.2) (ball 0 (rε_p p.1 p.2) ×ˢ ball p.1 (r_zp p.1 p.2)) ∧
      ContactNormalJetEq N d (ball p.1 (r_zp p.1 p.2))
        (fun z => jetTrunc N (fun ε => f₁ ε z)) (fun z => jetTrunc N (fun ε => f₂ ε z))) :
    ContactNormalJetEq N d (⋃ p : {z // CompactModelSkyOverlap i j z}, ball p.1 (r_zp p.1 p.2))
      (fun z => jetTrunc N (fun ε => f₁ ε z)) (fun z => jetTrunc N (fun ε => f₂ ε z)) := by
  let U_ij : Set P9Pt := ⋃ p : {z // CompactModelSkyOverlap i j z}, ball p.1 (r_zp p.1 p.2)
  have hU_ijO : IsOpen U_ij := isOpen_iUnion fun _ => isOpen_ball
  intro l hl
  have hAn_diff : AnalyticOnNhd ℂ (fun z : P9Pt => jetCoeff N (jetTrunc N (fun ε => f₁ ε z) - jetTrunc N (fun ε => f₂ ε z)) l) U_ij := by
    intro z hz
    obtain ⟨p, hzb⟩ := Set.mem_iUnion.mp hz
    have ha1 := d4c_anOn_ampTaylorCoeff isOpen_ball (hrε_p p.1 p.2) (hp p).1 l z hzb
    have ha2 := d4c_anOn_ampTaylorCoeff isOpen_ball (hrε_p p.1 p.2) (hp p).2.1 l z hzb
    exact (d4c_an_sub ha1 ha2).congr (Eventually.of_forall fun w => by
      dsimp only; rw [d4c_jetCoeff_sub hBasic N _ _ l, hTrunc N _ l, hTrunc N _ l]; simp only [hl, ↓reduceIte])
  refine d4c_locIdeal_of_open_cover hCalc hU_ijO hAn_diff fun z hz _ => ?_
  obtain ⟨p, hzb⟩ := Set.mem_iUnion.mp hz
  exact ⟨ball p.1 (r_zp p.1 p.2), isOpen_ball, hzb,
    Set.subset_iUnion (fun q : {z // CompactModelSkyOverlap i j z} => ball q.1 (r_zp q.1 q.2)) p, (hp p).2.2 l hl⟩

private theorem d4c_build_overlap_clause
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hBasic : T_5_jet_coeff_basic)
    (hAtMark : T_6_3_launch_label_at_mark_of_central_direction)
    (hOnGr : T_6_3_to6_launch_on_graph_finite)
    (hSkyUnif : T_6_3_to7_launch_finite_sky_labels_uniform)
    (hNatSide : T_6_3_tp4_native_family_side)
    (hFrameCore : T_6_3_tp_tangent_graph_native_frame_change_core)
    (hFundEq : T_6_3_tp_fundamental_eq_on_of_frame_change)
    (hConvPre : T_6_3_tp_convex_inter_is_preconnected)
    {N d : ℕ} (P : GenerationPresentation) (Λ : ℂ) (D₁ D₂ : GenerationDomains)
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
      CentralDirectionStorage (Y₁ ε) ∧
      CentralHitTimeStorage D₁ (Y₁ ε))
    (hEv₂ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
      IsLaunchChartNormalization P D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsPrescribedAuxiliaryMetric D₂ (Y₂ ε) (L₂.metric ε) ∧
      IsStoredRayGeometry D₂ (Y₂ ε) (norm₂ ε) ∧
      IsLaunchFreshStoredOptics P D₂ (Y₂ ε) (norm₂ ε) (L₂.metric ε) ∧
      IsActualCentralStorage D₂ (Y₂ ε) (norm₂ ε) ∧
      IsPushedForwardSkies D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsConjugateNormalizedOverlaps D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      CentralDirectionStorage (Y₂ ε) ∧
      CentralHitTimeStorage D₂ (Y₂ ε))
    (i j : K5Chart)
    {rε_s δ_s R_s : ℝ} (hrε_s : 0 < rε_s) (hδ_s : 0 < δ_s) (h1R_s : 1 < R_s)
    (hStart : ∀ k : K5Chart,
      (∀ z ∈ k5Tube δ_s R_s, launchRayStart P (Y₁ 0) k z = launchRayStart P (Y₂ 0) k z) ∧
      (∀ z ∈ k5Tube δ_s R_s, z ∈ k5Sky → launchRayStart P (Y₁ 0) k z = 0) ∧
      ∀ a : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₁ u.1) k u.2 a) (ball 0 rε_s ×ˢ k5Tube δ_s R_s) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₂ u.1) k u.2 a) (ball 0 rε_s ×ˢ k5Tube δ_s R_s))
    {rε_g rPt_g R'_g : ℝ} (hrε_g : 0 < rε_g) (hrPt_g : 0 < rPt_g) (h1R'_g : 1 < R'_g)
    (hGr_i : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => Y₁ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
        (ball 0 rε_g ×ˢ {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_g) ∧ ‖w 4‖ < R'_g ∧ ‖w 5‖ < R'_g}) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => Y₂ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
        (ball 0 rε_g ×ˢ {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_g) ∧ ‖w 4‖ < R'_g ∧ ‖w 5‖ < R'_g}) ∧
      D4cJetEq ({0, 1, 2, 3} : Finset (Fin 6)) {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_g) ∧ ‖w 4‖ < R'_g ∧ ‖w 5‖ < R'_g} N (d + N + N * (N + 1) + 3 + N)
        (fun u => Y₁ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
        (fun u => Y₂ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])))
    (hGraph0_i : ∀ q : K5Dir, ‖q‖ ≤ 1 → ∀ᶠ w : MPt × K5Dir in 𝓝 ((0 : MPt), q), Y₁ 0 (.graph i) w = Y₂ 0 (.graph i) w)
    {U_c : Set P9Pt} (hU_cO : IsOpen U_c) (hU_c_sub : {z | CompactModelSkyOverlap i j z} ⊆ U_c)
    (hContJet_ij : ∀ q : Fin 5, ContactNormalJetEq N d U_c
      (fun z => jetTrunc N (fun ε => Y₁ ε (.contact i j q) z)) (fun z => jetTrunc N (fun ε => Y₂ ε (.contact i j q) z)))
    {U_m : Set P9Pt} (hU_mO : IsOpen U_m) (hU_m_sub : {z | CompactModelSkyOverlap i j z} ⊆ U_m)
    (hMultJet_ij : ContactNormalJetEq N d U_m
      (fun z => jetTrunc N (fun ε => Y₁ ε (.multiplier i j false) z)) (fun z => jetTrunc N (fun ε => Y₂ ε (.multiplier i j false) z)))
    (hMult0_ij : ∀ z₀ : P9Pt, CompactModelSkyOverlap i j z₀ → ∀ᶠ z in 𝓝 z₀, Y₁ 0 (.multiplier i j false) z = Y₂ 0 (.multiplier i j false) z)
    (hOv_ij : ∀ z₀ : P9Pt, CompactModelSkyOverlap i j z₀ →
      (∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), u.2 ∈ (norm₁ u.1).2.1 i j) ∧
      (∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), u.2 ∈ (norm₂ u.1).2.1 i j))
    (hRayHit_ij : ∀ z₀ : P9Pt, CompactModelSkyOverlap i j z₀ →
      ∃ rε_x r_zx ρ_x : ℝ, ∃ X₁ X₂ : ℂ → P9Pt → ℂ → MPt,
        0 < rε_x ∧ 0 < r_zx ∧ 0 < ρ_x ∧
        (∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
          IsLaunchStoredRay P (Y₁ y.1) (L₁.metric y.1) i y.2 ρ_x (X₁ y.1 y.2) ∧
          IsLaunchStoredRay P (Y₂ y.1) (L₂.metric y.1) i y.2 ρ_x (X₂ y.1 y.2) ∧
          (∀ x U, IsLaunchOpticsRay P (Y₁ y.1) (norm₁ y.1) (L₁.metric y.1) i y.2 x U →
            ∀ t ∈ U ∩ ball (0 : ℂ) ρ_x, x t = X₁ y.1 y.2 t) ∧
          (∀ x U, IsLaunchOpticsRay P (Y₂ y.1) (norm₂ y.1) (L₂.metric y.1) i y.2 x U →
            ∀ t ∈ U ∩ ball (0 : ℂ) ρ_x, x t = X₂ y.1 y.2 t)) ∧
        (let W₆ : Set (Fin 6 → ℂ) := {w | Fin.init w ∈ ball z₀ r_zx ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x};
          (∀ w ∈ W₆, X₁ 0 (Fin.init w) (w 5) = X₂ 0 (Fin.init w) (w 5)) ∧
          (∀ w ∈ W₆, (∀ s ∈ ({0, 1, 3, 5} : Finset (Fin 6)), w s = 0) → X₁ 0 (Fin.init w) (w 5) = 0) ∧
          ∀ a : Index,
            AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => X₁ q.1 (Fin.init q.2) (q.2 5) a) (ball 0 rε_x ×ˢ W₆) ∧
            AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => X₂ q.1 (Fin.init q.2) (q.2 5) a) (ball 0 rε_x ×ˢ W₆) ∧
            D4cJetEq ({0, 1, 3, 5} : Finset (Fin 6)) W₆ N (d + N + N * (N + 1) + 3 + N)
              (fun q => X₁ q.1 (Fin.init q.2) (q.2 5) a) (fun q => X₂ q.1 (Fin.init q.2) (q.2 5) a)) ∧
        (∀ z ∈ ball z₀ r_zx, Y₁ 0 (.hitTime i j) z = Y₂ 0 (.hitTime i j) z) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.hitTime i j) u.2) (ball 0 rε_x ×ˢ ball z₀ r_zx) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.hitTime i j) u.2) (ball 0 rε_x ×ˢ ball z₀ r_zx) ∧
        D4cJetEq k5NormalIdx (ball z₀ r_zx) N (d + N)
          (fun u => Y₁ u.1 (.hitTime i j) u.2) (fun u => Y₂ u.1 (.hitTime i j) u.2)) :
    ∃ U : Set P9Pt, IsOpen U ∧ {z | CompactModelSkyOverlap i j z} ⊆ U ∧
      (∀ q : Fin 5, ContactNormalJetEq N d U
        (fun z => jetTrunc N (fun ε => Y₁ ε (.hit i j q) z))
        (fun z => jetTrunc N (fun ε => Y₂ ε (.hit i j q) z))) ∧
      ContactNormalJetEq N d U
        (fun z => jetTrunc N (fun ε => Y₁ ε (.hitTime i j) z))
        (fun z => jetTrunc N (fun ε => Y₂ ε (.hitTime i j) z)) ∧
      ∀ (inv : Bool) (a b : Fin 2), ContactNormalJetEq N d U
        (fun z => jetTrunc N (fun ε => Y₁ ε (.optical i j inv a b) z))
        (fun z => jetTrunc N (fun ε => Y₂ ε (.optical i j inv a b) z)) := by
  have hLocal : ∀ (z₀ : P9Pt), CompactModelSkyOverlap i j z₀ →
      ∃ rε r_z : ℝ, 0 < rε ∧ 0 < r_z ∧
        (∀ q : Fin 5, AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.hit i j q) u.2) (ball 0 rε ×ˢ ball z₀ r_z) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.hit i j q) u.2) (ball 0 rε ×ˢ ball z₀ r_z) ∧
          ContactNormalJetEq N d (ball z₀ r_z) (fun z => jetTrunc N (fun ε => Y₁ ε (.hit i j q) z)) (fun z => jetTrunc N (fun ε => Y₂ ε (.hit i j q) z))) ∧
        (AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.hitTime i j) u.2) (ball 0 rε ×ˢ ball z₀ r_z) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.hitTime i j) u.2) (ball 0 rε ×ˢ ball z₀ r_z) ∧
          ContactNormalJetEq N d (ball z₀ r_z) (fun z => jetTrunc N (fun ε => Y₁ ε (.hitTime i j) z)) (fun z => jetTrunc N (fun ε => Y₂ ε (.hitTime i j) z))) ∧
        (∀ (inv : Bool) (a b : Fin 2), AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.optical i j inv a b) u.2) (ball 0 rε ×ˢ ball z₀ r_z) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.optical i j inv a b) u.2) (ball 0 rε ×ˢ ball z₀ r_z) ∧
          ContactNormalJetEq N d (ball z₀ r_z) (fun z => jetTrunc N (fun ε => Y₁ ε (.optical i j inv a b) z)) (fun z => jetTrunc N (fun ε => Y₂ ε (.optical i j inv a b) z))) := by
    intro z₀ hz₀
    have hOv := hOv_ij z₀ hz₀
    obtain ⟨rε_x, r_zx, ρ_x, X₁, X₂, hrε_x, hr_zx, hρ_x, hX_ray, hX_jet, hτ0_eq, hτ_an1, hτ_an2, hτ_jet⟩ :=
      hRayHit_ij z₀ hz₀
    have hq0_le1 : ‖launchRayAngle z₀‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => by fin_cases k; exact hz₀.1.2.1; exact hz₀.1.2.2
    obtain ⟨rε_o, r_zo, hrε_o, hr_zo, hOpt_res⟩ :=
      d4c_step4_optical_local hCalc hEng hId hTrunc hBasic hAtMark hOnGr hSkyUnif hNatSide hConvPre hFundEq hFrameCore
        P Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂ hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂
        i j z₀ hz₀ hrε_s hδ_s h1R_s hStart hrε_g hrPt_g h1R'_g ⟨hGr_i.1, hGr_i.2.1⟩ hGr_i.2.2
        (hGraph0_i (launchRayAngle z₀) hq0_le1) hrε_x hr_zx hρ_x X₁ X₂ hX_ray hX_jet
        hτ0_eq hτ_an1 hτ_an2 hτ_jet hU_mO (hU_m_sub hz₀) hMultJet_ij (hMult0_ij z₀ hz₀) hOv.1 hOv.2
    have hHit_ev : ∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
        (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₁ v.1 (.hit i j q) v.2) u ∧
          AnalyticAt ℂ (fun v : ℂ × P9Pt => Y₂ v.1 (.hit i j q) v.2) u ∧
          Y₁ u.1 (.hit i j q) u.2 = Y₁ u.1 (.contact i j q) u.2 ∧
          Y₂ u.1 (.hit i j q) u.2 = Y₂ u.1 (.contact i j q) u.2) ∧
        u.2 ∈ U_c := by
      have h1 := Filter.eventually_all.mpr fun q : Fin 5 =>
        (d4c_an_hit hAn₁ i j q (d4c_core_sub_parent hDom₁ (.hit i j q) ((hEv₁.self_of_nhds).2.2.2.1.2.1 i j q (hCen₁.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₁.2.1 hz₀)).1).2)).eventually_analyticAt.and
        (d4c_an_hit hAn₂ i j q (d4c_core_sub_parent hDom₂ (.hit i j q) ((hEv₂.self_of_nhds).2.2.2.1.2.1 i j q (hCen₂.2.2.2.2.2.2 i j z₀ (d4c_modelOverlap hDom₂.2.1 hz₀)).1).2)).eventually_analyticAt
      have hsnd_c : ContinuousAt (Prod.snd : ℂ × P9Pt → P9Pt) ((0 : ℂ), z₀) := continuous_snd.continuousAt
      have hfst_c : ContinuousAt (Prod.fst : ℂ × P9Pt → ℂ) ((0 : ℂ), z₀) := continuous_fst.continuousAt
      have h2 := hsnd_c.preimage_mem_nhds (hU_cO.mem_nhds (hU_c_sub hz₀))
      filter_upwards [h1, h2, hOv.1, hOv.2, hfst_c.eventually hEv₁, hfst_c.eventually hEv₂] with
        u ha huc ho1 ho2 he1 he2
      exact ⟨fun q => ⟨(ha q).1, (ha q).2,
        d4c_storedHit_eq_contact_of_fresh he1.2.2.2.1 he1.2.2.2.2.1 i j u.2 ho1 q,
        d4c_storedHit_eq_contact_of_fresh he2.2.2.2.1 he2.2.2.2.2.1 i j u.2 ho2 q⟩, huc⟩
    obtain ⟨r_h, hr_h, hHb⟩ := Metric.eventually_nhds_iff_ball.mp hHit_ev
    let rε := min r_h (min rε_x rε_o)
    let r_z := min r_h (min r_zx r_zo)
    have hrε : 0 < rε := lt_min hr_h (lt_min hrε_x hrε_o)
    have hr_z : 0 < r_z := lt_min hr_h (lt_min hr_zx hr_zo)
    have hHb_on : ∀ u ∈ ball (0 : ℂ) rε ×ˢ ball z₀ r_z, _ := fun u hu =>
      hHb u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_left _ _), lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (min_le_left _ _)⟩)
    refine ⟨rε, r_z, hrε, hr_z, ?_, ?_, ?_⟩
    · intro q
      refine ⟨fun u hu => ((hHb_on u hu).1 q).1, fun u hu => ((hHb_on u hu).1 q).2.1, fun l hl => ?_⟩
      have hsub : ball z₀ r_z ⊆ U_c := fun z hz => (hHb_on (0, z) ⟨Metric.mem_ball_self hrε, hz⟩).2
      have hres := d4c_ideal_restrict hId hU_cO isOpen_ball hsub (hContJet_ij q l hl)
      refine (hId 5 k5NormalIdx (ball z₀ r_z) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ hres fun z hz => ?_
      rw [d4c_jetCoeff_sub hBasic N _ _ l, d4c_jetCoeff_sub hBasic N _ _ l, hTrunc N _ l, hTrunc N _ l, hTrunc N _ l, hTrunc N _ l]; simp only [hl, ↓reduceIte]
      rw [d4c_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε)) fun ε hε => ((hHb_on (ε, z) ⟨hε, hz⟩).1 q).2.2.1) l,
          d4c_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε)) fun ε hε => ((hHb_on (ε, z) ⟨hε, hz⟩).1 q).2.2.2) l]
    · have hτ1_m : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.hitTime i j) u.2) (ball 0 rε ×ˢ ball z₀ r_z) :=
        hτ_an1.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))) (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))))
      have hτ2_m : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.hitTime i j) u.2) (ball 0 rε ×ˢ ball z₀ r_z) :=
        hτ_an2.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))) (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))))
      have hτ_j_m : D4cJetEq k5NormalIdx (ball z₀ r_z) N d (fun u : ℂ × P9Pt => Y₁ u.1 (.hitTime i j) u.2) (fun u : ℂ × P9Pt => Y₂ u.1 (.hitTime i j) u.2) :=
        d4c_jet_mono hCalc isOpen_ball (d₁ := d) (d₂ := d + N) (Nat.le_add_right d N)
          (d4c_jet_restrict hId isOpen_ball isOpen_ball (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))) hτ_jet)
      exact ⟨hτ1_m, hτ2_m, d4c_contact_of_jet hTrunc hBasic hId isOpen_ball hrε
        (f₁ := fun u : ℂ × P9Pt => Y₁ u.1 (.hitTime i j) u.2) (f₂ := fun u : ℂ × P9Pt => Y₂ u.1 (.hitTime i j) u.2)
        hτ1_m hτ2_m hτ_j_m⟩
    · intro inv a b
      have ho := hOpt_res inv a b
      have ho1_m : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.optical i j inv a b) u.2) (ball 0 rε ×ˢ ball z₀ r_z) :=
        ho.1.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _))) (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _))))
      have ho2_m : AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.optical i j inv a b) u.2) (ball 0 rε ×ˢ ball z₀ r_z) :=
        ho.2.1.mono (Set.prod_mono (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _))) (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _))))
      have ho_j_m : D4cJetEq k5NormalIdx (ball z₀ r_z) N d (fun u : ℂ × P9Pt => Y₁ u.1 (.optical i j inv a b) u.2) (fun u : ℂ × P9Pt => Y₂ u.1 (.optical i j inv a b) u.2) :=
        d4c_jet_restrict hId isOpen_ball isOpen_ball (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _))) ho.2.2
      exact ⟨ho1_m, ho2_m, d4c_contact_of_jet hTrunc hBasic hId isOpen_ball hrε
        (f₁ := fun u : ℂ × P9Pt => Y₁ u.1 (.optical i j inv a b) u.2) (f₂ := fun u : ℂ × P9Pt => Y₂ u.1 (.optical i j inv a b) u.2)
        ho1_m ho2_m ho_j_m⟩
  classical
  choose rε_p r_zp hrε_p hr_zp hHit_p hHt_p hOpt_p using hLocal
  let U_ij : Set P9Pt := ⋃ p : {z // CompactModelSkyOverlap i j z}, ball p.1 (r_zp p.1 p.2)
  have hU_ijO : IsOpen U_ij := isOpen_iUnion fun _ => isOpen_ball
  have hU_sub : {z | CompactModelSkyOverlap i j z} ⊆ U_ij := fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_zp z hz)⟩
  exact ⟨U_ij, hU_ijO, hU_sub,
    fun q => d4c_glue_overlap_cover hCalc hTrunc hBasic hrε_p (fun ε z => Y₁ ε (.hit i j q) z) (fun ε z => Y₂ ε (.hit i j q) z) (fun p => hHit_p p.1 p.2 q),
    d4c_glue_overlap_cover hCalc hTrunc hBasic hrε_p (fun ε z => Y₁ ε (.hitTime i j) z) (fun ε z => Y₂ ε (.hitTime i j) z) (fun p => hHt_p p.1 p.2),
    fun inv a b => d4c_glue_overlap_cover hCalc hTrunc hBasic hrε_p (fun ε z => Y₁ ε (.optical i j inv a b) z) (fun ε z => Y₂ ε (.optical i j inv a b) z) (fun p => hOpt_p p.1 p.2 inv a b)⟩

theorem S_5_9_normalizer_ray_optics_prefix_v1_v1
    (hD4c1 : T_5_9_normalizer_ray_cauchy_hitTime_prefix_v1)
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hD4b1 : T_5_9_normalizer_moser_contact_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hBasic : T_5_jet_coeff_basic)
    (hAtMark : T_6_3_launch_label_at_mark_of_central_direction)
    (hOnGr : T_6_3_to6_launch_on_graph_finite)
    (hSkyUnif : T_6_3_to7_launch_finite_sky_labels_uniform)
    (hNatSide : T_6_3_tp4_native_family_side)
    (hFrameCore : T_6_3_tp_tangent_graph_native_frame_change_core)
    (hFundEq : T_6_3_tp_fundamental_eq_on_of_frame_change)
    (hConvPre : T_6_3_tp_convex_inter_is_preconnected) :
    T_5_9_normalizer_ray_optics_prefix_v1 := by
  intro N d
  obtain ⟨D_c1, hD4c1_m⟩ := hD4c1 N d
  obtain ⟨D_m, hD4b1_m⟩ := hD4b1 N d
  obtain ⟨D_all, hD_m_le, hD_c1_le, hD_dn_le⟩ : ∃ D, D_m ≤ D ∧ D_c1 ≤ D ∧ d + N ≤ D :=
    ⟨max (max D_m D_c1) (d + N), le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_max_right _ _⟩
  refine ⟨D_all, ?_⟩
  intro P hP Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
    hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂ hMetAn hMetFlat hMetJet
    hMosIn hContIn hGraphIn hEvIn hDenIn
  have hMetJet_mono : ∀ K ≤ D_all, ∀ a b : Index, SpatialJetEqAtMarkV2 N K
      (fun x => jetTrunc N (fun ε => L₁.metric ε x a b)) (fun x => jetTrunc N (fun ε => L₂.metric ε x a b)) :=
    fun K hK a b => ⟨(hMetJet a b).1, fun l hl m hm => (hMetJet a b).2 l hl m (le_trans hm hK)⟩
  have hEvJet_mono : ∀ K ≤ D_all, ∀ (inv : Bool) (q : Index), SpatialJetEqAtMarkV2 N K
      (fun x => jetTrunc N (fun ε => Y₁ ε (.evaluation inv q) x)) (fun x => jetTrunc N (fun ε => Y₂ ε (.evaluation inv q) x)) :=
    fun K hK inv q => ⟨(hEvIn inv q).1, fun l hl m hm => (hEvIn inv q).2 l hl m (le_trans hm hK)⟩
  have hDenJet_mono : ∀ K ≤ D_all, ∀ (inv : Bool), SpatialJetEqAtMarkV2 N K
      (fun x => jetTrunc N (fun ε => Y₁ ε (.density inv) x)) (fun x => jetTrunc N (fun ε => Y₂ ε (.density inv) x)) :=
    fun K hK inv => ⟨(hDenIn inv).1, fun l hl m hm => (hDenIn inv).2 l hl m (le_trans hm hK)⟩
  have hMos_c1 : ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧ (∀ i, k5Tube δ R ⊆ D₁.chart i ∩ D₂.chart i) ∧
      ∀ i (q : Fin 5), ContactNormalJetEq N D_c1 (k5Tube δ R)
        (fun z => jetTrunc N (fun ε => Y₁ ε (.moser i false q) z))
        (fun z => jetTrunc N (fun ε => Y₂ ε (.moser i false q) z)) := by
    obtain ⟨δ, R, hδ, h1R, hsub, hj⟩ := hMosIn
    exact ⟨δ, R, hδ, h1R, hsub, fun i q l hl =>
      hCalc.2.2.2.2.1 5 k5NormalIdx (k5Tube δ R) (d4c_isOpen_k5Tube δ R) _ (Nat.add_le_add_right hD_c1_le 1) (hj i q l hl)⟩
  have hCont_c1 : ∀ i j, ∃ U : Set P9Pt, IsOpen U ∧ {z | CompactModelSkyOverlap i j z} ⊆ U ∧
      U ⊆ (norm₁ 0).2.1 i j ∩ (norm₂ 0).2.1 i j ∧
      ∀ q : Fin 5, ContactNormalJetEq N D_c1 U
        (fun z => jetTrunc N (fun ε => Y₁ ε (.contact i j q) z))
        (fun z => jetTrunc N (fun ε => Y₂ ε (.contact i j q) z)) := fun i j => by
    obtain ⟨U, hUO, hsub1, hsub2, hj⟩ := hContIn i j
    exact ⟨U, hUO, hsub1, hsub2, fun q l hl => hCalc.2.2.2.2.1 5 k5NormalIdx U hUO _ (Nat.add_le_add_right hD_c1_le 1) (hj q l hl)⟩
  have hGraph_c1 : ∃ rε rPt R' : ℝ, 0 < rε ∧ 0 < rPt ∧ 1 < R' ∧
      rPt ≤ min D₁.pointRadius D₂.pointRadius ∧ R' ≤ min D₁.directionRadius D₂.directionRadius ∧
      let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}
      ∀ i, ∀ l ≤ N,
        (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
          Y₁ ε (.graph i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]) -
          Y₂ ε (.graph i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) l) ∈
          k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6)) U₆ (D_c1 + 1) ∧
        ∀ q' : Fin 2,
          (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
            Y₁ ε (.graphDirectionInverse i q') (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]) -
            Y₂ ε (.graphDirectionInverse i q') (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) l) ∈
            k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6)) U₆ (D_c1 + 1) := by
    obtain ⟨rε, rPt, R', hrε, hrPt, h1R', hle1, hle2, hj⟩ := hGraphIn
    refine ⟨rε, rPt, R', hrε, hrPt, h1R', hle1, hle2, fun i l hl =>
      ⟨hCalc.2.2.2.2.1 6 ({0, 1, 2, 3} : Finset (Fin 6)) _ (d4c_isOpen_U6 rPt R') _ (Nat.add_le_add_right hD_c1_le 1) (hj i l hl).1,
       fun q' => hCalc.2.2.2.2.1 6 ({0, 1, 2, 3} : Finset (Fin 6)) _ (d4c_isOpen_U6 rPt R') _ (Nat.add_le_add_right hD_c1_le 1) ((hj i l hl).2 q')⟩⟩
  obtain ⟨⟨rε_c, δ_c, R_c, hrε_c, hδ_c, h1R_c, hCauchy0, hCauchy⟩,
      ⟨rε_s, δ_s, R_s, hrε_s, hδ_s, h1R_s, hStart⟩,
      ⟨rε_g, rPt_g, R'_g, hrε_g, hrPt_g, h1R'_g, hGr⟩,
      ⟨hCont0, hMult0, hGraph0, hOv_all⟩,
      hRayHit⟩ :=
    hD4c1_m P hP Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
      hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂ hMetAn hMetFlat
      (hMetJet_mono D_c1 hD_c1_le) hMos_c1 hCont_c1 hGraph_c1
      (hEvJet_mono D_c1 hD_c1_le) (hDenJet_mono D_c1 hD_c1_le)
  have hD4b1_mult := (hD4b1_m P hP Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
    hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂ hMetAn hMetFlat (hMetJet_mono D_m hD_m_le)).2.2.1
  have hClause1 : ∃ δ' R'' : ℝ, 0 < δ' ∧ 1 < R'' ∧
      ∀ i (q : Fin 2), ContactNormalJetEq N d (k5Tube δ' R'')
        (fun z => jetTrunc N (fun ε => Y₁ ε (.cauchy i q) z))
        (fun z => jetTrunc N (fun ε => Y₂ ε (.cauchy i q) z)) :=
    ⟨δ_c, R_c, hδ_c, h1R_c, fun k q => by
      have hc_m : D4cJetEq k5NormalIdx (k5Tube δ_c R_c) N d
          (fun u : ℂ × P9Pt => Y₁ u.1 (.cauchy k q) u.2) (fun u : ℂ × P9Pt => Y₂ u.1 (.cauchy k q) u.2) :=
        d4c_jet_mono hCalc (d4c_isOpen_k5Tube δ_c R_c) (d₁ := d) (d₂ := d + N) (Nat.le_add_right d N) (hCauchy k q).2.2
      exact d4c_contact_of_jet hTrunc hBasic hId (d4c_isOpen_k5Tube δ_c R_c) hrε_c
        (f₁ := fun u : ℂ × P9Pt => Y₁ u.1 (.cauchy k q) u.2)
        (f₂ := fun u : ℂ × P9Pt => Y₂ u.1 (.cauchy k q) u.2)
        (hCauchy k q).1 (hCauchy k q).2.1 hc_m⟩
  have hClause2 : ∀ i j, ∃ U : Set P9Pt, IsOpen U ∧ {z | CompactModelSkyOverlap i j z} ⊆ U ∧
      (∀ q : Fin 5, ContactNormalJetEq N d U
        (fun z => jetTrunc N (fun ε => Y₁ ε (.hit i j q) z))
        (fun z => jetTrunc N (fun ε => Y₂ ε (.hit i j q) z))) ∧
      ContactNormalJetEq N d U
        (fun z => jetTrunc N (fun ε => Y₁ ε (.hitTime i j) z))
        (fun z => jetTrunc N (fun ε => Y₂ ε (.hitTime i j) z)) ∧
      ∀ (inv : Bool) (a b : Fin 2), ContactNormalJetEq N d U
        (fun z => jetTrunc N (fun ε => Y₁ ε (.optical i j inv a b) z))
        (fun z => jetTrunc N (fun ε => Y₂ ε (.optical i j inv a b) z)) := fun i j => by
    obtain ⟨U_c, hU_cO, hU_c_sub, -, hContJet_ij⟩ := hContIn i j
    obtain ⟨U_m, hU_mO, hU_m_sub, -, -, hMultJet_ij⟩ := hD4b1_mult i j
    exact d4c_build_overlap_clause hCalc hEng hId hTrunc hBasic hAtMark hOnGr hSkyUnif hNatSide hFrameCore hFundEq hConvPre
      P Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂ hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂
      i j hrε_s hδ_s h1R_s hStart hrε_g hrPt_g h1R'_g (hGr i) (hGraph0 i)
      hU_cO hU_c_sub (fun q l hl => hCalc.2.2.2.2.1 5 k5NormalIdx U_c hU_cO _ (Nat.add_le_add_right (le_trans (Nat.le_add_right d N) hD_dn_le) 1) (hContJet_ij q l hl))
      hU_mO hU_m_sub (hMultJet_ij false) (hMult0 i j false) (hOv_all i j) (hRayHit i j)
  have hClause3 : ∀ i j (q : Fin 6) (l : ℕ), l ≤ N → ∀ z : P9Pt, CompactModelSkyOverlap i j z →
      AnalyticAt ℂ (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.affine i j q) u)) l) (z, 0) ∧
      AnalyticAt ℂ (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.affine i j q) u)) l) (z, 0) ∧
      ∀ m ≤ d,
        iteratedFDeriv ℂ m (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.affine i j q) u)) l) (z, 0) =
          iteratedFDeriv ℂ m (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.affine i j q) u)) l) (z, 0) :=
    fun i j q l hl z₀ hz₀ => by
      obtain ⟨U_c, hU_cO, hU_c_sub, -, hContJet_ij⟩ := hContIn i j
      obtain ⟨U_m, hU_mO, hU_m_sub, -, -, hMultJet_ij⟩ := hD4b1_mult i j
      obtain ⟨U_o, hU_oO, hU_o_sub, -, -, hOptJet_ij⟩ := hClause2 i j
      have hOv := hOv_all i j z₀ hz₀
      exact d4c_step5_affine_local hCalc hEng hId hTrunc hBasic P Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
        hDom₁ hDom₂ hCen₁ hCen₂ hAn₁ hAn₂ (hEv₁.mono fun _ h => ⟨h.2.2.2.1, h.2.2.2.2.1⟩) (hEv₂.mono fun _ h => ⟨h.2.2.2.1, h.2.2.2.2.1⟩)
        i j z₀ hz₀ hrε_c hδ_c h1R_c hCauchy0 (fun k => hCauchy k 0)
        hU_cO (hU_c_sub hz₀)
        (fun r l' hl' => hCalc.2.2.2.2.1 5 k5NormalIdx U_c hU_cO _ (Nat.add_le_add_right hD_dn_le 1) (hContJet_ij r l' hl'))
        (fun r => hCont0 i j r z₀ hz₀)
        hU_mO (hU_m_sub hz₀) (hMultJet_ij false) (hMult0 i j false z₀ hz₀)
        hU_oO (hU_o_sub hz₀) (hOptJet_ij false 0 1) hOv.1 hOv.2 q l hl
  exact ⟨hClause1, hClause2, hClause3⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
