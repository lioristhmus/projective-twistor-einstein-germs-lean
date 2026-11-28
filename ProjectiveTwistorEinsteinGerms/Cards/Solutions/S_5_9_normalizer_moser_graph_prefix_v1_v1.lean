module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normalizer_moser_graph_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normalizer_moser_contact_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normal_ideal_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_jet_ode_implicit_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_pre_evaluation_read_on_joint_neighborhood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_label_at_mark_of_central_direction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_four_evaluation_laws_of_normalizer
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Proof of Proposition 5.9 Block I-D Helper Card D4b (`T_5_9_normalizer_moser_graph_prefix_v1`)

Combines `D4b-1` (`T_5_9_normalizer_moser_contact_prefix_v1`) with `T_5_9_jet_ode_implicit_prefix_v1`
and the Cartan-free launch-storage theorems to propagate order-`(N, D)` metric jets through:
- pre-evaluation direction inverse `preEvaluationOldAngle` and `.graphBeforeEvaluation i`,
- evaluation diffeomorphism `.evaluation false` and inverse `.evaluation true`,
- post-evaluation `.graph i` and `.graphDirectionInverse i`,
- auxiliary-metric density `.density false` and `.density true`.

Zero Cartan `W` or nonlinear Einstein solver dependencies.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators Matrix

/-! ## Section 0: Core analytic, ideal, coordinate-bridge, and local-uniqueness helpers -/

private abbrev D4bJetEq {p : ℕ} (S : Finset (Fin p)) (U : Set (Fin p → ℂ)) (N D : ℕ)
    (f₁ f₂ : ℂ × (Fin p → ℂ) → ℂ) : Prop :=
  ∀ l ≤ N, (fun x => ampTaylorCoeff (fun ε => f₁ (ε, x) - f₂ (ε, x)) l) ∈ k5LocIdeal S U (D + 1)

private theorem d4b_an_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {f g : E → F}
    (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun v => f v + g v) u :=
  (hf.add hg).congr (Eventually.of_forall fun _ => rfl)

private theorem d4b_an_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {f g : E → F}
    (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun v => f v - g v) u :=
  (hf.sub hg).congr (Eventually.of_forall fun _ => rfl)

private theorem d4b_an_neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {f : E → F}
    (hf : AnalyticAt ℂ f u) :
    AnalyticAt ℂ (fun v => -f v) u :=
  hf.neg.congr (Eventually.of_forall fun _ => rfl)

private theorem d4b_an_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E} {f g : E → ℂ} (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun v => f v * g v) u :=
  (hf.mul hg).congr (Eventually.of_forall fun _ => rfl)

private theorem d4b_an_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E} {f : E → ℂ} (hf : AnalyticAt ℂ f u) (hne : f u ≠ 0) :
    AnalyticAt ℂ (fun v => (f v)⁻¹) u :=
  (hf.inv hne).congr (Eventually.of_forall fun _ => rfl)

private theorem d4b_an_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {c : E → ℂ} {f : E → F}
    (hc : AnalyticAt ℂ c u) (hf : AnalyticAt ℂ f u) :
    AnalyticAt ℂ (fun v => c v • f v) u :=
  (hc.smul hf).congr (Eventually.of_forall fun _ => rfl)

private theorem d4b_an_comp_of {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {u : E} {f : E → F} {g : F → G} (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g (f u)) :
    AnalyticAt ℂ (fun v => g (f v)) u :=
  (hg.comp hf).congr (Eventually.of_forall fun _ => rfl)

private theorem d4b_an_slice_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : ℂ × E → F} {a : ℂ} {x : E}
    (hg : AnalyticAt ℂ g (a, x)) : AnalyticAt ℂ (fun ε : ℂ => g (ε, x)) a :=
  d4b_an_comp_of (f := fun ε : ℂ => (ε, x)) (analyticAt_id.prod analyticAt_const) hg

private theorem d4b_an_slice_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : ℂ × E → F} {a : ℂ} {x : E}
    (hg : AnalyticAt ℂ g (a, x)) : AnalyticAt ℂ (fun y : E => g (a, y)) x :=
  d4b_an_comp_of (f := fun y : E => (a, y)) (analyticAt_const.prod analyticAt_id) hg

private theorem d4b_an_finset_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {ι : Type*} {u : E} (s : Finset ι)
    (f : ι → E → F) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) u) :
    AnalyticAt ℂ (fun v => ∑ i ∈ s, f i v) u := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (analyticAt_const (v := (0 : F)))
  | @insert a t ha ih =>
    refine (d4b_an_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))).congr (Eventually.of_forall fun v => ?_)
    simp [Finset.sum_insert ha]

private theorem d4b_an_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {u : E} {f : E → ι → ℂ}
    (hf : ∀ i : ι, AnalyticAt ℂ (fun v => f v i) u) :
    AnalyticAt ℂ f u := by
  refine (d4b_an_finset_sum Finset.univ
    (fun i v => f v i • Pi.single (M := fun _ : ι => ℂ) i (1 : ℂ))
    fun i _ => d4b_an_smul (hf i) analyticAt_const).congr (Eventually.of_forall fun v => ?_)
  funext j
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

private theorem d4b_an_proj {ι : Type*} [Fintype ι] (i : ι) (x : ι → ℂ) :
    AnalyticAt ℂ (fun y : ι → ℂ => y i) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt x).congr
    (Eventually.of_forall fun _ => rfl)

private theorem d4b_an_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {u : E} {A : E → Matrix ι ι ℂ}
    (hA : ∀ a b, AnalyticAt ℂ (fun v => A v a b) u) :
    AnalyticAt ℂ (fun v => (A v).det) u := by
  have hrew : (fun v => (A v).det) =
      (fun v => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i : ι, A v (σ i) i) := by
    funext v; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hrew]
  refine d4b_an_finset_sum Finset.univ _ fun σ _ => d4b_an_mul analyticAt_const ?_
  have hprod : ∀ (s : Finset ι), AnalyticAt ℂ (fun v => ∏ i ∈ s, A v (σ i) i) u := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simpa using (analyticAt_const (v := (1 : ℂ)))
    | @insert a t ha ih =>
      refine (d4b_an_mul (hA (σ a) a) ih).congr (Eventually.of_forall fun v => ?_)
      simp [Finset.prod_insert ha]
  exact hprod Finset.univ

private theorem d4b_an_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
    refine d4b_an_matrix_det fun i j => ?_
    by_cases h : i = b
    · subst h; simp only [Matrix.updateRow_self]; exact analyticAt_const
    · simp only [Matrix.updateRow_ne h]; exact hA i j
  exact (d4b_an_mul (d4b_an_inv (d4b_an_matrix_det hA) hdet) hadj).congr
    (Eventually.of_forall fun v => (hrew v).symm)

private theorem d4b_an_k5PD_joint {p : ℕ} {U : Set (Fin p → ℂ)} {r : ℝ}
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

private theorem d4b_anOn_iteratedDeriv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private theorem d4b_anOn_ampTaylorCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {r : ℝ} (hU : IsOpen U) (hr : 0 < r) {f : ℂ × E → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 r ×ˢ U)) (l : ℕ) :
    AnalyticOnNhd ℂ (fun x : E => ampTaylorCoeff (fun ε => f (ε, x)) l) U := by
  intro x hx
  have h1 := d4b_an_slice_snd (d4b_anOn_iteratedDeriv_fst hU hr hf l (0, x) ⟨Metric.mem_ball_self hr, hx⟩)
  exact (d4b_an_mul (analyticAt_const (v := (l.factorial : ℂ)⁻¹)) h1).congr (Eventually.of_forall fun y => by
    simp [ampTaylorCoeff, smul_eq_mul])

private theorem d4b_iteratedFDeriv_comp_clm {E F G : Type*}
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

private theorem d4b_ampTaylorCoeff_congr_eq {f g : ℂ → ℂ} (hfg : f =ᶠ[𝓝 (0 : ℂ)] g) (l : ℕ) :
    ampTaylorCoeff f l = ampTaylorCoeff g l := by
  unfold ampTaylorCoeff
  rw [Filter.EventuallyEq.iteratedDeriv_eq l hfg]

private theorem d4b_ampTaylorCoeff_sub_lin
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (l : ℕ) :
    ampTaylorCoeff (fun ε => f ε - g ε) l = ampTaylorCoeff f l - ampTaylorCoeff g l := by
  unfold ampTaylorCoeff
  rw [show (fun ε => f ε - g ε) = f - g from rfl,
    iteratedDeriv_sub (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), smul_sub]

private theorem d4b_jetCoeff_sub (hBasic : T_5_jet_coeff_basic) (N : ℕ) (u v : JetAlgebra N) (l : ℕ) :
    jetCoeff N (u - v) l = jetCoeff N u l - jetCoeff N v l := by
  rw [sub_eq_add_neg, (hBasic N).1 u (-v) l]
  have hneg : jetCoeff N (-v) l = -jetCoeff N v l := by
    have := (hBasic N).2.1 (-1 : ℂ) v l
    simpa [neg_one_smul] using this
  rw [hneg, ← sub_eq_add_neg]

private theorem d4b_ideal_zero {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)}
    (hU : IsOpen U) (m : ℕ) : (fun _ : Fin p → ℂ => (0 : ℂ)) ∈ k5LocIdeal S U m := by
  intro x hx
  refine ⟨U, hU, hx, Subset.rfl, ?_⟩
  induction m with
  | zero => exact analyticOnNhd_const
  | succ k ih => exact ⟨fun _ _ => 0, fun _ _ => ih, fun _ _ => by simp⟩

private theorem d4b_ideal_restrict (hId : T_5_ideal_calculus)
    {p : ℕ} {S : Finset (Fin p)} {U V : Set (Fin p → ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {m : ℕ} {f : (Fin p → ℂ) → ℂ} (hf : f ∈ k5LocIdeal S U m) :
    f ∈ k5LocIdeal S V m :=
  (hId p S U hU).2.2.2.2.2.2.2.2.2.2.1 m f V hV hVU hf

private theorem d4b_jet_mono (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} (hU : IsOpen U) {N K₁ K₂ : ℕ}
    (hK : K₁ ≤ K₂) {F₁ F₂ : ℂ × (Fin p → ℂ) → ℂ} (hF : D4bJetEq S U N K₂ F₁ F₂) :
    D4bJetEq S U N K₁ F₁ F₂ :=
  fun l hl => hCalc.2.2.2.2.1 p S U hU _ (Nat.add_le_add_right hK 1) (hF l hl)

private theorem d4b_jet_restrict (hId : T_5_ideal_calculus)
    {p : ℕ} {S : Finset (Fin p)} {U V : Set (Fin p → ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {N D : ℕ} {F₁ F₂ : ℂ × (Fin p → ℂ) → ℂ} (hF : D4bJetEq S U N D F₁ F₂) :
    D4bJetEq S V N D F₁ F₂ :=
  fun l hl => d4b_ideal_restrict hId hU hV hVU (hF l hl)

private theorem d4b_jet_sum (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus) {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} {rε : ℝ}
    (hU : IsOpen U) (hrε : 0 < rε) {N K : ℕ} {ι : Type*} (s : Finset ι)
    (F₁ F₂ : ι → ℂ × (Fin p → ℂ) → ℂ)
    (hF1 : ∀ t ∈ s, AnalyticOnNhd ℂ (F₁ t) (ball 0 rε ×ˢ U))
    (hF2 : ∀ t ∈ s, AnalyticOnNhd ℂ (F₂ t) (ball 0 rε ×ˢ U))
    (hJ : ∀ t ∈ s, D4bJetEq S U N K (F₁ t) (F₂ t)) :
    D4bJetEq S U N K (fun u => ∑ t ∈ s, F₁ t u) (fun u => ∑ t ∈ s, F₂ t u) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro l _
    refine (hId p S U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (d4b_ideal_zero hU _) fun y _ => ?_
    simp [ampTaylorCoeff]
  | @insert x s' hx ih =>
    have h1x : AnalyticOnNhd ℂ (F₁ x) (ball 0 rε ×ˢ U) := hF1 x (Finset.mem_insert_self x s')
    have h2x : AnalyticOnNhd ℂ (F₂ x) (ball 0 rε ×ˢ U) := hF2 x (Finset.mem_insert_self x s')
    have h1s : AnalyticOnNhd ℂ (fun u => ∑ t ∈ s', F₁ t u) (ball 0 rε ×ˢ U) :=
      fun u hu => d4b_an_finset_sum s' _ fun t ht => hF1 t (Finset.mem_insert_of_mem ht) u hu
    have h2s : AnalyticOnNhd ℂ (fun u => ∑ t ∈ s', F₂ t u) (ball 0 rε ×ˢ U) :=
      fun u hu => d4b_an_finset_sum s' _ fun t ht => hF2 t (Finset.mem_insert_of_mem ht) u hu
    have ih' := ih (fun t ht => hF1 t (Finset.mem_insert_of_mem ht))
      (fun t ht => hF2 t (Finset.mem_insert_of_mem ht)) (fun t ht => hJ t (Finset.mem_insert_of_mem ht))
    have hadd := ((hEng.1 p S U rε N K hU hrε).1 _ _ _ _ h1x h2x h1s h2s
      (hJ x (Finset.mem_insert_self x s')) ih').1
    intro l hl
    refine (hId p S U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (hadd l hl) fun y _ => ?_
    congr 1; funext ε; simp [Finset.sum_insert hx]

private def d4bToPoint : (Fin 4 → ℂ) →ₗ[ℂ] Point where
  toFun y idx := y (finProdFinEquiv idx)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def d4bFromPoint : Point →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x k := x (finProdFinEquiv.symm k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def d4bPointEquiv : (Fin 4 → ℂ) ≃ₗᵢ[ℂ] Point where
  toLinearMap := d4bToPoint
  invFun := d4bFromPoint
  left_inv y := by ext k; simp [d4bToPoint, d4bFromPoint]
  right_inv x := by ext idx; simp [d4bToPoint, d4bFromPoint]
  norm_map' y := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
      intro idx; exact norm_le_pi_norm y (finProdFinEquiv idx)
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro k
      have := norm_le_pi_norm (d4bToPoint y) (finProdFinEquiv.symm k)
      simpa [d4bToPoint] using this

private theorem d4b_pointEquiv_apply (y : Fin 4 → ℂ) (idx : Index) :
    d4bPointEquiv y idx = y (finProdFinEquiv idx) := rfl

private theorem d4b_pointEquiv_symm_apply (x : Point) (k : Fin 4) :
    d4bPointEquiv.symm x k = x (finProdFinEquiv.symm k) := rfl

private theorem d4b_toPoint_single (a : Index) :
    d4bPointEquiv (Pi.single (finProdFinEquiv a) (1 : ℂ)) = Pi.single a (1 : ℂ) := by
  ext b
  simp only [d4b_pointEquiv_apply, Pi.single_apply]
  by_cases h : b = a
  · subst h; simp
  · have hne : finProdFinEquiv b ≠ finProdFinEquiv a := fun he => h (finProdFinEquiv.injective he)
    simp [h, hne]

private theorem d4b_fderiv_point_eq_k5PD {f : Point → ℂ} {y : Fin 4 → ℂ}
    (hf : AnalyticAt ℂ f (d4bPointEquiv y)) (a : Index) :
    fderiv ℂ f (d4bPointEquiv y) (Pi.single a (1 : ℂ)) =
      k5PD (finProdFinEquiv a) (fun w => f (d4bPointEquiv w)) y := by
  have hcomp := hf.differentiableAt.hasFDerivAt.comp y
    (d4bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := y))
  change fderiv ℂ f (d4bPointEquiv y) (Pi.single a (1 : ℂ)) =
    fderiv ℂ (f ∘ d4bPointEquiv) y (Pi.single (finProdFinEquiv a) (1 : ℂ))
  rw [hcomp.fderiv]
  change fderiv ℂ f (d4bPointEquiv y) (Pi.single a (1 : ℂ)) =
    fderiv ℂ f (d4bPointEquiv y) (d4bPointEquiv (Pi.single (finProdFinEquiv a) (1 : ℂ)))
  rw [d4b_toPoint_single]

private theorem d4b_matrix_inv_reindex (A : Matrix Index Index ℂ) (hdet : A.det ≠ 0) :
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
  rw [Matrix.inv_eq_right_inv hAC]; rfl

private theorem d4b_append_4 (a : Fin 4 → ℂ) (b : K5Dir) : Fin.append a b 4 = b 0 :=
  Fin.append_right a b (0 : Fin 2)

private theorem d4b_append_5 (a : Fin 4 → ℂ) (b : K5Dir) : Fin.append a b 5 = b 1 :=
  Fin.append_right a b (1 : Fin 2)

private theorem d4b_isOpen_U6 (rPt R' : ℝ) :
    IsOpen {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'} := by
  have h1 : IsOpen {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt} := by
    rw [show {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt} =
        ⋂ k : Fin 4, {w | ‖w (Fin.castAdd 2 k)‖ < rPt} by ext; simp]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
  exact h1.inter ((isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_apply 5)) continuous_const))

private theorem d4b_isOpen_k5Tube (δ R : ℝ) : IsOpen (k5Tube δ R) :=
  (isOpen_lt (continuous_norm.comp (continuous_apply (0 : Fin 5))) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_apply (1 : Fin 5))) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_apply (3 : Fin 5))) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp (continuous_apply (2 : Fin 5))) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_apply (4 : Fin 5))) continuous_const))))

private theorem d4b_local_inj_eq {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private theorem d4b_spatial_of_ideal_fin4
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    {rε rPt : ℝ} (hrε : 0 < rε) (hrPt : 0 < rPt) {N d : ℕ}
    {f₁ f₂ : ℂ × MPt → ℂ}
    (hf1 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => f₁ (u.1, d4bPointEquiv u.2)) (ball 0 rε ×ˢ ball 0 rPt))
    (hf2 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => f₂ (u.1, d4bPointEquiv u.2)) (ball 0 rε ×ˢ ball 0 rPt))
    (hJet : D4bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) N d
      (fun u => f₁ (u.1, d4bPointEquiv u.2)) (fun u => f₂ (u.1, d4bPointEquiv u.2))) :
    SpatialJetEqAtMarkV2 N d
      (fun x => jetTrunc N (fun ε => f₁ (ε, x)))
      (fun x => jetTrunc N (fun ε => f₂ (ε, x))) := by
  have hAn1 : ∀ l ≤ N, AnalyticOnNhd ℂ (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₁ (ε, d4bPointEquiv y)) l) (ball 0 rPt) :=
    fun l _ => d4b_anOn_ampTaylorCoeff isOpen_ball hrε hf1 l
  have hAn2 : ∀ l ≤ N, AnalyticOnNhd ℂ (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₂ (ε, d4bPointEquiv y)) l) (ball 0 rPt) :=
    fun l _ => d4b_anOn_ampTaylorCoeff isOpen_ball hrε hf2 l
  let hL : MPt →L[ℂ] (Fin 4 → ℂ) := d4bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hrew1 : ∀ l ≤ N, (fun x : MPt => jetCoeff N (jetTrunc N (fun ε => f₁ (ε, x))) l) =
      (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₁ (ε, d4bPointEquiv y)) l) ∘ hL := fun l hl => by
    funext x; dsimp only [Function.comp_apply, hL]
    rw [hTrunc N _ l]; simp only [hl, ↓reduceIte]
    exact congrArg (fun p => ampTaylorCoeff (fun ε => f₁ (ε, p)) l) (d4bPointEquiv.apply_symm_apply x).symm
  have hrew2 : ∀ l ≤ N, (fun x : MPt => jetCoeff N (jetTrunc N (fun ε => f₂ (ε, x))) l) =
      (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₂ (ε, d4bPointEquiv y)) l) ∘ hL := fun l hl => by
    funext x; dsimp only [Function.comp_apply, hL]
    rw [hTrunc N _ l]; simp only [hl, ↓reduceIte]
    exact congrArg (fun p => ampTaylorCoeff (fun ε => f₂ (ε, p)) l) (d4bPointEquiv.apply_symm_apply x).symm
  refine ⟨fun l hl => ?_, fun l hl m hm => ?_⟩
  · rw [hrew1 l hl, hrew2 l hl]
    have hA1 : AnalyticAt ℂ (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₁ (ε, d4bPointEquiv y)) l) (hL 0) := by
      rw [map_zero]; exact hAn1 l hl 0 (Metric.mem_ball_self hrPt)
    have hA2 : AnalyticAt ℂ (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₂ (ε, d4bPointEquiv y)) l) (hL 0) := by
      rw [map_zero]; exact hAn2 l hl 0 (Metric.mem_ball_self hrPt)
    exact ⟨hA1.comp (hL.analyticAt 0), hA2.comp (hL.analyticAt 0)⟩
  · rw [hrew1 l hl, hrew2 l hl,
      d4b_iteratedFDeriv_comp_clm hL (by simpa using hAn1 l hl 0 (Metric.mem_ball_self hrPt)) m,
      d4b_iteratedFDeriv_comp_clm hL (by simpa using hAn2 l hl 0 (Metric.mem_ball_self hrPt)) m]
    have hdiff0 : iteratedFDeriv ℂ m (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₁ (ε, d4bPointEquiv y) - f₂ (ε, d4bPointEquiv y)) l) 0 = 0 :=
      hCalc.2.2.2.2.2.2 4 Finset.univ (ball 0 rPt) isOpen_ball d _ (hJet l hl) 0 (Metric.mem_ball_self hrPt)
        (fun _ _ => rfl) m hm
    have heq_sub : (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₁ (ε, d4bPointEquiv y) - f₂ (ε, d4bPointEquiv y)) l) =ᶠ[𝓝 (0 : Fin 4 → ℂ)]
        ((fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₁ (ε, d4bPointEquiv y)) l) -
         (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₂ (ε, d4bPointEquiv y)) l)) := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrPt)] with y hy
      exact d4b_ampTaylorCoeff_sub_lin
        (d4b_an_slice_fst (hf1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (d4b_an_slice_fst (hf2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) l
    rw [(Filter.EventuallyEq.iteratedFDeriv ℂ heq_sub m).eq_of_nhds] at hdiff0
    have hcd1 : ContDiffAt ℂ m (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₁ (ε, d4bPointEquiv y)) l) 0 :=
      (hAn1 l hl 0 (Metric.mem_ball_self hrPt)).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ m (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₂ (ε, d4bPointEquiv y)) l) 0 :=
      (hAn2 l hl 0 (Metric.mem_ball_self hrPt)).contDiffAt.of_le le_top
    rw [iteratedFDeriv_sub_apply hcd1 hcd2] at hdiff0
    have heq_fd : iteratedFDeriv ℂ m (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₁ (ε, d4bPointEquiv y)) l) 0 =
        iteratedFDeriv ℂ m (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₂ (ε, d4bPointEquiv y)) l) 0 :=
      sub_eq_zero.mp hdiff0
    simp only [map_zero, heq_fd]

private theorem d4b_ideal_of_spatial_fin4
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    {rε rPt : ℝ} (hrε : 0 < rε) (hrPt : 0 < rPt) {N D : ℕ}
    {f₁ f₂ : ℂ × MPt → ℂ}
    (hf1 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => f₁ (u.1, d4bPointEquiv u.2)) (ball 0 rε ×ˢ ball 0 rPt))
    (hf2 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => f₂ (u.1, d4bPointEquiv u.2)) (ball 0 rε ×ˢ ball 0 rPt))
    (hSp : SpatialJetEqAtMarkV2 N D
      (fun x => jetTrunc N (fun ε => f₁ (ε, x)))
      (fun x => jetTrunc N (fun ε => f₂ (ε, x)))) :
    D4bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) N D
      (fun u => f₁ (u.1, d4bPointEquiv u.2)) (fun u => f₂ (u.1, d4bPointEquiv u.2)) := by
  intro l hl
  have hAn : AnalyticOnNhd ℂ (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₁ (ε, d4bPointEquiv y) - f₂ (ε, d4bPointEquiv y)) l) (ball 0 rPt) :=
    d4b_anOn_ampTaylorCoeff isOpen_ball hrε (fun u hu => d4b_an_sub (hf1 u hu) (hf2 u hu)) l
  rw [hCalc.1 4 Finset.univ (ball 0 rPt) isOpen_ball (D + 1) _ hAn]
  intro y hy hy0 L hLlen _
  have hyz : y = 0 := by ext i; exact hy0 i (Finset.mem_univ i)
  subst hyz
  let v : Fin L.length → Fin 4 := fun r => L.get r
  have hLv : List.ofFn v = L := List.ofFn_get L
  rw [← hLv, ← hCalc.2.2.2.2.2.1 4 (ball 0 rPt) isOpen_ball _ hAn L.length 0 (Metric.mem_ball_self hrPt) v]
  let hL : (Fin 4 → ℂ) →L[ℂ] MPt := d4bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have heq_sub : (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => f₁ (ε, d4bPointEquiv y) - f₂ (ε, d4bPointEquiv y)) l) =ᶠ[𝓝 (0 : Fin 4 → ℂ)]
      (((fun x : MPt => jetCoeff N (jetTrunc N (fun ε => f₁ (ε, x))) l) ∘ hL) -
       ((fun x : MPt => jetCoeff N (jetTrunc N (fun ε => f₂ (ε, x))) l) ∘ hL)) := by
    filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrPt)] with y hy
    dsimp only [Pi.sub_apply, Function.comp_apply, hL]
    rw [hTrunc N _ l, hTrunc N _ l]; simp only [hl, ↓reduceIte]
    exact d4b_ampTaylorCoeff_sub_lin
      (d4b_an_slice_fst (hf1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
      (d4b_an_slice_fst (hf2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) l
  rw [(Filter.EventuallyEq.iteratedFDeriv ℂ heq_sub L.length).eq_of_nhds]
  have h1a : AnalyticAt ℂ ((fun x : MPt => jetCoeff N (jetTrunc N (fun ε => f₁ (ε, x))) l) ∘ hL) 0 :=
    (show AnalyticAt ℂ (fun x : MPt => jetCoeff N (jetTrunc N (fun ε => f₁ (ε, x))) l) (hL 0) by rw [map_zero]; exact (hSp.1 l hl).1).comp (hL.analyticAt 0)
  have h2a : AnalyticAt ℂ ((fun x : MPt => jetCoeff N (jetTrunc N (fun ε => f₂ (ε, x))) l) ∘ hL) 0 :=
    (show AnalyticAt ℂ (fun x : MPt => jetCoeff N (jetTrunc N (fun ε => f₂ (ε, x))) l) (hL 0) by rw [map_zero]; exact (hSp.1 l hl).2).comp (hL.analyticAt 0)
  rw [iteratedFDeriv_sub_apply (h1a.contDiffAt.of_le le_top) (h2a.contDiffAt.of_le le_top),
    d4b_iteratedFDeriv_comp_clm hL (by simpa using (hSp.1 l hl).1) L.length,
    d4b_iteratedFDeriv_comp_clm hL (by simpa using (hSp.1 l hl).2) L.length,
    map_zero, hSp.2 l hl L.length (Nat.lt_succ_iff.mp hLlen), sub_self]
  simp

private theorem d4b_spatial_of_ideal_fin6
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    {rε rPt R' : ℝ} (hrε : 0 < rε) (hrPt : 0 < rPt) (h1R' : 1 < R') {N d : ℕ}
    {f₁ f₂ : ℂ × (MPt × K5Dir) → ℂ}
    (hf1 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        f₁ (u.1, (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])))
      (ball 0 rε ×ˢ {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}))
    (hf2 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        f₂ (u.1, (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])))
      (ball 0 rε ×ˢ {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}))
    (hJet : D4bJetEq ({0, 1, 2, 3} : Finset (Fin 6))
      {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'} N d
      (fun u => f₁ (u.1, (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])))
      (fun u => f₂ (u.1, (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))))
    (q : K5Dir) (hq : ‖q‖ ≤ 1) :
    SpatialJetEqAtMarkV2 N d
      (fun x => jetTrunc N (fun ε => f₁ (ε, (x, q))))
      (fun x => jetTrunc N (fun ε => f₂ (ε, (x, q)))) := by
  let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}
  have hU6O : IsOpen U₆ := d4b_isOpen_U6 rPt R'
  let w₀ : Fin 6 → ℂ := Fin.append (0 : Fin 4 → ℂ) q
  have hw₀U : w₀ ∈ U₆ := by
    refine ⟨fun k => by simp [w₀, Fin.append_left, hrPt], ?_, ?_⟩
    · dsimp only [w₀]; rw [d4b_append_4]; exact lt_of_le_of_lt (le_trans (norm_le_pi_norm q 0) hq) h1R'
    · dsimp only [w₀]; rw [d4b_append_5]; exact lt_of_le_of_lt (le_trans (norm_le_pi_norm q 1) hq) h1R'
  have hw₀S : ∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 6)), w₀ i = 0 := fun i hi => by
    fin_cases i <;> simp at hi ⊢
    · exact Fin.append_left (0 : Fin 4 → ℂ) q (0 : Fin 4)
    · exact Fin.append_left (0 : Fin 4 → ℂ) q (1 : Fin 4)
    · exact Fin.append_left (0 : Fin 4 → ℂ) q (2 : Fin 4)
    · exact Fin.append_left (0 : Fin 4 → ℂ) q (3 : Fin 4)
  let emb : MPt →L[ℂ] (Fin 6 → ℂ) :=
    ContinuousLinearMap.pi fun j =>
      Fin.addCases (m := 4) (n := 2)
        (fun k => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (finProdFinEquiv.symm k))
        (fun _ => 0) j
  have hemb_add : ∀ x : MPt, w₀ + emb x = Fin.append (d4bPointEquiv.symm x) q := fun x => by
    ext j
    refine Fin.addCases (m := 4) (n := 2) (fun k => ?_) (fun b => ?_) j
    · simp [w₀, emb, Fin.append_left, d4b_pointEquiv_symm_apply]
    · simp [w₀, emb, Fin.append_right]
  have hpair_eq : ∀ x : MPt,
      ((fun idx => (w₀ + emb x) (Fin.castAdd 2 (finProdFinEquiv idx))), ![(w₀ + emb x) 4, (w₀ + emb x) 5]) = (x, q) := by
    intro x; rw [hemb_add]; apply Prod.ext
    · ext idx; simp [Fin.append_left, d4b_pointEquiv_symm_apply]
    · ext b; fin_cases b
      · simp [d4b_append_4]
      · simp [d4b_append_5]
  have hAn1 : ∀ l ≤ N, AnalyticOnNhd ℂ (fun w => ampTaylorCoeff (fun ε =>
      f₁ (ε, (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]))) l) U₆ :=
    fun l _ => d4b_anOn_ampTaylorCoeff hU6O hrε hf1 l
  have hAn2 : ∀ l ≤ N, AnalyticOnNhd ℂ (fun w => ampTaylorCoeff (fun ε =>
      f₂ (ε, (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]))) l) U₆ :=
    fun l _ => d4b_anOn_ampTaylorCoeff hU6O hrε hf2 l
  have hrew1 : ∀ l ≤ N, (fun x : MPt => jetCoeff N (jetTrunc N (fun ε => f₁ (ε, (x, q)))) l) =
      (fun u : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
        f₁ (ε, (fun idx => (w₀ + u) (Fin.castAdd 2 (finProdFinEquiv idx)), ![(w₀ + u) 4, (w₀ + u) 5]))) l) ∘ emb := fun l hl => by
    funext x; dsimp only [Function.comp_apply]; rw [hpair_eq, hTrunc N _ l]; simp [hl]
  have hrew2 : ∀ l ≤ N, (fun x : MPt => jetCoeff N (jetTrunc N (fun ε => f₂ (ε, (x, q)))) l) =
      (fun u : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
        f₂ (ε, (fun idx => (w₀ + u) (Fin.castAdd 2 (finProdFinEquiv idx)), ![(w₀ + u) 4, (w₀ + u) 5]))) l) ∘ emb := fun l hl => by
    funext x; dsimp only [Function.comp_apply]; rw [hpair_eq, hTrunc N _ l]; simp [hl]
  have hadd0 : AnalyticAt ℂ (fun u : Fin 6 → ℂ => w₀ + u) 0 := d4b_an_add analyticAt_const analyticAt_id
  have hshift1 : ∀ l ≤ N, AnalyticAt ℂ (fun u : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
      f₁ (ε, (fun idx => (w₀ + u) (Fin.castAdd 2 (finProdFinEquiv idx)), ![(w₀ + u) 4, (w₀ + u) 5]))) l) 0 := fun l hl =>
    (show AnalyticAt ℂ (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
        f₁ (ε, (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]))) l) (w₀ + 0) by
      rw [add_zero]; exact hAn1 l hl w₀ hw₀U).comp hadd0
  have hshift2 : ∀ l ≤ N, AnalyticAt ℂ (fun u : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
      f₂ (ε, (fun idx => (w₀ + u) (Fin.castAdd 2 (finProdFinEquiv idx)), ![(w₀ + u) 4, (w₀ + u) 5]))) l) 0 := fun l hl =>
    (show AnalyticAt ℂ (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
        f₂ (ε, (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]))) l) (w₀ + 0) by
      rw [add_zero]; exact hAn2 l hl w₀ hw₀U).comp hadd0
  refine ⟨fun l hl => ?_, fun l hl m hm => ?_⟩
  · rw [hrew1 l hl, hrew2 l hl]
    have hs1 : AnalyticAt ℂ (fun u : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
        f₁ (ε, (fun idx => (w₀ + u) (Fin.castAdd 2 (finProdFinEquiv idx)), ![(w₀ + u) 4, (w₀ + u) 5]))) l) (emb 0) := by
      rw [map_zero]; exact hshift1 l hl
    have hs2 : AnalyticAt ℂ (fun u : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
        f₂ (ε, (fun idx => (w₀ + u) (Fin.castAdd 2 (finProdFinEquiv idx)), ![(w₀ + u) 4, (w₀ + u) 5]))) l) (emb 0) := by
      rw [map_zero]; exact hshift2 l hl
    exact ⟨hs1.comp (emb.analyticAt 0), hs2.comp (emb.analyticAt 0)⟩
  · rw [hrew1 l hl, hrew2 l hl,
      d4b_iteratedFDeriv_comp_clm emb (by simpa using hshift1 l hl) m,
      d4b_iteratedFDeriv_comp_clm emb (by simpa using hshift2 l hl) m, map_zero]
    have hdiff0 : iteratedFDeriv ℂ m (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
        f₁ (ε, (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) -
        f₂ (ε, (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]))) l) w₀ = 0 :=
      hCalc.2.2.2.2.2.2 6 {0, 1, 2, 3} U₆ hU6O d _ (hJet l hl) w₀ hw₀U hw₀S m hm
    have heq_sub : (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
        f₁ (ε, (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) -
        f₂ (ε, (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]))) l) =ᶠ[𝓝 w₀]
        ((fun w => ampTaylorCoeff (fun ε => f₁ (ε, (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]))) l) -
         (fun w => ampTaylorCoeff (fun ε => f₂ (ε, (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]))) l)) := by
      filter_upwards [hU6O.mem_nhds hw₀U] with w hw
      exact d4b_ampTaylorCoeff_sub_lin
        (d4b_an_slice_fst (hf1 (0, w) ⟨Metric.mem_ball_self hrε, hw⟩))
        (d4b_an_slice_fst (hf2 (0, w) ⟨Metric.mem_ball_self hrε, hw⟩)) l
    rw [(Filter.EventuallyEq.iteratedFDeriv ℂ heq_sub m).eq_of_nhds,
      iteratedFDeriv_sub_apply ((hAn1 l hl w₀ hw₀U).contDiffAt.of_le le_top) ((hAn2 l hl w₀ hw₀U).contDiffAt.of_le le_top)] at hdiff0
    have hfd_eq : iteratedFDeriv ℂ m (fun w => ampTaylorCoeff (fun ε =>
        f₁ (ε, (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]))) l) w₀ =
      iteratedFDeriv ℂ m (fun w => ampTaylorCoeff (fun ε =>
        f₂ (ε, (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]))) l) w₀ :=
      sub_eq_zero.mp hdiff0
    have htr : ∀ (g : (Fin 6 → ℂ) → ℂ), iteratedFDeriv ℂ m (fun u => g (w₀ + u)) 0 = iteratedFDeriv ℂ m g w₀ := fun g => by
      simpa using iteratedFDeriv_comp_add_left (f := g) m w₀ 0
    rw [htr (fun w => ampTaylorCoeff (fun ε => f₁ (ε, (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]))) l),
      htr (fun w => ampTaylorCoeff (fun ε => f₂ (ε, (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]))) l), hfd_eq]

private theorem d4b_compact_K6_box
    {P : ℂ × (Fin 6 → ℂ) → Prop}
    (hloc : ∀ w : Fin 6 → ℂ, (∀ k : Fin 4, w (Fin.castAdd 2 k) = 0) → ‖w 4‖ ≤ 1 → ‖w 5‖ ≤ 1 →
      ∀ᶠ u : ℂ × (Fin 6 → ℂ) in 𝓝 ((0 : ℂ), w), P u) :
    ∃ rε rPt R' : ℝ, 0 < rε ∧ 0 < rPt ∧ 1 < R' ∧
      ∀ u : ℂ × (Fin 6 → ℂ), ‖u.1‖ < rε → (∀ k : Fin 4, ‖u.2 (Fin.castAdd 2 k)‖ < rPt) →
        ‖u.2 4‖ < R' → ‖u.2 5‖ < R' → P u := by
  let K : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, w (Fin.castAdd 2 k) = 0) ∧ ‖w 4‖ ≤ 1 ∧ ‖w 5‖ ≤ 1}
  have hK_closed : IsClosed K := by
    have heq : K = (⋂ k : Fin 4, {w : Fin 6 → ℂ | w (Fin.castAdd 2 k) = 0}) ∩
        ({w : Fin 6 → ℂ | ‖w 4‖ ≤ 1} ∩ {w : Fin 6 → ℂ | ‖w 5‖ ≤ 1}) := by
      ext w; simp [K]
    rw [heq]
    exact (isClosed_iInter fun k => isClosed_eq (continuous_apply _) continuous_const).inter
      ((isClosed_le (continuous_norm.comp (continuous_apply 4)) continuous_const).inter
        (isClosed_le (continuous_norm.comp (continuous_apply 5)) continuous_const))
  have hK_comp : IsCompact K := by
    refine (isCompact_closedBall (0 : Fin 6 → ℂ) 1).of_isClosed_subset hK_closed fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    refine Fin.addCases (m := 4) (n := 2) (fun k => by simp [hw.1 k]) (fun b => ?_) j
    fin_cases b
    · exact hw.2.1
    · exact hw.2.2
  have hex : ∀ w ∈ K, ∃ ρ > (0 : ℝ), ∀ u : ℂ × (Fin 6 → ℂ), ‖u.1‖ < ρ → dist u.2 w < ρ → P u := by
    intro w hw
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hloc w hw.1 hw.2.1 hw.2.2)
    refine ⟨ρ, hρ, fun u hu1 hu2 => hball u ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [dist_zero_right] using hu1, hu2⟩
  classical
  choose ρ hρ hρP using hex
  obtain ⟨t, -, ht⟩ := hK_comp.elim_nhds_subcover (fun w => if hw : w ∈ K then ball w (ρ w hw / 2) else ∅)
    fun w hw => by simp only [hw, ↓reduceDIte]; exact Metric.ball_mem_nhds w (half_pos (hρ w hw))
  have htE : t.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; subst he
    have h0K : (0 : Fin 6 → ℂ) ∈ K := ⟨fun _ => rfl, by simp, by simp⟩
    have := ht h0K; simp at this
  let η : ℝ := t.inf' htE (fun w => if hw : w ∈ K then ρ w hw / 2 else 1)
  have hη : 0 < η := (Finset.lt_inf'_iff _).mpr fun w _ => by
    by_cases hw : w ∈ K
    · simp only [hw, ↓reduceDIte]; exact half_pos (hρ w hw)
    · simp only [hw, ↓reduceDIte]; exact zero_lt_one
  refine ⟨η, η, 1 + η, hη, hη, by linarith, fun u hu1 hux hu4 hu5 => ?_⟩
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
  let w' : Fin 6 → ℂ := Fin.append 0 ![clip (u.2 4), clip (u.2 5)]
  have hw'K : w' ∈ K := ⟨fun k => Fin.append_left _ _ k,
    by dsimp only [w']; rw [d4b_append_4]; exact (hclip _ hu4).1,
    by dsimp only [w']; rw [d4b_append_5]; exact (hclip _ hu5).1⟩
  have hdist : dist u.2 w' < η := by
    rw [dist_eq_norm, pi_norm_lt_iff hη]
    intro j
    refine Fin.addCases (m := 4) (n := 2) (fun k => by simpa [w', Fin.append_left] using hux k) (fun b => ?_) j
    fin_cases b
    · simpa [w', d4b_append_4] using (hclip _ hu4).2
    · simpa [w', d4b_append_5] using (hclip _ hu5).2
  obtain ⟨z0, hz0t, hz0m⟩ := Set.mem_iUnion₂.mp (ht hw'K)
  by_cases hz0K : z0 ∈ K
  · simp only [hz0K, ↓reduceDIte] at hz0m
    have hle : η ≤ ρ z0 hz0K / 2 := by
      simpa only [hz0K, ↓reduceDIte] using
        Finset.inf'_le (f := fun w => if hw : w ∈ K then ρ w hw / 2 else 1) hz0t
    have hu1' : ‖u.1‖ < ρ z0 hz0K := by linarith [hρ z0 hz0K]
    have hu2' : dist u.2 z0 < ρ z0 hz0K := by
      calc dist u.2 z0 ≤ dist u.2 w' + dist w' z0 := dist_triangle _ _ _
        _ < η + ρ z0 hz0K / 2 := add_lt_add hdist (Metric.mem_ball.mp hz0m)
        _ ≤ ρ z0 hz0K := by linarith
    exact hρP z0 hz0K u hu1' hu2'
  · simp only [hz0K, ↓reduceDIte] at hz0m; exact False.elim hz0m

/-! ## Section 1: Pre-evaluation direction inverse and `.graphBeforeEvaluation` -/

private theorem d4b_step1_pre_eval_graph
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hPreRead : T_6_3_actual_pre_evaluation_read_on_joint_neighborhood)
    (hLaunch0 : T_6_3_launch_label_at_mark_of_central_direction)
    {N d_gbe d_u d_Z : ℕ} (hd_u : d_u + N * (N + 1) ≤ d_Z) (hd_gbe : d_gbe + N ≤ d_u)
    (hd_gbeZ : d_gbe + N ≤ d_Z)
    (P : GenerationPresentation) (_hP : IsGenerationPresentation P) (Λ : ℂ)
    (D₁ D₂ : GenerationDomains) (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
    (normalized₁ normalized₂ : ℂ → RayTuple K5Chart) (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hDom₁ : HasCommonSkyBuffer D₁) (hDom₂ : HasCommonSkyBuffer D₂)
    (hLT₁ : IsLaunchFiniteMetricTransport N P Λ D₁ L₁ A₁)
    (hLT₂ : IsLaunchFiniteMetricTransport N P Λ D₂ L₂ A₂)
    (hCen₁ : IsActualCentralStorage D₁ (Y₁ 0) (normalized₁ 0))
    (hCen₂ : IsActualCentralStorage D₂ (Y₂ 0) (normalized₂ 0))
    (hAn₁ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₁ (fun _ => Y₁) s)
    (hAn₂ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₂ (fun _ => Y₂) s)
    (hEv₁ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ ε)) D₁ (Y₁ ε) ∧
      IsLaunchChartNormalization P D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (normalized₁ ε) ∧
      IsPrescribedAuxiliaryMetric D₁ (Y₁ ε) (L₁.metric ε) ∧
      IsStoredRayGeometry D₁ (Y₁ ε) (normalized₁ ε) ∧
      IsLaunchFreshStoredOptics P D₁ (Y₁ ε) (normalized₁ ε) (L₁.metric ε) ∧
      IsActualCentralStorage D₁ (Y₁ ε) (normalized₁ ε) ∧
      IsPushedForwardSkies D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (normalized₁ ε) ∧
      IsConjugateNormalizedOverlaps D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (normalized₁ ε) ∧
      CentralDirectionStorage (Y₁ ε) ∧ CentralHitTimeStorage D₁ (Y₁ ε))
    (hEv₂ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
      IsLaunchChartNormalization P D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (normalized₂ ε) ∧
      IsPrescribedAuxiliaryMetric D₂ (Y₂ ε) (L₂.metric ε) ∧
      IsStoredRayGeometry D₂ (Y₂ ε) (normalized₂ ε) ∧
      IsLaunchFreshStoredOptics P D₂ (Y₂ ε) (normalized₂ ε) (L₂.metric ε) ∧
      IsActualCentralStorage D₂ (Y₂ ε) (normalized₂ ε) ∧
      IsPushedForwardSkies D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (normalized₂ ε) ∧
      IsConjugateNormalizedOverlaps D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (normalized₂ ε) ∧
      CentralDirectionStorage (Y₂ ε) ∧ CentralHitTimeStorage D₂ (Y₂ ε))
    {rε_m δ_m R_m : ℝ} (hrε_m : 0 < rε_m) (hδ_m : 0 < δ_m) (h1R_m : 1 < R_m)
    (hJtilde : ∀ i (q : Fin 5),
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i true (generationFlatToPhysical u.2) q)
        (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i true (generationFlatToPhysical u.2) q)
        (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      (∀ z ∈ k5Tube δ_m R_m,
        storedMoser (Y₁ 0) i true (generationFlatToPhysical z) q = z q ∧
        storedMoser (Y₂ 0) i true (generationFlatToPhysical z) q = z q) ∧
      D4bJetEq k5NormalIdx (k5Tube δ_m R_m) N (d_Z + N)
        (fun u => storedMoser (Y₁ u.1) i true (generationFlatToPhysical u.2) q)
        (fun u => storedMoser (Y₂ u.1) i true (generationFlatToPhysical u.2) q))
    {rε_s rPt_s R_z : ℝ} (hrε_s : 0 < rε_s) (hrPt_s : 0 < rPt_s) (h1R_z : 1 < R_z)
    (hSkyB : ∀ (i : K5Chart) (q : Fin 5),
      let U₆s : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        (skyBranch (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (u.2 4, u.2 5)).1 q)
        (ball 0 rε_s ×ˢ U₆s) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        (skyBranch (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (u.2 4, u.2 5)).1 q)
        (ball 0 rε_s ×ˢ U₆s) ∧
      (∀ w ∈ U₆s,
        (skyBranch (A₁.frame 0) (A₁.geodesic 0) A₁.timeRadius A₁.chartRadius
          (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (w 4, w 5)).1 q =
        (skyBranch (A₂.frame 0) (A₂.geodesic 0) A₂.timeRadius A₂.chartRadius
          (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (w 4, w 5)).1 q) ∧
      (∀ w ∈ U₆s, (∀ k : Fin 4, w (Fin.castAdd 2 k) = 0) →
        (skyBranch (A₁.frame 0) (A₁.geodesic 0) A₁.timeRadius A₁.chartRadius
          (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (w 4, w 5)).1 q =
        (![0, 0, 0, w 4, w 5] : P9Pt) q) ∧
      D4bJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆s N (d_Z + N)
        (fun u => (skyBranch (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (u.2 4, u.2 5)).1 q)
        (fun u => (skyBranch (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (u.2 4, u.2 5)).1 q)) :
    ∃ rε rPt R' : ℝ, 0 < rε ∧ 0 < rPt ∧ 1 < R' ∧
      rPt ≤ min D₁.pointRadius D₂.pointRadius ∧
      R' ≤ min D₁.directionRadius D₂.directionRadius ∧
      let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}
      ∀ i : K5Chart,
        (∀ s : Fin 2,
          AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
            preEvaluationOldAngle (Y₁ u.1) i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5] s)
            (ball 0 rε ×ˢ U₆) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
            preEvaluationOldAngle (Y₂ u.1) i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5] s)
            (ball 0 rε ×ˢ U₆) ∧
          (∀ w ∈ U₆,
            preEvaluationOldAngle (Y₁ 0) i (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5] s =
            preEvaluationOldAngle (Y₂ 0) i (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5] s) ∧
          D4bJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N d_u
            (fun u => preEvaluationOldAngle (Y₁ u.1) i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5] s)
            (fun u => preEvaluationOldAngle (Y₂ u.1) i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5] s)) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
          Y₁ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
          (ball 0 rε ×ˢ U₆) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
          Y₂ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
          (ball 0 rε ×ˢ U₆) ∧
        (∀ w ∈ U₆,
          Y₁ 0 (.graphBeforeEvaluation i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]) =
          Y₂ 0 (.graphBeforeEvaluation i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) ∧
        D4bJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆ N d_gbe
          (fun u => Y₁ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
          (fun u => Y₂ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) := by
  let S6 : Finset (Fin 6) := {0, 1, 2, 3}
  let U₆s : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
  have hU₆sO : IsOpen U₆s := d4b_isOpen_U6 rPt_s R_z
  have hToFrom : ∀ w : P9Pt, generationFlatToPhysical (generationFlatFromPhysical w) = w := fun w => by
    ext k; fin_cases k <;> simp [generationFlatToPhysical, generationFlatFromPhysical]
  have hFromSky : ∀ a b : ℂ, generationFlatFromPhysical ![0, 0, 0, a, b] = ![0, 0, -a, 0, -b] := fun a b => by
    ext k; fin_cases k <;> simp [generationFlatFromPhysical]
  -- Define `H_k` (skyBranch) and `Z_k = storedMoser true ∘ H_k` on a common box around `K₆`
  let H₁ : K5Chart → ℂ × (Fin 6 → ℂ) → P9Pt := fun i u =>
    (skyBranch (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius
      (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (u.2 4, u.2 5)).1
  let H₂ : K5Chart → ℂ × (Fin 6 → ℂ) → P9Pt := fun i u =>
    (skyBranch (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius
      (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (u.2 4, u.2 5)).1
  let φ₁ : K5Chart → ℂ × (Fin 6 → ℂ) → P9Pt := fun i u => generationFlatFromPhysical (H₁ i u)
  let φ₂ : K5Chart → ℂ × (Fin 6 → ℂ) → P9Pt := fun i u => generationFlatFromPhysical (H₂ i u)
  let Z₁ : K5Chart → ℂ × (Fin 6 → ℂ) → P9Pt := fun i u => storedMoser (Y₁ u.1) i true (H₁ i u)
  let Z₂ : K5Chart → ℂ × (Fin 6 → ℂ) → P9Pt := fun i u => storedMoser (Y₂ u.1) i true (H₂ i u)
  -- Step 1A: Shrink box `(rε₁, rPt₁, R₁)` so `φ_k i u ∈ k5Tube δ_m R_m` for all `i`
  have hZbox : ∃ rε₁ rPt₁ R₁ : ℝ, 0 < rε₁ ∧ 0 < rPt₁ ∧ 1 < R₁ ∧
      rε₁ ≤ min rε_m rε_s ∧ rPt₁ ≤ rPt_s ∧ R₁ ≤ R_z ∧
      let U₆₁ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₁) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁}
      ∀ i : K5Chart,
        (∀ u ∈ ball (0 : ℂ) rε₁ ×ˢ U₆₁, φ₁ i u ∈ k5Tube δ_m R_m ∧ φ₂ i u ∈ k5Tube δ_m R_m) := by
    have hloc : ∀ w : Fin 6 → ℂ, (∀ k : Fin 4, w (Fin.castAdd 2 k) = 0) → ‖w 4‖ ≤ 1 → ‖w 5‖ ≤ 1 →
        ∀ᶠ u : ℂ × (Fin 6 → ℂ) in 𝓝 ((0 : ℂ), w),
          u.1 ∈ ball (0 : ℂ) (min rε_m rε_s) ∧ u.2 ∈ U₆s ∧
          ∀ i : K5Chart, φ₁ i u ∈ k5Tube δ_m R_m ∧ φ₂ i u ∈ k5Tube δ_m R_m := by
      intro w hwx hw4 hw5
      have hwUs : w ∈ U₆s := ⟨fun k => by simp [hwx k, hrPt_s], lt_of_le_of_lt hw4 h1R_z, lt_of_le_of_lt hw5 h1R_z⟩
      have hφ_in : ∀ i : K5Chart, ∀ᶠ u : ℂ × (Fin 6 → ℂ) in 𝓝 ((0 : ℂ), w),
          φ₁ i u ∈ k5Tube δ_m R_m ∧ φ₂ i u ∈ k5Tube δ_m R_m := fun i => by
        have hH1_0 : H₁ i (0, w) = ![0, 0, 0, w 4, w 5] := by ext q; exact (hSkyB i q).2.2.2.1 w hwUs hwx
        have hH2_0 : H₂ i (0, w) = ![0, 0, 0, w 4, w 5] := by
          ext q; dsimp only [H₂]; rw [← (hSkyB i q).2.2.1 w hwUs, (hSkyB i q).2.2.2.1 w hwUs hwx]
        have hφ_mem : ![0, 0, -w 4, 0, -w 5] ∈ k5Tube δ_m R_m :=
          ⟨by simpa using hδ_m, by simpa using hδ_m, by simpa using hδ_m,
           by simpa using lt_of_le_of_lt hw4 h1R_m, by simpa using lt_of_le_of_lt hw5 h1R_m⟩
        have hAnφ1 : AnalyticAt ℂ (φ₁ i) (0, w) := d4b_an_pi fun k => by
          have ha : ∀ q : Fin 5, AnalyticAt ℂ (fun u => H₁ i u q) (0, w) :=
            fun q => (hSkyB i q).1 (0, w) ⟨Metric.mem_ball_self hrε_s, hwUs⟩
          fin_cases k
          · exact d4b_an_sub (ha 2) (d4b_an_mul (ha 4) (ha 0))
          · exact ha 1
          · exact d4b_an_neg (ha 3)
          · exact d4b_an_neg (ha 0)
          · exact d4b_an_neg (ha 4)
        have hAnφ2 : AnalyticAt ℂ (φ₂ i) (0, w) := d4b_an_pi fun k => by
          have ha : ∀ q : Fin 5, AnalyticAt ℂ (fun u => H₂ i u q) (0, w) :=
            fun q => (hSkyB i q).2.1 (0, w) ⟨Metric.mem_ball_self hrε_s, hwUs⟩
          fin_cases k
          · exact d4b_an_sub (ha 2) (d4b_an_mul (ha 4) (ha 0))
          · exact ha 1
          · exact d4b_an_neg (ha 3)
          · exact d4b_an_neg (ha 0)
          · exact d4b_an_neg (ha 4)
        have h1 := hAnφ1.continuousAt.preimage_mem_nhds
          ((d4b_isOpen_k5Tube δ_m R_m).mem_nhds (by show generationFlatFromPhysical (H₁ i (0, w)) ∈ _; rw [hH1_0, hFromSky]; exact hφ_mem))
        have h2 := hAnφ2.continuousAt.preimage_mem_nhds
          ((d4b_isOpen_k5Tube δ_m R_m).mem_nhds (by show generationFlatFromPhysical (H₂ i (0, w)) ∈ _; rw [hH2_0, hFromSky]; exact hφ_mem))
        exact Filter.inter_mem h1 h2
      have hall := Filter.eventually_all.mpr hφ_in
      filter_upwards [(isOpen_ball.prod hU₆sO).mem_nhds ⟨Metric.mem_ball_self (lt_min hrε_m hrε_s), hwUs⟩, hall]
        with u hu hφ
      exact ⟨hu.1, hu.2, hφ⟩
    obtain ⟨rε₀, rPt₀, R₀, hrε₀, hrPt₀, h1R₀, hP₀⟩ := d4b_compact_K6_box hloc
    let rε₁ := min rε₀ (min rε_m rε_s)
    let rPt₁ := min rPt₀ rPt_s
    let R₁ := min R₀ R_z
    refine ⟨rε₁, rPt₁, R₁, lt_min hrε₀ (lt_min hrε_m hrε_s), lt_min hrPt₀ hrPt_s, lt_min h1R₀ h1R_z,
      min_le_right _ _, min_le_right _ _, min_le_right _ _, fun i u hu => ?_⟩
    exact (hP₀ u (lt_of_lt_of_le (show ‖u.1‖ < rε₁ by simpa [Metric.mem_ball, dist_zero_right] using hu.1) (min_le_left _ _))
      (fun k => lt_of_lt_of_le (hu.2.1 k) (min_le_left _ _))
      (lt_of_lt_of_le hu.2.2.1 (min_le_left _ _))
      (lt_of_lt_of_le hu.2.2.2 (min_le_left _ _))).2.2 i
  obtain ⟨rε₁, rPt₁, R₁, hrε₁, hrPt₁, h1R₁, hrε₁_le, hrPt₁_le, hR₁_le, hφ_tube⟩ := hZbox
  let U₆₁ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₁) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁}
  have hU₆₁O : IsOpen U₆₁ := d4b_isOpen_U6 rPt₁ R₁
  have hU₆₁_sub : U₆₁ ⊆ U₆s := fun w hw =>
    ⟨fun k => lt_of_lt_of_le (hw.1 k) hrPt₁_le, lt_of_lt_of_le hw.2.1 hR₁_le, lt_of_lt_of_le hw.2.2 hR₁_le⟩
  -- Propagate `(N, d_Z)` jets to `Z₁, Z₂` on `ball 0 rε₁ ×ˢ U₆₁` via Engine Clause 3b
  have hZ_props : ∀ i : K5Chart, ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u => Z₁ i u q) (ball 0 rε₁ ×ˢ U₆₁) ∧
      AnalyticOnNhd ℂ (fun u => Z₂ i u q) (ball 0 rε₁ ×ˢ U₆₁) ∧
      (∀ w ∈ U₆₁, Z₁ i (0, w) q = Z₂ i (0, w) q) ∧
      (∀ w ∈ U₆₁, (∀ k : Fin 4, w (Fin.castAdd 2 k) = 0) → Z₁ i (0, w) q = (![0, 0, -w 4, 0, -w 5] : P9Pt) q) ∧
      D4bJetEq S6 U₆₁ N d_Z (fun u => Z₁ i u q) (fun u => Z₂ i u q) := by
    intro i q
    have hφ_an : ∀ k : Fin 5, AnalyticOnNhd ℂ (fun u => φ₁ i u k) (ball 0 rε₁ ×ˢ U₆₁) ∧
        AnalyticOnNhd ℂ (fun u => φ₂ i u k) (ball 0 rε₁ ×ˢ U₆₁) := fun k => by
      have ha1 : ∀ s : Fin 5, AnalyticOnNhd ℂ (fun u => H₁ i u s) (ball 0 rε₁ ×ˢ U₆₁) := fun s u hu =>
        (hSkyB i s).1 u ⟨Metric.ball_subset_ball (le_trans hrε₁_le (min_le_right _ _)) hu.1, hU₆₁_sub hu.2⟩
      have ha2 : ∀ s : Fin 5, AnalyticOnNhd ℂ (fun u => H₂ i u s) (ball 0 rε₁ ×ˢ U₆₁) := fun s u hu =>
        (hSkyB i s).2.1 u ⟨Metric.ball_subset_ball (le_trans hrε₁_le (min_le_right _ _)) hu.1, hU₆₁_sub hu.2⟩
      fin_cases k
      · exact ⟨fun u hu => d4b_an_sub (ha1 2 u hu) (d4b_an_mul (ha1 4 u hu) (ha1 0 u hu)),
          fun u hu => d4b_an_sub (ha2 2 u hu) (d4b_an_mul (ha2 4 u hu) (ha2 0 u hu))⟩
      · exact ⟨ha1 1, ha2 1⟩
      · exact ⟨fun u hu => d4b_an_neg (ha1 3 u hu), fun u hu => d4b_an_neg (ha2 3 u hu)⟩
      · exact ⟨fun u hu => d4b_an_neg (ha1 0 u hu), fun u hu => d4b_an_neg (ha2 0 u hu)⟩
      · exact ⟨fun u hu => d4b_an_neg (ha1 4 u hu), fun u hu => d4b_an_neg (ha2 4 u hu)⟩
    have hφ_jet : ∀ k : Fin 5, D4bJetEq S6 U₆₁ N (d_Z + N) (fun u => φ₁ i u k) (fun u => φ₂ i u k) := fun k => by
      have hH_an1 : ∀ s, AnalyticOnNhd ℂ (fun u => H₁ i u s) (ball 0 rε₁ ×ˢ U₆₁) := fun s u hu =>
        (hSkyB i s).1 u ⟨Metric.ball_subset_ball (le_trans hrε₁_le (min_le_right _ _)) hu.1, hU₆₁_sub hu.2⟩
      have hH_an2 : ∀ s, AnalyticOnNhd ℂ (fun u => H₂ i u s) (ball 0 rε₁ ×ˢ U₆₁) := fun s u hu =>
        (hSkyB i s).2.1 u ⟨Metric.ball_subset_ball (le_trans hrε₁_le (min_le_right _ _)) hu.1, hU₆₁_sub hu.2⟩
      have hH_j : ∀ s, D4bJetEq S6 U₆₁ N (d_Z + N) (fun u => H₁ i u s) (fun u => H₂ i u s) := fun s =>
        d4b_jet_restrict hId hU₆sO hU₆₁O hU₆₁_sub (hSkyB i s).2.2.2.2
      have halg := (hEng.1 6 S6 U₆₁ rε₁ N (d_Z + N) hU₆₁O hrε₁).1
      fin_cases k
      · have hmul := (halg _ _ _ _ (hH_an1 4) (hH_an2 4) (hH_an1 0) (hH_an2 0) (hH_j 4) (hH_j 0)).2.2
        exact (halg _ _ _ _ (hH_an1 2) (hH_an2 2)
          (fun u hu => d4b_an_mul (hH_an1 4 u hu) (hH_an1 0 u hu))
          (fun u hu => d4b_an_mul (hH_an2 4 u hu) (hH_an2 0 u hu)) (hH_j 2) hmul).2.1
      · exact hH_j 1
      · have h0j : D4bJetEq S6 U₆₁ N (d_Z + N) (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) :=
          fun l _ => by simpa [ampTaylorCoeff] using d4b_ideal_zero hU₆₁O _
        have hsub := (halg _ _ _ _ analyticOnNhd_const analyticOnNhd_const (hH_an1 3) (hH_an2 3) h0j (hH_j 3)).2.1
        intro l hl; refine (hId 6 S6 U₆₁ hU₆₁O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hsub l hl) fun w _ => by
          congr 1; funext ε; simp [φ₁, φ₂, generationFlatFromPhysical]
      · have h0j : D4bJetEq S6 U₆₁ N (d_Z + N) (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) :=
          fun l _ => by simpa [ampTaylorCoeff] using d4b_ideal_zero hU₆₁O _
        have hsub := (halg _ _ _ _ analyticOnNhd_const analyticOnNhd_const (hH_an1 0) (hH_an2 0) h0j (hH_j 0)).2.1
        intro l hl; refine (hId 6 S6 U₆₁ hU₆₁O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hsub l hl) fun w _ => by
          congr 1; funext ε; simp [φ₁, φ₂, generationFlatFromPhysical]
      · have h0j : D4bJetEq S6 U₆₁ N (d_Z + N) (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) :=
          fun l _ => by simpa [ampTaylorCoeff] using d4b_ideal_zero hU₆₁O _
        have hsub := (halg _ _ _ _ analyticOnNhd_const analyticOnNhd_const (hH_an1 4) (hH_an2 4) h0j (hH_j 4)).2.1
        intro l hl; refine (hId 6 S6 U₆₁ hU₆₁O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hsub l hl) fun w _ => by
          congr 1; funext ε; simp [φ₁, φ₂, generationFlatFromPhysical]
    have hφ0_eq : ∀ w ∈ U₆₁, φ₁ i (0, w) = φ₂ i (0, w) := fun w hw => by
      dsimp only [φ₁, φ₂]; congr 1; ext s; exact (hSkyB i s).2.2.1 w (hU₆₁_sub hw)
    have hφ0_sky : ∀ w ∈ U₆₁, (∀ s ∈ S6, w s = 0) → ∀ j ∈ k5NormalIdx, φ₁ i (0, w) j = 0 := fun w hw hw0 j hj => by
      have hwx : ∀ k : Fin 4, w (Fin.castAdd 2 k) = 0 := fun k => hw0 (Fin.castAdd 2 k) (by fin_cases k <;> decide)
      have hH0 : H₁ i (0, w) = ![0, 0, 0, w 4, w 5] := by ext s; exact (hSkyB i s).2.2.2.1 w (hU₆₁_sub hw) hwx
      dsimp only [φ₁]; rw [hH0, hFromSky]
      fin_cases j <;> simp [k5NormalIdx] at hj ⊢
    have hZ_eq1 : ∀ u, Z₁ i u q = storedMoser (Y₁ u.1) i true (generationFlatToPhysical (φ₁ i u)) q :=
      fun u => by dsimp only [Z₁, φ₁]; rw [hToFrom]
    have hZ_eq2 : ∀ u, Z₂ i u q = storedMoser (Y₂ u.1) i true (generationFlatToPhysical (φ₂ i u)) q :=
      fun u => by dsimp only [Z₂, φ₂]; rw [hToFrom]
    have hcomp := hEng.2.2.1.2 6 5 S6 k5NormalIdx U₆₁ (k5Tube δ_m R_m) rε₁ N (d_Z + N)
      (φ₁ i) (φ₂ i)
      (fun u => storedMoser (Y₁ u.1) i true (generationFlatToPhysical u.2) q)
      (fun u => storedMoser (Y₂ u.1) i true (generationFlatToPhysical u.2) q)
      hU₆₁O (d4b_isOpen_k5Tube δ_m R_m) hrε₁ (Nat.le_add_left N d_Z)
      (fun k => (hφ_an k).1) (fun k => (hφ_an k).2) (hφ_tube i) hφ0_eq hφ0_sky hφ_jet
      (fun u hu => (hJtilde i q).1 u ⟨Metric.ball_subset_ball (le_trans hrε₁_le (min_le_left _ _)) hu.1, hu.2⟩)
      (fun u hu => (hJtilde i q).2.1 u ⟨Metric.ball_subset_ball (le_trans hrε₁_le (min_le_left _ _)) hu.1, hu.2⟩)
      (hJtilde i q).2.2.2
    rw [Nat.add_sub_cancel] at hcomp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      simp_rw [hZ_eq1]
      exact d4b_an_comp_of (analyticAt_fst.prod (d4b_an_pi fun k => (hφ_an k).1 u hu))
        ((hJtilde i q).1 (u.1, φ₁ i u) ⟨Metric.ball_subset_ball (le_trans hrε₁_le (min_le_left _ _)) hu.1, (hφ_tube i u hu).1⟩)
    · intro u hu
      simp_rw [hZ_eq2]
      exact d4b_an_comp_of (analyticAt_fst.prod (d4b_an_pi fun k => (hφ_an k).2 u hu))
        ((hJtilde i q).2.1 (u.1, φ₂ i u) ⟨Metric.ball_subset_ball (le_trans hrε₁_le (min_le_left _ _)) hu.1, (hφ_tube i u hu).2⟩)
    · intro w hw
      rw [hZ_eq1, hZ_eq2,
        ((hJtilde i q).2.2.1 (φ₁ i (0, w)) (hφ_tube i (0, w) ⟨Metric.mem_ball_self hrε₁, hw⟩).1).1,
        ((hJtilde i q).2.2.1 (φ₂ i (0, w)) (hφ_tube i (0, w) ⟨Metric.mem_ball_self hrε₁, hw⟩).2).2,
        hφ0_eq w hw]
    · intro w hw hwx
      rw [hZ_eq1, ((hJtilde i q).2.2.1 (φ₁ i (0, w)) (hφ_tube i (0, w) ⟨Metric.mem_ball_self hrε₁, hw⟩).1).1]
      have hH0 : H₁ i (0, w) = ![0, 0, 0, w 4, w 5] := by ext s; exact (hSkyB i s).2.2.2.1 w (hU₆₁_sub hw) hwx
      dsimp only [φ₁]; rw [hH0, hFromSky]
    · simpa only [hZ_eq1, hZ_eq2] using hcomp
  -- Step 1B: Pre-evaluation old angle `u_k` via `T_6_3_actual_pre_evaluation_read_on_joint_neighborhood` + Engine Clause 4
  have hEv1_0 := hEv₁.self_of_nhds
  have hEv2_0 := hEv₂.self_of_nhds
  have hLT1_0 := hLT₁.1.self_of_nhds
  have hLT2_0 := hLT₂.1.self_of_nhds
  have hLaunch1_0 : ∀ i (q : K5Dir), ‖q‖ < D₁.directionRadius → generationLaunchLabel (Y₁ 0) i 0 q = (q 0, q 1) :=
    hLaunch0 P D₁ Y₁ (normalized₁ 0) 0 (L₁.metric 0) (A₁.frame 0) (A₁.geodesic 0) (A₁.parallelTractor 0)
      A₁.ambientRadius A₁.chartRadius A₁.velocityBound A₁.timeRadius
      hLT1_0.1 hLT1_0.2.2 hDom₁
      (by simpa [generationPhysicalRay] using hEv1_0.2.1)
      hCen₁ hEv1_0.2.2.2.1 hAn₁ hEv1_0.2.2.2.2.2.2.2.2.1
  have hLaunch2_0 : ∀ i (q : K5Dir), ‖q‖ < D₂.directionRadius → generationLaunchLabel (Y₂ 0) i 0 q = (q 0, q 1) :=
    hLaunch0 P D₂ Y₂ (normalized₂ 0) 0 (L₂.metric 0) (A₂.frame 0) (A₂.geodesic 0) (A₂.parallelTractor 0)
      A₂.ambientRadius A₂.chartRadius A₂.velocityBound A₂.timeRadius
      hLT2_0.1 hLT2_0.2.2 hDom₂
      (by simpa [generationPhysicalRay] using hEv2_0.2.1)
      hCen₂ hEv2_0.2.2.2.1 hAn₂ hEv2_0.2.2.2.2.2.2.2.2.1
  have hu0_val : ∀ i (q : K5Dir), ‖q‖ ≤ 1 →
      preEvaluationOldAngle (Y₁ 0) i 0 q = ![-q 0, -q 1] ∧
      preEvaluationOldAngle (Y₂ 0) i 0 q = ![-q 0, -q 1] := by
    intro i q hq
    have h1 := hLaunch1_0 i q (lt_of_le_of_lt hq hDom₁.2.1)
    have h2 := hLaunch2_0 i q (lt_of_le_of_lt hq hDom₂.2.1)
    constructor <;> (ext s; fin_cases s)
    · have := congrArg Prod.fst h1; simp only [generationLaunchLabel, neg_eq_iff_eq_neg] at this
      simp [preEvaluationOldAngle, hCen₁.1, this]
    · have := congrArg Prod.snd h1; simp only [generationLaunchLabel, neg_eq_iff_eq_neg] at this
      simp [preEvaluationOldAngle, hCen₁.1, this]
    · have := congrArg Prod.fst h2; simp only [generationLaunchLabel, neg_eq_iff_eq_neg] at this
      simp [preEvaluationOldAngle, hCen₂.1, this]
    · have := congrArg Prod.snd h2; simp only [generationLaunchLabel, neg_eq_iff_eq_neg] at this
      simp [preEvaluationOldAngle, hCen₂.1, this]
  let u₁ : K5Chart → ℂ × (Fin 6 → ℂ) → K5Dir := fun i u =>
    preEvaluationOldAngle (Y₁ u.1) i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]
  let u₂ : K5Chart → ℂ × (Fin 6 → ℂ) → K5Dir := fun i u =>
    preEvaluationOldAngle (Y₂ u.1) i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]
  -- Build the 2-component implicit map `F_k i (ε, v)` where `v = Fin.append w y` (`v : Fin 8 → ℂ`)
  let projXU : (Fin 8 → ℂ) → (Fin 6 → ℂ) := fun v =>
    Fin.append (fun k : Fin 4 => v (Fin.castAdd 4 k)) ![v 6, v 7]
  have hprojXU_cast : ∀ (w : Fin 6 → ℂ) (y : K5Dir) (k : Fin 4),
      projXU (Fin.append w y) (Fin.castAdd 2 k) = w (Fin.castAdd 2 k) := fun w y k => by
    dsimp only [projXU]; rw [Fin.append_left]
    exact Fin.append_left w y (Fin.castAdd 2 k)
  have hprojXU_4 : ∀ (w : Fin 6 → ℂ) (y : K5Dir), projXU (Fin.append w y) 4 = y 0 := fun w y => by
    dsimp only [projXU]; rw [d4b_append_4]; exact Fin.append_right w y (0 : Fin 2)
  have hprojXU_5 : ∀ (w : Fin 6 → ℂ) (y : K5Dir), projXU (Fin.append w y) 5 = y 1 := fun w y => by
    dsimp only [projXU]; rw [d4b_append_5]; exact Fin.append_right w y (1 : Fin 2)
  have hprojXU_an : ∀ (v : Fin 8 → ℂ), AnalyticAt ℂ projXU v := fun v => d4b_an_pi fun j =>
    Fin.addCases (m := 4) (n := 2)
      (fun k => by simp only [projXU, Fin.append_left]; exact d4b_an_proj (Fin.castAdd 4 k) v)
      (fun b => by
        simp only [projXU, Fin.append_right]
        fin_cases b
        · exact d4b_an_proj 6 v
        · exact d4b_an_proj 7 v) j
  have hpx_cont8 : Continuous projXU := continuous_pi fun j => Fin.addCases (m := 4) (n := 2)
    (fun k => by simp only [projXU, Fin.append_left]; exact continuous_apply _)
    (fun b => by simp only [projXU, Fin.append_right]; fin_cases b <;> exact continuous_apply _) j
  let F₁ : K5Chart → ℂ × (Fin 8 → ℂ) → K5Dir := fun i p =>
    ![Z₁ i (p.1, projXU p.2) 2 - p.2 4, Z₁ i (p.1, projXU p.2) 4 - p.2 5]
  let F₂ : K5Chart → ℂ × (Fin 8 → ℂ) → K5Dir := fun i p =>
    ![Z₂ i (p.1, projXU p.2) 2 - p.2 4, Z₂ i (p.1, projXU p.2) 4 - p.2 5]
  -- Shrink to a uniform box `ball 0 rε ×ˢ U₆` around `K₆` where all pre-evaluation laws, `u₁ 0 = u₂ 0`, and `det ≠ 0` hold
  have hMainBox : ∃ rε rPt R' : ℝ, 0 < rε ∧ 0 < rPt ∧ 1 < R' ∧
      rε ≤ rε₁ ∧ rPt ≤ min rPt₁ (min D₁.pointRadius D₂.pointRadius) ∧
      R' ≤ min R₁ (min D₁.directionRadius D₂.directionRadius) ∧
      let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}
      ∀ i : K5Chart,
        (∀ s : Fin 2, AnalyticOnNhd ℂ (fun u => u₁ i u s) (ball 0 rε ×ˢ U₆) ∧
          AnalyticOnNhd ℂ (fun u => u₂ i u s) (ball 0 rε ×ˢ U₆)) ∧
        (∀ u ∈ ball (0 : ℂ) rε ×ˢ U₆,
          projXU (Fin.append u.2 (u₁ i u)) ∈ U₆₁ ∧ projXU (Fin.append u.2 (u₂ i u)) ∈ U₆₁ ∧
          F₁ i (u.1, Fin.append u.2 (u₁ i u)) = 0 ∧ F₂ i (u.1, Fin.append u.2 (u₂ i u)) = 0 ∧
          Y₁ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]) =
            k5GraphU (Z₁ i (u.1, projXU (Fin.append u.2 (u₁ i u)))) ∧
          Y₂ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]) =
            k5GraphU (Z₂ i (u.1, projXU (Fin.append u.2 (u₂ i u))))) ∧
        (∀ w ∈ U₆, u₁ i (0, w) = u₂ i (0, w)) ∧
        (∀ w ∈ U₆, (Matrix.of fun (a b : Fin 2) =>
          k5PD (Fin.natAdd 6 b) (fun v => F₁ i (0, v) a) (Fin.append w (u₁ i (0, w)))).det ≠ 0) := by
    have hloc : ∀ w : Fin 6 → ℂ, (∀ k : Fin 4, w (Fin.castAdd 2 k) = 0) → ‖w 4‖ ≤ 1 → ‖w 5‖ ≤ 1 →
        ∀ᶠ u : ℂ × (Fin 6 → ℂ) in 𝓝 ((0 : ℂ), w),
          ∀ i : K5Chart,
            AnalyticAt ℂ (u₁ i) u ∧ AnalyticAt ℂ (u₂ i) u ∧
            projXU (Fin.append u.2 (u₁ i u)) ∈ U₆₁ ∧ projXU (Fin.append u.2 (u₂ i u)) ∈ U₆₁ ∧
            F₁ i (u.1, Fin.append u.2 (u₁ i u)) = 0 ∧ F₂ i (u.1, Fin.append u.2 (u₂ i u)) = 0 ∧
            Y₁ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]) =
              k5GraphU (Z₁ i (u.1, projXU (Fin.append u.2 (u₁ i u)))) ∧
            Y₂ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]) =
              k5GraphU (Z₂ i (u.1, projXU (Fin.append u.2 (u₂ i u)))) ∧
            u₁ i (0, u.2) = u₂ i (0, u.2) ∧
            (Matrix.of fun (a b : Fin 2) =>
              k5PD (Fin.natAdd 6 b) (fun v => F₁ i (0, v) a) (Fin.append u.2 (u₁ i (0, u.2)))).det ≠ 0 := by
      intro w hwx hw4 hw5
      refine Filter.eventually_all.mpr fun i => ?_
      let q : K5Dir := ![w 4, w 5]
      have hq : ‖q‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro s; fin_cases s <;> simpa [q]
      have hu_lt1 : ‖preEvaluationOldAngle (Y₁ 0) i 0 q‖ < 5 / 4 := by
        rw [(hu0_val i q hq).1]
        have hnorm : ‖(![-q 0, -q 1] : K5Dir)‖ ≤ 1 := by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro s; fin_cases s <;> simpa [q]
        linarith
      have hu_lt2 : ‖preEvaluationOldAngle (Y₂ 0) i 0 q‖ < 5 / 4 := by
        rw [(hu0_val i q hq).2]
        have hnorm : ‖(![-q 0, -q 1] : K5Dir)‖ ≤ 1 := by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro s; fin_cases s <;> simpa [q]
        linarith
      have hpr1 := hPreRead Set.univ (0 : GenerationParam 0) trivial 0 le_rfl (fun _ => Y₁) P (fun ε => ε * Λ)
        L₁.metric A₁.frame A₁.geodesic A₁.parallelTractor A₁.ambientRadius A₁.chartRadius A₁.velocityBound A₁.timeRadius
        D₁ normalized₁ hDom₁ hAn₁ hCen₁
        (hLT₁.1.mono fun ε h => ⟨h.1, h.2.2⟩) (hEv₁.mono fun ε h => h.2.1) i q hq hu_lt1
      have hpr2 := hPreRead Set.univ (0 : GenerationParam 0) trivial 0 le_rfl (fun _ => Y₂) P (fun ε => ε * Λ)
        L₂.metric A₂.frame A₂.geodesic A₂.parallelTractor A₂.ambientRadius A₂.chartRadius A₂.velocityBound A₂.timeRadius
        D₂ normalized₂ hDom₂ hAn₂ hCen₂
        (hLT₂.1.mono fun ε h => ⟨h.1, h.2.2⟩) (hEv₂.mono fun ε h => h.2.1) i q hq hu_lt2
      -- Coordinate bridge `ℂ × (Fin 6 → ℂ) → ℂ × (MPt × K5Dir)`
      let emb6 : ℂ × (Fin 6 → ℂ) →L[ℂ] ℂ × (MPt × K5Dir) :=
        (ContinuousLinearMap.fst ℂ ℂ (Fin 6 → ℂ)).prod
          ((ContinuousLinearMap.pi fun idx : Index =>
            (ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd 2 (finProdFinEquiv idx))).comp
              (ContinuousLinearMap.snd ℂ ℂ (Fin 6 → ℂ))).prod
          (ContinuousLinearMap.pi fun s : Fin 2 =>
            (ContinuousLinearMap.proj (R := ℂ) (Fin.natAdd 4 s)).comp
              (ContinuousLinearMap.snd ℂ ℂ (Fin 6 → ℂ))))
      have hemb6_0 : emb6 (0, w) = ((0 : ℂ), (0 : MPt), q) := by
        apply Prod.ext; rfl; apply Prod.ext
        · ext idx; simp [emb6, hwx]
        · ext s; fin_cases s <;> rfl
      have hemb6_u : ∀ u : ℂ × (Fin 6 → ℂ),
          emb6 u = (u.1, (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) := fun u => by
        apply Prod.ext; rfl; apply Prod.ext
        · ext idx; rfl
        · ext s; fin_cases s <;> rfl
      have han_u1 : AnalyticAt ℂ (u₁ i) (0, w) :=
        (d4b_an_comp_of (emb6.analyticAt (0, w)) (by rw [hemb6_0]; exact hpr1.1)).congr
          (Eventually.of_forall fun u => by simp [u₁, hemb6_u])
      have han_u2 : AnalyticAt ℂ (u₂ i) (0, w) :=
        (d4b_an_comp_of (emb6.analyticAt (0, w)) (by rw [hemb6_0]; exact hpr2.1)).congr
          (Eventually.of_forall fun u => by simp [u₂, hemb6_u])
      have hread1 : ∀ᶠ u : ℂ × (Fin 6 → ℂ) in 𝓝 ((0 : ℂ), w),
          F₁ i (u.1, Fin.append u.2 (u₁ i u)) = 0 ∧
          Y₁ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]) =
            k5GraphU (Z₁ i (u.1, projXU (Fin.append u.2 (u₁ i u)))) := by
        have hpull := (show Tendsto emb6 (𝓝 ((0 : ℂ), w)) (𝓝 ((0 : ℂ), (0 : MPt), q)) by rw [← hemb6_0]; exact emb6.continuous.continuousAt).eventually hpr1.2
        filter_upwards [hpull] with u hu
        have hH_eq : H₁ i (u.1, projXU (Fin.append u.2 (u₁ i u))) =
            (skyBranch (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius
              (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (u₁ i u 0, u₁ i u 1)).1 := by
          have hx : (fun idx : Index => projXU (Fin.append u.2 (u₁ i u)) (Fin.castAdd 2 (finProdFinEquiv idx))) =
              fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)) := funext fun idx => hprojXU_cast u.2 (u₁ i u) (finProdFinEquiv idx)
          have h4 : projXU (Fin.append u.2 (u₁ i u)) 4 = u₁ i u 0 := hprojXU_4 u.2 (u₁ i u)
          have h5 : projXU (Fin.append u.2 (u₁ i u)) 5 = u₁ i u 1 := hprojXU_5 u.2 (u₁ i u)
          dsimp only [H₁]; rw [hx, h4, h5]
        have hZ_eq : Z₁ i (u.1, projXU (Fin.append u.2 (u₁ i u))) =
            storedMoser (Y₁ u.1) i true (skyBranch (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius
              (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (u₁ i u 0, u₁ i u 1)).1 := by
          dsimp only [Z₁]; rw [hH_eq]
        rw [hemb6_u] at hu
        refine ⟨?_, ?_⟩
        · ext s; fin_cases s
          · change Z₁ i (u.1, projXU (Fin.append u.2 (u₁ i u))) 2 - Fin.append u.2 (u₁ i u) 4 = 0
            rw [hZ_eq, show Fin.append u.2 (u₁ i u) 4 = u.2 4 from Fin.append_left u.2 (u₁ i u) 4]
            exact sub_eq_zero.mpr hu.1
          · change Z₁ i (u.1, projXU (Fin.append u.2 (u₁ i u))) 4 - Fin.append u.2 (u₁ i u) 5 = 0
            rw [hZ_eq, show Fin.append u.2 (u₁ i u) 5 = u.2 5 from Fin.append_left u.2 (u₁ i u) 5]
            exact sub_eq_zero.mpr hu.2.1
        · rw [hZ_eq]; exact hu.2.2
      have hread2 : ∀ᶠ u : ℂ × (Fin 6 → ℂ) in 𝓝 ((0 : ℂ), w),
          F₂ i (u.1, Fin.append u.2 (u₂ i u)) = 0 ∧
          Y₂ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]) =
            k5GraphU (Z₂ i (u.1, projXU (Fin.append u.2 (u₂ i u)))) := by
        have hpull := (show Tendsto emb6 (𝓝 ((0 : ℂ), w)) (𝓝 ((0 : ℂ), (0 : MPt), q)) by rw [← hemb6_0]; exact emb6.continuous.continuousAt).eventually hpr2.2
        filter_upwards [hpull] with u hu
        have hZ_eq : Z₂ i (u.1, projXU (Fin.append u.2 (u₂ i u))) =
            storedMoser (Y₂ u.1) i true (skyBranch (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius
              (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (u₂ i u 0, u₂ i u 1)).1 := by
          have hx : (fun idx : Index => projXU (Fin.append u.2 (u₂ i u)) (Fin.castAdd 2 (finProdFinEquiv idx))) =
              fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)) := funext fun idx => hprojXU_cast u.2 (u₂ i u) (finProdFinEquiv idx)
          have h4 : projXU (Fin.append u.2 (u₂ i u)) 4 = u₂ i u 0 := hprojXU_4 u.2 (u₂ i u)
          have h5 : projXU (Fin.append u.2 (u₂ i u)) 5 = u₂ i u 1 := hprojXU_5 u.2 (u₂ i u)
          dsimp only [Z₂, H₂]; rw [hx, h4, h5]
        rw [hemb6_u] at hu
        refine ⟨?_, ?_⟩
        · ext s; fin_cases s
          · change Z₂ i (u.1, projXU (Fin.append u.2 (u₂ i u))) 2 - Fin.append u.2 (u₂ i u) 4 = 0
            rw [hZ_eq, show Fin.append u.2 (u₂ i u) 4 = u.2 4 from Fin.append_left u.2 (u₂ i u) 4]
            exact sub_eq_zero.mpr hu.1
          · change Z₂ i (u.1, projXU (Fin.append u.2 (u₂ i u))) 4 - Fin.append u.2 (u₂ i u) 5 = 0
            rw [hZ_eq, show Fin.append u.2 (u₂ i u) 5 = u.2 5 from Fin.append_left u.2 (u₂ i u) 5]
            exact sub_eq_zero.mpr hu.2.1
        · rw [hZ_eq]; exact hu.2.2
      -- `projXU (Fin.append w (u_k (0, w))) = ![0, 0, 0, 0, -w 4, -w 5] ∈ U₆₁`
      have hu1_0w : u₁ i (0, w) = ![-w 4, -w 5] := by
        have hx0 : (fun idx : Index => w (Fin.castAdd 2 (finProdFinEquiv idx))) = 0 := by ext idx; exact hwx _
        simpa [u₁, q, hx0] using (hu0_val i q hq).1
      have hu2_0w : u₂ i (0, w) = ![-w 4, -w 5] := by
        have hx0 : (fun idx : Index => w (Fin.castAdd 2 (finProdFinEquiv idx))) = 0 := by ext idx; exact hwx _
        simpa [u₂, q, hx0] using (hu0_val i q hq).2
      have hpx0 : projXU (Fin.append w ![-w 4, -w 5]) ∈ U₆₁ := by
        refine ⟨fun k => by rw [hprojXU_cast, hwx k]; simpa using hrPt₁, ?_, ?_⟩
        · rw [hprojXU_4]; simpa using lt_of_le_of_lt hw4 h1R₁
        · rw [hprojXU_5]; simpa using lt_of_le_of_lt hw5 h1R₁
      have hproj_cont : Continuous (fun p : (Fin 6 → ℂ) × K5Dir => projXU (Fin.append p.1 p.2)) :=
        continuous_pi fun j => Fin.addCases (m := 4) (n := 2)
          (fun k => by
            have : (fun p : (Fin 6 → ℂ) × K5Dir => projXU (Fin.append p.1 p.2) (Fin.castAdd 2 k)) = fun p => p.1 (Fin.castAdd 2 k) :=
              funext fun p => hprojXU_cast p.1 p.2 k
            rw [this]; exact (continuous_apply _).comp continuous_fst)
          (fun b => by
            fin_cases b
            · change Continuous (fun p : (Fin 6 → ℂ) × K5Dir => projXU (Fin.append p.1 p.2) (Fin.natAdd 4 (0 : Fin 2)))
              have : (fun p : (Fin 6 → ℂ) × K5Dir => projXU (Fin.append p.1 p.2) (Fin.natAdd 4 (0 : Fin 2))) = fun p => p.2 0 :=
                funext fun p => hprojXU_4 p.1 p.2
              rw [this]; exact (continuous_apply 0).comp continuous_snd
            · change Continuous (fun p : (Fin 6 → ℂ) × K5Dir => projXU (Fin.append p.1 p.2) (Fin.natAdd 4 (1 : Fin 2)))
              have : (fun p : (Fin 6 → ℂ) × K5Dir => projXU (Fin.append p.1 p.2) (Fin.natAdd 4 (1 : Fin 2))) = fun p => p.2 1 :=
                funext fun p => hprojXU_5 p.1 p.2
              rw [this]; exact (continuous_apply 1).comp continuous_snd) j
      have hmem1 : ∀ᶠ u : ℂ × (Fin 6 → ℂ) in 𝓝 ((0 : ℂ), w), projXU (Fin.append u.2 (u₁ i u)) ∈ U₆₁ :=
        (hproj_cont.continuousAt.comp (continuousAt_snd.prodMk han_u1.continuousAt)).preimage_mem_nhds
          (hU₆₁O.mem_nhds (by dsimp only [Function.comp_apply]; rw [hu1_0w]; exact hpx0))
      have hmem2 : ∀ᶠ u : ℂ × (Fin 6 → ℂ) in 𝓝 ((0 : ℂ), w), projXU (Fin.append u.2 (u₂ i u)) ∈ U₆₁ :=
        (hproj_cont.continuousAt.comp (continuousAt_snd.prodMk han_u2.continuousAt)).preimage_mem_nhds
          (hU₆₁O.mem_nhds (by dsimp only [Function.comp_apply]; rw [hu2_0w]; exact hpx0))
      -- Compute Jacobian of `F₁ i (0, ·)` in `u`-directions at `(w, ![-w 4, -w 5])`: it is `-I₂` (`det = 1 ≠ 0`)!
      let v₀ : Fin 8 → ℂ := Fin.append w ![-w 4, -w 5]
      have hZ1_an_v : AnalyticAt ℂ (fun v : Fin 8 → ℂ => ![Z₁ i (0, projXU v) 2, Z₁ i (0, projXU v) 4]) v₀ := by
        have hpx_an : AnalyticAt ℂ projXU v₀ := hprojXU_an v₀
        refine d4b_an_pi fun a => ?_
        fin_cases a
        · change AnalyticAt ℂ (fun v => Z₁ i (0, projXU v) 2) v₀
          exact d4b_an_comp_of (analyticAt_const.prod hpx_an)
            ((hZ_props i 2).1 (0, projXU v₀) ⟨Metric.mem_ball_self hrε₁, hpx0⟩)
        · change AnalyticAt ℂ (fun v => Z₁ i (0, projXU v) 4) v₀
          exact d4b_an_comp_of (analyticAt_const.prod hpx_an)
            ((hZ_props i 4).1 (0, projXU v₀) ⟨Metric.mem_ball_self hrε₁, hpx0⟩)
      have hF1_an_v : ∀ a : Fin 2, AnalyticAt ℂ (fun v : Fin 8 → ℂ => F₁ i (0, v) a) v₀ := fun a => by
        have hpx_an : AnalyticAt ℂ projXU v₀ := hprojXU_an v₀
        fin_cases a
        · change AnalyticAt ℂ (fun v => Z₁ i (0, projXU v) 2 - v 4) v₀
          exact d4b_an_sub (d4b_an_comp_of (analyticAt_const.prod hpx_an)
            ((hZ_props i 2).1 (0, projXU v₀) ⟨Metric.mem_ball_self hrε₁, hpx0⟩)) (d4b_an_proj 4 v₀)
        · change AnalyticAt ℂ (fun v => Z₁ i (0, projXU v) 4 - v 5) v₀
          exact d4b_an_sub (d4b_an_comp_of (analyticAt_const.prod hpx_an)
            ((hZ_props i 4).1 (0, projXU v₀) ⟨Metric.mem_ball_self hrε₁, hpx0⟩)) (d4b_an_proj 5 v₀)
      have hJac0 : ∀ a b : Fin 2,
          k5PD (Fin.natAdd 6 b) (fun v => F₁ i (0, v) a) v₀ = if a = b then (-1 : ℂ) else 0 := by
        intro a b
        let e_b : Fin 8 → ℂ := Pi.single (Fin.natAdd 6 b) (1 : ℂ)
        have hline : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ),
            F₁ i (0, v₀ + t • e_b) a =
              -(v₀ (Fin.natAdd 6 a) + t * (if a = b then 1 else 0)) - v₀ (Fin.castAdd 2 (Fin.natAdd 4 a)) := by
          have hmem : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), projXU (v₀ + t • e_b) ∈ U₆₁ := by
            have hc : Continuous (fun t : ℂ => projXU (v₀ + t • e_b)) :=
              hpx_cont8.comp (continuous_const.add (continuous_id.smul continuous_const))
            exact hc.continuousAt.preimage_mem_nhds (hU₆₁O.mem_nhds (by simpa using hpx0))
          filter_upwards [hmem] with t ht
          have hx0 : ∀ k : Fin 4, projXU (v₀ + t • e_b) (Fin.castAdd 2 k) = 0 := fun k => by
            have hne : Fin.castAdd 4 k ≠ Fin.natAdd 6 b := fun h => by have := congrArg Fin.val h; simp at this; omega
            dsimp only [projXU]; rw [Fin.append_left]
            simp only [e_b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne, mul_zero, add_zero, v₀]
            rw [show Fin.castAdd 4 k = Fin.castAdd 2 (Fin.castAdd 2 k) from rfl, Fin.append_left]
            exact hwx k
          have h4 : (v₀ + t • e_b) 4 = v₀ 4 := by
            have hne : (4 : Fin 8) ≠ Fin.natAdd 6 b := fun h => by have := congrArg Fin.val h; simp at this; omega
            simp [e_b, hne]
          have h5 : (v₀ + t • e_b) 5 = v₀ 5 := by
            have hne : (5 : Fin 8) ≠ Fin.natAdd 6 b := fun h => by have := congrArg Fin.val h; simp at this; omega
            simp [e_b, hne]
          have hp4 : projXU (v₀ + t • e_b) 4 = v₀ 6 + t * (if (0 : Fin 2) = b then 1 else 0) := by
            simp only [projXU, d4b_append_4, e_b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
              Matrix.cons_val_zero]
            by_cases hb : b = 0
            · subst hb; simp
            · have hne : (6 : Fin 8) ≠ Fin.natAdd 6 b := fun h => hb (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
              simp [hne, Ne.symm hb]
          have hp5 : projXU (v₀ + t • e_b) 5 = v₀ 7 + t * (if (1 : Fin 2) = b then 1 else 0) := by
            simp only [projXU, d4b_append_5, e_b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
              Matrix.cons_val_one]
            by_cases hb : b = 1
            · subst hb; simp
            · have hne : (7 : Fin 8) ≠ Fin.natAdd 6 b := fun h => hb (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
              simp [hne, Ne.symm hb]
          fin_cases a
          · change Z₁ i (0, projXU (v₀ + t • e_b)) 2 - (v₀ + t • e_b) 4 = _
            rw [(hZ_props i 2).2.2.2.1 _ ht hx0, h4, hp4]; rfl
          · change Z₁ i (0, projXU (v₀ + t • e_b)) 4 - (v₀ + t • e_b) 5 = _
            rw [(hZ_props i 4).2.2.2.1 _ ht hx0, h5, hp5]; rfl
        have hd1 : HasDerivAt (fun t : ℂ => F₁ i (0, v₀ + t • e_b) a)
            (k5PD (Fin.natAdd 6 b) (fun v => F₁ i (0, v) a) v₀) 0 := by
          have hl : HasDerivAt (fun t : ℂ => v₀ + t • e_b) e_b 0 := by
            have h1 := (hasDerivAt_const (0 : ℂ) v₀).add ((hasDerivAt_id (0 : ℂ)).smul_const e_b)
            rw [zero_add, one_smul] at h1; exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
          have h0 : v₀ + (0 : ℂ) • e_b = v₀ := by simp
          have hfd : HasFDerivAt (fun v : Fin 8 → ℂ => F₁ i (0, v) a) (fderiv ℂ (fun v => F₁ i (0, v) a) v₀) (v₀ + (0 : ℂ) • e_b) := by
            rw [h0]; exact (hF1_an_v a).differentiableAt.hasFDerivAt
          exact (hfd.comp_hasDerivAt 0 hl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        have hd2 : HasDerivAt (fun t : ℂ => -(v₀ (Fin.natAdd 6 a) + t * (if a = b then (1 : ℂ) else 0)) - v₀ (Fin.castAdd 2 (Fin.natAdd 4 a)))
            (if a = b then (-1 : ℂ) else 0) 0 := by
          have h1 := ((hasDerivAt_const (0 : ℂ) (v₀ (Fin.natAdd 6 a))).add ((hasDerivAt_id (0 : ℂ)).mul_const (if a = b then (1 : ℂ) else 0))).neg.sub
            (hasDerivAt_const (0 : ℂ) (v₀ (Fin.castAdd 2 (Fin.natAdd 4 a))))
          simp only [zero_add, one_mul, sub_zero] at h1
          rw [show -(if a = b then (1 : ℂ) else 0) = if a = b then (-1 : ℂ) else 0 by split_ifs <;> norm_num] at h1
          exact h1
        exact hd1.unique (hd2.congr_of_eventuallyEq hline)
      have hdet0 : (Matrix.of fun (a b : Fin 2) => k5PD (Fin.natAdd 6 b) (fun v => F₁ i (0, v) a) v₀).det ≠ 0 := by
        have hM : (Matrix.of fun (a b : Fin 2) => k5PD (Fin.natAdd 6 b) (fun v => F₁ i (0, v) a) v₀) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [hJac0]
        rw [hM, Matrix.det_neg, Matrix.det_one]; norm_num
      have hdet_ev : ∀ᶠ u : ℂ × (Fin 6 → ℂ) in 𝓝 ((0 : ℂ), w),
          (Matrix.of fun (a b : Fin 2) =>
            k5PD (Fin.natAdd 6 b) (fun v => F₁ i (0, v) a) (Fin.append u.2 (u₁ i (0, u.2)))).det ≠ 0 := by
        have hcomp_an : AnalyticAt ℂ (fun u : ℂ × (Fin 6 → ℂ) => Fin.append u.2 (u₁ i (0, u.2))) (0, w) :=
          d4b_an_pi fun j => Fin.addCases (m := 6) (n := 2)
            (fun k => by
              have e : (fun u : ℂ × (Fin 6 → ℂ) => Fin.append u.2 (u₁ i (0, u.2)) (Fin.castAdd 2 k)) = fun u => u.2 k :=
                funext fun u => Fin.append_left _ _ k
              rw [e]; exact d4b_an_comp_of (analyticAt_snd (p := ((0 : ℂ), w))) (d4b_an_proj k w))
            (fun b => by
              have e : (fun u : ℂ × (Fin 6 → ℂ) => Fin.append u.2 (u₁ i (0, u.2)) (Fin.natAdd 6 b)) = fun u => u₁ i (0, u.2) b :=
                funext fun u => Fin.append_right _ _ b
              rw [e]; exact d4b_an_comp_of (analyticAt_const.prod analyticAt_snd) (d4b_an_comp_of han_u1 (d4b_an_proj b _))) j
        have hmat_an : ∀ a b : Fin 2, AnalyticAt ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
            k5PD (Fin.natAdd 6 b) (fun v => F₁ i (0, v) a) (Fin.append u.2 (u₁ i (0, u.2)))) (0, w) := fun a b => by
          have hpd : AnalyticAt ℂ (fun v : Fin 8 → ℂ => k5PD (Fin.natAdd 6 b) (fun v' => F₁ i (0, v') a) v) v₀ :=
            (((ContinuousLinearMap.apply ℂ ℂ (Pi.single (Fin.natAdd 6 b) (1 : ℂ))).analyticAt _).comp
              (hF1_an_v a).fderiv).congr (Eventually.of_forall fun _ => rfl)
          exact d4b_an_comp_of hcomp_an (show AnalyticAt ℂ _ (Fin.append w (u₁ i (0, w))) by rw [hu1_0w]; exact hpd)
        exact (d4b_an_matrix_det hmat_an).continuousAt.eventually_ne (by dsimp only; rw [hu1_0w]; exact hdet0)
      -- Local uniqueness `u₁ i (0, w') = u₂ i (0, w')` near `w` using involution `L(dw, du) = (dw, A dw - du)`!
      have hu0_eq_ev : ∀ᶠ u : ℂ × (Fin 6 → ℂ) in 𝓝 ((0 : ℂ), w), u₁ i (0, u.2) = u₂ i (0, u.2) := by
        let Ψ : (Fin 6 → ℂ) × K5Dir → (Fin 6 → ℂ) × K5Dir :=
          fun p => (p.1, ![Z₁ i (0, projXU (Fin.append p.1 p.2)) 2, Z₁ i (0, projXU (Fin.append p.1 p.2)) 4])
        let app62 : (Fin 6 → ℂ) × K5Dir →L[ℂ] (Fin 8 → ℂ) :=
          ContinuousLinearMap.pi fun j => Fin.addCases (m := 6) (n := 2)
            (fun k => (ContinuousLinearMap.proj (R := ℂ) k).comp (ContinuousLinearMap.fst ℂ _ _))
            (fun b => (ContinuousLinearMap.proj (R := ℂ) b).comp (ContinuousLinearMap.snd ℂ _ _)) j
        have happ : ∀ p, app62 p = Fin.append p.1 p.2 := fun p => by
          ext j; refine Fin.addCases (m := 6) (n := 2) (fun k => by simp [app62, Fin.append_left])
            (fun b => by simp [app62, Fin.append_right]) j
        have hG_an : AnalyticAt ℂ (fun p : (Fin 6 → ℂ) × K5Dir =>
            ![Z₁ i (0, projXU (Fin.append p.1 p.2)) 2, Z₁ i (0, projXU (Fin.append p.1 p.2)) 4]) (w, ![-w 4, -w 5]) :=
          (d4b_an_comp_of (app62.analyticAt _) (by rw [happ]; exact hZ1_an_v)).congr (Eventually.of_forall fun p => by simp [happ])
        have hΨ_an : AnalyticAt ℂ Ψ (w, ![-w 4, -w 5]) := analyticAt_fst.prod hG_an
        let dG : (Fin 6 → ℂ) × K5Dir →L[ℂ] K5Dir :=
          fderiv ℂ (fun p : (Fin 6 → ℂ) × K5Dir => ![Z₁ i (0, projXU (Fin.append p.1 p.2)) 2, Z₁ i (0, projXU (Fin.append p.1 p.2)) 4]) (w, ![-w 4, -w 5])
        -- Show `dG (0, du) = -du`!
        have hdG_snd : ∀ du : K5Dir, dG (0, du) = -du := by
          intro du
          have hev_du : (fun u : K5Dir => ![Z₁ i (0, projXU (Fin.append w u)) 2, Z₁ i (0, projXU (Fin.append w u)) 4]) =ᶠ[𝓝 (![-w 4, -w 5] : K5Dir)]
              (fun u : K5Dir => -u) := by
            have hmem : ∀ᶠ u : K5Dir in 𝓝 (![-w 4, -w 5] : K5Dir), projXU (Fin.append w u) ∈ U₆₁ :=
              (hproj_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds
                (hU₆₁O.mem_nhds (by simpa using hpx0))
            filter_upwards [hmem] with u hu
            have hx0 : ∀ k : Fin 4, projXU (Fin.append w u) (Fin.castAdd 2 k) = 0 := fun k => by
              rw [hprojXU_cast, hwx k]
            have hp4 : projXU (Fin.append w u) 4 = u 0 := hprojXU_4 w u
            have hp5 : projXU (Fin.append w u) 5 = u 1 := hprojXU_5 w u
            ext a; fin_cases a
            · change Z₁ i (0, projXU (Fin.append w u)) 2 = -u 0
              rw [(hZ_props i 2).2.2.2.1 _ hu hx0]; simp [hp4]
            · change Z₁ i (0, projXU (Fin.append w u)) 4 = -u 1
              rw [(hZ_props i 4).2.2.2.1 _ hu hx0]; simp [hp5]
          have h1 := hG_an.differentiableAt.hasFDerivAt.comp (![-w 4, -w 5] : K5Dir)
            ((hasFDerivAt_const w _).prodMk (hasFDerivAt_id _))
          have h2 : HasFDerivAt (fun u : K5Dir => -u) (-ContinuousLinearMap.id ℂ K5Dir) ![-w 4, -w 5] :=
            (hasFDerivAt_id _).neg
          have huniq := h1.unique (h2.congr_of_eventuallyEq hev_du)
          have := congrArg (fun L => L du) huniq
          simpa [dG] using this
        let dΨ : (Fin 6 → ℂ) × K5Dir →L[ℂ] (Fin 6 → ℂ) × K5Dir :=
          (ContinuousLinearMap.fst ℂ (Fin 6 → ℂ) K5Dir).prod dG
        have hdΨ_inv : dΨ.comp dΨ = ContinuousLinearMap.id ℂ _ := by
          apply ContinuousLinearMap.ext; rintro ⟨dw, du⟩; apply Prod.ext
          · simp [dΨ]
          · simp only [dΨ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.id_apply]
            have hdecomp : (dw, dG (dw, du)) = (dw, 0) + (0, dG (dw, du)) := by ext <;> simp
            have hdecomp2 : (dw, du) = (dw, 0) + (0, du) := by ext <;> simp
            rw [hdecomp, map_add, hdG_snd, hdecomp2, map_add, hdG_snd]; abel
        let LΨ : ((Fin 6 → ℂ) × K5Dir) ≃L[ℂ] ((Fin 6 → ℂ) × K5Dir) :=
          ContinuousLinearEquiv.equivOfInverse dΨ dΨ
            (fun x => congrArg (fun T => T x) hdΨ_inv)
            (fun x => congrArg (fun T => T x) hdΨ_inv)
        have hΨ_strict : HasStrictFDerivAt Ψ (LΨ : _ →L[ℂ] _) (w, ![-w 4, -w 5]) := by
          have h1 := (hasFDerivAt_fst (𝕜 := ℂ)).prodMk hG_an.differentiableAt.hasFDerivAt
          have hf_eq : fderiv ℂ Ψ (w, ![-w 4, -w 5]) = (LΨ : _ →L[ℂ] _) := by
            rw [h1.fderiv]; rfl
          rw [← hf_eq]; exact hΨ_an.hasStrictFDerivAt
        have heq_Ψ : ∀ᶠ w' : Fin 6 → ℂ in 𝓝 w,
            Ψ (w', u₁ i (0, w')) = Ψ (w', u₂ i (0, w')) := by
          have h01 := (continuous_const.prodMk continuous_id).continuousAt (x := w) |>.eventually hread1
          have h02 := (continuous_const.prodMk continuous_id).continuousAt (x := w) |>.eventually hread2
          have hm2 := (continuous_const.prodMk continuous_id).continuousAt (x := w) |>.eventually hmem2
          filter_upwards [h01, h02, hm2] with w' h1 h2 hm
          refine Prod.ext rfl ?_
          have h10 : Z₁ i (0, projXU (Fin.append w' (u₁ i (0, w')))) 2 - Fin.append w' (u₁ i (0, w')) 4 = 0 := congrFun h1.1 0
          have h11 : Z₁ i (0, projXU (Fin.append w' (u₁ i (0, w')))) 4 - Fin.append w' (u₁ i (0, w')) 5 = 0 := congrFun h1.1 1
          have h20 : Z₂ i (0, projXU (Fin.append w' (u₂ i (0, w')))) 2 - Fin.append w' (u₂ i (0, w')) 4 = 0 := congrFun h2.1 0
          have h21 : Z₂ i (0, projXU (Fin.append w' (u₂ i (0, w')))) 4 - Fin.append w' (u₂ i (0, w')) 5 = 0 := congrFun h2.1 1
          rw [sub_eq_zero, show Fin.append w' (u₁ i (0, w')) 4 = w' 4 from Fin.append_left w' _ 4] at h10
          rw [sub_eq_zero, show Fin.append w' (u₁ i (0, w')) 5 = w' 5 from Fin.append_left w' _ 5] at h11
          rw [sub_eq_zero, show Fin.append w' (u₂ i (0, w')) 4 = w' 4 from Fin.append_left w' _ 4] at h20
          rw [sub_eq_zero, show Fin.append w' (u₂ i (0, w')) 5 = w' 5 from Fin.append_left w' _ 5] at h21
          ext a; fin_cases a
          · change Z₁ i (0, projXU (Fin.append w' (u₁ i (0, w')))) 2 = Z₁ i (0, projXU (Fin.append w' (u₂ i (0, w')))) 2
            exact h10.trans (h20.symm.trans ((hZ_props i 2).2.2.1 (projXU (Fin.append w' (u₂ i (0, w')))) hm).symm)
          · change Z₁ i (0, projXU (Fin.append w' (u₁ i (0, w')))) 4 = Z₁ i (0, projXU (Fin.append w' (u₂ i (0, w')))) 4
            exact h11.trans (h21.symm.trans ((hZ_props i 4).2.2.1 (projXU (Fin.append w' (u₂ i (0, w')))) hm).symm)
        have hu0_w : ∀ᶠ w' : Fin 6 → ℂ in 𝓝 w, u₁ i (0, w') = u₂ i (0, w') := by
          have hpair := d4b_local_inj_eq hΨ_strict
            (continuousAt_id.prodMk (d4b_an_slice_snd han_u1).continuousAt)
            (continuousAt_id.prodMk (d4b_an_slice_snd han_u2).continuousAt)
            (by simp [hu1_0w]) (by simp [hu2_0w]) heq_Ψ
          exact hpair.mono fun w' hw' => congrArg Prod.snd hw'
        exact (continuous_snd.continuousAt (x := ((0 : ℂ), w))).eventually hu0_w
      filter_upwards [han_u1.eventually_analyticAt, han_u2.eventually_analyticAt, hmem1, hmem2,
        hread1, hread2, hu0_eq_ev, hdet_ev]
        with u h1 h2 h3 h4 h5 h6 h7 h8
      exact ⟨h1, h2, h3, h4, h5.1, h6.1, h5.2, h6.2, h7, h8⟩
    obtain ⟨rε₀, rPt₀, R₀, hrε₀, hrPt₀, h1R₀, hP₀⟩ := d4b_compact_K6_box hloc
    let rε := min rε₀ rε₁
    let rPt := min rPt₀ (min rPt₁ (min D₁.pointRadius D₂.pointRadius))
    let R' := min R₀ (min R₁ (min D₁.directionRadius D₂.directionRadius))
    have hrε : 0 < rε := lt_min hrε₀ hrε₁
    have hrPt : 0 < rPt := lt_min hrPt₀ (lt_min hrPt₁ (lt_min hDom₁.1 hDom₂.1))
    have h1R' : 1 < R' := lt_min h1R₀ (lt_min h1R₁ (lt_min hDom₁.2.1 hDom₂.2.1))
    let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}
    have hP_on : ∀ u ∈ ball (0 : ℂ) rε ×ˢ U₆, ∀ i : K5Chart,
        AnalyticAt ℂ (u₁ i) u ∧ AnalyticAt ℂ (u₂ i) u ∧
        projXU (Fin.append u.2 (u₁ i u)) ∈ U₆₁ ∧ projXU (Fin.append u.2 (u₂ i u)) ∈ U₆₁ ∧
        F₁ i (u.1, Fin.append u.2 (u₁ i u)) = 0 ∧ F₂ i (u.1, Fin.append u.2 (u₂ i u)) = 0 ∧
        Y₁ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]) =
          k5GraphU (Z₁ i (u.1, projXU (Fin.append u.2 (u₁ i u)))) ∧
        Y₂ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]) =
          k5GraphU (Z₂ i (u.1, projXU (Fin.append u.2 (u₂ i u)))) ∧
        u₁ i (0, u.2) = u₂ i (0, u.2) ∧
        (Matrix.of fun (a b : Fin 2) =>
          k5PD (Fin.natAdd 6 b) (fun v => F₁ i (0, v) a) (Fin.append u.2 (u₁ i (0, u.2)))).det ≠ 0 :=
      fun u hu => hP₀ u (lt_of_lt_of_le (show ‖u.1‖ < rε by simpa [Metric.mem_ball, dist_zero_right] using hu.1) (min_le_left _ _))
        (fun k => lt_of_lt_of_le (hu.2.1 k) (min_le_left _ _))
        (lt_of_lt_of_le hu.2.2.1 (min_le_left _ _))
        (lt_of_lt_of_le hu.2.2.2 (min_le_left _ _))
    refine ⟨rε, rPt, R', hrε, hrPt, h1R', min_le_right _ _, min_le_right _ _, min_le_right _ _, fun i => ?_⟩
    refine ⟨fun s => ⟨fun u hu => d4b_an_comp_of (hP_on u hu i).1 (d4b_an_proj s _),
        fun u hu => d4b_an_comp_of (hP_on u hu i).2.1 (d4b_an_proj s _)⟩,
      fun u hu => ⟨(hP_on u hu i).2.2.1, (hP_on u hu i).2.2.2.1, (hP_on u hu i).2.2.2.2.1,
        (hP_on u hu i).2.2.2.2.2.1, (hP_on u hu i).2.2.2.2.2.2.1, (hP_on u hu i).2.2.2.2.2.2.2.1⟩,
      fun w hw => (hP_on (0, w) ⟨Metric.mem_ball_self hrε, hw⟩ i).2.2.2.2.2.2.2.2.1,
      fun w hw => (hP_on (0, w) ⟨Metric.mem_ball_self hrε, hw⟩ i).2.2.2.2.2.2.2.2.2⟩
  obtain ⟨rε, rPt, R', hrε, hrPt, h1R', hrε_le, hrPt_le, hR'_le, hMB⟩ := hMainBox
  let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}
  have hU₆O : IsOpen U₆ := d4b_isOpen_U6 rPt R'
  refine ⟨rε, rPt, R', hrε, hrPt, h1R', le_trans hrPt_le (min_le_right _ _), le_trans hR'_le (min_le_right _ _), fun i => ?_⟩
  -- Apply Engine Clause 4 (`p = 6, m = 2`) to `F₁ i, F₂ i` on `V₈ = {v : Fin 8 → ℂ | projXU v ∈ U₆₁}`!
  let V₈ : Set (Fin 8 → ℂ) := {v | projXU v ∈ U₆₁}
  have hV₈O : IsOpen V₈ := hU₆₁O.preimage hpx_cont8
  let T₈ : Finset (Fin 8) := {0, 1, 2, 3}
  have hF_an : ∀ a : Fin 2, AnalyticOnNhd ℂ (fun p => F₁ i p a) (ball 0 rε ×ˢ V₈) ∧
      AnalyticOnNhd ℂ (fun p => F₂ i p a) (ball 0 rε ×ˢ V₈) := fun a => by
    have hpx_an : ∀ v : Fin 8 → ℂ, AnalyticAt ℂ projXU v := hprojXU_an
    fin_cases a
    · exact ⟨fun p hp => d4b_an_sub (d4b_an_comp_of (analyticAt_fst.prod (d4b_an_comp_of analyticAt_snd (hpx_an p.2)))
          ((hZ_props i 2).1 (p.1, projXU p.2) ⟨Metric.ball_subset_ball hrε_le hp.1, hp.2⟩))
          (d4b_an_comp_of analyticAt_snd (d4b_an_proj 4 p.2)),
        fun p hp => d4b_an_sub (d4b_an_comp_of (analyticAt_fst.prod (d4b_an_comp_of analyticAt_snd (hpx_an p.2)))
          ((hZ_props i 2).2.1 (p.1, projXU p.2) ⟨Metric.ball_subset_ball hrε_le hp.1, hp.2⟩))
          (d4b_an_comp_of analyticAt_snd (d4b_an_proj 4 p.2))⟩
    · exact ⟨fun p hp => d4b_an_sub (d4b_an_comp_of (analyticAt_fst.prod (d4b_an_comp_of analyticAt_snd (hpx_an p.2)))
          ((hZ_props i 4).1 (p.1, projXU p.2) ⟨Metric.ball_subset_ball hrε_le hp.1, hp.2⟩))
          (d4b_an_comp_of analyticAt_snd (d4b_an_proj 5 p.2)),
        fun p hp => d4b_an_sub (d4b_an_comp_of (analyticAt_fst.prod (d4b_an_comp_of analyticAt_snd (hpx_an p.2)))
          ((hZ_props i 4).2.1 (p.1, projXU p.2) ⟨Metric.ball_subset_ball hrε_le hp.1, hp.2⟩))
          (d4b_an_comp_of analyticAt_snd (d4b_an_proj 5 p.2))⟩
  have hF_jet : ∀ a : Fin 2, D4bJetEq T₈ V₈ N d_Z (fun p => F₁ i p a) (fun p => F₂ i p a) := fun a l hl => by
    have hpull : ∀ q : Fin 5, (fun v : Fin 8 → ℂ => ampTaylorCoeff (fun ε => Z₁ i (ε, projXU v) q - Z₂ i (ε, projXU v) q) l) ∈
        k5LocIdeal T₈ V₈ (d_Z + 1) := fun q =>
      hEng.2.2.1.1 8 6 T₈ S6 V₈ U₆₁ projXU (d_Z + 1) _ hV₈O hU₆₁O
        (fun j v _ => d4b_an_comp_of (hprojXU_an v) (d4b_an_proj j _))
        (fun _ hv => hv)
        (fun v _ hv0 j hj => by
          fin_cases j <;> simp [S6] at hj ⊢
          · exact (Fin.append_left (fun k : Fin 4 => v (Fin.castAdd 4 k)) ![v 6, v 7] (0 : Fin 4)).trans (hv0 0 (by decide))
          · exact (Fin.append_left (fun k : Fin 4 => v (Fin.castAdd 4 k)) ![v 6, v 7] (1 : Fin 4)).trans (hv0 1 (by decide))
          · exact (Fin.append_left (fun k : Fin 4 => v (Fin.castAdd 4 k)) ![v 6, v 7] (2 : Fin 4)).trans (hv0 2 (by decide))
          · exact (Fin.append_left (fun k : Fin 4 => v (Fin.castAdd 4 k)) ![v 6, v 7] (3 : Fin 4)).trans (hv0 3 (by decide)))
        ((hZ_props i q).2.2.2.2 l hl)
    fin_cases a
    · refine (hId 8 T₈ V₈ hV₈O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hpull 2) fun v _ => ?_
      congr 1; funext ε; simp [F₁, F₂]
    · refine (hId 8 T₈ V₈ hV₈O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hpull 4) fun v _ => ?_
      congr 1; funext ε; simp [F₁, F₂]
  have hu_jet_raw := hEng.2.2.2.1 6 2 S6 T₈ U₆ V₈ rε N d_Z (F₁ i) (F₂ i) (u₁ i) (u₂ i)
    hU₆O hV₈O hrε (by omega)
    (fun a => (hF_an a).1) (fun a => (hF_an a).2) hF_jet
    (fun s => ((hMB i).1 s).1) (fun s => ((hMB i).1 s).2)
    (fun u hu => ⟨((hMB i).2.1 u hu).1, ((hMB i).2.1 u hu).2.1⟩)
    (hMB i).2.2.1
    (fun w _ hw0 j hj => by
      fin_cases j <;> simp [T₈] at hj ⊢
      · exact (Fin.append_left w _ 0).trans (hw0 0 (by decide))
      · exact (Fin.append_left w _ 1).trans (hw0 1 (by decide))
      · exact (Fin.append_left w _ 2).trans (hw0 2 (by decide))
      · exact (Fin.append_left w _ 3).trans (hw0 3 (by decide)))
    (fun u hu => by rw [((hMB i).2.1 u hu).2.2.1, ((hMB i).2.1 u hu).2.2.2.1])
    (hMB i).2.2.2
  have hu_jet : ∀ s : Fin 2, D4bJetEq S6 U₆ N d_u (fun u => u₁ i u s) (fun u => u₂ i u s) := fun s =>
    d4b_jet_mono hCalc hU₆O (by omega) (hu_jet_raw s)
  -- Compose `Z_k i` with `projXU (Fin.append u.2 (u_k i u))` via Engine Clause 3b to get `.graphBeforeEvaluation i`
  let ψ₁ : ℂ × (Fin 6 → ℂ) → (Fin 6 → ℂ) := fun u => projXU (Fin.append u.2 (u₁ i u))
  let ψ₂ : ℂ × (Fin 6 → ℂ) → (Fin 6 → ℂ) := fun u => projXU (Fin.append u.2 (u₂ i u))
  have hψ_an : ∀ j : Fin 6, AnalyticOnNhd ℂ (fun u => ψ₁ u j) (ball 0 rε ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u => ψ₂ u j) (ball 0 rε ×ˢ U₆) := fun j =>
    Fin.addCases (m := 4) (n := 2)
      (fun k => by
        have e1 : (fun u => ψ₁ u (Fin.castAdd 2 k)) = fun u => u.2 (Fin.castAdd 2 k) := funext fun u => hprojXU_cast u.2 (u₁ i u) k
        have e2 : (fun u => ψ₂ u (Fin.castAdd 2 k)) = fun u => u.2 (Fin.castAdd 2 k) := funext fun u => hprojXU_cast u.2 (u₂ i u) k
        rw [e1, e2]
        exact ⟨fun u _ => d4b_an_comp_of analyticAt_snd (d4b_an_proj _ u.2),
          fun u _ => d4b_an_comp_of analyticAt_snd (d4b_an_proj _ u.2)⟩)
      (fun b => by
        fin_cases b
        · change AnalyticOnNhd ℂ (fun u => ψ₁ u (Fin.natAdd 4 (0 : Fin 2))) (ball 0 rε ×ˢ U₆) ∧
            AnalyticOnNhd ℂ (fun u => ψ₂ u (Fin.natAdd 4 (0 : Fin 2))) (ball 0 rε ×ˢ U₆)
          have e1 : (fun u => ψ₁ u (Fin.natAdd 4 (0 : Fin 2))) = fun u => u₁ i u 0 := funext fun u => hprojXU_4 u.2 (u₁ i u)
          have e2 : (fun u => ψ₂ u (Fin.natAdd 4 (0 : Fin 2))) = fun u => u₂ i u 0 := funext fun u => hprojXU_4 u.2 (u₂ i u)
          rw [e1, e2]; exact (hMB i).1 0
        · change AnalyticOnNhd ℂ (fun u => ψ₁ u (Fin.natAdd 4 (1 : Fin 2))) (ball 0 rε ×ˢ U₆) ∧
            AnalyticOnNhd ℂ (fun u => ψ₂ u (Fin.natAdd 4 (1 : Fin 2))) (ball 0 rε ×ˢ U₆)
          have e1 : (fun u => ψ₁ u (Fin.natAdd 4 (1 : Fin 2))) = fun u => u₁ i u 1 := funext fun u => hprojXU_5 u.2 (u₁ i u)
          have e2 : (fun u => ψ₂ u (Fin.natAdd 4 (1 : Fin 2))) = fun u => u₂ i u 1 := funext fun u => hprojXU_5 u.2 (u₂ i u)
          rw [e1, e2]; exact (hMB i).1 1) j
  have hψ_jet : ∀ j : Fin 6, D4bJetEq S6 U₆ N (d_gbe + N) (fun u => ψ₁ u j) (fun u => ψ₂ u j) := fun j =>
    Fin.addCases (m := 4) (n := 2)
      (fun k => by
        have e1 : (fun u => ψ₁ u (Fin.castAdd 2 k)) = fun u => u.2 (Fin.castAdd 2 k) := funext fun u => hprojXU_cast u.2 (u₁ i u) k
        have e2 : (fun u => ψ₂ u (Fin.castAdd 2 k)) = fun u => u.2 (Fin.castAdd 2 k) := funext fun u => hprojXU_cast u.2 (u₂ i u) k
        rw [e1, e2]; intro l _; simpa [ampTaylorCoeff] using d4b_ideal_zero hU₆O _)
      (fun b => by
        fin_cases b
        · change D4bJetEq S6 U₆ N (d_gbe + N) (fun u => ψ₁ u (Fin.natAdd 4 (0 : Fin 2))) (fun u => ψ₂ u (Fin.natAdd 4 (0 : Fin 2)))
          have e1 : (fun u => ψ₁ u (Fin.natAdd 4 (0 : Fin 2))) = fun u => u₁ i u 0 := funext fun u => hprojXU_4 u.2 (u₁ i u)
          have e2 : (fun u => ψ₂ u (Fin.natAdd 4 (0 : Fin 2))) = fun u => u₂ i u 0 := funext fun u => hprojXU_4 u.2 (u₂ i u)
          rw [e1, e2]; exact d4b_jet_mono hCalc hU₆O hd_gbe (hu_jet 0)
        · change D4bJetEq S6 U₆ N (d_gbe + N) (fun u => ψ₁ u (Fin.natAdd 4 (1 : Fin 2))) (fun u => ψ₂ u (Fin.natAdd 4 (1 : Fin 2)))
          have e1 : (fun u => ψ₁ u (Fin.natAdd 4 (1 : Fin 2))) = fun u => u₁ i u 1 := funext fun u => hprojXU_5 u.2 (u₁ i u)
          have e2 : (fun u => ψ₂ u (Fin.natAdd 4 (1 : Fin 2))) = fun u => u₂ i u 1 := funext fun u => hprojXU_5 u.2 (u₂ i u)
          rw [e1, e2]; exact d4b_jet_mono hCalc hU₆O hd_gbe (hu_jet 1)) j
  have hZcomp : ∀ q : Fin 5,
      AnalyticOnNhd ℂ (fun u => Z₁ i (u.1, ψ₁ u) q) (ball 0 rε ×ˢ U₆) ∧
      AnalyticOnNhd ℂ (fun u => Z₂ i (u.1, ψ₂ u) q) (ball 0 rε ×ˢ U₆) ∧
      D4bJetEq S6 U₆ N d_gbe (fun u => Z₁ i (u.1, ψ₁ u) q) (fun u => Z₂ i (u.1, ψ₂ u) q) := fun q => by
    have hc := hEng.2.2.1.2 6 6 S6 S6 U₆ U₆₁ rε N (d_gbe + N) ψ₁ ψ₂
      (fun u => Z₁ i u q) (fun u => Z₂ i u q) hU₆O hU₆₁O hrε (Nat.le_add_left N d_gbe)
      (fun j => (hψ_an j).1) (fun j => (hψ_an j).2)
      (fun u hu => ⟨((hMB i).2.1 u hu).1, ((hMB i).2.1 u hu).2.1⟩)
      (fun w hw => by dsimp only [ψ₁, ψ₂]; rw [(hMB i).2.2.1 w hw])
      (fun w _ hw0 j hj => by
        fin_cases j <;> simp [S6] at hj ⊢
        · exact (hprojXU_cast w _ 0).trans (hw0 0 (by decide))
        · exact (hprojXU_cast w _ 1).trans (hw0 1 (by decide))
        · exact (hprojXU_cast w _ 2).trans (hw0 2 (by decide))
        · exact (hprojXU_cast w _ 3).trans (hw0 3 (by decide)))
      hψ_jet
      (fun u hu => (hZ_props i q).1 u ⟨Metric.ball_subset_ball hrε_le hu.1, hu.2⟩)
      (fun u hu => (hZ_props i q).2.1 u ⟨Metric.ball_subset_ball hrε_le hu.1, hu.2⟩)
      (d4b_jet_mono hCalc hU₆₁O hd_gbeZ (hZ_props i q).2.2.2.2)
    rw [Nat.add_sub_cancel] at hc
    exact ⟨fun u hu => d4b_an_comp_of (analyticAt_fst.prod (d4b_an_pi fun j => (hψ_an j).1 u hu))
        ((hZ_props i q).1 (u.1, ψ₁ u) ⟨Metric.ball_subset_ball hrε_le hu.1, ((hMB i).2.1 u hu).1⟩),
      fun u hu => d4b_an_comp_of (analyticAt_fst.prod (d4b_an_pi fun j => (hψ_an j).2 u hu))
        ((hZ_props i q).2.1 (u.1, ψ₂ u) ⟨Metric.ball_subset_ball hrε_le hu.1, ((hMB i).2.1 u hu).2.1⟩),
      hc⟩
  have hk5U_jet : D4bJetEq S6 U₆ N d_gbe
      (fun u => k5GraphU (Z₁ i (u.1, ψ₁ u))) (fun u => k5GraphU (Z₂ i (u.1, ψ₂ u))) := by
    have halg := (hEng.1 6 S6 U₆ rε N d_gbe hU₆O hrε).1
    have hmul := (halg _ _ _ _ (hZcomp 2).1 (hZcomp 2).2.1 (hZcomp 1).1 (hZcomp 1).2.1
      (hZcomp 2).2.2 (hZcomp 1).2.2).2.2
    exact (halg _ _ _ _ (hZcomp 0).1 (hZcomp 0).2.1
      (fun u hu => d4b_an_mul ((hZcomp 2).1 u hu) ((hZcomp 1).1 u hu))
      (fun u hu => d4b_an_mul ((hZcomp 2).2.1 u hu) ((hZcomp 1).2.1 u hu))
      (hZcomp 0).2.2 hmul).1
  refine ⟨fun s => ⟨((hMB i).1 s).1, ((hMB i).1 s).2, fun w hw => congrFun ((hMB i).2.2.1 w hw) s, hu_jet s⟩,
    ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact (d4b_an_add ((hZcomp 0).1 u hu) (d4b_an_mul ((hZcomp 2).1 u hu) ((hZcomp 1).1 u hu))).congr
      (Filter.Eventually.mono ((isOpen_ball.prod hU₆O).mem_nhds hu) fun q hq => ((hMB i).2.1 q hq).2.2.2.2.1.symm)
  · intro u hu
    exact (d4b_an_add ((hZcomp 0).2.1 u hu) (d4b_an_mul ((hZcomp 2).2.1 u hu) ((hZcomp 1).2.1 u hu))).congr
      (Filter.Eventually.mono ((isOpen_ball.prod hU₆O).mem_nhds hu) fun q hq => ((hMB i).2.1 q hq).2.2.2.2.2.symm)
  · intro w hw
    have h0 := (hMB i).2.1 (0, w) ⟨Metric.mem_ball_self hrε, hw⟩
    rw [h0.2.2.2.2.1, h0.2.2.2.2.2]
    have hψeq : ψ₁ (0, w) = ψ₂ (0, w) := by dsimp only [ψ₁, ψ₂]; rw [(hMB i).2.2.1 w hw]
    have hZeq : Z₁ i (0, ψ₁ (0, w)) = Z₂ i (0, ψ₂ (0, w)) := by
      ext q; rw [← hψeq]; exact (hZ_props i q).2.2.1 _ h0.1
    rw [hZeq]
  · intro l hl
    refine (hId 6 S6 U₆ hU₆O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hk5U_jet l hl) fun w hw => ?_
    exact d4b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε))
      fun ε hε => by
        dsimp only
        rw [((hMB i).2.1 (ε, w) ⟨hε, hw⟩).2.2.2.2.1, ((hMB i).2.1 (ε, w) ⟨hε, hw⟩).2.2.2.2.2]) l

/-! ## Section 2: Evaluation Diffeomorphism (`.evaluation false` and `.evaluation true`) -/

private theorem d4b_step2a_eval_false
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {N d_gbe : ℕ}
    (P : GenerationPresentation) (Λ : ℂ)
    (D₁ D₂ : GenerationDomains) (L₁ L₂ : FiniteSourceMetricLift)
    (A₁ A₂ : FinitePhysicalRayFlow)
    (norm₁ norm₂ : ℂ → RayTuple K5Chart)
    (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hEv₁ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ ε)) D₁ (Y₁ ε) ∧
      IsLaunchChartNormalization P D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (norm₁ ε) ∧
      IsPrescribedAuxiliaryMetric D₁ (Y₁ ε) (L₁.metric ε) ∧
      IsStoredRayGeometry D₁ (Y₁ ε) (norm₁ ε))
    (hEv₂ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
      IsLaunchChartNormalization P D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsPrescribedAuxiliaryMetric D₂ (Y₂ ε) (L₂.metric ε) ∧
      IsStoredRayGeometry D₂ (Y₂ ε) (norm₂ ε))
    {rε₁ rPt₁ R₁ : ℝ} (hrε₁ : 0 < rε₁) (hrPt₁ : 0 < rPt₁) (h1R₁ : 1 < R₁)
    (hrPt₁_le : rPt₁ ≤ min D₁.pointRadius D₂.pointRadius)
    (hPreFF :
      let U₆₁ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₁) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁}
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        Y₁ u.1 (.graphBeforeEvaluation (false, false)) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
        (ball 0 rε₁ ×ˢ U₆₁) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        Y₂ u.1 (.graphBeforeEvaluation (false, false)) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
        (ball 0 rε₁ ×ˢ U₆₁) ∧
      (∀ w ∈ U₆₁,
        Y₁ 0 (.graphBeforeEvaluation (false, false)) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]) =
        Y₂ 0 (.graphBeforeEvaluation (false, false)) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) ∧
      D4bJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆₁ N d_gbe
        (fun u => Y₁ u.1 (.graphBeforeEvaluation (false, false)) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
        (fun u => Y₂ u.1 (.graphBeforeEvaluation (false, false)) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))) :
    ∃ rε_e rPt_e : ℝ, 0 < rε_e ∧ 0 < rPt_e ∧ rε_e ≤ rε₁ ∧ rPt_e ≤ rPt₁ ∧
      (∀ a : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₁ u.1) false (d4bPointEquiv u.2) a) (ball 0 rε_e ×ˢ ball 0 rPt_e) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₂ u.1) false (d4bPointEquiv u.2) a) (ball 0 rε_e ×ˢ ball 0 rPt_e) ∧
        (∀ y ∈ ball (0 : Fin 4 → ℂ) rPt_e,
          storedEval (Y₁ 0) false (d4bPointEquiv y) a = storedEval (Y₂ 0) false (d4bPointEquiv y) a) ∧
        D4bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt_e) N d_gbe
          (fun u => storedEval (Y₁ u.1) false (d4bPointEquiv u.2) a)
          (fun u => storedEval (Y₂ u.1) false (d4bPointEquiv u.2) a)) := by
  let S6 : Finset (Fin 6) := {0, 1, 2, 3}
  let U₆₁ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₁) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁}
  have hU₆₁O : IsOpen U₆₁ := d4b_isOpen_U6 rPt₁ R₁
  have hpull_q : ∀ q : K5Dir, ‖q‖ ≤ 1 →
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => Y₁ u.1 (.graphBeforeEvaluation (false, false)) (d4bPointEquiv u.2, q))
        (ball 0 rε₁ ×ˢ ball 0 rPt₁) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => Y₂ u.1 (.graphBeforeEvaluation (false, false)) (d4bPointEquiv u.2, q))
        (ball 0 rε₁ ×ˢ ball 0 rPt₁) ∧
      (∀ y ∈ ball (0 : Fin 4 → ℂ) rPt₁,
        Y₁ 0 (.graphBeforeEvaluation (false, false)) (d4bPointEquiv y, q) =
        Y₂ 0 (.graphBeforeEvaluation (false, false)) (d4bPointEquiv y, q)) ∧
      D4bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt₁) N d_gbe
        (fun u => Y₁ u.1 (.graphBeforeEvaluation (false, false)) (d4bPointEquiv u.2, q))
        (fun u => Y₂ u.1 (.graphBeforeEvaluation (false, false)) (d4bPointEquiv u.2, q)) := by
    intro q hq
    let embq : (Fin 4 → ℂ) → (Fin 6 → ℂ) := fun y => Fin.append y q
    have hembq_mem : MapsTo embq (ball (0 : Fin 4 → ℂ) rPt₁) U₆₁ := fun y hy =>
      ⟨fun k => by rw [show embq y (Fin.castAdd 2 k) = y k from Fin.append_left y q k]; exact lt_of_le_of_lt (norm_le_pi_norm y k) (by simpa [Metric.mem_ball, dist_zero_right] using hy),
       by rw [show embq y 4 = q 0 from d4b_append_4 y q]; exact lt_of_le_of_lt (le_trans (norm_le_pi_norm q 0) hq) h1R₁,
       by rw [show embq y 5 = q 1 from d4b_append_5 y q]; exact lt_of_le_of_lt (le_trans (norm_le_pi_norm q 1) hq) h1R₁⟩
    have hembq_pair : ∀ y : Fin 4 → ℂ,
        ((fun idx => embq y (Fin.castAdd 2 (finProdFinEquiv idx))), ![embq y 4, embq y 5]) = (d4bPointEquiv y, q) := fun y => by
      apply Prod.ext
      · ext idx; simp [embq, Fin.append_left, d4b_pointEquiv_apply]
      · ext s; fin_cases s <;> simp [embq, d4b_append_4, d4b_append_5]
    have hembq_an : ∀ j : Fin 6, AnalyticOnNhd ℂ (fun y : Fin 4 → ℂ => embq y j) (ball 0 rPt₁) := fun j y _ =>
      Fin.addCases (m := 4) (n := 2) (fun k => by simp [embq, Fin.append_left]; exact d4b_an_proj k y)
        (fun b => by simp [embq, Fin.append_right]; exact analyticAt_const) j
    refine ⟨fun u hu => (d4b_an_comp_of (analyticAt_fst.prod (d4b_an_comp_of analyticAt_snd (d4b_an_pi fun j => hembq_an j u.2 hu.2)))
        (hPreFF.1 (u.1, embq u.2) ⟨hu.1, hembq_mem hu.2⟩)).congr (Eventually.of_forall fun v => by simp [hembq_pair]),
      fun u hu => (d4b_an_comp_of (analyticAt_fst.prod (d4b_an_comp_of analyticAt_snd (d4b_an_pi fun j => hembq_an j u.2 hu.2)))
        (hPreFF.2.1 (u.1, embq u.2) ⟨hu.1, hembq_mem hu.2⟩)).congr (Eventually.of_forall fun v => by simp [hembq_pair]),
      fun y hy => by simpa [hembq_pair] using hPreFF.2.2.1 (embq y) (hembq_mem hy),
      fun l hl => ?_⟩
    have h1 := hEng.2.2.1.1 4 6 Finset.univ S6 (ball 0 rPt₁) U₆₁ embq (d_gbe + 1) _
      isOpen_ball hU₆₁O hembq_an hembq_mem
      (fun y _ hy0 j hj => by fin_cases j <;> simp [S6] at hj ⊢ <;> (simp [embq]; exact hy0 _ (Finset.mem_univ _)))
      (hPreFF.2.2.2 l hl)
    exact (hId 4 Finset.univ (ball 0 rPt₁) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ h1 fun y _ => by simp [hembq_pair]
  have hq00 : ‖(![0, 0] : K5Dir)‖ ≤ 1 := by rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro s; fin_cases s <;> simp
  have hq10 : ‖(![1, 0] : K5Dir)‖ ≤ 1 := by rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro s; fin_cases s <;> simp
  have hq01 : ‖(![0, 1] : K5Dir)‖ ≤ 1 := by rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro s; fin_cases s <;> simp
  have hq11 : ‖(![1, 1] : K5Dir)‖ ≤ 1 := by rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro s; fin_cases s <;> simp
  have h00 := hpull_q ![0, 0] hq00; have h10 := hpull_q ![1, 0] hq10
  have h01 := hpull_q ![0, 1] hq01; have h11 := hpull_q ![1, 1] hq11
  obtain ⟨rε_l, hrε_l, hEvL⟩ := Metric.eventually_nhds_iff_ball.mp (hEv₁.and hEv₂)
  let rε_e := min rε_l rε₁
  let rPt_e := rPt₁
  have hrε_e : 0 < rε_e := lt_min hrε_l hrε₁
  have heq1 : ∀ u ∈ ball (0 : ℂ) rε_e ×ˢ ball (0 : Fin 4 → ℂ) rPt_e, ∀ a : Index,
      storedEval (Y₁ u.1) false (d4bPointEquiv u.2) a =
        generationEvaluation (fun q => Y₁ u.1 (.graphBeforeEvaluation (false, false)) (d4bPointEquiv u.2, q)) a := fun u hu a => by
    have hε : u.1 ∈ ball (0 : ℂ) rε_l := Metric.ball_subset_ball (min_le_left _ _) hu.1
    have hx : d4bPointEquiv u.2 ∈ ball (0 : MPt) D₁.pointRadius := by
      rw [Metric.mem_ball, dist_zero_right, d4bPointEquiv.norm_map]
      exact lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hu.2) (le_trans hrPt₁_le (min_le_left _ _))
    exact congrFun ((hEvL u.1 hε).1.2.1.2.2 (d4bPointEquiv u.2) hx).2.1 a
  have heq2 : ∀ u ∈ ball (0 : ℂ) rε_e ×ˢ ball (0 : Fin 4 → ℂ) rPt_e, ∀ a : Index,
      storedEval (Y₂ u.1) false (d4bPointEquiv u.2) a =
        generationEvaluation (fun q => Y₂ u.1 (.graphBeforeEvaluation (false, false)) (d4bPointEquiv u.2, q)) a := fun u hu a => by
    have hε : u.1 ∈ ball (0 : ℂ) rε_l := Metric.ball_subset_ball (min_le_left _ _) hu.1
    have hx : d4bPointEquiv u.2 ∈ ball (0 : MPt) D₂.pointRadius := by
      rw [Metric.mem_ball, dist_zero_right, d4bPointEquiv.norm_map]
      exact lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hu.2) (le_trans hrPt₁_le (min_le_right _ _))
    exact congrFun ((hEvL u.1 hε).2.2.1.2.2 (d4bPointEquiv u.2) hx).2.1 a
  have hsub1 : ∀ {f₁ f₂ : ℂ × (Fin 4 → ℂ) → ℂ},
      AnalyticOnNhd ℂ f₁ (ball 0 rε₁ ×ˢ ball 0 rPt₁) → AnalyticOnNhd ℂ f₂ (ball 0 rε₁ ×ˢ ball 0 rPt₁) →
      AnalyticOnNhd ℂ f₁ (ball 0 rε_e ×ˢ ball 0 rPt_e) ∧ AnalyticOnNhd ℂ f₂ (ball 0 rε_e ×ˢ ball 0 rPt_e) :=
    fun hf1 hf2 => ⟨fun u hu => hf1 u ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩,
      fun u hu => hf2 u ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩⟩
  have halg := (hEng.1 4 Finset.univ (ball 0 rPt_e) rε_e N d_gbe isOpen_ball hrε_e).1
  refine ⟨rε_e, rPt_e, hrε_e, hrPt₁, min_le_right _ _, le_rfl, fun a => ?_⟩
  have hgen_an1 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
      generationEvaluation (fun q => Y₁ u.1 (.graphBeforeEvaluation (false, false)) (d4bPointEquiv u.2, q)) a)
      (ball 0 rε_e ×ˢ ball 0 rPt_e) := by
    rcases a with ⟨a1, a2⟩; fin_cases a1 <;> fin_cases a2 <;> simp only [generationEvaluation]
    · exact (hsub1 h00.1 h00.2.1).1
    · exact fun u hu => d4b_an_sub ((hsub1 h01.1 h01.2.1).1 u hu) ((hsub1 h00.1 h00.2.1).1 u hu)
    · exact fun u hu => d4b_an_sub ((hsub1 h10.1 h10.2.1).1 u hu) ((hsub1 h00.1 h00.2.1).1 u hu)
    · exact fun u hu => d4b_an_add (d4b_an_sub (d4b_an_sub ((hsub1 h11.1 h11.2.1).1 u hu) ((hsub1 h10.1 h10.2.1).1 u hu))
        ((hsub1 h01.1 h01.2.1).1 u hu)) ((hsub1 h00.1 h00.2.1).1 u hu)
  have hgen_an2 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
      generationEvaluation (fun q => Y₂ u.1 (.graphBeforeEvaluation (false, false)) (d4bPointEquiv u.2, q)) a)
      (ball 0 rε_e ×ˢ ball 0 rPt_e) := by
    rcases a with ⟨a1, a2⟩; fin_cases a1 <;> fin_cases a2 <;> simp only [generationEvaluation]
    · exact (hsub1 h00.1 h00.2.1).2
    · exact fun u hu => d4b_an_sub ((hsub1 h01.1 h01.2.1).2 u hu) ((hsub1 h00.1 h00.2.1).2 u hu)
    · exact fun u hu => d4b_an_sub ((hsub1 h10.1 h10.2.1).2 u hu) ((hsub1 h00.1 h00.2.1).2 u hu)
    · exact fun u hu => d4b_an_add (d4b_an_sub (d4b_an_sub ((hsub1 h11.1 h11.2.1).2 u hu) ((hsub1 h10.1 h10.2.1).2 u hu))
        ((hsub1 h01.1 h01.2.1).2 u hu)) ((hsub1 h00.1 h00.2.1).2 u hu)
  have hgen_j : D4bJetEq Finset.univ (ball 0 rPt_e) N d_gbe
      (fun u => generationEvaluation (fun q => Y₁ u.1 (.graphBeforeEvaluation (false, false)) (d4bPointEquiv u.2, q)) a)
      (fun u => generationEvaluation (fun q => Y₂ u.1 (.graphBeforeEvaluation (false, false)) (d4bPointEquiv u.2, q)) a) := by
    rcases a with ⟨a1, a2⟩; fin_cases a1 <;> fin_cases a2 <;> simp only [generationEvaluation]
    · exact h00.2.2.2
    · exact (halg _ _ _ _ (hsub1 h01.1 h01.2.1).1 (hsub1 h01.1 h01.2.1).2
        (hsub1 h00.1 h00.2.1).1 (hsub1 h00.1 h00.2.1).2 h01.2.2.2 h00.2.2.2).2.1
    · exact (halg _ _ _ _ (hsub1 h10.1 h10.2.1).1 (hsub1 h10.1 h10.2.1).2
        (hsub1 h00.1 h00.2.1).1 (hsub1 h00.1 h00.2.1).2 h10.2.2.2 h00.2.2.2).2.1
    · have hs1 := (halg _ _ _ _ (hsub1 h11.1 h11.2.1).1 (hsub1 h11.1 h11.2.1).2
        (hsub1 h10.1 h10.2.1).1 (hsub1 h10.1 h10.2.1).2 h11.2.2.2 h10.2.2.2).2.1
      have hs2 := (halg _ _ _ _ (fun u hu => d4b_an_sub ((hsub1 h11.1 h11.2.1).1 u hu) ((hsub1 h10.1 h10.2.1).1 u hu))
        (fun u hu => d4b_an_sub ((hsub1 h11.1 h11.2.1).2 u hu) ((hsub1 h10.1 h10.2.1).2 u hu))
        (hsub1 h01.1 h01.2.1).1 (hsub1 h01.1 h01.2.1).2 hs1 h01.2.2.2).2.1
      exact (halg _ _ _ _ (fun u hu => d4b_an_sub (d4b_an_sub ((hsub1 h11.1 h11.2.1).1 u hu) ((hsub1 h10.1 h10.2.1).1 u hu)) ((hsub1 h01.1 h01.2.1).1 u hu))
        (fun u hu => d4b_an_sub (d4b_an_sub ((hsub1 h11.1 h11.2.1).2 u hu) ((hsub1 h10.1 h10.2.1).2 u hu)) ((hsub1 h01.1 h01.2.1).2 u hu))
        (hsub1 h00.1 h00.2.1).1 (hsub1 h00.1 h00.2.1).2 hs2 h00.2.2.2).1
  refine ⟨fun u hu => (hgen_an1 u hu).congr (Filter.Eventually.mono ((isOpen_ball.prod isOpen_ball).mem_nhds hu) fun v hv => (heq1 v hv a).symm),
    fun u hu => (hgen_an2 u hu).congr (Filter.Eventually.mono ((isOpen_ball.prod isOpen_ball).mem_nhds hu) fun v hv => (heq2 v hv a).symm),
    fun y hy => by
      rw [heq1 (0, y) ⟨Metric.mem_ball_self hrε_e, hy⟩ a, heq2 (0, y) ⟨Metric.mem_ball_self hrε_e, hy⟩ a]
      simp only [generationEvaluation, h00.2.2.1 y hy, h10.2.2.1 y hy, h01.2.2.1 y hy, h11.2.2.1 y hy],
    fun l hl => (hId 4 Finset.univ (ball 0 rPt_e) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (hgen_j l hl) fun y hy =>
      d4b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε_e))
        fun ε hε => by dsimp only; rw [heq1 (ε, y) ⟨hε, hy⟩ a, heq2 (ε, y) ⟨hε, hy⟩ a]) l⟩

private theorem d4b_step2b_eval_true
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hFour : T_6_3_launch_four_evaluation_laws_of_normalizer)
    {N d_gbe d_eval_t : ℕ} (hd_et : d_eval_t + N * (N + 1) ≤ d_gbe)
    (P : GenerationPresentation) (Λ : ℂ)
    (D₁ D₂ : GenerationDomains) (L₁ L₂ : FiniteSourceMetricLift)
    (A₁ A₂ : FinitePhysicalRayFlow)
    (norm₁ norm₂ : ℂ → RayTuple K5Chart)
    (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hDom₁ : HasCommonSkyBuffer D₁) (hDom₂ : HasCommonSkyBuffer D₂)
    (hCen₁ : IsActualCentralStorage D₁ (Y₁ 0) (norm₁ 0))
    (hCen₂ : IsActualCentralStorage D₂ (Y₂ 0) (norm₂ 0))
    (hAn₁ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₁ (fun _ => Y₁) s)
    (hAn₂ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₂ (fun _ => Y₂) s)
    (hEv₁ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ ε)) D₁ (Y₁ ε) ∧
      IsLaunchChartNormalization P D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (norm₁ ε) ∧
      IsPrescribedAuxiliaryMetric D₁ (Y₁ ε) (L₁.metric ε) ∧
      IsStoredRayGeometry D₁ (Y₁ ε) (norm₁ ε))
    (hEv₂ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
      IsLaunchChartNormalization P D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsPrescribedAuxiliaryMetric D₂ (Y₂ ε) (L₂.metric ε) ∧
      IsStoredRayGeometry D₂ (Y₂ ε) (norm₂ ε))
    {rε_e rPt_e : ℝ} (hrε_e : 0 < rε_e) (hrPt_e : 0 < rPt_e)
    (hEvF : ∀ a : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₁ u.1) false (d4bPointEquiv u.2) a) (ball 0 rε_e ×ˢ ball 0 rPt_e) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₂ u.1) false (d4bPointEquiv u.2) a) (ball 0 rε_e ×ˢ ball 0 rPt_e) ∧
      (∀ y ∈ ball (0 : Fin 4 → ℂ) rPt_e,
        storedEval (Y₁ 0) false (d4bPointEquiv y) a = storedEval (Y₂ 0) false (d4bPointEquiv y) a) ∧
      D4bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt_e) N d_gbe
        (fun u => storedEval (Y₁ u.1) false (d4bPointEquiv u.2) a)
        (fun u => storedEval (Y₂ u.1) false (d4bPointEquiv u.2) a)) :
    ∃ rε_t rPt_t : ℝ, 0 < rε_t ∧ 0 < rPt_t ∧ rε_t ≤ rε_e ∧ rPt_t ≤ rPt_e ∧
      (∀ u ∈ ball (0 : ℂ) rε_t ×ˢ ball (0 : Fin 4 → ℂ) rPt_t,
        d4bPointEquiv.symm (storedEval (Y₁ u.1) true (d4bPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) rPt_e ∧
        d4bPointEquiv.symm (storedEval (Y₂ u.1) true (d4bPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) rPt_e) ∧
      (∀ a : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₁ u.1) true (d4bPointEquiv u.2) a) (ball 0 rε_t ×ˢ ball 0 rPt_t) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₂ u.1) true (d4bPointEquiv u.2) a) (ball 0 rε_t ×ˢ ball 0 rPt_t) ∧
        (∀ y ∈ ball (0 : Fin 4 → ℂ) rPt_t,
          storedEval (Y₁ 0) true (d4bPointEquiv y) a = storedEval (Y₂ 0) true (d4bPointEquiv y) a) ∧
        D4bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt_t) N d_eval_t
          (fun u => storedEval (Y₁ u.1) true (d4bPointEquiv u.2) a)
          (fun u => storedEval (Y₂ u.1) true (d4bPointEquiv u.2) a)) := by
  have hFour1 := hFour Set.univ (0 : GenerationParam 0) trivial 0 le_rfl P D₁ (fun _ => Y₁)
    (generationPhysicalRay P Λ L₁ A₁) norm₁ hDom₁ hAn₁ hCen₁ (hEv₁.mono fun ε h => h.2.1)
  have hFour2 := hFour Set.univ (0 : GenerationParam 0) trivial 0 le_rfl P D₂ (fun _ => Y₂)
    (generationPhysicalRay P Λ L₂ A₂) norm₂ hDom₂ hAn₂ hCen₂ (hEv₂.mono fun ε h => h.2.1)
  let E1f : ℂ × (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun u => d4bPointEquiv.symm (storedEval (Y₁ u.1) false (d4bPointEquiv u.2))
  let E2f : ℂ × (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun u => d4bPointEquiv.symm (storedEval (Y₂ u.1) false (d4bPointEquiv u.2))
  let E1t : ℂ × (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun u => d4bPointEquiv.symm (storedEval (Y₁ u.1) true (d4bPointEquiv u.2))
  let E2t : ℂ × (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun u => d4bPointEquiv.symm (storedEval (Y₂ u.1) true (d4bPointEquiv u.2))
  have h4_1 : AnalyticAt ℂ (fun p : ℂ × MPt => storedEval (Y₁ p.1) true p.2) (0, d4bPointEquiv 0) := by
    rw [map_zero]; exact hFour1.evalAnalytic true
  have h4_2 : AnalyticAt ℂ (fun p : ℂ × MPt => storedEval (Y₂ p.1) true p.2) (0, d4bPointEquiv 0) := by
    rw [map_zero]; exact hFour2.evalAnalytic true
  have hmap0 : AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => (u.1, d4bPointEquiv u.2)) ((0 : ℂ), (0 : Fin 4 → ℂ)) :=
    analyticAt_fst.prod (d4b_an_comp_of analyticAt_snd (d4bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (0 : Fin 4 → ℂ)))
  have h1_mid : AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₁ u.1) true (d4bPointEquiv u.2)) (0, 0) :=
    d4b_an_comp_of hmap0 h4_1
  have hE1t_an0 : AnalyticAt ℂ E1t (0, 0) :=
    (d4bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp h1_mid
  have h2_mid : AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₂ u.1) true (d4bPointEquiv u.2)) (0, 0) :=
    d4b_an_comp_of hmap0 h4_2
  have hE2t_an0 : AnalyticAt ℂ E2t (0, 0) :=
    (d4bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp h2_mid
  have hE1t_0 : E1t (0, 0) = 0 := by simp [E1t, hCen₁.2.1]
  have hE2t_0 : E2t (0, 0) = 0 := by simp [E2t, hCen₂.2.1]
  have hEt0_eq : ∀ᶠ y : Fin 4 → ℂ in 𝓝 (0 : Fin 4 → ℂ), E1t (0, y) = E2t (0, y) := by
    have hsf : HasStrictFDerivAt (storedEval (Y₁ 0) false) ((ContinuousLinearEquiv.refl ℂ MPt : MPt ≃L[ℂ] MPt) : MPt →L[ℂ] MPt) 0 := by
      have han : AnalyticAt ℂ (storedEval (Y₁ 0) false) 0 := d4b_an_slice_snd (hFour1.evalAnalytic false)
      have h1 := han.hasStrictFDerivAt; rw [hCen₁.2.2.1.fderiv] at h1; exact h1
    have heq_ret : ∀ᶠ x : MPt in 𝓝 (0 : MPt),
        storedEval (Y₁ 0) false (storedEval (Y₁ 0) true x) = storedEval (Y₁ 0) false (storedEval (Y₂ 0) true x) := by
      have he1 := (hEv₁.self_of_nhds).2.1.2.2
      have he2 := (hEv₂.self_of_nhds).2.1.2.2
      have hmem1 : ∀ᶠ x : MPt in 𝓝 (0 : MPt), x ∈ ball (0 : MPt) D₁.pointRadius := isOpen_ball.mem_nhds (Metric.mem_ball_self hDom₁.1)
      have hmem2 : ∀ᶠ x : MPt in 𝓝 (0 : MPt), x ∈ ball (0 : MPt) D₂.pointRadius := isOpen_ball.mem_nhds (Metric.mem_ball_self hDom₂.1)
      have hmem_e2 : ∀ᶠ x : MPt in 𝓝 (0 : MPt), d4bPointEquiv.symm (storedEval (Y₂ 0) true x) ∈ ball (0 : Fin 4 → ℂ) rPt_e :=
        (d4bPointEquiv.symm.continuous.continuousAt.comp (d4b_an_slice_snd (hFour2.evalAnalytic true)).continuousAt).preimage_mem_nhds
          ((isOpen_ball (x := (0 : Fin 4 → ℂ)) (ε := rPt_e)).mem_nhds (by dsimp only [Function.comp_apply]; change d4bPointEquiv.symm (storedEval (Y₂ 0) true 0) ∈ ball (0 : Fin 4 → ℂ) rPt_e; rw [hCen₂.2.1, map_zero]; exact Metric.mem_ball_self hrPt_e))
      filter_upwards [hmem1, hmem2, hmem_e2] with x hx1 hx2 hme2
      calc storedEval (Y₁ 0) false (storedEval (Y₁ 0) true x) = x := (he1 x hx1).1
        _ = storedEval (Y₂ 0) false (storedEval (Y₂ 0) true x) := ((he2 x hx2).1).symm
        _ = storedEval (Y₁ 0) false (storedEval (Y₂ 0) true x) := by
            ext a; simpa using ((hEvF a).2.2.1 (d4bPointEquiv.symm (storedEval (Y₂ 0) true x)) hme2).symm
    have hMP := d4b_local_inj_eq hsf
      (d4b_an_slice_snd (hFour1.evalAnalytic true)).continuousAt
      (d4b_an_slice_snd (hFour2.evalAnalytic true)).continuousAt
      hCen₁.2.1 hCen₂.2.1 heq_ret
    exact ((d4bPointEquiv.continuous.continuousAt (x := (0 : Fin 4 → ℂ))).eventually (by simpa using hMP)).mono
      fun y hy => by change storedEval (Y₁ 0) true (d4bPointEquiv y) = storedEval (Y₂ 0) true (d4bPointEquiv y) at hy; dsimp only [E1t, E2t]; rw [hy]
  have hJac_ev : ∀ᶠ y : Fin 4 → ℂ in 𝓝 (0 : Fin 4 → ℂ),
      (Matrix.of fun a b : Fin 4 => k5PD b (fun z => E1f (0, z) a) (E1t (0, y))).det ≠ 0 := by
    have hfd0 : HasFDerivAt (fun z : Fin 4 → ℂ => E1f (0, z)) (ContinuousLinearMap.id ℂ (Fin 4 → ℂ)) 0 := by
      have hfd_f : HasFDerivAt (storedEval (Y₁ 0) false) (ContinuousLinearMap.id ℂ MPt) (d4bPointEquiv 0) := by
        rw [map_zero]; exact hCen₁.2.2.1
      have hc := (d4bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := storedEval (Y₁ 0) false (d4bPointEquiv 0))).comp 0
        (hfd_f.comp 0 (d4bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := (0 : Fin 4 → ℂ))))
      have hcomp_id : (d4bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ContinuousLinearMap.id ℂ MPt).comp d4bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap)) =
          ContinuousLinearMap.id ℂ (Fin 4 → ℂ) := by ext v k; simp
      rw [hcomp_id] at hc; exact hc
    have hJ0 : (Matrix.of fun a b : Fin 4 => k5PD b (fun z => E1f (0, z) a) 0) = 1 := by
      ext a b
      have hca := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) a).hasFDerivAt (x := E1f (0, 0))).comp (0 : Fin 4 → ℂ) hfd0
      change fderiv ℂ ((ContinuousLinearMap.proj (R := ℂ) a) ∘ fun z => E1f (0, z)) 0 (Pi.single b 1) = (1 : Matrix (Fin 4) (Fin 4) ℂ) a b
      rw [hca.fderiv]; simp [Matrix.one_apply, Pi.single_apply]
    have hAnM : ∀ a b : Fin 4, AnalyticAt ℂ (fun y : Fin 4 → ℂ => k5PD b (fun z => E1f (0, z) a) (E1t (0, y))) 0 := fun a b => by
      have hpd : AnalyticAt ℂ (fun z : Fin 4 → ℂ => k5PD b (fun w => E1f (0, w) a) z) 0 :=
        (((ContinuousLinearMap.apply ℂ ℂ (Pi.single b (1 : ℂ))).analyticAt _).comp
          (d4b_an_slice_snd ((hEvF (finProdFinEquiv.symm a)).1 (0, 0) ⟨Metric.mem_ball_self hrε_e, Metric.mem_ball_self hrPt_e⟩)).fderiv).congr
          (Eventually.of_forall fun _ => rfl)
      exact d4b_an_comp_of (d4b_an_slice_snd hE1t_an0) (by simpa [hE1t_0] using hpd)
    exact (d4b_an_matrix_det (A := fun y => Matrix.of fun a b => k5PD b (fun z => E1f (0, z) a) (E1t (0, y))) hAnM).continuousAt.eventually_ne (by
      show (Matrix.of fun a b : Fin 4 => k5PD b (fun z => E1f (0, z) a) (E1t (0, 0))).det ≠ 0
      rw [hE1t_0, hJ0, Matrix.det_one]; exact one_ne_zero)
  have hret_ev : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
      E1f (u.1, E1t u) = u.2 ∧ E2f (u.1, E2t u) = u.2 := by
    have h1 := (continuous_fst.continuousAt (x := ((0 : ℂ), (0 : Fin 4 → ℂ)))).eventually hEv₁
    have h2 := (continuous_fst.continuousAt (x := ((0 : ℂ), (0 : Fin 4 → ℂ)))).eventually hEv₂
    have hm1 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
        d4bPointEquiv u.2 ∈ ball (0 : MPt) D₁.pointRadius ∧ d4bPointEquiv u.2 ∈ ball (0 : MPt) D₂.pointRadius :=
      Filter.inter_mem
        ((d4bPointEquiv.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds
          ((isOpen_ball (x := (0 : MPt)) (ε := D₁.pointRadius)).mem_nhds (by dsimp only [Function.comp_apply]; rw [map_zero]; exact Metric.mem_ball_self hDom₁.1)))
        ((d4bPointEquiv.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds
          ((isOpen_ball (x := (0 : MPt)) (ε := D₂.pointRadius)).mem_nhds (by dsimp only [Function.comp_apply]; rw [map_zero]; exact Metric.mem_ball_self hDom₂.1)))
    filter_upwards [h1, h2, hm1] with u hu1 hu2 hm
    refine ⟨?_, ?_⟩
    · simp only [E1f, E1t, LinearIsometryEquiv.apply_symm_apply]
      rw [(hu1.2.1.2.2 _ hm.1).1, d4bPointEquiv.symm_apply_apply]
    · simp only [E2f, E2t, LinearIsometryEquiv.apply_symm_apply]
      rw [(hu2.2.1.2.2 _ hm.2).1, d4bPointEquiv.symm_apply_apply]
  have hmem_t1 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)), E1t u ∈ ball (0 : Fin 4 → ℂ) rPt_e :=
    hE1t_an0.continuousAt.preimage_mem_nhds ((isOpen_ball (x := (0 : Fin 4 → ℂ)) (ε := rPt_e)).mem_nhds (by rw [hE1t_0]; exact Metric.mem_ball_self hrPt_e))
  have hmem_t2 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)), E2t u ∈ ball (0 : Fin 4 → ℂ) rPt_e :=
    hE2t_an0.continuousAt.preimage_mem_nhds ((isOpen_ball (x := (0 : Fin 4 → ℂ)) (ε := rPt_e)).mem_nhds (by rw [hE2t_0]; exact Metric.mem_ball_self hrPt_e))
  have hall : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
      AnalyticAt ℂ E1t u ∧ AnalyticAt ℂ E2t u ∧ E1t u ∈ ball (0 : Fin 4 → ℂ) rPt_e ∧ E2t u ∈ ball (0 : Fin 4 → ℂ) rPt_e ∧
      E1f (u.1, E1t u) = u.2 ∧ E2f (u.1, E2t u) = u.2 ∧ E1t (0, u.2) = E2t (0, u.2) ∧
      (Matrix.of fun a b : Fin 4 => k5PD b (fun z => E1f (0, z) a) (E1t (0, u.2))).det ≠ 0 := by
    filter_upwards [hE1t_an0.eventually_analyticAt, hE2t_an0.eventually_analyticAt, hmem_t1, hmem_t2, hret_ev,
      continuous_snd.continuousAt.eventually hEt0_eq, continuous_snd.continuousAt.eventually hJac_ev]
      with u h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5.1, h5.2, h6, h7⟩
  obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff_ball.mp hall
  let r0 := min η (min rε_e rPt_e)
  have hr0 : 0 < r0 := lt_min hη (lt_min hrε_e hrPt_e)
  have hsub : ∀ u ∈ ball (0 : ℂ) r0 ×ˢ ball (0 : Fin 4 → ℂ) r0, u ∈ ball ((0 : ℂ), (0 : Fin 4 → ℂ)) η := fun u hu => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_left _ _),
      lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (min_le_left _ _)⟩
  let V₈e : Set (Fin 8 → ℂ) := {v | (fun b : Fin 4 => v (Fin.natAdd 4 b)) ∈ ball (0 : Fin 4 → ℂ) rPt_e}
  have hV₈eO : IsOpen V₈e := by
    rw [show V₈e = ⋂ b : Fin 4, {v : Fin 8 → ℂ | ‖v (Fin.natAdd 4 b)‖ < rPt_e} by
      ext v; simp [V₈e, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hrPt_e]]
    exact isOpen_iInter_of_finite fun b => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
  let G₁ : ℂ × (Fin 8 → ℂ) → (Fin 4 → ℂ) := fun p a => E1f (p.1, fun b => p.2 (Fin.natAdd 4 b)) a - p.2 (Fin.castAdd 4 a)
  let G₂ : ℂ × (Fin 8 → ℂ) → (Fin 4 → ℂ) := fun p a => E2f (p.1, fun b => p.2 (Fin.natAdd 4 b)) a - p.2 (Fin.castAdd 4 a)
  have hG_an : ∀ a : Fin 4, AnalyticOnNhd ℂ (fun p => G₁ p a) (ball 0 r0 ×ˢ V₈e) ∧
      AnalyticOnNhd ℂ (fun p => G₂ p a) (ball 0 r0 ×ˢ V₈e) := fun a => by
    have hpr : ∀ v : Fin 8 → ℂ, AnalyticAt ℂ (fun w : Fin 8 → ℂ => (fun b : Fin 4 => w (Fin.natAdd 4 b))) v :=
      fun v => d4b_an_pi fun b => d4b_an_proj (Fin.natAdd 4 b) v
    exact ⟨fun p hp => d4b_an_sub (d4b_an_comp_of (analyticAt_fst.prod (d4b_an_comp_of analyticAt_snd (hpr p.2)))
        ((hEvF (finProdFinEquiv.symm a)).1 (p.1, fun b => p.2 (Fin.natAdd 4 b))
          ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hp.1, hp.2⟩))
        (d4b_an_comp_of analyticAt_snd (d4b_an_proj (Fin.castAdd 4 a) p.2)),
      fun p hp => d4b_an_sub (d4b_an_comp_of (analyticAt_fst.prod (d4b_an_comp_of analyticAt_snd (hpr p.2)))
        ((hEvF (finProdFinEquiv.symm a)).2.1 (p.1, fun b => p.2 (Fin.natAdd 4 b))
          ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hp.1, hp.2⟩))
        (d4b_an_comp_of analyticAt_snd (d4b_an_proj (Fin.castAdd 4 a) p.2))⟩
  have hG_jet : ∀ a : Fin 4, D4bJetEq Finset.univ V₈e N d_gbe (fun p => G₁ p a) (fun p => G₂ p a) := fun a l hl => by
    have hpull := hEng.2.2.1.1 8 4 Finset.univ Finset.univ V₈e (ball 0 rPt_e)
      (fun v b => v (Fin.natAdd 4 b)) (d_gbe + 1) _ hV₈eO isOpen_ball
      (fun b v _ => d4b_an_proj (Fin.natAdd 4 b) v) (fun _ hv => hv)
      (fun v _ hv0 b _ => hv0 (Fin.natAdd 4 b) (Finset.mem_univ _))
      ((hEvF (finProdFinEquiv.symm a)).2.2.2 l hl)
    refine (hId 8 Finset.univ V₈e hV₈eO).2.2.2.2.2.2.2.2.2.1 _ _ _ hpull fun v _ => ?_
    congr 1; funext ε; dsimp only [G₁, G₂, E1f, E2f]; simp only [d4b_pointEquiv_symm_apply]; ring
  have hEt_jet_raw := hEng.2.2.2.1 4 4 Finset.univ Finset.univ (ball 0 r0) V₈e r0 N d_gbe G₁ G₂ E1t E2t
    isOpen_ball hV₈eO hr0 (by omega)
    (fun a => (hG_an a).1) (fun a => (hG_an a).2) hG_jet
    (fun a u hu => d4b_an_comp_of (hηb u (hsub u hu)).1 (d4b_an_proj a _))
    (fun a u hu => d4b_an_comp_of (hηb u (hsub u hu)).2.1 (d4b_an_proj a _))
    (fun u hu => ⟨by
        change (fun b : Fin 4 => Fin.append u.2 (E1t u) (Fin.natAdd 4 b)) ∈ ball (0 : Fin 4 → ℂ) rPt_e
        have heq : (fun b : Fin 4 => Fin.append u.2 (E1t u) (Fin.natAdd 4 b)) = E1t u := funext fun b => Fin.append_right _ _ b
        rw [heq]; exact (hηb u (hsub u hu)).2.2.1,
      by
        change (fun b : Fin 4 => Fin.append u.2 (E2t u) (Fin.natAdd 4 b)) ∈ ball (0 : Fin 4 → ℂ) rPt_e
        have heq : (fun b : Fin 4 => Fin.append u.2 (E2t u) (Fin.natAdd 4 b)) = E2t u := funext fun b => Fin.append_right _ _ b
        rw [heq]; exact (hηb u (hsub u hu)).2.2.2.1⟩)
    (fun y hy => (hηb (0, y) (hsub (0, y) ⟨Metric.mem_ball_self hr0, hy⟩)).2.2.2.2.2.2.1)
    (fun y _ hy0 j _ => by
      refine Fin.addCases (m := 4) (n := 4) (fun k => by rw [Fin.append_left]; exact hy0 k (Finset.mem_univ k))
        (fun b => by
          have hyz : y = 0 := by ext k; exact hy0 k (Finset.mem_univ k)
          rw [Fin.append_right, hyz, hE1t_0]; rfl) j)
    (fun u hu => by
      ext a; dsimp only [G₁, G₂]
      have h1 := congrFun (hηb u (hsub u hu)).2.2.2.2.1 a
      have h2 := congrFun (hηb u (hsub u hu)).2.2.2.2.2.1 a
      simp only [Fin.append_left, Fin.append_right, h1, h2])
    (fun y hy => by
      have hd := (hηb (0, y) (hsub (0, y) ⟨Metric.mem_ball_self hr0, hy⟩)).2.2.2.2.2.2.2
      have hmat_eq : (Matrix.of fun a b : Fin 4 => k5PD (Fin.natAdd 4 b) (fun v => G₁ (0, v) a) (Fin.append y (E1t (0, y)))) =
          (Matrix.of fun a b : Fin 4 => k5PD b (fun z => E1f (0, z) a) (E1t (0, y))) := by
        ext a b
        have hmem_t := (hηb (0, y) (hsub (0, y) ⟨Metric.mem_ball_self hr0, hy⟩)).2.2.1
        let eb8 : Fin 8 → ℂ := Pi.single (Fin.natAdd 4 b) (1 : ℂ)
        let eb4 : Fin 4 → ℂ := Pi.single b (1 : ℂ)
        have hline : (fun t : ℂ => G₁ (0, Fin.append y (E1t (0, y)) + t • eb8) a) =
            (fun t : ℂ => E1f (0, E1t (0, y) + t • eb4) a - y a) := by
          funext t; dsimp only [G₁]
          have hl : (Fin.append y (E1t (0, y)) + t • eb8) (Fin.castAdd 4 a) = y a := by
            have hne : Fin.castAdd 4 a ≠ Fin.natAdd 4 b := fun h => by have := congrArg Fin.val h; simp at this; omega
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eb8, Pi.single_eq_of_ne hne, mul_zero, add_zero]
            exact Fin.append_left y (E1t (0, y)) a
          have hr : (fun s : Fin 4 => (Fin.append y (E1t (0, y)) + t • eb8) (Fin.natAdd 4 s)) = E1t (0, y) + t • eb4 := by
            ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eb8, eb4]
            rw [Fin.append_right]
            by_cases hsb : s = b
            · subst hsb; simp
            · have hne : Fin.natAdd 4 s ≠ Fin.natAdd 4 b := fun h => hsb (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
              rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hsb]
          rw [hl, hr]
        have hd1 : HasDerivAt (fun t : ℂ => G₁ (0, Fin.append y (E1t (0, y)) + t • eb8) a)
            (k5PD (Fin.natAdd 4 b) (fun v => G₁ (0, v) a) (Fin.append y (E1t (0, y)))) 0 := by
          have hl : HasDerivAt (fun t : ℂ => Fin.append y (E1t (0, y)) + t • eb8) eb8 0 := by
            have h1 := (hasDerivAt_const (0 : ℂ) (Fin.append y (E1t (0, y)))).add ((hasDerivAt_id (0 : ℂ)).smul_const eb8)
            rw [zero_add, one_smul] at h1; exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
          have hv8 : Fin.append y (E1t (0, y)) ∈ V₈e := by
            change (fun s : Fin 4 => Fin.append y (E1t (0, y)) (Fin.natAdd 4 s)) ∈ ball (0 : Fin 4 → ℂ) rPt_e
            have heq : (fun s : Fin 4 => Fin.append y (E1t (0, y)) (Fin.natAdd 4 s)) = E1t (0, y) := funext fun s => Fin.append_right _ _ s
            rw [heq]; exact hmem_t
          have hGa := (d4b_an_slice_snd ((hG_an a).1 (0, Fin.append y (E1t (0, y))) ⟨Metric.mem_ball_self hr0, hv8⟩)).differentiableAt.hasFDerivAt
          have hfd : HasFDerivAt (fun v => G₁ (0, v) a) (fderiv ℂ (fun v => G₁ (0, v) a) (Fin.append y (E1t (0, y))))
              (Fin.append y (E1t (0, y)) + (0 : ℂ) • eb8) := by
            rw [zero_smul, add_zero]; exact hGa
          exact (hfd.comp_hasDerivAt 0 hl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        have hd2 : HasDerivAt (fun t : ℂ => E1f (0, E1t (0, y) + t • eb4) a - y a)
            (k5PD b (fun z => E1f (0, z) a) (E1t (0, y))) 0 := by
          have hl : HasDerivAt (fun t : ℂ => E1t (0, y) + t • eb4) eb4 0 := by
            have h1 := (hasDerivAt_const (0 : ℂ) (E1t (0, y))).add ((hasDerivAt_id (0 : ℂ)).smul_const eb4)
            rw [zero_add, one_smul] at h1; exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
          have hEa := (d4b_an_slice_snd ((hEvF (finProdFinEquiv.symm a)).1 (0, E1t (0, y))
            ⟨Metric.mem_ball_self hrε_e, hmem_t⟩)).differentiableAt.hasFDerivAt
          have hfd : HasFDerivAt (fun z => E1f (0, z) a) (fderiv ℂ (fun z => E1f (0, z) a) (E1t (0, y)))
              (E1t (0, y) + (0 : ℂ) • eb4) := by
            rw [zero_smul, add_zero]; exact hEa
          have hsub := (hfd.comp_hasDerivAt 0 hl).sub (hasDerivAt_const (0 : ℂ) (y a))
          rw [sub_zero] at hsub; exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        rw [hline] at hd1; exact hd1.unique hd2
      rw [hmat_eq]; exact hd)
  refine ⟨r0, r0, hr0, hr0, le_trans (min_le_right _ _) (min_le_left _ _), le_trans (min_le_right _ _) (min_le_right _ _),
    fun u hu => ⟨(hηb u (hsub u hu)).2.2.1, (hηb u (hsub u hu)).2.2.2.1⟩, fun a => ?_⟩
  have ha_eq : ∀ (Y : StoredRayTuple ℂ) (y : Fin 4 → ℂ),
      storedEval Y true (d4bPointEquiv y) a = d4bPointEquiv.symm (storedEval Y true (d4bPointEquiv y)) (finProdFinEquiv a) := fun Y y => by
    simp [d4b_pointEquiv_symm_apply]
  exact ⟨fun u hu => (d4b_an_comp_of (hηb u (hsub u hu)).1 (d4b_an_proj (finProdFinEquiv a) _)).congr (Eventually.of_forall fun v => (ha_eq _ _).symm),
    fun u hu => (d4b_an_comp_of (hηb u (hsub u hu)).2.1 (d4b_an_proj (finProdFinEquiv a) _)).congr (Eventually.of_forall fun v => (ha_eq _ _).symm),
    fun y hy => by rw [ha_eq, ha_eq]; exact congrFun (hηb (0, y) (hsub (0, y) ⟨Metric.mem_ball_self hr0, hy⟩)).2.2.2.2.2.2.1 (finProdFinEquiv a),
    d4b_jet_mono hCalc isOpen_ball (by omega) (fun l hl => (hId 4 Finset.univ (ball 0 r0) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _
      (hEt_jet_raw (finProdFinEquiv a) l hl) fun y _ => by congr 1; funext ε; simp only [E1t, E2t, ha_eq])⟩

/-! ## Section 3: Post-Evaluation `.graph` and `.graphDirectionInverse` -/

private theorem d4b_step3a_post_eval_phi
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {N d d_eval_t : ℕ} (hd_le_et : d + N ≤ d_eval_t)
    (D₁ : GenerationDomains) (norm₁ : ℂ → RayTuple K5Chart)
    (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hCen₁ : IsActualCentralStorage D₁ (Y₁ 0) (norm₁ 0))
    {rε₂ rPt₁ R₁ rPt_e rε_t rPt_t : ℝ}
    (_hrε₂ : 0 < rε₂) (hrPt_t : 0 < rPt_t) (_h1R₁ : 1 < R₁)
    (hrε₂_le : rε₂ ≤ rε_t) (hrPt_e_le : rPt_e ≤ rPt₁)
    (hEt_mem : ∀ u ∈ ball (0 : ℂ) rε_t ×ˢ ball (0 : Fin 4 → ℂ) rPt_t,
      d4bPointEquiv.symm (storedEval (Y₁ u.1) true (d4bPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) rPt_e ∧
      d4bPointEquiv.symm (storedEval (Y₂ u.1) true (d4bPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) rPt_e)
    (hEvT : ∀ a : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₁ u.1) true (d4bPointEquiv u.2) a) (ball 0 rε_t ×ˢ ball 0 rPt_t) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₂ u.1) true (d4bPointEquiv u.2) a) (ball 0 rε_t ×ˢ ball 0 rPt_t) ∧
      (∀ y ∈ ball (0 : Fin 4 → ℂ) rPt_t,
        storedEval (Y₁ 0) true (d4bPointEquiv y) a = storedEval (Y₂ 0) true (d4bPointEquiv y) a) ∧
      D4bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt_t) N d_eval_t
        (fun u => storedEval (Y₁ u.1) true (d4bPointEquiv u.2) a)
        (fun u => storedEval (Y₂ u.1) true (d4bPointEquiv u.2) a)) :
    let U₆₁ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₁) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁}
    let U₆₂ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_t) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁}
    let Φ₁ : ℂ × (Fin 6 → ℂ) → (Fin 6 → ℂ) := fun u =>
      Fin.append (d4bPointEquiv.symm (storedEval (Y₁ u.1) true (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))))) ![u.2 4, u.2 5]
    let Φ₂ : ℂ × (Fin 6 → ℂ) → (Fin 6 → ℂ) := fun u =>
      Fin.append (d4bPointEquiv.symm (storedEval (Y₂ u.1) true (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))))) ![u.2 4, u.2 5]
    (∀ u ∈ ball (0 : ℂ) rε₂ ×ˢ U₆₂, Φ₁ u ∈ U₆₁ ∧ Φ₂ u ∈ U₆₁) ∧
    (∀ j : Fin 6, AnalyticOnNhd ℂ (fun u => Φ₁ u j) (ball 0 rε₂ ×ˢ U₆₂) ∧ AnalyticOnNhd ℂ (fun u => Φ₂ u j) (ball 0 rε₂ ×ˢ U₆₂)) ∧
    (∀ j : Fin 6, D4bJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆₂ N (d + N) (fun u => Φ₁ u j) (fun u => Φ₂ u j)) ∧
    (∀ w ∈ U₆₂, Φ₁ (0, w) = Φ₂ (0, w)) ∧
    (∀ w ∈ U₆₂, (∀ s ∈ ({0, 1, 2, 3} : Finset (Fin 6)), w s = 0) → ∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 6)), Φ₁ (0, w) j = 0) := by
  intro U₆₁ U₆₂ Φ₁ Φ₂
  let S6 : Finset (Fin 6) := {0, 1, 2, 3}
  have hU₆₂O : IsOpen U₆₂ := d4b_isOpen_U6 rPt_t R₁
  have hproj4 : ∀ w ∈ U₆₂, (fun k : Fin 4 => w (Fin.castAdd 2 k)) ∈ ball (0 : Fin 4 → ℂ) rPt_t := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hrPt_t]; exact hw.1
  have hpt : ∀ w : Fin 6 → ℂ, (fun idx : Index => w (Fin.castAdd 2 (finProdFinEquiv idx))) = d4bPointEquiv (fun s => w (Fin.castAdd 2 s)) :=
    fun w => by ext idx; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hm := hEt_mem (u.1, fun k => u.2 (Fin.castAdd 2 k)) ⟨Metric.ball_subset_ball hrε₂_le hu.1, hproj4 u.2 hu.2⟩
    constructor
    · refine ⟨fun k => ?_, by simpa [Φ₁, d4b_append_4] using hu.2.2.1, by simpa [Φ₁, d4b_append_5] using hu.2.2.2⟩
      rw [show Φ₁ u (Fin.castAdd 2 k) = d4bPointEquiv.symm (storedEval (Y₁ u.1) true (d4bPointEquiv (fun k => u.2 (Fin.castAdd 2 k)))) k from
        (Fin.append_left _ _ k).trans (by rw [hpt])]
      exact lt_of_le_of_lt (norm_le_pi_norm _ k) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hm.1) hrPt_e_le)
    · refine ⟨fun k => ?_, by simpa [Φ₂, d4b_append_4] using hu.2.2.1, by simpa [Φ₂, d4b_append_5] using hu.2.2.2⟩
      rw [show Φ₂ u (Fin.castAdd 2 k) = d4bPointEquiv.symm (storedEval (Y₂ u.1) true (d4bPointEquiv (fun k => u.2 (Fin.castAdd 2 k)))) k from
        (Fin.append_left _ _ k).trans (by rw [hpt])]
      exact lt_of_le_of_lt (norm_le_pi_norm _ k) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hm.2) hrPt_e_le)
  · intro j
    exact Fin.addCases (m := 4) (n := 2)
      (fun k => by
        have hpr : ∀ u : ℂ × (Fin 6 → ℂ), AnalyticAt ℂ (fun q : ℂ × (Fin 6 → ℂ) => (q.1, fun s : Fin 4 => q.2 (Fin.castAdd 2 s))) u :=
          fun u => analyticAt_fst.prod (d4b_an_pi fun s => d4b_an_comp_of analyticAt_snd (d4b_an_proj (Fin.castAdd 2 s) u.2))
        have e1 : (fun u => Φ₁ u (Fin.castAdd 2 k)) = fun u => storedEval (Y₁ u.1) true (d4bPointEquiv (fun s => u.2 (Fin.castAdd 2 s))) (finProdFinEquiv.symm k) :=
          funext fun u => by dsimp only [Φ₁]; rw [Fin.append_left, d4b_pointEquiv_symm_apply, hpt]
        have e2 : (fun u => Φ₂ u (Fin.castAdd 2 k)) = fun u => storedEval (Y₂ u.1) true (d4bPointEquiv (fun s => u.2 (Fin.castAdd 2 s))) (finProdFinEquiv.symm k) :=
          funext fun u => by dsimp only [Φ₂]; rw [Fin.append_left, d4b_pointEquiv_symm_apply, hpt]
        rw [e1, e2]
        exact ⟨fun u hu => d4b_an_comp_of (hpr u) ((hEvT (finProdFinEquiv.symm k)).1 _ ⟨Metric.ball_subset_ball hrε₂_le hu.1, hproj4 u.2 hu.2⟩),
          fun u hu => d4b_an_comp_of (hpr u) ((hEvT (finProdFinEquiv.symm k)).2.1 _ ⟨Metric.ball_subset_ball hrε₂_le hu.1, hproj4 u.2 hu.2⟩)⟩)
      (fun b => by
        fin_cases b
        · change AnalyticOnNhd ℂ (fun u => Φ₁ u (Fin.natAdd 4 (0 : Fin 2))) _ ∧ AnalyticOnNhd ℂ (fun u => Φ₂ u (Fin.natAdd 4 (0 : Fin 2))) _
          have e1 : (fun u => Φ₁ u (Fin.natAdd 4 (0 : Fin 2))) = fun u => u.2 4 := funext fun u => Fin.append_right _ _ (0 : Fin 2)
          have e2 : (fun u => Φ₂ u (Fin.natAdd 4 (0 : Fin 2))) = fun u => u.2 4 := funext fun u => Fin.append_right _ _ (0 : Fin 2)
          rw [e1, e2]; exact ⟨fun u _ => d4b_an_comp_of analyticAt_snd (d4b_an_proj 4 u.2), fun u _ => d4b_an_comp_of analyticAt_snd (d4b_an_proj 4 u.2)⟩
        · change AnalyticOnNhd ℂ (fun u => Φ₁ u (Fin.natAdd 4 (1 : Fin 2))) _ ∧ AnalyticOnNhd ℂ (fun u => Φ₂ u (Fin.natAdd 4 (1 : Fin 2))) _
          have e1 : (fun u => Φ₁ u (Fin.natAdd 4 (1 : Fin 2))) = fun u => u.2 5 := funext fun u => Fin.append_right _ _ (1 : Fin 2)
          have e2 : (fun u => Φ₂ u (Fin.natAdd 4 (1 : Fin 2))) = fun u => u.2 5 := funext fun u => Fin.append_right _ _ (1 : Fin 2)
          rw [e1, e2]; exact ⟨fun u _ => d4b_an_comp_of analyticAt_snd (d4b_an_proj 5 u.2), fun u _ => d4b_an_comp_of analyticAt_snd (d4b_an_proj 5 u.2)⟩) j
  · intro j
    exact Fin.addCases (m := 4) (n := 2)
      (fun k l hl => by
        have hpull := hEng.2.2.1.1 6 4 S6 Finset.univ U₆₂ (ball 0 rPt_t)
          (fun w s => w (Fin.castAdd 2 s)) (d + N + 1) _ hU₆₂O isOpen_ball
          (fun s w _ => d4b_an_proj (Fin.castAdd 2 s) w) hproj4
          (fun w _ hw0 s _ => hw0 (Fin.castAdd 2 s) (by fin_cases s <;> decide))
          (d4b_jet_mono hCalc isOpen_ball hd_le_et (hEvT (finProdFinEquiv.symm k)).2.2.2 l hl)
        refine (hId 6 S6 U₆₂ hU₆₂O).2.2.2.2.2.2.2.2.2.1 _ _ _ hpull fun w _ => ?_
        congr 1; funext ε; dsimp only [Φ₁, Φ₂]; rw [Fin.append_left, Fin.append_left, d4b_pointEquiv_symm_apply, d4b_pointEquiv_symm_apply, hpt])
      (fun b l _ => by
        fin_cases b
        · change (fun w => ampTaylorCoeff (fun ε => Φ₁ (ε, w) 4 - Φ₂ (ε, w) 4) l) ∈ k5LocIdeal S6 U₆₂ (d + N + 1)
          have e : (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε => Φ₁ (ε, w) 4 - Φ₂ (ε, w) 4) l) = fun _ => 0 :=
            funext fun w => by simp [Φ₁, Φ₂, d4b_append_4, ampTaylorCoeff]
          rw [e]; exact d4b_ideal_zero hU₆₂O _
        · change (fun w => ampTaylorCoeff (fun ε => Φ₁ (ε, w) 5 - Φ₂ (ε, w) 5) l) ∈ k5LocIdeal S6 U₆₂ (d + N + 1)
          have e : (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε => Φ₁ (ε, w) 5 - Φ₂ (ε, w) 5) l) = fun _ => 0 :=
            funext fun w => by simp [Φ₁, Φ₂, d4b_append_5, ampTaylorCoeff]
          rw [e]; exact d4b_ideal_zero hU₆₂O _) j
  · intro w hw
    ext j; refine Fin.addCases (m := 4) (n := 2) (fun k => ?_) (fun b => by fin_cases b <;> exact (Fin.append_right _ _ _).trans (Fin.append_right _ _ _).symm) j
    dsimp only [Φ₁, Φ₂]; rw [Fin.append_left, Fin.append_left, d4b_pointEquiv_symm_apply, d4b_pointEquiv_symm_apply, hpt]
    exact (hEvT (finProdFinEquiv.symm k)).2.2.1 _ (hproj4 w hw)
  · intro w _ hw0 j
    have hx0 : (fun idx : Index => w (Fin.castAdd 2 (finProdFinEquiv idx))) = 0 := by
      ext idx; exact hw0 (Fin.castAdd 2 (finProdFinEquiv idx)) (by generalize finProdFinEquiv idx = k; fin_cases k <;> decide)
    exact Fin.addCases (m := 4) (n := 2)
      (fun k _ => by dsimp only [Φ₁]; rw [Fin.append_left, hx0, hCen₁.2.1, map_zero]; rfl)
      (fun b hb => by fin_cases b <;> exact absurd hb (by decide)) j

private theorem d4b_step3b_post_eval_eq
    (P : GenerationPresentation) (Λ : ℂ)
    (D₁ D₂ : GenerationDomains) (L₁ L₂ : FiniteSourceMetricLift)
    (A₁ A₂ : FinitePhysicalRayFlow) (norm₁ norm₂ : ℂ → RayTuple K5Chart)
    (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hDom₁ : HasCommonSkyBuffer D₁) (hDom₂ : HasCommonSkyBuffer D₂)
    {rε_l rε₂ rPt_t rPt_e rPt₁ R₁ : ℝ}
    (hrε₂_l : rε₂ ≤ rε_l) (hrPt_t_le : rPt_t ≤ rPt_e) (hrPt_e_le : rPt_e ≤ rPt₁)
    (hrPt₁_le : rPt₁ ≤ min D₁.pointRadius D₂.pointRadius)
    (hR₁_le : R₁ ≤ min D₁.directionRadius D₂.directionRadius)
    (hEvL : ∀ ε ∈ ball (0 : ℂ) rε_l,
      (IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ ε)) D₁ (Y₁ ε) ∧
       IsLaunchChartNormalization P D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (norm₁ ε) ∧
       IsPrescribedAuxiliaryMetric D₁ (Y₁ ε) (L₁.metric ε) ∧
       IsStoredRayGeometry D₁ (Y₁ ε) (norm₁ ε)) ∧
      (IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
       IsLaunchChartNormalization P D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
       IsPrescribedAuxiliaryMetric D₂ (Y₂ ε) (L₂.metric ε) ∧
       IsStoredRayGeometry D₂ (Y₂ ε) (norm₂ ε))) :
    let U₆₂ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_t) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁}
    let Φ₁ : ℂ × (Fin 6 → ℂ) → (Fin 6 → ℂ) := fun u =>
      Fin.append (d4bPointEquiv.symm (storedEval (Y₁ u.1) true (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))))) ![u.2 4, u.2 5]
    let Φ₂ : ℂ × (Fin 6 → ℂ) → (Fin 6 → ℂ) := fun u =>
      Fin.append (d4bPointEquiv.symm (storedEval (Y₂ u.1) true (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))))) ![u.2 4, u.2 5]
    ∀ i, ∀ u ∈ ball (0 : ℂ) rε₂ ×ˢ U₆₂,
      Y₁ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]) =
        Y₁ u.1 (.graphBeforeEvaluation i) (fun idx => Φ₁ u (Fin.castAdd 2 (finProdFinEquiv idx)), ![Φ₁ u 4, Φ₁ u 5]) ∧
      Y₂ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]) =
        Y₂ u.1 (.graphBeforeEvaluation i) (fun idx => Φ₂ u (Fin.castAdd 2 (finProdFinEquiv idx)), ![Φ₂ u 4, Φ₂ u 5]) ∧
      ∀ s : Fin 2,
        Y₁ u.1 (.graphDirectionInverse i s) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]) =
          preEvaluationOldAngle (Y₁ u.1) i (fun idx => Φ₁ u (Fin.castAdd 2 (finProdFinEquiv idx))) ![Φ₁ u 4, Φ₁ u 5] s ∧
        Y₂ u.1 (.graphDirectionInverse i s) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]) =
          preEvaluationOldAngle (Y₂ u.1) i (fun idx => Φ₂ u (Fin.castAdd 2 (finProdFinEquiv idx))) ![Φ₂ u 4, Φ₂ u 5] s := by
  intro U₆₂ Φ₁ Φ₂ i u hu
  have hε : u.1 ∈ ball (0 : ℂ) rε_l := Metric.ball_subset_ball hrε₂_l hu.1
  let x : MPt := fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))
  let q : K5Dir := ![u.2 4, u.2 5]
  have hx1 : x ∈ ball (0 : MPt) D₁.pointRadius := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hDom₁.1]
    intro idx; exact lt_of_lt_of_le (hu.2.1 (finProdFinEquiv idx)) (le_trans hrPt_t_le (le_trans hrPt_e_le (le_trans hrPt₁_le (min_le_left _ _))))
  have hx2 : x ∈ ball (0 : MPt) D₂.pointRadius := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hDom₂.1]
    intro idx; exact lt_of_lt_of_le (hu.2.1 (finProdFinEquiv idx)) (le_trans hrPt_t_le (le_trans hrPt_e_le (le_trans hrPt₁_le (min_le_right _ _))))
  have hq1 : ‖q‖ < D₁.directionRadius := by
    rw [pi_norm_lt_iff (lt_trans zero_lt_one hDom₁.2.1)]
    intro s; fin_cases s
    · exact lt_of_lt_of_le hu.2.2.1 (le_trans hR₁_le (min_le_left _ _))
    · exact lt_of_lt_of_le hu.2.2.2 (le_trans hR₁_le (min_le_left _ _))
  have hq2 : ‖q‖ < D₂.directionRadius := by
    rw [pi_norm_lt_iff (lt_trans zero_lt_one hDom₂.2.1)]
    intro s; fin_cases s
    · exact lt_of_lt_of_le hu.2.2.1 (le_trans hR₁_le (min_le_right _ _))
    · exact lt_of_lt_of_le hu.2.2.2 (le_trans hR₁_le (min_le_right _ _))
  have hΦ1_pair : ((fun idx => Φ₁ u (Fin.castAdd 2 (finProdFinEquiv idx))), ![Φ₁ u 4, Φ₁ u 5]) = (storedEval (Y₁ u.1) true x, q) := by
    apply Prod.ext
    · ext idx; simp [Φ₁, Fin.append_left, d4b_pointEquiv_symm_apply, x]
    · ext s; fin_cases s <;> simp [Φ₁, d4b_append_4, d4b_append_5, q]
  have hΦ2_pair : ((fun idx => Φ₂ u (Fin.castAdd 2 (finProdFinEquiv idx))), ![Φ₂ u 4, Φ₂ u 5]) = (storedEval (Y₂ u.1) true x, q) := by
    apply Prod.ext
    · ext idx; simp [Φ₂, Fin.append_left, d4b_pointEquiv_symm_apply, x]
    · ext s; fin_cases s <;> simp [Φ₂, d4b_append_4, d4b_append_5, q]
  have hl1 := (hEvL u.1 hε).1.2.1.2.2 x hx1
  have hl2 := (hEvL u.1 hε).2.2.1.2.2 x hx2
  refine ⟨?_, ?_, fun s => ⟨?_, ?_⟩⟩
  · rw [hΦ1_pair]; exact (hl1.2.2.2.2 i q hq1).2.2.2.2.2.1
  · rw [hΦ2_pair]; exact (hl2.2.2.2.2 i q hq2).2.2.2.2.2.1
  · rw [show (fun idx => Φ₁ u (Fin.castAdd 2 (finProdFinEquiv idx))) = storedEval (Y₁ u.1) true x from congrArg Prod.fst hΦ1_pair,
      show ![Φ₁ u 4, Φ₁ u 5] = q from congrArg Prod.snd hΦ1_pair]
    simp only [preEvaluationOldAngle, hl1.1]; rfl
  · rw [show (fun idx => Φ₂ u (Fin.castAdd 2 (finProdFinEquiv idx))) = storedEval (Y₂ u.1) true x from congrArg Prod.fst hΦ2_pair,
      show ![Φ₂ u 4, Φ₂ u 5] = q from congrArg Prod.snd hΦ2_pair]
    simp only [preEvaluationOldAngle, hl2.1]; rfl

private theorem d4b_step3c_compose_fin6
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {N d d_pre : ℕ} (hd_le : d + N ≤ d_pre)
    {rε₁ rε₂ rPt₁ rPt₂ R₁ : ℝ} (hrε₂ : 0 < rε₂) (hrε₂_le : rε₂ ≤ rε₁)
    (Φ₁ Φ₂ : ℂ × (Fin 6 → ℂ) → (Fin 6 → ℂ))
    (G₁ G₂ H₁ H₂ : ℂ × (Fin 6 → ℂ) → ℂ)
    (hΦ_mem : ∀ u ∈ ball (0 : ℂ) rε₂ ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₂) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁},
      Φ₁ u ∈ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₁) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁} ∧
      Φ₂ u ∈ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₁) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁})
    (hΦ_an : ∀ j : Fin 6,
      AnalyticOnNhd ℂ (fun u => Φ₁ u j) (ball 0 rε₂ ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₂) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁}) ∧
      AnalyticOnNhd ℂ (fun u => Φ₂ u j) (ball 0 rε₂ ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₂) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁}))
    (hΦ_jet : ∀ j : Fin 6, D4bJetEq ({0, 1, 2, 3} : Finset (Fin 6))
      {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₂) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁} N (d + N) (fun u => Φ₁ u j) (fun u => Φ₂ u j))
    (hΦ0_eq : ∀ w ∈ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₂) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁}, Φ₁ (0, w) = Φ₂ (0, w))
    (hΦ0_sky : ∀ w ∈ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₂) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁},
      (∀ s ∈ ({0, 1, 2, 3} : Finset (Fin 6)), w s = 0) → ∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 6)), Φ₁ (0, w) j = 0)
    (hG_an1 : AnalyticOnNhd ℂ G₁ (ball 0 rε₁ ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₁) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁}))
    (hG_an2 : AnalyticOnNhd ℂ G₂ (ball 0 rε₁ ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₁) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁}))
    (hG_jet : D4bJetEq ({0, 1, 2, 3} : Finset (Fin 6))
      {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₁) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁} N d_pre G₁ G₂)
    (hH_eq : ∀ u ∈ ball (0 : ℂ) rε₂ ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₂) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁},
      H₁ u = G₁ (u.1, Φ₁ u) ∧ H₂ u = G₂ (u.1, Φ₂ u)) :
    let U₆₂ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₂) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁}
    AnalyticOnNhd ℂ H₁ (ball 0 rε₂ ×ˢ U₆₂) ∧
    AnalyticOnNhd ℂ H₂ (ball 0 rε₂ ×ˢ U₆₂) ∧
    D4bJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆₂ N d H₁ H₂ := by
  let S6 : Finset (Fin 6) := {0, 1, 2, 3}
  let U₆₁ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₁) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁}
  let U₆₂ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₂) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁}
  have hU₆₁O : IsOpen U₆₁ := d4b_isOpen_U6 rPt₁ R₁
  have hU₆₂O : IsOpen U₆₂ := d4b_isOpen_U6 rPt₂ R₁
  have hc := hEng.2.2.1.2 6 6 S6 S6 U₆₂ U₆₁ rε₂ N (d + N) Φ₁ Φ₂ G₁ G₂
    hU₆₂O hU₆₁O hrε₂ (Nat.le_add_left N d) (fun j => (hΦ_an j).1) (fun j => (hΦ_an j).2)
    hΦ_mem hΦ0_eq hΦ0_sky hΦ_jet
    (fun u hu => hG_an1 u ⟨Metric.ball_subset_ball hrε₂_le hu.1, hu.2⟩)
    (fun u hu => hG_an2 u ⟨Metric.ball_subset_ball hrε₂_le hu.1, hu.2⟩)
    (d4b_jet_mono hCalc hU₆₁O hd_le hG_jet)
  rw [Nat.add_sub_cancel] at hc
  refine ⟨fun u hu => (d4b_an_comp_of (analyticAt_fst.prod (d4b_an_pi fun j => (hΦ_an j).1 u hu))
      (hG_an1 (u.1, Φ₁ u) ⟨Metric.ball_subset_ball hrε₂_le hu.1, (hΦ_mem u hu).1⟩)).congr
      (Filter.Eventually.mono ((isOpen_ball.prod hU₆₂O).mem_nhds hu) fun v hv => (hH_eq v hv).1.symm),
    fun u hu => (d4b_an_comp_of (analyticAt_fst.prod (d4b_an_pi fun j => (hΦ_an j).2 u hu))
      (hG_an2 (u.1, Φ₂ u) ⟨Metric.ball_subset_ball hrε₂_le hu.1, (hΦ_mem u hu).2⟩)).congr
      (Filter.Eventually.mono ((isOpen_ball.prod hU₆₂O).mem_nhds hu) fun v hv => (hH_eq v hv).2.symm),
    fun l hl => (hId 6 S6 U₆₂ hU₆₂O).2.2.2.2.2.2.2.2.2.1 _ _ _ (hc l hl) fun w hw =>
      d4b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε₂))
        fun ε hε => by dsimp only; rw [(hH_eq (ε, w) ⟨hε, hw⟩).1, (hH_eq (ε, w) ⟨hε, hw⟩).2]) l⟩

private theorem d4b_step3_post_eval_graph
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    {N d d_u d_gbe d_eval_t : ℕ}
    (hd_le_u : d + N ≤ d_u) (hd_le_gbe : d + N ≤ d_gbe) (hd_le_et : d + N ≤ d_eval_t)
    (P : GenerationPresentation) (Λ : ℂ)
    (D₁ D₂ : GenerationDomains) (L₁ L₂ : FiniteSourceMetricLift)
    (A₁ A₂ : FinitePhysicalRayFlow)
    (norm₁ norm₂ : ℂ → RayTuple K5Chart)
    (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hDom₁ : HasCommonSkyBuffer D₁) (hDom₂ : HasCommonSkyBuffer D₂)
    (hCen₁ : IsActualCentralStorage D₁ (Y₁ 0) (norm₁ 0))
    (hEv₁ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ ε)) D₁ (Y₁ ε) ∧
      IsLaunchChartNormalization P D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (norm₁ ε) ∧
      IsPrescribedAuxiliaryMetric D₁ (Y₁ ε) (L₁.metric ε) ∧
      IsStoredRayGeometry D₁ (Y₁ ε) (norm₁ ε))
    (hEv₂ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
      IsLaunchChartNormalization P D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsPrescribedAuxiliaryMetric D₂ (Y₂ ε) (L₂.metric ε) ∧
      IsStoredRayGeometry D₂ (Y₂ ε) (norm₂ ε))
    {rε₁ rPt₁ R₁ rε_e rPt_e rε_t rPt_t : ℝ}
    (hrε_t : 0 < rε_t) (hrPt_t : 0 < rPt_t) (h1R₁ : 1 < R₁)
    (hrε_t_le : rε_t ≤ rε_e) (hrε_e_le : rε_e ≤ rε₁)
    (hrPt_t_le : rPt_t ≤ rPt_e) (hrPt_e_le : rPt_e ≤ rPt₁)
    (hrPt₁_le : rPt₁ ≤ min D₁.pointRadius D₂.pointRadius)
    (hR₁_le : R₁ ≤ min D₁.directionRadius D₂.directionRadius)
    (hPre : ∀ i : K5Chart,
      let U₆₁ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₁) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁}
      (∀ s : Fin 2,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
          preEvaluationOldAngle (Y₁ u.1) i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5] s)
          (ball 0 rε₁ ×ˢ U₆₁) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
          preEvaluationOldAngle (Y₂ u.1) i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5] s)
          (ball 0 rε₁ ×ˢ U₆₁) ∧
        (∀ w ∈ U₆₁,
          preEvaluationOldAngle (Y₁ 0) i (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5] s =
          preEvaluationOldAngle (Y₂ 0) i (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5] s) ∧
        D4bJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆₁ N d_u
          (fun u => preEvaluationOldAngle (Y₁ u.1) i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5] s)
          (fun u => preEvaluationOldAngle (Y₂ u.1) i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5] s)) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        Y₁ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
        (ball 0 rε₁ ×ˢ U₆₁) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        Y₂ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
        (ball 0 rε₁ ×ˢ U₆₁) ∧
      (∀ w ∈ U₆₁,
        Y₁ 0 (.graphBeforeEvaluation i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]) =
        Y₂ 0 (.graphBeforeEvaluation i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) ∧
      D4bJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆₁ N d_gbe
        (fun u => Y₁ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
        (fun u => Y₂ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])))
    (hEt_mem : ∀ u ∈ ball (0 : ℂ) rε_t ×ˢ ball (0 : Fin 4 → ℂ) rPt_t,
      d4bPointEquiv.symm (storedEval (Y₁ u.1) true (d4bPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) rPt_e ∧
      d4bPointEquiv.symm (storedEval (Y₂ u.1) true (d4bPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) rPt_e)
    (hEvT : ∀ a : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₁ u.1) true (d4bPointEquiv u.2) a) (ball 0 rε_t ×ˢ ball 0 rPt_t) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₂ u.1) true (d4bPointEquiv u.2) a) (ball 0 rε_t ×ˢ ball 0 rPt_t) ∧
      (∀ y ∈ ball (0 : Fin 4 → ℂ) rPt_t,
        storedEval (Y₁ 0) true (d4bPointEquiv y) a = storedEval (Y₂ 0) true (d4bPointEquiv y) a) ∧
      D4bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt_t) N d_eval_t
        (fun u => storedEval (Y₁ u.1) true (d4bPointEquiv u.2) a)
        (fun u => storedEval (Y₂ u.1) true (d4bPointEquiv u.2) a)) :
    ∃ rε rPt R' : ℝ, 0 < rε ∧ 0 < rPt ∧ 1 < R' ∧
      rPt ≤ min D₁.pointRadius D₂.pointRadius ∧
      R' ≤ min D₁.directionRadius D₂.directionRadius ∧
      let U₆ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}
      (∀ i, ∀ l ≤ N,
        (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
          Y₁ ε (.graph i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]) -
          Y₂ ε (.graph i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) l) ∈
          k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6)) U₆ (d + 1) ∧
        (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
          Y₁ ε (.graphBeforeEvaluation i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]) -
          Y₂ ε (.graphBeforeEvaluation i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) l) ∈
          k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6)) U₆ (d + 1) ∧
        ∀ q' : Fin 2,
          (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
            Y₁ ε (.graphDirectionInverse i q') (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]) -
            Y₂ ε (.graphDirectionInverse i q') (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) l) ∈
            k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6)) U₆ (d + 1)) ∧
      (∀ i, ∀ q : K5Dir, ‖q‖ ≤ 1 →
        SpatialJetEqAtMarkV2 N d
          (fun x => jetTrunc N (fun ε => Y₁ ε (.graph i) (x, q)))
          (fun x => jetTrunc N (fun ε => Y₂ ε (.graph i) (x, q))) ∧
        SpatialJetEqAtMarkV2 N d
          (fun x => jetTrunc N (fun ε => Y₁ ε (.graphBeforeEvaluation i) (x, q)))
          (fun x => jetTrunc N (fun ε => Y₂ ε (.graphBeforeEvaluation i) (x, q))) ∧
        ∀ q' : Fin 2, SpatialJetEqAtMarkV2 N d
          (fun x => jetTrunc N (fun ε => Y₁ ε (.graphDirectionInverse i q') (x, q)))
          (fun x => jetTrunc N (fun ε => Y₂ ε (.graphDirectionInverse i q') (x, q)))) := by
  let S6 : Finset (Fin 6) := {0, 1, 2, 3}
  let U₆₁ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₁) ∧ ‖w 4‖ < R₁ ∧ ‖w 5‖ < R₁}
  have hU₆₁O : IsOpen U₆₁ := d4b_isOpen_U6 rPt₁ R₁
  obtain ⟨rε_l, hrε_l, hEvL⟩ := Metric.eventually_nhds_iff_ball.mp (hEv₁.and hEv₂)
  let rε₂ := min rε_l rε_t
  let rPt₂ := rPt_t
  let R₂ := R₁
  have hrε₂ : 0 < rε₂ := lt_min hrε_l hrε_t
  have hrPt₂ : 0 < rPt₂ := hrPt_t
  have h1R₂ : 1 < R₂ := h1R₁
  let U₆₂ : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt₂) ∧ ‖w 4‖ < R₂ ∧ ‖w 5‖ < R₂}
  have hU₆₂O : IsOpen U₆₂ := d4b_isOpen_U6 rPt₂ R₂
  have hU₆₂_sub : U₆₂ ⊆ U₆₁ := fun w hw =>
    ⟨fun k => lt_of_lt_of_le (hw.1 k) (le_trans hrPt_t_le hrPt_e_le), hw.2.1, hw.2.2⟩
  let Φ₁ : ℂ × (Fin 6 → ℂ) → (Fin 6 → ℂ) := fun u =>
    Fin.append (d4bPointEquiv.symm (storedEval (Y₁ u.1) true (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))))) ![u.2 4, u.2 5]
  let Φ₂ : ℂ × (Fin 6 → ℂ) → (Fin 6 → ℂ) := fun u =>
    Fin.append (d4bPointEquiv.symm (storedEval (Y₂ u.1) true (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))))) ![u.2 4, u.2 5]
  obtain ⟨hΦ_mem, hΦ_an, hΦ_jet, hΦ0_eq, hΦ0_sky⟩ :=
    d4b_step3a_post_eval_phi hCalc hEng hId hd_le_et D₁ norm₁ Y₁ Y₂ hCen₁
      hrε₂ hrPt_t h1R₁ (min_le_right _ _) hrPt_e_le hEt_mem hEvT
  have hGr_eq := d4b_step3b_post_eval_eq P Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
    hDom₁ hDom₂ (rε₂ := rε₂) (min_le_left rε_l rε_t) hrPt_t_le hrPt_e_le hrPt₁_le hR₁_le hEvL
  have hrε₂_le : rε₂ ≤ rε₁ := le_trans (min_le_right _ _) (le_trans hrε_t_le hrε_e_le)
  have hGr_jet := fun i => d4b_step3c_compose_fin6 hCalc hEng hId hd_le_gbe hrε₂ hrε₂_le Φ₁ Φ₂
    (fun u => Y₁ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
    (fun u => Y₂ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
    (fun u => Y₁ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
    (fun u => Y₂ u.1 (.graph i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
    hΦ_mem hΦ_an hΦ_jet hΦ0_eq hΦ0_sky (hPre i).2.1 (hPre i).2.2.1 (hPre i).2.2.2.2
    (fun u hu => ⟨(hGr_eq i u hu).1, (hGr_eq i u hu).2.1⟩)
  have hDir_jet := fun i (s : Fin 2) => d4b_step3c_compose_fin6 hCalc hEng hId hd_le_u hrε₂ hrε₂_le Φ₁ Φ₂
    (fun u => preEvaluationOldAngle (Y₁ u.1) i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5] s)
    (fun u => preEvaluationOldAngle (Y₂ u.1) i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5] s)
    (fun u => Y₁ u.1 (.graphDirectionInverse i s) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
    (fun u => Y₂ u.1 (.graphDirectionInverse i s) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
    hΦ_mem hΦ_an hΦ_jet hΦ0_eq hΦ0_sky ((hPre i).1 s).1 ((hPre i).1 s).2.1 ((hPre i).1 s).2.2.2
    (fun u hu => (hGr_eq i u hu).2.2 s)
  have hGBE_j : ∀ i, D4bJetEq S6 U₆₂ N d
      (fun u => Y₁ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5]))
      (fun u => Y₂ u.1 (.graphBeforeEvaluation i) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) :=
    fun i => d4b_jet_restrict hId hU₆₁O hU₆₂O hU₆₂_sub (d4b_jet_mono hCalc hU₆₁O (by omega) (hPre i).2.2.2.2)
  refine ⟨rε₂, rPt₂, R₂, hrε₂, hrPt₂, h1R₂, le_trans hrPt_t_le (le_trans hrPt_e_le hrPt₁_le), hR₁_le,
    fun i l hl => ⟨(hGr_jet i).2.2 l hl, hGBE_j i l hl, fun s => (hDir_jet i s).2.2 l hl⟩,
    fun i q hq => ⟨
      d4b_spatial_of_ideal_fin6 hCalc hTrunc hrε₂ hrPt₂ h1R₂
        (f₁ := fun u => Y₁ u.1 (.graph i) u.2) (f₂ := fun u => Y₂ u.1 (.graph i) u.2)
        (hGr_jet i).1 (hGr_jet i).2.1 (hGr_jet i).2.2 q hq,
      d4b_spatial_of_ideal_fin6 hCalc hTrunc hrε₂ hrPt₂ h1R₂
        (f₁ := fun u => Y₁ u.1 (.graphBeforeEvaluation i) u.2) (f₂ := fun u => Y₂ u.1 (.graphBeforeEvaluation i) u.2)
        (fun u hu => (hPre i).2.1 u ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (le_trans hrε_t_le hrε_e_le)) hu.1, hU₆₂_sub hu.2⟩)
        (fun u hu => (hPre i).2.2.1 u ⟨Metric.ball_subset_ball (le_trans (min_le_right _ _) (le_trans hrε_t_le hrε_e_le)) hu.1, hU₆₂_sub hu.2⟩)
        (hGBE_j i) q hq,
      fun s => d4b_spatial_of_ideal_fin6 hCalc hTrunc hrε₂ hrPt₂ h1R₂
        (f₁ := fun u => Y₁ u.1 (.graphDirectionInverse i s) u.2) (f₂ := fun u => Y₂ u.1 (.graphDirectionInverse i s) u.2)
        (hDir_jet i s).1 (hDir_jet i s).2.1 (hDir_jet i s).2.2 q hq⟩⟩

/-! ## Section 4: Density `.density false` and `.density true` -/

private theorem d4b_jacobian_eq_k5PD {f : MPt → MPt} {y : Fin 4 → ℂ}
    (hf : ∀ a : Index, AnalyticAt ℂ (fun x => f x a) (d4bPointEquiv y)) (a b : Index) :
    ActualNonlinearMetricPullback.jacobian f (d4bPointEquiv y) a b =
      k5PD (finProdFinEquiv b) (fun w => f (d4bPointEquiv w) a) y := by
  unfold ActualNonlinearMetricPullback.jacobian
  rw [LinearMap.toMatrix'_apply]
  have hdf : DifferentiableAt ℂ f (d4bPointEquiv y) := (d4b_an_pi hf).differentiableAt
  have hc := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt (x := f (d4bPointEquiv y))).comp
    (d4bPointEquiv y) hdf.hasFDerivAt
  have hproj : (fderiv ℂ f (d4bPointEquiv y) (Pi.single b 1)) a =
      fderiv ℂ (fun x => f x a) (d4bPointEquiv y) (Pi.single b 1) :=
    (congrArg (fun L => L (Pi.single b 1)) hc.fderiv).symm
  change (fderiv ℂ f (d4bPointEquiv y) (Pi.single b 1)) a = _
  rw [hproj]; exact d4b_fderiv_point_eq_k5PD (hf a) b

private theorem d4b_step4a0_pullback_an
    (D₁ D₂ : GenerationDomains) (L₁ L₂ : FiniteSourceMetricLift)
    (norm₁ norm₂ : ℂ → RayTuple K5Chart) (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hCen₁ : IsActualCentralStorage D₁ (Y₁ 0) (norm₁ 0))
    (hCen₂ : IsActualCentralStorage D₂ (Y₂ 0) (norm₂ 0))
    (hMetFlat : ∀ᶠ x in 𝓝 (0 : Point), L₁.metric 0 x = FixedTangent.metric ∧ L₂.metric 0 x = FixedTangent.metric)
    {rε_t rPt_t : ℝ} (hrε_t : 0 < rε_t) (hrPt_t : 0 < rPt_t)
    (hEvT_an : ∀ a : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₁ u.1) true (d4bPointEquiv u.2) a) (ball 0 rε_t ×ˢ ball 0 rPt_t) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₂ u.1) true (d4bPointEquiv u.2) a) (ball 0 rε_t ×ˢ ball 0 rPt_t))
    (hMetB_0 : ∀ a b : Index,
      AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => L₁.metric q.1 (d4bPointEquiv q.2) a b) (0, 0) ∧
      AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => L₂.metric q.1 (d4bPointEquiv q.2) a b) (0, 0)) :
    (∀ a b : Index,
      AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => ActualNonlinearMetricPullback.pullback (storedEval (Y₁ u.1) true) (L₁.metric u.1) (d4bPointEquiv u.2) a b) (0, 0) ∧
      AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => ActualNonlinearMetricPullback.pullback (storedEval (Y₂ u.1) true) (L₂.metric u.1) (d4bPointEquiv u.2) a b) (0, 0)) ∧
    ActualNonlinearMetricPullback.pullback (storedEval (Y₁ 0) true) (L₁.metric 0) (d4bPointEquiv 0) = FixedTangent.metric ∧
    ActualNonlinearMetricPullback.pullback (storedEval (Y₂ 0) true) (L₂.metric 0) (d4bPointEquiv 0) = FixedTangent.metric := by
  let M₁ : ℂ × (Fin 4 → ℂ) → Matrix Index Index ℂ := fun u =>
    ActualNonlinearMetricPullback.pullback (storedEval (Y₁ u.1) true) (L₁.metric u.1) (d4bPointEquiv u.2)
  let M₂ : ℂ × (Fin 4 → ℂ) → Matrix Index Index ℂ := fun u =>
    ActualNonlinearMetricPullback.pullback (storedEval (Y₂ u.1) true) (L₂.metric u.1) (d4bPointEquiv u.2)
  have hJ_an : ∀ (Y : ℂ → StoredRayTuple ℂ),
      (∀ a : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y u.1) true (d4bPointEquiv u.2) a) (ball 0 rε_t ×ˢ ball 0 rPt_t)) →
      ∀ a b : Index, AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
        ActualNonlinearMetricPullback.jacobian (storedEval (Y u.1) true) (d4bPointEquiv u.2) a b) (0, 0) := by
    intro Y hY a b
    have hpd := d4b_an_k5PD_joint isOpen_ball hrε_t (hY a) (finProdFinEquiv b) (0, 0) ⟨Metric.mem_ball_self hrε_t, Metric.mem_ball_self hrPt_t⟩
    refine hpd.congr (Filter.Eventually.mono ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨Metric.mem_ball_self hrε_t, Metric.mem_ball_self hrPt_t⟩) fun u hu => ?_)
    have hf_an : ∀ r : Index, AnalyticAt ℂ (fun x : MPt => storedEval (Y u.1) true x r) (d4bPointEquiv u.2) := fun r =>
      (d4b_an_comp_of (d4bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _)
        (by simpa using d4b_an_slice_snd (hY r u hu))).congr (Eventually.of_forall fun x => by simp)
    exact (d4b_jacobian_eq_k5PD hf_an a b).symm
  have hM_an1 : ∀ a b : Index, AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => M₁ u a b) (0, 0) := fun a b => by
    have hEt_an : AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => (u.1, d4bPointEquiv.symm (storedEval (Y₁ u.1) true (d4bPointEquiv u.2)))) (0, 0) :=
      analyticAt_fst.prod (d4b_an_pi fun k => (hEvT_an (finProdFinEquiv.symm k)).1 (0, 0) ⟨Metric.mem_ball_self hrε_t, Metric.mem_ball_self hrPt_t⟩)
    have hEt0 : ((0 : ℂ), d4bPointEquiv.symm (storedEval (Y₁ 0) true (d4bPointEquiv 0))) = (0, 0) := by simp [hCen₁.2.1]
    have hrew : (fun u : ℂ × (Fin 4 → ℂ) => M₁ u a b) = fun u =>
        ∑ c : Index, (∑ e : Index,
          ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4bPointEquiv u.2) e a *
          L₁.metric u.1 (storedEval (Y₁ u.1) true (d4bPointEquiv u.2)) e c) *
          ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4bPointEquiv u.2) c b := by
      funext u; simp [M₁, ActualNonlinearMetricPullback.pullback, Matrix.mul_apply]
    rw [hrew]
    refine d4b_an_finset_sum Finset.univ _ fun c _ => d4b_an_mul
      (d4b_an_finset_sum Finset.univ _ fun e _ => d4b_an_mul (hJ_an Y₁ (fun s => (hEvT_an s).1) e a)
        ((d4b_an_comp_of hEt_an (by rw [hEt0]; exact (hMetB_0 e c).1)).congr
          (Eventually.of_forall fun u => by simp)))
      (hJ_an Y₁ (fun s => (hEvT_an s).1) c b)
  have hM_an2 : ∀ a b : Index, AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => M₂ u a b) (0, 0) := fun a b => by
    have hEt_an : AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => (u.1, d4bPointEquiv.symm (storedEval (Y₂ u.1) true (d4bPointEquiv u.2)))) (0, 0) :=
      analyticAt_fst.prod (d4b_an_pi fun k => (hEvT_an (finProdFinEquiv.symm k)).2 (0, 0) ⟨Metric.mem_ball_self hrε_t, Metric.mem_ball_self hrPt_t⟩)
    have hEt0 : ((0 : ℂ), d4bPointEquiv.symm (storedEval (Y₂ 0) true (d4bPointEquiv 0))) = (0, 0) := by simp [hCen₂.2.1]
    have hrew : (fun u : ℂ × (Fin 4 → ℂ) => M₂ u a b) = fun u =>
        ∑ c : Index, (∑ e : Index,
          ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4bPointEquiv u.2) e a *
          L₂.metric u.1 (storedEval (Y₂ u.1) true (d4bPointEquiv u.2)) e c) *
          ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4bPointEquiv u.2) c b := by
      funext u; simp [M₂, ActualNonlinearMetricPullback.pullback, Matrix.mul_apply]
    rw [hrew]
    refine d4b_an_finset_sum Finset.univ _ fun c _ => d4b_an_mul
      (d4b_an_finset_sum Finset.univ _ fun e _ => d4b_an_mul (hJ_an Y₂ (fun s => (hEvT_an s).2) e a)
        ((d4b_an_comp_of hEt_an (by rw [hEt0]; exact (hMetB_0 e c).2)).congr
          (Eventually.of_forall fun u => by simp)))
      (hJ_an Y₂ (fun s => (hEvT_an s).2) c b)
  have hJ0_1 : ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ 0) true) 0 = 1 := by
    ext a b; unfold ActualNonlinearMetricPullback.jacobian
    rw [LinearMap.toMatrix'_apply, hCen₁.2.2.2.1.fderiv]; simp [Matrix.one_apply, Pi.single_apply]
  have hJ0_2 : ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ 0) true) 0 = 1 := by
    ext a b; unfold ActualNonlinearMetricPullback.jacobian
    rw [LinearMap.toMatrix'_apply, hCen₂.2.2.2.1.fderiv]; simp [Matrix.one_apply, Pi.single_apply]
  have hM1_0 : M₁ (0, 0) = FixedTangent.metric := by
    simp [M₁, ActualNonlinearMetricPullback.pullback, hJ0_1, hCen₁.2.1, hMetFlat.self_of_nhds.1]
  have hM2_0 : M₂ (0, 0) = FixedTangent.metric := by
    simp [M₂, ActualNonlinearMetricPullback.pullback, hJ0_2, hCen₂.2.1, hMetFlat.self_of_nhds.2]
  exact ⟨fun a b => ⟨hM_an1 a b, hM_an2 a b⟩, hM1_0, hM2_0⟩

private theorem d4b_step4a1_ev_box
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    {N d_den d_eval_t : ℕ}
    (P : GenerationPresentation) (Λ : ℂ)
    (D₁ D₂ : GenerationDomains) (L₁ L₂ : FiniteSourceMetricLift)
    (A₁ A₂ : FinitePhysicalRayFlow)
    (norm₁ norm₂ : ℂ → RayTuple K5Chart)
    (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hDom₁ : HasCommonSkyBuffer D₁) (hDom₂ : HasCommonSkyBuffer D₂)
    (hCen₁ : IsActualCentralStorage D₁ (Y₁ 0) (norm₁ 0))
    (hCen₂ : IsActualCentralStorage D₂ (Y₂ 0) (norm₂ 0))
    (hAn₁ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₁ (fun _ => Y₁) s)
    (hAn₂ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₂ (fun _ => Y₂) s)
    (hEv₁ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ ε)) D₁ (Y₁ ε) ∧
      IsLaunchChartNormalization P D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (norm₁ ε) ∧
      IsPrescribedAuxiliaryMetric D₁ (Y₁ ε) (L₁.metric ε) ∧
      IsStoredRayGeometry D₁ (Y₁ ε) (norm₁ ε))
    (hEv₂ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
      IsLaunchChartNormalization P D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsPrescribedAuxiliaryMetric D₂ (Y₂ ε) (L₂.metric ε) ∧
      IsStoredRayGeometry D₂ (Y₂ ε) (norm₂ ε))
    (hMetAn : ∀ a b : Index,
      AnalyticAt ℂ (fun u : ℂ × Point => L₁.metric u.1 u.2 a b) (0, 0) ∧
      AnalyticAt ℂ (fun u : ℂ × Point => L₂.metric u.1 u.2 a b) (0, 0))
    (hMetFlat : ∀ᶠ x in 𝓝 (0 : Point), L₁.metric 0 x = FixedTangent.metric ∧ L₂.metric 0 x = FixedTangent.metric)
    (hMetJet : ∀ a b : Index, SpatialJetEqAtMarkV2 N (d_den + N)
      (fun x => jetTrunc N (fun ε => L₁.metric ε x a b))
      (fun x => jetTrunc N (fun ε => L₂.metric ε x a b)))
    {rε_t rPt_t : ℝ} (hrε_t : 0 < rε_t) (hrPt_t : 0 < rPt_t)
    (hEvT : ∀ a : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₁ u.1) true (d4bPointEquiv u.2) a) (ball 0 rε_t ×ˢ ball 0 rPt_t) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₂ u.1) true (d4bPointEquiv u.2) a) (ball 0 rε_t ×ˢ ball 0 rPt_t) ∧
      (∀ y ∈ ball (0 : Fin 4 → ℂ) rPt_t,
        storedEval (Y₁ 0) true (d4bPointEquiv y) a = storedEval (Y₂ 0) true (d4bPointEquiv y) a) ∧
      D4bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt_t) N d_eval_t
        (fun u => storedEval (Y₁ u.1) true (d4bPointEquiv u.2) a)
        (fun u => storedEval (Y₂ u.1) true (d4bPointEquiv u.2) a)) :
    ∃ r_m r_d : ℝ, 0 < r_m ∧ 0 < r_d ∧ r_d ≤ min rε_t (min rPt_t r_m) ∧
      (∀ u ∈ ball (0 : ℂ) r_m ×ˢ ball (0 : Fin 4 → ℂ) r_m,
        (∀ a b : Index, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => L₁.metric q.1 (d4bPointEquiv q.2) a b) u ∧
          AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => L₂.metric q.1 (d4bPointEquiv q.2) a b) u) ∧
        L₁.metric 0 (d4bPointEquiv u.2) = FixedTangent.metric ∧ L₂.metric 0 (d4bPointEquiv u.2) = FixedTangent.metric) ∧
      (∀ a b : Index, D4bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) r_m) N (d_den + N)
        (fun u => L₁.metric u.1 (d4bPointEquiv u.2) a b)
        (fun u => L₂.metric u.1 (d4bPointEquiv u.2) a b)) ∧
      (∀ u ∈ ball (0 : ℂ) r_d ×ˢ ball (0 : Fin 4 → ℂ) r_d,
        d4bPointEquiv.symm (storedEval (Y₁ u.1) true (d4bPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) r_m ∧
        d4bPointEquiv.symm (storedEval (Y₂ u.1) true (d4bPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) r_m ∧
        AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => Y₁ q.1 (.density false) (d4bPointEquiv q.2)) u ∧
        AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => Y₂ q.1 (.density false) (d4bPointEquiv q.2)) u ∧
        Y₁ u.1 (.density false) (d4bPointEquiv u.2) ≠ 0 ∧ Y₂ u.1 (.density false) (d4bPointEquiv u.2) ≠ 0 ∧
        Y₁ 0 (.density false) (d4bPointEquiv u.2) + Y₂ 0 (.density false) (d4bPointEquiv u.2) ≠ 0 ∧
        (ActualNonlinearMetricPullback.pullback (storedEval (Y₁ u.1) true) (L₁.metric u.1) (d4bPointEquiv u.2)).det ≠ 0 ∧
        (ActualNonlinearMetricPullback.pullback (storedEval (Y₂ u.1) true) (L₂.metric u.1) (d4bPointEquiv u.2)).det ≠ 0 ∧
        Y₁ u.1 (.density false) (d4bPointEquiv u.2) * Y₁ u.1 (.density true) (d4bPointEquiv u.2) = 1 ∧
        Y₂ u.1 (.density false) (d4bPointEquiv u.2) * Y₂ u.1 (.density true) (d4bPointEquiv u.2) = 1 ∧
        (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * ((Y₁ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 • ActualNonlinearMetricPullback.pullback (storedEval (Y₁ u.1) true) (L₁.metric u.1) (d4bPointEquiv u.2))⁻¹) a b) = 4 ∧
        (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * ((Y₂ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 • ActualNonlinearMetricPullback.pullback (storedEval (Y₂ u.1) true) (L₂.metric u.1) (d4bPointEquiv u.2))⁻¹) a b) = 4) := by
  have hη_det : FixedTangent.metric.det ≠ 0 :=
    isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)
  have hden_an1 : AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => Y₁ u.1 (.density false) (d4bPointEquiv u.2)) (0, 0) := by
    have hcore : (0 : MPt) ∈ D₁.core (.density false) := (hDom₁.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₁.1)).2.1 false
    have hpar : (0 : MPt) ∈ D₁.parent (.density false) :=
      (hDom₁.2.2.2.2.2.2.2.2.choose_spec.2 (.density false)).2.2.1 hcore
    have han := hAn₁ (.density false) ((0 : GenerationParam 0), (0 : ℂ), (0 : MPt)) ⟨trivial, Metric.mem_closedBall_self le_rfl, hpar⟩
    have hmap0 : AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => ((0 : GenerationParam 0), u.1, d4bPointEquiv u.2)) ((0 : ℂ), (0 : Fin 4 → ℂ)) :=
      analyticAt_const.prod (analyticAt_fst.prod (d4b_an_comp_of analyticAt_snd (d4bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (0 : Fin 4 → ℂ))))
    exact d4b_an_comp_of hmap0 (by simpa using han)
  have hden_an2 : AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => Y₂ u.1 (.density false) (d4bPointEquiv u.2)) (0, 0) := by
    have hcore : (0 : MPt) ∈ D₂.core (.density false) := (hDom₂.2.2.2.2.2.2.2.1 0 (Metric.mem_ball_self hDom₂.1)).2.1 false
    have hpar : (0 : MPt) ∈ D₂.parent (.density false) :=
      (hDom₂.2.2.2.2.2.2.2.2.choose_spec.2 (.density false)).2.2.1 hcore
    have han := hAn₂ (.density false) ((0 : GenerationParam 0), (0 : ℂ), (0 : MPt)) ⟨trivial, Metric.mem_closedBall_self le_rfl, hpar⟩
    have hmap0 : AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => ((0 : GenerationParam 0), u.1, d4bPointEquiv u.2)) ((0 : ℂ), (0 : Fin 4 → ℂ)) :=
      analyticAt_const.prod (analyticAt_fst.prod (d4b_an_comp_of analyticAt_snd (d4bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (0 : Fin 4 → ℂ))))
    exact d4b_an_comp_of hmap0 (by simpa using han)
  have hσ0_1 : Y₁ 0 (.density false) 0 = 1 :=
    ((hEv₁.self_of_nhds).2.1.2.2 0 (Metric.mem_ball_self hDom₁.1)).2.2.2.1 rfl
  have hσ0_2 : Y₂ 0 (.density false) 0 = 1 :=
    ((hEv₂.self_of_nhds).2.1.2.2 0 (Metric.mem_ball_self hDom₂.1)).2.2.2.1 rfl
  have hMet_ev : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
      (∀ a b : Index, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => L₁.metric q.1 (d4bPointEquiv q.2) a b) u ∧
        AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => L₂.metric q.1 (d4bPointEquiv q.2) a b) u) ∧
      L₁.metric 0 (d4bPointEquiv u.2) = FixedTangent.metric ∧ L₂.metric 0 (d4bPointEquiv u.2) = FixedTangent.metric := by
    have hm := Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => by
      have hmap : AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => (q.1, d4bPointEquiv q.2)) (0, 0) :=
        analyticAt_fst.prod (d4b_an_comp_of analyticAt_snd (d4bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0))
      exact (d4b_an_comp_of hmap (by simpa using (hMetAn a b).1)).eventually_analyticAt.and
        (d4b_an_comp_of hmap (by simpa using (hMetAn a b).2)).eventually_analyticAt
    have hfl := ((d4bPointEquiv.continuous.comp continuous_snd).continuousAt (x := ((0 : ℂ), (0 : Fin 4 → ℂ)))).eventually
      (show ∀ᶠ y : Point in 𝓝 (d4bPointEquiv (0 : Fin 4 → ℂ)), L₁.metric 0 y = FixedTangent.metric ∧ L₂.metric 0 y = FixedTangent.metric by rw [map_zero]; exact hMetFlat)
    exact hm.and hfl
  obtain ⟨r_m, hr_m, hMetB⟩ := Metric.eventually_nhds_iff_ball.mp hMet_ev
  have hMetB_on : ∀ u ∈ ball (0 : ℂ) r_m ×ˢ ball (0 : Fin 4 → ℂ) r_m,
      (∀ a b, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => L₁.metric q.1 (d4bPointEquiv q.2) a b) u ∧
        AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => L₂.metric q.1 (d4bPointEquiv q.2) a b) u) ∧
      L₁.metric 0 (d4bPointEquiv u.2) = FixedTangent.metric ∧ L₂.metric 0 (d4bPointEquiv u.2) = FixedTangent.metric :=
    fun u hu => hMetB u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hu.1, Metric.mem_ball.mp hu.2⟩)
  have hMet_j : ∀ a b : Index, D4bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) r_m) N (d_den + N)
      (fun u => L₁.metric u.1 (d4bPointEquiv u.2) a b)
      (fun u => L₂.metric u.1 (d4bPointEquiv u.2) a b) := fun a b =>
    d4b_ideal_of_spatial_fin4 hCalc hTrunc hr_m hr_m
      (f₁ := fun u => L₁.metric u.1 u.2 a b) (f₂ := fun u => L₂.metric u.1 u.2 a b)
      (fun u hu => ((hMetB_on u hu).1 a b).1) (fun u hu => ((hMetB_on u hu).1 a b).2) (hMetJet a b)
  let M₁ : ℂ × (Fin 4 → ℂ) → Matrix Index Index ℂ := fun u =>
    ActualNonlinearMetricPullback.pullback (storedEval (Y₁ u.1) true) (L₁.metric u.1) (d4bPointEquiv u.2)
  let M₂ : ℂ × (Fin 4 → ℂ) → Matrix Index Index ℂ := fun u =>
    ActualNonlinearMetricPullback.pullback (storedEval (Y₂ u.1) true) (L₂.metric u.1) (d4bPointEquiv u.2)
  have hEv_d_box : ∃ r_d : ℝ, 0 < r_d ∧ r_d ≤ min rε_t (min rPt_t r_m) ∧
      (∀ u ∈ ball (0 : ℂ) r_d ×ˢ ball (0 : Fin 4 → ℂ) r_d,
        d4bPointEquiv.symm (storedEval (Y₁ u.1) true (d4bPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) r_m ∧
        d4bPointEquiv.symm (storedEval (Y₂ u.1) true (d4bPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) r_m ∧
        AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => Y₁ q.1 (.density false) (d4bPointEquiv q.2)) u ∧
        AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => Y₂ q.1 (.density false) (d4bPointEquiv q.2)) u ∧
        Y₁ u.1 (.density false) (d4bPointEquiv u.2) ≠ 0 ∧ Y₂ u.1 (.density false) (d4bPointEquiv u.2) ≠ 0 ∧
        Y₁ 0 (.density false) (d4bPointEquiv u.2) + Y₂ 0 (.density false) (d4bPointEquiv u.2) ≠ 0 ∧
        (M₁ u).det ≠ 0 ∧ (M₂ u).det ≠ 0 ∧
        Y₁ u.1 (.density false) (d4bPointEquiv u.2) * Y₁ u.1 (.density true) (d4bPointEquiv u.2) = 1 ∧
        Y₂ u.1 (.density false) (d4bPointEquiv u.2) * Y₂ u.1 (.density true) (d4bPointEquiv u.2) = 1 ∧
        (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * ((Y₁ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 • M₁ u)⁻¹) a b) = 4 ∧
        (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * ((Y₂ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 • M₂ u)⁻¹) a b) = 4) := by
    obtain ⟨hM_an, hM1_0, hM2_0⟩ := d4b_step4a0_pullback_an D₁ D₂ L₁ L₂ norm₁ norm₂ Y₁ Y₂
      hCen₁ hCen₂ hMetFlat hrε_t hrPt_t (fun a => ⟨(hEvT a).1, (hEvT a).2.1⟩)
      (fun a b => (hMetB_on (0, 0) ⟨Metric.mem_ball_self hr_m, Metric.mem_ball_self hr_m⟩).1 a b)
    have hM_an1 : ∀ a b : Index, AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => M₁ u a b) (0, 0) := fun a b => (hM_an a b).1
    have hM_an2 : ∀ a b : Index, AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => M₂ u a b) (0, 0) := fun a b => (hM_an a b).2
    have hEt_m1 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
        d4bPointEquiv.symm (storedEval (Y₁ u.1) true (d4bPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) r_m :=
      (d4b_an_pi fun k => (hEvT (finProdFinEquiv.symm k)).1 (0, 0) ⟨Metric.mem_ball_self hrε_t, Metric.mem_ball_self hrPt_t⟩).continuousAt.preimage_mem_nhds
        ((isOpen_ball (x := (0 : Fin 4 → ℂ)) (ε := r_m)).mem_nhds (by show (fun k => storedEval (Y₁ 0) true (d4bPointEquiv 0) (finProdFinEquiv.symm k)) ∈ ball (0 : Fin 4 → ℂ) r_m; rw [map_zero, hCen₁.2.1]; exact Metric.mem_ball_self hr_m))
    have hEt_m2 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
        d4bPointEquiv.symm (storedEval (Y₂ u.1) true (d4bPointEquiv u.2)) ∈ ball (0 : Fin 4 → ℂ) r_m :=
      (d4b_an_pi fun k => (hEvT (finProdFinEquiv.symm k)).2.1 (0, 0) ⟨Metric.mem_ball_self hrε_t, Metric.mem_ball_self hrPt_t⟩).continuousAt.preimage_mem_nhds
        ((isOpen_ball (x := (0 : Fin 4 → ℂ)) (ε := r_m)).mem_nhds (by show (fun k => storedEval (Y₂ 0) true (d4bPointEquiv 0) (finProdFinEquiv.symm k)) ∈ ball (0 : Fin 4 → ℂ) r_m; rw [map_zero, hCen₂.2.1]; exact Metric.mem_ball_self hr_m))
    have hσ_val1 : Y₁ 0 (.density false) (d4bPointEquiv (0 : Fin 4 → ℂ)) = 1 :=
      (congrArg (fun x : MPt => Y₁ 0 (.density false) x) (map_zero d4bPointEquiv)).trans hσ0_1
    have hσ_val2 : Y₂ 0 (.density false) (d4bPointEquiv (0 : Fin 4 → ℂ)) = 1 :=
      (congrArg (fun x : MPt => Y₂ 0 (.density false) x) (map_zero d4bPointEquiv)).trans hσ0_2
    have hσ_ne1 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)), Y₁ u.1 (.density false) (d4bPointEquiv u.2) ≠ 0 :=
      hden_an1.continuousAt.eventually_ne (by show Y₁ 0 (.density false) (d4bPointEquiv 0) ≠ 0; rw [hσ_val1]; exact one_ne_zero)
    have hσ_ne2 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)), Y₂ u.1 (.density false) (d4bPointEquiv u.2) ≠ 0 :=
      hden_an2.continuousAt.eventually_ne (by show Y₂ 0 (.density false) (d4bPointEquiv 0) ≠ 0; rw [hσ_val2]; exact one_ne_zero)
    have hσ_sum_ne : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
        Y₁ 0 (.density false) (d4bPointEquiv u.2) + Y₂ 0 (.density false) (d4bPointEquiv u.2) ≠ 0 :=
      (continuous_snd.continuousAt (x := ((0 : ℂ), (0 : Fin 4 → ℂ)))).eventually
        ((d4b_an_add (d4b_an_slice_snd hden_an1) (d4b_an_slice_snd hden_an2)).continuousAt.eventually_ne
          (by show Y₁ 0 (.density false) (d4bPointEquiv 0) + Y₂ 0 (.density false) (d4bPointEquiv 0) ≠ 0; rw [hσ_val1, hσ_val2]; norm_num))
    have hdet_ne1 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)), (M₁ u).det ≠ 0 :=
      (d4b_an_matrix_det hM_an1).continuousAt.eventually_ne (by show (M₁ (0, 0)).det ≠ 0; dsimp only [M₁]; rw [hM1_0]; exact hη_det)
    have hdet_ne2 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)), (M₂ u).det ≠ 0 :=
      (d4b_an_matrix_det hM_an2).continuousAt.eventually_ne (by show (M₂ (0, 0)).det ≠ 0; dsimp only [M₂]; rw [hM2_0]; exact hη_det)
    have haux_ev : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
        Y₁ u.1 (.density false) (d4bPointEquiv u.2) * Y₁ u.1 (.density true) (d4bPointEquiv u.2) = 1 ∧
        Y₂ u.1 (.density false) (d4bPointEquiv u.2) * Y₂ u.1 (.density true) (d4bPointEquiv u.2) = 1 ∧
        (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * ((Y₁ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 • M₁ u)⁻¹) a b) = 4 ∧
        (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * ((Y₂ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 • M₂ u)⁻¹) a b) = 4 := by
      have h1 := (continuous_fst.continuousAt (x := ((0 : ℂ), (0 : Fin 4 → ℂ)))).eventually hEv₁
      have h2 := (continuous_fst.continuousAt (x := ((0 : ℂ), (0 : Fin 4 → ℂ)))).eventually hEv₂
      have hm1 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)), d4bPointEquiv u.2 ∈ ball (0 : MPt) D₁.pointRadius :=
        (d4bPointEquiv.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds ((isOpen_ball (x := (0 : MPt)) (ε := D₁.pointRadius)).mem_nhds (by dsimp only [Function.comp_apply]; rw [map_zero]; exact Metric.mem_ball_self hDom₁.1))
      have hm2 : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)), d4bPointEquiv u.2 ∈ ball (0 : MPt) D₂.pointRadius :=
        (d4bPointEquiv.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds ((isOpen_ball (x := (0 : MPt)) (ε := D₂.pointRadius)).mem_nhds (by dsimp only [Function.comp_apply]; rw [map_zero]; exact Metric.mem_ball_self hDom₂.1))
      filter_upwards [h1, h2, hm1, hm2] with u hu1 hu2 hmx1 hmx2
      have ha1 := hu1.2.2.1 (d4bPointEquiv u.2) hmx1
      have ha2 := hu2.2.2.1 (d4bPointEquiv u.2) hmx2
      exact ⟨(hu1.2.1.2.2 _ hmx1).2.2.1, (hu2.2.1.2.2 _ hmx2).2.2.1, ha1.2.1, ha2.2.1⟩
    have hall := hEt_m1.and (hEt_m2.and (hden_an1.eventually_analyticAt.and (hden_an2.eventually_analyticAt.and
      (hσ_ne1.and (hσ_ne2.and (hσ_sum_ne.and (hdet_ne1.and (hdet_ne2.and haux_ev))))))))
    obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff_ball.mp hall
    let r_d := min η (min rε_t (min rPt_t r_m))
    refine ⟨r_d, lt_min hη (lt_min hrε_t (lt_min hrPt_t hr_m)), min_le_right _ _, fun u hu => ?_⟩
    have hmem : u ∈ ball ((0 : ℂ), (0 : Fin 4 → ℂ)) η := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_left _ _),
        lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (min_le_left _ _)⟩
    have h := hηb u hmem
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨r_d, hr_d, hr_d_le, hDB⟩ := hEv_d_box
  exact ⟨r_m, r_d, hr_m, hr_d, hr_d_le, hMetB_on, hMet_j, hDB⟩

private theorem d4b_step4a_pullback_rhs
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    {N d_den d_eval_t : ℕ} (hd_et1 : d_den + 1 ≤ d_eval_t) (hd_etN : d_den + N ≤ d_eval_t)
    (P : GenerationPresentation) (Λ : ℂ)
    (D₁ D₂ : GenerationDomains) (L₁ L₂ : FiniteSourceMetricLift)
    (A₁ A₂ : FinitePhysicalRayFlow)
    (norm₁ norm₂ : ℂ → RayTuple K5Chart)
    (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    (hDom₁ : HasCommonSkyBuffer D₁) (hDom₂ : HasCommonSkyBuffer D₂)
    (hCen₁ : IsActualCentralStorage D₁ (Y₁ 0) (norm₁ 0))
    (hCen₂ : IsActualCentralStorage D₂ (Y₂ 0) (norm₂ 0))
    (hAn₁ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₁ (fun _ => Y₁) s)
    (hAn₂ : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₂ (fun _ => Y₂) s)
    (hEv₁ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ ε)) D₁ (Y₁ ε) ∧
      IsLaunchChartNormalization P D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (norm₁ ε) ∧
      IsPrescribedAuxiliaryMetric D₁ (Y₁ ε) (L₁.metric ε) ∧
      IsStoredRayGeometry D₁ (Y₁ ε) (norm₁ ε))
    (hEv₂ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
      IsLaunchChartNormalization P D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsPrescribedAuxiliaryMetric D₂ (Y₂ ε) (L₂.metric ε) ∧
      IsStoredRayGeometry D₂ (Y₂ ε) (norm₂ ε))
    (hMetAn : ∀ a b : Index,
      AnalyticAt ℂ (fun u : ℂ × Point => L₁.metric u.1 u.2 a b) (0, 0) ∧
      AnalyticAt ℂ (fun u : ℂ × Point => L₂.metric u.1 u.2 a b) (0, 0))
    (hMetFlat : ∀ᶠ x in 𝓝 (0 : Point), L₁.metric 0 x = FixedTangent.metric ∧ L₂.metric 0 x = FixedTangent.metric)
    (hMetJet : ∀ a b : Index, SpatialJetEqAtMarkV2 N (d_den + N)
      (fun x => jetTrunc N (fun ε => L₁.metric ε x a b))
      (fun x => jetTrunc N (fun ε => L₂.metric ε x a b)))
    {rε_t rPt_t : ℝ} (hrε_t : 0 < rε_t) (hrPt_t : 0 < rPt_t)
    (hEvT : ∀ a : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₁ u.1) true (d4bPointEquiv u.2) a) (ball 0 rε_t ×ˢ ball 0 rPt_t) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₂ u.1) true (d4bPointEquiv u.2) a) (ball 0 rε_t ×ˢ ball 0 rPt_t) ∧
      (∀ y ∈ ball (0 : Fin 4 → ℂ) rPt_t,
        storedEval (Y₁ 0) true (d4bPointEquiv y) a = storedEval (Y₂ 0) true (d4bPointEquiv y) a) ∧
      D4bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt_t) N d_eval_t
        (fun u => storedEval (Y₁ u.1) true (d4bPointEquiv u.2) a)
        (fun u => storedEval (Y₂ u.1) true (d4bPointEquiv u.2) a)) :
    ∃ (r_d : ℝ) (RHS₁ RHS₂ : ℂ × (Fin 4 → ℂ) → ℂ), 0 < r_d ∧
      AnalyticOnNhd ℂ RHS₁ (ball 0 r_d ×ˢ ball 0 r_d) ∧
      AnalyticOnNhd ℂ RHS₂ (ball 0 r_d ×ˢ ball 0 r_d) ∧
      D4bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) r_d) N d_den RHS₁ RHS₂ ∧
      (∀ u ∈ ball (0 : ℂ) r_d ×ˢ ball (0 : Fin 4 → ℂ) r_d,
        AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => Y₁ q.1 (.density false) (d4bPointEquiv q.2)) u ∧
        AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => Y₂ q.1 (.density false) (d4bPointEquiv q.2)) u ∧
        Y₁ u.1 (.density false) (d4bPointEquiv u.2) ≠ 0 ∧
        Y₂ u.1 (.density false) (d4bPointEquiv u.2) ≠ 0 ∧
        Y₁ u.1 (.density false) (d4bPointEquiv u.2) * Y₁ u.1 (.density true) (d4bPointEquiv u.2) = 1 ∧
        Y₂ u.1 (.density false) (d4bPointEquiv u.2) * Y₂ u.1 (.density true) (d4bPointEquiv u.2) = 1 ∧
        Y₁ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 = RHS₁ u ∧
        Y₂ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 = RHS₂ u) ∧
      (∀ y ∈ ball (0 : Fin 4 → ℂ) r_d,
        Y₁ 0 (.density false) (d4bPointEquiv y) = Y₂ 0 (.density false) (d4bPointEquiv y)) := by
  obtain ⟨r_m, r_d, hr_m, hr_d, hr_d_le, hMetB_on, hMet_j, hDB⟩ :=
    d4b_step4a1_ev_box hCalc hTrunc P Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
      hDom₁ hDom₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂ hMetAn hMetFlat hMetJet hrε_t hrPt_t hEvT
  let M₁ : ℂ × (Fin 4 → ℂ) → Matrix Index Index ℂ := fun u =>
    ActualNonlinearMetricPullback.pullback (storedEval (Y₁ u.1) true) (L₁.metric u.1) (d4bPointEquiv u.2)
  let M₂ : ℂ × (Fin 4 → ℂ) → Matrix Index Index ℂ := fun u =>
    ActualNonlinearMetricPullback.pullback (storedEval (Y₂ u.1) true) (L₂.metric u.1) (d4bPointEquiv u.2)
  let Ud : Set (Fin 4 → ℂ) := ball 0 r_d
  have hUdO : IsOpen Ud := isOpen_ball
  have hr_d_t1 : r_d ≤ rε_t := le_trans hr_d_le (min_le_left _ _)
  have hr_d_t2 : r_d ≤ rPt_t := le_trans hr_d_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr_d_m : r_d ≤ r_m := le_trans hr_d_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hJac_j : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4bPointEquiv u.2) a b) (ball 0 r_d ×ˢ Ud) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4bPointEquiv u.2) a b) (ball 0 r_d ×ˢ Ud) ∧
      (∀ y ∈ Ud, ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ 0) true) (d4bPointEquiv y) a b =
        ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ 0) true) (d4bPointEquiv y) a b) ∧
      D4bJetEq Finset.univ Ud N d_den
        (fun u => ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4bPointEquiv u.2) a b)
        (fun u => ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4bPointEquiv u.2) a b) := by
    intro a b
    have hE1 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₁ u.1) true (d4bPointEquiv u.2) a) (ball 0 r_d ×ˢ Ud) :=
      fun u hu => (hEvT a).1 u ⟨Metric.ball_subset_ball hr_d_t1 hu.1, Metric.ball_subset_ball hr_d_t2 hu.2⟩
    have hE2 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => storedEval (Y₂ u.1) true (d4bPointEquiv u.2) a) (ball 0 r_d ×ˢ Ud) :=
      fun u hu => (hEvT a).2.1 u ⟨Metric.ball_subset_ball hr_d_t1 hu.1, Metric.ball_subset_ball hr_d_t2 hu.2⟩
    have hEJ : D4bJetEq Finset.univ Ud N (d_den + 1)
        (fun u => storedEval (Y₁ u.1) true (d4bPointEquiv u.2) a)
        (fun u => storedEval (Y₂ u.1) true (d4bPointEquiv u.2) a) :=
      d4b_jet_restrict hId isOpen_ball hUdO (Metric.ball_subset_ball hr_d_t2)
        (d4b_jet_mono hCalc isOpen_ball hd_et1 (hEvT a).2.2.2)
    have hpd_j := (hEng.2.1 4 Finset.univ Ud r_d N (d_den + 1) _ _ hUdO hr_d hE1 hE2 hEJ).2 (by omega) (finProdFinEquiv b)
    rw [Nat.add_sub_cancel] at hpd_j
    have hrew1 : ∀ u ∈ ball (0 : ℂ) r_d ×ˢ Ud,
        ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4bPointEquiv u.2) a b =
          k5PD (finProdFinEquiv b) (fun w => storedEval (Y₁ u.1) true (d4bPointEquiv w) a) u.2 := fun u hu => by
      have hA : ∀ r : Index, AnalyticAt ℂ (fun x : MPt => storedEval (Y₁ u.1) true x r) (d4bPointEquiv u.2) := fun r =>
        (d4b_an_comp_of (d4bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _)
          (by simpa using d4b_an_slice_snd ((hEvT r).1 u ⟨Metric.ball_subset_ball hr_d_t1 hu.1, Metric.ball_subset_ball hr_d_t2 hu.2⟩))).congr (Eventually.of_forall fun x => by simp)
      exact d4b_jacobian_eq_k5PD hA a b
    have hrew2 : ∀ u ∈ ball (0 : ℂ) r_d ×ˢ Ud,
        ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4bPointEquiv u.2) a b =
          k5PD (finProdFinEquiv b) (fun w => storedEval (Y₂ u.1) true (d4bPointEquiv w) a) u.2 := fun u hu => by
      have hA : ∀ r : Index, AnalyticAt ℂ (fun x : MPt => storedEval (Y₂ u.1) true x r) (d4bPointEquiv u.2) := fun r =>
        (d4b_an_comp_of (d4bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _)
          (by simpa using d4b_an_slice_snd ((hEvT r).2.1 u ⟨Metric.ball_subset_ball hr_d_t1 hu.1, Metric.ball_subset_ball hr_d_t2 hu.2⟩))).congr (Eventually.of_forall fun x => by simp)
      exact d4b_jacobian_eq_k5PD hA a b
    refine ⟨fun u hu => (d4b_an_k5PD_joint hUdO hr_d hE1 (finProdFinEquiv b) u hu).congr
        (Filter.Eventually.mono ((isOpen_ball.prod hUdO).mem_nhds hu) fun q hq => (hrew1 q hq).symm),
      fun u hu => (d4b_an_k5PD_joint hUdO hr_d hE2 (finProdFinEquiv b) u hu).congr
        (Filter.Eventually.mono ((isOpen_ball.prod hUdO).mem_nhds hu) fun q hq => (hrew2 q hq).symm),
      fun y hy => by
        rw [hrew1 (0, y) ⟨Metric.mem_ball_self hr_d, hy⟩, hrew2 (0, y) ⟨Metric.mem_ball_self hr_d, hy⟩]
        have heq0 : (fun w => storedEval (Y₁ 0) true (d4bPointEquiv w) a) =ᶠ[𝓝 y]
            (fun w => storedEval (Y₂ 0) true (d4bPointEquiv w) a) :=
          Filter.Eventually.mono (hUdO.mem_nhds hy) fun w hw => (hEvT a).2.2.1 w (Metric.ball_subset_ball hr_d_t2 hw)
        exact congrArg (fun L => L (Pi.single (finProdFinEquiv b) 1)) (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) heq0),
      fun l hl => (hId 4 Finset.univ Ud hUdO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hpd_j l hl) fun y hy =>
        d4b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hr_d))
          fun ε hε => by dsimp only; rw [hrew1 (ε, y) ⟨hε, hy⟩, hrew2 (ε, y) ⟨hε, hy⟩]) l⟩
  have hGPull_j : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => L₁.metric u.1 (storedEval (Y₁ u.1) true (d4bPointEquiv u.2)) a b) (ball 0 r_d ×ˢ Ud) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => L₂.metric u.1 (storedEval (Y₂ u.1) true (d4bPointEquiv u.2)) a b) (ball 0 r_d ×ˢ Ud) ∧
      (∀ y ∈ Ud, L₁.metric 0 (storedEval (Y₁ 0) true (d4bPointEquiv y)) a b =
        L₂.metric 0 (storedEval (Y₂ 0) true (d4bPointEquiv y)) a b) ∧
      D4bJetEq Finset.univ Ud N d_den
        (fun u => L₁.metric u.1 (storedEval (Y₁ u.1) true (d4bPointEquiv u.2)) a b)
        (fun u => L₂.metric u.1 (storedEval (Y₂ u.1) true (d4bPointEquiv u.2)) a b) := by
    intro a b
    let φ1 : ℂ × (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun u => d4bPointEquiv.symm (storedEval (Y₁ u.1) true (d4bPointEquiv u.2))
    let φ2 : ℂ × (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun u => d4bPointEquiv.symm (storedEval (Y₂ u.1) true (d4bPointEquiv u.2))
    have hc := hEng.2.2.1.2 4 4 Finset.univ Finset.univ Ud (ball 0 r_m) r_d N (d_den + N) φ1 φ2
      (fun u => L₁.metric u.1 (d4bPointEquiv u.2) a b) (fun u => L₂.metric u.1 (d4bPointEquiv u.2) a b)
      hUdO isOpen_ball hr_d (Nat.le_add_left N d_den)
      (fun k u hu => (hEvT (finProdFinEquiv.symm k)).1 u ⟨Metric.ball_subset_ball hr_d_t1 hu.1, Metric.ball_subset_ball hr_d_t2 hu.2⟩)
      (fun k u hu => (hEvT (finProdFinEquiv.symm k)).2.1 u ⟨Metric.ball_subset_ball hr_d_t1 hu.1, Metric.ball_subset_ball hr_d_t2 hu.2⟩)
      (fun u hu => ⟨(hDB u hu).1, (hDB u hu).2.1⟩)
      (fun y hy => by ext k; exact (hEvT (finProdFinEquiv.symm k)).2.2.1 y (Metric.ball_subset_ball hr_d_t2 hy))
      (fun y _ hy0 k _ => by
        have hyz : y = 0 := by ext s; exact hy0 s (Finset.mem_univ s)
        rw [hyz]; simp [φ1, hCen₁.2.1])
      (fun k => d4b_jet_restrict hId isOpen_ball hUdO (Metric.ball_subset_ball hr_d_t2)
        (d4b_jet_mono hCalc isOpen_ball hd_etN (hEvT (finProdFinEquiv.symm k)).2.2.2))
      (fun u hu => ((hMetB_on u ⟨Metric.ball_subset_ball hr_d_m hu.1, hu.2⟩).1 a b).1)
      (fun u hu => ((hMetB_on u ⟨Metric.ball_subset_ball hr_d_m hu.1, hu.2⟩).1 a b).2)
      (hMet_j a b)
    rw [Nat.add_sub_cancel] at hc
    have hEq1 : ∀ u, L₁.metric u.1 (d4bPointEquiv (φ1 u)) a b = L₁.metric u.1 (storedEval (Y₁ u.1) true (d4bPointEquiv u.2)) a b :=
      fun u => by simp [φ1]
    have hEq2 : ∀ u, L₂.metric u.1 (d4bPointEquiv (φ2 u)) a b = L₂.metric u.1 (storedEval (Y₂ u.1) true (d4bPointEquiv u.2)) a b :=
      fun u => by simp [φ2]
    refine ⟨fun u hu => (d4b_an_comp_of (analyticAt_fst.prod (d4b_an_pi fun k =>
          (hEvT (finProdFinEquiv.symm k)).1 u ⟨Metric.ball_subset_ball hr_d_t1 hu.1, Metric.ball_subset_ball hr_d_t2 hu.2⟩))
        ((hMetB_on (u.1, φ1 u) ⟨Metric.ball_subset_ball hr_d_m hu.1, (hDB u hu).1⟩).1 a b).1).congr (Eventually.of_forall fun v => hEq1 v),
      fun u hu => (d4b_an_comp_of (analyticAt_fst.prod (d4b_an_pi fun k =>
          (hEvT (finProdFinEquiv.symm k)).2.1 u ⟨Metric.ball_subset_ball hr_d_t1 hu.1, Metric.ball_subset_ball hr_d_t2 hu.2⟩))
        ((hMetB_on (u.1, φ2 u) ⟨Metric.ball_subset_ball hr_d_m hu.1, (hDB u hu).2.1⟩).1 a b).2).congr (Eventually.of_forall fun v => hEq2 v),
      fun y hy => by
        have hm1 := (hDB (0, y) ⟨Metric.mem_ball_self hr_d, hy⟩).1
        have hm2 := (hDB (0, y) ⟨Metric.mem_ball_self hr_d, hy⟩).2.1
        rw [← hEq1 (0, y), ← hEq2 (0, y), (hMetB_on (0, φ1 (0, y)) ⟨Metric.mem_ball_self hr_m, hm1⟩).2.1,
          (hMetB_on (0, φ2 (0, y)) ⟨Metric.mem_ball_self hr_m, hm2⟩).2.2],
      fun l hl => (hId 4 Finset.univ Ud hUdO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hc l hl) fun y _ => by
        congr 1; funext ε; simp only [hEq1 (ε, y), hEq2 (ε, y)]⟩
  have hM_j : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u => M₁ u a b) (ball 0 r_d ×ˢ Ud) ∧
      AnalyticOnNhd ℂ (fun u => M₂ u a b) (ball 0 r_d ×ˢ Ud) ∧
      (∀ y ∈ Ud, M₁ (0, y) a b = M₂ (0, y) a b) ∧
      D4bJetEq Finset.univ Ud N d_den (fun u => M₁ u a b) (fun u => M₂ u a b) := by
    intro a b
    have halg := (hEng.1 4 Finset.univ Ud r_d N d_den hUdO hr_d).1
    have hterm : ∀ c e : Index,
        AnalyticOnNhd ℂ (fun u => ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4bPointEquiv u.2) e a *
          L₁.metric u.1 (storedEval (Y₁ u.1) true (d4bPointEquiv u.2)) e c *
          ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4bPointEquiv u.2) c b) (ball 0 r_d ×ˢ Ud) ∧
        AnalyticOnNhd ℂ (fun u => ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4bPointEquiv u.2) e a *
          L₂.metric u.1 (storedEval (Y₂ u.1) true (d4bPointEquiv u.2)) e c *
          ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4bPointEquiv u.2) c b) (ball 0 r_d ×ˢ Ud) ∧
        D4bJetEq Finset.univ Ud N d_den
          (fun u => ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4bPointEquiv u.2) e a *
            L₁.metric u.1 (storedEval (Y₁ u.1) true (d4bPointEquiv u.2)) e c *
            ActualNonlinearMetricPullback.jacobian (storedEval (Y₁ u.1) true) (d4bPointEquiv u.2) c b)
          (fun u => ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4bPointEquiv u.2) e a *
            L₂.metric u.1 (storedEval (Y₂ u.1) true (d4bPointEquiv u.2)) e c *
            ActualNonlinearMetricPullback.jacobian (storedEval (Y₂ u.1) true) (d4bPointEquiv u.2) c b) := fun c e => by
      have hm1 := (halg _ _ _ _ (hJac_j e a).1 (hJac_j e a).2.1 (hGPull_j e c).1 (hGPull_j e c).2.1
        (hJac_j e a).2.2.2 (hGPull_j e c).2.2.2).2.2
      have hm2 := (halg _ _ _ _
        (fun u hu => d4b_an_mul ((hJac_j e a).1 u hu) ((hGPull_j e c).1 u hu))
        (fun u hu => d4b_an_mul ((hJac_j e a).2.1 u hu) ((hGPull_j e c).2.1 u hu))
        (hJac_j c b).1 (hJac_j c b).2.1 hm1 (hJac_j c b).2.2.2).2.2
      exact ⟨fun u hu => d4b_an_mul (d4b_an_mul ((hJac_j e a).1 u hu) ((hGPull_j e c).1 u hu)) ((hJac_j c b).1 u hu),
        fun u hu => d4b_an_mul (d4b_an_mul ((hJac_j e a).2.1 u hu) ((hGPull_j e c).2.1 u hu)) ((hJac_j c b).2.1 u hu), hm2⟩
    have hM_rew : ∀ (Y : StoredRayTuple ℂ) (g : MetricField) (y : Fin 4 → ℂ),
        ActualNonlinearMetricPullback.pullback (storedEval Y true) g (d4bPointEquiv y) a b =
          ∑ c : Index, ∑ e : Index,
            ActualNonlinearMetricPullback.jacobian (storedEval Y true) (d4bPointEquiv y) e a *
            g (storedEval Y true (d4bPointEquiv y)) e c *
            ActualNonlinearMetricPullback.jacobian (storedEval Y true) (d4bPointEquiv y) c b := fun Y g y => by
      simp [ActualNonlinearMetricPullback.pullback, Matrix.mul_apply, Finset.sum_mul]
    have hsum := d4b_jet_sum hEng hId hUdO hr_d Finset.univ _ _
      (fun c _ u hu => d4b_an_finset_sum Finset.univ _ fun e _ => (hterm c e).1 u hu)
      (fun c _ u hu => d4b_an_finset_sum Finset.univ _ fun e _ => (hterm c e).2.1 u hu)
      (fun c _ => d4b_jet_sum hEng hId hUdO hr_d Finset.univ _ _ (fun e _ => (hterm c e).1) (fun e _ => (hterm c e).2.1) (fun e _ => (hterm c e).2.2))
    refine ⟨fun u hu => (d4b_an_finset_sum Finset.univ _ fun c _ => d4b_an_finset_sum Finset.univ _ fun e _ => (hterm c e).1 u hu).congr
        (Eventually.of_forall fun v => (hM_rew _ _ _).symm),
      fun u hu => (d4b_an_finset_sum Finset.univ _ fun c _ => d4b_an_finset_sum Finset.univ _ fun e _ => (hterm c e).2.1 u hu).congr
        (Eventually.of_forall fun v => (hM_rew _ _ _).symm),
      fun y hy => by
        dsimp only [M₁, M₂]; rw [hM_rew, hM_rew]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
        rw [(hJac_j e a).2.2.1 y hy, (hGPull_j e c).2.2.1 y hy, (hJac_j c b).2.2.1 y hy],
      fun l hl => (hId 4 Finset.univ Ud hUdO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hsum l hl) fun y _ => by
        congr 1; funext ε; simp only [M₁, M₂, hM_rew]⟩
  let B₁ : ℂ × (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun u =>
    Matrix.of fun i j => M₁ u (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
  let B₂ : ℂ × (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun u =>
    Matrix.of fun i j => M₂ u (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
  have hBinv := (hEng.1 4 Finset.univ Ud r_d N d_den hUdO hr_d).2.2 4 B₁ B₂
    (fun i j => (hM_j _ _).1) (fun i j => (hM_j _ _).2.1)
    (fun y hy => ⟨(d4b_matrix_inv_reindex _ (hDB (0, y) ⟨Metric.mem_ball_self hr_d, hy⟩).2.2.2.2.2.2.2.1).1,
      by ext i j; exact (hM_j _ _).2.2.1 y hy⟩)
    (fun i j => (hM_j _ _).2.2.2)
  have hMinv_j : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u => (M₁ u)⁻¹ a b) (ball 0 r_d ×ˢ Ud) ∧
      AnalyticOnNhd ℂ (fun u => (M₂ u)⁻¹ a b) (ball 0 r_d ×ˢ Ud) ∧
      (∀ y ∈ Ud, (M₁ (0, y))⁻¹ a b = (M₂ (0, y))⁻¹ a b) ∧
      D4bJetEq Finset.univ Ud N d_den (fun u => (M₁ u)⁻¹ a b) (fun u => (M₂ u)⁻¹ a b) := fun a b =>
    ⟨fun u hu => d4b_an_matrix_inv (fun p q => (hM_j p q).1 u hu) (hDB u hu).2.2.2.2.2.2.2.1 a b,
     fun u hu => d4b_an_matrix_inv (fun p q => (hM_j p q).2.1 u hu) (hDB u hu).2.2.2.2.2.2.2.2.1 a b,
     fun y hy => by
       have hMeq : M₁ (0, y) = M₂ (0, y) := by ext p q; exact (hM_j p q).2.2.1 y hy
       rw [hMeq],
     fun l hl => (hId 4 Finset.univ Ud hUdO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hBinv (finProdFinEquiv a) (finProdFinEquiv b) l hl) fun y hy =>
       d4b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hr_d))
         fun ε hε => by
           dsimp only
           rw [← (d4b_matrix_inv_reindex (M₁ (ε, y)) (hDB (ε, y) ⟨hε, hy⟩).2.2.2.2.2.2.2.1).2 a b,
             ← (d4b_matrix_inv_reindex (M₂ (ε, y)) (hDB (ε, y) ⟨hε, hy⟩).2.2.2.2.2.2.2.2.1).2 a b]) l⟩
  let RHS₁ : ℂ × (Fin 4 → ℂ) → ℂ := fun u => (4 : ℂ)⁻¹ * ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (M₁ u)⁻¹ a b
  let RHS₂ : ℂ × (Fin 4 → ℂ) → ℂ := fun u => (4 : ℂ)⁻¹ * ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (M₂ u)⁻¹ a b
  have hRHS_an1 : AnalyticOnNhd ℂ RHS₁ (ball 0 r_d ×ˢ Ud) := fun u hu =>
    d4b_an_mul analyticAt_const (d4b_an_finset_sum Finset.univ _ fun a _ =>
      d4b_an_finset_sum Finset.univ _ fun b _ => d4b_an_mul analyticAt_const ((hMinv_j a b).1 u hu))
  have hRHS_an2 : AnalyticOnNhd ℂ RHS₂ (ball 0 r_d ×ˢ Ud) := fun u hu =>
    d4b_an_mul analyticAt_const (d4b_an_finset_sum Finset.univ _ fun a _ =>
      d4b_an_finset_sum Finset.univ _ fun b _ => d4b_an_mul analyticAt_const ((hMinv_j a b).2.1 u hu))
  have hRHS_j : D4bJetEq Finset.univ Ud N d_den RHS₁ RHS₂ := by
    have halg := (hEng.1 4 Finset.univ Ud r_d N d_den hUdO hr_d).1
    have hconst0 : ∀ c : ℂ, D4bJetEq Finset.univ Ud N d_den (fun _ => c) (fun _ => c) := fun c l _ => by
      simpa [ampTaylorCoeff] using d4b_ideal_zero hUdO _
    have hterm_j : ∀ a b : Index, D4bJetEq Finset.univ Ud N d_den
        (fun u => FixedTangent.metric a b * (M₁ u)⁻¹ a b)
        (fun u => FixedTangent.metric a b * (M₂ u)⁻¹ a b) := fun a b =>
      (halg (fun _ => FixedTangent.metric a b) (fun _ => FixedTangent.metric a b)
        (fun u => (M₁ u)⁻¹ a b) (fun u => (M₂ u)⁻¹ a b)
        analyticOnNhd_const analyticOnNhd_const (hMinv_j a b).1 (hMinv_j a b).2.1
        (hconst0 (FixedTangent.metric a b)) (hMinv_j a b).2.2.2).2.2
    have hsum := d4b_jet_sum hEng hId hUdO hr_d Finset.univ
      (fun a u => ∑ b : Index, FixedTangent.metric a b * (M₁ u)⁻¹ a b)
      (fun a u => ∑ b : Index, FixedTangent.metric a b * (M₂ u)⁻¹ a b)
      (fun a _ u hu => d4b_an_finset_sum Finset.univ _ fun b _ => d4b_an_mul analyticAt_const ((hMinv_j a b).1 u hu))
      (fun a _ u hu => d4b_an_finset_sum Finset.univ _ fun b _ => d4b_an_mul analyticAt_const ((hMinv_j a b).2.1 u hu))
      (fun a _ => d4b_jet_sum hEng hId hUdO hr_d Finset.univ
        (fun b u => FixedTangent.metric a b * (M₁ u)⁻¹ a b)
        (fun b u => FixedTangent.metric a b * (M₂ u)⁻¹ a b)
        (fun b _ u hu => d4b_an_mul analyticAt_const ((hMinv_j a b).1 u hu))
        (fun b _ u hu => d4b_an_mul analyticAt_const ((hMinv_j a b).2.1 u hu))
        (fun b _ => hterm_j a b))
    exact (halg (fun _ => (4 : ℂ)⁻¹) (fun _ => (4 : ℂ)⁻¹)
      (fun u => ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (M₁ u)⁻¹ a b)
      (fun u => ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (M₂ u)⁻¹ a b)
      analyticOnNhd_const analyticOnNhd_const
      (fun u hu => d4b_an_finset_sum Finset.univ _ fun a _ => d4b_an_finset_sum Finset.univ _ fun b _ => d4b_an_mul analyticAt_const ((hMinv_j a b).1 u hu))
      (fun u hu => d4b_an_finset_sum Finset.univ _ fun a _ => d4b_an_finset_sum Finset.univ _ fun b _ => d4b_an_mul analyticAt_const ((hMinv_j a b).2.1 u hu))
      (hconst0 (4 : ℂ)⁻¹) hsum).2.2
  have hsmul_inv : ∀ (c : ℂ) (M : Matrix Index Index ℂ), c ≠ 0 → M.det ≠ 0 → (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
    intro c M hc hM
    have hdet_cM : (c • M).det ≠ 0 := by
      rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hc) hM
    exact left_inv_eq_right_inv (Matrix.nonsing_inv_mul (c • M) (isUnit_iff_ne_zero.mpr hdet_cM))
      (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
        Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)])
  have hsq_eq : ∀ u ∈ ball (0 : ℂ) r_d ×ˢ Ud,
      Y₁ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 = RHS₁ u ∧
      Y₂ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 = RHS₂ u := by
    intro u hu
    have h := hDB u hu
    have hsq1 : Y₁ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 ≠ 0 := pow_ne_zero 2 h.2.2.2.2.1
    have hsq2 : Y₂ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 ≠ 0 := pow_ne_zero 2 h.2.2.2.2.2.1
    have hi1 := hsmul_inv _ (M₁ u) hsq1 h.2.2.2.2.2.2.2.1
    have hi2 := hsmul_inv _ (M₂ u) hsq2 h.2.2.2.2.2.2.2.2.1
    have htr1 := h.2.2.2.2.2.2.2.2.2.2.2.1
    have htr2 := h.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hi1] at htr1; rw [hi2] at htr2
    simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm (FixedTangent.metric _ _), ← Finset.mul_sum] at htr1 htr2
    constructor
    · dsimp only [RHS₁]
      have h1 : (Y₁ u.1 (.density false) (d4bPointEquiv u.2) ^ 2)⁻¹ *
          (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (M₁ u)⁻¹ a b) = 4 := htr1
      calc Y₁ u.1 (.density false) (d4bPointEquiv u.2) ^ 2
          = (4 : ℂ)⁻¹ * (Y₁ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 * 4) := by field_simp
        _ = (4 : ℂ)⁻¹ * (Y₁ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 *
              ((Y₁ u.1 (.density false) (d4bPointEquiv u.2) ^ 2)⁻¹ *
                ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (M₁ u)⁻¹ a b)) := by rw [← h1]
        _ = (4 : ℂ)⁻¹ * ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (M₁ u)⁻¹ a b := by
              rw [← mul_assoc (Y₁ u.1 (.density false) (d4bPointEquiv u.2) ^ 2), mul_inv_cancel₀ hsq1, one_mul]
    · dsimp only [RHS₂]
      have h2 : (Y₂ u.1 (.density false) (d4bPointEquiv u.2) ^ 2)⁻¹ *
          (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (M₂ u)⁻¹ a b) = 4 := htr2
      calc Y₂ u.1 (.density false) (d4bPointEquiv u.2) ^ 2
          = (4 : ℂ)⁻¹ * (Y₂ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 * 4) := by field_simp
        _ = (4 : ℂ)⁻¹ * (Y₂ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 *
              ((Y₂ u.1 (.density false) (d4bPointEquiv u.2) ^ 2)⁻¹ *
                ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (M₂ u)⁻¹ a b)) := by rw [← h2]
        _ = (4 : ℂ)⁻¹ * ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (M₂ u)⁻¹ a b := by
              rw [← mul_assoc (Y₂ u.1 (.density false) (d4bPointEquiv u.2) ^ 2), mul_inv_cancel₀ hsq2, one_mul]
  have hσ0_eq : ∀ y ∈ Ud, Y₁ 0 (.density false) (d4bPointEquiv y) = Y₂ 0 (.density false) (d4bPointEquiv y) := by
    intro y hy
    have hsq := hsq_eq (0, y) ⟨Metric.mem_ball_self hr_d, hy⟩
    have hR0 : RHS₁ (0, y) = RHS₂ (0, y) := by
      dsimp only [RHS₁, RHS₂]; congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [(hMinv_j a b).2.2.1 y hy]
    have hdiff : (Y₁ 0 (.density false) (d4bPointEquiv y) - Y₂ 0 (.density false) (d4bPointEquiv y)) *
        (Y₁ 0 (.density false) (d4bPointEquiv y) + Y₂ 0 (.density false) (d4bPointEquiv y)) = 0 := by
      calc _ = Y₁ 0 (.density false) (d4bPointEquiv y) ^ 2 - Y₂ 0 (.density false) (d4bPointEquiv y) ^ 2 := by ring
        _ = RHS₁ (0, y) - RHS₂ (0, y) := by rw [hsq.1, hsq.2]
        _ = 0 := sub_eq_zero.mpr hR0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (hDB (0, y) ⟨Metric.mem_ball_self hr_d, hy⟩).2.2.2.2.2.2.1)
  exact ⟨r_d, RHS₁, RHS₂, hr_d, hRHS_an1, hRHS_an2, hRHS_j,
    fun u hu => ⟨(hDB u hu).2.2.1, (hDB u hu).2.2.2.1, (hDB u hu).2.2.2.2.1, (hDB u hu).2.2.2.2.2.1,
      (hDB u hu).2.2.2.2.2.2.2.2.2.1, (hDB u hu).2.2.2.2.2.2.2.2.2.2.1, (hsq_eq u hu).1, (hsq_eq u hu).2⟩,
    hσ0_eq⟩

private theorem d4b_step4b_density_solve
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    {N d d_den : ℕ} (hd_den : d + N * (N + 1) ≤ d_den)
    (Y₁ Y₂ : ℂ → StoredRayTuple ℂ)
    {r_d : ℝ} (hr_d : 0 < r_d)
    {RHS₁ RHS₂ : ℂ × (Fin 4 → ℂ) → ℂ}
    (hRHS_an1 : AnalyticOnNhd ℂ RHS₁ (ball 0 r_d ×ˢ ball 0 r_d))
    (hRHS_an2 : AnalyticOnNhd ℂ RHS₂ (ball 0 r_d ×ˢ ball 0 r_d))
    (hRHS_j : D4bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) r_d) N d_den RHS₁ RHS₂)
    (hDB : ∀ u ∈ ball (0 : ℂ) r_d ×ˢ ball (0 : Fin 4 → ℂ) r_d,
      AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => Y₁ q.1 (.density false) (d4bPointEquiv q.2)) u ∧
      AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => Y₂ q.1 (.density false) (d4bPointEquiv q.2)) u ∧
      Y₁ u.1 (.density false) (d4bPointEquiv u.2) ≠ 0 ∧
      Y₂ u.1 (.density false) (d4bPointEquiv u.2) ≠ 0 ∧
      Y₁ u.1 (.density false) (d4bPointEquiv u.2) * Y₁ u.1 (.density true) (d4bPointEquiv u.2) = 1 ∧
      Y₂ u.1 (.density false) (d4bPointEquiv u.2) * Y₂ u.1 (.density true) (d4bPointEquiv u.2) = 1 ∧
      Y₁ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 = RHS₁ u ∧
      Y₂ u.1 (.density false) (d4bPointEquiv u.2) ^ 2 = RHS₂ u)
    (hσ0_eq : ∀ y ∈ ball (0 : Fin 4 → ℂ) r_d,
      Y₁ 0 (.density false) (d4bPointEquiv y) = Y₂ 0 (.density false) (d4bPointEquiv y)) :
    ∀ inv : Bool,
      SpatialJetEqAtMarkV2 N d
        (fun x => jetTrunc N (fun ε => Y₁ ε (.density inv) x))
        (fun x => jetTrunc N (fun ε => Y₂ ε (.density inv) x)) := by
  let Ud : Set (Fin 4 → ℂ) := ball 0 r_d
  have hUdO : IsOpen Ud := isOpen_ball
  let V₅ : Set (Fin 5 → ℂ) := {v | (fun k : Fin 4 => v (Fin.castAdd 1 k)) ∈ Ud}
  have hV₅O : IsOpen V₅ := hUdO.preimage (continuous_pi fun k => continuous_apply (Fin.castAdd 1 k))
  let F1σ : ℂ × (Fin 5 → ℂ) → (Fin 1 → ℂ) := fun p _ => p.2 4 ^ 2 - RHS₁ (p.1, fun k => p.2 (Fin.castAdd 1 k))
  let F2σ : ℂ × (Fin 5 → ℂ) → (Fin 1 → ℂ) := fun p _ => p.2 4 ^ 2 - RHS₂ (p.1, fun k => p.2 (Fin.castAdd 1 k))
  let σ1 : ℂ × (Fin 4 → ℂ) → (Fin 1 → ℂ) := fun u _ => Y₁ u.1 (.density false) (d4bPointEquiv u.2)
  let σ2 : ℂ × (Fin 4 → ℂ) → (Fin 1 → ℂ) := fun u _ => Y₂ u.1 (.density false) (d4bPointEquiv u.2)
  have hFσ_an : ∀ a : Fin 1, AnalyticOnNhd ℂ (fun p => F1σ p a) (ball 0 r_d ×ˢ V₅) ∧
      AnalyticOnNhd ℂ (fun p => F2σ p a) (ball 0 r_d ×ˢ V₅) := fun _ =>
    ⟨fun p hp => (d4b_an_sub (d4b_an_mul (d4b_an_comp_of analyticAt_snd (d4b_an_proj 4 p.2)) (d4b_an_comp_of analyticAt_snd (d4b_an_proj 4 p.2)))
        (d4b_an_comp_of (analyticAt_fst.prod (d4b_an_pi fun k => d4b_an_comp_of analyticAt_snd (d4b_an_proj (Fin.castAdd 1 k) p.2))) (hRHS_an1 (p.1, fun k => p.2 (Fin.castAdd 1 k)) ⟨hp.1, hp.2⟩))).congr (Eventually.of_forall fun q => by simp [F1σ, sq]),
      fun p hp => (d4b_an_sub (d4b_an_mul (d4b_an_comp_of analyticAt_snd (d4b_an_proj 4 p.2)) (d4b_an_comp_of analyticAt_snd (d4b_an_proj 4 p.2)))
        (d4b_an_comp_of (analyticAt_fst.prod (d4b_an_pi fun k => d4b_an_comp_of analyticAt_snd (d4b_an_proj (Fin.castAdd 1 k) p.2))) (hRHS_an2 (p.1, fun k => p.2 (Fin.castAdd 1 k)) ⟨hp.1, hp.2⟩))).congr (Eventually.of_forall fun q => by simp [F2σ, sq])⟩
  let T₅ : Finset (Fin 5) := {0, 1, 2, 3}
  have hFσ_jet : ∀ a : Fin 1, D4bJetEq T₅ V₅ N d_den (fun p => F1σ p a) (fun p => F2σ p a) := fun _ l hl => by
    have hpull := hEng.2.2.1.1 5 4 T₅ Finset.univ V₅ Ud (fun v k => v (Fin.castAdd 1 k)) (d_den + 1) _
      hV₅O hUdO (fun k v _ => d4b_an_proj (Fin.castAdd 1 k) v) (fun _ hv => hv)
      (fun v _ hv0 k _ => hv0 (Fin.castAdd 1 k) (by fin_cases k <;> decide)) (hRHS_j l hl)
    have hneg := ((hId 5 T₅ V₅ hV₅O).2.2.1 (d_den + 1) _ _ (d4b_ideal_zero hV₅O _) hpull).2
    refine (hId 5 T₅ V₅ hV₅O).2.2.2.2.2.2.2.2.2.1 _ _ _ hneg fun v hv => ?_
    dsimp only [Pi.sub_apply, zero_sub]
    have hA1 : AnalyticAt ℂ (fun ε => RHS₁ (ε, fun k => v (Fin.castAdd 1 k))) 0 :=
      d4b_an_slice_fst (hRHS_an1 (0, fun k => v (Fin.castAdd 1 k)) ⟨Metric.mem_ball_self hr_d, hv⟩)
    have hA2 : AnalyticAt ℂ (fun ε => RHS₂ (ε, fun k => v (Fin.castAdd 1 k))) 0 :=
      d4b_an_slice_fst (hRHS_an2 (0, fun k => v (Fin.castAdd 1 k)) ⟨Metric.mem_ball_self hr_d, hv⟩)
    have hrew : (fun ε => F1σ (ε, v) 0 - F2σ (ε, v) 0) =
        fun ε => RHS₂ (ε, fun k => v (Fin.castAdd 1 k)) - RHS₁ (ε, fun k => v (Fin.castAdd 1 k)) := by
      funext ε; dsimp only [F1σ, F2σ]; ring
    rw [hrew, d4b_ampTaylorCoeff_sub_lin hA2 hA1 l, d4b_ampTaylorCoeff_sub_lin hA1 hA2 l]; ring
  have hσ_jet_raw := hEng.2.2.2.1 4 1 Finset.univ T₅ Ud V₅ r_d N d_den F1σ F2σ σ1 σ2
    hUdO hV₅O hr_d (by omega)
    (fun a => (hFσ_an a).1) (fun a => (hFσ_an a).2) hFσ_jet
    (fun _ u hu => (hDB u hu).1) (fun _ u hu => (hDB u hu).2.1)
    (fun u hu => ⟨by simpa [V₅, Fin.append_left] using hu.2, by simpa [V₅, Fin.append_left] using hu.2⟩)
    (fun y hy => by ext _; exact hσ0_eq y hy)
    (fun y _ hy0 j => Fin.addCases (m := 4) (n := 1)
      (fun k _ => (Fin.append_left y (σ1 (0, y)) k).trans (hy0 k (Finset.mem_univ k)))
      (fun b hb => by fin_cases b; simp [T₅] at hb) j)
    (fun u hu => by
      rcases u with ⟨ε, y⟩; ext _; dsimp only [F1σ, F2σ]
      have hl : (fun k : Fin 4 => Fin.append y (σ1 (ε, y)) (Fin.castAdd 1 k)) = y := by ext k; exact Fin.append_left _ _ k
      have hl2 : (fun k : Fin 4 => Fin.append y (σ2 (ε, y)) (Fin.castAdd 1 k)) = y := by ext k; exact Fin.append_left _ _ k
      have hr1 : Fin.append y (σ1 (ε, y)) 4 = Y₁ ε (.density false) (d4bPointEquiv y) := Fin.append_right y (σ1 (ε, y)) (0 : Fin 1)
      have hr2 : Fin.append y (σ2 (ε, y)) 4 = Y₂ ε (.density false) (d4bPointEquiv y) := Fin.append_right y (σ2 (ε, y)) (0 : Fin 1)
      rw [hl, hl2, hr1, hr2, (hDB (ε, y) hu).2.2.2.2.2.2.1, (hDB (ε, y) hu).2.2.2.2.2.2.2, sub_self, sub_self])
    (fun y hy => by
      rw [Matrix.det_fin_one]
      change k5PD 4 (fun v => F1σ (0, v) 0) (Fin.append y (σ1 (0, y))) ≠ 0
      let e4 : Fin 5 → ℂ := Pi.single (4 : Fin 5) (1 : ℂ)
      have hline : (fun t : ℂ => F1σ (0, Fin.append y (σ1 (0, y)) + t • e4) 0) =
          (fun t : ℂ => (Y₁ 0 (.density false) (d4bPointEquiv y) + t) ^ 2 - RHS₁ (0, y)) := by
        funext t; dsimp only [F1σ]
        have hl : (fun k : Fin 4 => (Fin.append y (σ1 (0, y)) + t • e4) (Fin.castAdd 1 k)) = y := by
          ext k
          have hne : Fin.castAdd 1 k ≠ (4 : Fin 5) := fun h => by have := congrArg Fin.val h; simp at this; omega
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e4, Pi.single_eq_of_ne hne, mul_zero, add_zero]
          exact Fin.append_left y (σ1 (0, y)) k
        have hr : (Fin.append y (σ1 (0, y)) + t • e4) 4 = Y₁ 0 (.density false) (d4bPointEquiv y) + t := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e4, Pi.single_eq_same, mul_one]
          exact congrArg (· + t) (Fin.append_right y (σ1 (0, y)) (0 : Fin 1))
        rw [hl, hr]
      have hd1 : HasDerivAt (fun t : ℂ => F1σ (0, Fin.append y (σ1 (0, y)) + t • e4) 0)
          (k5PD 4 (fun v => F1σ (0, v) 0) (Fin.append y (σ1 (0, y)))) 0 := by
        have hl : HasDerivAt (fun t : ℂ => Fin.append y (σ1 (0, y)) + t • e4) e4 0 := by
          have h1 := (hasDerivAt_const (0 : ℂ) (Fin.append y (σ1 (0, y)))).add ((hasDerivAt_id (0 : ℂ)).smul_const e4)
          rw [zero_add, one_smul] at h1; exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        have hFa := (d4b_an_slice_snd ((hFσ_an 0).1 (0, Fin.append y (σ1 (0, y)))
          ⟨Metric.mem_ball_self hr_d, by simpa [V₅, Fin.append_left] using hy⟩)).differentiableAt.hasFDerivAt
        have hfd : HasFDerivAt (fun v => F1σ (0, v) 0) (fderiv ℂ (fun v => F1σ (0, v) 0) (Fin.append y (σ1 (0, y))))
            (Fin.append y (σ1 (0, y)) + (0 : ℂ) • e4) := by
          rw [zero_smul, add_zero]; exact hFa
        exact (hfd.comp_hasDerivAt 0 hl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have hd2 : HasDerivAt (fun t : ℂ => (Y₁ 0 (.density false) (d4bPointEquiv y) + t) ^ 2 - RHS₁ (0, y))
          (2 * Y₁ 0 (.density false) (d4bPointEquiv y)) 0 := by
        have hadd : HasDerivAt (fun t : ℂ => Y₁ 0 (.density false) (d4bPointEquiv y) + t) 1 0 := by
          have h := (hasDerivAt_const (0 : ℂ) (Y₁ 0 (.density false) (d4bPointEquiv y))).add (hasDerivAt_id 0)
          rw [zero_add] at h; exact h
        have hsub := (hadd.pow 2).sub (hasDerivAt_const (0 : ℂ) (RHS₁ (0, y)))
        simp only [add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, sub_zero] at hsub
        exact hsub
      rw [hline] at hd1; rw [hd1.unique hd2]
      exact mul_ne_zero (by norm_num) (hDB (0, y) ⟨Metric.mem_ball_self hr_d, hy⟩).2.2.1)
  have hσf_j : D4bJetEq Finset.univ Ud N d
      (fun u => Y₁ u.1 (.density false) (d4bPointEquiv u.2))
      (fun u => Y₂ u.1 (.density false) (d4bPointEquiv u.2)) :=
    d4b_jet_mono hCalc hUdO (by omega) (hσ_jet_raw 0)
  intro inv; cases inv
  · exact d4b_spatial_of_ideal_fin4 hCalc hTrunc hr_d hr_d
      (f₁ := fun u => Y₁ u.1 (.density false) u.2) (f₂ := fun u => Y₂ u.1 (.density false) u.2)
      (fun u hu => (hDB u hu).1) (fun u hu => (hDB u hu).2.1) hσf_j
  · have hinv_j := (hEng.1 4 Finset.univ Ud r_d N d hUdO hr_d).2.1
      (fun u => Y₁ u.1 (.density false) (d4bPointEquiv u.2))
      (fun u => Y₂ u.1 (.density false) (d4bPointEquiv u.2))
      (fun u hu => (hDB u hu).1) (fun u hu => (hDB u hu).2.1)
      (fun y hy => ⟨(hDB (0, y) ⟨Metric.mem_ball_self hr_d, hy⟩).2.2.1, hσ0_eq y hy⟩) hσf_j
    have hEq1 : ∀ u ∈ ball (0 : ℂ) r_d ×ˢ Ud,
        Y₁ u.1 (.density true) (d4bPointEquiv u.2) = (Y₁ u.1 (.density false) (d4bPointEquiv u.2))⁻¹ := fun u hu =>
      eq_inv_of_mul_eq_one_right (hDB u hu).2.2.2.2.1
    have hEq2 : ∀ u ∈ ball (0 : ℂ) r_d ×ˢ Ud,
        Y₂ u.1 (.density true) (d4bPointEquiv u.2) = (Y₂ u.1 (.density false) (d4bPointEquiv u.2))⁻¹ := fun u hu =>
      eq_inv_of_mul_eq_one_right (hDB u hu).2.2.2.2.2.1
    exact d4b_spatial_of_ideal_fin4 hCalc hTrunc hr_d hr_d
      (f₁ := fun u => Y₁ u.1 (.density true) u.2) (f₂ := fun u => Y₂ u.1 (.density true) u.2)
      (fun u hu => (d4b_an_inv ((hDB u hu).1) (hDB u hu).2.2.1).congr
        (Filter.Eventually.mono ((isOpen_ball.prod hUdO).mem_nhds hu) fun q hq => (hEq1 q hq).symm))
      (fun u hu => (d4b_an_inv ((hDB u hu).2.1) (hDB u hu).2.2.2.1).congr
        (Filter.Eventually.mono ((isOpen_ball.prod hUdO).mem_nhds hu) fun q hq => (hEq2 q hq).symm))
      (fun l hl => (hId 4 Finset.univ Ud hUdO).2.2.2.2.2.2.2.2.2.1 _ _ _ (hinv_j l hl) fun y hy =>
        d4b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hr_d))
          fun ε hε => by dsimp only; rw [hEq1 (ε, y) ⟨hε, hy⟩, hEq2 (ε, y) ⟨hε, hy⟩]) l)

/-! ## Section 5: Final Assembly (`S_5_9_normalizer_moser_graph_prefix_v1_v1`) -/

theorem S_5_9_normalizer_moser_graph_prefix_v1_v1
    (hD4b1 : T_5_9_normalizer_moser_contact_prefix_v1)
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hBasic : T_5_jet_coeff_basic)
    (hPreRead : T_6_3_actual_pre_evaluation_read_on_joint_neighborhood)
    (hLaunch0 : T_6_3_launch_label_at_mark_of_central_direction)
    (hFour : T_6_3_launch_four_evaluation_laws_of_normalizer) :
    T_5_9_normalizer_moser_graph_prefix_v1 := by
  intro N d
  let N2 : ℕ := N * (N + 1)
  let d_den : ℕ := d + N2
  let d_eval_t : ℕ := max (d + N) (max (d_den + 1) (d_den + N))
  let d_gbe : ℕ := max (d_eval_t + N2) (d + N)
  let d_u : ℕ := max (d_gbe + N) (d + N)
  let d_Z : ℕ := max (d_u + N2) (d_gbe + N)
  let d_d4b1 : ℕ := max d (d_Z + N)
  obtain ⟨D_1, h1_step⟩ := hD4b1 N d_d4b1
  refine ⟨max D_1 (d_den + N), fun P hP Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
      hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂ hMetAn hMetFlat hMetJet => ?_⟩
  obtain ⟨⟨rε_m, δ_m, R_m, hrε_m, hδ_m, h1R_m, hTube_m, hMosF, hMosMul, hJtilde⟩,
      hMosInv, hContOv, ⟨rε_s, rPt_s, R_z, hrε_s, hrPt_s, h1R_z, hSkyB⟩⟩ :=
    h1_step P hP Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
      hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂ hMetAn hMetFlat
      (fun a b => ⟨(hMetJet a b).1, fun l hl m hm => (hMetJet a b).2 l hl m (le_trans hm (le_max_left _ _))⟩)
  have hClause1 : ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧ (∀ i, k5Tube δ R ⊆ D₁.chart i ∩ D₂.chart i) ∧
      (∀ i (q : Fin 5), ContactNormalJetEq N d (k5Tube δ R)
        (fun z => jetTrunc N (fun ε => Y₁ ε (.moser i false q) z))
        (fun z => jetTrunc N (fun ε => Y₂ ε (.moser i false q) z))) ∧
      (∀ i (inv : Bool), ContactNormalJetEq N d (k5Tube δ R)
        (fun z => jetTrunc N (fun ε => Y₁ ε (.moserMultiplier i inv) z))
        (fun z => jetTrunc N (fun ε => Y₂ ε (.moserMultiplier i inv) z))) :=
    ⟨δ_m, R_m, hδ_m, h1R_m, hTube_m,
      fun i q l hl => hCalc.2.2.2.2.1 5 k5NormalIdx (k5Tube δ_m R_m) (d4b_isOpen_k5Tube δ_m R_m)
        (m := d + 1) (n := d_d4b1 + 1) _ (Nat.add_le_add_right (le_max_left _ _) 1) (hMosF i q l hl),
      fun i inv l hl => hCalc.2.2.2.2.1 5 k5NormalIdx (k5Tube δ_m R_m) (d4b_isOpen_k5Tube δ_m R_m)
        (m := d + 1) (n := d_d4b1 + 1) _ (Nat.add_le_add_right (le_max_left _ _) 1) (hMosMul i inv l hl)⟩
  have hClause2 : ∀ i (q : Fin 5) (l : ℕ), l ≤ N → ∀ z : P9Pt, z ∈ StoredSkyCore (.moser i true q) →
      AnalyticAt ℂ (fun w : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.moser i true q) w)) l) z ∧
      AnalyticAt ℂ (fun w : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.moser i true q) w)) l) z ∧
      ∀ m ≤ d,
        iteratedFDeriv ℂ m (fun w : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.moser i true q) w)) l) z =
          iteratedFDeriv ℂ m (fun w : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.moser i true q) w)) l) z :=
    fun i q l hl z hz =>
      ⟨(hMosInv i q l hl z hz).1, (hMosInv i q l hl z hz).2.1,
       fun m hm => (hMosInv i q l hl z hz).2.2 m (le_trans hm (le_max_left _ _))⟩
  have hClause3 : ∀ i j, ∃ U : Set P9Pt, IsOpen U ∧ {z | CompactModelSkyOverlap i j z} ⊆ U ∧
      U ⊆ (norm₁ 0).2.1 i j ∩ (norm₂ 0).2.1 i j ∧
      (∀ q : Fin 5, ContactNormalJetEq N d U
        (fun z => jetTrunc N (fun ε => Y₁ ε (.contact i j q) z))
        (fun z => jetTrunc N (fun ε => Y₂ ε (.contact i j q) z))) ∧
      (∀ inv : Bool, ContactNormalJetEq N d U
        (fun z => jetTrunc N (fun ε => Y₁ ε (.multiplier i j inv) z))
        (fun z => jetTrunc N (fun ε => Y₂ ε (.multiplier i j inv) z))) := by
    intro i j
    obtain ⟨U, hUO, hSkyU, hUN, hCJ, hMJ⟩ := hContOv i j
    exact ⟨U, hUO, hSkyU, hUN,
      fun q l hl => hCalc.2.2.2.2.1 5 k5NormalIdx U hUO (m := d + 1) (n := d_d4b1 + 1) _
        (Nat.add_le_add_right (le_max_left _ _) 1) (hCJ q l hl),
      fun inv l hl => hCalc.2.2.2.2.1 5 k5NormalIdx U hUO (m := d + 1) (n := d_d4b1 + 1) _
        (Nat.add_le_add_right (le_max_left _ _) 1) (hMJ inv l hl)⟩
  have hJtilde' : ∀ i (q : Fin 5),
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i true (generationFlatToPhysical u.2) q)
        (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i true (generationFlatToPhysical u.2) q)
        (ball 0 rε_m ×ˢ k5Tube δ_m R_m) ∧
      (∀ z ∈ k5Tube δ_m R_m,
        storedMoser (Y₁ 0) i true (generationFlatToPhysical z) q = z q ∧
        storedMoser (Y₂ 0) i true (generationFlatToPhysical z) q = z q) ∧
      D4bJetEq k5NormalIdx (k5Tube δ_m R_m) N (d_Z + N)
        (fun u => storedMoser (Y₁ u.1) i true (generationFlatToPhysical u.2) q)
        (fun u => storedMoser (Y₂ u.1) i true (generationFlatToPhysical u.2) q) := by
    intro i q
    refine ⟨(hJtilde i q).1, (hJtilde i q).2.1, (hJtilde i q).2.2.1, fun l hl => ?_⟩
    have h1 := hCalc.2.2.2.2.1 5 k5NormalIdx (k5Tube δ_m R_m) (d4b_isOpen_k5Tube δ_m R_m)
      (m := d_Z + N + 1) (n := d_d4b1 + 1) _ (Nat.add_le_add_right (le_max_right _ _) 1) ((hJtilde i q).2.2.2 l hl)
    refine (hId 5 k5NormalIdx (k5Tube δ_m R_m) (d4b_isOpen_k5Tube δ_m R_m)).2.2.2.2.2.2.2.2.2.1 _ _ _ h1 fun z hz => ?_
    rw [d4b_jetCoeff_sub hBasic N _ _ l, hTrunc N _ l, hTrunc N _ l]; simp only [hl, ↓reduceIte]
    exact (d4b_ampTaylorCoeff_sub_lin
      (d4b_an_slice_fst ((hJtilde i q).1 (0, z) ⟨Metric.mem_ball_self hrε_m, hz⟩))
      (d4b_an_slice_fst ((hJtilde i q).2.1 (0, z) ⟨Metric.mem_ball_self hrε_m, hz⟩)) l).symm
  have hSkyB' : ∀ (i : K5Chart) (q : Fin 5),
      let U₆s : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        (skyBranch (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (u.2 4, u.2 5)).1 q)
        (ball 0 rε_s ×ˢ U₆s) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        (skyBranch (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (u.2 4, u.2 5)).1 q)
        (ball 0 rε_s ×ˢ U₆s) ∧
      (∀ w ∈ U₆s,
        (skyBranch (A₁.frame 0) (A₁.geodesic 0) A₁.timeRadius A₁.chartRadius
          (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (w 4, w 5)).1 q =
        (skyBranch (A₂.frame 0) (A₂.geodesic 0) A₂.timeRadius A₂.chartRadius
          (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (w 4, w 5)).1 q) ∧
      (∀ w ∈ U₆s, (∀ k : Fin 4, w (Fin.castAdd 2 k) = 0) →
        (skyBranch (A₁.frame 0) (A₁.geodesic 0) A₁.timeRadius A₁.chartRadius
          (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (w 4, w 5)).1 q =
        (![0, 0, 0, w 4, w 5] : P9Pt) q) ∧
      D4bJetEq ({0, 1, 2, 3} : Finset (Fin 6)) U₆s N (d_Z + N)
        (fun u => (skyBranch (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (u.2 4, u.2 5)).1 q)
        (fun u => (skyBranch (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius
          (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (u.2 4, u.2 5)).1 q) :=
    fun i q => ⟨(hSkyB i q).1, (hSkyB i q).2.1, (hSkyB i q).2.2.1, (hSkyB i q).2.2.2.1,
      d4b_jet_mono hCalc (d4b_isOpen_U6 rPt_s R_z) (le_max_right _ _) (hSkyB i q).2.2.2.2⟩
  obtain ⟨rε₁, rPt₁, R₁, hrε₁, hrPt₁, h1R₁, hrPt₁_le, hR₁_le, hPre⟩ :=
    d4b_step1_pre_eval_graph hCalc hEng hId hPreRead hLaunch0
      (le_max_left _ _) (le_max_left _ _) (le_max_right _ _)
      P hP Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
      hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂
      hrε_m hδ_m h1R_m hJtilde' hrε_s hrPt_s h1R_z hSkyB'
  have hEv4₁ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ ε)) D₁ (Y₁ ε) ∧
      IsLaunchChartNormalization P D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (norm₁ ε) ∧
      IsPrescribedAuxiliaryMetric D₁ (Y₁ ε) (L₁.metric ε) ∧
      IsStoredRayGeometry D₁ (Y₁ ε) (norm₁ ε) :=
    hEv₁.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hEv4₂ : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
      IsLaunchChartNormalization P D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (norm₂ ε) ∧
      IsPrescribedAuxiliaryMetric D₂ (Y₂ ε) (L₂.metric ε) ∧
      IsStoredRayGeometry D₂ (Y₂ ε) (norm₂ ε) :=
    hEv₂.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  obtain ⟨rε_e, rPt_e, hrε_e, hrPt_e, hrε_e_le, hrPt_e_le, hEvF⟩ :=
    d4b_step2a_eval_false hEng hId P Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂ hEv4₁ hEv4₂
      hrε₁ hrPt₁ h1R₁ hrPt₁_le (hPre (false, false)).2
  obtain ⟨rε_t, rPt_t, hrε_t, hrPt_t, hrε_t_le, hrPt_t_le, hEt_mem, hEvT⟩ :=
    d4b_step2b_eval_true hCalc hEng hId hFour (le_max_left _ _) P Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
      hDom₁ hDom₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv4₁ hEv4₂ hrε_e hrPt_e hEvF
  have hClause5a : ∀ (inv : Bool) (a : Index),
      SpatialJetEqAtMarkV2 N d
        (fun x => jetTrunc N (fun ε => Y₁ ε (.evaluation inv a) x))
        (fun x => jetTrunc N (fun ε => Y₂ ε (.evaluation inv a) x)) := by
    intro inv a; cases inv
    · exact d4b_spatial_of_ideal_fin4 hCalc hTrunc hrε_e hrPt_e
        (f₁ := fun u => Y₁ u.1 (.evaluation false a) u.2) (f₂ := fun u => Y₂ u.1 (.evaluation false a) u.2)
        (hEvF a).1 (hEvF a).2.1 (d4b_jet_mono hCalc isOpen_ball (by omega) (hEvF a).2.2.2)
    · exact d4b_spatial_of_ideal_fin4 hCalc hTrunc hrε_t hrPt_t
        (f₁ := fun u => Y₁ u.1 (.evaluation true a) u.2) (f₂ := fun u => Y₂ u.1 (.evaluation true a) u.2)
        (hEvT a).1 (hEvT a).2.1 (d4b_jet_mono hCalc isOpen_ball (by omega) (hEvT a).2.2.2)
  have hClause4 := d4b_step3_post_eval_graph hCalc hEng hId hTrunc
    (le_max_right _ _) (le_max_right _ _) (le_max_left _ _)
    P Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂ hDom₁ hDom₂ hCen₁ hEv4₁ hEv4₂
    hrε_t hrPt_t h1R₁ hrε_t_le hrε_e_le hrPt_t_le hrPt_e_le hrPt₁_le hR₁_le hPre hEt_mem hEvT
  obtain ⟨r_d, RHS₁, RHS₂, hr_d, hRHS_an1, hRHS_an2, hRHS_j, hDB, hσ0_eq⟩ :=
    d4b_step4a_pullback_rhs hCalc hEng hId hTrunc
      (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _))
      P Λ D₁ D₂ L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂ hDom₁ hDom₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv4₁ hEv4₂
      hMetAn hMetFlat
      (fun a b => ⟨(hMetJet a b).1, fun l hl m hm => (hMetJet a b).2 l hl m (le_trans hm (le_max_right _ _))⟩)
      hrε_t hrPt_t hEvT
  have hClause5b := d4b_step4b_density_solve hCalc hEng hId hTrunc le_rfl Y₁ Y₂
    hr_d hRHS_an1 hRHS_an2 hRHS_j hDB hσ0_eq
  exact ⟨hClause1, hClause2, hClause3, hClause4, hClause5a, hClause5b⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
