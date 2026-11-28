module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_metric_curv_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normal_ideal_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_jet_ode_implicit_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_nine_grid_right_inverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators Matrix

/-! ## Section 0: Core analytic, `ampTaylorCoeff`, perturbation, and coordinate-bridge helpers -/

private abbrev D3bJetEq {p : ℕ} (S : Finset (Fin p)) (U : Set (Fin p → ℂ)) (N D : ℕ)
    (f₁ f₂ : ℂ × (Fin p → ℂ) → ℂ) : Prop :=
  ∀ l ≤ N, (fun x => ampTaylorCoeff (fun ε => f₁ (ε, x) - f₂ (ε, x)) l) ∈ k5LocIdeal S U (D + 1)

private theorem d3b_an_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {f g : E → F}
    (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun v => f v + g v) u :=
  (hf.add hg).congr (Eventually.of_forall fun _ => rfl)

private theorem d3b_an_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {f g : E → F}
    (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun v => f v - g v) u :=
  (hf.sub hg).congr (Eventually.of_forall fun _ => rfl)

private theorem d3b_an_neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {f : E → F}
    (hf : AnalyticAt ℂ f u) :
    AnalyticAt ℂ (fun v => -f v) u :=
  hf.neg.congr (Eventually.of_forall fun _ => rfl)

private theorem d3b_an_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E} {f g : E → ℂ} (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun v => f v * g v) u :=
  (hf.mul hg).congr (Eventually.of_forall fun _ => rfl)

private theorem d3b_an_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E} {f : E → ℂ} (hf : AnalyticAt ℂ f u) (hne : f u ≠ 0) :
    AnalyticAt ℂ (fun v => (f v)⁻¹) u :=
  (hf.inv hne).congr (Eventually.of_forall fun _ => rfl)

private theorem d3b_an_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E} {f g : E → ℂ} (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) (hne : g u ≠ 0) :
    AnalyticAt ℂ (fun v => f v / g v) u :=
  (hf.div hg hne).congr (Eventually.of_forall fun _ => rfl)

private theorem d3b_an_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {c : E → ℂ} {f : E → F}
    (hc : AnalyticAt ℂ c u) (hf : AnalyticAt ℂ f u) :
    AnalyticAt ℂ (fun v => c v • f v) u :=
  (hc.smul hf).congr (Eventually.of_forall fun _ => rfl)

private theorem d3b_an_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {u : E} {f : E → F} {g : F → G} (hg : AnalyticAt ℂ g (f u)) (hf : AnalyticAt ℂ f u) :
    AnalyticAt ℂ (fun v => g (f v)) u :=
  (hg.comp hf).congr (Eventually.of_forall fun _ => rfl)

private theorem d3b_an_comp_of {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {u : E} {f : E → F} {g : F → G} (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g (f u)) :
    AnalyticAt ℂ (fun v => g (f v)) u :=
  (hg.comp hf).congr (Eventually.of_forall fun _ => rfl)

private theorem d3b_an_slice_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : ℂ × E → F} {a : ℂ} {x : E}
    (hg : AnalyticAt ℂ g (a, x)) : AnalyticAt ℂ (fun ε : ℂ => g (ε, x)) a :=
  d3b_an_comp_of (f := fun ε : ℂ => (ε, x)) (analyticAt_id.prod analyticAt_const) hg

private theorem d3b_an_slice_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : ℂ × E → F} {a : ℂ} {x : E}
    (hg : AnalyticAt ℂ g (a, x)) : AnalyticAt ℂ (fun y : E => g (a, y)) x :=
  d3b_an_comp_of (f := fun y : E => (a, y)) (analyticAt_const.prod analyticAt_id) hg

private theorem d3b_an_finset_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {ι : Type*} {u : E} (s : Finset ι)
    (f : ι → E → F) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) u) :
    AnalyticAt ℂ (fun v => ∑ i ∈ s, f i v) u := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (analyticAt_const (v := (0 : F)))
  | @insert a t ha ih =>
    refine (d3b_an_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))).congr (Eventually.of_forall fun v => ?_)
    simp [Finset.sum_insert ha]

private theorem d3b_an_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {u : E} {f : E → ι → ℂ}
    (hf : ∀ i : ι, AnalyticAt ℂ (fun v => f v i) u) :
    AnalyticAt ℂ f u := by
  refine (d3b_an_finset_sum Finset.univ
    (fun i v => f v i • Pi.single (M := fun _ : ι => ℂ) i (1 : ℂ))
    fun i _ => d3b_an_smul (hf i) analyticAt_const).congr (Eventually.of_forall fun v => ?_)
  funext j
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

/-- Local higher-order chain rule for right-composition with a continuous linear map at a point
where `f` is analytic (avoids requiring global `ContDiff`). -/
private theorem d3b_iteratedFDeriv_comp_clm {E F G : Type*}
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

private theorem d3b_an_proj {ι : Type*} [Fintype ι] (i : ι) (x : ι → ℂ) :
    AnalyticAt ℂ (fun y : ι → ℂ => y i) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt x).congr
    (Eventually.of_forall fun _ => rfl)

private theorem d3b_an_pow_id (n : ℕ) (z : ℂ) : AnalyticAt ℂ (fun ε : ℂ => ε ^ n) z :=
  (analyticAt_id.pow n).congr (Eventually.of_forall fun _ => rfl)

private theorem d3b_anOn_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {W : Set E} {f g : E → F}
    (hf : AnalyticOnNhd ℂ f W) (hg : AnalyticOnNhd ℂ g W) :
    AnalyticOnNhd ℂ (fun v => f v - g v) W :=
  fun u hu => d3b_an_sub (hf u hu) (hg u hu)

private theorem d3b_an_k5PD_joint {p : ℕ} {U : Set (Fin p → ℂ)} {r : ℝ}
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
  have hmem : ball (0 : ℂ) r ×ˢ U ∈ 𝓝 u := (isOpen_ball.prod hU).mem_nhds hu
  filter_upwards [hmem] with q hq
  have hqA : AnalyticAt ℂ f q := hf q hq
  have hlin : HasFDerivAt (fun y : Fin p → ℂ => (q.1, y))
      (ContinuousLinearMap.inr ℂ ℂ (Fin p → ℂ)) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have hcomp := hqA.differentiableAt.hasFDerivAt.comp q.2 hlin
  change fderiv ℂ f q (0, Pi.single j 1) = fderiv ℂ (f ∘ fun y => (q.1, y)) q.2 (Pi.single j 1)
  rw [hcomp.fderiv]
  rfl

private theorem d3b_compact_eps_radius {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {K : Set E} (hK : IsCompact K)
    {f : ℂ × E → F} (hf : ∀ x ∈ K, AnalyticAt ℂ f (0, x)) :
    ∃ r : ℝ, 0 < r ∧ ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ AnalyticOnNhd ℂ f (ball 0 r ×ˢ W) := by
  classical
  have hex : ∀ x ∈ K, ∃ rx > (0 : ℝ), ∃ δx > (0 : ℝ),
      AnalyticOnNhd ℂ f (ball 0 rx ×ˢ ball x δx) := by
    intro x hx
    have hev := (hf x hx).eventually_analyticAt
    rw [Metric.eventually_nhds_iff_ball] at hev
    obtain ⟨η, hη, hball⟩ := hev
    refine ⟨η, hη, η, hη, fun q hq => hball q ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hq.1, Metric.mem_ball.mp hq.2⟩
  choose rx hrx δx hδx hAn using hex
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => if hx : x ∈ K then ball x (δx x hx) else ∅)
    fun x hx => by
      simp only [hx, ↓reduceDIte]
      exact Metric.ball_mem_nhds x (hδx x hx)
  by_cases htE : t.Nonempty
  · let r0 : ℝ := t.inf' htE (fun x => if hx : x ∈ K then rx x hx else 1)
    have hr0 : 0 < r0 := by
      rw [Finset.lt_inf'_iff]
      intro x _
      by_cases hx : x ∈ K
      · simp only [hx, ↓reduceDIte]; exact hrx x hx
      · simp only [hx, ↓reduceDIte]; norm_num
    let W : Set E := ⋃ x ∈ t, if hx : x ∈ K then ball x (δx x hx) else ∅
    refine ⟨r0, hr0, W, isOpen_biUnion fun x _ => ?_, ht, fun q hq => ?_⟩
    · by_cases hx : x ∈ K
      · simp only [hx, ↓reduceDIte]; exact isOpen_ball
      · simp only [hx, ↓reduceDIte]; exact isOpen_empty
    · obtain ⟨x, hx_t, hqW⟩ := Set.mem_iUnion₂.mp hq.2
      by_cases hx : x ∈ K
      · simp only [hx, ↓reduceDIte] at hqW
        have hrle : r0 ≤ rx x hx := by
          have := Finset.inf'_le (f := fun y => if hy : y ∈ K then rx y hy else 1) hx_t
          simpa only [hx, ↓reduceDIte] using this
        exact hAn x hx q ⟨Metric.ball_subset_ball hrle hq.1, hqW⟩
      · simp only [hx, ↓reduceDIte] at hqW
        exact False.elim hqW
  · rw [Finset.not_nonempty_iff_eq_empty] at htE
    subst htE
    have hKE : K = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    exact ⟨1, zero_lt_one, ∅, isOpen_empty, by simp [hKE], fun q hq => False.elim hq.2⟩

private theorem d3b_ideal_analytic (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hId : T_5_ideal_calculus) {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)}
    (hU : IsOpen U) {m : ℕ} {f : (Fin p → ℂ) → ℂ} (hf : f ∈ k5LocIdeal S U m) :
    AnalyticOnNhd ℂ f U :=
  ((hId p S U hU).1 f).1 (hCalc.2.2.2.2.1 p S U hU f (Nat.zero_le m) hf)

private theorem d3b_ideal_zero {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)}
    (hU : IsOpen U) (m : ℕ) : (fun _ : Fin p → ℂ => (0 : ℂ)) ∈ k5LocIdeal S U m := by
  intro x hx
  refine ⟨U, hU, hx, Subset.rfl, ?_⟩
  induction m with
  | zero => exact analyticOnNhd_const
  | succ k ih => exact ⟨fun _ _ => 0, fun _ _ => ih, fun _ _ => by simp⟩

private theorem d3b_ideal_finset_sum (hId : T_5_ideal_calculus)
    {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} (hU : IsOpen U) (m : ℕ)
    {ι : Type*} (s : Finset ι) (F : ι → (Fin p → ℂ) → ℂ)
    (hF : ∀ t ∈ s, F t ∈ k5LocIdeal S U m) :
    (fun x => ∑ t ∈ s, F t x) ∈ k5LocIdeal S U m := by
  classical
  obtain ⟨_, _, addSub, _, _, _, _, _, _, congr, _, _⟩ := hId p S U hU
  induction s using Finset.induction with
  | empty => simpa using d3b_ideal_zero hU m
  | @insert t s' ht ih =>
    exact congr m _ _
      (addSub m _ _ (hF t (Finset.mem_insert_self t s'))
        (ih fun u hu => hF u (Finset.mem_insert_of_mem hu))).1
      fun _ _ => by simp [Finset.sum_insert ht]

private theorem d3b_ideal_const_mul (hId : T_5_ideal_calculus)
    {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} (hU : IsOpen U) (m : ℕ)
    (c : ℂ) {f : (Fin p → ℂ) → ℂ} (hf : f ∈ k5LocIdeal S U m) :
    (fun x => c * f x) ∈ k5LocIdeal S U m := by
  obtain ⟨h0, _, _, hmul, _, _, _, _, _, hcongr, _, _⟩ := hId p S U hU
  have hc : (fun _ : Fin p → ℂ => c) ∈ k5LocIdeal S U 0 := (h0 _).2 analyticOnNhd_const
  have h1 := hmul 0 m _ _ hc hf
  rw [zero_add] at h1
  exact hcongr m _ _ h1 fun _ _ => rfl

private theorem d3b_ampTaylorCoeff_zero (f : ℂ → ℂ) : ampTaylorCoeff f 0 = f 0 := by
  simp [ampTaylorCoeff]

private theorem d3b_ampTaylorCoeff_congr_eq {f g : ℂ → ℂ} (hfg : f =ᶠ[𝓝 (0 : ℂ)] g) (l : ℕ) :
    ampTaylorCoeff f l = ampTaylorCoeff g l := by
  simp only [ampTaylorCoeff]
  rw [hfg.iteratedDeriv_eq]

private theorem d3b_jetCoeff_trunc_self (hTrunc : T_6_jet_coeff_trunc_formula)
    (f : ℂ → ℂ) (l : ℕ) : jetCoeff l (jetTrunc l f) l = ampTaylorCoeff f l := by
  rw [hTrunc l f l]; simp

private theorem d3b_ampTaylorCoeff_sub_lin
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (l : ℕ) :
    ampTaylorCoeff (fun ε => f ε - g ε) l = ampTaylorCoeff f l - ampTaylorCoeff g l := by
  have hfg : AnalyticAt ℂ (fun ε => f ε - g ε) 0 := d3b_an_sub hf hg
  have hadd : (fun ε => (f ε - g ε) + g ε) = f := funext fun ε => sub_add_cancel (f ε) (g ε)
  have h1 := (hRing l (fun ε => f ε - g ε) g hfg hg).1
  rw [hadd] at h1
  have h2 := congrArg (fun a => jetCoeff l a l) h1
  rw [(hBasic l).1, d3b_jetCoeff_trunc_self hTrunc, d3b_jetCoeff_trunc_self hTrunc,
    d3b_jetCoeff_trunc_self hTrunc] at h2
  linear_combination h2.symm

private theorem d3b_ampTaylorCoeff_add_lin
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (l : ℕ) :
    ampTaylorCoeff (fun ε => f ε + g ε) l = ampTaylorCoeff f l + ampTaylorCoeff g l := by
  have h1 := (hRing l f g hf hg).1
  have h2 := congrArg (fun a => jetCoeff l a l) h1
  rw [(hBasic l).1, d3b_jetCoeff_trunc_self hTrunc, d3b_jetCoeff_trunc_self hTrunc,
    d3b_jetCoeff_trunc_self hTrunc] at h2
  exact h2

private theorem d3b_ampTaylorCoeff_const_mul
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    (c : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (l : ℕ) :
    ampTaylorCoeff (fun ε => c * f ε) l = c * ampTaylorCoeff f l := by
  have h1 := (hRing l (fun _ => c) f analyticAt_const hf).2.1
  rw [(hRing l (fun _ => c) f analyticAt_const hf).2.2 c, ← Algebra.smul_def] at h1
  have h2 := congrArg (fun a => jetCoeff l a l) h1
  rw [(hBasic l).2.1, d3b_jetCoeff_trunc_self hTrunc, d3b_jetCoeff_trunc_self hTrunc] at h2
  exact h2

private theorem d3b_ampTaylorCoeff_finset_sum
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic) {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) (l : ℕ) :
    ampTaylorCoeff (fun ε => ∑ i ∈ s, f i ε) l = ∑ i ∈ s, ampTaylorCoeff (f i) l := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : ampTaylorCoeff (fun _ : ℂ => (0 : ℂ)) l = 0 := by
      have h1 := congrArg (fun a => jetCoeff l a l)
        ((hRing l (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2 0)
      rw [map_zero, d3b_jetCoeff_trunc_self hTrunc] at h1
      have hz := (hBasic l).2.2.2.1 0 l
      rw [map_zero] at hz
      rw [h1, hz]; simp
    simpa using h0
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 : AnalyticAt ℂ (fun ε => ∑ i ∈ t, f i ε) 0 :=
      d3b_an_finset_sum t f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_eq : (fun ε => ∑ i ∈ insert a t, f i ε) = (fun ε => f a ε + ∑ i ∈ t, f i ε) :=
      funext fun ε => Finset.sum_insert ha
    rw [hsum_eq, d3b_ampTaylorCoeff_add_lin hTrunc hRing hBasic h1 h2 l,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private theorem d3b_ampTaylorCoeff_const (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom) (hBasic : T_5_jet_coeff_basic) (c : ℂ) (l : ℕ) :
    ampTaylorCoeff (fun _ : ℂ => c) l = if l = 0 then c else 0 := by
  have h1 := congrArg (fun a => jetCoeff l a l)
    ((hRing l (fun _ => c) (fun _ => c) analyticAt_const analyticAt_const).2.2 c)
  rw [d3b_jetCoeff_trunc_self hTrunc, (hBasic l).2.2.2.1 c l] at h1
  exact h1

private theorem d3b_ampTaylorCoeff_pow_mul
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic) (m : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (l : ℕ) :
    ampTaylorCoeff (fun ε => ε ^ m * f ε) l =
      if m ≤ l then ampTaylorCoeff f (l - m) else 0 := by
  have hpow : ∀ k : ℕ, jetTrunc l (fun ε : ℂ => ε ^ k) = parameter l ^ k := by
    intro k
    induction k with
    | zero =>
      simpa using (hRing l (fun _ => 1) (fun _ => 1) analyticAt_const analyticAt_const).2.2 1
    | succ k ih =>
      have h1 := (hRing l (fun ε => ε ^ k) id (d3b_an_pow_id k 0) analyticAt_id).2.1
      have hid : jetTrunc l id = parameter l := by
        apply (hBasic l).2.2.2.2.2
        intro j hj
        rw [hTrunc l id j]
        simp only [hj, ↓reduceIte]
        by_cases hj1 : j = 1
        · subst hj1
          have h11 : 1 ≤ l := hj
          rw [← pow_one (parameter l), (hBasic l).2.2.2.2.1 1 1 h11]
          simp [ampTaylorCoeff, iteratedDeriv_one]
        · have h1j : jetCoeff l (parameter l ^ 1) j = if j = 1 then 1 else 0 := by
            by_cases hl : 1 ≤ l
            · exact (hBasic l).2.2.2.2.1 1 j hl
            · have hl0 : l = 0 := by omega
              subst hl0
              have hj0 : j = 0 := by omega
              subst hj0
              simp only [pow_one, zero_ne_one, ↓reduceIte]
              have h0p : parameter 0 = 0 := by
                have := parameter_pow_succ 0
                simpa using this
              rw [h0p]
              have hz := (hBasic 0).2.2.2.1 0 0
              rw [map_zero] at hz
              simpa using hz
          simp only [pow_one, hj1, ↓reduceIte] at h1j
          rw [h1j]
          rcases j with _ | _ | j'
          · simp [ampTaylorCoeff]
          · exact False.elim (hj1 rfl)
          · have hid_ge2 : ∀ n : ℕ, iteratedDeriv (n + 2) (id : ℂ → ℂ) = fun _ => 0 := by
              intro n; induction n with
              | zero =>
                have h1 : iteratedDeriv 1 (id : ℂ → ℂ) = fun _ => 1 := by
                  funext x; rw [iteratedDeriv_one]; exact deriv_id x
                funext x; rw [iteratedDeriv_succ, h1, deriv_const]
              | succ n ihn => funext x; rw [iteratedDeriv_succ, ihn, deriv_const]
            simp [ampTaylorCoeff, hid_ge2 j']
      have hpow_eq : (fun ε : ℂ => ε ^ (k + 1)) = (fun ε : ℂ => ε ^ k * id ε) :=
        funext fun ε => pow_succ ε k
      rw [hpow_eq, h1, ih, hid, ← pow_succ]
  have hmul := (hRing l (fun ε => ε ^ m) f (d3b_an_pow_id m 0) hf).2.1
  rw [hpow m] at hmul
  have hdecomp : jetTrunc l f =
      ∑ j ∈ Finset.range (l + 1), algebraMap ℂ _ (ampTaylorCoeff f j) * parameter l ^ j := by
    apply (hBasic l).2.2.2.2.2
    intro k hk
    rw [hTrunc l f k]
    simp only [hk, ↓reduceIte]
    have hsum : ∀ s : Finset ℕ, ∀ g : ℕ → JetAlgebra l,
        jetCoeff l (∑ j ∈ s, g j) k = ∑ j ∈ s, jetCoeff l (g j) k := by
      intro s g
      induction s using Finset.induction with
      | empty =>
        have hz := (hBasic l).2.2.2.1 0 k
        rw [map_zero] at hz; simp [hz]
      | @insert a t ha ih => rw [Finset.sum_insert ha, (hBasic l).1, ih, Finset.sum_insert ha]
    rw [hsum]
    rw [Finset.sum_eq_single k]
    · rw [← Algebra.smul_def, (hBasic l).2.1, (hBasic l).2.2.2.2.1 k k hk]; simp
    · intro j hj hjk
      rw [← Algebra.smul_def, (hBasic l).2.1,
        (hBasic l).2.2.2.2.1 j k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      simp [Ne.symm hjk]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  have h2 := congrArg (fun a => jetCoeff l a l) hmul
  rw [d3b_jetCoeff_trunc_self hTrunc, hdecomp, Finset.mul_sum] at h2
  have hsum : ∀ s : Finset ℕ, ∀ g : ℕ → JetAlgebra l,
      jetCoeff l (∑ j ∈ s, g j) l = ∑ j ∈ s, jetCoeff l (g j) l := by
    intro s g
    induction s using Finset.induction with
    | empty =>
      have hz := (hBasic l).2.2.2.1 0 l
      rw [map_zero] at hz; simp [hz]
    | @insert a t ha ih => rw [Finset.sum_insert ha, (hBasic l).1, ih, Finset.sum_insert ha]
  rw [hsum] at h2
  rw [h2]
  have hterm : ∀ j ∈ Finset.range (l + 1),
      jetCoeff l (parameter l ^ m * (algebraMap ℂ _ (ampTaylorCoeff f j) * parameter l ^ j)) l =
        if l = m + j then ampTaylorCoeff f j else 0 := by
    intro j _
    have hrw : parameter l ^ m * (algebraMap ℂ _ (ampTaylorCoeff f j) * parameter l ^ j) =
        ampTaylorCoeff f j • parameter l ^ (m + j) := by
      rw [Algebra.smul_def, pow_add]; ring
    rw [hrw, (hBasic l).2.1]
    by_cases hle : m + j ≤ l
    · rw [(hBasic l).2.2.2.2.1 (m + j) l hle]
      by_cases heq : l = m + j <;> simp [heq]
    · have hpow0 : parameter l ^ (m + j) = 0 := by
        have hadd : (l + 1) + (m + j - (l + 1)) = m + j := by omega
        rw [← hadd, pow_add, parameter_pow_succ, zero_mul]
      have hz := (hBasic l).2.2.2.1 0 l
      rw [map_zero] at hz
      have hne : l ≠ m + j := by omega
      rw [hpow0, hz]; simp [hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hml : m ≤ l
  · simp only [hml, ↓reduceIte]
    rw [Finset.sum_eq_single (l - m)]
    · have h1 : l = m + (l - m) := by omega
      simp only [← h1, ↓reduceIte]
    · intro j _ hne
      have hne2 : l ≠ m + j := by omega
      simp [hne2]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hml, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : l ≠ m + j := by omega
    simp [hne]

private theorem d3b_ampTaylorCoeff_mul_cauchy
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (l : ℕ) :
    ampTaylorCoeff (fun ε => f ε * g ε) l =
      ∑ k ∈ Finset.range (l + 1), ampTaylorCoeff f k * ampTaylorCoeff g (l - k) := by
  have h1 := (hRing l f g hf hg).2.1
  have hdecomp : ∀ h : ℂ → ℂ, jetTrunc l h =
      ∑ j ∈ Finset.range (l + 1), algebraMap ℂ _ (ampTaylorCoeff h j) * parameter l ^ j := by
    intro h
    apply (hBasic l).2.2.2.2.2
    intro k hk
    rw [hTrunc l h k]; simp only [hk, ↓reduceIte]
    have hsum : ∀ s : Finset ℕ, ∀ F : ℕ → JetAlgebra l,
        jetCoeff l (∑ j ∈ s, F j) k = ∑ j ∈ s, jetCoeff l (F j) k := by
      intro s F
      induction s using Finset.induction with
      | empty =>
        have hz := (hBasic l).2.2.2.1 0 k; rw [map_zero] at hz; simp [hz]
      | @insert a t ha ih => rw [Finset.sum_insert ha, (hBasic l).1, ih, Finset.sum_insert ha]
    rw [hsum, Finset.sum_eq_single k]
    · rw [← Algebra.smul_def, (hBasic l).2.1, (hBasic l).2.2.2.2.1 k k hk]; simp
    · intro j hj hjk
      rw [← Algebra.smul_def, (hBasic l).2.1,
        (hBasic l).2.2.2.2.1 j k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      simp [Ne.symm hjk]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  have h2 := congrArg (fun a => jetCoeff l a l) h1
  rw [d3b_jetCoeff_trunc_self hTrunc, hdecomp f, hdecomp g, Finset.sum_mul] at h2
  have hsum : ∀ s : Finset ℕ, ∀ F : ℕ → JetAlgebra l,
      jetCoeff l (∑ j ∈ s, F j) l = ∑ j ∈ s, jetCoeff l (F j) l := by
    intro s F
    induction s using Finset.induction with
    | empty =>
      have hz := (hBasic l).2.2.2.1 0 l; rw [map_zero] at hz; simp [hz]
    | @insert a t ha ih => rw [Finset.sum_insert ha, (hBasic l).1, ih, Finset.sum_insert ha]
  rw [hsum] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Finset.mul_sum, hsum]
  rw [Finset.sum_eq_single (l - k)]
  · have hadd : k + (l - k) = l := by omega
    have hrw : algebraMap ℂ (JetAlgebra l) (ampTaylorCoeff f k) * parameter l ^ k *
        (algebraMap ℂ _ (ampTaylorCoeff g (l - k)) * parameter l ^ (l - k)) =
        (ampTaylorCoeff f k * ampTaylorCoeff g (l - k)) • parameter l ^ l := by
      have hpow_mul : parameter l ^ k * parameter l ^ (l - k) = parameter l ^ l := by
        rw [← pow_add, hadd]
      rw [Algebra.smul_def, map_mul, ← hpow_mul]; ring
    rw [hrw, (hBasic l).2.1, (hBasic l).2.2.2.2.1 l l le_rfl]; simp
  · intro j _ hjne
    have hrw : algebraMap ℂ (JetAlgebra l) (ampTaylorCoeff f k) * parameter l ^ k *
        (algebraMap ℂ _ (ampTaylorCoeff g j) * parameter l ^ j) =
        (ampTaylorCoeff f k * ampTaylorCoeff g j) • parameter l ^ (k + j) := by
      rw [Algebra.smul_def, map_mul, pow_add]; ring
    rw [hrw, (hBasic l).2.1]
    by_cases hle : k + j ≤ l
    · rw [(hBasic l).2.2.2.2.1 (k + j) l hle]
      have hne : l ≠ k + j := by omega
      simp [hne]
    · have hpow0 : parameter l ^ (k + j) = 0 := by
        have hadd : (l + 1) + (k + j - (l + 1)) = k + j := by omega
        rw [← hadd, pow_add, parameter_pow_succ, zero_mul]
      have hz := (hBasic l).2.2.2.1 0 l; rw [map_zero] at hz
      rw [hpow0, hz]; simp
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- If `h : ℂ → ℂ` is analytic at `0` and `h(ε) / ε^l → c` as `ε → 0 (ε ≠ 0)`, then
`ampTaylorCoeff h k = 0` for all `k < l` and `ampTaylorCoeff h l = c`. -/
private theorem d3b_ampTaylorCoeff_div_tendsto
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom) (hBasic : T_5_jet_coeff_basic)
    (l : ℕ) :
    ∀ (h : ℂ → ℂ) (c : ℂ), AnalyticAt ℂ h 0 →
      Tendsto (fun ε : ℂ => h ε / ε ^ l) (𝓝[≠] (0 : ℂ)) (𝓝 c) →
      (∀ k < l, ampTaylorCoeff h k = 0) ∧ ampTaylorCoeff h l = c := by
  induction l with
  | zero =>
    intro h c hh ht
    refine ⟨fun k hk => by omega, ?_⟩
    rw [d3b_ampTaylorCoeff_zero]
    have ht1 : Tendsto h (𝓝[≠] (0 : ℂ)) (𝓝 c) := by simpa using ht
    have ht2 : Tendsto h (𝓝[≠] (0 : ℂ)) (𝓝 (h 0)) :=
      hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ht2 ht1
  | succ l ih =>
    intro h c hh ht
    have h0 : h 0 = 0 := by
      have hpow : Tendsto (fun ε : ℂ => ε ^ (l + 1)) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        have hc : Continuous (fun ε : ℂ => ε ^ (l + 1)) := continuous_pow (l + 1)
        simpa [zero_pow (Nat.succ_ne_zero l)] using (hc.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
      have hprod : Tendsto (fun ε : ℂ => (h ε / ε ^ (l + 1)) * ε ^ (l + 1))
          (𝓝[≠] (0 : ℂ)) (𝓝 (c * 0)) := ht.mul hpow
      rw [mul_zero] at hprod
      have hev : (fun ε : ℂ => (h ε / ε ^ (l + 1)) * ε ^ (l + 1)) =ᶠ[𝓝[≠] (0 : ℂ)] h := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hne : ε ^ (l + 1) ≠ 0 := pow_ne_zero (l + 1) hε
        exact div_mul_cancel₀ (h ε) hne
      have hth : Tendsto h (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := hprod.congr' hev
      exact tendsto_nhds_unique (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hth
    -- Factor `h(ε) = ε * g(ε)` near `0` via `T_5_9_normal_ideal_jet_calculus_v1` Clause 1 on `Fin 1`
    obtain ⟨r, hr, hAnBall⟩ : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball (0 : ℂ) r, AnalyticAt ℂ h z := by
      have hev := hh.eventually_analyticAt
      rw [Metric.eventually_nhds_iff_ball] at hev
      obtain ⟨r, hr, hball⟩ := hev
      exact ⟨r, hr, fun z hz => hball z hz⟩
    let U1 : Set (Fin 1 → ℂ) := ball 0 r
    have hU1 : IsOpen U1 := isOpen_ball
    let h1 : (Fin 1 → ℂ) → ℂ := fun w => h (w 0)
    have hh1An : AnalyticOnNhd ℂ h1 U1 := fun w hw =>
      d3b_an_comp_of (d3b_an_proj 0 w) (hAnBall (w 0) (by simpa [U1, Metric.mem_ball, Pi.norm_def] using
        (lt_of_le_of_lt (norm_le_pi_norm w 0) (by simpa [U1] using hw))))
    have hh1Id : h1 ∈ k5LocIdeal ({0} : Finset (Fin 1)) U1 1 := by
      rw [hCalc.1 1 {0} U1 hU1 1 h1 hh1An]
      intro w _ hw0 ls hls _
      have hls0 : ls = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hls0
      simp [h1, hw0 0 (by simp), h0]
    obtain ⟨W, hWopen, h0W, _, coeff, hcoeff0, hfac⟩ := hh1Id 0 (Metric.mem_ball_self hr)
    let g : ℂ → ℂ := fun ε => coeff 0 (fun _ => ε)
    have hgAn : AnalyticAt ℂ g 0 := by
      have h0A : AnalyticAt ℂ (coeff 0) 0 := hcoeff0 0 (by simp) 0 h0W
      exact d3b_an_comp_of (d3b_an_pi fun _ => analyticAt_id) h0A
    have hheq : h =ᶠ[𝓝 (0 : ℂ)] (fun ε => ε * g ε) := by
      have hpre : (fun ε : ℂ => (fun _ : Fin 1 => ε)) ⁻¹' W ∈ 𝓝 (0 : ℂ) :=
        (continuous_pi fun _ => continuous_id).continuousAt.preimage_mem_nhds
          (hWopen.mem_nhds h0W)
      filter_upwards [hpre] with ε hε
      have h1eq := hfac hε
      simpa [h1, g] using h1eq
    have ht_g : Tendsto (fun ε : ℂ => g ε / ε ^ l) (𝓝[≠] (0 : ℂ)) (𝓝 c) := by
      refine ht.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hheq, self_mem_nhdsWithin] with ε hεeq hεne
      rw [hεeq, pow_succ', mul_div_mul_left _ _ hεne]
    obtain ⟨ih_lt, ih_eq⟩ := ih g c hgAn ht_g
    have hcoeff : ∀ k : ℕ, ampTaylorCoeff h (k + 1) = ampTaylorCoeff g k := by
      intro k
      rw [d3b_ampTaylorCoeff_congr_eq hheq (k + 1)]
      have h1 := d3b_ampTaylorCoeff_pow_mul hTrunc hRing hBasic 1 hgAn (k + 1)
      simpa using h1
    refine ⟨fun k hk => ?_, ?_⟩
    · rcases k with _ | k
      · rw [d3b_ampTaylorCoeff_zero]; exact h0
      · rw [hcoeff k]; exact ih_lt k (by omega)
    · rw [hcoeff l]; exact ih_eq

/-- Exact `ε^l`-perturbation lemma (`l ≥ 1`): for analytic `F(ε, y)` and `y(ε)`,
`F(ε, y(ε) + ε^l • v) - F(ε, y(ε))` has vanishing `ampTaylorCoeff` below `l`, and its `l`-th
coefficient equals `fderiv ℂ (fun w => F (0, w)) (y 0) v`. -/
private theorem d3b_ampTaylorCoeff_perturb
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom) (hBasic : T_5_jet_coeff_basic)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ × E → ℂ} {y : ℂ → E} (v : E) {l : ℕ} (hl : 1 ≤ l)
    (hF : AnalyticAt ℂ F (0, y 0)) (hy : AnalyticAt ℂ y 0) :
    (∀ k < l, ampTaylorCoeff (fun ε => F (ε, y ε + ε ^ l • v) - F (ε, y ε)) k = 0) ∧
    ampTaylorCoeff (fun ε => F (ε, y ε + ε ^ l • v) - F (ε, y ε)) l =
      fderiv ℂ (fun w => F (0, w)) (y 0) v := by
  let h : ℂ → ℂ := fun ε => F (ε, y ε + ε ^ l • v) - F (ε, y ε)
  have hpow0 : (0 : ℂ) ^ l = 0 := zero_pow (by omega)
  have hy_pert : AnalyticAt ℂ (fun ε : ℂ => y ε + ε ^ l • v) 0 :=
    d3b_an_add hy (d3b_an_smul (d3b_an_pow_id l 0) analyticAt_const)
  have hhAn : AnalyticAt ℂ h 0 := by
    have h1 : AnalyticAt ℂ (fun ε => F (ε, y ε + ε ^ l • v)) 0 :=
      d3b_an_comp_of (analyticAt_id.prod hy_pert) (by simpa [hpow0] using hF)
    have h2 : AnalyticAt ℂ (fun ε => F (ε, y ε)) 0 :=
      d3b_an_comp_of (analyticAt_id.prod hy) hF
    exact d3b_an_sub h1 h2
  have hstrict : HasStrictFDerivAt F (fderiv ℂ F (0, y 0)) (0, y 0) :=
    hF.hasStrictFDerivAt
  have hlin_c : fderiv ℂ F (0, y 0) (0, v) = fderiv ℂ (fun w => F (0, w)) (y 0) v := by
    have hinr : HasFDerivAt (fun w : E => ((0 : ℂ), w)) (ContinuousLinearMap.inr ℂ ℂ E) (y 0) :=
      (hasFDerivAt_const (0 : ℂ) (y 0)).prodMk (hasFDerivAt_id (y 0))
    have hc := hF.differentiableAt.hasFDerivAt.comp (y 0) hinr
    change fderiv ℂ F (0, y 0) (0, v) = fderiv ℂ (F ∘ Prod.mk (0 : ℂ)) (y 0) v
    rw [hc.fderiv]; rfl
  have ht_lhs : Tendsto (fun ε : ℂ => ((ε, y ε + ε ^ l • v), (ε, y ε)))
      (𝓝 (0 : ℂ)) (𝓝 ((0, y 0), (0, y 0))) := by
    have h1 : Tendsto (fun ε : ℂ => (ε, y ε + ε ^ l • v)) (𝓝 0) (𝓝 (0, y 0)) := by
      simpa [hpow0] using (analyticAt_id.prod hy_pert).continuousAt.tendsto
    have h2 : Tendsto (fun ε : ℂ => (ε, y ε)) (𝓝 0) (𝓝 (0, y 0)) :=
      (analyticAt_id.prod hy).continuousAt.tendsto
    exact h1.prodMk_nhds h2
  have hlo := hstrict.isLittleO.comp_tendsto ht_lhs
  have ht_strict : Tendsto (fun ε : ℂ => h ε / ε ^ l) (𝓝[≠] (0 : ℂ))
      (𝓝 (fderiv ℂ (fun w => F (0, w)) (y 0) v)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    by_cases hv : v = 0
    · subst hv
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp [h, hη]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hbound := hlo.bound (div_pos (half_pos hη) hvpos)
      filter_upwards [nhdsWithin_le_nhds hbound, self_mem_nhdsWithin] with ε hε hεne
      have hpow_ne : ε ^ l ≠ 0 := pow_ne_zero l hεne
      have hpow_pos : 0 < ‖ε ^ l‖ := norm_pos_iff.mpr hpow_ne
      have hsub_diff : (ε, y ε + ε ^ l • v) - (ε, y ε) = ((0 : ℂ), ε ^ l • v) := by
        ext <;> simp
      have hnorm_diff : ‖(ε, y ε + ε ^ l • v) - (ε, y ε)‖ = ‖ε ^ l‖ * ‖v‖ := by
        rw [hsub_diff, Prod.norm_def, norm_zero, norm_smul, max_eq_right (by positivity)]
      have hmap_diff : fderiv ℂ F (0, y 0) ((ε, y ε + ε ^ l • v) - (ε, y ε)) =
          ε ^ l * fderiv ℂ (fun w => F (0, w)) (y 0) v := by
        rw [hsub_diff, ← hlin_c,
          show ((0 : ℂ), ε ^ l • v) = ε ^ l • ((0 : ℂ), v) by ext <;> simp,
          map_smul, smul_eq_mul]
      change ‖h ε - fderiv ℂ F (0, y 0) ((ε, y ε + ε ^ l • v) - (ε, y ε))‖ ≤
        (η / 2 / ‖v‖) * ‖(ε, y ε + ε ^ l • v) - (ε, y ε)‖ at hε
      rw [hmap_diff, hnorm_diff] at hε
      rw [dist_eq_norm,
        show h ε / ε ^ l - fderiv ℂ (fun w => F (0, w)) (y 0) v =
          (h ε - ε ^ l * fderiv ℂ (fun w => F (0, w)) (y 0) v) / ε ^ l by
            field_simp [hpow_ne],
        norm_div]
      calc ‖h ε - ε ^ l * fderiv ℂ (fun w => F (0, w)) (y 0) v‖ / ‖ε ^ l‖
          ≤ (η / 2 / ‖v‖ * (‖ε ^ l‖ * ‖v‖)) / ‖ε ^ l‖ :=
            div_le_div_of_nonneg_right hε (le_of_lt hpow_pos)
        _ = η / 2 := by field_simp [ne_of_gt hvpos, ne_of_gt hpow_pos]
        _ < η := half_lt_self hη
  exact d3b_ampTaylorCoeff_div_tendsto hCalc hTrunc hRing hBasic l h _ hhAn ht_strict

private theorem d3b_ideal_restrict (hId : T_5_ideal_calculus)
    {p : ℕ} {S : Finset (Fin p)} {U V : Set (Fin p → ℂ)} (hV : IsOpen V) (hVU : V ⊆ U)
    {m : ℕ} {f : (Fin p → ℂ) → ℂ} (hf : f ∈ k5LocIdeal S U m) :
    f ∈ k5LocIdeal S V m := by
  intro z hz
  obtain ⟨Wz, hWzO, hzW, _, hWzMem⟩ := hf z (hVU hz)
  have hLoc : f ∈ k5LocIdeal S Wz m := fun y hy => ⟨Wz, hWzO, hy, Subset.rfl, hWzMem⟩
  have hRest := (hId p S Wz hWzO).2.2.2.2.2.2.2.2.2.2.1 m f (Wz ∩ V)
    (hWzO.inter hV) Set.inter_subset_left hLoc
  obtain ⟨W', hW'O, hzW', hW'sub, hW'm⟩ := hRest z ⟨hzW, hz⟩
  exact ⟨W', hW'O, hzW', Subset.trans hW'sub Set.inter_subset_right, hW'm⟩

/-! ## Coordinate isometric equivalence `(Fin 4 → ℂ) ≃ₗᵢ[ℂ] Point` & `coordPartial` bridge -/

private def d3bToPoint : (Fin 4 → ℂ) →ₗ[ℂ] Point where
  toFun y idx := y (finProdFinEquiv idx)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def d3bFromPoint : Point →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun x k := x (finProdFinEquiv.symm k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def d3bPointEquiv : (Fin 4 → ℂ) ≃ₗᵢ[ℂ] Point where
  toLinearMap := d3bToPoint
  invFun := d3bFromPoint
  left_inv y := by ext k; simp [d3bToPoint, d3bFromPoint]
  right_inv x := by ext idx; simp [d3bToPoint, d3bFromPoint]
  norm_map' y := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
      intro idx; exact norm_le_pi_norm y (finProdFinEquiv idx)
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro k
      have := norm_le_pi_norm (d3bToPoint y) (finProdFinEquiv.symm k)
      simpa [d3bToPoint] using this

private theorem d3b_toPoint_single (a : Index) :
    d3bPointEquiv (Pi.single (finProdFinEquiv a) (1 : ℂ)) = Pi.single a (1 : ℂ) := by
  ext b
  simp only [d3bPointEquiv, d3bToPoint, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  by_cases h : b = a
  · subst h; simp
  · have hne : finProdFinEquiv b ≠ finProdFinEquiv a := fun he => h (finProdFinEquiv.injective he)
    simp [h, hne]

private theorem d3b_coordPartial_eq_k5PD {f : Point → ℂ} {y : Fin 4 → ℂ}
    (hf : AnalyticAt ℂ f (d3bPointEquiv y)) (a : Index) :
    coordPartial a f (d3bPointEquiv y) =
      k5PD (finProdFinEquiv a) (fun w => f (d3bPointEquiv w)) y := by
  have hshift : (fun t : ℂ => shift (d3bPointEquiv y) a t) =
      (fun t : ℂ => d3bPointEquiv y + t • Pi.single a (1 : ℂ)) := by
    funext t; ext b
    by_cases h : b = a
    · subst h; simp [shift]
    · simp [shift, h]
  have hline : HasDerivAt (fun t : ℂ => d3bPointEquiv y + t • Pi.single a (1 : ℂ))
      (Pi.single a (1 : ℂ)) 0 := by
    have h1 := (hasDerivAt_const (0 : ℂ) (d3bPointEquiv y)).add
      ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a (1 : ℂ)))
    rw [zero_add, one_smul] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hd : HasDerivAt (fun t : ℂ => f (shift (d3bPointEquiv y) a t))
      (fderiv ℂ f (d3bPointEquiv y) (Pi.single a (1 : ℂ))) 0 := by
    have hfshift : (fun t : ℂ => f (shift (d3bPointEquiv y) a t)) =
        (fun t : ℂ => f (d3bPointEquiv y + t • Pi.single a (1 : ℂ))) := by
      funext t; rw [congrFun hshift t]
    rw [hfshift]
    have h0 : d3bPointEquiv y + (0 : ℂ) • Pi.single a (1 : ℂ) = d3bPointEquiv y := by simp
    have hf0 : HasFDerivAt f (fderiv ℂ f (d3bPointEquiv y)) (d3bPointEquiv y + (0 : ℂ) • Pi.single a (1 : ℂ)) := by
      rw [h0]; exact hf.differentiableAt.hasFDerivAt
    exact hf0.comp_hasDerivAt 0 hline
  have hcomp := hf.differentiableAt.hasFDerivAt.comp y
    (d3bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := y))
  change deriv (fun t : ℂ => f (shift (d3bPointEquiv y) a t)) 0 =
    fderiv ℂ (f ∘ d3bPointEquiv) y (Pi.single (finProdFinEquiv a) (1 : ℂ))
  rw [hd.deriv, hcomp.fderiv]
  change fderiv ℂ f (d3bPointEquiv y) (Pi.single a (1 : ℂ)) =
    fderiv ℂ f (d3bPointEquiv y) (d3bPointEquiv (Pi.single (finProdFinEquiv a) (1 : ℂ)))
  rw [d3b_toPoint_single]

private theorem d3b_fderiv_point_eq_k5PD {f : Point → ℂ} {y : Fin 4 → ℂ}
    (hf : AnalyticAt ℂ f (d3bPointEquiv y)) (a : Index) :
    fderiv ℂ f (d3bPointEquiv y) (Pi.single a (1 : ℂ)) =
      k5PD (finProdFinEquiv a) (fun w => f (d3bPointEquiv w)) y := by
  have hcomp := hf.differentiableAt.hasFDerivAt.comp y
    (d3bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := y))
  change fderiv ℂ f (d3bPointEquiv y) (Pi.single a (1 : ℂ)) =
    fderiv ℂ (f ∘ d3bPointEquiv) y (Pi.single (finProdFinEquiv a) (1 : ℂ))
  rw [hcomp.fderiv]
  change fderiv ℂ f (d3bPointEquiv y) (Pi.single a (1 : ℂ)) =
    fderiv ℂ f (d3bPointEquiv y) (d3bPointEquiv (Pi.single (finProdFinEquiv a) (1 : ℂ)))
  rw [d3b_toPoint_single]

private theorem d3b_matrix_inv_reindex (A : Matrix Index Index ℂ) (hdet : A.det ≠ 0) :
    let B : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of fun i j => A (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
    B.det ≠ 0 ∧ ∀ a b : Index, (A⁻¹) a b = (B⁻¹) (finProdFinEquiv a) (finProdFinEquiv b) := by
  intro B
  have hAB : B = Matrix.reindex finProdFinEquiv finProdFinEquiv A := by
    ext i j; rfl
  have hdetB : B.det ≠ 0 := by
    rw [hAB, Matrix.det_reindex_self]; exact hdet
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
  have hinv : A⁻¹ = C := Matrix.inv_eq_right_inv hAC
  rw [hinv]
  rfl

private theorem d3b_k5Jet1_in_fin6 {U6 : Set (Fin 6 → ℂ)} (_hU6 : IsOpen U6)
    {G : (Fin 6 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G U6)
    {w : Fin 6 → ℂ} (hw : w ∈ U6) :
    let q : K5Dir := ![w 4, w 5]
    let f : K5Dir → ℂ := fun q' => G (Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k)) q')
    fderiv ℂ f q (Pi.single 0 1) = k5PD 4 G w ∧
    fderiv ℂ f q (Pi.single 1 1) = k5PD 5 G w := by
  intro q f
  let emb : K5Dir → (Fin 6 → ℂ) := fun q' => Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k)) q'
  have hemb_q : emb q = w := by
    ext k
    refine Fin.addCases (m := 4) (n := 2) (fun a => ?_) (fun b => ?_) k
    · simp [emb, Fin.append_left]
    · simp only [emb, Fin.append_right]; fin_cases b <;> rfl
  have hL : ∀ s : Fin 2, HasDerivAt (fun t : ℂ => emb (q + t • Pi.single s (1 : ℂ)))
      (Pi.single (Fin.natAdd 4 s) (1 : ℂ)) 0 := by
    intro s
    have hfun : (fun t : ℂ => emb (q + t • Pi.single s (1 : ℂ))) =
        (fun t : ℂ => w + t • Pi.single (Fin.natAdd 4 s) (1 : ℂ)) := by
      funext t; ext k
      refine Fin.addCases (m := 4) (n := 2) (fun a => ?_) (fun b => ?_) k
      · have hne : Fin.castAdd 2 a ≠ Fin.natAdd 4 s := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp only [emb, Fin.append_left, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero, add_zero]
      · simp only [emb, Fin.append_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply]
        have hq_b : q b = w (Fin.natAdd 4 b) := by fin_cases b <;> rfl
        rw [hq_b]
        by_cases h : b = s
        · subst h; simp
        · have hne : Fin.natAdd 4 b ≠ Fin.natAdd 4 s := fun he => by
            have := congrArg Fin.val he; simp at this; exact h (Fin.ext this)
          simp [h, hne]
    rw [hfun]
    have h1 := (hasDerivAt_const (0 : ℂ) w).add
      ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single (Fin.natAdd 4 s) (1 : ℂ)))
    rw [zero_add, one_smul] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hf_an : AnalyticAt ℂ f q := by
    have hGw : AnalyticAt ℂ G (emb q) := by rw [hemb_q]; exact hG w hw
    have h_emb : AnalyticAt ℂ emb q := d3b_an_pi (u := q) fun k => Fin.addCases (m := 4) (n := 2)
      (fun a => by
        have h : (fun q' : K5Dir => emb q' (Fin.castAdd 2 a)) = fun _ => w (Fin.castAdd 2 a) :=
          funext fun q' => Fin.append_left _ q' a
        rw [h]; exact analyticAt_const)
      (fun b => by
        have h : (fun q' : K5Dir => emb q' (Fin.natAdd 4 b)) = fun q' => q' b :=
          funext fun q' => Fin.append_right _ q' b
        rw [h]; exact d3b_an_proj b q) k
    exact d3b_an_comp_of h_emb hGw
  constructor
  · have h0q : q + (0 : ℂ) • Pi.single 0 (1 : ℂ) = q := by simp
    have hd1 : HasDerivAt (fun t : ℂ => f (q + t • Pi.single 0 (1 : ℂ)))
        (fderiv ℂ f q (Pi.single 0 (1 : ℂ))) 0 := by
      have hl0 : HasDerivAt (fun t : ℂ => q + t • Pi.single 0 (1 : ℂ)) (Pi.single 0 (1 : ℂ)) 0 := by
        have h1 := (hasDerivAt_const (0 : ℂ) q).add ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single 0 (1 : ℂ)))
        rw [zero_add, one_smul] at h1; exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have hf0 : HasFDerivAt f (fderiv ℂ f q) (q + (0 : ℂ) • Pi.single 0 (1 : ℂ)) := by
        rw [h0q]; exact hf_an.differentiableAt.hasFDerivAt
      exact hf0.comp_hasDerivAt 0 hl0
    have hGemb : HasFDerivAt G (fderiv ℂ G w) (emb (q + (0 : ℂ) • Pi.single 0 (1 : ℂ))) := by
      rw [h0q, hemb_q]; exact (hG w hw).differentiableAt.hasFDerivAt
    have hd2 := hGemb.comp_hasDerivAt 0 (hL 0)
    have heq := hd1.unique (hd2.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
    simpa [k5PD] using heq
  · have h0q : q + (0 : ℂ) • Pi.single 1 (1 : ℂ) = q := by simp
    have hd1 : HasDerivAt (fun t : ℂ => f (q + t • Pi.single 1 (1 : ℂ)))
        (fderiv ℂ f q (Pi.single 1 (1 : ℂ))) 0 := by
      have hl1 : HasDerivAt (fun t : ℂ => q + t • Pi.single 1 (1 : ℂ)) (Pi.single 1 (1 : ℂ)) 0 := by
        have h1 := (hasDerivAt_const (0 : ℂ) q).add ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single 1 (1 : ℂ)))
        rw [zero_add, one_smul] at h1; exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have hf0 : HasFDerivAt f (fderiv ℂ f q) (q + (0 : ℂ) • Pi.single 1 (1 : ℂ)) := by
        rw [h0q]; exact hf_an.differentiableAt.hasFDerivAt
      exact hf0.comp_hasDerivAt 0 hl1
    have hGemb : HasFDerivAt G (fderiv ℂ G w) (emb (q + (0 : ℂ) • Pi.single 1 (1 : ℂ))) := by
      rw [h0q, hemb_q]; exact (hG w hw).differentiableAt.hasFDerivAt
    have hd2 := hGemb.comp_hasDerivAt 0 (hL 1)
    have heq := hd1.unique (hd2.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
    simpa [k5PD] using heq

private theorem d3b_an_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {u : E} {A : E → Matrix ι ι ℂ}
    (hA : ∀ a b, AnalyticAt ℂ (fun v => A v a b) u) :
    AnalyticAt ℂ (fun v => (A v).det) u := by
  have hrew : (fun v => (A v).det) =
      (fun v => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i : ι, A v (σ i) i) := by
    funext v; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hrew]
  refine d3b_an_finset_sum Finset.univ _ fun σ _ => d3b_an_mul analyticAt_const ?_
  have hprod : ∀ (s : Finset ι), AnalyticAt ℂ (fun v => ∏ i ∈ s, A v (σ i) i) u := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simpa using (analyticAt_const (v := (1 : ℂ)))
    | @insert a t ha ih =>
      refine (d3b_an_mul (hA (σ a) a) ih).congr (Eventually.of_forall fun v => ?_)
      simp [Finset.prod_insert ha]
  exact hprod Finset.univ

private theorem d3b_an_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
    refine d3b_an_matrix_det fun i j => ?_
    by_cases h : i = b
    · subst h; simp only [Matrix.updateRow_self]; exact analyticAt_const
    · simp only [Matrix.updateRow_ne h]; exact hA i j
  exact (d3b_an_mul (d3b_an_inv (d3b_an_matrix_det hA) hdet) hadj).congr
    (Eventually.of_forall fun v => (hrew v).symm)

private theorem d3b_hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x v : E} (hf : AnalyticAt ℂ f x) :
    HasDerivAt (fun t : ℂ => f (x + t • v)) (fderiv ℂ f x v) 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
    have h1 := (hasDerivAt_const (0 : ℂ) x).add ((hasDerivAt_id (0 : ℂ)).smul_const v)
    rw [zero_add, one_smul] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have h0 : x + (0 : ℂ) • v = x := by simp
  have hf0 : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by
    rw [h0]; exact hf.differentiableAt.hasFDerivAt
  exact hf0.comp_hasDerivAt 0 hl

private theorem d3b_anOn_iteratedDeriv_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {r : ℝ} (hU : IsOpen U) (_hr : 0 < r) {f : ℂ × E → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 r ×ˢ U)) (l : ℕ) :
    AnalyticOnNhd ℂ (fun q : ℂ × E => iteratedDeriv l (fun ε => f (ε, q.2)) q.1) (ball 0 r ×ˢ U) := by
  induction l with
  | zero =>
    simpa [iteratedDeriv_zero] using hf
  | succ l ih =>
    intro q hq
    have hfd0 : AnalyticAt ℂ (fun p : ℂ × E =>
        ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : E))
          (fderiv ℂ (fun u => iteratedDeriv l (fun ε => f (ε, u.2)) u.1) p)) q :=
      ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : E))).analyticAt _).comp (ih q hq).fderiv
    have hfd : AnalyticAt ℂ (fun p : ℂ × E =>
        fderiv ℂ (fun u => iteratedDeriv l (fun ε => f (ε, u.2)) u.1) p (1, 0)) q :=
      hfd0.congr (Eventually.of_forall fun _ => rfl)
    refine hfd.congr (Filter.Eventually.mono ((isOpen_ball.prod hU).mem_nhds hq) fun p hp => ?_)
    have hcomp := (ih p hp).differentiableAt.hasFDerivAt.comp_hasDerivAt p.1
      (hasFDerivAt_prodMk_left p.1 p.2).hasDerivAt
    dsimp only
    rw [iteratedDeriv_succ]
    exact hcomp.deriv.symm

private theorem d3b_anOn_ampTaylorCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {r : ℝ} (hU : IsOpen U) (hr : 0 < r) {f : ℂ × E → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 r ×ˢ U)) (l : ℕ) :
    AnalyticOnNhd ℂ (fun x : E => ampTaylorCoeff (fun ε => f (ε, x)) l) U := by
  intro x hx
  have h1 := d3b_an_slice_snd (d3b_anOn_iteratedDeriv_fst hU hr hf l (0, x) ⟨Metric.mem_ball_self hr, hx⟩)
  exact (d3b_an_mul (analyticAt_const (v := (l.factorial : ℂ)⁻¹)) h1).congr (Eventually.of_forall fun y => by
    simp [ampTaylorCoeff, smul_eq_mul])

private theorem d3b_residue_jetTrunc (M : ℕ) (f : ℂ → ℂ) : residue M (jetTrunc M f) = f 0 := by
  unfold jetTrunc jetTruncPoly
  rw [residue_mk, Polynomial.eval_finsetSum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range M,
      (Polynomial.C (ampTaylorCoeff f (k + 1)) * Polynomial.X ^ (k + 1)).eval 0 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (Nat.succ_ne_zero k), mul_zero]
  rw [hrest, zero_add]
  simp [ampTaylorCoeff]

private theorem d3b_append_4 (a : Fin 4 → ℂ) (b : K5Dir) : Fin.append a b 4 = b 0 :=
  Fin.append_right a b (0 : Fin 2)

private theorem d3b_append_5 (a : Fin 4 → ℂ) (b : K5Dir) : Fin.append a b 5 = b 1 :=
  Fin.append_right a b (1 : Fin 2)

private theorem d3b_p9_3 (a b c d e : ℂ) : (![a, b, c, d, e] : P9Pt) 3 = d := rfl

private theorem d3b_p9_4 (a b c d e : ℂ) : (![a, b, c, d, e] : P9Pt) 4 = e := rfl

private theorem d3b_fromPoint_toPoint_symm (x : MPt) (idx : Index) :
    d3bPointEquiv.symm x (finProdFinEquiv idx) = x idx := by
  change d3bFromPoint x (finProdFinEquiv idx) = x idx
  simp [d3bFromPoint]

private theorem d3b_fromPoint_apply (x : MPt) (k : Fin 4) :
    d3bPointEquiv.symm x k = x (finProdFinEquiv.symm k) := rfl
/-- Monotonicity helper for `D3bJetEq`. -/
private theorem d3b_curv_jet_mono (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    {U : Set (Fin 4 → ℂ)} (hU : IsOpen U) {M K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    {F₁ F₂ : ℂ × (Fin 4 → ℂ) → ℂ} (hF : D3bJetEq Finset.univ U M K₂ F₁ F₂) :
    D3bJetEq Finset.univ U M K₁ F₁ F₂ :=
  fun l hl => hCalc.2.2.2.2.1 4 Finset.univ U hU _ (Nat.add_le_add_right hK 1) (hF l hl)

/-- Finite sum helper for `D3bJetEq`. -/
private theorem d3b_curv_jet_sum (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus) {U : Set (Fin 4 → ℂ)} {rε : ℝ} (hU : IsOpen U) (hrε : 0 < rε)
    {M K : ℕ} {ι : Type*} (s : Finset ι)
    (F₁ F₂ : ι → ℂ × (Fin 4 → ℂ) → ℂ)
    (hF1 : ∀ t ∈ s, AnalyticOnNhd ℂ (F₁ t) (ball 0 rε ×ˢ U))
    (hF2 : ∀ t ∈ s, AnalyticOnNhd ℂ (F₂ t) (ball 0 rε ×ˢ U))
    (hJ : ∀ t ∈ s, D3bJetEq Finset.univ U M K (F₁ t) (F₂ t)) :
    D3bJetEq Finset.univ U M K (fun u => ∑ t ∈ s, F₁ t u) (fun u => ∑ t ∈ s, F₂ t u) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro l _
    refine (hId 4 Finset.univ U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero hU _) fun y _ => ?_
    simp [ampTaylorCoeff]
  | @insert x s' hx ih =>
    have h1x : AnalyticOnNhd ℂ (F₁ x) (ball 0 rε ×ˢ U) := hF1 x (Finset.mem_insert_self x s')
    have h2x : AnalyticOnNhd ℂ (F₂ x) (ball 0 rε ×ˢ U) := hF2 x (Finset.mem_insert_self x s')
    have h1s : AnalyticOnNhd ℂ (fun u => ∑ t ∈ s', F₁ t u) (ball 0 rε ×ˢ U) :=
      fun u hu => d3b_an_finset_sum s' _ fun t ht => hF1 t (Finset.mem_insert_of_mem ht) u hu
    have h2s : AnalyticOnNhd ℂ (fun u => ∑ t ∈ s', F₂ t u) (ball 0 rε ×ˢ U) :=
      fun u hu => d3b_an_finset_sum s' _ fun t ht => hF2 t (Finset.mem_insert_of_mem ht) u hu
    have ih' := ih (fun t ht => hF1 t (Finset.mem_insert_of_mem ht))
      (fun t ht => hF2 t (Finset.mem_insert_of_mem ht)) (fun t ht => hJ t (Finset.mem_insert_of_mem ht))
    have hadd := ((hEng.1 4 Finset.univ U rε M K hU hrε).1 _ _ _ _ h1x h2x h1s h2s
      (hJ x (Finset.mem_insert_self x s')) ih').1
    intro l hl
    refine (hId 4 Finset.univ U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (hadd l hl) fun y _ => ?_
    congr 1; funext ε; simp [Finset.sum_insert hx]

/-- `coordPartial` preserves analyticity and drops `D3bJetEq` order by 1. -/
private theorem d3b_curv_coordPartial (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus) {U : Set (Fin 4 → ℂ)} {rε : ℝ} (hU : IsOpen U) (hrε : 0 < rε)
    {M K : ℕ} (hK : 1 ≤ K) (F₁ F₂ : ℂ → Point → ℂ)
    (hF1 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => F₁ u.1 (d3bPointEquiv u.2)) (ball 0 rε ×ˢ U))
    (hF2 : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => F₂ u.1 (d3bPointEquiv u.2)) (ball 0 rε ×ˢ U))
    (hFJ : D3bJetEq Finset.univ U M K
      (fun u => F₁ u.1 (d3bPointEquiv u.2)) (fun u => F₂ u.1 (d3bPointEquiv u.2)))
    (a : Index) :
    AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => coordPartial a (F₁ u.1) (d3bPointEquiv u.2)) (ball 0 rε ×ˢ U) ∧
    AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => coordPartial a (F₂ u.1) (d3bPointEquiv u.2)) (ball 0 rε ×ˢ U) ∧
    D3bJetEq Finset.univ U M (K - 1)
      (fun u => coordPartial a (F₁ u.1) (d3bPointEquiv u.2))
      (fun u => coordPartial a (F₂ u.1) (d3bPointEquiv u.2)) := by
  have hpd1 := d3b_an_k5PD_joint hU hrε hF1 (finProdFinEquiv a)
  have hpd2 := d3b_an_k5PD_joint hU hrε hF2 (finProdFinEquiv a)
  have hpdJ := (hEng.2.1 4 Finset.univ U rε M K _ _ hU hrε hF1 hF2 hFJ).2 hK (finProdFinEquiv a)
  have heq1 : ∀ u ∈ ball (0 : ℂ) rε ×ˢ U,
      coordPartial a (F₁ u.1) (d3bPointEquiv u.2) =
        k5PD (finProdFinEquiv a) (fun w => F₁ u.1 (d3bPointEquiv w)) u.2 := by
    intro u hu
    have hA : AnalyticAt ℂ (F₁ u.1) (d3bPointEquiv u.2) :=
      (d3b_an_comp_of (d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (d3bPointEquiv u.2))
        (by simpa using d3b_an_slice_snd (hF1 u hu))).congr (Eventually.of_forall fun x => by simp)
    exact d3b_coordPartial_eq_k5PD hA a
  have heq2 : ∀ u ∈ ball (0 : ℂ) rε ×ˢ U,
      coordPartial a (F₂ u.1) (d3bPointEquiv u.2) =
        k5PD (finProdFinEquiv a) (fun w => F₂ u.1 (d3bPointEquiv w)) u.2 := by
    intro u hu
    have hA : AnalyticAt ℂ (F₂ u.1) (d3bPointEquiv u.2) :=
      (d3b_an_comp_of (d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (d3bPointEquiv u.2))
        (by simpa using d3b_an_slice_snd (hF2 u hu))).congr (Eventually.of_forall fun x => by simp)
    exact d3b_coordPartial_eq_k5PD hA a
  refine ⟨fun u hu => (hpd1 u hu).congr (Filter.Eventually.mono ((isOpen_ball.prod hU).mem_nhds hu) fun q hq => (heq1 q hq).symm),
    fun u hu => (hpd2 u hu).congr (Filter.Eventually.mono ((isOpen_ball.prod hU).mem_nhds hu) fun q hq => (heq2 q hq).symm),
    fun l hl => (hId 4 Finset.univ U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (hpdJ l hl) fun y hy => ?_⟩
  exact d3b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε))
    fun ε hε => by dsimp only; rw [heq1 (ε, y) ⟨hε, hy⟩, heq2 (ε, y) ⟨hε, hy⟩]) l

/-- Step 1 of curvature prefix: metric inverse at order `D` and Christoffel connection at order `D - 1`. -/
private theorem d3b_curv_inv_and_conn
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {rε rPt : ℝ} (hrε : 0 < rε) (_hrPt : 0 < rPt) {M D : ℕ} (hD : 1 ≤ D)
    (g₁ g₂ : ℂ → MetricField)
    (hg1 : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => g₁ u.1 (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt))
    (hg2 : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => g₂ u.1 (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt))
    (hdet1 : ∀ u ∈ ball (0 : ℂ) rε ×ˢ ball (0 : Fin 4 → ℂ) rPt, (g₁ u.1 (d3bPointEquiv u.2)).det ≠ 0)
    (hdet2 : ∀ u ∈ ball (0 : ℂ) rε ×ˢ ball (0 : Fin 4 → ℂ) rPt, (g₂ u.1 (d3bPointEquiv u.2)).det ≠ 0)
    (hg0 : ∀ y ∈ ball (0 : Fin 4 → ℂ) rPt, g₁ 0 (d3bPointEquiv y) = g₂ 0 (d3bPointEquiv y))
    (hJet : ∀ a b : Index, D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M D
      (fun u => g₁ u.1 (d3bPointEquiv u.2) a b) (fun u => g₂ u.1 (d3bPointEquiv u.2) a b)) :
    (∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1) (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1) (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt) ∧
      D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M D
        (fun u => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1) (d3bPointEquiv u.2) a b)
        (fun u => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1) (d3bPointEquiv u.2) a b)) ∧
    (∀ b c m : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d3bPointEquiv u.2) b c m) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d3bPointEquiv u.2) b c m) (ball 0 rε ×ˢ ball 0 rPt) ∧
      D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M (D - 1)
        (fun u => connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d3bPointEquiv u.2) b c m)
        (fun u => connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d3bPointEquiv u.2) b c m)) := by
  let U : Set (Fin 4 → ℂ) := ball 0 rPt
  have hU : IsOpen U := isOpen_ball
  let inv1 : Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a b u =>
    ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1) (d3bPointEquiv u.2) a b
  let inv2 : Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a b u =>
    ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1) (d3bPointEquiv u.2) a b
  have hInv : ∀ a b : Index, AnalyticOnNhd ℂ (inv1 a b) (ball 0 rε ×ˢ U) ∧
      AnalyticOnNhd ℂ (inv2 a b) (ball 0 rε ×ˢ U) ∧ D3bJetEq Finset.univ U M D (inv1 a b) (inv2 a b) := by
    let B₁ : ℂ × (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun u =>
      Matrix.of fun i j => g₁ u.1 (d3bPointEquiv u.2) (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
    let B₂ : ℂ × (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun u =>
      Matrix.of fun i j => g₂ u.1 (d3bPointEquiv u.2) (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
    have hBinv := (hEng.1 4 Finset.univ U rε M D hU hrε).2.2 4 B₁ B₂
      (fun i j => hg1 _ _) (fun i j => hg2 _ _)
      (fun y hy => ⟨(d3b_matrix_inv_reindex _ (hdet1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)).1,
        by ext i j; simp [B₁, B₂, hg0 y hy]⟩)
      (fun i j => hJet _ _)
    intro a b
    refine ⟨fun u hu => d3b_an_matrix_inv (fun p q => hg1 p q u hu) (hdet1 u hu) a b,
      fun u hu => d3b_an_matrix_inv (fun p q => hg2 p q u hu) (hdet2 u hu) a b,
      fun l hl => (hId 4 Finset.univ U hU).2.2.2.2.2.2.2.2.2.1 _ _ _
        (hBinv (finProdFinEquiv a) (finProdFinEquiv b) l hl) fun y hy => ?_⟩
    exact d3b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε))
      fun ε hε => by
        change (B₁ (ε, y))⁻¹ (finProdFinEquiv a) (finProdFinEquiv b) - (B₂ (ε, y))⁻¹ (finProdFinEquiv a) (finProdFinEquiv b) =
          (g₁ ε (d3bPointEquiv y))⁻¹ a b - (g₂ ε (d3bPointEquiv y))⁻¹ a b
        rw [(d3b_matrix_inv_reindex (g₁ ε (d3bPointEquiv y)) (hdet1 (ε, y) ⟨hε, hy⟩)).2 a b,
          (d3b_matrix_inv_reindex (g₂ ε (d3bPointEquiv y)) (hdet2 (ε, y) ⟨hε, hy⟩)).2 a b]) l
  let lc1 : Index → Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun b c n u =>
    CoordinateCurvature.lowerConnection (metricFirst (g₁ u.1) (d3bPointEquiv u.2)) b c n
  let lc2 : Index → Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun b c n u =>
    CoordinateCurvature.lowerConnection (metricFirst (g₂ u.1) (d3bPointEquiv u.2)) b c n
  have hlow : ∀ b c n : Index, AnalyticOnNhd ℂ (lc1 b c n) (ball 0 rε ×ˢ U) ∧
      AnalyticOnNhd ℂ (lc2 b c n) (ball 0 rε ×ˢ U) ∧ D3bJetEq Finset.univ U M (D - 1) (lc1 b c n) (lc2 b c n) := by
    intro b c n
    have h1 := d3b_curv_coordPartial hEng hId hU hrε hD (fun ε x => g₁ ε x c n) (fun ε x => g₂ ε x c n) (hg1 c n) (hg2 c n) (hJet c n) b
    have h2 := d3b_curv_coordPartial hEng hId hU hrε hD (fun ε x => g₁ ε x b n) (fun ε x => g₂ ε x b n) (hg1 b n) (hg2 b n) (hJet b n) c
    have h3 := d3b_curv_coordPartial hEng hId hU hrε hD (fun ε x => g₁ ε x b c) (fun ε x => g₂ ε x b c) (hg1 b c) (hg2 b c) (hJet b c) n
    have hadd := ((hEng.1 4 Finset.univ U rε M (D - 1) hU hrε).1 _ _ _ _ h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2 h2.2.2).1
    have hsub := ((hEng.1 4 Finset.univ U rε M (D - 1) hU hrε).1 _ _ _ _
      (fun u hu => d3b_an_add (h1.1 u hu) (h2.1 u hu)) (fun u hu => d3b_an_add (h1.2.1 u hu) (h2.2.1 u hu))
      h3.1 h3.2.1 hadd h3.2.2).2.1
    have hmul := ((hEng.1 4 Finset.univ U rε M (D - 1) hU hrε).1
      (fun _ => (2 : ℂ)⁻¹) (fun _ => (2 : ℂ)⁻¹) _ _
      analyticOnNhd_const analyticOnNhd_const
      (fun u hu => d3b_an_sub (d3b_an_add (h1.1 u hu) (h2.1 u hu)) (h3.1 u hu))
      (fun u hu => d3b_an_sub (d3b_an_add (h1.2.1 u hu) (h2.2.1 u hu)) (h3.2.1 u hu))
      (fun l _ => by simpa [ampTaylorCoeff] using d3b_ideal_zero hU (D - 1 + 1)) hsub).2.2
    refine ⟨fun u hu => d3b_an_div (d3b_an_sub (d3b_an_add (h1.1 u hu) (h2.1 u hu)) (h3.1 u hu)) analyticAt_const (by norm_num),
      fun u hu => d3b_an_div (d3b_an_sub (d3b_an_add (h1.2.1 u hu) (h2.2.1 u hu)) (h3.2.1 u hu)) analyticAt_const (by norm_num),
      fun l hl => (hId 4 Finset.univ U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (hmul l hl) fun y _ => ?_⟩
    congr 1; funext ε; simp only [lc1, lc2, CoordinateCurvature.lowerConnection, metricFirst]; ring
  refine ⟨hInv, fun b c m => ?_⟩
  have hprod : ∀ n : Index, D3bJetEq Finset.univ U M (D - 1)
      (fun u => inv1 m n u * lc1 b c n u) (fun u => inv2 m n u * lc2 b c n u) := fun n =>
    ((hEng.1 4 Finset.univ U rε M (D - 1) hU hrε).1 (inv1 m n) (inv2 m n) (lc1 b c n) (lc2 b c n)
      (hInv m n).1 (hInv m n).2.1 (hlow b c n).1 (hlow b c n).2.1
      (d3b_curv_jet_mono hCalc hU (Nat.sub_le D 1) (hInv m n).2.2) (hlow b c n).2.2).2.2
  have hsum := d3b_curv_jet_sum hEng hId hU hrε Finset.univ
    (fun n u => inv1 m n u * lc1 b c n u) (fun n u => inv2 m n u * lc2 b c n u)
    (fun n _ u hu => d3b_an_mul ((hInv m n).1 u hu) ((hlow b c n).1 u hu))
    (fun n _ u hu => d3b_an_mul ((hInv m n).2.1 u hu) ((hlow b c n).2.1 u hu))
    (fun n _ => hprod n)
  exact ⟨fun u hu => d3b_an_finset_sum Finset.univ _ fun n _ => d3b_an_mul ((hInv m n).1 u hu) ((hlow b c n).1 u hu),
    fun u hu => d3b_an_finset_sum Finset.univ _ fun n _ => d3b_an_mul ((hInv m n).2.1 u hu) ((hlow b c n).2.1 u hu),
    hsum⟩

/-- Step 2a of curvature prefix: `raisedCurvature` and `curvature` (explicit bindings to avoid `whnf` blowup). -/
private theorem d3b_curv_raised_and_curv
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {rε rPt : ℝ} (hrε : 0 < rε) (_hrPt : 0 < rPt) {M D : ℕ} (hD : 2 ≤ D)
    (g₁ g₂ : ℂ → MetricField)
    (hg1 : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => g₁ u.1 (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt))
    (hg2 : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => g₂ u.1 (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt))
    (hJet : ∀ a b : Index, D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M D
      (fun u => g₁ u.1 (d3bPointEquiv u.2) a b) (fun u => g₂ u.1 (d3bPointEquiv u.2) a b))
    (hConn : ∀ b c m : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d3bPointEquiv u.2) b c m) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d3bPointEquiv u.2) b c m) (ball 0 rε ×ˢ ball 0 rPt) ∧
      D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M (D - 1)
        (fun u => connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d3bPointEquiv u.2) b c m)
        (fun u => connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d3bPointEquiv u.2) b c m)) :
    ∀ a b c d : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => curvature (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d3bPointEquiv u.2) a b c d) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => curvature (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d3bPointEquiv u.2) a b c d) (ball 0 rε ×ˢ ball 0 rPt) ∧
      D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M (D - 2)
        (fun u => curvature (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d3bPointEquiv u.2) a b c d)
        (fun u => curvature (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d3bPointEquiv u.2) a b c d) := by
  let U : Set (Fin 4 → ℂ) := ball 0 rPt
  have hU : IsOpen U := isOpen_ball
  let Γ1 : Index → Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun b c m u =>
    connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d3bPointEquiv u.2) b c m
  let Γ2 : Index → Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun b c m u =>
    connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d3bPointEquiv u.2) b c m
  let R1 : Index → Index → Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a b c m u =>
    raisedCurvature (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d3bPointEquiv u.2) a b c m
  let R2 : Index → Index → Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a b c m u =>
    raisedCurvature (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d3bPointEquiv u.2) a b c m
  have hRaised : ∀ a b c m : Index,
      AnalyticOnNhd ℂ (R1 a b c m) (ball 0 rε ×ˢ U) ∧
      AnalyticOnNhd ℂ (R2 a b c m) (ball 0 rε ×ˢ U) ∧
      D3bJetEq Finset.univ U M (D - 2) (R1 a b c m) (R2 a b c m) := by
    intro a b c m
    have hd1 := d3b_curv_coordPartial hEng hId hU hrε (by omega : 1 ≤ D - 1)
      (fun ε x => connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) x b c m)
      (fun ε x => connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) x b c m)
      (hConn b c m).1 (hConn b c m).2.1 (hConn b c m).2.2 a
    have hd2 := d3b_curv_coordPartial hEng hId hU hrε (by omega : 1 ≤ D - 1)
      (fun ε x => connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) x a c m)
      (fun ε x => connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) x a c m)
      (hConn a c m).1 (hConn a c m).2.1 (hConn a c m).2.2 b
    let D1a : ℂ × (Fin 4 → ℂ) → ℂ := fun u => coordPartial a (fun x => connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) x b c m) (d3bPointEquiv u.2)
    let D2a : ℂ × (Fin 4 → ℂ) → ℂ := fun u => coordPartial a (fun x => connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) x b c m) (d3bPointEquiv u.2)
    let D1b : ℂ × (Fin 4 → ℂ) → ℂ := fun u => coordPartial b (fun x => connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) x a c m) (d3bPointEquiv u.2)
    let D2b : ℂ × (Fin 4 → ℂ) → ℂ := fun u => coordPartial b (fun x => connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) x a c m) (d3bPointEquiv u.2)
    have hsub1 := ((hEng.1 4 Finset.univ U rε M (D - 2) hU hrε).1 D1a D2a D1b D2b
      hd1.1 hd1.2.1 hd2.1 hd2.2.1
      (by simpa only [Nat.sub_sub] using hd1.2.2) (by simpa only [Nat.sub_sub] using hd2.2.2)).2.1
    let Q1 : Index → ℂ × (Fin 4 → ℂ) → ℂ := fun n u => Γ1 a n m u * Γ1 b c n u - Γ1 b n m u * Γ1 a c n u
    let Q2 : Index → ℂ × (Fin 4 → ℂ) → ℂ := fun n u => Γ2 a n m u * Γ2 b c n u - Γ2 b n m u * Γ2 a c n u
    have hQan1 : ∀ n : Index, AnalyticOnNhd ℂ (Q1 n) (ball 0 rε ×ˢ U) := fun n u hu =>
      d3b_an_sub (d3b_an_mul ((hConn a n m).1 u hu) ((hConn b c n).1 u hu))
        (d3b_an_mul ((hConn b n m).1 u hu) ((hConn a c n).1 u hu))
    have hQan2 : ∀ n : Index, AnalyticOnNhd ℂ (Q2 n) (ball 0 rε ×ˢ U) := fun n u hu =>
      d3b_an_sub (d3b_an_mul ((hConn a n m).2.1 u hu) ((hConn b c n).2.1 u hu))
        (d3b_an_mul ((hConn b n m).2.1 u hu) ((hConn a c n).2.1 u hu))
    have hQjet : ∀ n : Index, D3bJetEq Finset.univ U M (D - 2) (Q1 n) (Q2 n) := fun n => by
      have hm1 := ((hEng.1 4 Finset.univ U rε M (D - 2) hU hrε).1 (Γ1 a n m) (Γ2 a n m) (Γ1 b c n) (Γ2 b c n)
        (hConn a n m).1 (hConn a n m).2.1 (hConn b c n).1 (hConn b c n).2.1
        (d3b_curv_jet_mono hCalc hU (by omega) (hConn a n m).2.2) (d3b_curv_jet_mono hCalc hU (by omega) (hConn b c n).2.2)).2.2
      have hm2 := ((hEng.1 4 Finset.univ U rε M (D - 2) hU hrε).1 (Γ1 b n m) (Γ2 b n m) (Γ1 a c n) (Γ2 a c n)
        (hConn b n m).1 (hConn b n m).2.1 (hConn a c n).1 (hConn a c n).2.1
        (d3b_curv_jet_mono hCalc hU (by omega) (hConn b n m).2.2) (d3b_curv_jet_mono hCalc hU (by omega) (hConn a c n).2.2)).2.2
      exact ((hEng.1 4 Finset.univ U rε M (D - 2) hU hrε).1
        (fun u => Γ1 a n m u * Γ1 b c n u) (fun u => Γ2 a n m u * Γ2 b c n u)
        (fun u => Γ1 b n m u * Γ1 a c n u) (fun u => Γ2 b n m u * Γ2 a c n u)
        (fun u hu => d3b_an_mul ((hConn a n m).1 u hu) ((hConn b c n).1 u hu))
        (fun u hu => d3b_an_mul ((hConn a n m).2.1 u hu) ((hConn b c n).2.1 u hu))
        (fun u hu => d3b_an_mul ((hConn b n m).1 u hu) ((hConn a c n).1 u hu))
        (fun u hu => d3b_an_mul ((hConn b n m).2.1 u hu) ((hConn a c n).2.1 u hu)) hm1 hm2).2.1
    have hquad := d3b_curv_jet_sum hEng hId hU hrε Finset.univ Q1 Q2 (fun n _ => hQan1 n) (fun n _ => hQan2 n) (fun n _ => hQjet n)
    have hqAn1 : AnalyticOnNhd ℂ (fun u => ∑ n : Index, Q1 n u) (ball 0 rε ×ˢ U) :=
      fun u hu => d3b_an_finset_sum Finset.univ _ fun n _ => hQan1 n u hu
    have hqAn2 : AnalyticOnNhd ℂ (fun u => ∑ n : Index, Q2 n u) (ball 0 rε ×ˢ U) :=
      fun u hu => d3b_an_finset_sum Finset.univ _ fun n _ => hQan2 n u hu
    have hadd := ((hEng.1 4 Finset.univ U rε M (D - 2) hU hrε).1
      (fun u => D1a u - D1b u) (fun u => D2a u - D2b u)
      (fun u => ∑ n : Index, Q1 n u) (fun u => ∑ n : Index, Q2 n u)
      (fun u hu => d3b_an_sub (hd1.1 u hu) (hd2.1 u hu))
      (fun u hu => d3b_an_sub (hd1.2.1 u hu) (hd2.2.1 u hu))
      hqAn1 hqAn2 hsub1 hquad).1
    refine ⟨fun u hu => d3b_an_add (d3b_an_sub (hd1.1 u hu) (hd2.1 u hu)) (hqAn1 u hu),
      fun u hu => d3b_an_add (d3b_an_sub (hd1.2.1 u hu) (hd2.2.1 u hu)) (hqAn2 u hu),
      fun l hl => (hId 4 Finset.univ U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (hadd l hl) fun y _ => ?_⟩
    rfl
  intro a b c d
  let P1 : Index → ℂ × (Fin 4 → ℂ) → ℂ := fun m u => g₁ u.1 (d3bPointEquiv u.2) d m * R1 a b c m u
  let P2 : Index → ℂ × (Fin 4 → ℂ) → ℂ := fun m u => g₂ u.1 (d3bPointEquiv u.2) d m * R2 a b c m u
  have hPan1 : ∀ m : Index, AnalyticOnNhd ℂ (P1 m) (ball 0 rε ×ˢ U) := fun m u hu =>
    d3b_an_mul (hg1 d m u hu) ((hRaised a b c m).1 u hu)
  have hPan2 : ∀ m : Index, AnalyticOnNhd ℂ (P2 m) (ball 0 rε ×ˢ U) := fun m u hu =>
    d3b_an_mul (hg2 d m u hu) ((hRaised a b c m).2.1 u hu)
  have hPjet : ∀ m : Index, D3bJetEq Finset.univ U M (D - 2) (P1 m) (P2 m) := fun m =>
    ((hEng.1 4 Finset.univ U rε M (D - 2) hU hrε).1
      (fun u => g₁ u.1 (d3bPointEquiv u.2) d m) (fun u => g₂ u.1 (d3bPointEquiv u.2) d m)
      (R1 a b c m) (R2 a b c m)
      (hg1 d m) (hg2 d m) (hRaised a b c m).1 (hRaised a b c m).2.1
      (d3b_curv_jet_mono hCalc hU (by omega) (hJet d m)) (hRaised a b c m).2.2).2.2
  have hsum := d3b_curv_jet_sum hEng hId hU hrε Finset.univ P1 P2
    (fun m _ => hPan1 m) (fun m _ => hPan2 m) (fun m _ => hPjet m)
  refine ⟨fun u hu => d3b_an_finset_sum Finset.univ _ fun m _ => hPan1 m u hu,
    fun u hu => d3b_an_finset_sum Finset.univ _ fun m _ => hPan2 m u hu,
    fun l hl => (hId 4 Finset.univ U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (hsum l hl) fun y _ => ?_⟩
  rfl

/-- Step 2b of curvature prefix: `generationRicci`, `generationEinsteinTrace`, `generationTraceFreeSchouten`. -/
private theorem d3b_curv_ricci_tr_sch
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {rε rPt : ℝ} (hrε : 0 < rε) (_hrPt : 0 < rPt) {M D : ℕ} (hD : 2 ≤ D)
    (g₁ g₂ : ℂ → MetricField)
    (hg1 : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => g₁ u.1 (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt))
    (hg2 : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => g₂ u.1 (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt))
    (hJet : ∀ a b : Index, D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M D
      (fun u => g₁ u.1 (d3bPointEquiv u.2) a b) (fun u => g₂ u.1 (d3bPointEquiv u.2) a b))
    (hInv : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1) (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1) (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt) ∧
      D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M D
        (fun u => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1) (d3bPointEquiv u.2) a b)
        (fun u => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1) (d3bPointEquiv u.2) a b))
    (hCurv : ∀ a b c d : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => curvature (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d3bPointEquiv u.2) a b c d) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => curvature (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d3bPointEquiv u.2) a b c d) (ball 0 rε ×ˢ ball 0 rPt) ∧
      D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M (D - 2)
        (fun u => curvature (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d3bPointEquiv u.2) a b c d)
        (fun u => curvature (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d3bPointEquiv u.2) a b c d)) :
    (∀ b c : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationRicci (g₁ u.1) (d3bPointEquiv u.2) b c) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationRicci (g₂ u.1) (d3bPointEquiv u.2) b c) (ball 0 rε ×ˢ ball 0 rPt) ∧
      D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M (D - 2)
        (fun u => generationRicci (g₁ u.1) (d3bPointEquiv u.2) b c)
        (fun u => generationRicci (g₂ u.1) (d3bPointEquiv u.2) b c)) ∧
    (AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationEinsteinTrace (g₁ u.1) (d3bPointEquiv u.2)) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationEinsteinTrace (g₂ u.1) (d3bPointEquiv u.2)) (ball 0 rε ×ˢ ball 0 rPt) ∧
      D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M (D - 2)
        (fun u => generationEinsteinTrace (g₁ u.1) (d3bPointEquiv u.2))
        (fun u => generationEinsteinTrace (g₂ u.1) (d3bPointEquiv u.2))) ∧
    (∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationTraceFreeSchouten (g₁ u.1) (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationTraceFreeSchouten (g₂ u.1) (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt) ∧
      D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M (D - 2)
        (fun u => generationTraceFreeSchouten (g₁ u.1) (d3bPointEquiv u.2) a b)
        (fun u => generationTraceFreeSchouten (g₂ u.1) (d3bPointEquiv u.2) a b)) := by
  let U : Set (Fin 4 → ℂ) := ball 0 rPt
  have hU : IsOpen U := isOpen_ball
  let inv1 : Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a b u =>
    ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1) (d3bPointEquiv u.2) a b
  let inv2 : Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a b u =>
    ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1) (d3bPointEquiv u.2) a b
  let C1 : Index → Index → Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a b c d u =>
    curvature (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d3bPointEquiv u.2) a b c d
  let C2 : Index → Index → Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a b c d u =>
    curvature (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d3bPointEquiv u.2) a b c d
  have hRic : ∀ b c : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationRicci (g₁ u.1) (d3bPointEquiv u.2) b c) (ball 0 rε ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationRicci (g₂ u.1) (d3bPointEquiv u.2) b c) (ball 0 rε ×ˢ U) ∧
      D3bJetEq Finset.univ U M (D - 2)
        (fun u => generationRicci (g₁ u.1) (d3bPointEquiv u.2) b c)
        (fun u => generationRicci (g₂ u.1) (d3bPointEquiv u.2) b c) := by
    intro b c
    let P1 : Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a d u => inv1 a d u * C1 a b c d u
    let P2 : Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a d u => inv2 a d u * C2 a b c d u
    let S1 : Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a u => ∑ d : Index, P1 a d u
    let S2 : Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a u => ∑ d : Index, P2 a d u
    have hPan1 : ∀ a d, AnalyticOnNhd ℂ (P1 a d) (ball 0 rε ×ˢ U) := fun a d u hu =>
      d3b_an_mul ((hInv a d).1 u hu) ((hCurv a b c d).1 u hu)
    have hPan2 : ∀ a d, AnalyticOnNhd ℂ (P2 a d) (ball 0 rε ×ˢ U) := fun a d u hu =>
      d3b_an_mul ((hInv a d).2.1 u hu) ((hCurv a b c d).2.1 u hu)
    have hSan1 : ∀ a, AnalyticOnNhd ℂ (S1 a) (ball 0 rε ×ˢ U) := fun a u hu =>
      d3b_an_finset_sum Finset.univ _ fun d _ => hPan1 a d u hu
    have hSan2 : ∀ a, AnalyticOnNhd ℂ (S2 a) (ball 0 rε ×ˢ U) := fun a u hu =>
      d3b_an_finset_sum Finset.univ _ fun d _ => hPan2 a d u hu
    have hSjet : ∀ a, D3bJetEq Finset.univ U M (D - 2) (S1 a) (S2 a) := fun a =>
      d3b_curv_jet_sum hEng hId hU hrε Finset.univ (P1 a) (P2 a)
        (fun d _ => hPan1 a d) (fun d _ => hPan2 a d)
        (fun d _ => ((hEng.1 4 Finset.univ U rε M (D - 2) hU hrε).1 (inv1 a d) (inv2 a d) (C1 a b c d) (C2 a b c d)
          (hInv a d).1 (hInv a d).2.1 (hCurv a b c d).1 (hCurv a b c d).2.1
          (d3b_curv_jet_mono hCalc hU (by omega) (hInv a d).2.2) (hCurv a b c d).2.2).2.2)
    have hsum := d3b_curv_jet_sum hEng hId hU hrε Finset.univ S1 S2
      (fun a _ => hSan1 a) (fun a _ => hSan2 a) (fun a _ => hSjet a)
    refine ⟨fun u hu => d3b_an_finset_sum Finset.univ _ fun a _ => hSan1 a u hu,
      fun u hu => d3b_an_finset_sum Finset.univ _ fun a _ => hSan2 a u hu,
      fun l hl => (hId 4 Finset.univ U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (hsum l hl) fun y _ => ?_⟩
    rfl
  have hTr : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationEinsteinTrace (g₁ u.1) (d3bPointEquiv u.2)) (ball 0 rε ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationEinsteinTrace (g₂ u.1) (d3bPointEquiv u.2)) (ball 0 rε ×ˢ U) ∧
      D3bJetEq Finset.univ U M (D - 2)
        (fun u => generationEinsteinTrace (g₁ u.1) (d3bPointEquiv u.2))
        (fun u => generationEinsteinTrace (g₂ u.1) (d3bPointEquiv u.2)) := by
    let Q1 : Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a b u => inv1 a b u * generationRicci (g₁ u.1) (d3bPointEquiv u.2) a b
    let Q2 : Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a b u => inv2 a b u * generationRicci (g₂ u.1) (d3bPointEquiv u.2) a b
    let T1 : Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a u => ∑ b : Index, Q1 a b u
    let T2 : Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a u => ∑ b : Index, Q2 a b u
    have hQan1 : ∀ a b, AnalyticOnNhd ℂ (Q1 a b) (ball 0 rε ×ˢ U) := fun a b u hu =>
      d3b_an_mul ((hInv a b).1 u hu) ((hRic a b).1 u hu)
    have hQan2 : ∀ a b, AnalyticOnNhd ℂ (Q2 a b) (ball 0 rε ×ˢ U) := fun a b u hu =>
      d3b_an_mul ((hInv a b).2.1 u hu) ((hRic a b).2.1 u hu)
    have hTan1 : ∀ a, AnalyticOnNhd ℂ (T1 a) (ball 0 rε ×ˢ U) := fun a u hu =>
      d3b_an_finset_sum Finset.univ _ fun b _ => hQan1 a b u hu
    have hTan2 : ∀ a, AnalyticOnNhd ℂ (T2 a) (ball 0 rε ×ˢ U) := fun a u hu =>
      d3b_an_finset_sum Finset.univ _ fun b _ => hQan2 a b u hu
    have hTjet : ∀ a, D3bJetEq Finset.univ U M (D - 2) (T1 a) (T2 a) := fun a =>
      d3b_curv_jet_sum hEng hId hU hrε Finset.univ (Q1 a) (Q2 a)
        (fun b _ => hQan1 a b) (fun b _ => hQan2 a b)
        (fun b _ => ((hEng.1 4 Finset.univ U rε M (D - 2) hU hrε).1 (inv1 a b) (inv2 a b)
          (fun u => generationRicci (g₁ u.1) (d3bPointEquiv u.2) a b)
          (fun u => generationRicci (g₂ u.1) (d3bPointEquiv u.2) a b)
          (hInv a b).1 (hInv a b).2.1 (hRic a b).1 (hRic a b).2.1
          (d3b_curv_jet_mono hCalc hU (by omega) (hInv a b).2.2) (hRic a b).2.2).2.2)
    have hS := d3b_curv_jet_sum hEng hId hU hrε Finset.univ T1 T2
      (fun a _ => hTan1 a) (fun a _ => hTan2 a) (fun a _ => hTjet a)
    have hS1 : AnalyticOnNhd ℂ (fun u => ∑ a : Index, T1 a u) (ball 0 rε ×ˢ U) :=
      fun u hu => d3b_an_finset_sum Finset.univ _ fun a _ => hTan1 a u hu
    have hS2 : AnalyticOnNhd ℂ (fun u => ∑ a : Index, T2 a u) (ball 0 rε ×ˢ U) :=
      fun u hu => d3b_an_finset_sum Finset.univ _ fun a _ => hTan2 a u hu
    have hdiv := ((hEng.1 4 Finset.univ U rε M (D - 2) hU hrε).1
      (fun _ => (4 : ℂ)⁻¹) (fun _ => (4 : ℂ)⁻¹)
      (fun u => ∑ a : Index, T1 a u) (fun u => ∑ a : Index, T2 a u)
      analyticOnNhd_const analyticOnNhd_const hS1 hS2
      (fun l _ => by simpa [ampTaylorCoeff] using d3b_ideal_zero hU (D - 2 + 1)) hS).2.2
    refine ⟨fun u hu => d3b_an_div (hS1 u hu) analyticAt_const (by norm_num),
      fun u hu => d3b_an_div (hS2 u hu) analyticAt_const (by norm_num),
      fun l hl => (hId 4 Finset.univ U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (hdiv l hl) fun y _ => ?_⟩
    congr 1; funext ε; simp only [generationEinsteinTrace, T1, T2, Q1, Q2, inv1, inv2]; ring
  have hSch : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationTraceFreeSchouten (g₁ u.1) (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationTraceFreeSchouten (g₂ u.1) (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ U) ∧
      D3bJetEq Finset.univ U M (D - 2)
        (fun u => generationTraceFreeSchouten (g₁ u.1) (d3bPointEquiv u.2) a b)
        (fun u => generationTraceFreeSchouten (g₂ u.1) (d3bPointEquiv u.2) a b) := by
    intro a b
    let TR1 : ℂ × (Fin 4 → ℂ) → ℂ := fun u => generationEinsteinTrace (g₁ u.1) (d3bPointEquiv u.2)
    let TR2 : ℂ × (Fin 4 → ℂ) → ℂ := fun u => generationEinsteinTrace (g₂ u.1) (d3bPointEquiv u.2)
    let G1ab : ℂ × (Fin 4 → ℂ) → ℂ := fun u => g₁ u.1 (d3bPointEquiv u.2) a b
    let G2ab : ℂ × (Fin 4 → ℂ) → ℂ := fun u => g₂ u.1 (d3bPointEquiv u.2) a b
    let RC1ab : ℂ × (Fin 4 → ℂ) → ℂ := fun u => generationRicci (g₁ u.1) (d3bPointEquiv u.2) a b
    let RC2ab : ℂ × (Fin 4 → ℂ) → ℂ := fun u => generationRicci (g₂ u.1) (d3bPointEquiv u.2) a b
    have hmul := ((hEng.1 4 Finset.univ U rε M (D - 2) hU hrε).1 TR1 TR2 G1ab G2ab
      hTr.1 hTr.2.1 (hg1 a b) (hg2 a b) hTr.2.2 (d3b_curv_jet_mono hCalc hU (by omega) (hJet a b))).2.2
    have hsub := ((hEng.1 4 Finset.univ U rε M (D - 2) hU hrε).1 RC1ab RC2ab
      (fun u => TR1 u * G1ab u) (fun u => TR2 u * G2ab u)
      (hRic a b).1 (hRic a b).2.1
      (fun u hu => d3b_an_mul (hTr.1 u hu) (hg1 a b u hu))
      (fun u hu => d3b_an_mul (hTr.2.1 u hu) (hg2 a b u hu)) (hRic a b).2.2 hmul).2.1
    have hdiv := ((hEng.1 4 Finset.univ U rε M (D - 2) hU hrε).1
      (fun _ => (2 : ℂ)⁻¹) (fun _ => (2 : ℂ)⁻¹)
      (fun u => RC1ab u - TR1 u * G1ab u) (fun u => RC2ab u - TR2 u * G2ab u)
      analyticOnNhd_const analyticOnNhd_const
      (fun u hu => d3b_an_sub ((hRic a b).1 u hu) (d3b_an_mul (hTr.1 u hu) (hg1 a b u hu)))
      (fun u hu => d3b_an_sub ((hRic a b).2.1 u hu) (d3b_an_mul (hTr.2.1 u hu) (hg2 a b u hu)))
      (fun l _ => by simpa [ampTaylorCoeff] using d3b_ideal_zero hU (D - 2 + 1)) hsub).2.2
    refine ⟨fun u hu => d3b_an_div (d3b_an_sub ((hRic a b).1 u hu) (d3b_an_mul (hTr.1 u hu) (hg1 a b u hu))) analyticAt_const (by norm_num),
      fun u hu => d3b_an_div (d3b_an_sub ((hRic a b).2.1 u hu) (d3b_an_mul (hTr.2.1 u hu) (hg2 a b u hu))) analyticAt_const (by norm_num),
      fun l hl => (hId 4 Finset.univ U hU).2.2.2.2.2.2.2.2.2.1 _ _ _ (hdiv l hl) fun y _ => ?_⟩
    congr 1; funext ε; simp only [generationTraceFreeSchouten, TR1, TR2, G1ab, G2ab, RC1ab, RC2ab]; ring
  exact ⟨hRic, hTr, hSch⟩

/-- Step 3 of curvature prefix: inductive `ActualFullRiemannJets.riemannJet`. -/
private theorem d3b_curv_riemannJet
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {rε rPt : ℝ} (hrε : 0 < rε) (_hrPt : 0 < rPt) {M D : ℕ}
    (g₁ g₂ : ℂ → MetricField)
    (hConn : ∀ b c m : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d3bPointEquiv u.2) b c m) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d3bPointEquiv u.2) b c m) (ball 0 rε ×ˢ ball 0 rPt) ∧
      D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M (D - 1)
        (fun u => connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d3bPointEquiv u.2) b c m)
        (fun u => connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d3bPointEquiv u.2) b c m))
    (hCurv : ∀ a b c d : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => curvature (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d3bPointEquiv u.2) a b c d) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => curvature (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d3bPointEquiv u.2) a b c d) (ball 0 rε ×ˢ ball 0 rPt) ∧
      D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M (D - 2)
        (fun u => curvature (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d3bPointEquiv u.2) a b c d)
        (fun u => curvature (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d3bPointEquiv u.2) a b c d)) :
    ∀ (r : ℕ), r + 2 ≤ D → ∀ v : CoordinateCovariantJets.Slots r → Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => ActualFullRiemannJets.riemannJet (g₁ u.1) r (d3bPointEquiv u.2) v) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => ActualFullRiemannJets.riemannJet (g₂ u.1) r (d3bPointEquiv u.2) v) (ball 0 rε ×ˢ ball 0 rPt) ∧
      D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M (D - 2 - r)
        (fun u => ActualFullRiemannJets.riemannJet (g₁ u.1) r (d3bPointEquiv u.2) v)
        (fun u => ActualFullRiemannJets.riemannJet (g₂ u.1) r (d3bPointEquiv u.2) v) := by
  let U : Set (Fin 4 → ℂ) := ball 0 rPt
  have hU : IsOpen U := isOpen_ball
  let Γ1 : Index → Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun b c m u =>
    connection (g₁ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ u.1)) (d3bPointEquiv u.2) b c m
  let Γ2 : Index → Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun b c m u =>
    connection (g₂ u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ u.1)) (d3bPointEquiv u.2) b c m
  intro r
  induction r with
  | zero =>
    intro _ v
    simpa only [ActualFullRiemannJets.riemannJet_zero, ActualFullRiemannJets.riemannField, Nat.sub_zero] using
      hCurv (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  | succ r ih =>
    intro hr v
    have ih' := ih (by omega)
    have hK : 1 ≤ D - 2 - r := by omega
    have hd := d3b_curv_coordPartial hEng hId hU hrε hK
      (fun ε x => ActualFullRiemannJets.riemannJet (g₁ ε) r x (CoordinateCovariantJets.tail v))
      (fun ε x => ActualFullRiemannJets.riemannJet (g₂ ε) r x (CoordinateCovariantJets.tail v))
      (ih' _).1 (ih' _).2.1 (ih' _).2.2 (v (.inl 0))
    have hKeq : D - 2 - r - 1 = D - 2 - (r + 1) := by omega
    have hterm_sum := d3b_curv_jet_sum hEng hId hU hrε Finset.univ
      (fun s u => ∑ m : Index, Γ1 (v (.inl 0)) (CoordinateCovariantJets.tail v s) m u *
        ActualFullRiemannJets.riemannJet (g₁ u.1) r (d3bPointEquiv u.2) (Function.update (CoordinateCovariantJets.tail v) s m))
      (fun s u => ∑ m : Index, Γ2 (v (.inl 0)) (CoordinateCovariantJets.tail v s) m u *
        ActualFullRiemannJets.riemannJet (g₂ u.1) r (d3bPointEquiv u.2) (Function.update (CoordinateCovariantJets.tail v) s m))
      (fun s _ u hu => d3b_an_finset_sum Finset.univ _ fun m _ => d3b_an_mul ((hConn _ _ m).1 u hu) ((ih' _).1 u hu))
      (fun s _ u hu => d3b_an_finset_sum Finset.univ _ fun m _ => d3b_an_mul ((hConn _ _ m).2.1 u hu) ((ih' _).2.1 u hu))
      (fun s _ => d3b_curv_jet_sum hEng hId hU hrε Finset.univ _ _
        (fun m _ u hu => d3b_an_mul ((hConn _ _ m).1 u hu) ((ih' _).1 u hu))
        (fun m _ u hu => d3b_an_mul ((hConn _ _ m).2.1 u hu) ((ih' _).2.1 u hu))
        (fun m _ => ((hEng.1 4 Finset.univ U rε M (D - 2 - (r + 1)) hU hrε).1 (Γ1 _ _ m) (Γ2 _ _ m) _ _
          (hConn _ _ m).1 (hConn _ _ m).2.1 (ih' _).1 (ih' _).2.1
          (d3b_curv_jet_mono hCalc hU (by omega) (hConn _ _ m).2.2) (d3b_curv_jet_mono hCalc hU (by omega) (ih' _).2.2)).2.2))
    have hsAn1 : AnalyticOnNhd ℂ (fun u => ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
        Γ1 (v (.inl 0)) (CoordinateCovariantJets.tail v s) m u *
        ActualFullRiemannJets.riemannJet (g₁ u.1) r (d3bPointEquiv u.2) (Function.update (CoordinateCovariantJets.tail v) s m)) (ball 0 rε ×ˢ U) :=
      fun u hu => d3b_an_finset_sum Finset.univ _ fun s _ => d3b_an_finset_sum Finset.univ _ fun m _ =>
        d3b_an_mul ((hConn _ _ m).1 u hu) ((ih' _).1 u hu)
    have hsAn2 : AnalyticOnNhd ℂ (fun u => ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
        Γ2 (v (.inl 0)) (CoordinateCovariantJets.tail v s) m u *
        ActualFullRiemannJets.riemannJet (g₂ u.1) r (d3bPointEquiv u.2) (Function.update (CoordinateCovariantJets.tail v) s m)) (ball 0 rε ×ˢ U) :=
      fun u hu => d3b_an_finset_sum Finset.univ _ fun s _ => d3b_an_finset_sum Finset.univ _ fun m _ =>
        d3b_an_mul ((hConn _ _ m).2.1 u hu) ((ih' _).2.1 u hu)
    exact ⟨fun u hu => d3b_an_sub (hd.1 u hu) (hsAn1 u hu),
      fun u hu => d3b_an_sub (hd.2.1 u hu) (hsAn2 u hu),
      ((hEng.1 4 Finset.univ U rε M (D - 2 - (r + 1)) hU hrε).1 _ _ _ _
        hd.1 hd.2.1 hsAn1 hsAn2 (hKeq ▸ hd.2.2) hterm_sum).2.1⟩

/-- Full curvature/Riemann-jet prefix preservation wrapper. -/
private theorem d3b_curvature_riemannJet_prefix
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    {rε rPt : ℝ} (hrε : 0 < rε) (hrPt : 0 < rPt) {M D : ℕ} (hD : 2 ≤ D)
    (g₁ g₂ : ℂ → MetricField)
    (hg1 : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => g₁ u.1 (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt))
    (hg2 : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => g₂ u.1 (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt))
    (hdet1 : ∀ u ∈ ball (0 : ℂ) rε ×ˢ ball (0 : Fin 4 → ℂ) rPt, (g₁ u.1 (d3bPointEquiv u.2)).det ≠ 0)
    (hdet2 : ∀ u ∈ ball (0 : ℂ) rε ×ˢ ball (0 : Fin 4 → ℂ) rPt, (g₂ u.1 (d3bPointEquiv u.2)).det ≠ 0)
    (hg0 : ∀ y ∈ ball (0 : Fin 4 → ℂ) rPt, g₁ 0 (d3bPointEquiv y) = g₂ 0 (d3bPointEquiv y))
    (hJet : ∀ a b : Index, D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M D
      (fun u => g₁ u.1 (d3bPointEquiv u.2) a b) (fun u => g₂ u.1 (d3bPointEquiv u.2) a b)) :
    (∀ b c : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationRicci (g₁ u.1) (d3bPointEquiv u.2) b c) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationRicci (g₂ u.1) (d3bPointEquiv u.2) b c) (ball 0 rε ×ˢ ball 0 rPt) ∧
      D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M (D - 2)
        (fun u => generationRicci (g₁ u.1) (d3bPointEquiv u.2) b c)
        (fun u => generationRicci (g₂ u.1) (d3bPointEquiv u.2) b c)) ∧
    (AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationEinsteinTrace (g₁ u.1) (d3bPointEquiv u.2)) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationEinsteinTrace (g₂ u.1) (d3bPointEquiv u.2)) (ball 0 rε ×ˢ ball 0 rPt) ∧
      D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M (D - 2)
        (fun u => generationEinsteinTrace (g₁ u.1) (d3bPointEquiv u.2))
        (fun u => generationEinsteinTrace (g₂ u.1) (d3bPointEquiv u.2))) ∧
    (∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationTraceFreeSchouten (g₁ u.1) (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => generationTraceFreeSchouten (g₂ u.1) (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt) ∧
      D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M (D - 2)
        (fun u => generationTraceFreeSchouten (g₁ u.1) (d3bPointEquiv u.2) a b)
        (fun u => generationTraceFreeSchouten (g₂ u.1) (d3bPointEquiv u.2) a b)) ∧
    (∀ (r : ℕ), r + 2 ≤ D → ∀ v : CoordinateCovariantJets.Slots r → Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => ActualFullRiemannJets.riemannJet (g₁ u.1) r (d3bPointEquiv u.2) v) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => ActualFullRiemannJets.riemannJet (g₂ u.1) r (d3bPointEquiv u.2) v) (ball 0 rε ×ˢ ball 0 rPt) ∧
      D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt) M (D - 2 - r)
        (fun u => ActualFullRiemannJets.riemannJet (g₁ u.1) r (d3bPointEquiv u.2) v)
        (fun u => ActualFullRiemannJets.riemannJet (g₂ u.1) r (d3bPointEquiv u.2) v)) := by
  obtain ⟨hInv, hConn⟩ := d3b_curv_inv_and_conn hCalc hEng hId hrε hrPt (by omega) g₁ g₂ hg1 hg2 hdet1 hdet2 hg0 hJet
  have hCurv := d3b_curv_raised_and_curv hCalc hEng hId hrε hrPt hD g₁ g₂ hg1 hg2 hJet hConn
  obtain ⟨hRic, hTr, hSch⟩ := d3b_curv_ricci_tr_sch hCalc hEng hId hrε hrPt hD g₁ g₂ hg1 hg2 hJet hInv hCurv
  exact ⟨hRic, hTr, hSch, d3b_curv_riemannJet hCalc hEng hId hrε hrPt g₁ g₂ hConn hCurv⟩

/-- Algebraic identity: for any symmetric matrix `B`, the 10×10 `nineDirectionSystem` acting on
`nineInverseEntries B` equals the 9 quadratic null energies plus the `FixedTangent.metric` trace. -/
private theorem d3b_nineDirectionSystem_mulVec_sym (ell : Fin 9 → Index → ℂ)
    (B : Matrix Index Index ℂ) (hB : ∀ a b, B a b = B b a) :
    (∀ j : Fin 9,
      (nineDirectionSystem (fun k => nineSpinEntries (ell k))).mulVec (nineInverseEntries B) j.castSucc =
        dotProduct (ell j) (B.mulVec (ell j))) ∧
    (nineDirectionSystem (fun k => nineSpinEntries (ell k))).mulVec (nineInverseEntries B) (Fin.last 9) =
      ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * B a b := by
  have hsym1 : B (1, 0) (0, 0) = B (0, 0) (1, 0) := hB _ _
  have hsym2 : B (0, 1) (0, 0) = B (0, 0) (0, 1) := hB _ _
  have hsym3 : B (1, 1) (0, 0) = B (0, 0) (1, 1) := hB _ _
  have hsym4 : B (0, 1) (1, 0) = B (1, 0) (0, 1) := hB _ _
  have hsym5 : B (1, 1) (1, 0) = B (1, 0) (1, 1) := hB _ _
  have hsym6 : B (1, 1) (0, 1) = B (0, 1) (1, 1) := hB _ _
  have hsum10 : ∀ f : Fin 10 → ℂ, ∑ k : Fin 10, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := fun f => by
    simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
  have hsumIdx : ∀ f : Index → ℂ, ∑ a : Index, f a = f (0, 0) + f (1, 0) + f (0, 1) + f (1, 1) := fun f => by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring
  constructor
  · intro j
    have hrow : nineDirectionSystem (fun k => nineSpinEntries (ell k)) j.castSucc =
        nineQuadRow (nineSpinEntries (ell j)) := by
      fin_cases j <;> rfl
    rw [Matrix.mulVec, dotProduct, hrow, hsum10, dotProduct, hsumIdx]
    simp only [Matrix.mulVec, dotProduct, hsumIdx]
    change (ell j (0, 0) * ell j (0, 0)) * B (0, 0) (0, 0) +
      (2 * ell j (0, 0) * ell j (1, 0)) * B (0, 0) (1, 0) +
      (2 * ell j (0, 0) * ell j (0, 1)) * B (0, 0) (0, 1) +
      (2 * ell j (0, 0) * ell j (1, 1)) * B (0, 0) (1, 1) +
      (ell j (1, 0) * ell j (1, 0)) * B (1, 0) (1, 0) +
      (2 * ell j (1, 0) * ell j (0, 1)) * B (1, 0) (0, 1) +
      (2 * ell j (1, 0) * ell j (1, 1)) * B (1, 0) (1, 1) +
      (ell j (0, 1) * ell j (0, 1)) * B (0, 1) (0, 1) +
      (2 * ell j (0, 1) * ell j (1, 1)) * B (0, 1) (1, 1) +
      (ell j (1, 1) * ell j (1, 1)) * B (1, 1) (1, 1) = _
    linear_combination
      ell j (0, 0) * ell j (1, 0) * hsym1.symm +
      ell j (0, 0) * ell j (0, 1) * hsym2.symm +
      ell j (0, 0) * ell j (1, 1) * hsym3.symm +
      ell j (1, 0) * ell j (0, 1) * hsym4.symm +
      ell j (1, 0) * ell j (1, 1) * hsym5.symm +
      ell j (0, 1) * ell j (1, 1) * hsym6.symm
  · have hrow : nineDirectionSystem (fun k => nineSpinEntries (ell k)) (Fin.last 9) =
        ![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] := rfl
    rw [Matrix.mulVec, dotProduct, hrow, hsum10]
    simp_rw [hsumIdx]
    have hη : ∀ a b : Index, FixedTangent.metric a b =
        if (a = (0, 0) ∧ b = (1, 1)) ∨ (a = (1, 1) ∧ b = (0, 0)) then 1
        else if (a = (1, 0) ∧ b = (0, 1)) ∨ (a = (0, 1) ∧ b = (1, 0)) then -1 else 0 := by
      intro ⟨a1, a2⟩ ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        norm_num [FixedTangent.metric, FixedTangent.epsilonLower]
    simp only [hη]; norm_num
    change 2 * B (0, 0) (1, 1) + -(2 * B (1, 0) (0, 1)) = _
    linear_combination -hsym3 + hsym4

/-- At `ε = 0`, `nineDirectionSystem` of `ft2FlatScalar (false, false)` equals the rational
`nineDirectionSystem nineFlatCovectors` mapped to `ℂ`, and maps `nineInverseEntries FixedTangent.metric`
to `nineTraceRhs`. -/
private theorem d3b_nineDirectionSystem_flat (hNine : T_5_2_nine_grid_right_inverse) (x : MPt) :
    nineDirectionSystem (fun j => nineSpinEntries (nineGraphCovectors (ft2FlatScalar (false, false)) x j)) =
      (nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ) ∧
    ((nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ)).det ≠ 0 ∧
    ((nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ)).mulVec
      (nineInverseEntries FixedTangent.metric) = nineTraceRhs := by
  have hcov : ∀ j : Fin 9, nineSpinEntries (nineGraphCovectors (ft2FlatScalar (false, false)) x j) =
      fun s => algebraMap ℚ ℂ (nineFlatCovectors j s) := by
    intro j
    have hfd : ∀ (u1 u2 : ℂ) (idx : Index),
        fderiv ℂ (fun y : MPt => ft2FlatScalar (false, false) y ![u1, u2]) x (Pi.single idx 1) =
          if idx = (0, 0) then 1 else if idx = (1, 0) then u1 else if idx = (0, 1) then u2 else u1 * u2 := by
      intro u1 u2 idx
      have hAn : AnalyticAt ℂ (fun y : MPt => ft2FlatScalar (false, false) y ![u1, u2]) x := by
        unfold ft2FlatScalar
        exact d3b_an_add (d3b_an_add (d3b_an_add (d3b_an_proj _ x)
          (d3b_an_mul analyticAt_const (d3b_an_proj _ x)))
          (d3b_an_mul analyticAt_const (d3b_an_proj _ x)))
          (d3b_an_mul analyticAt_const (d3b_an_proj _ x))
      have hd1 := d3b_hasDerivAt_line (v := Pi.single idx (1 : ℂ)) hAn
      have hlin : (fun t : ℂ => ft2FlatScalar (false, false) (x + t • Pi.single idx (1 : ℂ)) ![u1, u2]) =
          (fun t : ℂ => ft2FlatScalar (false, false) x ![u1, u2] +
            t * (if idx = (0, 0) then 1 else if idx = (1, 0) then u1 else if idx = (0, 1) then u2 else u1 * u2)) := by
        funext t
        rcases idx with ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
          simp [ft2FlatScalar, p1Hat, p1Other] <;> ring
      have hd2 : HasDerivAt (fun t : ℂ => ft2FlatScalar (false, false) x ![u1, u2] +
            t * (if idx = (0, 0) then 1 else if idx = (1, 0) then u1 else if idx = (0, 1) then u2 else u1 * u2))
          (if idx = (0, 0) then 1 else if idx = (1, 0) then u1 else if idx = (0, 1) then u2 else u1 * u2) 0 := by
        have h1 := (hasDerivAt_const (0 : ℂ) (ft2FlatScalar (false, false) x ![u1, u2])).add
          ((hasDerivAt_id (0 : ℂ)).mul_const (if idx = (0, 0) then 1 else if idx = (1, 0) then u1 else if idx = (0, 1) then u2 else u1 * u2))
        rw [zero_add, one_mul] at h1; exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      exact hd1.unique (hd2.congr_of_eventuallyEq (Eventually.of_forall fun t => congrFun hlin t))
    ext s
    fin_cases j <;> fin_cases s <;>
      simp [nineSpinEntries, nineGraphCovectors, nineDirectionGrid, nineFlatCovectors, hfd]
  have hquad_map : ∀ (v : Fin 4 → ℚ) (c : Fin 10),
      nineQuadRow (fun s => algebraMap ℚ ℂ (v s)) c = algebraMap ℚ ℂ (nineQuadRow v c) := by
    intro v c
    fin_cases c <;> simp [nineQuadRow, map_mul]
  have hM : nineDirectionSystem (fun j => nineSpinEntries (nineGraphCovectors (ft2FlatScalar (false, false)) x j)) =
      (nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ) := by
    ext r c
    simp only [hcov, Matrix.map_apply]
    refine Fin.lastCases ?_ (fun j => ?_) r
    · change (![(0 : ℂ), 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → ℂ) c =
        algebraMap ℚ ℂ ((![(0 : ℚ), 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → ℚ) c)
      fin_cases c <;> simp
    · have hr1 : nineDirectionSystem (fun k s => algebraMap ℚ ℂ (nineFlatCovectors k s)) j.castSucc c =
          nineQuadRow (fun s => algebraMap ℚ ℂ (nineFlatCovectors j s)) c := by fin_cases j <;> rfl
      have hr2 : nineDirectionSystem nineFlatCovectors j.castSucc c =
          nineQuadRow (nineFlatCovectors j) c := by fin_cases j <;> rfl
      rw [hr1, hr2, hquad_map]
  have hdet : ((nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ)).det ≠ 0 := by
    have hmul : (nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ) *
        nineGridDecoder.map (algebraMap ℚ ℂ) = 1 := by
      rw [← Matrix.map_mul, hNine, Matrix.map_one (algebraMap ℚ ℂ) (map_zero _) (map_one _)]
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse hmul)
  have htr : ((nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ)).mulVec
      (nineInverseEntries FixedTangent.metric) = nineTraceRhs := by
    have hsum10 : ∀ f : Fin 10 → ℂ, ∑ k : Fin 10, f k =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := fun f => by
      simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
    have hinv_η : nineInverseEntries FixedTangent.metric = ![0, 0, 0, 1, 0, -1, 0, 0, 0, 0] := by
      ext k; fin_cases k <;> norm_num [nineInverseEntries, FixedTangent.metric, FixedTangent.epsilonLower]
    have hdot_η : ∀ row : Fin 10 → ℂ, dotProduct row (nineInverseEntries FixedTangent.metric) = row 3 - row 5 := fun row => by
      rw [hinv_η, dotProduct, hsum10]
      change row 0 * 0 + row 1 * 0 + row 2 * 0 + row 3 * 1 + row 4 * 0 + row 5 * (-1) +
        row 6 * 0 + row 7 * 0 + row 8 * 0 + row 9 * 0 = row 3 - row 5
      ring
    ext r
    rw [Matrix.mulVec, hdot_η]
    refine Fin.lastCases ?_ (fun j => ?_) r
    · simp only [Matrix.map_apply, nineTraceRhs, Fin.lastCases_last]
      change algebraMap ℚ ℂ (2 : ℚ) - algebraMap ℚ ℂ (-2 : ℚ) = 4
      norm_num
    · simp only [Matrix.map_apply, nineTraceRhs, Fin.lastCases_castSucc]
      have hr : ∀ c, nineDirectionSystem nineFlatCovectors j.castSucc c = nineQuadRow (nineFlatCovectors j) c :=
        fun c => by fin_cases j <;> rfl
      rw [hr 3, hr 5]
      change algebraMap ℚ ℂ (2 * (1 : ℚ) * ((nineDirectionGrid (K := ℚ) j).1 * (nineDirectionGrid (K := ℚ) j).2)) -
        algebraMap ℚ ℂ (2 * (nineDirectionGrid (K := ℚ) j).1 * (nineDirectionGrid (K := ℚ) j).2) = 0
      simp only [map_mul, map_ofNat, map_one]; ring
  exact ⟨hM, hdet, htr⟩

/-- Standalone analyticity of `nineDirectionSystem` entries from analytic covector entries
(avoids 90-case expansion inside large proof contexts). -/
private theorem d3b_an_nineDirectionSystem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u0 : E} {cov : Fin 9 → E → Fin 4 → ℂ}
    (hcov : ∀ j s, AnalyticAt ℂ (fun u => cov j u s) u0)
    (r c : Fin 10) :
    AnalyticAt ℂ (fun u => nineDirectionSystem (fun j => cov j u) r c) u0 := by
  refine Fin.lastCases ?_ (fun j => ?_) r
  · have hconst : (fun u => nineDirectionSystem (fun k => cov k u) (Fin.last 9) c) =
        fun _ => (![(0 : ℂ), 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → ℂ) c := funext fun u => rfl
    rw [hconst]; exact analyticAt_const
  · have hrow : (fun u => nineDirectionSystem (fun k => cov k u) j.castSucc c) =
        fun u => nineQuadRow (cov j u) c := funext fun u => by fin_cases j <;> rfl
    rw [hrow]
    fin_cases c
    · exact d3b_an_mul (hcov j 0) (hcov j 0)
    · exact d3b_an_mul (d3b_an_mul analyticAt_const (hcov j 0)) (hcov j 1)
    · exact d3b_an_mul (d3b_an_mul analyticAt_const (hcov j 0)) (hcov j 2)
    · exact d3b_an_mul (d3b_an_mul analyticAt_const (hcov j 0)) (hcov j 3)
    · exact d3b_an_mul (hcov j 1) (hcov j 1)
    · exact d3b_an_mul (d3b_an_mul analyticAt_const (hcov j 1)) (hcov j 2)
    · exact d3b_an_mul (d3b_an_mul analyticAt_const (hcov j 1)) (hcov j 3)
    · exact d3b_an_mul (hcov j 2) (hcov j 2)
    · exact d3b_an_mul (d3b_an_mul analyticAt_const (hcov j 2)) (hcov j 3)
    · exact d3b_an_mul (hcov j 3) (hcov j 3)

/-- Part 1 of Clause 2: construct the common small analytic box `ball 0 rε' ×ˢ ball 0 rPt'`. -/
private theorem d3b_clause2_box
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hNine : T_5_2_nine_grid_right_inverse)
    {M : ℕ} (C₁ C₂ : GenerationStage M) (R₁ R₂ : SourceStageReadout) (rε rPt R' : ℝ)
    (hrε : 0 < rε) (hrPt : 0 < rPt) (hR' : 1 < R')
    (_hrPt_le : rPt ≤ min R₁.pointRadius R₂.pointRadius)
    (hR'_le : R' ≤ min R₁.directionRadius R₂.directionRadius)
    (hSR₁ : IsSourceStageReadout C₁ R₁) (hSR₂ : IsSourceStageReadout C₂ R₂)
    (hAn₁ : IsAnalyticSourceReadout C₁ R₁) (hAn₂ : IsAnalyticSourceReadout C₂ R₂)
    (hSym : ∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a b : Index,
      R₁.lift.rawMetric q.1 q.2 a b = R₁.lift.rawMetric q.1 q.2 b a ∧
      R₂.lift.rawMetric q.1 q.2 a b = R₂.lift.rawMetric q.1 q.2 b a)
    (hFlat : ∀ x ∈ ball (0 : MPt) rPt,
      R₁.lift.density 0 x = 1 ∧ R₂.lift.density 0 x = 1 ∧
      ∀ q : K5Dir, ‖q‖ < R' →
        R₁.lift.graph 0 (false, false) x q = ft2FlatScalar (false, false) x q ∧
        R₂.lift.graph 0 (false, false) x q = ft2FlatScalar (false, false) x q) :
    ∃ rε' rPt' : ℝ, 0 < rε' ∧ 0 < rPt' ∧ rPt' ≤ rPt ∧
      (∀ u ∈ ball (0 : ℂ) rε' ×ˢ ball (0 : Fin 4 → ℂ) rPt',
        (∀ a b : Index, R₁.lift.rawMetric u.1 (d3bPointEquiv u.2) a b = R₁.lift.rawMetric u.1 (d3bPointEquiv u.2) b a ∧
          R₂.lift.rawMetric u.1 (d3bPointEquiv u.2) a b = R₂.lift.rawMetric u.1 (d3bPointEquiv u.2) b a) ∧
        (R₁.lift.auxMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧ (R₂.lift.auxMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧
        R₁.lift.density u.1 (d3bPointEquiv u.2) ≠ 0 ∧ R₂.lift.density u.1 (d3bPointEquiv u.2) ≠ 0 ∧
        (R₁.lift.rawMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧ (R₂.lift.rawMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧
        (trialNineDirectionSystem (fun ε => R₁.lift.graph ε (false, false)) (u.1, d3bPointEquiv u.2)).det ≠ 0 ∧
        (trialNineDirectionSystem (fun ε => R₂.lift.graph ε (false, false)) (u.1, d3bPointEquiv u.2)).det ≠ 0) ∧
      (∀ j : Fin 9,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
          R₁.lift.graph u.1 (false, false) (d3bPointEquiv u.2) ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2])
          (ball 0 rε' ×ˢ ball 0 rPt') ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
          R₂.lift.graph u.1 (false, false) (d3bPointEquiv u.2) ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2])
          (ball 0 rε' ×ˢ ball 0 rPt')) ∧
      (∀ a b : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₁.lift.auxMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε' ×ˢ ball 0 rPt') ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₂.lift.auxMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε' ×ˢ ball 0 rPt') ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₁.lift.rawMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε' ×ˢ ball 0 rPt') ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₂.lift.rawMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε' ×ˢ ball 0 rPt')) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₁.lift.density u.1 (d3bPointEquiv u.2)) (ball 0 rε' ×ˢ ball 0 rPt') ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₂.lift.density u.1 (d3bPointEquiv u.2)) (ball 0 rε' ×ˢ ball 0 rPt') := by
  have hgrid_norm : ∀ j : Fin 9, ‖(![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ < R' := by
    intro j
    have hle1 : ‖(![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro s; fin_cases j <;> fin_cases s <;> simp [nineDirectionGrid]
    exact lt_of_le_of_lt hle1 hR'
  have hbox_ex : ∃ rε' rPt' : ℝ, 0 < rε' ∧ 0 < rPt' ∧ rPt' ≤ rPt ∧
      (∀ u ∈ ball (0 : ℂ) rε' ×ˢ ball (0 : Fin 4 → ℂ) rPt',
        (∀ a b : Index, R₁.lift.rawMetric u.1 (d3bPointEquiv u.2) a b = R₁.lift.rawMetric u.1 (d3bPointEquiv u.2) b a ∧
          R₂.lift.rawMetric u.1 (d3bPointEquiv u.2) a b = R₂.lift.rawMetric u.1 (d3bPointEquiv u.2) b a) ∧
        (R₁.lift.auxMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧ (R₂.lift.auxMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧
        R₁.lift.density u.1 (d3bPointEquiv u.2) ≠ 0 ∧ R₂.lift.density u.1 (d3bPointEquiv u.2) ≠ 0 ∧
        (R₁.lift.rawMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧ (R₂.lift.rawMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧
        (trialNineDirectionSystem (fun ε => R₁.lift.graph ε (false, false)) (u.1, d3bPointEquiv u.2)).det ≠ 0 ∧
        (trialNineDirectionSystem (fun ε => R₂.lift.graph ε (false, false)) (u.1, d3bPointEquiv u.2)).det ≠ 0) ∧
      (∀ j : Fin 9,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
          R₁.lift.graph u.1 (false, false) (d3bPointEquiv u.2) ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2])
          (ball 0 rε' ×ˢ ball 0 rPt') ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
          R₂.lift.graph u.1 (false, false) (d3bPointEquiv u.2) ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2])
          (ball 0 rε' ×ˢ ball 0 rPt')) ∧
      (∀ a b : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₁.lift.auxMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε' ×ˢ ball 0 rPt') ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₂.lift.auxMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε' ×ˢ ball 0 rPt') ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₁.lift.rawMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε' ×ˢ ball 0 rPt') ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₂.lift.rawMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε' ×ˢ ball 0 rPt')) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₁.lift.density u.1 (d3bPointEquiv u.2)) (ball 0 rε' ×ˢ ball 0 rPt') ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₂.lift.density u.1 (d3bPointEquiv u.2)) (ball 0 rε' ×ˢ ball 0 rPt') := by
    have h0_1 : (0 : MPt) ∈ ball (0 : MPt) R₁.pointRadius := Metric.mem_ball_self hSR₁.1
    have h0_2 : (0 : MPt) ∈ ball (0 : MPt) R₂.pointRadius := Metric.mem_ball_self hSR₂.1
    have hmapPt : AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => (u.1, d3bPointEquiv u.2)) (0, 0) :=
      analyticAt_fst.prod (d3b_an_comp_of analyticAt_snd (d3bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0))
    have hmapG : ∀ j : Fin 9, AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
        (u.1, d3bPointEquiv u.2, (![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir))) (0, 0) := fun j =>
      analyticAt_fst.prod ((d3b_an_comp_of analyticAt_snd (d3bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0)).prod analyticAt_const)
    have hAn_g1 : ∀ j : Fin 9, AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
        R₁.lift.graph u.1 (false, false) (d3bPointEquiv u.2) ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (0, 0) := by
      intro j
      have h1 := hAn₁.1 (false, false) 0 h0_1 _ (lt_of_lt_of_le (hgrid_norm j) (le_trans hR'_le (min_le_left _ _)))
      exact d3b_an_comp_of (hmapG j) (by rw [map_zero]; exact h1)
    have hAn_g2 : ∀ j : Fin 9, AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
        R₂.lift.graph u.1 (false, false) (d3bPointEquiv u.2) ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (0, 0) := by
      intro j
      have h2 := hAn₂.1 (false, false) 0 h0_2 _ (lt_of_lt_of_le (hgrid_norm j) (le_trans hR'_le (min_le_right _ _)))
      exact d3b_an_comp_of (hmapG j) (by rw [map_zero]; exact h2)
    have hAn_a1 : ∀ a b, AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₁.lift.auxMetric u.1 (d3bPointEquiv u.2) a b) (0, 0) :=
      fun a b => d3b_an_comp_of hmapPt (hAn₁.2.2.1 0 h0_1 a b)
    have hAn_a2 : ∀ a b, AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₂.lift.auxMetric u.1 (d3bPointEquiv u.2) a b) (0, 0) :=
      fun a b => d3b_an_comp_of hmapPt (hAn₂.2.2.1 0 h0_2 a b)
    have hAn_r1 : ∀ a b, AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₁.lift.rawMetric u.1 (d3bPointEquiv u.2) a b) (0, 0) :=
      fun a b => d3b_an_comp_of hmapPt ((hSR₁.2.2.2.1 0 h0_1).2 a b)
    have hAn_r2 : ∀ a b, AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₂.lift.rawMetric u.1 (d3bPointEquiv u.2) a b) (0, 0) :=
      fun a b => d3b_an_comp_of hmapPt ((hSR₂.2.2.2.1 0 h0_2).2 a b)
    have hAn_d1 : AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₁.lift.density u.1 (d3bPointEquiv u.2)) (0, 0) :=
      d3b_an_comp_of hmapPt (by simpa using (hSR₁.2.2.2.1 0 h0_1).1)
    have hAn_d2 : AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₂.lift.density u.1 (d3bPointEquiv u.2)) (0, 0) :=
      d3b_an_comp_of hmapPt (by simpa using (hSR₂.2.2.2.1 0 h0_2).1)
    -- Values at `(0, 0)`: `det auxMetric 0 0 ≠ 0`, `density 0 0 = 1`, `rawMetric 0 0 = auxMetric 0 0`!
    have hdet_a1_0 : (R₁.lift.auxMetric 0 0).det ≠ 0 := (hSR₁.2.2.1.2.1 0 h0_1).1
    have hdet_a2_0 : (R₂.lift.auxMetric 0 0).det ≠ 0 := (hSR₂.2.2.1.2.1 0 h0_2).1
    have hd1_0 : R₁.lift.density 0 0 = 1 := (hFlat 0 (Metric.mem_ball_self hrPt)).1
    have hd2_0 : R₂.lift.density 0 0 = 1 := (hFlat 0 (Metric.mem_ball_self hrPt)).2.1
    have hr1_0 : R₁.lift.rawMetric 0 0 = R₁.lift.auxMetric 0 0 := by
      ext a b
      have h1 := congrArg (fun u => jetCoeff M u 0) ((hSR₁.2.2.1.2.2.2.1 0 h0_1).2 a b)
      rw [hTrunc M _ 0, hTrunc M _ 0] at h1; simp only [Nat.zero_le, ↓reduceIte, d3b_ampTaylorCoeff_zero, hd1_0, one_pow, one_mul] at h1
      exact h1.symm
    have hr2_0 : R₂.lift.rawMetric 0 0 = R₂.lift.auxMetric 0 0 := by
      ext a b
      have h1 := congrArg (fun u => jetCoeff M u 0) ((hSR₂.2.2.1.2.2.2.1 0 h0_2).2 a b)
      rw [hTrunc M _ 0, hTrunc M _ 0] at h1; simp only [Nat.zero_le, ↓reduceIte, d3b_ampTaylorCoeff_zero, hd2_0, one_pow, one_mul] at h1
      exact h1.symm
    have hSym_pt : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)), ∀ a b : Index,
        R₁.lift.rawMetric u.1 (d3bPointEquiv u.2) a b = R₁.lift.rawMetric u.1 (d3bPointEquiv u.2) b a ∧
        R₂.lift.rawMetric u.1 (d3bPointEquiv u.2) a b = R₂.lift.rawMetric u.1 (d3bPointEquiv u.2) b a :=
      hmapPt.continuousAt.tendsto.eventually (by change ∀ᶠ q in 𝓝 ((0 : ℂ), d3bPointEquiv 0), _; rw [map_zero]; exact hSym)
    -- Analyticity of `trialNineDirectionSystem` at `(0, 0)` (built from `k5PD` of the 9 sampled graphs!)
    have hev_an : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
        (∀ j : Fin 9, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) =>
          R₁.lift.graph q.1 (false, false) (d3bPointEquiv q.2) ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) u ∧
          AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) =>
          R₂.lift.graph q.1 (false, false) (d3bPointEquiv q.2) ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) u) ∧
        (∀ a b : Index, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₁.lift.auxMetric q.1 (d3bPointEquiv q.2) a b) u ∧
          AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₂.lift.auxMetric q.1 (d3bPointEquiv q.2) a b) u ∧
          AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₁.lift.rawMetric q.1 (d3bPointEquiv q.2) a b) u ∧
          AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₂.lift.rawMetric q.1 (d3bPointEquiv q.2) a b) u) ∧
        AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₁.lift.density q.1 (d3bPointEquiv q.2)) u ∧
        AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₂.lift.density q.1 (d3bPointEquiv q.2)) u := by
      have hg := Filter.eventually_all.mpr fun j => (hAn_g1 j).eventually_analyticAt.and (hAn_g2 j).eventually_analyticAt
      have hm := Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
        ((hAn_a1 a b).eventually_analyticAt.and (hAn_a2 a b).eventually_analyticAt).and
          ((hAn_r1 a b).eventually_analyticAt.and (hAn_r2 a b).eventually_analyticAt)
      filter_upwards [hg, hm, hAn_d1.eventually_analyticAt, hAn_d2.eventually_analyticAt] with u h1 h2 h3 h4
      exact ⟨h1, fun a b => ⟨(h2 a b).1.1, (h2 a b).1.2, (h2 a b).2.1, (h2 a b).2.2⟩, h3, h4⟩
    rw [Metric.eventually_nhds_iff_ball] at hev_an
    obtain ⟨η0, hη0, hη0_ok⟩ := hev_an
    have hη0_box : ∀ u ∈ ball (0 : ℂ) η0 ×ˢ ball (0 : Fin 4 → ℂ) η0, u ∈ ball ((0 : ℂ), (0 : Fin 4 → ℂ)) η0 :=
      fun u hu => by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hu.1, Metric.mem_ball.mp hu.2⟩
    have hcov_an1 : ∀ j : Fin 9, ∀ a : Index, AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
        nineGraphCovectors (R₁.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j a) (0, 0) := by
      intro j a
      have h1 := d3b_an_k5PD_joint isOpen_ball hη0 (fun u hu => ((hη0_ok u (hη0_box u hu)).1 j).1) (finProdFinEquiv a) (0, 0)
        ⟨Metric.mem_ball_self hη0, Metric.mem_ball_self hη0⟩
      refine h1.congr ?_
      filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds ⟨Metric.mem_ball_self hη0, Metric.mem_ball_self hη0⟩] with u hu
      have hslice : AnalyticAt ℂ (fun x => R₁.lift.graph u.1 (false, false) x ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (d3bPointEquiv u.2) := by
        have hA := d3b_an_slice_snd (((hη0_ok u (hη0_box u hu)).1 j).1)
        exact (d3b_an_comp_of (d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (d3bPointEquiv u.2)) (by simpa using hA)).congr
          (Eventually.of_forall fun x => by simp)
      exact (d3b_fderiv_point_eq_k5PD hslice a).symm
    have hcov_an2 : ∀ j : Fin 9, ∀ a : Index, AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
        nineGraphCovectors (R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j a) (0, 0) := by
      intro j a
      have h2 := d3b_an_k5PD_joint isOpen_ball hη0 (fun u hu => ((hη0_ok u (hη0_box u hu)).1 j).2) (finProdFinEquiv a) (0, 0)
        ⟨Metric.mem_ball_self hη0, Metric.mem_ball_self hη0⟩
      refine h2.congr ?_
      filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds ⟨Metric.mem_ball_self hη0, Metric.mem_ball_self hη0⟩] with u hu
      have hslice : AnalyticAt ℂ (fun x => R₂.lift.graph u.1 (false, false) x ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (d3bPointEquiv u.2) := by
        have hA := d3b_an_slice_snd (((hη0_ok u (hη0_box u hu)).1 j).2)
        exact (d3b_an_comp_of (d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (d3bPointEquiv u.2)) (by simpa using hA)).congr
          (Eventually.of_forall fun x => by simp)
      exact (d3b_fderiv_point_eq_k5PD hslice a).symm
    have hsys_an : ∀ (is1 : Bool) (r c : Fin 10), AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
        trialNineDirectionSystem (fun ε => if is1 then R₁.lift.graph ε (false, false) else R₂.lift.graph ε (false, false))
          (u.1, d3bPointEquiv u.2) r c) (0, 0) := by
      intro is1 r c
      have hcv : ∀ j s, AnalyticAt ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
          nineSpinEntries (nineGraphCovectors (if is1 then R₁.lift.graph u.1 (false, false) else R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s) (0, 0) := by
        intro j s
        cases is1 with
        | false =>
          fin_cases s
          · exact hcov_an2 j (0, 0)
          · exact hcov_an2 j (1, 0)
          · exact hcov_an2 j (0, 1)
          · exact hcov_an2 j (1, 1)
        | true =>
          fin_cases s
          · exact hcov_an1 j (0, 0)
          · exact hcov_an1 j (1, 0)
          · exact hcov_an1 j (0, 1)
          · exact hcov_an1 j (1, 1)
      exact d3b_an_nineDirectionSystem hcv r c
    have hsys0_eq : ∀ (is1 : Bool),
        trialNineDirectionSystem (fun ε => if is1 then R₁.lift.graph ε (false, false) else R₂.lift.graph ε (false, false)) (0, 0) =
          (nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ) := by
      intro is1
      rw [← (d3b_nineDirectionSystem_flat hNine 0).1]
      unfold trialNineDirectionSystem; congr 1; funext j; congr 1; funext idx
      unfold nineGraphCovectors
      have heq : (fun y => (if is1 then R₁.lift.graph 0 (false, false) else R₂.lift.graph 0 (false, false)) y
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) =ᶠ[𝓝 (0 : MPt)]
          (fun y => ft2FlatScalar (false, false) y ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) := by
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrPt)] with y hy
        cases is1
        · exact ((hFlat y hy).2.2 _ (hgrid_norm j)).2
        · exact ((hFlat y hy).2.2 _ (hgrid_norm j)).1
      rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) heq]
    have hsys1_det0 : (trialNineDirectionSystem (fun ε => R₁.lift.graph ε (false, false)) (0, 0)).det ≠ 0 := by
      have := hsys0_eq true; simp only [↓reduceIte] at this; rw [this]; exact (d3b_nineDirectionSystem_flat hNine 0).2.1
    have hsys2_det0 : (trialNineDirectionSystem (fun ε => R₂.lift.graph ε (false, false)) (0, 0)).det ≠ 0 := by
      have := hsys0_eq false; simp only [Bool.false_eq_true, ↓reduceIte] at this; rw [this]; exact (d3b_nineDirectionSystem_flat hNine 0).2.1
    have hne_all : ∀ᶠ u : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
        (R₁.lift.auxMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧ (R₂.lift.auxMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧
        R₁.lift.density u.1 (d3bPointEquiv u.2) ≠ 0 ∧ R₂.lift.density u.1 (d3bPointEquiv u.2) ≠ 0 ∧
        (R₁.lift.rawMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧ (R₂.lift.rawMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧
        (trialNineDirectionSystem (fun ε => R₁.lift.graph ε (false, false)) (u.1, d3bPointEquiv u.2)).det ≠ 0 ∧
        (trialNineDirectionSystem (fun ε => R₂.lift.graph ε (false, false)) (u.1, d3bPointEquiv u.2)).det ≠ 0 := by
      have e1 := (d3b_an_matrix_det hAn_a1).continuousAt.eventually_ne (by simpa using hdet_a1_0)
      have e2 := (d3b_an_matrix_det hAn_a2).continuousAt.eventually_ne (by simpa using hdet_a2_0)
      have e3 := hAn_d1.continuousAt.eventually_ne (by dsimp only; rw [map_zero, hd1_0]; exact one_ne_zero)
      have e4 := hAn_d2.continuousAt.eventually_ne (by dsimp only; rw [map_zero, hd2_0]; exact one_ne_zero)
      have e5 := (d3b_an_matrix_det hAn_r1).continuousAt.eventually_ne (by simpa [hr1_0] using hdet_a1_0)
      have e6 := (d3b_an_matrix_det hAn_r2).continuousAt.eventually_ne (by simpa [hr2_0] using hdet_a2_0)
      have e7 := (d3b_an_matrix_det (fun r c => by simpa using hsys_an true r c)).continuousAt.eventually_ne (by simpa using hsys1_det0)
      have e8 := (d3b_an_matrix_det (fun r c => by simpa using hsys_an false r c)).continuousAt.eventually_ne (by simpa using hsys2_det0)
      filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8] with u h1 h2 h3 h4 h5 h6 h7 h8
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hcomb := hSym_pt.and hne_all
    rw [Metric.eventually_nhds_iff_ball] at hcomb
    obtain ⟨η1, hη1, hη1_ok⟩ := hcomb
    let r0 := min (min η0 η1) (min rε rPt)
    have hr0 : 0 < r0 := lt_min (lt_min hη0 hη1) (lt_min hrε hrPt)
    have hsub0 : ∀ u ∈ ball (0 : ℂ) r0 ×ˢ ball (0 : Fin 4 → ℂ) r0, u ∈ ball ((0 : ℂ), (0 : Fin 4 → ℂ)) η0 :=
      fun u hu => by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (le_trans (min_le_left _ _) (min_le_left _ _)),
          lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (le_trans (min_le_left _ _) (min_le_left _ _))⟩
    have hsub1 : ∀ u ∈ ball (0 : ℂ) r0 ×ˢ ball (0 : Fin 4 → ℂ) r0, u ∈ ball ((0 : ℂ), (0 : Fin 4 → ℂ)) η1 :=
      fun u hu => by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (le_trans (min_le_left _ _) (min_le_right _ _)),
          lt_of_lt_of_le (Metric.mem_ball.mp hu.2) (le_trans (min_le_left _ _) (min_le_right _ _))⟩
    exact ⟨r0, r0, hr0, hr0, le_trans (min_le_right _ _) (min_le_right _ _),
      fun u hu => hη1_ok u (hsub1 u hu),
      fun j => ⟨fun u hu => ((hη0_ok u (hsub0 u hu)).1 j).1, fun u hu => ((hη0_ok u (hsub0 u hu)).1 j).2⟩,
      fun a b => ⟨fun u hu => ((hη0_ok u (hsub0 u hu)).2.1 a b).1,
        fun u hu => ((hη0_ok u (hsub0 u hu)).2.1 a b).2.1,
        fun u hu => ((hη0_ok u (hsub0 u hu)).2.1 a b).2.2.1,
        fun u hu => ((hη0_ok u (hsub0 u hu)).2.1 a b).2.2.2⟩,
      fun u hu => (hη0_ok u (hsub0 u hu)).2.2.1,
      fun u hu => (hη0_ok u (hsub0 u hu)).2.2.2⟩
  exact hbox_ex

/-- Opaque-variable `jetTrunc` linearity for a `Fin 10` matrix-vector product (avoids `isDefEq`
unfolding `10 × 10` matrix inverses or `nineDirectionSystem`). -/
private theorem d3b_jetTrunc_mulVec_eq
    (hRing : T_6_jet_trunc_ring_hom) {M : ℕ}
    (P : ℂ → Matrix (Fin 10) (Fin 10) ℂ) (v w : ℂ → Fin 10 → ℂ)
    (hP : ∀ r c, AnalyticAt ℂ (fun ε => P ε r c) 0)
    (hv : ∀ r, AnalyticAt ℂ (fun ε => v ε r) 0)
    (hw : ∀ r, AnalyticAt ℂ (fun ε => w ε r) 0)
    (hvw : ∀ r, jetTrunc M (fun ε => v ε r) = jetTrunc M (fun ε => w ε r)) (c : Fin 10) :
    jetTrunc M (fun ε => ∑ r : Fin 10, P ε c r * v ε r) =
      jetTrunc M (fun ε => (P ε).mulVec (w ε) c) := by
  have hjt_sum : ∀ (s : Finset (Fin 10)) (f : Fin 10 → ℂ → ℂ),
      (∀ i ∈ s, AnalyticAt ℂ (f i) 0) →
      jetTrunc M (fun ε => ∑ i ∈ s, f i ε) = ∑ i ∈ s, jetTrunc M (f i) := by
    intro s f hf; classical
    induction s using Finset.induction with
    | empty =>
      simpa using (hRing M (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2 0
    | @insert i t hi ih =>
      have h1 := hf i (Finset.mem_insert_self i t)
      have h2 : AnalyticAt ℂ (fun ε => ∑ k ∈ t, f k ε) 0 :=
        d3b_an_finset_sum t f fun k hk => hf k (Finset.mem_insert_of_mem hk)
      have heq : (fun ε => ∑ k ∈ insert i t, f k ε) = fun ε => f i ε + ∑ k ∈ t, f k ε :=
        funext fun ε => Finset.sum_insert hi
      rw [heq, (hRing M _ _ h1 h2).1, ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)), Finset.sum_insert hi]
  have hL := hjt_sum Finset.univ (fun r ε => P ε c r * v ε r) (fun r _ => d3b_an_mul (hP c r) (hv r))
  have hR := hjt_sum Finset.univ (fun r ε => P ε c r * w ε r) (fun r _ => d3b_an_mul (hP c r) (hw r))
  change jetTrunc M (fun ε => ∑ r : Fin 10, P ε c r * v ε r) =
    jetTrunc M (fun ε => ∑ r : Fin 10, P ε c r * w ε r)
  rw [hL, hR]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(hRing M _ _ (hP c r) (hv r)).2.1, (hRing M _ _ (hP c r) (hw r)).2.1, hvw r]

/-- Opaque-variable `ampTaylorCoeff` comparison for `HighestSpinor.average` of `plusArray` /
`minusArray` (avoids `whnf` unfolding `ActualFullRiemannJets` inside nested sums). -/
private theorem d3b_ampTaylorCoeff_highest_avg_eq
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic) {r l : ℕ}
    (J₁ J₂ : ℂ → HighestCurvature.Jet r)
    (hJ : ∀ (v : Fin r → Index) (a b c d : Index),
      AnalyticAt ℂ (fun ε => J₁ ε v a b c d) 0 ∧
      AnalyticAt ℂ (fun ε => J₂ ε v a b c d) 0 ∧
      ampTaylorCoeff (fun ε => J₁ ε v a b c d) l = ampTaylorCoeff (fun ε => J₂ ε v a b c d) l)
    (isPlus : Bool) (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    ampTaylorCoeff (fun ε => HighestSpinor.average
      ((if isPlus then HighestCurvature.plusArray else HighestCurvature.minusArray) (J₁ ε)) u p) l =
    ampTaylorCoeff (fun ε => HighestSpinor.average
      ((if isPlus then HighestCurvature.plusArray else HighestCurvature.minusArray) (J₂ ε)) u p) l := by
  have hArr : ∀ (u' : HighestSpinor.Slots r → SpinIndex) (p' : Fin r → SpinIndex),
      AnalyticAt ℂ (fun ε => (if isPlus then HighestCurvature.plusArray else HighestCurvature.minusArray) (J₁ ε) u' p') 0 ∧
      AnalyticAt ℂ (fun ε => (if isPlus then HighestCurvature.plusArray else HighestCurvature.minusArray) (J₂ ε) u' p') 0 ∧
      ampTaylorCoeff (fun ε => (if isPlus then HighestCurvature.plusArray else HighestCurvature.minusArray) (J₁ ε) u' p') l =
      ampTaylorCoeff (fun ε => (if isPlus then HighestCurvature.plusArray else HighestCurvature.minusArray) (J₂ ε) u' p') l := by
    intro u' p'
    cases isPlus
    · simp only [Bool.false_eq_true, ↓reduceIte, HighestCurvature.minusArray, OrderZeroCurvature.readMinus]
      have h4 := fun a' b' c' d' => hJ (fun i => (p' i, u' (Sum.inl i)))
        (a', u' (Sum.inr 0)) (b', u' (Sum.inr 1)) (c', u' (Sum.inr 2)) (d', u' (Sum.inr 3))
      have hS1 :=
        d3b_an_finset_sum Finset.univ _ fun a' _ => d3b_an_finset_sum Finset.univ _ fun b' _ =>
        d3b_an_finset_sum Finset.univ _ fun c' _ => d3b_an_finset_sum Finset.univ _ fun d' _ =>
        d3b_an_mul (analyticAt_const (v := epsilonUpper a' b' * epsilonUpper c' d')) (h4 a' b' c' d').1
      have hS2 :=
        d3b_an_finset_sum Finset.univ _ fun a' _ => d3b_an_finset_sum Finset.univ _ fun b' _ =>
        d3b_an_finset_sum Finset.univ _ fun c' _ => d3b_an_finset_sum Finset.univ _ fun d' _ =>
        d3b_an_mul (analyticAt_const (v := epsilonUpper a' b' * epsilonUpper c' d')) (h4 a' b' c' d').2.1
      refine ⟨d3b_an_mul analyticAt_const hS1, d3b_an_mul analyticAt_const hS2, ?_⟩
      rw [d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ hS1 l,
        d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ hS2 l]; congr 1
      rw [d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun a' _ =>
          d3b_an_finset_sum Finset.univ _ fun b' _ => d3b_an_finset_sum Finset.univ _ fun c' _ =>
          d3b_an_finset_sum Finset.univ _ fun d' _ => d3b_an_mul analyticAt_const (h4 a' b' c' d').1) l,
        d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun a' _ =>
          d3b_an_finset_sum Finset.univ _ fun b' _ => d3b_an_finset_sum Finset.univ _ fun c' _ =>
          d3b_an_finset_sum Finset.univ _ fun d' _ => d3b_an_mul analyticAt_const (h4 a' b' c' d').2.1) l]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun b' _ =>
          d3b_an_finset_sum Finset.univ _ fun c' _ => d3b_an_finset_sum Finset.univ _ fun d' _ =>
          d3b_an_mul analyticAt_const (h4 a' b' c' d').1) l,
        d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun b' _ =>
          d3b_an_finset_sum Finset.univ _ fun c' _ => d3b_an_finset_sum Finset.univ _ fun d' _ =>
          d3b_an_mul analyticAt_const (h4 a' b' c' d').2.1) l]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun c' _ =>
          d3b_an_finset_sum Finset.univ _ fun d' _ => d3b_an_mul analyticAt_const (h4 a' b' c' d').1) l,
        d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun c' _ =>
          d3b_an_finset_sum Finset.univ _ fun d' _ => d3b_an_mul analyticAt_const (h4 a' b' c' d').2.1) l]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun d' _ =>
          d3b_an_mul analyticAt_const (h4 a' b' c' d').1) l,
        d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun d' _ =>
          d3b_an_mul analyticAt_const (h4 a' b' c' d').2.1) l]
      refine Finset.sum_congr rfl fun d' _ => ?_
      rw [d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ (h4 a' b' c' d').1 l,
        d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ (h4 a' b' c' d').2.1 l, (h4 a' b' c' d').2.2]
    · simp only [↓reduceIte, HighestCurvature.plusArray, OrderZeroCurvature.readPlus]
      have h4 := fun a' b' c' d' => hJ (fun i => (u' (Sum.inl i), p' i))
        (u' (Sum.inr 0), a') (u' (Sum.inr 1), b') (u' (Sum.inr 2), c') (u' (Sum.inr 3), d')
      have hS1 :=
        d3b_an_finset_sum Finset.univ _ fun a' _ => d3b_an_finset_sum Finset.univ _ fun b' _ =>
        d3b_an_finset_sum Finset.univ _ fun c' _ => d3b_an_finset_sum Finset.univ _ fun d' _ =>
        d3b_an_mul (analyticAt_const (v := epsilonUpper a' b' * epsilonUpper c' d')) (h4 a' b' c' d').1
      have hS2 :=
        d3b_an_finset_sum Finset.univ _ fun a' _ => d3b_an_finset_sum Finset.univ _ fun b' _ =>
        d3b_an_finset_sum Finset.univ _ fun c' _ => d3b_an_finset_sum Finset.univ _ fun d' _ =>
        d3b_an_mul (analyticAt_const (v := epsilonUpper a' b' * epsilonUpper c' d')) (h4 a' b' c' d').2.1
      refine ⟨d3b_an_mul analyticAt_const hS1, d3b_an_mul analyticAt_const hS2, ?_⟩
      rw [d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ hS1 l,
        d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ hS2 l]; congr 1
      rw [d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun a' _ =>
          d3b_an_finset_sum Finset.univ _ fun b' _ => d3b_an_finset_sum Finset.univ _ fun c' _ =>
          d3b_an_finset_sum Finset.univ _ fun d' _ => d3b_an_mul analyticAt_const (h4 a' b' c' d').1) l,
        d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun a' _ =>
          d3b_an_finset_sum Finset.univ _ fun b' _ => d3b_an_finset_sum Finset.univ _ fun c' _ =>
          d3b_an_finset_sum Finset.univ _ fun d' _ => d3b_an_mul analyticAt_const (h4 a' b' c' d').2.1) l]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun b' _ =>
          d3b_an_finset_sum Finset.univ _ fun c' _ => d3b_an_finset_sum Finset.univ _ fun d' _ =>
          d3b_an_mul analyticAt_const (h4 a' b' c' d').1) l,
        d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun b' _ =>
          d3b_an_finset_sum Finset.univ _ fun c' _ => d3b_an_finset_sum Finset.univ _ fun d' _ =>
          d3b_an_mul analyticAt_const (h4 a' b' c' d').2.1) l]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun c' _ =>
          d3b_an_finset_sum Finset.univ _ fun d' _ => d3b_an_mul analyticAt_const (h4 a' b' c' d').1) l,
        d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun c' _ =>
          d3b_an_finset_sum Finset.univ _ fun d' _ => d3b_an_mul analyticAt_const (h4 a' b' c' d').2.1) l]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun d' _ =>
          d3b_an_mul analyticAt_const (h4 a' b' c' d').1) l,
        d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun d' _ =>
          d3b_an_mul analyticAt_const (h4 a' b' c' d').2.1) l]
      refine Finset.sum_congr rfl fun d' _ => ?_
      rw [d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ (h4 a' b' c' d').1 l,
        d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ (h4 a' b' c' d').2.1 l, (h4 a' b' c' d').2.2]
  unfold HighestSpinor.average
  have hS1 : AnalyticAt ℂ (fun ε => ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
      (if isPlus then HighestCurvature.plusArray else HighestCurvature.minusArray) (J₁ ε) (u ∘ ⇑σ) (p ∘ ⇑τ)) 0 :=
    d3b_an_finset_sum Finset.univ _ fun σ _ => d3b_an_finset_sum Finset.univ _ fun τ _ => (hArr (u ∘ ⇑σ) (p ∘ ⇑τ)).1
  have hS2 : AnalyticAt ℂ (fun ε => ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
      (if isPlus then HighestCurvature.plusArray else HighestCurvature.minusArray) (J₂ ε) (u ∘ ⇑σ) (p ∘ ⇑τ)) 0 :=
    d3b_an_finset_sum Finset.univ _ fun σ _ => d3b_an_finset_sum Finset.univ _ fun τ _ => (hArr (u ∘ ⇑σ) (p ∘ ⇑τ)).2.1
  rw [d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ hS1 l,
    d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ hS2 l]; congr 1
  rw [d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun (σ : Equiv.Perm (HighestSpinor.Slots r)) _ =>
      d3b_an_finset_sum Finset.univ _ fun (τ : Equiv.Perm (Fin r)) _ => (hArr (u ∘ ⇑σ) (p ∘ ⇑τ)).1) l,
    d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun (σ : Equiv.Perm (HighestSpinor.Slots r)) _ =>
      d3b_an_finset_sum Finset.univ _ fun (τ : Equiv.Perm (Fin r)) _ => (hArr (u ∘ ⇑σ) (p ∘ ⇑τ)).2.1) l]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun (τ : Equiv.Perm (Fin r)) _ => (hArr (u ∘ ⇑σ) (p ∘ ⇑τ)).1) l,
    d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun (τ : Equiv.Perm (Fin r)) _ => (hArr (u ∘ ⇑σ) (p ∘ ⇑τ)).2.1) l]
  exact Finset.sum_congr rfl fun τ _ => (hArr (u ∘ ⇑σ) (p ∘ ⇑τ)).2.2

/-- Standalone single-stage linear solver: given one readout `(C, R)` and abstract 10×10 matrix
family `S` agreeing with `trialNineDirectionSystem`, `jetTrunc M ((auxMetric · x)⁻¹ a b)` matches
`jetTrunc M (trialUnpack ((S ·)⁻¹ *ᵥ nineTraceRhs) a b)`. Keeping `S` abstract avoids `isDefEq`
unfolding `trialNineDirectionSystem` inside `hjt_sum` / `hRing`. -/
private theorem d3b_clause2_aux_sol_one
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {M : ℕ} (C : GenerationStage M) (R : SourceStageReadout) (rε' : ℝ) (hrε' : 0 < rε')
    (x : MPt) (hx : x ∈ ball (0 : MPt) R.pointRadius)
    (hSR : IsSourceStageReadout C R)
    (S : ℂ → Matrix (Fin 10) (Fin 10) ℂ)
    (hS_eq : ∀ ε : ℂ, S ε = nineDirectionSystem (fun k => nineSpinEntries
      (nineGraphCovectors (R.lift.graph ε (false, false)) x k)))
    (hS_an : ∀ r c : Fin 10, AnalyticAt ℂ (fun ε => S ε r c) 0)
    (hS_det : ∀ ε ∈ ball (0 : ℂ) rε', (S ε).det ≠ 0)
    (hA_anOn : ∀ p q : Index, AnalyticOnNhd ℂ (fun ε => R.lift.auxMetric ε x p q) (ball 0 rε'))
    (hA_det : ∀ ε ∈ ball (0 : ℂ) rε', (R.lift.auxMetric ε x).det ≠ 0)
    (hRaw_sym : ∀ ε ∈ ball (0 : ℂ) rε', ∀ p q : Index,
      R.lift.rawMetric ε x p q = R.lift.rawMetric ε x q p) :
    ∀ a b : Index,
      jetTrunc M (fun ε => (R.lift.auxMetric ε x)⁻¹ a b) =
        jetTrunc M (fun ε => trialUnpack ((S ε)⁻¹.mulVec nineTraceRhs) a b) := by
  intro a b
  let A : ℂ → Matrix Index Index ℂ := fun ε => R.lift.auxMetric ε x
  let B : ℂ → Matrix Index Index ℂ := fun ε => (2 : ℂ)⁻¹ • ((A ε)⁻¹ + (A ε)⁻¹.transpose)
  have hA_an : ∀ p q, AnalyticAt ℂ (fun ε => A ε p q) 0 := fun p q =>
    hA_anOn p q 0 (Metric.mem_ball_self hrε')
  have hAdet0 : (A 0).det ≠ 0 := hA_det 0 (Metric.mem_ball_self hrε')
  have hAinv_an : ∀ p q, AnalyticAt ℂ (fun ε => (A ε)⁻¹ p q) 0 :=
    fun p q => d3b_an_matrix_inv hA_an hAdet0 p q
  have hA_sym : ∀ p q, jetTrunc M (fun ε => A ε p q) = jetTrunc M (fun ε => A ε q p) := by
    intro p q
    have h1 := (hSR.2.2.1.2.2.2.1 x hx).2 p q
    have h2 := (hSR.2.2.1.2.2.2.1 x hx).2 q p
    dsimp only [A]; rw [h1, h2]
    apply (hBasic M).2.2.2.2.2; intro l hl
    rw [hTrunc M _ l, hTrunc M _ l]; simp only [hl, ↓reduceIte]
    exact d3b_ampTaylorCoeff_congr_eq
      (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε'))
        fun ε hε => by rw [hRaw_sym ε hε p q]) l
  have hAinv_sym : ∀ p q, jetTrunc M (fun ε => (A ε)⁻¹ p q) = jetTrunc M (fun ε => (A ε)⁻¹ q p) := by
    have hsub_tr : ∀ p q, jetTrunc M (fun ε => (A ε)⁻¹ p q) = jetTrunc M (fun ε => ((A ε).transpose)⁻¹ p q) := by
      let M1 : ℂ × (Fin 0 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun u =>
        Matrix.of fun i j => A u.1 (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
      let M2 : ℂ × (Fin 0 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun u =>
        Matrix.of fun i j => A u.1 (finProdFinEquiv.symm j) (finProdFinEquiv.symm i)
      have hA0_sym : ∀ p q, A 0 p q = A 0 q p := fun p q => by
        have h := congrArg (fun u => jetCoeff M u 0) (hA_sym p q)
        rw [hTrunc M _ 0, hTrunc M _ 0] at h; simpa [ampTaylorCoeff] using h
      have hMinv := (hEng.1 0 Finset.univ Set.univ rε' M 0 isOpen_univ hrε').2.2 4 M1 M2
        (fun i j u hu => d3b_an_comp_of analyticAt_fst (hA_anOn _ _ u.1 hu.1))
        (fun i j u hu => d3b_an_comp_of analyticAt_fst (hA_anOn _ _ u.1 hu.1))
        (fun _ _ => ⟨(d3b_matrix_inv_reindex _ hAdet0).1, by ext i j; simp [M1, M2, hA0_sym]⟩)
        (fun i j l hl => by
          refine (hId 0 Finset.univ Set.univ isOpen_univ).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero isOpen_univ _) fun _ _ => ?_
          dsimp only [M1, M2, Matrix.of_apply]
          rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic (hA_an _ _) (hA_an _ _) l]
          have h := congrArg (fun u => jetCoeff M u l) (hA_sym (finProdFinEquiv.symm i) (finProdFinEquiv.symm j))
          rw [hTrunc M _ l, hTrunc M _ l] at h; simp only [hl, ↓reduceIte] at h
          simp [h])
      intro p q
      apply (hBasic M).2.2.2.2.2; intro l hl
      rw [hTrunc M _ l, hTrunc M _ l]; simp only [hl, ↓reduceIte]
      have h0 := (hId 0 Finset.univ Set.univ isOpen_univ).2.2.2.2.2.1 0 _
        (hMinv (finProdFinEquiv p) (finProdFinEquiv q) l hl) Fin.elim0 (Set.mem_univ _) (fun k _ => Fin.elim0 k)
      have heq_m1 : (fun ε => (A ε)⁻¹ p q) =ᶠ[𝓝 (0 : ℂ)] (fun ε => (M1 (ε, Fin.elim0))⁻¹ (finProdFinEquiv p) (finProdFinEquiv q)) :=
        Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε')) fun ε hε =>
          (d3b_matrix_inv_reindex _ (hA_det ε hε)).2 p q
      have heq_m2 : (fun ε => ((A ε).transpose)⁻¹ p q) =ᶠ[𝓝 (0 : ℂ)]
          (fun ε => (M2 (ε, Fin.elim0))⁻¹ (finProdFinEquiv p) (finProdFinEquiv q)) :=
        Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε')) fun ε hε =>
          (d3b_matrix_inv_reindex (A ε).transpose (by rw [Matrix.det_transpose]; exact hA_det ε hε)).2 p q
      have hA1' : AnalyticAt ℂ (fun ε => (M1 (ε, Fin.elim0))⁻¹ (finProdFinEquiv p) (finProdFinEquiv q)) 0 :=
        (hAinv_an p q).congr heq_m1
      have hA2' : AnalyticAt ℂ (fun ε => (M2 (ε, Fin.elim0))⁻¹ (finProdFinEquiv p) (finProdFinEquiv q)) 0 :=
        (d3b_an_matrix_inv (fun r s => hA_an s r) (by change (A 0).transpose.det ≠ 0; rw [Matrix.det_transpose]; exact hAdet0) p q).congr heq_m2
      rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1' hA2' l] at h0
      rw [d3b_ampTaylorCoeff_congr_eq heq_m1 l, d3b_ampTaylorCoeff_congr_eq heq_m2 l]
      exact sub_eq_zero.mp h0
    intro p q
    rw [hsub_tr p q]
    apply (hBasic M).2.2.2.2.2; intro l hl
    rw [hTrunc M _ l, hTrunc M _ l]; simp only [hl, ↓reduceIte]
    refine d3b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε')) fun ε hε => ?_) l
    have htr : ((A ε).transpose)⁻¹ = ((A ε)⁻¹).transpose := by
      have h1 : (A ε).transpose * ((A ε)⁻¹).transpose = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hA_det ε hε)), Matrix.transpose_one]
      have h2 := congrArg (fun X => ((A ε).transpose)⁻¹ * X) h1
      have htd : ((A ε).transpose).det ≠ 0 := by rw [Matrix.det_transpose]; exact hA_det ε hε
      rw [Matrix.mul_one, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr htd), Matrix.one_mul] at h2
      exact h2.symm
    rw [htr, Matrix.transpose_apply]
  have hBA_eq : ∀ p q, jetTrunc M (fun ε => B ε p q) = jetTrunc M (fun ε => (A ε)⁻¹ p q) := by
    intro p q
    have h1 : (fun ε => B ε p q) = (fun ε => (2 : ℂ)⁻¹ * ((A ε)⁻¹ p q + (A ε)⁻¹ q p)) :=
      funext fun ε => by simp [B, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]; ring
    rw [h1, (hRing M _ _ (analyticAt_const (v := (2 : ℂ)⁻¹)) (d3b_an_add (hAinv_an p q) (hAinv_an q p))).2.1,
      (hRing M _ _ (analyticAt_const (v := (2 : ℂ)⁻¹)) (d3b_an_add (hAinv_an p q) (hAinv_an q p))).2.2 (2 : ℂ)⁻¹,
      (hRing M _ _ (hAinv_an p q) (hAinv_an q p)).1, ← hAinv_sym p q]
    have h2 : algebraMap ℂ (JetAlgebra M) (2 : ℂ)⁻¹ * (jetTrunc M (fun ε => (A ε)⁻¹ p q) + jetTrunc M (fun ε => (A ε)⁻¹ p q)) =
        (algebraMap ℂ (JetAlgebra M) ((2 : ℂ)⁻¹ * 2)) * jetTrunc M (fun ε => (A ε)⁻¹ p q) := by
      rw [map_mul, map_ofNat]; ring
    rw [h2]; norm_num
  have hS_det0 : (S 0).det ≠ 0 := hS_det 0 (Metric.mem_ball_self hrε')
  have hSinv_an : ∀ r c, AnalyticAt ℂ (fun ε => (S ε)⁻¹ r c) 0 :=
    fun r c => d3b_an_matrix_inv hS_an hS_det0 r c
  have hB_an : ∀ p q, AnalyticAt ℂ (fun ε => B ε p q) 0 := fun p q =>
    d3b_an_mul analyticAt_const (d3b_an_add (hAinv_an p q) (hAinv_an q p))
  have hB_sym : ∀ ε p q, B ε p q = B ε q p := fun ε p q => by
    simp [B, Matrix.smul_apply, smul_eq_mul, add_comm]
  have hSB_eq : ∀ r : Fin 10, jetTrunc M (fun ε => (S ε).mulVec (nineInverseEntries (B ε)) r) =
      jetTrunc M (fun _ => nineTraceRhs r) := by
    intro r
    refine Fin.lastCases ?_ (fun j => ?_) r
    · have hrew : ∀ ε, (S ε).mulVec (nineInverseEntries (B ε)) (Fin.last 9) =
          ∑ p : Index, ∑ q : Index, FixedTangent.metric p q * (A ε)⁻¹ p q := by
        intro ε
        have hm := (d3b_nineDirectionSystem_mulVec_sym
          (nineGraphCovectors (R.lift.graph ε (false, false)) x) (B ε) (hB_sym ε)).2
        rw [hS_eq ε, hm]
        have hsym_sum : (∑ p : Index, ∑ q : Index, FixedTangent.metric p q * (A ε)⁻¹ q p) =
            ∑ p : Index, ∑ q : Index, FixedTangent.metric p q * (A ε)⁻¹ p q := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [FixedTangent.metric_symmetric]
        have hB_exp : (∑ p : Index, ∑ q : Index, FixedTangent.metric p q * B ε p q) =
            (2 : ℂ)⁻¹ * ((∑ p : Index, ∑ q : Index, FixedTangent.metric p q * (A ε)⁻¹ p q) +
              (∑ p : Index, ∑ q : Index, FixedTangent.metric p q * (A ε)⁻¹ q p)) := by
          simp only [B, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
        rw [hB_exp, hsym_sum]; ring
      simp_rw [hrew, nineTraceRhs, Fin.lastCases_last]
      exact (hSR.2.2.1.2.1 x hx).2.1
    · have hrew : ∀ ε, (S ε).mulVec (nineInverseEntries (B ε)) j.castSucc =
          dotProduct (nineGraphCovectors (R.lift.graph ε (false, false)) x j)
            (((A ε)⁻¹).mulVec (nineGraphCovectors (R.lift.graph ε (false, false)) x j)) := by
        intro ε
        have hm := (d3b_nineDirectionSystem_mulVec_sym
          (nineGraphCovectors (R.lift.graph ε (false, false)) x) (B ε) (hB_sym ε)).1 j
        rw [hS_eq ε, hm]
        let ell := nineGraphCovectors (R.lift.graph ε (false, false)) x j
        have hsym_q : (∑ p : Index, ∑ q : Index, ell p * (A ε)⁻¹ q p * ell q) =
            ∑ p : Index, ∑ q : Index, ell p * (A ε)⁻¹ p q * ell q := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
        have h1 : dotProduct ell ((B ε).mulVec ell) =
            (2 : ℂ)⁻¹ * ((∑ p : Index, ∑ q : Index, ell p * (A ε)⁻¹ p q * ell q) +
              (∑ p : Index, ∑ q : Index, ell p * (A ε)⁻¹ q p * ell q)) := by
          simp only [dotProduct, Matrix.mulVec, B, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
            smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
        have h2 : dotProduct ell (((A ε)⁻¹).mulVec ell) =
            ∑ p : Index, ∑ q : Index, ell p * (A ε)⁻¹ p q * ell q := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
        rw [h1, hsym_q, h2]; ring
      simp_rw [hrew, nineTraceRhs, Fin.lastCases_castSucc]
      have hmem_u : (nineDirectionGrid (K := ℂ) j).1 ∈ ({-1, 0, 1} : Set ℂ) ∧
          (nineDirectionGrid (K := ℂ) j).2 ∈ ({-1, 0, 1} : Set ℂ) := by
        fin_cases j <;> simp [nineDirectionGrid]
      have hz0 : jetTrunc M (fun _ => (0 : ℂ)) = 0 := by
        rw [(hRing M (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2 0, map_zero]
      rw [hz0]
      exact (hSR.2.2.1.2.1 x hx).2.2 _ _ hmem_u.1 hmem_u.2
  have hvec_eq : ∀ c : Fin 10, jetTrunc M (fun ε => nineInverseEntries (B ε) c) =
      jetTrunc M (fun ε => ((S ε)⁻¹.mulVec nineTraceRhs) c) := by
    intro c
    have hident : (fun ε => nineInverseEntries (B ε) c) =ᶠ[𝓝 (0 : ℂ)]
        (fun ε => ∑ r : Fin 10, (S ε)⁻¹ c r * (S ε).mulVec (nineInverseEntries (B ε)) r) := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrε')] with ε hε
      have hmul := congrFun (Matrix.mulVec_mulVec (nineInverseEntries (B ε)) (S ε)⁻¹ (S ε)) c
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hS_det ε hε)), Matrix.one_mulVec] at hmul
      simpa [Matrix.mulVec, dotProduct] using hmul.symm
    have hjt_congr : ∀ {f1 f2 : ℂ → ℂ}, f1 =ᶠ[𝓝 (0 : ℂ)] f2 → jetTrunc M f1 = jetTrunc M f2 := by
      intro f1 f2 hf; apply (hBasic M).2.2.2.2.2; intro l hl
      rw [hTrunc M _ l, hTrunc M _ l]; simp only [hl, ↓reduceIte]; exact d3b_ampTaylorCoeff_congr_eq hf l
    have hB9_an : ∀ r : Fin 10, AnalyticAt ℂ (fun ε => nineInverseEntries (B ε) r) 0 := by
      intro r; fin_cases r <;> exact hB_an _ _
    have hSB_an : ∀ r : Fin 10, AnalyticAt ℂ (fun ε => (S ε).mulVec (nineInverseEntries (B ε)) r) 0 :=
      fun r => d3b_an_finset_sum Finset.univ (fun k ε => S ε r k * nineInverseEntries (B ε) k)
        fun k _ => d3b_an_mul (hS_an r k) (hB9_an k)
    rw [hjt_congr hident]
    exact d3b_jetTrunc_mulVec_eq hRing (fun ε => (S ε)⁻¹)
      (fun ε => (S ε).mulVec (nineInverseEntries (B ε))) (fun _ => nineTraceRhs)
      hSinv_an hSB_an (fun _ => analyticAt_const) hSB_eq c
  rw [← hBA_eq a b]
  have hunpack : ∀ ε, B ε a b = trialUnpack (nineInverseEntries (B ε)) a b := by
    intro ε
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [trialUnpack, trialMetricSpinIndex, nineInverseEntries, hB_sym ε]
  simp_rw [hunpack]
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simpa [trialUnpack, trialMetricSpinIndex] using hvec_eq _

/-- Part 2 of Clause 2: invert the 9-direction linear system to deduce `auxMetric` flatness and jet agreement. -/
private theorem d3b_clause2_auxMetric
    (_hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    (hNine : T_5_2_nine_grid_right_inverse)
    {M d : ℕ} (C₁ C₂ : GenerationStage M) (R₁ R₂ : SourceStageReadout) (rPt R' rε' rPt' : ℝ)
    (hR' : 1 < R')
    (hrPt_le : rPt ≤ min R₁.pointRadius R₂.pointRadius)
    (hSR₁ : IsSourceStageReadout C₁ R₁) (hSR₂ : IsSourceStageReadout C₂ R₂)
    (hFlat : ∀ x ∈ ball (0 : MPt) rPt,
      R₁.lift.density 0 x = 1 ∧ R₂.lift.density 0 x = 1 ∧
      ∀ q : K5Dir, ‖q‖ < R' →
        R₁.lift.graph 0 (false, false) x q = ft2FlatScalar (false, false) x q ∧
        R₂.lift.graph 0 (false, false) x q = ft2FlatScalar (false, false) x q)
    (hGrJet : ∀ l ≤ M,
      (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
        R₁.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5] -
        R₂.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5]) l) ∈
      k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6))
        {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧
          ‖w 4‖ < R' ∧ ‖w 5‖ < R'} (d + 3 + 1))
    (hrε' : 0 < rε') (_hrPt' : 0 < rPt') (hrPt'_le : rPt' ≤ rPt)
    (hBoxOk : ∀ u ∈ ball (0 : ℂ) rε' ×ˢ ball (0 : Fin 4 → ℂ) rPt',
      (∀ a b : Index, R₁.lift.rawMetric u.1 (d3bPointEquiv u.2) a b = R₁.lift.rawMetric u.1 (d3bPointEquiv u.2) b a ∧
        R₂.lift.rawMetric u.1 (d3bPointEquiv u.2) a b = R₂.lift.rawMetric u.1 (d3bPointEquiv u.2) b a) ∧
      (R₁.lift.auxMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧ (R₂.lift.auxMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧
      R₁.lift.density u.1 (d3bPointEquiv u.2) ≠ 0 ∧ R₂.lift.density u.1 (d3bPointEquiv u.2) ≠ 0 ∧
      (R₁.lift.rawMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧ (R₂.lift.rawMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧
      (trialNineDirectionSystem (fun ε => R₁.lift.graph ε (false, false)) (u.1, d3bPointEquiv u.2)).det ≠ 0 ∧
      (trialNineDirectionSystem (fun ε => R₂.lift.graph ε (false, false)) (u.1, d3bPointEquiv u.2)).det ≠ 0)
    (hG9An : ∀ j : Fin 9,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
        R₁.lift.graph u.1 (false, false) (d3bPointEquiv u.2) ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2])
        (ball 0 rε' ×ˢ ball 0 rPt') ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
        R₂.lift.graph u.1 (false, false) (d3bPointEquiv u.2) ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2])
        (ball 0 rε' ×ˢ ball 0 rPt'))
    (hMetAn : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₁.lift.auxMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε' ×ˢ ball 0 rPt') ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₂.lift.auxMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε' ×ˢ ball 0 rPt') ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₁.lift.rawMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε' ×ˢ ball 0 rPt') ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₂.lift.rawMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε' ×ˢ ball 0 rPt')) :
    (∀ y ∈ ball (0 : Fin 4 → ℂ) rPt',
      R₁.lift.auxMetric 0 (d3bPointEquiv y) = FixedTangent.metric ∧
      R₂.lift.auxMetric 0 (d3bPointEquiv y) = FixedTangent.metric) ∧
    (∀ a b : Index, D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt') M (d + 2)
      (fun u => R₁.lift.auxMetric u.1 (d3bPointEquiv u.2) a b)
      (fun u => R₂.lift.auxMetric u.1 (d3bPointEquiv u.2) a b)) := by
  have hgrid_norm : ∀ j : Fin 9, ‖(![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ < R' := by
    intro j
    have hle1 : ‖(![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro s; fin_cases j <;> fin_cases s <;> simp [nineDirectionGrid]
    exact lt_of_le_of_lt hle1 hR'
  let U4 : Set (Fin 4 → ℂ) := ball 0 rPt'
  have hU4 : IsOpen U4 := isOpen_ball
  -- Pull back `hGrJet` to each of the 9 grid points on `U4` (`D3bJetEq Finset.univ U4 M (d + 3)`),
  -- then take `k5PD` (`D3bJetEq Finset.univ U4 M (d + 2)`) to get the 10×10 systems `S₁, S₂`!
  let S₁ : ℂ × (Fin 4 → ℂ) → Matrix (Fin 10) (Fin 10) ℂ := fun u =>
    trialNineDirectionSystem (fun ε => R₁.lift.graph ε (false, false)) (u.1, d3bPointEquiv u.2)
  let S₂ : ℂ × (Fin 4 → ℂ) → Matrix (Fin 10) (Fin 10) ℂ := fun u =>
    trialNineDirectionSystem (fun ε => R₂.lift.graph ε (false, false)) (u.1, d3bPointEquiv u.2)
  have hG9Jet : ∀ j : Fin 9, D3bJetEq Finset.univ U4 M (d + 3)
      (fun u => R₁.lift.graph u.1 (false, false) (d3bPointEquiv u.2) ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2])
      (fun u => R₂.lift.graph u.1 (false, false) (d3bPointEquiv u.2) ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) := by
    intro j l hl
    let qj : K5Dir := ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]
    let U6 : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}
    have hU6 : IsOpen U6 := by
      have h1 : IsOpen {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt} := by
        have : {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt} =
            ⋂ k : Fin 4, {w : Fin 6 → ℂ | ‖w (Fin.castAdd 2 k)‖ < rPt} := by ext w; simp
        rw [this]; exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
      exact h1.inter ((isOpen_lt (continuous_norm.comp (continuous_apply (4 : Fin 6))) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_apply (5 : Fin 6))) continuous_const))
    have hq0 : ‖qj 0‖ < R' := lt_of_le_of_lt (norm_le_pi_norm qj 0) (hgrid_norm j)
    have hq1 : ‖qj 1‖ < R' := lt_of_le_of_lt (norm_le_pi_norm qj 1) (hgrid_norm j)
    have hpb := hEng.2.2.1.1 4 6 Finset.univ {0, 1, 2, 3} U4 U6
      (fun y => Fin.append y qj) (d + 3 + 1) _ hU4 hU6
      (fun k => Fin.addCases (m := 4) (n := 2) (fun a => fun y _ => by simpa [Fin.append_left] using d3b_an_proj a y)
        (fun b => fun _ _ => by simp [Fin.append_right]; exact analyticAt_const) k)
      (fun y hy => ⟨fun k => by
          dsimp only; rw [Fin.append_left]
          exact lt_of_lt_of_le (lt_of_le_of_lt (norm_le_pi_norm y k) (by simpa [U4, Metric.mem_ball] using hy)) hrPt'_le,
        by dsimp only; rw [d3b_append_4]; exact hq0,
        by dsimp only; rw [d3b_append_5]; exact hq1⟩)
      (fun y _ hy0 k hk => by
        have hklt : (k : ℕ) < 4 := by fin_cases k <;> simp at hk ⊢
        have hkeq : k = Fin.castAdd 2 ⟨k.val, hklt⟩ := Fin.ext rfl
        rw [hkeq, Fin.append_left]; exact hy0 _ (Finset.mem_univ _))
      (hGrJet l hl)
    refine (hId 4 Finset.univ U4 hU4).2.2.2.2.2.2.2.2.2.1 _ _ _ hpb fun y _ => ?_
    congr 1; funext ε
    have hq4 : (![Fin.append y qj 4, Fin.append y qj 5] : K5Dir) = qj := by
      ext s; fin_cases s
      · exact d3b_append_4 y qj
      · exact d3b_append_5 y qj
    have hx4 : (fun idx : Index => Fin.append y qj (Fin.castAdd 2 (finProdFinEquiv idx))) = d3bPointEquiv y := by
      ext idx; rw [Fin.append_left]; rfl
    simp only [hq4, hx4]; rfl
  -- Covectors `nineGraphCovectors` have `AnalyticOnNhd` and `D3bJetEq ... M (d + 2)`!
  have hCov : ∀ j : Fin 9, ∀ a : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => nineGraphCovectors (R₁.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j a) (ball 0 rε' ×ˢ U4) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => nineGraphCovectors (R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j a) (ball 0 rε' ×ˢ U4) ∧
      D3bJetEq Finset.univ U4 M (d + 2)
        (fun u => nineGraphCovectors (R₁.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j a)
        (fun u => nineGraphCovectors (R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j a) := by
    intro j a
    have hpd1 := d3b_an_k5PD_joint hU4 hrε' (hG9An j).1 (finProdFinEquiv a)
    have hpd2 := d3b_an_k5PD_joint hU4 hrε' (hG9An j).2 (finProdFinEquiv a)
    have hpdJ := (hEng.2.1 4 Finset.univ U4 rε' M (d + 3) _ _ hU4 hrε' (hG9An j).1 (hG9An j).2 (hG9Jet j)).2 (by omega) (finProdFinEquiv a)
    have heq1 : ∀ u ∈ ball (0 : ℂ) rε' ×ˢ U4,
        nineGraphCovectors (R₁.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j a =
          k5PD (finProdFinEquiv a) (fun w => R₁.lift.graph u.1 (false, false) (d3bPointEquiv w) ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) u.2 := by
      intro u hu
      have hslice : AnalyticAt ℂ (fun x => R₁.lift.graph u.1 (false, false) x ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (d3bPointEquiv u.2) := by
        have hA := d3b_an_slice_snd ((hG9An j).1 u hu)
        exact (d3b_an_comp_of (d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (d3bPointEquiv u.2)) (by simpa using hA)).congr
          (Eventually.of_forall fun x => by simp)
      exact d3b_fderiv_point_eq_k5PD hslice a
    have heq2 : ∀ u ∈ ball (0 : ℂ) rε' ×ˢ U4,
        nineGraphCovectors (R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j a =
          k5PD (finProdFinEquiv a) (fun w => R₂.lift.graph u.1 (false, false) (d3bPointEquiv w) ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) u.2 := by
      intro u hu
      have hslice : AnalyticAt ℂ (fun x => R₂.lift.graph u.1 (false, false) x ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (d3bPointEquiv u.2) := by
        have hA := d3b_an_slice_snd ((hG9An j).2 u hu)
        exact (d3b_an_comp_of (d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (d3bPointEquiv u.2)) (by simpa using hA)).congr
          (Eventually.of_forall fun x => by simp)
      exact d3b_fderiv_point_eq_k5PD hslice a
    refine ⟨fun u hu => (hpd1 u hu).congr (Filter.Eventually.mono ((isOpen_ball.prod hU4).mem_nhds hu) fun q hq => (heq1 q hq).symm),
      fun u hu => (hpd2 u hu).congr (Filter.Eventually.mono ((isOpen_ball.prod hU4).mem_nhds hu) fun q hq => (heq2 q hq).symm),
      fun l hl => (hId 4 Finset.univ U4 hU4).2.2.2.2.2.2.2.2.2.1 _ _ _ (by simpa using hpdJ l hl) fun y hy => ?_⟩
    exact d3b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε'))
      fun ε hε => by dsimp only; rw [heq1 (ε, y) ⟨hε, hy⟩, heq2 (ε, y) ⟨hε, hy⟩]) l
  -- Entries of `S₁, S₂` have `AnalyticOnNhd` and `D3bJetEq ... M (d + 2)`, and match at `ε = 0`!
  have hS_an_jet : ∀ r c : Fin 10,
      AnalyticOnNhd ℂ (fun u => S₁ u r c) (ball 0 rε' ×ˢ U4) ∧
      AnalyticOnNhd ℂ (fun u => S₂ u r c) (ball 0 rε' ×ˢ U4) ∧
      D3bJetEq Finset.univ U4 M (d + 2) (fun u => S₁ u r c) (fun u => S₂ u r c) := by
    have hsp : ∀ j : Fin 9, ∀ s : Fin 4,
        AnalyticOnNhd ℂ (fun u => nineSpinEntries (nineGraphCovectors (R₁.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s) (ball 0 rε' ×ˢ U4) ∧
        AnalyticOnNhd ℂ (fun u => nineSpinEntries (nineGraphCovectors (R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s) (ball 0 rε' ×ˢ U4) ∧
        D3bJetEq Finset.univ U4 M (d + 2)
          (fun u => nineSpinEntries (nineGraphCovectors (R₁.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s)
          (fun u => nineSpinEntries (nineGraphCovectors (R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s) := by
      intro j s; fin_cases s <;> exact hCov j _
    have hqrow : ∀ j : Fin 9, ∀ c : Fin 10,
        AnalyticOnNhd ℂ (fun u => nineQuadRow (nineSpinEntries (nineGraphCovectors (R₁.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j)) c) (ball 0 rε' ×ˢ U4) ∧
        AnalyticOnNhd ℂ (fun u => nineQuadRow (nineSpinEntries (nineGraphCovectors (R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j)) c) (ball 0 rε' ×ˢ U4) ∧
        D3bJetEq Finset.univ U4 M (d + 2)
          (fun u => nineQuadRow (nineSpinEntries (nineGraphCovectors (R₁.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j)) c)
          (fun u => nineQuadRow (nineSpinEntries (nineGraphCovectors (R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j)) c) := by
      intro j c
      have hpair : ∀ s1 s2 : Fin 4,
          AnalyticOnNhd ℂ (fun u => nineSpinEntries (nineGraphCovectors (R₁.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s1 *
            nineSpinEntries (nineGraphCovectors (R₁.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s2) (ball 0 rε' ×ˢ U4) ∧
          AnalyticOnNhd ℂ (fun u => nineSpinEntries (nineGraphCovectors (R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s1 *
            nineSpinEntries (nineGraphCovectors (R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s2) (ball 0 rε' ×ˢ U4) ∧
          D3bJetEq Finset.univ U4 M (d + 2)
            (fun u => nineSpinEntries (nineGraphCovectors (R₁.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s1 *
              nineSpinEntries (nineGraphCovectors (R₁.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s2)
            (fun u => nineSpinEntries (nineGraphCovectors (R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s1 *
              nineSpinEntries (nineGraphCovectors (R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s2) :=
        fun s1 s2 => ⟨fun u hu => d3b_an_mul ((hsp j s1).1 u hu) ((hsp j s2).1 u hu),
          fun u hu => d3b_an_mul ((hsp j s1).2.1 u hu) ((hsp j s2).2.1 u hu),
          ((hEng.1 4 Finset.univ U4 rε' M (d + 2) hU4 hrε').1 _ _ _ _
            (hsp j s1).1 (hsp j s1).2.1 (hsp j s2).1 (hsp j s2).2.1 (hsp j s1).2.2 (hsp j s2).2.2).2.2⟩
      have h2pair : ∀ s1 s2 : Fin 4,
          AnalyticOnNhd ℂ (fun u => 2 * nineSpinEntries (nineGraphCovectors (R₁.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s1 *
            nineSpinEntries (nineGraphCovectors (R₁.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s2) (ball 0 rε' ×ˢ U4) ∧
          AnalyticOnNhd ℂ (fun u => 2 * nineSpinEntries (nineGraphCovectors (R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s1 *
            nineSpinEntries (nineGraphCovectors (R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s2) (ball 0 rε' ×ˢ U4) ∧
          D3bJetEq Finset.univ U4 M (d + 2)
            (fun u => 2 * nineSpinEntries (nineGraphCovectors (R₁.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s1 *
              nineSpinEntries (nineGraphCovectors (R₁.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s2)
            (fun u => 2 * nineSpinEntries (nineGraphCovectors (R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s1 *
              nineSpinEntries (nineGraphCovectors (R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j) s2) := by
        intro s1 s2
        have hp := hpair s1 s2
        have h2 := ((hEng.1 4 Finset.univ U4 rε' M (d + 2) hU4 hrε').1
          (fun _ => (2 : ℂ)) (fun _ => (2 : ℂ)) _ _
          analyticOnNhd_const analyticOnNhd_const hp.1 hp.2.1
          (fun l _ => by simpa [ampTaylorCoeff] using d3b_ideal_zero hU4 (d + 2 + 1)) hp.2.2).2.2
        refine ⟨fun u hu => d3b_an_mul (d3b_an_mul analyticAt_const ((hsp j s1).1 u hu)) ((hsp j s2).1 u hu),
          fun u hu => d3b_an_mul (d3b_an_mul analyticAt_const ((hsp j s1).2.1 u hu)) ((hsp j s2).2.1 u hu),
          fun l hl => (hId 4 Finset.univ U4 hU4).2.2.2.2.2.2.2.2.2.1 _ _ _ (h2 l hl) fun y _ => ?_⟩
        congr 1; funext ε; ring
      fin_cases c <;>
        simp only [nineQuadRow]
      all_goals first | exact hpair _ _ | exact h2pair _ _
    intro r c
    refine Fin.lastCases ?_ (fun j => ?_) r
    · refine ⟨analyticOnNhd_const, analyticOnNhd_const, fun l _ => ?_⟩
      refine (hId 4 Finset.univ U4 hU4).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero hU4 _) fun y _ => ?_
      simp [S₁, S₂, trialNineDirectionSystem, nineDirectionSystem, ampTaylorCoeff]
    · have hr1 : ∀ u, S₁ u j.castSucc c = nineQuadRow (nineSpinEntries (nineGraphCovectors (R₁.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j)) c := by
        intro u; fin_cases j <;> rfl
      have hr2 : ∀ u, S₂ u j.castSucc c = nineQuadRow (nineSpinEntries (nineGraphCovectors (R₂.lift.graph u.1 (false, false)) (d3bPointEquiv u.2) j)) c := by
        intro u; fin_cases j <;> rfl
      simp_rw [hr1, hr2]; exact hqrow j c
  have hS0 : ∀ y ∈ U4, S₁ (0, y) = (nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ) ∧
      S₂ (0, y) = (nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ) := by
    intro y hy
    have hyPt : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
      rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
      exact lt_of_lt_of_le (by simpa [U4, Metric.mem_ball] using hy) hrPt'_le
    have hmk : ∀ (is1 : Bool),
        (if is1 then S₁ (0, y) else S₂ (0, y)) = (nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ) := by
      intro is1
      rw [← (d3b_nineDirectionSystem_flat hNine (d3bPointEquiv y)).1]
      have hrew : (if is1 then S₁ (0, y) else S₂ (0, y)) =
          nineDirectionSystem (fun j => nineSpinEntries (nineGraphCovectors
            (if is1 then R₁.lift.graph 0 (false, false) else R₂.lift.graph 0 (false, false)) (d3bPointEquiv y) j)) := by
        cases is1 <;> rfl
      rw [hrew]; congr 1; funext j; congr 1; funext idx
      unfold nineGraphCovectors
      have heq : (fun x => (if is1 then R₁.lift.graph 0 (false, false) else R₂.lift.graph 0 (false, false)) x
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) =ᶠ[𝓝 (d3bPointEquiv y)]
          (fun x => ft2FlatScalar (false, false) x ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) := by
        filter_upwards [isOpen_ball.mem_nhds hyPt] with x hx
        cases is1
        · exact ((hFlat x hx).2.2 _ (hgrid_norm j)).2
        · exact ((hFlat x hx).2.2 _ (hgrid_norm j)).1
      rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) heq]
    exact ⟨by simpa using hmk true, by simpa using hmk false⟩
  -- Invert `S₁, S₂` via Engine Clause 1 → `(S₁⁻¹ * nineTraceRhs)` vs `(S₂⁻¹ * nineTraceRhs)` has `D3bJetEq ... M (d + 2)`!
  have hSinv_jet := (hEng.1 4 Finset.univ U4 rε' M (d + 2) hU4 hrε').2.2 10 S₁ S₂
    (fun r c => (hS_an_jet r c).1) (fun r c => (hS_an_jet r c).2.1)
    (fun y hy => ⟨by rw [(hS0 y hy).1]; exact (d3b_nineDirectionSystem_flat hNine 0).2.1,
      by rw [(hS0 y hy).1, (hS0 y hy).2]⟩)
    (fun r c => (hS_an_jet r c).2.2)
  -- Relate `auxMetric_k` to `trialUnpack (S_k⁻¹ * nineTraceRhs)` modulo `ε^(M+1)`!
  have hAux_eq_sol : ∀ (is1 : Bool) (y : Fin 4 → ℂ), y ∈ U4 → ∀ a b : Index,
      jetTrunc M (fun ε => ((if is1 then R₁.lift.auxMetric else R₂.lift.auxMetric) ε (d3bPointEquiv y))⁻¹ a b) =
      jetTrunc M (fun ε => trialUnpack (((if is1 then S₁ else S₂) (ε, y))⁻¹.mulVec nineTraceRhs) a b) := by
    intro is1 y hy a b
    have hyPt : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
      rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
      exact lt_of_lt_of_le (by simpa [U4, Metric.mem_ball] using hy) hrPt'_le
    cases is1
    · exact d3b_clause2_aux_sol_one hEng hId hTrunc hRing hBasic C₂ R₂ rε' hrε'
        (d3bPointEquiv y) (Metric.ball_subset_ball (le_trans hrPt_le (min_le_right _ _)) hyPt) hSR₂
        (fun ε => S₂ (ε, y)) (fun _ => rfl)
        (fun r c => d3b_an_slice_fst ((hS_an_jet r c).2.1 (0, y) ⟨Metric.mem_ball_self hrε', hy⟩))
        (fun ε hε => (hBoxOk (ε, y) ⟨hε, hy⟩).2.2.2.2.2.2.2.2)
        (fun p q ε hε => d3b_an_slice_fst ((hMetAn p q).2.1 (ε, y) ⟨hε, hy⟩))
        (fun ε hε => (hBoxOk (ε, y) ⟨hε, hy⟩).2.2.1)
        (fun ε hε p q => ((hBoxOk (ε, y) ⟨hε, hy⟩).1 p q).2) a b
    · exact d3b_clause2_aux_sol_one hEng hId hTrunc hRing hBasic C₁ R₁ rε' hrε'
        (d3bPointEquiv y) (Metric.ball_subset_ball (le_trans hrPt_le (min_le_left _ _)) hyPt) hSR₁
        (fun ε => S₁ (ε, y)) (fun _ => rfl)
        (fun r c => d3b_an_slice_fst ((hS_an_jet r c).1 (0, y) ⟨Metric.mem_ball_self hrε', hy⟩))
        (fun ε hε => (hBoxOk (ε, y) ⟨hε, hy⟩).2.2.2.2.2.2.2.1)
        (fun p q ε hε => d3b_an_slice_fst ((hMetAn p q).1 (ε, y) ⟨hε, hy⟩))
        (fun ε hε => (hBoxOk (ε, y) ⟨hε, hy⟩).2.1)
        (fun ε hε p q => ((hBoxOk (ε, y) ⟨hε, hy⟩).1 p q).1) a b
  -- Deduce `D3bJetEq Finset.univ U4 M (d + 2)` for `(auxMetric_k)⁻¹`, and `auxMetric_k 0 = FixedTangent.metric`!
  have hAuxInv_jet : ∀ a b : Index, D3bJetEq Finset.univ U4 M (d + 2)
      (fun u => (R₁.lift.auxMetric u.1 (d3bPointEquiv u.2))⁻¹ a b)
      (fun u => (R₂.lift.auxMetric u.1 (d3bPointEquiv u.2))⁻¹ a b) := by
    have hsol_jet : ∀ c : Fin 10, D3bJetEq Finset.univ U4 M (d + 2)
        (fun u => ((S₁ u)⁻¹.mulVec nineTraceRhs) c) (fun u => ((S₂ u)⁻¹.mulVec nineTraceRhs) c) := by
      intro c
      have hterm : ∀ r : Fin 10, D3bJetEq Finset.univ U4 M (d + 2)
          (fun u => (S₁ u)⁻¹ c r * nineTraceRhs r) (fun u => (S₂ u)⁻¹ c r * nineTraceRhs r) := fun r =>
        ((hEng.1 4 Finset.univ U4 rε' M (d + 2) hU4 hrε').1 _ _ (fun _ => nineTraceRhs r) (fun _ => nineTraceRhs r)
          (fun u hu => d3b_an_matrix_inv (fun p q => (hS_an_jet p q).1 u hu) (hBoxOk u hu).2.2.2.2.2.2.2.1 c r)
          (fun u hu => d3b_an_matrix_inv (fun p q => (hS_an_jet p q).2.1 u hu) (hBoxOk u hu).2.2.2.2.2.2.2.2 c r)
          analyticOnNhd_const analyticOnNhd_const
          (hSinv_jet c r) (fun l _ => by simpa [ampTaylorCoeff] using d3b_ideal_zero hU4 (d + 2 + 1))).2.2
      intro l hl
      have hs := d3b_ideal_finset_sum hId hU4 (d + 2 + 1) Finset.univ _ (fun r _ => hterm r l hl)
      refine (hId 4 Finset.univ U4 hU4).2.2.2.2.2.2.2.2.2.1 _ _ _ hs fun y hy => ?_
      have h1 : ∀ r : Fin 10, AnalyticAt ℂ (fun ε => (S₁ (ε, y))⁻¹ c r * nineTraceRhs r - (S₂ (ε, y))⁻¹ c r * nineTraceRhs r) 0 := fun r =>
        d3b_an_sub (d3b_an_mul (d3b_an_slice_fst (d3b_an_matrix_inv (fun p q => (hS_an_jet p q).1 (0, y) ⟨Metric.mem_ball_self hrε', hy⟩)
            (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hy⟩).2.2.2.2.2.2.2.1 c r)) analyticAt_const)
          (d3b_an_mul (d3b_an_slice_fst (d3b_an_matrix_inv (fun p q => (hS_an_jet p q).2.1 (0, y) ⟨Metric.mem_ball_self hrε', hy⟩)
            (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hy⟩).2.2.2.2.2.2.2.2 c r)) analyticAt_const)
      rw [← d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun r _ => h1 r) l]
      congr 1; funext ε; simp only [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib]
    intro a b l hl
    have hsol_ab : D3bJetEq Finset.univ U4 M (d + 2)
        (fun u => trialUnpack ((S₁ u)⁻¹.mulVec nineTraceRhs) a b)
        (fun u => trialUnpack ((S₂ u)⁻¹.mulVec nineTraceRhs) a b) := by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        simpa [trialUnpack, trialMetricSpinIndex] using hsol_jet _
    refine (hId 4 Finset.univ U4 hU4).2.2.2.2.2.2.2.2.2.1 _ _ _ (hsol_ab l hl) fun y hy => ?_
    have he1 := congrArg (fun u => jetCoeff M u l) (hAux_eq_sol true y hy a b)
    have he2 := congrArg (fun u => jetCoeff M u l) (hAux_eq_sol false y hy a b)
    simp only [↓reduceIte, Bool.false_eq_true] at he1 he2
    rw [hTrunc M _ l, hTrunc M _ l] at he1 he2
    simp only [hl, ↓reduceIte] at he1 he2
    have hA1 : AnalyticAt ℂ (fun ε => (R₁.lift.auxMetric ε (d3bPointEquiv y))⁻¹ a b) 0 :=
      d3b_an_slice_fst (d3b_an_matrix_inv (fun p q => (hMetAn p q).1 (0, y) ⟨Metric.mem_ball_self hrε', hy⟩)
        (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hy⟩).2.1 a b)
    have hA2 : AnalyticAt ℂ (fun ε => (R₂.lift.auxMetric ε (d3bPointEquiv y))⁻¹ a b) 0 :=
      d3b_an_slice_fst (d3b_an_matrix_inv (fun p q => (hMetAn p q).2.1 (0, y) ⟨Metric.mem_ball_self hrε', hy⟩)
        (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hy⟩).2.2.1 a b)
    have hU_an : ∀ (is1 : Bool), AnalyticAt ℂ (fun ε => trialUnpack (((if is1 then S₁ else S₂) (ε, y))⁻¹.mulVec nineTraceRhs) a b) 0 := by
      intro is1
      have hc_an : ∀ c, AnalyticAt ℂ (fun ε => (((if is1 then S₁ else S₂) (ε, y))⁻¹.mulVec nineTraceRhs) c) 0 := fun c =>
        d3b_an_finset_sum Finset.univ _ fun r _ => d3b_an_mul (d3b_an_slice_fst (d3b_an_matrix_inv
          (fun p q => by cases is1 with
            | false => exact (hS_an_jet p q).2.1 (0, y) ⟨Metric.mem_ball_self hrε', hy⟩
            | true => exact (hS_an_jet p q).1 (0, y) ⟨Metric.mem_ball_self hrε', hy⟩)
          (by cases is1 with
            | false => exact (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hy⟩).2.2.2.2.2.2.2.2
            | true => exact (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hy⟩).2.2.2.2.2.2.2.1) c r)) analyticAt_const
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> exact hc_an _
    rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1 hA2 l,
      d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic (by simpa using hU_an true) (by simpa using hU_an false) l,
      he1, he2]
  -- Also `auxMetric_k 0 x = FixedTangent.metric` on `U4`!
  have hAux0_flat : ∀ y ∈ U4, R₁.lift.auxMetric 0 (d3bPointEquiv y) = FixedTangent.metric ∧
      R₂.lift.auxMetric 0 (d3bPointEquiv y) = FixedTangent.metric := by
    intro y hy
    have hflat_inv : ∀ (is1 : Bool), ((if is1 then R₁.lift.auxMetric else R₂.lift.auxMetric) 0 (d3bPointEquiv y))⁻¹ = FixedTangent.metric := by
      intro is1; ext a b
      have h0 := congrArg (fun u => jetCoeff M u 0) (hAux_eq_sol is1 y hy a b)
      rw [hTrunc M _ 0, hTrunc M _ 0] at h0
      simp only [Nat.zero_le, ↓reduceIte, d3b_ampTaylorCoeff_zero] at h0
      rw [h0]
      have hS0e : (if is1 then S₁ else S₂) (0, y) = (nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ) := by
        cases is1; exact (hS0 y hy).2; exact (hS0 y hy).1
      have hSflat_inv : ((nineDirectionSystem nineFlatCovectors).map (algebraMap ℚ ℂ))⁻¹.mulVec nineTraceRhs =
          nineInverseEntries FixedTangent.metric := by
        rw [← (d3b_nineDirectionSystem_flat hNine 0).2.2, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (d3b_nineDirectionSystem_flat hNine 0).2.1),
          Matrix.one_mulVec]
      rw [hS0e, hSflat_inv]
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        simp [trialUnpack, trialMetricSpinIndex, nineInverseEntries, FixedTangent.metric, FixedTangent.epsilonLower]
    have hinv_inv : ∀ (A : Matrix Index Index ℂ), A.det ≠ 0 → A⁻¹ = FixedTangent.metric → A = FixedTangent.metric := by
      intro A hdet hA
      have h1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
      rw [hA] at h1
      calc A = A * (FixedTangent.metric * FixedTangent.metric) := by rw [FixedTangent.metric_mul_self, Matrix.mul_one]
        _ = (A * FixedTangent.metric) * FixedTangent.metric := by rw [Matrix.mul_assoc]
        _ = FixedTangent.metric := by rw [h1, Matrix.one_mul]
    exact ⟨hinv_inv _ (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hy⟩).2.1 (by simpa using hflat_inv true),
      hinv_inv _ (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hy⟩).2.2.1 (by simpa using hflat_inv false)⟩
  -- Invert `(auxMetric_k)⁻¹` via Engine Clause 1 to get `D3bJetEq Finset.univ U4 M (d + 2)` for `auxMetric_k`!
  have hAux_jet : ∀ a b : Index, D3bJetEq Finset.univ U4 M (d + 2)
      (fun u => R₁.lift.auxMetric u.1 (d3bPointEquiv u.2) a b)
      (fun u => R₂.lift.auxMetric u.1 (d3bPointEquiv u.2) a b) := by
    let I₁ : ℂ × (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun u =>
      Matrix.of fun i j => (R₁.lift.auxMetric u.1 (d3bPointEquiv u.2))⁻¹ (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
    let I₂ : ℂ × (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun u =>
      Matrix.of fun i j => (R₂.lift.auxMetric u.1 (d3bPointEquiv u.2))⁻¹ (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
    have hIinv := (hEng.1 4 Finset.univ U4 rε' M (d + 2) hU4 hrε').2.2 4 I₁ I₂
      (fun i j u hu => d3b_an_matrix_inv (fun p q => (hMetAn p q).1 u hu) (hBoxOk u hu).2.1 _ _)
      (fun i j u hu => d3b_an_matrix_inv (fun p q => (hMetAn p q).2.1 u hu) (hBoxOk u hu).2.2.1 _ _)
      (fun y hy => ⟨(d3b_matrix_inv_reindex _ (by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
          exact inv_ne_zero (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hy⟩).2.1)).1,
        by ext i j; simp [I₁, I₂, (hAux0_flat y hy).1, (hAux0_flat y hy).2]⟩)
      (fun i j => hAuxInv_jet _ _)
    intro a b l hl
    refine (hId 4 Finset.univ U4 hU4).2.2.2.2.2.2.2.2.2.1 _ _ _ (hIinv (finProdFinEquiv a) (finProdFinEquiv b) l hl) fun y hy => ?_
    refine d3b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε')) fun ε hε => ?_) l
    have hinv2 : ∀ (A : Matrix Index Index ℂ), A.det ≠ 0 →
        ((Matrix.of fun i j => (A⁻¹) (finProdFinEquiv.symm i) (finProdFinEquiv.symm j))⁻¹) (finProdFinEquiv a) (finProdFinEquiv b) = A a b := by
      intro A hdet
      have hdI : (A⁻¹).det ≠ 0 := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hdet
      rw [← (d3b_matrix_inv_reindex A⁻¹ hdI).2 a b, Matrix.nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)]
    dsimp only [I₁, I₂]
    rw [hinv2 _ (hBoxOk (ε, y) ⟨hε, hy⟩).2.1, hinv2 _ (hBoxOk (ε, y) ⟨hε, hy⟩).2.2.1]
  exact ⟨hAux0_flat, hAux_jet⟩

/-- Part 3 of Clause 2: from `auxMetric` + `density` jets deduce `rawMetric`, trace, Schouten, and free records. -/
private theorem d3b_clause2_raw_curv_records
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hSD : T_6_jet_coeff_spatial_deriv)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {M d : ℕ} (C₁ C₂ : GenerationStage M) (R₁ R₂ : SourceStageReadout) (rPt R' rε' rPt' : ℝ)
    (hrPt_le : rPt ≤ min R₁.pointRadius R₂.pointRadius)
    (hSR₁ : IsSourceStageReadout C₁ R₁) (hSR₂ : IsSourceStageReadout C₂ R₂)
    (hFlat : ∀ x ∈ ball (0 : MPt) rPt,
      R₁.lift.density 0 x = 1 ∧ R₂.lift.density 0 x = 1 ∧
      ∀ q : K5Dir, ‖q‖ < R' →
        R₁.lift.graph 0 (false, false) x q = ft2FlatScalar (false, false) x q ∧
        R₂.lift.graph 0 (false, false) x q = ft2FlatScalar (false, false) x q)
    (hrε' : 0 < rε') (hrPt' : 0 < rPt') (hrPt'_le : rPt' ≤ rPt)
    (hBoxOk : ∀ u ∈ ball (0 : ℂ) rε' ×ˢ ball (0 : Fin 4 → ℂ) rPt',
      (∀ a b : Index, R₁.lift.rawMetric u.1 (d3bPointEquiv u.2) a b = R₁.lift.rawMetric u.1 (d3bPointEquiv u.2) b a ∧
        R₂.lift.rawMetric u.1 (d3bPointEquiv u.2) a b = R₂.lift.rawMetric u.1 (d3bPointEquiv u.2) b a) ∧
      (R₁.lift.auxMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧ (R₂.lift.auxMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧
      R₁.lift.density u.1 (d3bPointEquiv u.2) ≠ 0 ∧ R₂.lift.density u.1 (d3bPointEquiv u.2) ≠ 0 ∧
      (R₁.lift.rawMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧ (R₂.lift.rawMetric u.1 (d3bPointEquiv u.2)).det ≠ 0 ∧
      (trialNineDirectionSystem (fun ε => R₁.lift.graph ε (false, false)) (u.1, d3bPointEquiv u.2)).det ≠ 0 ∧
      (trialNineDirectionSystem (fun ε => R₂.lift.graph ε (false, false)) (u.1, d3bPointEquiv u.2)).det ≠ 0)
    (hMetAn : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₁.lift.auxMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε' ×ˢ ball 0 rPt') ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₂.lift.auxMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε' ×ˢ ball 0 rPt') ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₁.lift.rawMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε' ×ˢ ball 0 rPt') ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₂.lift.rawMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε' ×ˢ ball 0 rPt'))
    (hD1An : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₁.lift.density u.1 (d3bPointEquiv u.2)) (ball 0 rε' ×ˢ ball 0 rPt'))
    (hD2An : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₂.lift.density u.1 (d3bPointEquiv u.2)) (ball 0 rε' ×ˢ ball 0 rPt'))
    (hAux0_flat : ∀ y ∈ ball (0 : Fin 4 → ℂ) rPt',
      R₁.lift.auxMetric 0 (d3bPointEquiv y) = FixedTangent.metric ∧
      R₂.lift.auxMetric 0 (d3bPointEquiv y) = FixedTangent.metric)
    (hAux_jet : ∀ a b : Index, D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt') M (d + 2)
      (fun u => R₁.lift.auxMetric u.1 (d3bPointEquiv u.2) a b)
      (fun u => R₂.lift.auxMetric u.1 (d3bPointEquiv u.2) a b))
    (hDenJet : SpatialJetEqAtMarkV2 M (d + 3) C₁.density C₂.density) :
    (∀ a b : Index, ∀ l ≤ M,
      (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε =>
        R₁.lift.rawMetric ε (fun idx => y (finProdFinEquiv idx)) a b -
        R₂.lift.rawMetric ε (fun idx => y (finProdFinEquiv idx)) a b) l) ∈
      k5LocIdeal Finset.univ (ball (0 : Fin 4 → ℂ) rPt') (d + 1)) ∧
    (∀ l ≤ M,
      ampTaylorCoeff (fun ε => generationEinsteinTrace (R₁.lift.rawMetric ε) 0) l =
        ampTaylorCoeff (fun ε => generationEinsteinTrace (R₂.lift.rawMetric ε) 0) l) ∧
    (∀ r ≤ d, ∀ a b : Index, ∀ v : MPt, ∀ l ≤ M,
      ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t =>
        generationTraceFreeSchouten (R₁.lift.rawMetric ε) (t • v) a b) r) l =
      ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t =>
        generationTraceFreeSchouten (R₂.lift.rawMetric ε) (t • v) a b) r) l) ∧
    (∀ r ≤ d, ∀ a₁ j : ℕ, ∀ l ≤ M,
      ampTaylorCoeff (fun ε => residuePlusComp r
        (germPlusRecord (generationEinsteinTrace (R₁.lift.rawMetric ε) 0)
          (R₁.lift.rawMetric ε) r) a₁ j) l =
      ampTaylorCoeff (fun ε => residuePlusComp r
        (germPlusRecord (generationEinsteinTrace (R₂.lift.rawMetric ε) 0)
          (R₂.lift.rawMetric ε) r) a₁ j) l ∧
      ampTaylorCoeff (fun ε => residueMinusComp r
        (germMinusRecord (generationEinsteinTrace (R₁.lift.rawMetric ε) 0)
          (R₁.lift.rawMetric ε) r) a₁ j) l =
      ampTaylorCoeff (fun ε => residueMinusComp r
        (germMinusRecord (generationEinsteinTrace (R₂.lift.rawMetric ε) 0)
          (R₂.lift.rawMetric ε) r) a₁ j) l) := by
  let U4 : Set (Fin 4 → ℂ) := ball 0 rPt'
  have hU4 : IsOpen U4 := isOpen_ball
  -- 1. Convert `SpatialJetEqAtMarkV2 M (d + 3) C₁.density C₂.density` into `D3bJetEq Finset.univ U4 M (d + 3)` for `density`!
  have hDen_eq : D3bJetEq Finset.univ U4 M (d + 3)
      (fun u => R₁.lift.density u.1 (d3bPointEquiv u.2))
      (fun u => R₂.lift.density u.1 (d3bPointEquiv u.2)) := by
    intro l hl
    have hAnSub : AnalyticOnNhd ℂ (fun y : Fin 4 → ℂ =>
        ampTaylorCoeff (fun ε => R₁.lift.density ε (d3bPointEquiv y) - R₂.lift.density ε (d3bPointEquiv y)) l) U4 := by
      exact d3b_anOn_ampTaylorCoeff hU4 hrε' (d3b_anOn_sub hD1An hD2An) l
    rw [hCalc.1 4 Finset.univ U4 hU4 (d + 3 + 1) _ hAnSub]
    intro y hy hy0 ls hlen _
    have hyz : y = 0 := by ext k; exact hy0 k (Finset.mem_univ k)
    subst hyz
    have hlist_ofFn : List.ofFn (fun s : Fin ls.length => ls.get s) = ls := List.ofFn_get ls
    rw [← hlist_ofFn, ← hCalc.2.2.2.2.2.1 4 U4 hU4 _ hAnSub ls.length 0 hy (fun s => ls.get s)]
    -- `iteratedFDeriv ℂ ls.length (fun y => ampTaylorCoeff (d₁ - d₂) l) 0 = 0` from `hDenJet`!
    have hC1_ev : (fun x => jetCoeff M (C₁.density x) l) =ᶠ[𝓝 (0 : MPt)]
        (fun x => ampTaylorCoeff (fun ε => R₁.lift.density ε x) l) := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrPt')] with x hx
      have hx1 : x ∈ ball (0 : MPt) R₁.pointRadius :=
        Metric.ball_subset_ball (le_trans hrPt'_le (le_trans hrPt_le (min_le_left _ _))) hx
      rw [(hSR₁.2.2.1.2.2.2.1 x hx1).1, hTrunc M _ l]; simp [hl]
    have hC2_ev : (fun x => jetCoeff M (C₂.density x) l) =ᶠ[𝓝 (0 : MPt)]
        (fun x => ampTaylorCoeff (fun ε => R₂.lift.density ε x) l) := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrPt')] with x hx
      have hx2 : x ∈ ball (0 : MPt) R₂.pointRadius :=
        Metric.ball_subset_ball (le_trans hrPt'_le (le_trans hrPt_le (min_le_right _ _))) hx
      rw [(hSR₂.2.2.1.2.2.2.1 x hx2).1, hTrunc M _ l]; simp [hl]
    have hD1_l : AnalyticAt ℂ (fun x => ampTaylorCoeff (fun ε => R₁.lift.density ε x) l) 0 :=
      (hDenJet.1 l hl).1.congr hC1_ev
    have hD2_l : AnalyticAt ℂ (fun x => ampTaylorCoeff (fun ε => R₂.lift.density ε x) l) 0 :=
      (hDenJet.1 l hl).2.congr hC2_ev
    have hsub_ev : (fun y => ampTaylorCoeff (fun ε => R₁.lift.density ε (d3bPointEquiv y) - R₂.lift.density ε (d3bPointEquiv y)) l) =ᶠ[𝓝 (0 : Fin 4 → ℂ)]
        ((fun x => ampTaylorCoeff (fun ε => R₁.lift.density ε x) l - ampTaylorCoeff (fun ε => R₂.lift.density ε x) l) ∘
          d3bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap) := by
      filter_upwards [hU4.mem_nhds hy] with w hw
      exact d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
        (d3b_an_slice_fst (hD1An (0, w) ⟨Metric.mem_ball_self hrε', hw⟩))
        (d3b_an_slice_fst (hD2An (0, w) ⟨Metric.mem_ball_self hrε', hw⟩)) l
    rw [(hsub_ev.iteratedFDeriv ℂ ls.length).eq_of_nhds,
      d3b_iteratedFDeriv_comp_clm d3bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap
        (by simpa [map_zero] using d3b_an_sub hD1_l hD2_l) ls.length]
    have hifd0 : iteratedFDeriv ℂ ls.length
        (fun x => ampTaylorCoeff (fun ε => R₁.lift.density ε x) l - ampTaylorCoeff (fun ε => R₂.lift.density ε x) l) 0 = 0 := by
      change iteratedFDeriv ℂ ls.length
        ((fun x => ampTaylorCoeff (fun ε => R₁.lift.density ε x) l) -
          (fun x => ampTaylorCoeff (fun ε => R₂.lift.density ε x) l)) 0 = 0
      rw [iteratedFDeriv_sub_apply (hD1_l.contDiffAt.of_le le_top) (hD2_l.contDiffAt.of_le le_top),
        ← (hC1_ev.iteratedFDeriv ℂ ls.length).eq_of_nhds, ← (hC2_ev.iteratedFDeriv ℂ ls.length).eq_of_nhds,
        hDenJet.2 l hl ls.length (by omega), sub_self]
    simp [hifd0]
  -- 2. Deduce `D3bJetEq Finset.univ U4 M (d + 2)` for `rawMetric` from `jetTrunc M (auxMetric) = jetTrunc M (density^2 * rawMetric)`!
  have hRaw_jet : ∀ a b : Index, D3bJetEq Finset.univ U4 M (d + 2)
      (fun u => R₁.lift.rawMetric u.1 (d3bPointEquiv u.2) a b)
      (fun u => R₂.lift.rawMetric u.1 (d3bPointEquiv u.2) a b) := by
    have hDen2 := ((hEng.1 4 Finset.univ U4 rε' M (d + 2) hU4 hrε').1 _ _ _ _ hD1An hD2An hD1An hD2An
      (fun l hl => hCalc.2.2.2.2.1 4 Finset.univ U4 hU4 _ (by omega) (hDen_eq l hl))
      (fun l hl => hCalc.2.2.2.2.1 4 Finset.univ U4 hU4 _ (by omega) (hDen_eq l hl))).2.2
    have hDen2_inv := (hEng.1 4 Finset.univ U4 rε' M (d + 2) hU4 hrε').2.1
      (fun u => R₁.lift.density u.1 (d3bPointEquiv u.2) * R₁.lift.density u.1 (d3bPointEquiv u.2))
      (fun u => R₂.lift.density u.1 (d3bPointEquiv u.2) * R₂.lift.density u.1 (d3bPointEquiv u.2))
      (fun u hu => d3b_an_mul (hD1An u hu) (hD1An u hu))
      (fun u hu => d3b_an_mul (hD2An u hu) (hD2An u hu))
      (fun y hy => by
        have hyPt : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
          rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
          exact lt_of_lt_of_le (by simpa [U4, Metric.mem_ball] using hy) hrPt'_le
        simp [(hFlat _ hyPt).1, (hFlat _ hyPt).2.1])
      hDen2
    intro a b
    have hprod := ((hEng.1 4 Finset.univ U4 rε' M (d + 2) hU4 hrε').1 _ _ _ _
      (fun u hu => d3b_an_inv (d3b_an_mul (hD1An u hu) (hD1An u hu))
        (mul_ne_zero (hBoxOk u hu).2.2.2.1 (hBoxOk u hu).2.2.2.1))
      (fun u hu => d3b_an_inv (d3b_an_mul (hD2An u hu) (hD2An u hu))
        (mul_ne_zero (hBoxOk u hu).2.2.2.2.1 (hBoxOk u hu).2.2.2.2.1))
      (hMetAn a b).1 (hMetAn a b).2.1 hDen2_inv (hAux_jet a b)).2.2
    intro l hl
    refine (hId 4 Finset.univ U4 hU4).2.2.2.2.2.2.2.2.2.1 _ _ _ (hprod l hl) fun y hy => ?_
    have hyPt : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
      rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
      exact lt_of_lt_of_le (by simpa [U4, Metric.mem_ball] using hy) hrPt'_le
    have hraw_eq : ∀ (is1 : Bool),
        ampTaylorCoeff (fun ε => ((if is1 then R₁.lift.density else R₂.lift.density) ε (d3bPointEquiv y) *
          (if is1 then R₁.lift.density else R₂.lift.density) ε (d3bPointEquiv y))⁻¹ *
          (if is1 then R₁.lift.auxMetric else R₂.lift.auxMetric) ε (d3bPointEquiv y) a b) l =
        ampTaylorCoeff (fun ε => (if is1 then R₁.lift.rawMetric else R₂.lift.rawMetric) ε (d3bPointEquiv y) a b) l := by
      intro is1
      have hd_an : AnalyticAt ℂ (fun ε => (if is1 then R₁.lift.density else R₂.lift.density) ε (d3bPointEquiv y)) 0 := by
        cases is1; exact d3b_an_slice_fst (hD2An (0, y) ⟨Metric.mem_ball_self hrε', hy⟩)
        exact d3b_an_slice_fst (hD1An (0, y) ⟨Metric.mem_ball_self hrε', hy⟩)
      have hd_ne : (if is1 then R₁.lift.density else R₂.lift.density) 0 (d3bPointEquiv y) ≠ 0 := by
        cases is1; exact (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hy⟩).2.2.2.2.1
        exact (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hy⟩).2.2.2.1
      have ha_an : AnalyticAt ℂ (fun ε => (if is1 then R₁.lift.auxMetric else R₂.lift.auxMetric) ε (d3bPointEquiv y) a b) 0 := by
        cases is1; exact d3b_an_slice_fst ((hMetAn a b).2.1 (0, y) ⟨Metric.mem_ball_self hrε', hy⟩)
        exact d3b_an_slice_fst ((hMetAn a b).1 (0, y) ⟨Metric.mem_ball_self hrε', hy⟩)
      have hr_an : AnalyticAt ℂ (fun ε => (if is1 then R₁.lift.rawMetric else R₂.lift.rawMetric) ε (d3bPointEquiv y) a b) 0 := by
        cases is1; exact d3b_an_slice_fst ((hMetAn a b).2.2.2 (0, y) ⟨Metric.mem_ball_self hrε', hy⟩)
        exact d3b_an_slice_fst ((hMetAn a b).2.2.1 (0, y) ⟨Metric.mem_ball_self hrε', hy⟩)
      have hjt_rel : jetTrunc M (fun ε => (if is1 then R₁.lift.auxMetric else R₂.lift.auxMetric) ε (d3bPointEquiv y) a b) =
          jetTrunc M (fun ε => (if is1 then R₁.lift.density else R₂.lift.density) ε (d3bPointEquiv y) ^ 2 *
            (if is1 then R₁.lift.rawMetric else R₂.lift.rawMetric) ε (d3bPointEquiv y) a b) := by
        cases is1
        · exact (hSR₂.2.2.1.2.2.2.1 _ (Metric.ball_subset_ball (le_trans hrPt_le (min_le_right _ _)) hyPt)).2 a b
        · exact (hSR₁.2.2.1.2.2.2.1 _ (Metric.ball_subset_ball (le_trans hrPt_le (min_le_left _ _)) hyPt)).2 a b
      have hsq_an : AnalyticAt ℂ (fun ε => (if is1 then R₁.lift.density else R₂.lift.density) ε (d3bPointEquiv y) ^ 2) 0 := by
        simpa only [sq] using d3b_an_mul hd_an hd_an
      have hinv_an := d3b_an_inv (d3b_an_mul hd_an hd_an) (mul_ne_zero hd_ne hd_ne)
      have h1 := (hRing M _ _ hinv_an ha_an).2.1
      rw [hjt_rel, ← (hRing M _ _ hinv_an (d3b_an_mul hsq_an hr_an)).2.1] at h1
      have hcancel : (fun ε => ((if is1 then R₁.lift.density else R₂.lift.density) ε (d3bPointEquiv y) *
          (if is1 then R₁.lift.density else R₂.lift.density) ε (d3bPointEquiv y))⁻¹ *
          ((if is1 then R₁.lift.density else R₂.lift.density) ε (d3bPointEquiv y) ^ 2 *
            (if is1 then R₁.lift.rawMetric else R₂.lift.rawMetric) ε (d3bPointEquiv y) a b)) =ᶠ[𝓝 (0 : ℂ)]
          (fun ε => (if is1 then R₁.lift.rawMetric else R₂.lift.rawMetric) ε (d3bPointEquiv y) a b) := by
        filter_upwards [hd_an.continuousAt.eventually_ne hd_ne] with ε hε
        rw [sq]; field_simp [hε]
      have h2 := congrArg (fun u => jetCoeff M u l) h1
      rw [hTrunc M _ l, hTrunc M _ l] at h2; simp only [hl, ↓reduceIte] at h2
      exact h2.trans (d3b_ampTaylorCoeff_congr_eq hcancel l)
    have hA1 : AnalyticAt ℂ (fun ε => (R₁.lift.density ε (d3bPointEquiv y) * R₁.lift.density ε (d3bPointEquiv y))⁻¹ * R₁.lift.auxMetric ε (d3bPointEquiv y) a b) 0 :=
      d3b_an_mul (d3b_an_inv (d3b_an_mul (d3b_an_slice_fst (hD1An (0, y) ⟨Metric.mem_ball_self hrε', hy⟩))
        (d3b_an_slice_fst (hD1An (0, y) ⟨Metric.mem_ball_self hrε', hy⟩)))
        (mul_ne_zero (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hy⟩).2.2.2.1 (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hy⟩).2.2.2.1))
        (d3b_an_slice_fst ((hMetAn a b).1 (0, y) ⟨Metric.mem_ball_self hrε', hy⟩))
    have hA2 : AnalyticAt ℂ (fun ε => (R₂.lift.density ε (d3bPointEquiv y) * R₂.lift.density ε (d3bPointEquiv y))⁻¹ * R₂.lift.auxMetric ε (d3bPointEquiv y) a b) 0 :=
      d3b_an_mul (d3b_an_inv (d3b_an_mul (d3b_an_slice_fst (hD2An (0, y) ⟨Metric.mem_ball_self hrε', hy⟩))
        (d3b_an_slice_fst (hD2An (0, y) ⟨Metric.mem_ball_self hrε', hy⟩)))
        (mul_ne_zero (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hy⟩).2.2.2.2.1 (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hy⟩).2.2.2.2.1))
        (d3b_an_slice_fst ((hMetAn a b).2.1 (0, y) ⟨Metric.mem_ball_self hrε', hy⟩))
    have hR1 : AnalyticAt ℂ (fun ε => R₁.lift.rawMetric ε (d3bPointEquiv y) a b) 0 :=
      d3b_an_slice_fst ((hMetAn a b).2.2.1 (0, y) ⟨Metric.mem_ball_self hrε', hy⟩)
    have hR2 : AnalyticAt ℂ (fun ε => R₂.lift.rawMetric ε (d3bPointEquiv y) a b) 0 :=
      d3b_an_slice_fst ((hMetAn a b).2.2.2 (0, y) ⟨Metric.mem_ball_self hrε', hy⟩)
    have hre1 := hraw_eq true; simp only [↓reduceIte] at hre1
    have hre2 := hraw_eq false; simp only [Bool.false_eq_true, ↓reduceIte] at hre2
    rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1 hA2 l,
      d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hR1 hR2 l, hre1, hre2]
  -- 3. Apply `d3b_curvature_riemannJet_prefix` at order `D = d + 2` to `R₁.lift.rawMetric` and `R₂.lift.rawMetric`!
  have hRaw0 : ∀ y ∈ U4, R₁.lift.rawMetric 0 (d3bPointEquiv y) = R₂.lift.rawMetric 0 (d3bPointEquiv y) := by
    intro y hy; ext a b
    have hyPt : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
      rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
      exact lt_of_lt_of_le (by simpa [U4, Metric.mem_ball] using hy) hrPt'_le
    have he1 := congrArg (fun u => jetCoeff M u 0)
      ((hSR₁.2.2.1.2.2.2.1 _ (Metric.ball_subset_ball (le_trans hrPt_le (min_le_left _ _)) hyPt)).2 a b)
    have he2 := congrArg (fun u => jetCoeff M u 0)
      ((hSR₂.2.2.1.2.2.2.1 _ (Metric.ball_subset_ball (le_trans hrPt_le (min_le_right _ _)) hyPt)).2 a b)
    rw [hTrunc M _ 0, hTrunc M _ 0] at he1 he2
    simp only [Nat.zero_le, ↓reduceIte, d3b_ampTaylorCoeff_zero, (hFlat _ hyPt).1, (hFlat _ hyPt).2.1,
      one_pow, one_mul, (hAux0_flat y hy).1, (hAux0_flat y hy).2] at he1 he2
    exact he1.symm.trans he2
  obtain ⟨_, hTr, hSch, hRiem⟩ := d3b_curvature_riemannJet_prefix hCalc hEng hId hrε' hrPt' (by omega)
    R₁.lift.rawMetric R₂.lift.rawMetric
    (fun a b => (hMetAn a b).2.2.1) (fun a b => (hMetAn a b).2.2.2)
    (fun u hu => (hBoxOk u hu).2.2.2.2.2.1) (fun u hu => (hBoxOk u hu).2.2.2.2.2.2.1)
    hRaw0 hRaw_jet
  have hTr0 : ∀ l ≤ M,
      ampTaylorCoeff (fun ε => generationEinsteinTrace (R₁.lift.rawMetric ε) 0) l =
        ampTaylorCoeff (fun ε => generationEinsteinTrace (R₂.lift.rawMetric ε) 0) l := by
    intro l hl
    have h0 := (hId 4 Finset.univ U4 hU4).2.2.2.2.2.1 (d + 2 - 2) _ (hTr.2.2 l hl) 0
      (Metric.mem_ball_self hrPt') (fun _ _ => rfl)
    have hA1 : AnalyticAt ℂ (fun ε => generationEinsteinTrace (R₁.lift.rawMetric ε) 0) 0 :=
      d3b_an_slice_fst (by simpa using hTr.1 (0, 0) ⟨Metric.mem_ball_self hrε', Metric.mem_ball_self hrPt'⟩)
    have hA2 : AnalyticAt ℂ (fun ε => generationEinsteinTrace (R₂.lift.rawMetric ε) 0) 0 :=
      d3b_an_slice_fst (by simpa using hTr.2.1 (0, 0) ⟨Metric.mem_ball_self hrε', Metric.mem_ball_self hrPt'⟩)
    have hs := d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1 hA2 l
    exact sub_eq_zero.mp (hs.symm.trans (by simpa using h0))
  refine ⟨fun a b l hl => hCalc.2.2.2.2.1 4 Finset.univ U4 hU4 _ (by omega) (hRaw_jet a b l hl), hTr0, ?_, ?_⟩
  · -- Trial Schouten Taylor coefficients along `t • v` (`r ≤ d`)!
    intro r hr a b v l hl
    -- Pick `rt > 0` so `∀ t ∈ ball 0 rt, t • d3bPointEquiv.symm v ∈ U4`
    let rt : ℝ := if v = 0 then 1 else rPt' / (2 * ‖v‖)
    have hrt : 0 < rt := by
      by_cases hv : v = 0
      · simp [rt, hv]
      · simp only [rt, hv, ↓reduceIte]; exact div_pos hrPt' (mul_pos two_pos (norm_pos_iff.mpr hv))
    have htv_mem : ∀ t ∈ ball (0 : ℂ) rt, t • d3bPointEquiv.symm v ∈ U4 := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right, norm_smul, d3bPointEquiv.symm.norm_map]
      by_cases hv : v = 0
      · simp [hv, hrPt']
      · have htn : ‖t‖ < rPt' / (2 * ‖v‖) := by simpa [rt, hv, Metric.mem_ball] using ht
        have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        calc ‖t‖ * ‖v‖ < (rPt' / (2 * ‖v‖)) * ‖v‖ := mul_lt_mul_of_pos_right htn hvpos
          _ = rPt' / 2 := by field_simp [ne_of_gt hvpos]
          _ < rPt' := half_lt_self hrPt'
    let F_sub : ℂ × ℂ → ℂ := fun u =>
      generationTraceFreeSchouten (R₁.lift.rawMetric u.1) (u.2 • v) a b -
      generationTraceFreeSchouten (R₂.lift.rawMetric u.1) (u.2 • v) a b
    have hF_an : AnalyticOnNhd ℂ F_sub (ball 0 rε' ×ˢ ball 0 rt) := by
      intro u hu
      have hmap : AnalyticAt ℂ (fun q : ℂ × ℂ => (q.1, q.2 • d3bPointEquiv.symm v)) u :=
        analyticAt_fst.prod (d3b_an_smul analyticAt_snd analyticAt_const)
      have h1 := d3b_an_comp_of hmap ((hSch a b).1 (u.1, u.2 • d3bPointEquiv.symm v) ⟨hu.1, htv_mem u.2 hu.2⟩)
      have h2 := d3b_an_comp_of hmap ((hSch a b).2.1 (u.1, u.2 • d3bPointEquiv.symm v) ⟨hu.1, htv_mem u.2 hu.2⟩)
      refine (d3b_an_sub h1 h2).congr (Eventually.of_forall fun q => ?_)
      simp [F_sub, map_smul]
    -- Commute `ampTaylorCoeff` in `ε` and `r`-th `iteratedFDeriv` in `t` via `T_6_jet_coeff_spatial_deriv`!
    have hcomm := (hSD ℂ (ball 0 rt) rε' F_sub M isOpen_ball hrε' hF_an).2 r 0 (Metric.mem_ball_self hrt) (fun _ => 1) l
    rw [hTrunc M _ l] at hcomm; simp only [hl, ↓reduceIte] at hcomm
    have hlhs_t : iteratedFDeriv ℂ r (fun y : ℂ => jetCoeff M (jetTrunc M (fun ε => F_sub (ε, y))) l) 0 (fun _ => 1) =
        iteratedFDeriv ℂ r (fun y : ℂ => ampTaylorCoeff (fun ε => F_sub (ε, y)) l) 0 (fun _ => 1) := by
      have hev : (fun y : ℂ => jetCoeff M (jetTrunc M (fun ε => F_sub (ε, y))) l) =ᶠ[𝓝 (0 : ℂ)]
          (fun y : ℂ => ampTaylorCoeff (fun ε => F_sub (ε, y)) l) :=
        Eventually.of_forall fun y => by dsimp only; rw [hTrunc M _ l]; simp [hl]
      rw [(hev.iteratedFDeriv ℂ r).eq_of_nhds]
    -- Pull back `(hSch a b).2.2 l hl` along `t ↦ t • d3bPointEquiv.symm v` to get `0`!
    have hpb_t : (fun w : Fin 1 → ℂ => ampTaylorCoeff (fun ε => F_sub (ε, w 0)) l) ∈
        k5LocIdeal ({0} : Finset (Fin 1)) (ball 0 rt) (d + 1) := by
      have h1 := hEng.2.2.1.1 1 4 {0} Finset.univ (ball 0 rt) U4
        (fun w => w 0 • d3bPointEquiv.symm v) (d + 1) _ isOpen_ball hU4
        (fun k w _ => by
          have : (fun y : Fin 1 → ℂ => (y 0 • d3bPointEquiv.symm v) k) = fun y => y 0 * (d3bPointEquiv.symm v k) := rfl
          rw [this]; exact d3b_an_mul (d3b_an_proj 0 w) analyticAt_const)
        (fun w hw => htv_mem (w 0) (by simpa [Metric.mem_ball] using lt_of_le_of_lt (norm_le_pi_norm w 0) (by simpa [Metric.mem_ball] using hw)))
        (fun w _ hw0 k _ => by simp [hw0 0 (by simp)])
        (by simpa only [Nat.add_sub_cancel] using (hSch a b).2.2 l hl)
      refine (hId 1 {0} (ball 0 rt) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ h1 fun w _ => ?_
      congr 1; funext ε; simp [F_sub, map_smul]
    have hvan_t := hCalc.2.2.2.2.2.2 1 {0} (ball 0 rt) isOpen_ball d _ hpb_t 0
      (Metric.mem_ball_self hrt) (fun _ _ => rfl) r hr
    have hzero_t : iteratedFDeriv ℂ r (fun y : ℂ => ampTaylorCoeff (fun ε => F_sub (ε, y)) l) 0 (fun _ => 1) = 0 := by
      have hcomp := congrArg (fun T : ContinuousMultilinearMap ℂ (fun _ : Fin r => Fin 1 → ℂ) ℂ =>
        T (fun _ => fun _ => (1 : ℂ))) hvan_t
      have hclm : (fun w : Fin 1 → ℂ => ampTaylorCoeff (fun ε => F_sub (ε, w 0)) l) =
          (fun y : ℂ => ampTaylorCoeff (fun ε => F_sub (ε, y)) l) ∘ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) := rfl
      rw [hclm, d3b_iteratedFDeriv_comp_clm (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0)
        (by simpa using d3b_anOn_ampTaylorCoeff isOpen_ball hrε' hF_an l 0 (Metric.mem_ball_self hrt)) r] at hcomp
      simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply] using hcomp
    rw [hlhs_t, hzero_t] at hcomm
    -- Now relate `iteratedFDeriv ℂ r (fun y => F_sub (ε, y)) 0 (fun _ => 1)` to `r! * ampTaylorCoeff (F_sub (ε, ·)) r`!
    have hscale : ∀ ε ∈ ball (0 : ℂ) rε',
        ampTaylorCoeff (fun t => generationTraceFreeSchouten (R₁.lift.rawMetric ε) (t • v) a b) r -
        ampTaylorCoeff (fun t => generationTraceFreeSchouten (R₂.lift.rawMetric ε) (t • v) a b) r =
        ((r.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ r (fun y : ℂ => F_sub (ε, y)) 0 (fun _ => 1) := by
      intro ε hε
      have hmap_t : AnalyticAt ℂ (fun t : ℂ => (ε, t • d3bPointEquiv.symm v)) (0 : ℂ) :=
        analyticAt_const.prod (d3b_an_smul (analyticAt_id (z := (0 : ℂ))) analyticAt_const)
      have h1_raw : AnalyticAt ℂ (fun t : ℂ => generationTraceFreeSchouten (R₁.lift.rawMetric ε) (d3bPointEquiv (t • d3bPointEquiv.symm v)) a b) 0 :=
        d3b_an_comp_of (f := fun t : ℂ => (ε, t • d3bPointEquiv.symm v)) hmap_t
          (by simpa only [zero_smul] using (hSch a b).1 (ε, (0 : Fin 4 → ℂ)) ⟨hε, Metric.mem_ball_self hrPt'⟩)
      have h1 : AnalyticAt ℂ (fun t : ℂ => generationTraceFreeSchouten (R₁.lift.rawMetric ε) (t • v) a b) 0 :=
        h1_raw.congr (Eventually.of_forall fun t => by simp [map_smul])
      have h2_raw : AnalyticAt ℂ (fun t : ℂ => generationTraceFreeSchouten (R₂.lift.rawMetric ε) (d3bPointEquiv (t • d3bPointEquiv.symm v)) a b) 0 :=
        d3b_an_comp_of (f := fun t : ℂ => (ε, t • d3bPointEquiv.symm v)) hmap_t
          (by simpa only [zero_smul] using (hSch a b).2.1 (ε, (0 : Fin 4 → ℂ)) ⟨hε, Metric.mem_ball_self hrPt'⟩)
      have h2 : AnalyticAt ℂ (fun t : ℂ => generationTraceFreeSchouten (R₂.lift.rawMetric ε) (t • v) a b) 0 :=
        h2_raw.congr (Eventually.of_forall fun t => by simp [map_smul])
      rw [← d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic h1 h2 r, ampTaylorCoeff,
        iteratedDeriv_eq_iteratedFDeriv, smul_eq_mul]
    have hA_t1 : AnalyticAt ℂ (fun ε => ampTaylorCoeff (fun t => generationTraceFreeSchouten (R₁.lift.rawMetric ε) (t • v) a b) r) 0 := by
      have hAn1 : AnalyticOnNhd ℂ (fun u : ℂ × ℂ => generationTraceFreeSchouten (R₁.lift.rawMetric u.1) (u.2 • v) a b)
          (ball 0 rε' ×ˢ ball 0 rt) := fun u hu =>
        (d3b_an_comp_of (analyticAt_fst.prod (d3b_an_smul analyticAt_snd analyticAt_const)) ((hSch a b).1 (u.1, u.2 • d3bPointEquiv.symm v) ⟨hu.1, htv_mem u.2 hu.2⟩)).congr
          (Eventually.of_forall fun q => by simp [map_smul])
      have hswap : AnalyticOnNhd ℂ (fun u : ℂ × ℂ => generationTraceFreeSchouten (R₁.lift.rawMetric u.2) (u.1 • v) a b)
          (ball 0 rt ×ˢ ball 0 rε') := fun u hu =>
        d3b_an_comp_of (analyticAt_snd.prod analyticAt_fst) (hAn1 (u.2, u.1) ⟨hu.2, hu.1⟩)
      exact d3b_anOn_ampTaylorCoeff isOpen_ball hrt hswap r 0 (Metric.mem_ball_self hrε')
    have hA_t2 : AnalyticAt ℂ (fun ε => ampTaylorCoeff (fun t => generationTraceFreeSchouten (R₂.lift.rawMetric ε) (t • v) a b) r) 0 := by
      have hAn2 : AnalyticOnNhd ℂ (fun u : ℂ × ℂ => generationTraceFreeSchouten (R₂.lift.rawMetric u.1) (u.2 • v) a b)
          (ball 0 rε' ×ˢ ball 0 rt) := fun u hu =>
        (d3b_an_comp_of (analyticAt_fst.prod (d3b_an_smul analyticAt_snd analyticAt_const)) ((hSch a b).2.1 (u.1, u.2 • d3bPointEquiv.symm v) ⟨hu.1, htv_mem u.2 hu.2⟩)).congr
          (Eventually.of_forall fun q => by simp [map_smul])
      have hswap : AnalyticOnNhd ℂ (fun u : ℂ × ℂ => generationTraceFreeSchouten (R₂.lift.rawMetric u.2) (u.1 • v) a b)
          (ball 0 rt ×ˢ ball 0 rε') := fun u hu =>
        d3b_an_comp_of (analyticAt_snd.prod analyticAt_fst) (hAn2 (u.2, u.1) ⟨hu.2, hu.1⟩)
      exact d3b_anOn_ampTaylorCoeff isOpen_ball hrt hswap r 0 (Metric.mem_ball_self hrε')
    have hsub := d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA_t1 hA_t2 l
    rw [d3b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε')) hscale) l] at hsub
    have hA_ifd : AnalyticAt ℂ (fun ε => iteratedFDeriv ℂ r (fun y : ℂ => F_sub (ε, y)) 0 (fun _ => 1)) 0 := by
      have h0 := (d3b_an_sub hA_t1 hA_t2).congr (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε')) hscale)
      have hfn : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      exact (d3b_an_mul analyticAt_const h0).congr (Eventually.of_forall fun ε => by field_simp [hfn])
    rw [d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ hA_ifd l, ← hcomm, mul_zero] at hsub
    exact sub_eq_zero.mp hsub.symm
  · -- Free records `residuePlusComp` and `residueMinusComp` (`r ≤ d`)!
    intro r hr a₁ j l hl
    have hRiem0 : ∀ v : CoordinateCovariantJets.Slots r → Index,
        AnalyticAt ℂ (fun ε => ActualFullRiemannJets.riemannJet (R₁.lift.rawMetric ε) r 0 v) 0 ∧
        AnalyticAt ℂ (fun ε => ActualFullRiemannJets.riemannJet (R₂.lift.rawMetric ε) r 0 v) 0 ∧
        ampTaylorCoeff (fun ε => ActualFullRiemannJets.riemannJet (R₁.lift.rawMetric ε) r 0 v) l =
          ampTaylorCoeff (fun ε => ActualFullRiemannJets.riemannJet (R₂.lift.rawMetric ε) r 0 v) l := by
      intro v
      have hrv := hRiem r (by omega) v
      have h1 : AnalyticAt ℂ (fun ε => ActualFullRiemannJets.riemannJet (R₁.lift.rawMetric ε) r 0 v) 0 :=
        d3b_an_slice_fst (by simpa using hrv.1 (0, 0) ⟨Metric.mem_ball_self hrε', Metric.mem_ball_self hrPt'⟩)
      have h2 : AnalyticAt ℂ (fun ε => ActualFullRiemannJets.riemannJet (R₂.lift.rawMetric ε) r 0 v) 0 :=
        d3b_an_slice_fst (by simpa using hrv.2.1 (0, 0) ⟨Metric.mem_ball_self hrε', Metric.mem_ball_self hrPt'⟩)
      have h0 := (hId 4 Finset.univ U4 hU4).2.2.2.2.2.1 (d + 2 - 2 - r) _ (hrv.2.2 l hl) 0
        (Metric.mem_ball_self hrPt') (fun _ _ => rfl)
      have hs := d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic h1 h2 l
      exact ⟨h1, h2, sub_eq_zero.mp (hs.symm.trans (by simpa using h0))⟩
    have hTr1_an : AnalyticAt ℂ (fun ε => generationEinsteinTrace (R₁.lift.rawMetric ε) 0) 0 :=
      d3b_an_slice_fst (by simpa using hTr.1 (0, 0) ⟨Metric.mem_ball_self hrε', Metric.mem_ball_self hrPt'⟩)
    have hTr2_an : AnalyticAt ℂ (fun ε => generationEinsteinTrace (R₂.lift.rawMetric ε) 0) 0 :=
      d3b_an_slice_fst (by simpa using hTr.2.1 (0, 0) ⟨Metric.mem_ball_self hrε', Metric.mem_ball_self hrPt'⟩)
    -- Helper: `(atOrderJet r (framedFamily refl (riemannJet g) 0) - scalarJet r Λ) v a b c d`
    have hJetEntry : ∀ (v : Fin r → Index) (a b c d : Index),
        AnalyticAt ℂ (fun ε => (FiniteCurvature.atOrderJet r
          (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
            (ActualFullRiemannJets.riemannJet (R₁.lift.rawMetric ε)) 0) -
          FiniteCurvature.scalarJet r (generationEinsteinTrace (R₁.lift.rawMetric ε) 0)) v a b c d) 0 ∧
        AnalyticAt ℂ (fun ε => (FiniteCurvature.atOrderJet r
          (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
            (ActualFullRiemannJets.riemannJet (R₂.lift.rawMetric ε)) 0) -
          FiniteCurvature.scalarJet r (generationEinsteinTrace (R₂.lift.rawMetric ε) 0)) v a b c d) 0 ∧
        ampTaylorCoeff (fun ε => (FiniteCurvature.atOrderJet r
          (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
            (ActualFullRiemannJets.riemannJet (R₁.lift.rawMetric ε)) 0) -
          FiniteCurvature.scalarJet r (generationEinsteinTrace (R₁.lift.rawMetric ε) 0)) v a b c d) l =
        ampTaylorCoeff (fun ε => (FiniteCurvature.atOrderJet r
          (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
            (ActualFullRiemannJets.riemannJet (R₂.lift.rawMetric ε)) 0) -
          FiniteCurvature.scalarJet r (generationEinsteinTrace (R₂.lift.rawMetric ε) 0)) v a b c d) l := by
      intro v a b c d
      have hfr : ∀ (g : MetricField),
          FiniteCurvature.atOrderJet r (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
            (ActualFullRiemannJets.riemannJet g) 0) v a b c d =
            ActualFullRiemannJets.riemannJet g r 0 (Sum.elim v ![a, b, c, d]) := by
        intro g
        simp only [FiniteCurvature.atOrderJet, ActualPointMarkedScalarProjection.framedFamily,
          TensorCurvature.rawOfFamily_ofFn, TensorCurvature.components_tensor, LinearEquiv.refl_apply,
          FrameContraction.transform_identity]
      simp_rw [Pi.sub_apply, hfr]
      rcases r with _ | r'
      · have hsc : ∀ Λ : ℂ, FiniteCurvature.scalarJet 0 Λ v a b c d =
            (Λ / 3) * (FixedTangent.metric a d * FixedTangent.metric b c - FixedTangent.metric b d * FixedTangent.metric a c) := by
          intro Λ; rfl
        simp_rw [hsc]
        have hR := hRiem0 (Sum.elim v ![a, b, c, d])
        have hS1 : AnalyticAt ℂ (fun ε => (generationEinsteinTrace (R₁.lift.rawMetric ε) 0 / 3) *
            (FixedTangent.metric a d * FixedTangent.metric b c - FixedTangent.metric b d * FixedTangent.metric a c)) 0 :=
          d3b_an_mul (d3b_an_div hTr1_an analyticAt_const (by norm_num)) analyticAt_const
        have hS2 : AnalyticAt ℂ (fun ε => (generationEinsteinTrace (R₂.lift.rawMetric ε) 0 / 3) *
            (FixedTangent.metric a d * FixedTangent.metric b c - FixedTangent.metric b d * FixedTangent.metric a c)) 0 :=
          d3b_an_mul (d3b_an_div hTr2_an analyticAt_const (by norm_num)) analyticAt_const
        refine ⟨d3b_an_sub hR.1 hS1, d3b_an_sub hR.2.1 hS2, ?_⟩
        rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hR.1 hS1 l,
          d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hR.2.1 hS2 l, hR.2.2]
        have hc_eq : ∀ (f : ℂ → ℂ), (fun ε => (f ε / 3) * (FixedTangent.metric a d * FixedTangent.metric b c - FixedTangent.metric b d * FixedTangent.metric a c)) =
            (fun ε => ((FixedTangent.metric a d * FixedTangent.metric b c - FixedTangent.metric b d * FixedTangent.metric a c) / 3) * f ε) :=
          fun f => funext fun ε => by ring
        rw [hc_eq, hc_eq, d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ hTr1_an l,
          d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ hTr2_an l, hTr0 l hl]
      · simp only [FiniteCurvature.scalarJet, Pi.zero_apply, sub_zero]
        exact hRiem0 (Sum.elim v ![a, b, c, d])
    -- Propagate through `readPlus`/`readMinus`, `plusArray`/`minusArray`, and `HighestSpinor.average`!
    have hAvgEq := d3b_ampTaylorCoeff_highest_avg_eq hTrunc hRing hBasic
      (fun ε => FiniteCurvature.atOrderJet r (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
          (ActualFullRiemannJets.riemannJet (R₁.lift.rawMetric ε)) 0) -
        FiniteCurvature.scalarJet r (generationEinsteinTrace (R₁.lift.rawMetric ε) 0))
      (fun ε => FiniteCurvature.atOrderJet r (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
          (ActualFullRiemannJets.riemannJet (R₂.lift.rawMetric ε)) 0) -
        FiniteCurvature.scalarJet r (generationEinsteinTrace (R₂.lift.rawMetric ε) 0))
      hJetEntry
    constructor
    · by_cases h : a₁ ≤ r + 4 ∧ j ≤ r
      · simp only [residuePlusComp, h, germPlusRecord, germRecordPair,
          FiniteCurvature.sourceProjection, HighestCurvature.plusInput, HighestSpinor.plusProjection,
          HighestSpinor.inputOf, Spinor.mixedComponent_inverse, HighestSpinor.record]
        simpa using hAvgEq true (HighestSpinor.canonical ⟨a₁, Nat.lt_succ_of_le h.1⟩)
          (Spinor.canonicalSlots ⟨j, Nat.lt_succ_of_le h.2⟩)
      · simp [residuePlusComp, h]
    · by_cases h : a₁ ≤ r ∧ j ≤ r + 4
      · simp only [residueMinusComp, h, germMinusRecord, germRecordPair,
          FiniteCurvature.sourceProjection, HighestCurvature.minusInput, HighestSpinor.minusProjection,
          HighestSpinor.plusProjection, HighestSpinor.inputOf]
        have hcomm_m : ∀ (U : Spinor.FreePlus ℂ r),
            Spinor.mixedComponent ℂ r (r + 4) ⟨a₁, Nat.lt_succ_of_le h.1⟩ ⟨j, Nat.lt_succ_of_le h.2⟩
              ((TensorProduct.comm ℂ (Spinor.symmetricForms ℂ r) (Spinor.symmetricForms ℂ (r + 4))).symm U) =
            Spinor.mixedComponent ℂ (r + 4) r ⟨j, Nat.lt_succ_of_le h.2⟩ ⟨a₁, Nat.lt_succ_of_le h.1⟩ U := by
          intro U
          have := Spinor.mixedComponent_comm ℂ r (r + 4)
            ((TensorProduct.comm ℂ (Spinor.symmetricForms ℂ r) (Spinor.symmetricForms ℂ (r + 4))).symm U)
            ⟨a₁, Nat.lt_succ_of_le h.1⟩ ⟨j, Nat.lt_succ_of_le h.2⟩
          simpa using this.symm
        simp_rw [hcomm_m, Spinor.mixedComponent_inverse, HighestSpinor.record]
        simpa using hAvgEq false (HighestSpinor.canonical ⟨j, Nat.lt_succ_of_le h.2⟩)
          (Spinor.canonicalSlots ⟨a₁, Nat.lt_succ_of_le h.1⟩)
      · simp [residueMinusComp, h]

/-- Clause 2 of `T_5_9_stage_metric_curv_prefix_v1`. -/
private theorem d3b_clause2_graph_to_metrics_records
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hSD : T_6_jet_coeff_spatial_deriv)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    (hNine : T_5_2_nine_grid_right_inverse)
    (M d : ℕ) :
    ∃ D : ℕ,
      ∀ (C₁ C₂ : GenerationStage M) (R₁ R₂ : SourceStageReadout) (rε rPt R' : ℝ),
        0 < rε → 0 < rPt → 1 < R' →
        rPt ≤ min R₁.pointRadius R₂.pointRadius →
        R' ≤ min R₁.directionRadius R₂.directionRadius →
        IsSourceStageReadout C₁ R₁ → IsSourceStageReadout C₂ R₂ →
        IsAnalyticSourceReadout C₁ R₁ → IsAnalyticSourceReadout C₂ R₂ →
        (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a b : Index,
          R₁.lift.rawMetric q.1 q.2 a b = R₁.lift.rawMetric q.1 q.2 b a ∧
          R₂.lift.rawMetric q.1 q.2 a b = R₂.lift.rawMetric q.1 q.2 b a) →
        (∀ x ∈ ball (0 : MPt) rPt,
          R₁.lift.density 0 x = 1 ∧ R₂.lift.density 0 x = 1 ∧
          ∀ q : K5Dir, ‖q‖ < R' →
            R₁.lift.graph 0 (false, false) x q = ft2FlatScalar (false, false) x q ∧
            R₂.lift.graph 0 (false, false) x q = ft2FlatScalar (false, false) x q) →
        (∀ l ≤ M,
          (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
            R₁.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5] -
            R₂.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5]) l) ∈
          k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6))
            {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧
              ‖w 4‖ < R' ∧ ‖w 5‖ < R'} (D + 1)) →
        (∃ rε' rPt' : ℝ, 0 < rε' ∧ 0 < rPt' ∧ rPt' ≤ rPt ∧
          (∀ a b : Index,
            AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
              R₁.lift.auxMetric u.1 (fun idx => u.2 (finProdFinEquiv idx)) a b)
              (ball 0 rε' ×ˢ ball 0 rPt') ∧
            AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
              R₂.lift.auxMetric u.1 (fun idx => u.2 (finProdFinEquiv idx)) a b)
              (ball 0 rε' ×ˢ ball 0 rPt') ∧
            ∀ l ≤ M,
              (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε =>
                R₁.lift.auxMetric ε (fun idx => y (finProdFinEquiv idx)) a b -
                R₂.lift.auxMetric ε (fun idx => y (finProdFinEquiv idx)) a b) l) ∈
              k5LocIdeal Finset.univ (ball (0 : Fin 4 → ℂ) rPt') (d + 1)) ∧
          (SpatialJetEqAtMarkV2 M D C₁.density C₂.density →
            (∀ a b : Index, ∀ l ≤ M,
              (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε =>
                R₁.lift.rawMetric ε (fun idx => y (finProdFinEquiv idx)) a b -
                R₂.lift.rawMetric ε (fun idx => y (finProdFinEquiv idx)) a b) l) ∈
              k5LocIdeal Finset.univ (ball (0 : Fin 4 → ℂ) rPt') (d + 1)) ∧
            (∀ l ≤ M,
              ampTaylorCoeff (fun ε => generationEinsteinTrace (R₁.lift.rawMetric ε) 0) l =
                ampTaylorCoeff (fun ε => generationEinsteinTrace (R₂.lift.rawMetric ε) 0) l) ∧
            (∀ r ≤ d, ∀ a b : Index, ∀ v : MPt, ∀ l ≤ M,
              ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t =>
                generationTraceFreeSchouten (R₁.lift.rawMetric ε) (t • v) a b) r) l =
              ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t =>
                generationTraceFreeSchouten (R₂.lift.rawMetric ε) (t • v) a b) r) l) ∧
            (∀ r ≤ d, ∀ a₁ j : ℕ, ∀ l ≤ M,
              ampTaylorCoeff (fun ε => residuePlusComp r
                (germPlusRecord (generationEinsteinTrace (R₁.lift.rawMetric ε) 0)
                  (R₁.lift.rawMetric ε) r) a₁ j) l =
              ampTaylorCoeff (fun ε => residuePlusComp r
                (germPlusRecord (generationEinsteinTrace (R₂.lift.rawMetric ε) 0)
                  (R₂.lift.rawMetric ε) r) a₁ j) l ∧
              ampTaylorCoeff (fun ε => residueMinusComp r
                (germMinusRecord (generationEinsteinTrace (R₁.lift.rawMetric ε) 0)
                  (R₁.lift.rawMetric ε) r) a₁ j) l =
              ampTaylorCoeff (fun ε => residueMinusComp r
                (germMinusRecord (generationEinsteinTrace (R₂.lift.rawMetric ε) 0)
                  (R₂.lift.rawMetric ε) r) a₁ j) l))) := by
  refine ⟨d + 3, ?_⟩
  intro C₁ C₂ R₁ R₂ rε rPt R' hrε hrPt hR' hrPt_le hR'_le hSR₁ hSR₂ hAn₁ hAn₂ hSym hFlat hGrJet
  -- Pick a small box `ball 0 rε' ×ˢ ball 0 rPt'` (`rPt' ≤ rPt`) on which ALL 9 sampled graphs,
  -- `auxMetric`, `density`, `rawMetric` are analytic, `rawMetric` is symmetric, `density ≠ 0`,
  -- `det auxMetric ≠ 0`, `det rawMetric ≠ 0`, and `det (nineDirectionSystem) ≠ 0`!
  obtain ⟨rε', rPt', hrε', hrPt', hrPt'_le, hBoxOk, hG9An, hMetAn, hD1An, hD2An⟩ :=
    d3b_clause2_box hTrunc hNine C₁ C₂ R₁ R₂ rε rPt R' hrε hrPt hR' hrPt_le hR'_le hSR₁ hSR₂ hAn₁ hAn₂ hSym hFlat
  obtain ⟨hAux0_flat, hAux_jet⟩ :=
    d3b_clause2_auxMetric hCalc hEng hId hTrunc hRing hBasic hNine C₁ C₂ R₁ R₂ rPt R' rε' rPt'
      hR' hrPt_le hSR₁ hSR₂ hFlat hGrJet hrε' hrPt' hrPt'_le hBoxOk hG9An hMetAn
  refine ⟨rε', rPt', hrε', hrPt', hrPt'_le, fun a b => ⟨(hMetAn a b).1, (hMetAn a b).2.1, fun l hl =>
      hCalc.2.2.2.2.1 4 Finset.univ (ball 0 rPt') isOpen_ball _ (by omega) (hAux_jet a b l hl)⟩, ?_⟩
  intro hDenJet
  exact d3b_clause2_raw_curv_records hCalc hEng hId hSD hTrunc hRing hBasic C₁ C₂ R₁ R₂ rPt R' rε' rPt'
    hrPt_le hSR₁ hSR₂ hFlat hrε' hrPt' hrPt'_le hBoxOk hMetAn hD1An hD2An hAux0_flat hAux_jet hDenJet

theorem S_5_9_stage_metric_curv_prefix_v1_v1
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hSD : T_6_jet_coeff_spatial_deriv)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    (hNine : T_5_2_nine_grid_right_inverse) :
    T_5_9_stage_metric_curv_prefix_v1 :=
  d3b_clause2_graph_to_metrics_records hCalc hEng hId hSD hTrunc hRing hBasic hNine

end ProjectiveTwistorEinsteinGerms.Cards

end
