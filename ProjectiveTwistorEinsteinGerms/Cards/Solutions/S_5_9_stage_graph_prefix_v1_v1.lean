module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_graph_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normal_ideal_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_jet_ode_implicit_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_amp_coeff_circle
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
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries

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

/-! ## Section 1: Clause 1 (Contact → Scalar Graph via `𝒪(1, 1)` 4-corner uniqueness) -/

/-- 1D `𝒪(1)` lemma: if `f, g` are analytic on `ball 0 R'` (`1 < R'`) and
`f z = z * g z⁻¹` on the unit circle `‖z‖ = 1`, then `f z = f 0 + (f 1 - f 0) * z` on `ball 0 R'`. -/
private theorem d3b_O1_affine_1d (hCirc : T_6_jet_amp_coeff_circle)
    {R' : ℝ} (hR' : 1 < R') {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R')) (hg : AnalyticOnNhd ℂ g (ball 0 R'))
    (hglue : ∀ z : ℂ, ‖z‖ = 1 → f z = z * g z⁻¹) :
    ∀ z ∈ ball (0 : ℂ) R', f z = f 0 + (f 1 - f 0) * z := by
  have hcb_sub : closedBall (0 : ℂ) 1 ⊆ ball 0 R' := closedBall_subset_ball hR'
  have hfDiff : DifferentiableOn ℂ f (closedBall 0 1) :=
    fun z hz => (hf z (hcb_sub hz)).differentiableAt.differentiableWithinAt
  have hgDiff : DifferentiableOn ℂ g (closedBall 0 1) :=
    fun z hz => (hg z (hcb_sub hz)).differentiableAt.differentiableWithinAt
  have hcoeff_zero : ∀ n : ℕ, 2 ≤ n → ampTaylorCoeff f n = 0 := by
    intro n hn
    rw [hCirc f 1 zero_lt_one hfDiff n]
    have hci : circleIntegral
        (fun z => ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (z ^ (n + 1))⁻¹) * f z) 0 1 =
        ((2 * Real.pi * Complex.I : ℂ)⁻¹) *
          circleIntegral (fun z => (z ^ (n + 1))⁻¹ * f z) 0 1 := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr zero_le_one fun z _ => ?_
      ring
    rw [hci]
    have hzero_int : circleIntegral (fun z => (z ^ (n + 1))⁻¹ * f z) 0 1 = 0 := by
      have hsub : circleIntegral (fun z => (z ^ (n + 1))⁻¹ * f z) 0 1 =
          circleIntegral (fun w => w ^ (n - 2) * g w) 0 1 := by
        unfold circleIntegral
        have hcomp := intervalIntegral.integral_comp_sub_left
          (f := fun θ : ℝ => deriv (circleMap 0 1) θ •
            ((circleMap 0 1 θ ^ (n + 1))⁻¹ * f (circleMap 0 1 θ))) (2 * Real.pi)
          (a := 0) (b := 2 * Real.pi)
        simp only [sub_self, sub_zero] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have hcm : circleMap 0 1 (2 * Real.pi - θ) = (circleMap 0 1 θ)⁻¹ := by
          simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_sub,
            Complex.ofReal_mul, Complex.ofReal_ofNat, sub_mul, ← Complex.exp_neg]
          rw [show (2 * (Real.pi : ℂ) * Complex.I - (θ : ℂ) * Complex.I) =
            -(θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          congr 1; ring
        have hne : circleMap 0 1 θ ≠ 0 := by
          simp [circleMap, Complex.exp_ne_zero]
        have hnorm : ‖circleMap 0 1 (2 * Real.pi - θ)‖ = 1 := by
          simpa [circleMap] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi - θ)
        rw [deriv_circleMap, deriv_circleMap, hglue _ hnorm, hcm, inv_inv]
        simp only [smul_eq_mul]
        set k : ℕ := n - 2
        have hn2 : n = k + 2 := by omega
        rw [hn2]
        simp only [inv_pow]
        field_simp [hne]
        ring
      rw [hsub]
      have hpoly : DifferentiableOn ℂ (fun w : ℂ => w ^ (n - 2) * g w) (closedBall 0 1) :=
        (differentiableOn_id.pow (n - 2)).mul hgDiff
      exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
        zero_le_one Set.countable_empty hpoly.continuousOn
        fun z hz => (hpoly z (ball_subset_closedBall hz.1)).differentiableAt
          (Filter.mem_of_superset (isOpen_ball.mem_nhds hz.1) ball_subset_closedBall)
    rw [hzero_int, mul_zero]
  -- Now compare `f` with the affine function `h z = f 0 + (ampTaylorCoeff f 1) * z` on `ball 0 R'`
  have hseries : ∀ z ∈ ball (0 : ℂ) R', f z = f 0 + ampTaylorCoeff f 1 * z := by
    let haff : ℂ → ℂ := fun z => f 0 + ampTaylorCoeff f 1 * z
    have hhAn : AnalyticOnNhd ℂ haff (ball 0 R') :=
      fun z _ => d3b_an_add analyticAt_const (d3b_an_mul analyticAt_const analyticAt_id)
    have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) R' := by simpa [Metric.mem_ball] using lt_trans zero_lt_one hR'
    have hjet : ∀ n : ℕ, iteratedDeriv n f 0 = iteratedDeriv n haff 0 := by
      intro n
      have hder1 : deriv haff = fun _ => ampTaylorCoeff f 1 := by
        funext z
        have hd : HasDerivAt haff (ampTaylorCoeff f 1) z := by
          have h1 := (hasDerivAt_const z (f 0)).add ((hasDerivAt_id z).const_mul (ampTaylorCoeff f 1))
          rw [zero_add, mul_one] at h1
          exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        exact hd.deriv
      rcases n with _ | _ | k
      · simp [haff, iteratedDeriv_zero]
      · rw [iteratedDeriv_one, iteratedDeriv_one, hder1]
        simp [ampTaylorCoeff]
      · have hf0 : iteratedDeriv (k + 2) f 0 = 0 := by
          have hc := hcoeff_zero (k + 2) (by omega)
          simp only [ampTaylorCoeff, smul_eq_mul] at hc
          exact (mul_eq_zero.mp hc).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
        have hh0 : iteratedDeriv (k + 2) haff 0 = 0 := by
          have hk : ∀ m : ℕ, iteratedDeriv (m + 2) haff = fun _ => 0 := by
            intro m; induction m with
            | zero =>
              funext z; rw [show (0 + 2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hder1, deriv_const]
            | succ m ihm =>
              funext z; rw [show (m + 1 + 2 : ℕ) = (m + 2) + 1 from rfl, iteratedDeriv_succ, ihm, deriv_const]
          exact congrFun (hk k) 0
        rw [hf0, hh0]
    have hev : f =ᶠ[𝓝 (0 : ℂ)] haff := by
      have hp := (hf 0 h0mem).hasFPowerSeriesAt
      have hq := (hhAn 0 h0mem).hasFPowerSeriesAt
      have hc : FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n f 0 / n.factorial) =
          FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n haff 0 / n.factorial) := by
        congr 1; funext n; rw [hjet n]
      rw [hc] at hp
      filter_upwards [hp.eventually_hasSum_sub, hq.eventually_hasSum_sub] with y hyf hyg
      exact hyf.unique hyg
    exact fun z hz => hf.eqOn_of_preconnected_of_eventuallyEq hhAn (convex_ball (0 : ℂ) R').isPreconnected h0mem hev hz
  have h1 := hseries 1 (by simpa [Metric.mem_ball] using hR')
  have hc1 : ampTaylorCoeff f 1 = f 1 - f 0 := by linear_combination h1.symm
  intro z hz
  rw [hseries z hz, hc1]

/-- 2D `𝒪(1, 1)` 4-corner uniqueness on `ball 0 R' × ball 0 R'` (`1 < R'`). -/
private theorem d3b_O11_four_corner_zero (hCirc : T_6_jet_amp_coeff_circle)
    {R' : ℝ} (hR' : 1 < R')
    (H : K5Chart → K5Dir → ℂ)
    (hAn : ∀ i, AnalyticOnNhd ℂ (H i) {q : K5Dir | ‖q 0‖ < R' ∧ ‖q 1‖ < R'})
    (hCorner : ∀ a b : Bool, H (false, false) ![if a then 1 else 0, if b then 1 else 0] = 0)
    (hKappa : ∀ q : K5Dir, ‖q 0‖ = 1 → ‖q 1‖ < R' →
      H (false, false) q = q 0 * H (false, true) ![(q 0)⁻¹, q 1])
    (hPi : ∀ q : K5Dir, ‖q 0‖ < R' → ‖q 1‖ = 1 →
      H (false, false) q = q 1 * H (true, false) ![q 0, (q 1)⁻¹])
    (hBoth : ∀ q : K5Dir, ‖q 0‖ = 1 → ‖q 1‖ = 1 →
      H (false, false) q = q 0 * q 1 * H (true, true) ![(q 0)⁻¹, (q 1)⁻¹]) :
    ∀ i (q : K5Dir), ‖q 0‖ < R' → ‖q 1‖ < R' → H i q = 0 := by
  have hslice0 : ∀ (i : K5Chart) (ζ : ℂ), ‖ζ‖ < R' →
      AnalyticOnNhd ℂ (fun ϱ : ℂ => H i ![ϱ, ζ]) (ball 0 R') := by
    intro i ζ hζ ϱ hϱ
    refine d3b_an_comp (hAn i ![ϱ, ζ] ⟨by simpa using hϱ, by simpa using hζ⟩) ?_
    exact d3b_an_pi fun k => by fin_cases k <;> [exact analyticAt_id; exact analyticAt_const]
  have hslice1 : ∀ (i : K5Chart) (ϱ : ℂ), ‖ϱ‖ < R' →
      AnalyticOnNhd ℂ (fun ζ : ℂ => H i ![ϱ, ζ]) (ball 0 R') := by
    intro i ϱ hϱ ζ hζ
    refine d3b_an_comp (hAn i ![ϱ, ζ] ⟨by simpa using hϱ, by simpa using hζ⟩) ?_
    exact d3b_an_pi fun k => by fin_cases k <;> [exact analyticAt_const; exact analyticAt_id]
  have h00_zero : ∀ ϱ ζ : ℂ, ‖ϱ‖ < R' → ‖ζ‖ < R' → H (false, false) ![ϱ, ζ] = 0 := by
    intro ϱ ζ hϱ hζ
    have hA : H (false, false) ![0, ζ] = 0 := by
      have haff := d3b_O1_affine_1d hCirc hR'
        (hslice1 (false, false) 0 (by simpa using lt_trans zero_lt_one hR'))
        (hslice1 (true, false) 0 (by simpa using lt_trans zero_lt_one hR'))
        (fun z hz => hPi ![0, z] (by simpa using lt_trans zero_lt_one hR') hz)
        ζ (by simpa using hζ)
      have hc0 := hCorner false false
      have hc1 := hCorner false true
      simp only [Bool.false_eq_true, ↓reduceIte] at hc0 hc1
      simp only [hc0, hc1, sub_zero, zero_mul, add_zero] at haff
      exact haff
    have hB : H (false, false) ![1, ζ] = 0 := by
      have haff := d3b_O1_affine_1d hCirc hR'
        (hslice1 (false, false) 1 (by simpa using hR'))
        (hslice1 (true, false) 1 (by simpa using hR'))
        (fun z hz => hPi ![1, z] (by simpa using hR') hz)
        ζ (by simpa using hζ)
      have hc0 := hCorner true false
      have hc1 := hCorner true true
      simp only [Bool.false_eq_true, ↓reduceIte] at hc0 hc1
      simp only [hc0, hc1, sub_zero, zero_mul, add_zero] at haff
      exact haff
    have haff := d3b_O1_affine_1d hCirc hR'
      (hslice0 (false, false) ζ hζ) (hslice0 (false, true) ζ hζ)
      (fun z hz => hKappa ![z, ζ] hz hζ) ϱ (by simpa using hϱ)
    rw [hA, hB] at haff
    simpa using haff
  -- Deduce vanishing on the other 3 charts by 1D analytic continuation from the unit circle
  have h1d_zero_of_circle : ∀ (f : ℂ → ℂ), AnalyticOnNhd ℂ f (ball 0 R') →
      (∀ z : ℂ, ‖z‖ = 1 → f z = 0) → ∀ z ∈ ball (0 : ℂ) R', f z = 0 := by
    intro f hf hfc
    have hzero : EqOn f 0 (ball (0 : ℂ) R') := by
      refine hf.eqOn_zero_of_preconnected_of_frequently_eq_zero (z₀ := (1 : ℂ))
        (convex_ball (0 : ℂ) R').isPreconnected (by simpa [Metric.mem_ball] using hR') ?_
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      obtain ⟨V, hVopen, h1V, hVU⟩ := hU
      let γ : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * Complex.I)
      have hγc : ContinuousAt γ 0 :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal).mul continuous_const)).continuousAt
      have hγ0 : γ 0 = 1 := by simp [γ]
      have hpre : γ ⁻¹' V ∈ 𝓝 (0 : ℝ) := hγc.preimage_mem_nhds (hVopen.mem_nhds (by rwa [hγ0]))
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
      let θ : ℝ := min (δ / 2) (Real.pi / 2)
      have hθpos : 0 < θ := lt_min (half_pos hδ) (half_pos Real.pi_pos)
      have hθlt : θ < 2 * Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
      have hw1 : ‖γ θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      have hwne : γ θ ≠ 1 := by
        intro heq
        rw [Complex.exp_eq_one_iff] at heq
        obtain ⟨k, hk⟩ := heq
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hθeq : (θ : ℂ) = (k : ℂ) * (2 * Real.pi) := by
          apply mul_left_cancel₀ hI; linear_combination hk
        have hθr : θ = (k : ℝ) * (2 * Real.pi) := by exact_mod_cast hθeq
        rcases lt_trichotomy k 0 with hklt | rfl | hkgt
        · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hklt
          nlinarith [Real.pi_pos]
        · simp at hθr; linarith
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkgt
          nlinarith [Real.pi_pos]
      have hwV : γ θ ∈ V := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθpos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
      exact ⟨γ θ, hVU ⟨hwV, hwne⟩, hfc (γ θ) hw1⟩
    intro z hz; exact hzero hz
  have h01_zero : ∀ ϱ ζ : ℂ, ‖ϱ‖ < R' → ‖ζ‖ < R' → H (false, true) ![ϱ, ζ] = 0 := by
    intro ϱ ζ hϱ hζ
    refine h1d_zero_of_circle _ (hslice0 (false, true) ζ hζ) (fun z hz => ?_) ϱ (by simpa using hϱ)
    have hinv : ‖z⁻¹‖ = 1 := by simp [hz]
    have h0 := h00_zero z⁻¹ ζ (by simpa [hinv] using hR') hζ
    have hg := hKappa ![z⁻¹, ζ] hinv hζ
    simp only [inv_inv, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hzne : z⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mp (by linarith))
    rw [h0] at hg
    exact (mul_eq_zero.mp hg.symm).resolve_left hzne
  have h10_zero : ∀ ϱ ζ : ℂ, ‖ϱ‖ < R' → ‖ζ‖ < R' → H (true, false) ![ϱ, ζ] = 0 := by
    intro ϱ ζ hϱ hζ
    refine h1d_zero_of_circle _ (hslice1 (true, false) ϱ hϱ) (fun z hz => ?_) ζ (by simpa using hζ)
    have hinv : ‖z⁻¹‖ = 1 := by simp [hz]
    have h0 := h00_zero ϱ z⁻¹ hϱ (by simpa [hinv] using hR')
    have hg := hPi ![ϱ, z⁻¹] hϱ hinv
    simp only [inv_inv, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hzne : z⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mp (by linarith))
    rw [h0] at hg
    exact (mul_eq_zero.mp hg.symm).resolve_left hzne
  have h11_zero : ∀ ϱ ζ : ℂ, ‖ϱ‖ < R' → ‖ζ‖ < R' → H (true, true) ![ϱ, ζ] = 0 := by
    intro ϱ ζ hϱ hζ
    refine h1d_zero_of_circle _ (hslice0 (true, true) ζ hζ) (fun z1 hz1 => ?_) ϱ (by simpa using hϱ)
    refine h1d_zero_of_circle _ (hslice1 (true, true) z1 (by simpa [hz1] using hR'))
      (fun z2 hz2 => ?_) ζ (by simpa using hζ)
    have hi1 : ‖z1⁻¹‖ = 1 := by simp [hz1]
    have hi2 : ‖z2⁻¹‖ = 1 := by simp [hz2]
    have h0 := h00_zero z1⁻¹ z2⁻¹ (by simpa [hi1] using hR') (by simpa [hi2] using hR')
    have hg := hBoth ![z1⁻¹, z2⁻¹] hi1 hi2
    simp only [inv_inv, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hne : z1⁻¹ * z2⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mp (by linarith)))
      (inv_ne_zero (norm_ne_zero_iff.mp (by linarith)))
    rw [h0] at hg
    exact (mul_eq_zero.mp hg.symm).resolve_left hne
  intro i q hq0 hq1
  have hqeq : q = ![q 0, q 1] := by ext k; fin_cases k <;> rfl
  rw [hqeq]
  rcases i with ⟨a, b⟩
  cases a <;> cases b
  · exact h00_zero (q 0) (q 1) hq0 hq1
  · exact h01_zero (q 0) (q 1) hq0 hq1
  · exact h10_zero (q 0) (q 1) hq0 hq1
  · exact h11_zero (q 0) (q 1) hq0 hq1

/-- Exact algebraic identity: `k5GraphU (k5Transition i j (k5Jet1 f q)) = k5Multiplier i j (k5Jet1 f q) * f q`. -/
private theorem d3b_k5GraphU_transition_jet1 (i j : K5Chart) (f : K5Dir → ℂ) (q : K5Dir)
    (h0 : i.2 ≠ j.2 → q 0 ≠ 0) (h1 : i.1 ≠ j.1 → q 1 ≠ 0) :
    k5GraphU (k5Transition i j (k5Jet1 f q)) =
      ((if i.1 = j.1 then (1 : ℂ) else (q 1)⁻¹) * (if i.2 = j.2 then 1 else (q 0)⁻¹)) * f q := by
  rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
  cases i1 <;> cases j1 <;> cases i2 <;> cases j2 <;>
    simp only [k5Transition, k5FlipPi, k5FlipKappa, k5GraphU, k5Jet1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, d3b_p9_3, d3b_p9_4,
      Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at h0 h1 ⊢
  all_goals
    first
    | ring1
    | (have h0' := h0 (by decide); field_simp [h0']; ring1)

/-- Exact formula for `k5GraphU (k5Transition i j z)` in terms of `z` on `k5Overlap i j`. -/
private theorem d3b_fderiv_k5GraphU_transition_jet1 (i j : K5Chart)
    (f g : K5Dir → ℂ) (q : K5Dir)
    (h0 : i.2 ≠ j.2 → q 0 ≠ 0) (h1 : i.1 ≠ j.1 → q 1 ≠ 0) :
    let z0 := k5Jet1 f q
    let v : P9Pt := ![g q - q 0 * fderiv ℂ g q (Pi.single 0 1),
      fderiv ℂ g q (Pi.single 0 1), 0, -fderiv ℂ g q (Pi.single 1 1), 0]
    fderiv ℂ (fun z => k5GraphU (k5Transition i j z)) z0 v =
      ((if i.1 = j.1 then (1 : ℂ) else (q 1)⁻¹) * (if i.2 = j.2 then 1 else (q 0)⁻¹)) * g q := by
  intro z0 v
  have hline : ∀ t : ℂ, k5GraphU (k5Transition i j (z0 + t • v)) =
      ((if i.1 = j.1 then (1 : ℂ) else (q 1)⁻¹) * (if i.2 = j.2 then 1 else (q 0)⁻¹)) *
        (f q + t * g q) := by
    intro t
    have hveq : z0 + t • v =
        ![(f q + t * g q) - q 0 * (fderiv ℂ f q (Pi.single 0 1) + t * fderiv ℂ g q (Pi.single 0 1)),
          fderiv ℂ f q (Pi.single 0 1) + t * fderiv ℂ g q (Pi.single 0 1), q 0,
          -(fderiv ℂ f q (Pi.single 1 1) + t * fderiv ℂ g q (Pi.single 1 1)), q 1] := by
      ext k; fin_cases k <;> simp [z0, v, k5Jet1] <;> ring
    rw [hveq]
    rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
    cases i1 <;> cases j1 <;> cases i2 <;> cases j2 <;>
      simp only [k5Transition, k5FlipPi, k5FlipKappa, k5GraphU,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, d3b_p9_3, d3b_p9_4,
        Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at h0 h1 ⊢
    all_goals
      first
      | ring1
      | (have h0' := h0 (by decide); field_simp [h0']; ring1)
  have hAn : AnalyticAt ℂ (fun z => k5GraphU (k5Transition i j z)) z0 := by
    have hz2 : i.2 ≠ j.2 → z0 2 ≠ 0 := by simpa [z0, k5Jet1] using h0
    have hz4 : i.1 ≠ j.1 → z0 4 ≠ 0 := by simpa [z0, k5Jet1] using h1
    have htr : ∀ k : Fin 5, AnalyticAt ℂ (fun z => k5Transition i j z k) z0 := by
      intro k
      rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
      cases i1 <;> cases j1 <;> cases i2 <;> cases j2 <;>
        fin_cases k <;>
        simp only [k5Transition, k5FlipPi, k5FlipKappa,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, d3b_p9_3, d3b_p9_4, Matrix.head_cons,
          Matrix.tail_cons, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      all_goals
        first
        | exact d3b_an_proj _ z0
        | exact d3b_an_inv (d3b_an_proj _ z0) (hz2 (by decide))
        | exact d3b_an_inv (d3b_an_proj _ z0) (hz4 (by decide))
        | exact d3b_an_div (d3b_an_proj _ z0) (d3b_an_proj _ z0) (hz2 (by decide))
        | exact d3b_an_div (d3b_an_proj _ z0) (d3b_an_proj _ z0) (hz4 (by decide))
        | exact d3b_an_neg (d3b_an_add (d3b_an_add (d3b_an_proj _ z0)
            (d3b_an_mul (d3b_an_proj _ z0) (d3b_an_proj _ z0)))
            (d3b_an_mul (d3b_an_proj _ z0) (d3b_an_proj _ z0)))
        | exact d3b_an_neg (d3b_an_add (d3b_an_add (d3b_an_proj _ z0)
            (d3b_an_mul (d3b_an_inv (d3b_an_proj _ z0) (hz2 (by decide))) (d3b_an_proj _ z0)))
            (d3b_an_mul (d3b_an_proj _ z0)
              (d3b_an_div (d3b_an_proj _ z0) (d3b_an_proj _ z0) (hz2 (by decide)))))
    exact d3b_an_add (htr 0) (d3b_an_mul (htr 2) (htr 1))
  have hd1 : HasDerivAt (fun t : ℂ => k5GraphU (k5Transition i j (z0 + t • v)))
      (fderiv ℂ (fun z => k5GraphU (k5Transition i j z)) z0 v) 0 :=
    d3b_hasDerivAt_line (v := v) hAn
  have hd2 : HasDerivAt (fun t : ℂ =>
      ((if i.1 = j.1 then (1 : ℂ) else (q 1)⁻¹) * (if i.2 = j.2 then 1 else (q 0)⁻¹)) *
        (f q + t * g q))
      (((if i.1 = j.1 then (1 : ℂ) else (q 1)⁻¹) * (if i.2 = j.2 then 1 else (q 0)⁻¹)) * g q) 0 := by
    have hlin := (hasDerivAt_const (0 : ℂ) (f q)).add ((hasDerivAt_id (0 : ℂ)).mul_const (g q))
    rw [zero_add, one_mul] at hlin
    exact (hlin.const_mul _).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  exact hd1.unique (hd2.congr_of_eventuallyEq (Eventually.of_forall hline))

/-- Derivative of slots `2, 4` of `k5Transition i j` along a vector with `v 2 = 0, v 4 = 0` is `0`. -/
private theorem d3b_fderiv_k5Transition_dir_zero (i j : K5Chart) (z0 v : P9Pt)
    (hv2 : v 2 = 0) (hv4 : v 4 = 0)
    (hz2 : i.2 ≠ j.2 → z0 2 ≠ 0) (hz4 : i.1 ≠ j.1 → z0 4 ≠ 0) :
    fderiv ℂ (fun z => k5Transition i j z 2) z0 v = 0 ∧
    fderiv ℂ (fun z => k5Transition i j z 4) z0 v = 0 := by
  have hconst : ∀ t : ℂ, k5Transition i j (z0 + t • v) 2 = k5Transition i j z0 2 ∧
      k5Transition i j (z0 + t • v) 4 = k5Transition i j z0 4 := by
    intro t
    have h2 : (z0 + t • v) 2 = z0 2 := by simp [hv2]
    have h4 : (z0 + t • v) 4 = z0 4 := by simp [hv4]
    rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
    cases i1 <;> cases j1 <;> cases i2 <;> cases j2 <;>
      simp [k5Transition, k5FlipPi, k5FlipKappa, h2, h4]
  have hAn2 : AnalyticAt ℂ (fun z => k5Transition i j z 2) z0 := by
    rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
    cases i1 <;> cases j1 <;> cases i2 <;> cases j2 <;>
      simp only [k5Transition, k5FlipPi, k5FlipKappa,
        Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, d3b_p9_3, d3b_p9_4, Matrix.head_cons,
        Matrix.tail_cons, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    all_goals first | exact d3b_an_proj 2 z0 | exact d3b_an_inv (d3b_an_proj 2 z0) (hz2 (by decide))
  have hAn4 : AnalyticAt ℂ (fun z => k5Transition i j z 4) z0 := by
    rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
    cases i1 <;> cases j1 <;> cases i2 <;> cases j2 <;>
      simp only [k5Transition, k5FlipPi, k5FlipKappa,
        Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, d3b_p9_3, d3b_p9_4, Matrix.head_cons,
        Matrix.tail_cons, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    all_goals first | exact d3b_an_proj 4 z0 | exact d3b_an_inv (d3b_an_proj 4 z0) (hz4 (by decide))
  constructor
  · have hd1 := d3b_hasDerivAt_line (v := v) hAn2
    have hd2 := (hasDerivAt_const (0 : ℂ) (k5Transition i j z0 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => (hconst t).1)
    exact hd1.unique hd2
  · have hd1 := d3b_hasDerivAt_line (v := v) hAn4
    have hd2 := (hasDerivAt_const (0 : ℂ) (k5Transition i j z0 4)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => (hconst t).2)
    exact hd1.unique hd2

/-- `k5Tube δ R` is open in `P9Pt`. -/
private theorem d3b_isOpen_k5Tube (δ R : ℝ) : IsOpen (k5Tube δ R) := by
  unfold k5Tube
  exact (isOpen_lt (continuous_norm.comp (continuous_apply (0 : Fin 5))) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_apply (1 : Fin 5))) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_apply (3 : Fin 5))) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp (continuous_apply (2 : Fin 5))) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_apply (4 : Fin 5))) continuous_const))))

/-- `k5Overlap i j` is open in `P9Pt`. -/
private theorem d3b_isOpen_k5Overlap (i j : K5Chart) : IsOpen (k5Overlap i j) := by
  have heq : k5Overlap i j =
      (if i.1 ≠ j.1 then (fun z : P9Pt => z 4) ⁻¹' {c : ℂ | c ≠ 0} else Set.univ) ∩
      (if i.2 ≠ j.2 then (fun z : P9Pt => z 2) ⁻¹' {c : ℂ | c ≠ 0} else Set.univ) := by
    ext z; by_cases h1 : i.1 ≠ j.1 <;> by_cases h2 : i.2 ≠ j.2 <;> simp [k5Overlap, h1, h2]
  rw [heq]
  exact IsOpen.inter (by split_ifs; exact isOpen_ne.preimage (continuous_apply (4 : Fin 5)); exact isOpen_univ)
    (by split_ifs; exact isOpen_ne.preimage (continuous_apply (2 : Fin 5)); exact isOpen_univ)

/-- `k5Transition i j` is continuous on `k5Overlap i j`. -/
private theorem d3b_continuousOn_k5Transition (i j : K5Chart) :
    ContinuousOn (k5Transition i j) (k5Overlap i j) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro k
  have hc : ∀ m : Fin 5, ContinuousAt (fun x : P9Pt => x m) z := fun m => (continuous_apply m).continuousAt
  rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
  cases i1 <;> cases j1 <;> cases i2 <;> cases j2 <;> fin_cases k <;>
    simp only [k5Transition, k5FlipPi, k5FlipKappa, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  all_goals
    first
    | exact hc _
    | exact (hc 2).inv₀ (hz.2 (by decide))
    | exact (hc 4).inv₀ (hz.1 (by decide))
    | exact (hc _).div (hc 2) (hz.2 (by decide))
    | exact (hc _).div (hc 4) (hz.1 (by decide))
    | exact (((hc 0).add ((hc 2).mul (hc 1))).add ((hc 4).mul (hc 3))).neg
    | exact (((hc 1).add (((hc 2).inv₀ (hz.2 (by decide))).mul (hc 0))).add
        ((hc 4).mul ((hc 3).div (hc 2) (hz.2 (by decide))))).neg

/-- `supplementTubeOverlap δ R i j` is open in `P9Pt`. -/
private theorem d3b_isOpen_supplementTubeOverlap (δ R : ℝ) (i j : K5Chart) :
    IsOpen (supplementTubeOverlap δ R i j) := by
  have heq : supplementTubeOverlap δ R i j =
      k5Tube δ R ∩ (k5Overlap i j ∩ (k5Transition i j) ⁻¹' k5Tube δ R) := by
    ext z; simp only [supplementTubeOverlap, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [heq]
  exact (d3b_isOpen_k5Tube δ R).inter
    ((d3b_continuousOn_k5Transition i j).isOpen_inter_preimage
      (d3b_isOpen_k5Overlap i j) (d3b_isOpen_k5Tube δ R))

/-- Standalone bound: for small `rPt ≤ rPt0`, the flat 1-jet `k5Jet1 (ft2FlatScalar (false, false) x) q`
lands inside `supplementTubeOverlap (δ / 2) R1' (false, false) j` on every overlap annulus. -/
private theorem d3b_flat_jet1_in_overlap {δ R' R1' rPt0 : ℝ}
    (hδ : 0 < δ) (h1R' : 1 < R') (hR'R1 : R' < R1') (hrPt0 : 0 < rPt0) :
    ∃ rPt : ℝ, 0 < rPt ∧ rPt ≤ rPt0 ∧
      ∀ j : K5Chart, ∀ w : Fin 6 → ℂ,
        (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ ≤ rPt) →
        ‖w 4‖ ≤ R' → ‖w 5‖ ≤ R' →
        (j.2 = true → (R')⁻¹ ≤ ‖w 4‖) → (j.1 = true → (R')⁻¹ ≤ ‖w 5‖) →
        k5Jet1 (ft2FlatScalar (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))))
          ![w 4, w 5] ∈ supplementTubeOverlap (δ / 2) R1' (false, false) j := by
  let rPt : ℝ := min rPt0 (δ / (16 * R' ^ 3))
  have hrPt : 0 < rPt := lt_min hrPt0 (div_pos hδ (by positivity))
  refine ⟨rPt, hrPt, min_le_left _ _, fun j w hwx hw4 hw5 hlo4 hlo5 => ?_⟩
  have hrPt_bd : rPt ≤ δ / (16 * R' ^ 3) := min_le_right _ _
  have hR'pos : 0 < R' := lt_trans zero_lt_one h1R'
  have hR'ge1 : 1 ≤ R' := le_of_lt h1R'
  have hR'2 : 1 ≤ R' ^ 2 := by nlinarith
  have hR'3 : 1 ≤ R' ^ 3 := by nlinarith
  let x : MPt := fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))
  let q : K5Dir := ![w 4, w 5]
  have hx_le : ∀ idx : Index, ‖x idx‖ ≤ rPt := fun idx => hwx (finProdFinEquiv idx)
  have hfd0 : fderiv ℂ (ft2FlatScalar (false, false) x) q (Pi.single 0 1) =
      x (1, 0) + w 5 * x (1, 1) := by
    have hL : HasDerivAt (fun t : ℂ => ft2FlatScalar (false, false) x (q + t • Pi.single 0 1))
        (x (1, 0) + w 5 * x (1, 1)) 0 := by
      have hfun : (fun t : ℂ => ft2FlatScalar (false, false) x (q + t • Pi.single 0 1)) =
          (fun t : ℂ => (x (0, 0) + w 4 * x (1, 0) + w 5 * x (0, 1) + w 4 * w 5 * x (1, 1)) +
            t * (x (1, 0) + w 5 * x (1, 1))) := by
        funext t
        simp only [ft2FlatScalar, p1Hat, p1Other, Bool.false_eq_true, ↓reduceIte,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, q,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num; ring
      rw [hfun]
      have h1 := (hasDerivAt_const (0 : ℂ) (x (0, 0) + w 4 * x (1, 0) + w 5 * x (0, 1) + w 4 * w 5 * x (1, 1))).add
        ((hasDerivAt_id (0 : ℂ)).mul_const (x (1, 0) + w 5 * x (1, 1)))
      rw [zero_add, one_mul] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hAnf : AnalyticAt ℂ (ft2FlatScalar (false, false) x) q := by
      unfold ft2FlatScalar
      exact d3b_an_add (d3b_an_add (d3b_an_add analyticAt_const
        (d3b_an_mul (d3b_an_proj 0 q) analyticAt_const))
        (d3b_an_mul (d3b_an_proj 1 q) analyticAt_const))
        (d3b_an_mul (d3b_an_mul (d3b_an_proj 0 q) (d3b_an_proj 1 q)) analyticAt_const)
    exact (d3b_hasDerivAt_line hAnf).unique hL
  have hfd1 : fderiv ℂ (ft2FlatScalar (false, false) x) q (Pi.single 1 1) =
      x (0, 1) + w 4 * x (1, 1) := by
    have hL : HasDerivAt (fun t : ℂ => ft2FlatScalar (false, false) x (q + t • Pi.single 1 1))
        (x (0, 1) + w 4 * x (1, 1)) 0 := by
      have hfun : (fun t : ℂ => ft2FlatScalar (false, false) x (q + t • Pi.single 1 1)) =
          (fun t : ℂ => (x (0, 0) + w 4 * x (1, 0) + w 5 * x (0, 1) + w 4 * w 5 * x (1, 1)) +
            t * (x (0, 1) + w 4 * x (1, 1))) := by
        funext t
        simp only [ft2FlatScalar, p1Hat, p1Other, Bool.false_eq_true, ↓reduceIte,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, q,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num; ring
      rw [hfun]
      have h1 := (hasDerivAt_const (0 : ℂ) (x (0, 0) + w 4 * x (1, 0) + w 5 * x (0, 1) + w 4 * w 5 * x (1, 1))).add
        ((hasDerivAt_id (0 : ℂ)).mul_const (x (0, 1) + w 4 * x (1, 1)))
      rw [zero_add, one_mul] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hAnf : AnalyticAt ℂ (ft2FlatScalar (false, false) x) q := by
      unfold ft2FlatScalar
      exact d3b_an_add (d3b_an_add (d3b_an_add analyticAt_const
        (d3b_an_mul (d3b_an_proj 0 q) analyticAt_const))
        (d3b_an_mul (d3b_an_proj 1 q) analyticAt_const))
        (d3b_an_mul (d3b_an_mul (d3b_an_proj 0 q) (d3b_an_proj 1 q)) analyticAt_const)
    exact (d3b_hasDerivAt_line hAnf).unique hL
  have hj_eq : k5Jet1 (ft2FlatScalar (false, false) x) q =
      ![x (0, 0) + w 5 * x (0, 1), x (1, 0) + w 5 * x (1, 1), w 4,
        -(x (0, 1) + w 4 * x (1, 1)), w 5] := by
    ext k; fin_cases k
    · change ft2FlatScalar (false, false) x q - q 0 * fderiv ℂ (ft2FlatScalar (false, false) x) q (Pi.single 0 1) =
        x (0, 0) + w 5 * x (0, 1)
      rw [hfd0]
      simp only [ft2FlatScalar, p1Hat, p1Other, Bool.false_eq_true, ↓reduceIte,
        q, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · exact hfd0
    · rfl
    · change -fderiv ℂ (ft2FlatScalar (false, false) x) q (Pi.single 1 1) = -(x (0, 1) + w 4 * x (1, 1))
      rw [hfd1]
    · rfl
  rw [hj_eq]
  have hbd0 : ‖x (0, 0) + w 5 * x (0, 1)‖ ≤ 2 * R' * rPt := by
    calc ‖x (0, 0) + w 5 * x (0, 1)‖ ≤ ‖x (0, 0)‖ + ‖w 5‖ * ‖x (0, 1)‖ := by
          simpa [norm_mul] using norm_add_le (x (0, 0)) (w 5 * x (0, 1))
      _ ≤ rPt + R' * rPt := add_le_add (hx_le _) (mul_le_mul hw5 (hx_le _) (norm_nonneg _) (le_of_lt hR'pos))
      _ ≤ 2 * R' * rPt := by nlinarith
  have hbd1 : ‖x (1, 0) + w 5 * x (1, 1)‖ ≤ 2 * R' * rPt := by
    calc ‖x (1, 0) + w 5 * x (1, 1)‖ ≤ ‖x (1, 0)‖ + ‖w 5‖ * ‖x (1, 1)‖ := by
          simpa [norm_mul] using norm_add_le (x (1, 0)) (w 5 * x (1, 1))
      _ ≤ rPt + R' * rPt := add_le_add (hx_le _) (mul_le_mul hw5 (hx_le _) (norm_nonneg _) (le_of_lt hR'pos))
      _ ≤ 2 * R' * rPt := by nlinarith
  have hbd3 : ‖-(x (0, 1) + w 4 * x (1, 1))‖ ≤ 2 * R' * rPt := by
    rw [norm_neg]
    calc ‖x (0, 1) + w 4 * x (1, 1)‖ ≤ ‖x (0, 1)‖ + ‖w 4‖ * ‖x (1, 1)‖ := by
          simpa [norm_mul] using norm_add_le (x (0, 1)) (w 4 * x (1, 1))
      _ ≤ rPt + R' * rPt := add_le_add (hx_le _) (mul_le_mul hw4 (hx_le _) (norm_nonneg _) (le_of_lt hR'pos))
      _ ≤ 2 * R' * rPt := by nlinarith
  have h8lt : 8 * R' ^ 3 * rPt ≤ δ / 2 := by
    have : rPt * (16 * R' ^ 3) ≤ δ := (le_div_iff₀ (by positivity)).mp hrPt_bd
    linarith
  have h2R2lt : 2 * R' * rPt * R' < δ / 2 := by
    have hpos : 0 < R' ^ 2 * rPt := by positivity
    have h1 : 2 * R' ^ 2 * rPt < 8 * R' ^ 3 * rPt := by nlinarith
    linarith
  have h2lt : 2 * R' * rPt < δ / 2 := by
    have hpos : 0 < R' * rPt := mul_pos hR'pos hrPt
    have h1 : 2 * R' * rPt ≤ 2 * R' * rPt * R' := by nlinarith
    exact lt_of_le_of_lt h1 h2R2lt
  have h1pR : rPt + R' * rPt ≤ 2 * R' * rPt := by nlinarith
  have hw4_ne : j.2 = true → w 4 ≠ 0 := fun hj =>
    norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hR'pos) (hlo4 hj)))
  have hw5_ne : j.1 = true → w 5 ≠ 0 := fun hj =>
    norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hR'pos) (hlo5 hj)))
  have hinv4 : j.2 = true → ‖(w 4)⁻¹‖ ≤ R' := fun hj => by
    rw [norm_inv]
    exact (inv_le_comm₀ (norm_pos_iff.mpr (hw4_ne hj)) hR'pos).mpr (hlo4 hj)
  have hinv5 : j.1 = true → ‖(w 5)⁻¹‖ ≤ R' := fun hj => by
    rw [norm_inv]
    exact (inv_le_comm₀ (norm_pos_iff.mpr (hw5_ne hj)) hR'pos).mpr (hlo5 hj)
  refine ⟨⟨lt_of_le_of_lt hbd0 h2lt, lt_of_le_of_lt hbd1 h2lt, lt_of_le_of_lt hbd3 h2lt,
      lt_of_le_of_lt hw4 hR'R1, lt_of_le_of_lt hw5 hR'R1⟩, ?_, ?_⟩
  · refine ⟨fun h => hw5_ne (by cases h1 : j.1 <;> simp [h1] at h ⊢),
      fun h => hw4_ne (by cases h2 : j.2 <;> simp [h2] at h ⊢)⟩
  · rcases j with ⟨j1, j2⟩
    cases j1 <;> cases j2
    · simp only [k5Transition, ↓reduceIte]
      exact ⟨lt_of_le_of_lt hbd0 h2lt, lt_of_le_of_lt hbd1 h2lt, lt_of_le_of_lt hbd3 h2lt,
        lt_of_le_of_lt hw4 hR'R1, lt_of_le_of_lt hw5 hR'R1⟩
    · simp only [k5Transition, k5FlipKappa, ↓reduceIte, Bool.false_eq_true, k5Tube, Set.mem_ofPred_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      have hi4 := hinv4 rfl
      have hdiv3 : ‖-(x (0, 1) + w 4 * x (1, 1)) / w 4‖ < δ / 2 := by
        rw [div_eq_mul_inv, norm_mul]
        exact lt_of_le_of_lt (mul_le_mul hbd3 hi4 (norm_nonneg _) (by positivity)) h2R2lt
      exact ⟨lt_of_le_of_lt hbd1 h2lt, lt_of_le_of_lt hbd0 h2lt, hdiv3,
        lt_of_le_of_lt hi4 hR'R1, lt_of_le_of_lt hw5 hR'R1⟩
    · simp only [k5Transition, k5FlipPi, ↓reduceIte, Bool.false_eq_true, k5Tube, Set.mem_ofPred_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      have hi5 := hinv5 rfl
      have hd0 : ‖(x (0, 0) + w 5 * x (0, 1)) / w 5‖ < δ / 2 := by
        rw [div_eq_mul_inv, norm_mul]
        exact lt_of_le_of_lt (mul_le_mul hbd0 hi5 (norm_nonneg _) (by positivity)) h2R2lt
      have hd1 : ‖(x (1, 0) + w 5 * x (1, 1)) / w 5‖ < δ / 2 := by
        rw [div_eq_mul_inv, norm_mul]
        exact lt_of_le_of_lt (mul_le_mul hbd1 hi5 (norm_nonneg _) (by positivity)) h2R2lt
      have hs : ‖-(x (0, 0) + w 5 * x (0, 1) + w 4 * (x (1, 0) + w 5 * x (1, 1)) +
          w 5 * -(x (0, 1) + w 4 * x (1, 1)))‖ < δ / 2 := by
        have heq : -(x (0, 0) + w 5 * x (0, 1) + w 4 * (x (1, 0) + w 5 * x (1, 1)) +
            w 5 * -(x (0, 1) + w 4 * x (1, 1))) = -(x (0, 0) + w 4 * x (1, 0)) := by ring
        rw [heq, norm_neg]
        have hle : ‖x (0, 0) + w 4 * x (1, 0)‖ ≤ rPt + R' * rPt := by
          calc ‖x (0, 0) + w 4 * x (1, 0)‖ ≤ ‖x (0, 0)‖ + ‖w 4‖ * ‖x (1, 0)‖ := by
                simpa [norm_mul] using norm_add_le (x (0, 0)) (w 4 * x (1, 0))
            _ ≤ rPt + R' * rPt := add_le_add (hx_le _)
                (mul_le_mul hw4 (hx_le _) (norm_nonneg _) (le_of_lt hR'pos))
        exact lt_of_le_of_lt (le_trans hle h1pR) h2lt
      exact ⟨hd0, hd1, hs, lt_of_le_of_lt hw4 hR'R1, lt_of_le_of_lt hi5 hR'R1⟩
    · simp only [k5Transition, k5FlipPi, k5FlipKappa, ↓reduceIte, Bool.false_eq_true, k5Tube,
        Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      have hi4 := hinv4 rfl; have hi5 := hinv5 rfl
      have hd0 : ‖(x (1, 0) + w 5 * x (1, 1)) / w 5‖ < δ / 2 := by
        rw [div_eq_mul_inv, norm_mul]
        exact lt_of_le_of_lt (mul_le_mul hbd1 hi5 (norm_nonneg _) (by positivity)) h2R2lt
      have hd1 : ‖(x (0, 0) + w 5 * x (0, 1)) / w 5‖ < δ / 2 := by
        rw [div_eq_mul_inv, norm_mul]
        exact lt_of_le_of_lt (mul_le_mul hbd0 hi5 (norm_nonneg _) (by positivity)) h2R2lt
      have hs : ‖-(x (1, 0) + w 5 * x (1, 1) + (w 4)⁻¹ * (x (0, 0) + w 5 * x (0, 1)) +
          w 5 * (-(x (0, 1) + w 4 * x (1, 1)) / w 4))‖ < δ / 2 := by
        have hw4ne := hw4_ne rfl
        have heq : -(x (1, 0) + w 5 * x (1, 1) + (w 4)⁻¹ * (x (0, 0) + w 5 * x (0, 1)) +
            w 5 * (-(x (0, 1) + w 4 * x (1, 1)) / w 4)) = -(x (1, 0) + (w 4)⁻¹ * x (0, 0)) := by
          field_simp [hw4ne]; ring
        rw [heq, norm_neg]
        have hle : ‖x (1, 0) + (w 4)⁻¹ * x (0, 0)‖ ≤ rPt + R' * rPt := by
          calc ‖x (1, 0) + (w 4)⁻¹ * x (0, 0)‖ ≤ ‖x (1, 0)‖ + ‖(w 4)⁻¹‖ * ‖x (0, 0)‖ := by
                simpa [norm_mul] using norm_add_le (x (1, 0)) ((w 4)⁻¹ * x (0, 0))
            _ ≤ rPt + R' * rPt := add_le_add (hx_le _)
                (mul_le_mul hi4 (hx_le _) (norm_nonneg _) (le_of_lt hR'pos))
        exact lt_of_le_of_lt (le_trans hle h1pR) h2lt
      exact ⟨hd0, hd1, hs, lt_of_le_of_lt hi4 hR'R1, lt_of_le_of_lt hi5 hR'R1⟩

/-- Standalone Step A of Clause 1: on each overlap annulus `Uann j ⊆ U6s`, establish the
`𝒪(1, 1)` gluing congruence `(mul0 j w) * g (false, false) w - g j (swap_w j w) ∈ k5LocIdeal S6 Uann (Dnew + 1)`.
Extracted from `d3b_clause1_contact_to_graph` to stay well under the 200k heartbeat limit. -/
private theorem d3b_clause1_stepA_glue
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {M d L : ℕ} (hLM : L + 1 ≤ M)
    (C₁ C₂ : GenerationStage M) (R₁ R₂ : SourceStageReadout)
    (δ R R1' R' rPt0 Rann rPt rε_g rε : ℝ)
    (hδ : 0 < δ) (_hR : 1 < R) (_h1R1 : 1 < R1') (hR1R : R1' < R)
    (h1R' : 1 < R') (_hR'R1 : R' < R1') (hR'_le : R' ≤ min R₁.directionRadius R₂.directionRadius)
    (hrPt0 : 0 < rPt0) (hrPt0_le : rPt0 < min R₁.pointRadius R₂.pointRadius)
    (h1Rann : 1 < Rann) (hRannR' : Rann < R')
    (_hrPt : 0 < rPt) (hrPt_le0 : rPt ≤ rPt0)
    (_hrε_g : 0 < rε_g) (hrε : 0 < rε) (hrε_le_g : rε ≤ rε_g)
    (hSR₁ : IsSourceStageReadout C₁ R₁) (hSR₂ : IsSourceStageReadout C₂ R₂)
    (hOvSub : ∀ i j, supplementTubeOverlap δ R i j ⊆ C₁.overlap i j ∩ C₂.overlap i j)
    (hPtJet : ∀ i j (q : Fin 5),
      ContactNormalJetEq M (d + M * (M + 1)) (supplementTubeOverlap δ R i j)
        (fun z => C₁.point i j z q) (fun z => C₂.point i j z q))
    (hG0₁ : ∀ i, ∀ x ∈ ball (0 : MPt) R₁.pointRadius, ∀ q : K5Dir, ‖q‖ < R₁.directionRadius →
      R₁.lift.graph 0 i x q = ft2FlatScalar i x q)
    (hG0₂ : ∀ i, ∀ x ∈ ball (0 : MPt) R₂.pointRadius, ∀ q : K5Dir, ‖q‖ < R₂.directionRadius →
      R₂.lift.graph 0 i x q = ft2FlatScalar i x q)
    (hφ0 : ∀ i j, ∀ z ∈ supplementTubeOverlap δ R i j,
      (match R₁.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) = k5Transition i j z ∧
      (match R₂.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) = k5Transition i j z)
    (_hJetInTube : ∀ j : K5Chart, ∀ w : Fin 6 → ℂ,
      (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ ≤ rPt) → ‖w 4‖ ≤ R' → ‖w 5‖ ≤ R' →
      (j.2 = true → (R')⁻¹ ≤ ‖w 4‖) → (j.1 = true → (R')⁻¹ ≤ ‖w 5‖) →
      k5Jet1 (ft2FlatScalar (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5] ∈
        supplementTubeOverlap (δ / 2) R1' (false, false) j)
    (U6 : Set (Fin 6 → ℂ))
    (hU6s_open : IsOpen {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'})
    (hU6s_sub : {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'} ⊆ U6)
    (hGAn_U6 : ∀ i,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => R₁.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]) (ball 0 rε_g ×ˢ U6) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => R₂.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]) (ball 0 rε_g ×ˢ U6))
    (hAll : ∀ j : K5Chart,
      let Vj := supplementTubeOverlap (δ / 2) R1' (false, false) j
      (∀ m : Fin 5,
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => (match R₁.lift.raw u.1 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ (false, false) j u.2) m) (ball 0 rε ×ˢ Vj) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => (match R₂.lift.raw u.1 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ (false, false) j u.2) m) (ball 0 rε ×ˢ Vj)) ∧
      ∀ w ∈ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'},
        (j.2 = true → (Rann)⁻¹ < ‖w 4‖) → (j.1 = true → (Rann)⁻¹ < ‖w 5‖) →
        ∀ ε ∈ ball (0 : ℂ) rε,
          let x : MPt := fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))
          let q : K5Dir := ![w 4, w 5]
          let j1 := k5Jet1 (R₁.lift.graph ε (false, false) x) q
          let j2 := k5Jet1 (R₂.lift.graph ε (false, false) x) q
          j1 ∈ Vj ∧ j2 ∈ Vj ∧
          ‖(match R₁.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ (false, false) j j1) 2‖ < R1' ∧
          ‖(match R₁.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ (false, false) j j1) 4‖ < R1' ∧
          ‖(match R₂.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ (false, false) j j2) 2‖ < R1' ∧
          ‖(match R₂.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ (false, false) j j2) 4‖ < R1')
    (ih' : ∀ i : K5Chart, D3bJetEq ({0, 1, 2, 3} : Finset (Fin 6))
      {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'} L (d + M * (M + 1) - L * (L + 1))
      (fun u : ℂ × (Fin 6 → ℂ) => R₁.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5])
      (fun u : ℂ × (Fin 6 → ℂ) => R₂.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]))
    (hgAn : ∀ i, AnalyticOnNhd ℂ (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
      R₁.lift.graph ε i (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5] -
      R₂.lift.graph ε i (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5]) (L + 1))
      {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}) :
    let U6s : Set (Fin 6 → ℂ) := {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}
    let g : K5Chart → (Fin 6 → ℂ) → ℂ := fun i w => ampTaylorCoeff (fun ε =>
      R₁.lift.graph ε i (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5] -
      R₂.lift.graph ε i (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5]) (L + 1)
    ∀ j : K5Chart,
      let Uann : Set (Fin 6 → ℂ) :=
        {w ∈ U6s | (j.2 = true → (Rann)⁻¹ < ‖w 4‖) ∧ (j.1 = true → (Rann)⁻¹ < ‖w 5‖)}
      (fun w : Fin 6 → ℂ =>
        ((if false = j.1 then (1 : ℂ) else (w 5)⁻¹) * (if false = j.2 then 1 else (w 4)⁻¹)) *
          g (false, false) w -
        g j (Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k))
          ![if false = j.2 then w 4 else (w 4)⁻¹, if false = j.1 then w 5 else (w 5)⁻¹])) ∈
        k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6)) Uann ((d + M * (M + 1) - (L + 1) * (L + 2)) + 1) := by
  let S6 : Finset (Fin 6) := {0, 1, 2, 3}
  let U6s : Set (Fin 6 → ℂ) := {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}
  let φ₁ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt := fun ε i j z =>
    match R₁.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z
  let φ₂ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt := fun ε i j z =>
    match R₂.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z
  let G₁ : K5Chart → ℂ × (Fin 6 → ℂ) → ℂ := fun i u =>
    R₁.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]
  let G₂ : K5Chart → ℂ × (Fin 6 → ℂ) → ℂ := fun i u =>
    R₂.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]
  let g : K5Chart → (Fin 6 → ℂ) → ℂ := fun i w => ampTaylorCoeff (fun ε => G₁ i (ε, w) - G₂ i (ε, w)) (L + 1)
  let Dprev : ℕ := d + M * (M + 1) - L * (L + 1)
  let Dnew : ℕ := d + M * (M + 1) - (L + 1) * (L + 2)
  have hD_rel : Dnew = Dprev - 2 * (L + 1) := by
    have hle1 : (L + 1) * (L + 2) ≤ M * (M + 1) := Nat.mul_le_mul hLM (Nat.add_le_add_right hLM 1)
    have hstep : (L + 1) * (L + 2) = L * (L + 1) + 2 * (L + 1) := by ring
    omega
  have hDprev_ge : 2 * (L + 1) ≤ Dprev := by
    have hle1 : (L + 1) * (L + 2) ≤ M * (M + 1) := Nat.mul_le_mul hLM (Nat.add_le_add_right hLM 1)
    have hstep : (L + 1) * (L + 2) = L * (L + 1) + 2 * (L + 1) := by ring
    omega
  have hDprev_le : Dprev ≤ d + M * (M + 1) := Nat.sub_le _ _
  change ∀ j : K5Chart,
    let Uann : Set (Fin 6 → ℂ) :=
      {w ∈ U6s | (j.2 = true → (Rann)⁻¹ < ‖w 4‖) ∧ (j.1 = true → (Rann)⁻¹ < ‖w 5‖)}
    (fun w : Fin 6 → ℂ =>
      ((if false = j.1 then (1 : ℂ) else (w 5)⁻¹) * (if false = j.2 then 1 else (w 4)⁻¹)) *
        g (false, false) w -
      g j (Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k))
        ![if false = j.2 then w 4 else (w 4)⁻¹, if false = j.1 then w 5 else (w 5)⁻¹])) ∈
      k5LocIdeal S6 Uann (Dnew + 1)
  intro j Uann
  have hUann_open : IsOpen Uann := by
    have heq : Uann = U6s ∩
        ((if j.2 = true then {w : Fin 6 → ℂ | (Rann)⁻¹ < ‖w 4‖} else Set.univ) ∩
         (if j.1 = true then {w : Fin 6 → ℂ | (Rann)⁻¹ < ‖w 5‖} else Set.univ)) := by
      ext w; by_cases h1 : j.2 = true <;> by_cases h2 : j.1 = true <;> simp [Uann, h1, h2, and_assoc] <;> tauto
    rw [heq]
    exact hU6s_open.inter
      (IsOpen.inter (by split_ifs; exact isOpen_lt continuous_const (continuous_norm.comp (continuous_apply (4 : Fin 6))); exact isOpen_univ)
       (by split_ifs; exact isOpen_lt continuous_const (continuous_norm.comp (continuous_apply (5 : Fin 6))); exact isOpen_univ))
  have hUann_sub : Uann ⊆ U6s := fun _ hw => hw.1
  -- Define perturbed functions `h₁ i (ε, w) := G₁ i (ε, w) - ε^(L+1) * g i w`, `h₂ i := G₂ i`
  let h₁ : K5Chart → ℂ × (Fin 6 → ℂ) → ℂ := fun i u => G₁ i u - u.1 ^ (L + 1) * g i u.2
  have hh1An_U6 : ∀ i, AnalyticOnNhd ℂ (h₁ i) (ball 0 rε ×ˢ U6s) := fun i =>
    d3b_anOn_sub ((hGAn_U6 i).1.mono (prod_mono (Metric.ball_subset_ball hrε_le_g) hU6s_sub))
      (fun u hu => d3b_an_mul (d3b_an_comp_of analyticAt_fst (d3b_an_pow_id (L + 1) u.1))
        (d3b_an_comp_of analyticAt_snd (hgAn i u.2 hu.2)))
  -- `h₁ i` and `G₂ i` have `D3bJetEq S6 U6s (L + 1) Dprev`!
  have hh_eq : ∀ i, D3bJetEq S6 U6s (L + 1) Dprev (h₁ i) (G₂ i) := by
    intro i l hl
    by_cases hlt : l ≤ L
    · refine (hId 6 S6 U6s hU6s_open).2.2.2.2.2.2.2.2.2.1 _ _ _ (ih' i l hlt) fun w hw => ?_
      have h1 := ((hGAn_U6 i).1.mono (prod_mono (Metric.ball_subset_ball hrε_le_g) hU6s_sub))
      have h2 := ((hGAn_U6 i).2.mono (prod_mono (Metric.ball_subset_ball hrε_le_g) hU6s_sub))
      have hf1 : AnalyticAt ℂ (fun ε => G₁ i (ε, w) - G₂ i (ε, w)) 0 :=
        d3b_an_sub (d3b_an_slice_fst (h1 (0, w) ⟨Metric.mem_ball_self hrε, hw⟩))
          (d3b_an_slice_fst (h2 (0, w) ⟨Metric.mem_ball_self hrε, hw⟩))
      have hf2 : AnalyticAt ℂ (fun ε => ε ^ (L + 1) * g i w) 0 :=
        d3b_an_mul (d3b_an_pow_id (L + 1) 0) analyticAt_const
      have hrew : (fun ε => h₁ i (ε, w) - G₂ i (ε, w)) =
          (fun ε => (G₁ i (ε, w) - G₂ i (ε, w)) - ε ^ (L + 1) * g i w) := by
        funext ε; simp [h₁]; ring
      rw [hrew, d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hf1 hf2 l,
        d3b_ampTaylorCoeff_pow_mul hTrunc hRing hBasic (L + 1) analyticAt_const l]
      have hnot : ¬(L + 1 ≤ l) := by omega
      simp [hnot]; rfl
    · have hle : l = L + 1 := by omega
      subst hle
      refine (hId 6 S6 U6s hU6s_open).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero hU6s_open _)
        fun w hw => ?_
      have h1 := ((hGAn_U6 i).1.mono (prod_mono (Metric.ball_subset_ball hrε_le_g) hU6s_sub))
      have h2 := ((hGAn_U6 i).2.mono (prod_mono (Metric.ball_subset_ball hrε_le_g) hU6s_sub))
      have hf1 : AnalyticAt ℂ (fun ε => G₁ i (ε, w) - G₂ i (ε, w)) 0 :=
        d3b_an_sub (d3b_an_slice_fst (h1 (0, w) ⟨Metric.mem_ball_self hrε, hw⟩))
          (d3b_an_slice_fst (h2 (0, w) ⟨Metric.mem_ball_self hrε, hw⟩))
      have hf2 : AnalyticAt ℂ (fun ε => ε ^ (L + 1) * g i w) 0 :=
        d3b_an_mul (d3b_an_pow_id (L + 1) 0) analyticAt_const
      have hrew : (fun ε => h₁ i (ε, w) - G₂ i (ε, w)) =
          (fun ε => (G₁ i (ε, w) - G₂ i (ε, w)) - ε ^ (L + 1) * g i w) := by
        funext ε; simp [h₁]; ring
      rw [hrew, d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hf1 hf2 (L + 1),
        d3b_ampTaylorCoeff_pow_mul hTrunc hRing hBasic (L + 1) analyticAt_const (L + 1)]
      simp [g, ampTaylorCoeff]
  -- Use local `k5LocIdeal` sheaf property on `Uann`!
  refine (hId 6 S6 Uann hUann_open).2.2.2.2.2.2.2.2.2.2.2 (Dnew + 1) _ fun w0 hw0 => ?_
  let Vj : Set P9Pt := supplementTubeOverlap (δ / 2) R1' (false, false) j
  have hVopen : IsOpen Vj := d3b_isOpen_supplementTubeOverlap (δ / 2) R1' (false, false) j
  let J_of : (ℂ × (Fin 6 → ℂ) → ℂ) → ℂ × (Fin 6 → ℂ) → P9Pt := fun F u =>
    ![F u - u.2 4 * k5PD 4 (fun y => F (u.1, y)) u.2,
      k5PD 4 (fun y => F (u.1, y)) u.2, u.2 4,
      -k5PD 5 (fun y => F (u.1, y)) u.2, u.2 5]
  have hJ_an : ∀ (F : ℂ × (Fin 6 → ℂ) → ℂ),
      AnalyticOnNhd ℂ F (ball 0 rε ×ˢ U6s) →
      ∀ m : Fin 5, AnalyticOnNhd ℂ (fun u => J_of F u m) (ball 0 rε ×ˢ U6s) := by
    intro F hF m
    have h4 := d3b_an_k5PD_joint hU6s_open hrε hF 4
    have h5 := d3b_an_k5PD_joint hU6s_open hrε hF 5
    fin_cases m
    · exact fun u hu => d3b_an_sub (hF u hu)
        (d3b_an_mul (d3b_an_comp_of analyticAt_snd (d3b_an_proj 4 u.2)) (h4 u hu))
    · exact h4
    · exact fun u _ => d3b_an_comp_of analyticAt_snd (d3b_an_proj 4 u.2)
    · exact fun u hu => d3b_an_neg (h5 u hu)
    · exact fun u _ => d3b_an_comp_of analyticAt_snd (d3b_an_proj 5 u.2)
  have hJ_eq_jet1 : ∀ (F : ℂ × (Fin 6 → ℂ) → ℂ) (Rlift : ℂ → K5Chart → MPt → K5Dir → ℂ),
      (∀ u, F u = Rlift u.1 (false, false) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]) →
      AnalyticOnNhd ℂ F (ball 0 rε ×ˢ U6s) →
      ∀ u ∈ ball (0 : ℂ) rε ×ˢ U6s,
        J_of F u = k5Jet1 (Rlift u.1 (false, false) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))) ![u.2 4, u.2 5] := by
    intro F Rlift hFeq hF u hu
    have hslice : AnalyticOnNhd ℂ (fun y => F (u.1, y)) U6s :=
      fun y hy => d3b_an_slice_snd (hF (u.1, y) ⟨hu.1, hy⟩)
    have hpd := d3b_k5Jet1_in_fin6 hU6s_open hslice hu.2
    have hfeq : (fun q' : K5Dir => F (u.1, Fin.append (fun k : Fin 4 => u.2 (Fin.castAdd 2 k)) q')) =
        Rlift u.1 (false, false) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) := by
      funext q'; rw [hFeq]; congr 1
      · ext idx; simp [Fin.append_left]
      · ext s; fin_cases s <;> simp [d3b_append_4, d3b_append_5]
    rw [hfeq] at hpd
    ext m; fin_cases m
    · simp [J_of, k5Jet1, hpd.1, hFeq u]
    · simp [J_of, k5Jet1, hpd.1]
    · simp [J_of, k5Jet1]
    · simp [J_of, k5Jet1, hpd.2]
    · simp [J_of, k5Jet1]
  have hG1_an := (hGAn_U6 (false, false)).1.mono (prod_mono (Metric.ball_subset_ball hrε_le_g) hU6s_sub)
  have hG2_an := (hGAn_U6 (false, false)).2.mono (prod_mono (Metric.ball_subset_ball hrε_le_g) hU6s_sub)
  have hG1j_an := (hGAn_U6 j).1.mono (prod_mono (Metric.ball_subset_ball hrε_le_g) hU6s_sub)
  have hG2j_an := (hGAn_U6 j).2.mono (prod_mono (Metric.ball_subset_ball hrε_le_g) hU6s_sub)
  have hJ_h1_0 : ∀ w ∈ U6s, J_of (h₁ (false, false)) (0, w) = J_of (G₁ (false, false)) (0, w) := by
    intro w _
    have heq : (fun y => h₁ (false, false) (0, y)) = (fun y => G₁ (false, false) (0, y)) := by
      funext y; simp [h₁, zero_pow (Nat.succ_ne_zero L)]
    simp [J_of, heq, congrFun heq w]
  have hJ0_eq12 : ∀ w ∈ U6s, J_of (G₁ (false, false)) (0, w) = J_of (G₂ (false, false)) (0, w) := by
    intro w hw
    have heq : (fun y => G₁ (false, false) (0, y)) =ᶠ[𝓝 w] (fun y => G₂ (false, false) (0, y)) := by
      filter_upwards [hU6s_open.mem_nhds hw] with y hy
      have hx1 : (fun idx => y (Fin.castAdd 2 (finProdFinEquiv idx))) ∈ ball (0 : MPt) R₁.pointRadius := by
        rw [Metric.mem_ball, dist_zero_right]
        refine lt_of_lt_of_le ?_ (le_trans (le_of_lt hrPt0_le) (min_le_left _ _))
        rw [pi_norm_lt_iff hrPt0]; intro idx; exact lt_of_lt_of_le (hy.1 _) hrPt_le0
      have hx2 : (fun idx => y (Fin.castAdd 2 (finProdFinEquiv idx))) ∈ ball (0 : MPt) R₂.pointRadius := by
        rw [Metric.mem_ball, dist_zero_right]
        refine lt_of_lt_of_le ?_ (le_trans (le_of_lt hrPt0_le) (min_le_right _ _))
        rw [pi_norm_lt_iff hrPt0]; intro idx; exact lt_of_lt_of_le (hy.1 _) hrPt_le0
      have hq1 : ‖(![y 4, y 5] : K5Dir)‖ < R₁.directionRadius := by
        refine lt_of_lt_of_le ?_ (le_trans hR'_le (min_le_left _ _))
        rw [pi_norm_lt_iff (lt_trans zero_lt_one h1R')]; intro k; fin_cases k <;> [exact hy.2.1; exact hy.2.2]
      have hq2 : ‖(![y 4, y 5] : K5Dir)‖ < R₂.directionRadius := by
        refine lt_of_lt_of_le ?_ (le_trans hR'_le (min_le_right _ _))
        rw [pi_norm_lt_iff (lt_trans zero_lt_one h1R')]; intro k; fin_cases k <;> [exact hy.2.1; exact hy.2.2]
      simp only [G₁, G₂, hG0₁ _ _ hx1 _ hq1, hG0₂ _ _ hx2 _ hq2]
    have hv := heq.self_of_nhds
    have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) heq
    ext m; fin_cases m <;> simp [J_of, k5PD, hv, hfd]
  have hJ0_mem : J_of (h₁ (false, false)) (0, w0) ∈ Vj := by
    rw [hJ_h1_0 w0 hw0.1, hJ_eq_jet1 _ _ (fun _ => rfl) hG1_an (0, w0) ⟨Metric.mem_ball_self hrε, hw0.1⟩]
    exact ((hAll j).2 w0 hw0.1 hw0.2.1 hw0.2.2 0 (Metric.mem_ball_self hrε)).1
  have hVsub : Vj ⊆ supplementTubeOverlap δ R (false, false) j := by
    intro z hz
    have hR1R : R1' < R := hR1R
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2.1], by linarith [hz.1.2.2.1],
        lt_trans hz.1.2.2.2.1 hR1R, lt_trans hz.1.2.2.2.2 hR1R⟩, hz.2.1,
      ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2.1], by linarith [hz.2.2.2.2.1],
        lt_trans hz.2.2.2.2.2.1 hR1R, lt_trans hz.2.2.2.2.2.2 hR1R⟩⟩
  let Q_h1 : ℂ × (Fin 6 → ℂ) → (Fin 6 → ℂ) := fun u =>
    Fin.append (fun k : Fin 4 => u.2 (Fin.castAdd 2 k))
      ![φ₁ u.1 (false, false) j (J_of (h₁ (false, false)) u) 2,
        φ₁ u.1 (false, false) j (J_of (h₁ (false, false)) u) 4]
  let Q_G1 : ℂ × (Fin 6 → ℂ) → (Fin 6 → ℂ) := fun u =>
    Fin.append (fun k : Fin 4 => u.2 (Fin.castAdd 2 k))
      ![φ₁ u.1 (false, false) j (J_of (G₁ (false, false)) u) 2,
        φ₁ u.1 (false, false) j (J_of (G₁ (false, false)) u) 4]
  let Q_2 : ℂ × (Fin 6 → ℂ) → (Fin 6 → ℂ) := fun u =>
    Fin.append (fun k : Fin 4 => u.2 (Fin.castAdd 2 k))
      ![φ₂ u.1 (false, false) j (J_of (G₂ (false, false)) u) 2,
        φ₂ u.1 (false, false) j (J_of (G₂ (false, false)) u) 4]
  have hQ0_formula : ∀ w ∈ Uann,
      Q_h1 (0, w) = Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k))
        ![if false = j.2 then w 4 else (w 4)⁻¹, if false = j.1 then w 5 else (w 5)⁻¹] ∧
      Q_G1 (0, w) = Q_h1 (0, w) ∧ Q_2 (0, w) = Q_h1 (0, w) ∧ Q_h1 (0, w) ∈ U6s := by
    intro w hw
    have hJm : J_of (G₁ (false, false)) (0, w) ∈ Vj := by
      rw [hJ_eq_jet1 _ _ (fun _ => rfl) hG1_an (0, w) ⟨Metric.mem_ball_self hrε, hw.1⟩]
      exact ((hAll j).2 w hw.1 hw.2.1 hw.2.2 0 (Metric.mem_ball_self hrε)).1
    have hφ1_0 := (hφ0 (false, false) j _ (hVsub hJm)).1
    have hφ2_0 := (hφ0 (false, false) j _ (hVsub hJm)).2
    have h2eq : k5Transition (false, false) j (J_of (G₁ (false, false)) (0, w)) 2 =
        if false = j.2 then w 4 else (w 4)⁻¹ := by
      rcases j with ⟨j1, j2⟩
      cases j1 <;> cases j2 <;> simp [k5Transition, k5FlipPi, k5FlipKappa, J_of]
    have h4eq : k5Transition (false, false) j (J_of (G₁ (false, false)) (0, w)) 4 =
        if false = j.1 then w 5 else (w 5)⁻¹ := by
      rcases j with ⟨j1, j2⟩
      cases j1 <;> cases j2 <;> simp [k5Transition, k5FlipPi, k5FlipKappa, J_of]
    have hQ1 : Q_h1 (0, w) = Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k))
        ![if false = j.2 then w 4 else (w 4)⁻¹, if false = j.1 then w 5 else (w 5)⁻¹] := by
      simp only [Q_h1, φ₁, hJ_h1_0 w hw.1, hφ1_0, h2eq, h4eq]
    have hQG : Q_G1 (0, w) = Q_h1 (0, w) := by simp only [Q_G1, Q_h1, hJ_h1_0 w hw.1]
    have hQ2 : Q_2 (0, w) = Q_h1 (0, w) := by
      simp only [Q_2, Q_h1, φ₁, φ₂, hJ_h1_0 w hw.1, ← hJ0_eq12 w hw.1, hφ1_0, hφ2_0]
    have hmem : Q_h1 (0, w) ∈ U6s := by
      rw [hQ1]
      refine ⟨fun k => by simpa [Fin.append_left] using hw.1.1 k, ?_, ?_⟩
      · simp only [d3b_append_4, Matrix.cons_val_zero]
        cases hj2 : j.2
        · simp [hw.1.2.1]
        · simp only [Bool.false_eq_true, ↓reduceIte, norm_inv]
          have hlo := hw.2.1 hj2
          have hpos : 0 < ‖w 4‖ := lt_trans (inv_pos.mpr (lt_trans zero_lt_one h1Rann)) hlo
          exact lt_trans ((inv_lt_comm₀ hpos (lt_trans zero_lt_one h1Rann)).mpr hlo) hRannR'
      · simp only [d3b_append_5,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        cases hj1 : j.1
        · simp [hw.1.2.2]
        · simp only [Bool.false_eq_true, ↓reduceIte, norm_inv]
          have hlo := hw.2.2 hj1
          have hpos : 0 < ‖w 5‖ := lt_trans (inv_pos.mpr (lt_trans zero_lt_one h1Rann)) hlo
          exact lt_trans ((inv_lt_comm₀ hpos (lt_trans zero_lt_one h1Rann)).mpr hlo) hRannR'
    exact ⟨hQ1, hQG, hQ2, hmem⟩
  have hJh1_cont : ContinuousAt (J_of (h₁ (false, false))) (0, w0) :=
    (d3b_an_pi fun m => hJ_an _ (hh1An_U6 (false, false)) m (0, w0)
      ⟨Metric.mem_ball_self hrε, hw0.1⟩).continuousAt
  have hJG1_cont : ContinuousAt (J_of (G₁ (false, false))) (0, w0) :=
    (d3b_an_pi fun m => hJ_an _ hG1_an m (0, w0) ⟨Metric.mem_ball_self hrε, hw0.1⟩).continuousAt
  have hJG2_cont : ContinuousAt (J_of (G₂ (false, false))) (0, w0) :=
    (d3b_an_pi fun m => hJ_an _ hG2_an m (0, w0) ⟨Metric.mem_ball_self hrε, hw0.1⟩).continuousAt
  have hQ_cont : ContinuousAt Q_h1 (0, w0) ∧ ContinuousAt Q_G1 (0, w0) ∧ ContinuousAt Q_2 (0, w0) := by
    have hmkQ : ∀ (φc : ℂ → K5Chart → K5Chart → P9Pt → P9Pt)
        (Jf : ℂ × (Fin 6 → ℂ) → P9Pt),
        (∀ m, AnalyticOnNhd ℂ (fun u => φc u.1 (false, false) j u.2 m) (ball 0 rε ×ˢ Vj)) →
        ContinuousAt Jf (0, w0) → Jf (0, w0) ∈ Vj →
        ContinuousAt (fun u : ℂ × (Fin 6 → ℂ) =>
          Fin.append (fun k : Fin 4 => u.2 (Fin.castAdd 2 k))
            ![φc u.1 (false, false) j (Jf u) 2, φc u.1 (false, false) j (Jf u) 4]) (0, w0) := by
      intro φc Jf hφc hJc hJ0m
      apply continuousAt_pi.mpr; intro k
      refine Fin.addCases (m := 4) (n := 2) (fun a => ?_) (fun b => ?_) k
      · simp only [Fin.append_left]; exact (continuous_apply _).continuousAt.comp continuousAt_snd
      · fin_cases b
        · change ContinuousAt (fun u : ℂ × (Fin 6 → ℂ) => φc u.1 (false, false) j (Jf u) 2) (0, w0)
          exact ContinuousAt.comp
            (g := fun p : ℂ × P9Pt => φc p.1 (false, false) j p.2 2)
            (f := fun u : ℂ × (Fin 6 → ℂ) => (u.1, Jf u))
            (hφc 2 (0, Jf (0, w0)) ⟨Metric.mem_ball_self hrε, hJ0m⟩).continuousAt
            (continuousAt_fst.prodMk hJc)
        · change ContinuousAt (fun u : ℂ × (Fin 6 → ℂ) => φc u.1 (false, false) j (Jf u) 4) (0, w0)
          exact ContinuousAt.comp
            (g := fun p : ℂ × P9Pt => φc p.1 (false, false) j p.2 4)
            (f := fun u : ℂ × (Fin 6 → ℂ) => (u.1, Jf u))
            (hφc 4 (0, Jf (0, w0)) ⟨Metric.mem_ball_self hrε, hJ0m⟩).continuousAt
            (continuousAt_fst.prodMk hJc)
    have hJ1m : J_of (G₁ (false, false)) (0, w0) ∈ Vj := by rwa [← hJ_h1_0 w0 hw0.1]
    have hJ2m : J_of (G₂ (false, false)) (0, w0) ∈ Vj := by rwa [← hJ0_eq12 w0 hw0.1]
    exact ⟨hmkQ φ₁ _ (fun m => ((hAll j).1 m).1) hJh1_cont hJ0_mem,
      hmkQ φ₁ _ (fun m => ((hAll j).1 m).1) hJG1_cont hJ1m,
      hmkQ φ₂ _ (fun m => ((hAll j).1 m).2) hJG2_cont hJ2m⟩
  have hQ0_w0 := hQ0_formula w0 hw0
  have hev_W : ∀ᶠ u : ℂ × (Fin 6 → ℂ) in 𝓝 ((0 : ℂ), w0),
      u.1 ∈ ball (0 : ℂ) rε ∧ u.2 ∈ Uann ∧ J_of (h₁ (false, false)) u ∈ Vj ∧
      Q_h1 u ∈ U6s ∧ Q_G1 u ∈ U6s ∧ Q_2 u ∈ U6s := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε)),
      continuousAt_snd.preimage_mem_nhds (hUann_open.mem_nhds hw0),
      hJh1_cont.preimage_mem_nhds (hVopen.mem_nhds hJ0_mem),
      hQ_cont.1.preimage_mem_nhds (hU6s_open.mem_nhds hQ0_w0.2.2.2),
      hQ_cont.2.1.preimage_mem_nhds (hU6s_open.mem_nhds (by rw [hQ0_w0.2.1]; exact hQ0_w0.2.2.2)),
      hQ_cont.2.2.preimage_mem_nhds (hU6s_open.mem_nhds (by rw [hQ0_w0.2.2.1]; exact hQ0_w0.2.2.2))]
      with u h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  rw [Metric.eventually_nhds_iff_ball] at hev_W
  obtain ⟨η, hη, hηb⟩ := hev_W
  let W : Set (Fin 6 → ℂ) := ball w0 η
  have hWopen : IsOpen W := isOpen_ball
  have hWsub : W ⊆ Uann := fun w hw => (hηb ((0 : ℂ), w) (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa using hη, Metric.mem_ball.mp hw⟩)).2.1
  have hη_le_rε : η ≤ rε := by
    by_contra hlt; push Not at hlt
    have := (hηb ((rε : ℂ), w0) (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hrε)] using hlt, by simpa using hη⟩)).1
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hrε)] at this
    exact lt_irrefl rε this
  have hbox : ∀ u ∈ ball (0 : ℂ) η ×ˢ W,
      u.1 ∈ ball (0 : ℂ) rε ∧ u.2 ∈ Uann ∧ J_of (h₁ (false, false)) u ∈ Vj ∧
      Q_h1 u ∈ U6s ∧ Q_G1 u ∈ U6s ∧ Q_2 u ∈ U6s := fun u hu => hηb u (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hu.1, Metric.mem_ball.mp hu.2⟩)
  refine ⟨W, hWopen, Metric.mem_ball_self hη, hWsub, ?_⟩
  -- 1. `J_of (h₁ (0,0))` vs `J_of (G₂ (0,0))` has `D3bJetEq S6 W (L + 1) Dprev`
  have hJ_jet : ∀ m : Fin 5,
      D3bJetEq S6 W (L + 1) Dprev (fun u => J_of (h₁ (false, false)) u m)
        (fun u => J_of (G₂ (false, false)) u m) := by
    have hh_W : D3bJetEq S6 W (L + 1) Dprev (h₁ (false, false)) (G₂ (false, false)) :=
      fun l hl => (hId 6 S6 U6s hU6s_open).2.2.2.2.2.2.2.2.2.2.1 _ _ _ hWopen
        (Subset.trans hWsub hUann_sub) (hh_eq (false, false) l hl)
    have hAn1W := (hh1An_U6 (false, false)).mono (prod_mono (Metric.ball_subset_ball hη_le_rε) (Subset.trans hWsub hUann_sub))
    have hAn2W := hG2_an.mono (prod_mono (Metric.ball_subset_ball hη_le_rε) (Subset.trans hWsub hUann_sub))
    have h4_jet := (hEng.2.1 6 S6 W η (L + 1) Dprev _ _ hWopen hη hAn1W hAn2W hh_W).1 4 (by decide)
    have h5_jet := (hEng.2.1 6 S6 W η (L + 1) Dprev _ _ hWopen hη hAn1W hAn2W hh_W).1 5 (by decide)
    have h4_an := d3b_an_k5PD_joint hWopen hη hAn1W 4
    have h4_an2 := d3b_an_k5PD_joint hWopen hη hAn2W 4
    have h5_an := d3b_an_k5PD_joint hWopen hη hAn1W 5
    have h5_an2 := d3b_an_k5PD_joint hWopen hη hAn2W 5
    have hproj_eq : ∀ idx : Fin 6, D3bJetEq S6 W (L + 1) Dprev
        (fun u : ℂ × (Fin 6 → ℂ) => u.2 idx) (fun u => u.2 idx) :=
      fun idx l _ => by
        refine (hId 6 S6 W hWopen).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero hWopen _) fun w _ => ?_
        simp [ampTaylorCoeff]
    intro m; fin_cases m
    · have hmul := ((hEng.1 6 S6 W η (L + 1) Dprev hWopen hη).1
        (fun u => u.2 4) (fun u => u.2 4) _ _
        (fun u _ => d3b_an_comp_of analyticAt_snd (d3b_an_proj 4 u.2))
        (fun u _ => d3b_an_comp_of analyticAt_snd (d3b_an_proj 4 u.2))
        h4_an h4_an2 (hproj_eq 4) h4_jet).2.2
      exact ((hEng.1 6 S6 W η (L + 1) Dprev hWopen hη).1 _ _ _ _ hAn1W hAn2W
        (fun u hu => d3b_an_mul (d3b_an_comp_of analyticAt_snd (d3b_an_proj 4 u.2)) (h4_an u hu))
        (fun u hu => d3b_an_mul (d3b_an_comp_of analyticAt_snd (d3b_an_proj 4 u.2)) (h4_an2 u hu))
        hh_W hmul).2.1
    · exact h4_jet
    · exact hproj_eq 4
    · intro l hl
      have hneg := ((hEng.1 6 S6 W η (L + 1) Dprev hWopen hη).1
        (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) _ _
        analyticOnNhd_const analyticOnNhd_const h5_an h5_an2
        (fun _ _ => by simpa [ampTaylorCoeff] using d3b_ideal_zero hWopen (Dprev + 1)) h5_jet).2.1 l hl
      exact (hId 6 S6 W hWopen).2.2.2.2.2.2.2.2.2.1 _ _ _ hneg fun _ _ => by congr 1; funext ε; simp [J_of, G₂]
    · exact hproj_eq 5
  -- 2. `φ₁, φ₂` on `ball 0 η ×ˢ Vj` have `D3bJetEq {0,1,3} Vj (L + 1) Dprev`
  have hφ_jet : ∀ m : Fin 5,
      D3bJetEq ({0, 1, 3} : Finset (Fin 5)) Vj (L + 1) Dprev
        (fun u => φ₁ u.1 (false, false) j u.2 m)
        (fun u => φ₂ u.1 (false, false) j u.2 m) := by
    intro m l hl
    have hlm : l ≤ M := by omega
    have hrest := d3b_ideal_restrict hId hVopen hVsub (hPtJet (false, false) j m l hlm)
    have hmono := hCalc.2.2.2.2.1 5 {0, 1, 3} Vj hVopen _
      (Nat.add_le_add_right hDprev_le 1) hrest
    refine (hId 5 {0, 1, 3} Vj hVopen).2.2.2.2.2.2.2.2.2.1 _ _ _ hmono fun z hz => ?_
    have hOv := hOvSub (false, false) j (hVsub hz)
    have h1 := (hSR₁.2.2.2.2 (false, false) j z hOv.1 m).2
    have h2 := (hSR₂.2.2.2.2 (false, false) j z hOv.2 m).2
    have hA1 : AnalyticAt ℂ (fun ε => φ₁ ε (false, false) j z m) 0 :=
      d3b_an_slice_fst (((hAll j).1 m).1 (0, z) ⟨Metric.mem_ball_self hrε, hz⟩)
    have hA2 : AnalyticAt ℂ (fun ε => φ₂ ε (false, false) j z m) 0 :=
      d3b_an_slice_fst (((hAll j).1 m).2 (0, z) ⟨Metric.mem_ball_self hrε, hz⟩)
    have hsub_jc : ∀ a b : JetAlgebra M, jetCoeff M (a - b) l = jetCoeff M a l - jetCoeff M b l := by
      intro a b; have h := (hBasic M).1 (a - b) b l; rw [sub_add_cancel] at h; linear_combination h.symm
    dsimp only [φ₁, φ₂] at hA1 hA2 ⊢
    rw [hsub_jc, h1, h2, hTrunc M _ l, hTrunc M _ l]
    simp only [hlm, ↓reduceIte]
    exact (d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1 hA2 l).symm
  -- 3. Compose `φ_k` with `J_of (h₁ (0,0))` / `J_of (G₂ (0,0))` via Engine Clause 3 (loss `L + 1`)
  have hφJ_jet : ∀ m : Fin 5,
      D3bJetEq S6 W (L + 1) (Dprev - (L + 1))
        (fun u => φ₁ u.1 (false, false) j (J_of (h₁ (false, false)) u) m)
        (fun u => φ₂ u.1 (false, false) j (J_of (G₂ (false, false)) u) m) := by
    intro m
    refine hEng.2.2.1.2 6 5 S6 {0, 1, 3} W Vj η (L + 1) Dprev
      (J_of (h₁ (false, false))) (J_of (G₂ (false, false)))
      (fun u => φ₁ u.1 (false, false) j u.2 m) (fun u => φ₂ u.1 (false, false) j u.2 m)
      hWopen hVopen hη (by omega)
      (fun s => (hJ_an _ (hh1An_U6 (false, false)) s).mono (prod_mono (Metric.ball_subset_ball hη_le_rε) (Subset.trans hWsub hUann_sub)))
      (fun s => (hJ_an _ hG2_an s).mono (prod_mono (Metric.ball_subset_ball hη_le_rε) (Subset.trans hWsub hUann_sub)))
      (fun u hu => ⟨(hbox u hu).2.2.1, by
        have h1 := (hAll j).2 u.2 (hWsub hu.2).1 (hWsub hu.2).2.1 (hWsub hu.2).2.2 u.1 (hbox u hu).1
        rw [hJ_eq_jet1 _ _ (fun _ => rfl) hG2_an u ⟨(hbox u hu).1, (hWsub hu.2).1⟩]
        exact h1.2.1⟩)
      (fun w hw => (hJ_h1_0 w (hWsub hw).1).trans (hJ0_eq12 w (hWsub hw).1))
      (fun w hw hw0 s hs => by
        rw [hJ_h1_0 w (hWsub hw).1, hJ_eq_jet1 _ _ (fun _ => rfl) hG1_an (0, w) ⟨Metric.mem_ball_self hrε, (hWsub hw).1⟩]
        have hx0 : (fun idx : Index => w (Fin.castAdd 2 (finProdFinEquiv idx))) = 0 := by
          ext idx
          have hlt : ((Fin.castAdd 2 (finProdFinEquiv idx) : Fin 6) : ℕ) < 4 := by simp [(finProdFinEquiv idx).isLt]
          exact hw0 _ (by
            have hv : Fin.castAdd 2 (finProdFinEquiv idx) = 0 ∨ Fin.castAdd 2 (finProdFinEquiv idx) = 1 ∨
                Fin.castAdd 2 (finProdFinEquiv idx) = 2 ∨ Fin.castAdd 2 (finProdFinEquiv idx) = 3 := by
              generalize h : Fin.castAdd 2 (finProdFinEquiv idx) = k at hlt ⊢
              fin_cases k <;> simp at hlt ⊢
            rcases hv with h | h | h | h <;> rw [h] <;> decide)
        rw [hx0]
        have hqnorm : ‖(![w 4, w 5] : K5Dir)‖ < R₁.directionRadius := by
          refine lt_of_lt_of_le ?_ (le_trans hR'_le (min_le_left _ _))
          rw [pi_norm_lt_iff (lt_trans zero_lt_one h1R')]
          intro k; fin_cases k <;> [exact (hWsub hw).1.2.1; exact (hWsub hw).1.2.2]
        have heq0 : R₁.lift.graph 0 (false, false) 0 =ᶠ[𝓝 ![w 4, w 5]] (fun _ => (0 : ℂ)) := by
          have hqball : (![w 4, w 5] : K5Dir) ∈ ball (0 : K5Dir) R₁.directionRadius := by
            rw [Metric.mem_ball, dist_zero_right]; exact hqnorm
          filter_upwards [isOpen_ball.mem_nhds hqball] with q' hq'
          rw [hG0₁ (false, false) 0 (Metric.mem_ball_self hSR₁.1) q' (by simpa [Metric.mem_ball] using hq')]
          simp [ft2FlatScalar]
        have hfd0 := Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) heq0
        have hv0 := heq0.self_of_nhds
        fin_cases s <;> simp at hs
        all_goals simp [k5Jet1, hfd0, hv0])
      hJ_jet
      (((hAll j).1 m).1.mono (prod_mono (Metric.ball_subset_ball hη_le_rε) Subset.rfl))
      (((hAll j).1 m).2.mono (prod_mono (Metric.ball_subset_ball hη_le_rε) Subset.rfl))
      (hφ_jet m)
  -- 4. Combine `m = 0, 1, 2` for `k5GraphU (φ_k (J_of ...))` via Engine Clause 1
  have hφJ_an1 : ∀ m : Fin 5, AnalyticOnNhd ℂ
      (fun u => φ₁ u.1 (false, false) j (J_of (h₁ (false, false)) u) m) (ball 0 η ×ˢ W) :=
    fun m u hu => d3b_an_comp_of (analyticAt_fst.prod (d3b_an_pi fun s => hJ_an _ (hh1An_U6 (false, false)) s u
        ⟨(hbox u hu).1, (hWsub hu.2).1⟩)) (((hAll j).1 m).1 (u.1, J_of (h₁ (false, false)) u)
      ⟨(hbox u hu).1, (hbox u hu).2.2.1⟩)
  have hφJ_an2 : ∀ m : Fin 5, AnalyticOnNhd ℂ
      (fun u => φ₂ u.1 (false, false) j (J_of (G₂ (false, false)) u) m) (ball 0 η ×ˢ W) :=
    fun m u hu => d3b_an_comp_of (analyticAt_fst.prod (d3b_an_pi fun s => hJ_an _ hG2_an s u ⟨(hbox u hu).1, (hWsub hu.2).1⟩)) (((hAll j).1 m).2 (u.1, J_of (G₂ (false, false)) u)
      ⟨(hbox u hu).1, by
        rw [hJ_eq_jet1 _ _ (fun _ => rfl) hG2_an u ⟨(hbox u hu).1, (hWsub hu.2).1⟩]
        exact ((hAll j).2 u.2 (hWsub hu.2).1 (hWsub hu.2).2.1 (hWsub hu.2).2.2 u.1 (hbox u hu).1).2.1⟩)
  have hLHS_jet : D3bJetEq S6 W (L + 1) (Dprev - (L + 1))
      (fun u => k5GraphU (φ₁ u.1 (false, false) j (J_of (h₁ (false, false)) u)))
      (fun u => k5GraphU (φ₂ u.1 (false, false) j (J_of (G₂ (false, false)) u))) := by
    have hmul := ((hEng.1 6 S6 W η (L + 1) (Dprev - (L + 1)) hWopen hη).1 _ _ _ _
      (hφJ_an1 2) (hφJ_an2 2) (hφJ_an1 1) (hφJ_an2 1) (hφJ_jet 2) (hφJ_jet 1)).2.2
    exact ((hEng.1 6 S6 W η (L + 1) (Dprev - (L + 1)) hWopen hη).1 _ _ _ _
      (hφJ_an1 0) (hφJ_an2 0)
      (fun u hu => d3b_an_mul (hφJ_an1 2 u hu) (hφJ_an1 1 u hu))
      (fun u hu => d3b_an_mul (hφJ_an2 2 u hu) (hφJ_an2 1 u hu))
      (hφJ_jet 0) hmul).1
  -- 5. Compose `h₁ j` / `G₂ j` with `Q_h1` / `Q_2` via Engine Clause 3 (loss `L + 1` → `Dnew`!)
  have hQ_jet : ∀ k : Fin 6, D3bJetEq S6 W (L + 1) (Dprev - (L + 1))
      (fun u => Q_h1 u k) (fun u => Q_2 u k) := by
    intro k
    refine Fin.addCases (m := 4) (n := 2) (fun a => ?_) (fun b => ?_) k
    · intro l _
      refine (hId 6 S6 W hWopen).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero hWopen _) fun w _ => ?_
      simp [Q_h1, Q_2, Fin.append_left, ampTaylorCoeff]
    · fin_cases b
      · exact hφJ_jet 2
      · exact hφJ_jet 4
  have hh_j_D : D3bJetEq S6 U6s (L + 1) (Dprev - (L + 1)) (h₁ j) (G₂ j) :=
    fun l hl => hCalc.2.2.2.2.1 6 S6 U6s hU6s_open _
      (Nat.add_le_add_right (Nat.sub_le Dprev (L + 1)) 1) (hh_eq j l hl)
  have hRHS_jet : D3bJetEq S6 W (L + 1) (Dprev - (L + 1) - (L + 1))
      (fun u => h₁ j (u.1, Q_h1 u)) (fun u => G₂ j (u.1, Q_2 u)) := by
    refine hEng.2.2.1.2 6 6 S6 S6 W U6s η (L + 1) (Dprev - (L + 1))
      Q_h1 Q_2 (h₁ j) (G₂ j) hWopen hU6s_open hη (by omega)
      (fun k => Fin.addCases (m := 4) (n := 2)
        (fun a => fun u _ => by simpa [Q_h1, Fin.append_left] using d3b_an_comp_of analyticAt_snd (d3b_an_proj (Fin.castAdd 2 a) u.2))
        (fun b => by
          fin_cases b
          · exact hφJ_an1 2
          · exact hφJ_an1 4) k)
      (fun k => Fin.addCases (m := 4) (n := 2)
        (fun a => fun u _ => by simpa [Q_2, Fin.append_left] using d3b_an_comp_of analyticAt_snd (d3b_an_proj (Fin.castAdd 2 a) u.2))
        (fun b => by
          fin_cases b
          · exact hφJ_an2 2
          · exact hφJ_an2 4) k)
      (fun u hu => ⟨(hbox u hu).2.2.2.1, (hbox u hu).2.2.2.2.2⟩)
      (fun w hw => (hQ0_formula w (hWsub hw)).2.2.1.symm)
      (fun w hw hw0 k hk => by
        rw [(hQ0_formula w (hWsub hw)).1]
        have hklt : (k : ℕ) < 4 := by fin_cases k <;> simp [S6] at hk ⊢
        have hkeq : k = Fin.castAdd 2 ⟨k.val, hklt⟩ := Fin.ext rfl
        rw [hkeq, Fin.append_left]
        exact hw0 k hk)
      hQ_jet
      ((hh1An_U6 j).mono (prod_mono (Metric.ball_subset_ball hη_le_rε) Subset.rfl))
      (hG2j_an.mono (prod_mono (Metric.ball_subset_ball hη_le_rε) Subset.rfl))
      hh_j_D
  -- 6. Combine `hLHS_jet` and `hRHS_jet` at order `L + 1` using exact `ε^(L+1)` perturbation!
  have hD_eq2 : Dprev - (L + 1) - (L + 1) = Dnew := by omega
  have hLHS_Dnew : (fun w => ampTaylorCoeff (fun ε =>
      k5GraphU (φ₁ ε (false, false) j (J_of (h₁ (false, false)) (ε, w))) -
      k5GraphU (φ₂ ε (false, false) j (J_of (G₂ (false, false)) (ε, w)))) (L + 1)) ∈
      k5LocIdeal S6 W (Dnew + 1) :=
    hCalc.2.2.2.2.1 6 S6 W hWopen _ (by omega) (hLHS_jet (L + 1) le_rfl)
  have hRHS_Dnew : (fun w => ampTaylorCoeff (fun ε =>
      h₁ j (ε, Q_h1 (ε, w)) - G₂ j (ε, Q_2 (ε, w))) (L + 1)) ∈
      k5LocIdeal S6 W (Dnew + 1) := by
    rw [← hD_eq2]; exact hRHS_jet (L + 1) le_rfl
  have hDiff_mem := ((hId 6 S6 W hWopen).2.2.1 (Dnew + 1) _ _ hRHS_Dnew hLHS_Dnew).2
  refine (hId 6 S6 W hWopen).2.2.2.2.2.2.2.2.2.1 (Dnew + 1) _ _ hDiff_mem fun w hw => ?_
  -- Pointwise algebraic identity on `w ∈ W`:
  -- RHS_coeff - LHS_coeff = mul0 j w * g (0,0) w - g j (Q_h1 (0, w))!
  have hwU := hWsub hw
  have hQ0w := hQ0_formula w hwU
  have hx_in1 : (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ∈ ball (0 : MPt) R₁.pointRadius := by
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_lt_of_le ?_ (le_trans (le_of_lt hrPt0_le) (min_le_left _ _))
    rw [pi_norm_lt_iff hrPt0]; intro idx; exact lt_of_lt_of_le (hwU.1.1 _) hrPt_le0
  have hx_in2 : (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ∈ ball (0 : MPt) R₂.pointRadius := by
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_lt_of_le ?_ (le_trans (le_of_lt hrPt0_le) (min_le_right _ _))
    rw [pi_norm_lt_iff hrPt0]; intro idx; exact lt_of_lt_of_le (hwU.1.1 _) hrPt_le0
  have hq_in1 : ‖(![w 4, w 5] : K5Dir)‖ < R₁.directionRadius := by
    refine lt_of_lt_of_le ?_ (le_trans hR'_le (min_le_left _ _))
    rw [pi_norm_lt_iff (lt_trans zero_lt_one h1R')]; intro k; fin_cases k <;> [exact hwU.1.2.1; exact hwU.1.2.2]
  have hq_in2 : ‖(![w 4, w 5] : K5Dir)‖ < R₂.directionRadius := by
    refine lt_of_lt_of_le ?_ (le_trans hR'_le (min_le_right _ _))
    rw [pi_norm_lt_iff (lt_trans zero_lt_one h1R')]; intro k; fin_cases k <;> [exact hwU.1.2.1; exact hwU.1.2.2]
  -- Graph action identity for `k = 1` and `k = 2` at order `L + 1`!
  have hGA_eq : ∀ (k_is_1 : Bool),
      ampTaylorCoeff (fun ε =>
        k5GraphU (if k_is_1 then φ₁ ε (false, false) j (J_of (G₁ (false, false)) (ε, w))
          else φ₂ ε (false, false) j (J_of (G₂ (false, false)) (ε, w)))) (L + 1) =
      ampTaylorCoeff (fun ε =>
        if k_is_1 then G₁ j (ε, Q_G1 (ε, w)) else G₂ j (ε, Q_2 (ε, w))) (L + 1) := by
    intro b
    have hL1M : L + 1 ≤ M := hLM
    cases b
    · -- k = 2
      have hJ0_2 : k5Jet1 (R₂.lift.graph 0 (false, false)
          (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5] ∈ C₂.overlap (false, false) j :=
        (hOvSub _ _ (hVsub ((hAll j).2 w hwU.1 hwU.2.1 hwU.2.2 0 (Metric.mem_ball_self hrε)).2.1)).2
      have hga := hSR₂.2.2.1.2.2.1 (false, false) j _ hx_in2 ![w 4, w 5] hq_in2 hJ0_2
      have hA : ∀ m : Fin 5, AnalyticAt ℂ (fun ε => φ₂ ε (false, false) j (J_of (G₂ (false, false)) (ε, w)) m) 0 :=
        fun m => d3b_an_slice_fst (hφJ_an2 m (0, w) ⟨Metric.mem_ball_self hη, hw⟩)
      have hJe_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
          J_of (G₂ (false, false)) (ε, w) =
            k5Jet1 (R₂.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5] := by
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrε)] with ε hε
        exact hJ_eq_jet1 _ _ (fun _ => rfl) hG2_an (ε, w) ⟨hε, hwU.1⟩
      -- Take `jetTrunc M` of `k5GraphU` directly on BOTH sides using `hga 0, 1, 2`!
      have hA_raw : ∀ m : Fin 5, AnalyticAt ℂ (fun ε => φ₂ ε (false, false) j
          (k5Jet1 (R₂.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5]) m) 0 :=
        fun m => (hA m).congr (Filter.Eventually.mono hJe_ev fun ε hε => by dsimp only; rw [hε])
      have hB_raw : ∀ m : Fin 5, AnalyticAt ℂ (fun ε =>
          k5Jet1 (R₂.lift.graph ε j (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))))
            (k5DirProj (φ₂ ε (false, false) j) (R₂.lift.graph ε (false, false)
              (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5]) m) 0 := by
        -- Express `k5Jet1` of `R₂.lift.graph ε j` at `Q_2 (ε, w)` via `J_of (G₂ j)`!
        have hQ2_an : AnalyticAt ℂ (fun ε => Q_2 (ε, w)) 0 := d3b_an_pi fun k =>
          Fin.addCases (m := 4) (n := 2)
            (fun a => by simp only [Q_2, Fin.append_left]; exact analyticAt_const)
            (fun s => by simp only [Q_2, Fin.append_right]; fin_cases s; exact hA 2; exact hA 4) k
        have hJ2j : ∀ m : Fin 5, AnalyticAt ℂ (fun ε => J_of (G₂ j) (ε, Q_2 (ε, w)) m) 0 := fun m =>
          d3b_an_comp_of (analyticAt_id.prod hQ2_an)
            (hJ_an _ hG2j_an m (0, Q_2 (0, w)) ⟨Metric.mem_ball_self hrε, by rw [hQ0w.2.2.1]; exact hQ0w.2.2.2⟩)
        intro m
        refine (hJ2j m).congr ?_
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hη), hJe_ev] with ε hε hJe
        have hQ2mem : Q_2 (ε, w) ∈ U6s := (hbox (ε, w) ⟨hε, hw⟩).2.2.2.2.2
        have hslice : AnalyticOnNhd ℂ (fun y => G₂ j (ε, y)) U6s :=
          fun y hy => d3b_an_slice_snd (hG2j_an (ε, y) ⟨(hbox (ε, w) ⟨hε, hw⟩).1, hy⟩)
        have hpd := d3b_k5Jet1_in_fin6 hU6s_open hslice hQ2mem
        have hfeq : (fun q' : K5Dir => G₂ j (ε, Fin.append (fun k : Fin 4 => Q_2 (ε, w) (Fin.castAdd 2 k)) q')) =
            R₂.lift.graph ε j (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) := by
          funext q'; simp only [G₂, Q_2]; congr 1
          · ext idx; simp [Fin.append_left]
          · ext s; fin_cases s <;> simp [d3b_append_4, d3b_append_5]
        have hqeq : (![Q_2 (ε, w) 4, Q_2 (ε, w) 5] : K5Dir) =
            k5DirProj (φ₂ ε (false, false) j)
              (R₂.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5] := by
          ext s; fin_cases s <;> simp [Q_2, k5DirProj, d3b_append_4, d3b_append_5, hJe]
        rw [hfeq, hqeq] at hpd
        have hG2val : G₂ j (ε, Q_2 (ε, w)) =
            R₂.lift.graph ε j (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))
              (k5DirProj (φ₂ ε (false, false) j) (R₂.lift.graph ε (false, false)
                (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5]) := by
          rw [← hqeq]; simp only [G₂, Q_2]; congr 1; ext idx; simp [Fin.append_left]
        fin_cases m
        · simp only [J_of, k5Jet1, hG2val, hpd.1]; rw [← hqeq]; simp
        · simp [J_of, k5Jet1, hpd.1]
        · simp [J_of, k5Jet1, ← hqeq]
        · simp [J_of, k5Jet1, hpd.2]
        · simp [J_of, k5Jet1, ← hqeq]
      have hjt : jetTrunc M (fun ε => k5GraphU (φ₂ ε (false, false) j
            (k5Jet1 (R₂.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5]))) =
          jetTrunc M (fun ε => R₂.lift.graph ε j (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))
            (k5DirProj (φ₂ ε (false, false) j) (R₂.lift.graph ε (false, false)
              (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5])) := by
        have hl := (hRing M _ _ (hA_raw 0) (d3b_an_mul (hA_raw 2) (hA_raw 1))).1
        have hlm := (hRing M _ _ (hA_raw 2) (hA_raw 1)).2.1
        have hr := (hRing M _ _ (hB_raw 0) (d3b_an_mul (hB_raw 2) (hB_raw 1))).1
        have hrm := (hRing M _ _ (hB_raw 2) (hB_raw 1)).2.1
        have hr_id : (fun ε => k5GraphU (k5Jet1 (R₂.lift.graph ε j (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))))
            (k5DirProj (φ₂ ε (false, false) j) (R₂.lift.graph ε (false, false)
              (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5]))) =
          (fun ε => R₂.lift.graph ε j (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))
            (k5DirProj (φ₂ ε (false, false) j) (R₂.lift.graph ε (false, false)
              (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5])) := by
          funext ε; simp [k5GraphU, k5Jet1]
        rw [← hr_id]
        change jetTrunc M (fun ε => _ + _ * _) = jetTrunc M (fun ε => _ + _ * _)
        rw [hl, hlm, hr, hrm, hga 0, hga 1, hga 2]
      have hcoef := congrArg (fun a => jetCoeff M a (L + 1)) hjt
      rw [hTrunc M _ (L + 1), hTrunc M _ (L + 1)] at hcoef
      simp only [hL1M, ↓reduceIte] at hcoef
      have h1 : ampTaylorCoeff (fun ε => k5GraphU (φ₂ ε (false, false) j (J_of (G₂ (false, false)) (ε, w)))) (L + 1) =
          ampTaylorCoeff (fun ε => k5GraphU (φ₂ ε (false, false) j
            (k5Jet1 (R₂.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5]))) (L + 1) :=
        d3b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono hJe_ev fun ε hε => by rw [hε]) (L + 1)
      have h2 : ampTaylorCoeff (fun ε => G₂ j (ε, Q_2 (ε, w))) (L + 1) =
          ampTaylorCoeff (fun ε => R₂.lift.graph ε j (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))
            (k5DirProj (φ₂ ε (false, false) j) (R₂.lift.graph ε (false, false)
              (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5])) (L + 1) :=
        d3b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono hJe_ev fun ε hε => by
          simp only [G₂, Q_2, k5DirProj, d3b_append_4, d3b_append_5, hε]
          congr 1
          ext idx; simp [Fin.append_left]) (L + 1)
      exact h1.trans (hcoef.trans h2.symm)
    · -- k = 1 (identical!)
      have hJ0_1 : k5Jet1 (R₁.lift.graph 0 (false, false)
          (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5] ∈ C₁.overlap (false, false) j :=
        (hOvSub _ _ (hVsub ((hAll j).2 w hwU.1 hwU.2.1 hwU.2.2 0 (Metric.mem_ball_self hrε)).1)).1
      have hga := hSR₁.2.2.1.2.2.1 (false, false) j _ hx_in1 ![w 4, w 5] hq_in1 hJ0_1
      have hA : ∀ m : Fin 5, AnalyticAt ℂ (fun ε => φ₁ ε (false, false) j (J_of (G₁ (false, false)) (ε, w)) m) 0 :=
        fun m => d3b_an_comp_of (analyticAt_id.prod (d3b_an_pi fun s => d3b_an_slice_fst (hJ_an _ hG1_an s (0, w) ⟨Metric.mem_ball_self hrε, hwU.1⟩))) (((hAll j).1 m).1 (0, J_of (G₁ (false, false)) (0, w))
          ⟨Metric.mem_ball_self hrε, by
            rw [hJ_eq_jet1 _ _ (fun _ => rfl) hG1_an (0, w) ⟨Metric.mem_ball_self hrε, hwU.1⟩]
            exact ((hAll j).2 w hwU.1 hwU.2.1 hwU.2.2 0 (Metric.mem_ball_self hrε)).1⟩)
      have hJe_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
          J_of (G₁ (false, false)) (ε, w) =
            k5Jet1 (R₁.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5] := by
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrε)] with ε hε
        exact hJ_eq_jet1 _ _ (fun _ => rfl) hG1_an (ε, w) ⟨hε, hwU.1⟩
      have hA_raw : ∀ m : Fin 5, AnalyticAt ℂ (fun ε => φ₁ ε (false, false) j
          (k5Jet1 (R₁.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5]) m) 0 :=
        fun m => (hA m).congr (Filter.Eventually.mono hJe_ev fun ε hε => by dsimp only; rw [hε])
      have hB_raw : ∀ m : Fin 5, AnalyticAt ℂ (fun ε =>
          k5Jet1 (R₁.lift.graph ε j (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))))
            (k5DirProj (φ₁ ε (false, false) j) (R₁.lift.graph ε (false, false)
              (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5]) m) 0 := by
        have hQG1_an : AnalyticAt ℂ (fun ε => Q_G1 (ε, w)) 0 := d3b_an_pi fun k =>
          Fin.addCases (m := 4) (n := 2)
            (fun a => by simp only [Q_G1, Fin.append_left]; exact analyticAt_const)
            (fun s => by simp only [Q_G1, Fin.append_right]; fin_cases s; exact hA 2; exact hA 4) k
        have hJ1j : ∀ m : Fin 5, AnalyticAt ℂ (fun ε => J_of (G₁ j) (ε, Q_G1 (ε, w)) m) 0 := fun m =>
          d3b_an_comp_of (analyticAt_id.prod hQG1_an)
            (hJ_an _ hG1j_an m (0, Q_G1 (0, w)) ⟨Metric.mem_ball_self hrε, by rw [hQ0w.2.1]; exact hQ0w.2.2.2⟩)
        intro m
        refine (hJ1j m).congr ?_
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hη), hJe_ev] with ε hε hJe
        have hQGmem : Q_G1 (ε, w) ∈ U6s := (hbox (ε, w) ⟨hε, hw⟩).2.2.2.2.1
        have hslice : AnalyticOnNhd ℂ (fun y => G₁ j (ε, y)) U6s :=
          fun y hy => d3b_an_slice_snd (hG1j_an (ε, y) ⟨(hbox (ε, w) ⟨hε, hw⟩).1, hy⟩)
        have hpd := d3b_k5Jet1_in_fin6 hU6s_open hslice hQGmem
        have hfeq : (fun q' : K5Dir => G₁ j (ε, Fin.append (fun k : Fin 4 => Q_G1 (ε, w) (Fin.castAdd 2 k)) q')) =
            R₁.lift.graph ε j (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) := by
          funext q'; simp only [G₁, Q_G1]; congr 1
          · ext idx; simp [Fin.append_left]
          · ext s; fin_cases s <;> simp [d3b_append_4, d3b_append_5]
        have hqeq : (![Q_G1 (ε, w) 4, Q_G1 (ε, w) 5] : K5Dir) =
            k5DirProj (φ₁ ε (false, false) j)
              (R₁.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5] := by
          ext s; fin_cases s <;> simp [Q_G1, k5DirProj, d3b_append_4, d3b_append_5, hJe]
        rw [hfeq, hqeq] at hpd
        have hG1val : G₁ j (ε, Q_G1 (ε, w)) =
            R₁.lift.graph ε j (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))
              (k5DirProj (φ₁ ε (false, false) j) (R₁.lift.graph ε (false, false)
                (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5]) := by
          rw [← hqeq]; simp only [G₁, Q_G1]; congr 1; ext idx; simp [Fin.append_left]
        fin_cases m
        · simp only [J_of, k5Jet1, hG1val, hpd.1]; rw [← hqeq]; simp
        · simp [J_of, k5Jet1, hpd.1]
        · simp [J_of, k5Jet1, ← hqeq]
        · simp [J_of, k5Jet1, hpd.2]
        · simp [J_of, k5Jet1, ← hqeq]
      have hjt : jetTrunc M (fun ε => k5GraphU (φ₁ ε (false, false) j
            (k5Jet1 (R₁.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5]))) =
          jetTrunc M (fun ε => R₁.lift.graph ε j (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))
            (k5DirProj (φ₁ ε (false, false) j) (R₁.lift.graph ε (false, false)
              (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5])) := by
        have hl := (hRing M _ _ (hA_raw 0) (d3b_an_mul (hA_raw 2) (hA_raw 1))).1
        have hlm := (hRing M _ _ (hA_raw 2) (hA_raw 1)).2.1
        have hr := (hRing M _ _ (hB_raw 0) (d3b_an_mul (hB_raw 2) (hB_raw 1))).1
        have hrm := (hRing M _ _ (hB_raw 2) (hB_raw 1)).2.1
        have hr_id : (fun ε => k5GraphU (k5Jet1 (R₁.lift.graph ε j (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))))
            (k5DirProj (φ₁ ε (false, false) j) (R₁.lift.graph ε (false, false)
              (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5]))) =
          (fun ε => R₁.lift.graph ε j (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))
            (k5DirProj (φ₁ ε (false, false) j) (R₁.lift.graph ε (false, false)
              (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5])) := by
          funext ε; simp [k5GraphU, k5Jet1]
        rw [← hr_id]
        change jetTrunc M (fun ε => _ + _ * _) = jetTrunc M (fun ε => _ + _ * _)
        rw [hl, hlm, hr, hrm, hga 0, hga 1, hga 2]
      have hcoef := congrArg (fun a => jetCoeff M a (L + 1)) hjt
      rw [hTrunc M _ (L + 1), hTrunc M _ (L + 1)] at hcoef
      simp only [hL1M, ↓reduceIte] at hcoef
      have h1 : ampTaylorCoeff (fun ε => k5GraphU (φ₁ ε (false, false) j (J_of (G₁ (false, false)) (ε, w)))) (L + 1) =
          ampTaylorCoeff (fun ε => k5GraphU (φ₁ ε (false, false) j
            (k5Jet1 (R₁.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5]))) (L + 1) :=
        d3b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono hJe_ev fun ε hε => by rw [hε]) (L + 1)
      have h2 : ampTaylorCoeff (fun ε => G₁ j (ε, Q_G1 (ε, w))) (L + 1) =
          ampTaylorCoeff (fun ε => R₁.lift.graph ε j (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))
            (k5DirProj (φ₁ ε (false, false) j) (R₁.lift.graph ε (false, false)
              (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5])) (L + 1) :=
        d3b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono hJe_ev fun ε hε => by
          simp only [G₁, Q_G1, k5DirProj, d3b_append_4, d3b_append_5, hε]
          congr 1
          ext idx; simp [Fin.append_left]) (L + 1)
      exact h1.trans (hcoef.trans h2.symm)
  -- Now compute the exact `ε^(L+1)` perturbation between `G₁` and `h₁`!
  let vJ : P9Pt := ![g (false, false) w - w 4 * k5PD 4 (g (false, false)) w,
    k5PD 4 (g (false, false)) w, 0, -k5PD 5 (g (false, false)) w, 0]
  have hJ_diff : ∀ ε ∈ ball (0 : ℂ) rε,
      J_of (G₁ (false, false)) (ε, w) = J_of (h₁ (false, false)) (ε, w) + ε ^ (L + 1) • vJ := by
    intro ε hε
    have hpd_h1 : ∀ s : Fin 6,
        k5PD s (fun y => h₁ (false, false) (ε, y)) w =
          k5PD s (fun y => G₁ (false, false) (ε, y)) w - ε ^ (L + 1) * k5PD s (g (false, false)) w := by
      intro s
      have hA1 : DifferentiableAt ℂ (fun y => G₁ (false, false) (ε, y)) w :=
        (d3b_an_slice_snd (hG1_an (ε, w) ⟨hε, hwU.1⟩)).differentiableAt
      have hA2 : DifferentiableAt ℂ (g (false, false)) w := (hgAn (false, false) w hwU.1).differentiableAt
      have hfd : HasFDerivAt (fun y => h₁ (false, false) (ε, y))
          (fderiv ℂ (fun y => G₁ (false, false) (ε, y)) w -
            ε ^ (L + 1) • fderiv ℂ (g (false, false)) w) w :=
        (hA1.hasFDerivAt.fun_sub (hA2.hasFDerivAt.const_mul (ε ^ (L + 1)))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => rfl)
      change fderiv ℂ (fun y => h₁ (false, false) (ε, y)) w (Pi.single s 1) = _
      rw [hfd.fderiv]
      simp [k5PD]
    ext m; fin_cases m
    · change G₁ (false, false) (ε, w) - w 4 * k5PD 4 (fun y => G₁ (false, false) (ε, y)) w =
        (h₁ (false, false) (ε, w) - w 4 * k5PD 4 (fun y => h₁ (false, false) (ε, y)) w) +
          ε ^ (L + 1) * (g (false, false) w - w 4 * k5PD 4 (g (false, false)) w)
      simp only [h₁, hpd_h1 4]; ring
    · change k5PD 4 (fun y => G₁ (false, false) (ε, y)) w =
        k5PD 4 (fun y => h₁ (false, false) (ε, y)) w + ε ^ (L + 1) * k5PD 4 (g (false, false)) w
      simp only [hpd_h1 4]; ring
    · change w 4 = w 4 + ε ^ (L + 1) * 0; ring
    · change -k5PD 5 (fun y => G₁ (false, false) (ε, y)) w =
        -k5PD 5 (fun y => h₁ (false, false) (ε, y)) w + ε ^ (L + 1) * (-k5PD 5 (g (false, false)) w)
      simp only [hpd_h1 5]; ring
    · change w 5 = w 5 + ε ^ (L + 1) * 0; ring
  have hJm_w : J_of (h₁ (false, false)) (0, w) ∈ Vj := (hbox (0, w) ⟨Metric.mem_ball_self hη, hw⟩).2.2.1
  have hJh1_an_eps : AnalyticAt ℂ (fun ε => J_of (h₁ (false, false)) (ε, w)) 0 :=
    d3b_an_pi fun m => d3b_an_slice_fst (hJ_an _ (hh1An_U6 (false, false)) m (0, w)
      ⟨Metric.mem_ball_self hrε, hwU.1⟩)
  have hU_an_z : AnalyticAt ℂ (fun u : ℂ × P9Pt => k5GraphU (φ₁ u.1 (false, false) j u.2))
      (0, J_of (h₁ (false, false)) (0, w)) :=
    d3b_an_add (((hAll j).1 0).1 _ ⟨Metric.mem_ball_self hrε, hJm_w⟩)
      (d3b_an_mul (((hAll j).1 2).1 _ ⟨Metric.mem_ball_self hrε, hJm_w⟩)
        (((hAll j).1 1).1 _ ⟨Metric.mem_ball_self hrε, hJm_w⟩))
  have hpert_LHS := (d3b_ampTaylorCoeff_perturb hCalc hTrunc hRing hBasic vJ (Nat.succ_pos L)
    hU_an_z hJh1_an_eps).2
  have hLHS_pert : ampTaylorCoeff (fun ε =>
      k5GraphU (φ₁ ε (false, false) j (J_of (G₁ (false, false)) (ε, w))) -
      k5GraphU (φ₁ ε (false, false) j (J_of (h₁ (false, false)) (ε, w)))) (L + 1) =
      ((if false = j.1 then (1 : ℂ) else (w 5)⁻¹) * (if false = j.2 then 1 else (w 4)⁻¹)) *
        g (false, false) w := by
    rw [d3b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε))
      fun ε hε => by rw [hJ_diff ε hε]), hpert_LHS]
    have hφ0_nhds : (fun z => k5GraphU (φ₁ 0 (false, false) j z)) =ᶠ[𝓝 (J_of (h₁ (false, false)) (0, w))]
        (fun z => k5GraphU (k5Transition (false, false) j z)) := by
      filter_upwards [hVopen.mem_nhds hJm_w] with z hz
      have hφ_eq := (hφ0 (false, false) j z (hVsub hz)).1
      dsimp only at hφ_eq
      dsimp only [φ₁]; rw [hφ_eq]
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hφ0_nhds, hJ_h1_0 w hwU.1,
      hJ_eq_jet1 _ _ (fun _ => rfl) hG1_an (0, w) ⟨Metric.mem_ball_self hrε, hwU.1⟩]
    have hw4ne : (false : Bool) ≠ j.2 → w 4 ≠ 0 := fun hj =>
      norm_ne_zero_iff.mp (ne_of_gt (lt_trans (inv_pos.mpr (lt_trans zero_lt_one h1Rann))
        (hwU.2.1 (by cases h : j.2 <;> simp [h] at hj ⊢))))
    have hw5ne : (false : Bool) ≠ j.1 → w 5 ≠ 0 := fun hj =>
      norm_ne_zero_iff.mp (ne_of_gt (lt_trans (inv_pos.mpr (lt_trans zero_lt_one h1Rann))
        (hwU.2.2 (by cases h : j.1 <;> simp [h] at hj ⊢))))
    have hpd_g := d3b_k5Jet1_in_fin6 hU6s_open (hgAn (false, false)) hwU.1
    dsimp only at hpd_g
    have hvJ_eq : vJ =
        ![g (false, false) w - w 4 * fderiv ℂ (fun q' : K5Dir =>
            g (false, false) (Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k)) q')) ![w 4, w 5] (Pi.single 0 1),
          fderiv ℂ (fun q' : K5Dir =>
            g (false, false) (Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k)) q')) ![w 4, w 5] (Pi.single 0 1),
          0,
          -fderiv ℂ (fun q' : K5Dir =>
            g (false, false) (Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k)) q')) ![w 4, w 5] (Pi.single 1 1),
          0] := by
      dsimp only [vJ]; rw [hpd_g.1, hpd_g.2]
    have hgw_eq : g (false, false) (Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k)) ![w 4, w 5]) =
        g (false, false) w := by
      congr 1; ext k; refine Fin.addCases (m := 4) (n := 2) (fun a => by simp [Fin.append_left])
        (fun b => by
          fin_cases b
          · change Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k)) ![w 4, w 5] 4 = w 4; exact d3b_append_4 _ _
          · change Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k)) ![w 4, w 5] 5 = w 5; exact d3b_append_5 _ _) k
    rw [hvJ_eq]
    have hfd := d3b_fderiv_k5GraphU_transition_jet1 (false, false) j
      (R₁.lift.graph 0 (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))))
      (fun q' => g (false, false) (Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k)) q'))
      ![w 4, w 5] hw4ne hw5ne
    simpa only [hgw_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hfd
  -- RHS perturbation: `Q_G1 (ε, w) - Q_h1 (ε, w)` has vanishing `ampTaylorCoeff` for ALL `k ≤ L + 1`!
  have hQ_pert_zero : ∀ s : Fin 6, ∀ k ≤ L + 1,
      ampTaylorCoeff (fun ε => Q_G1 (ε, w) s - Q_h1 (ε, w) s) k = 0 := by
    intro s k hk
    refine Fin.addCases (m := 4) (n := 2) (fun a => ?_) (fun b => ?_) s
    · simp [Q_G1, Q_h1, Fin.append_left, ampTaylorCoeff]
    · have hφ_pert : ∀ m ∈ ({2, 4} : Finset (Fin 5)),
          ampTaylorCoeff (fun ε =>
            φ₁ ε (false, false) j (J_of (G₁ (false, false)) (ε, w)) m -
            φ₁ ε (false, false) j (J_of (h₁ (false, false)) (ε, w)) m) k = 0 := by
        intro m hm
        have hp := d3b_ampTaylorCoeff_perturb hCalc hTrunc hRing hBasic vJ (Nat.succ_pos L)
          (((hAll j).1 m).1 (0, J_of (h₁ (false, false)) (0, w)) ⟨Metric.mem_ball_self hrε, hJm_w⟩)
          hJh1_an_eps
        rw [d3b_ampTaylorCoeff_congr_eq (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε))
          fun ε hε => by rw [hJ_diff ε hε])]
        by_cases hlt : k < L + 1
        · exact hp.1 k hlt
        · have heq : k = L + 1 := by omega
          subst heq; rw [hp.2]
          have hφ0_nhds : (fun z => φ₁ 0 (false, false) j z m) =ᶠ[𝓝 (J_of (h₁ (false, false)) (0, w))]
              (fun z => k5Transition (false, false) j z m) := by
            filter_upwards [hVopen.mem_nhds hJm_w] with z hz
            have hφ_eq := (hφ0 (false, false) j z (hVsub hz)).1
            dsimp only at hφ_eq
            dsimp only [φ₁]; rw [hφ_eq]
          rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hφ0_nhds]
          have hdz := d3b_fderiv_k5Transition_dir_zero (false, false) j
            (J_of (h₁ (false, false)) (0, w)) vJ rfl rfl
            (fun hj => (hVsub hJm_w).2.1.2 hj) (fun hj => (hVsub hJm_w).2.1.1 hj)
          fin_cases m <;> simp at hm
          · exact hdz.1
          · exact hdz.2
      simp only [Q_G1, Q_h1, Fin.append_right]
      fin_cases b
      · exact hφ_pert 2 (by decide)
      · exact hφ_pert 4 (by decide)
  -- Hence `ampTaylorCoeff (fun ε => G₁ j (ε, Q_G1 (ε, w)) - G₁ j (ε, Q_h1 (ε, w))) (L + 1) = 0`
  -- (apply Engine Clause 3 with `p = 0, S = ∅, U = univ`!)
  have hRHS_pert_0 : ampTaylorCoeff (fun ε => G₁ j (ε, Q_G1 (ε, w)) - G₁ j (ε, Q_h1 (ε, w))) (L + 1) = 0 := by
    have h0 := hEng.2.2.1.2 0 6 ∅ ∅ Set.univ U6s η (L + 1) (L + 1)
      (fun u => Q_G1 (u.1, w)) (fun u => Q_h1 (u.1, w)) (G₁ j) (G₁ j)
      isOpen_univ hU6s_open hη le_rfl
      (fun k => Fin.addCases (m := 4) (n := 2)
        (fun a => fun u _ => by simp [Q_G1, Fin.append_left]; exact analyticAt_const)
        (fun b => fun u hu => by
          have hJ1m : J_of (G₁ (false, false)) (u.1, w) ∈ Vj := by
            rw [hJ_eq_jet1 _ _ (fun _ => rfl) hG1_an (u.1, w) ⟨Metric.ball_subset_ball hη_le_rε hu.1, hwU.1⟩]
            exact ((hAll j).2 w hwU.1 hwU.2.1 hwU.2.2 u.1 (Metric.ball_subset_ball hη_le_rε hu.1)).1
          have hJ1an : AnalyticAt ℂ (fun v : ℂ × (Fin 0 → ℂ) => J_of (G₁ (false, false)) (v.1, w)) u :=
            d3b_an_pi fun m => d3b_an_comp_of (f := fun v : ℂ × (Fin 0 → ℂ) => (v.1, w)) (analyticAt_fst.prod analyticAt_const) (hJ_an _ hG1_an m (u.1, w)
              ⟨Metric.ball_subset_ball hη_le_rε hu.1, hwU.1⟩)
          simp only [Q_G1, Fin.append_right]
          fin_cases b
          · change AnalyticAt ℂ (fun v : ℂ × (Fin 0 → ℂ) => φ₁ v.1 (false, false) j (J_of (G₁ (false, false)) (v.1, w)) 2) u
            exact d3b_an_comp_of (f := fun v : ℂ × (Fin 0 → ℂ) => (v.1, J_of (G₁ (false, false)) (v.1, w))) (analyticAt_fst.prod hJ1an) (((hAll j).1 2).1 (u.1, J_of (G₁ (false, false)) (u.1, w))
              ⟨Metric.ball_subset_ball hη_le_rε hu.1, hJ1m⟩)
          · change AnalyticAt ℂ (fun v : ℂ × (Fin 0 → ℂ) => φ₁ v.1 (false, false) j (J_of (G₁ (false, false)) (v.1, w)) 4) u
            exact d3b_an_comp_of (f := fun v : ℂ × (Fin 0 → ℂ) => (v.1, J_of (G₁ (false, false)) (v.1, w))) (analyticAt_fst.prod hJ1an) (((hAll j).1 4).1 (u.1, J_of (G₁ (false, false)) (u.1, w))
              ⟨Metric.ball_subset_ball hη_le_rε hu.1, hJ1m⟩)) k)
      (fun k => Fin.addCases (m := 4) (n := 2)
        (fun a => fun u _ => by simp [Q_h1, Fin.append_left]; exact analyticAt_const)
        (fun b => fun u hu => by
          simp only [Q_h1, Fin.append_right]
          fin_cases b
          · change AnalyticAt ℂ (fun v : ℂ × (Fin 0 → ℂ) => φ₁ v.1 (false, false) j (J_of (h₁ (false, false)) (v.1, w)) 2) u
            exact d3b_an_comp_of (f := fun v : ℂ × (Fin 0 → ℂ) => (v.1, w)) (analyticAt_fst.prod analyticAt_const) (hφJ_an1 2 (u.1, w) ⟨hu.1, hw⟩)
          · change AnalyticAt ℂ (fun v : ℂ × (Fin 0 → ℂ) => φ₁ v.1 (false, false) j (J_of (h₁ (false, false)) (v.1, w)) 4) u
            exact d3b_an_comp_of (f := fun v : ℂ × (Fin 0 → ℂ) => (v.1, w)) (analyticAt_fst.prod analyticAt_const) (hφJ_an1 4 (u.1, w) ⟨hu.1, hw⟩)) k)
      (fun u hu => ⟨(hbox (u.1, w) ⟨hu.1, hw⟩).2.2.2.2.1, (hbox (u.1, w) ⟨hu.1, hw⟩).2.2.2.1⟩)
      (fun _ _ => hQ0w.2.1)
      (fun _ _ _ _ h => False.elim (Finset.notMem_empty _ h))
      (fun s l hl => by
        refine (hId 0 ∅ Set.univ isOpen_univ).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero isOpen_univ _) fun _ _ => ?_
        exact (hQ_pert_zero s l hl).symm)
      (hG1j_an.mono (prod_mono (Metric.ball_subset_ball hη_le_rε) Subset.rfl))
      (hG1j_an.mono (prod_mono (Metric.ball_subset_ball hη_le_rε) Subset.rfl))
      (fun l _ => by
        refine (hId 6 ∅ U6s hU6s_open).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero hU6s_open _) fun _ _ => ?_
        simp [ampTaylorCoeff])
      (L + 1) le_rfl
    rw [Nat.sub_self] at h0
    exact (hId 0 ∅ Set.univ isOpen_univ).2.2.2.2.2.1 0 _ h0 (Fin.elim0 : Fin 0 → ℂ) (Set.mem_univ _)
      (fun _ h => False.elim (Finset.notMem_empty _ h))
  -- And `ampTaylorCoeff (fun ε => G₁ j (ε, Q_h1 (ε, w)) - h₁ j (ε, Q_h1 (ε, w))) (L + 1) = g j (Q_h1 (0, w))`!
  have hRHS_pert_g : ampTaylorCoeff (fun ε => G₁ j (ε, Q_h1 (ε, w)) - h₁ j (ε, Q_h1 (ε, w))) (L + 1) =
      g j (Q_h1 (0, w)) := by
    have hrew : (fun ε => G₁ j (ε, Q_h1 (ε, w)) - h₁ j (ε, Q_h1 (ε, w))) =
        (fun ε => ε ^ (L + 1) * g j (Q_h1 (ε, w))) := by
      funext ε; simp [h₁]
    rw [hrew]
    have hgQ_an : AnalyticAt ℂ (fun ε => g j (Q_h1 (ε, w))) 0 :=
      d3b_an_comp_of (d3b_an_pi fun k => Fin.addCases (m := 4) (n := 2)
        (fun a => by simp [Q_h1, Fin.append_left]; exact analyticAt_const)
        (fun b => by
          simp only [Q_h1, Fin.append_right]
          fin_cases b
          · change AnalyticAt ℂ (fun ε => φ₁ ε (false, false) j (J_of (h₁ (false, false)) (ε, w)) 2) 0
            exact d3b_an_slice_fst (hφJ_an1 2 (0, w) ⟨Metric.mem_ball_self hη, hw⟩)
          · change AnalyticAt ℂ (fun ε => φ₁ ε (false, false) j (J_of (h₁ (false, false)) (ε, w)) 4) 0
            exact d3b_an_slice_fst (hφJ_an1 4 (0, w) ⟨Metric.mem_ball_self hη, hw⟩)) k) (hgAn j (Q_h1 (0, w)) hQ0w.2.2.2)
    rw [d3b_ampTaylorCoeff_pow_mul hTrunc hRing hBasic (L + 1) hgQ_an (L + 1)]
    simp [ampTaylorCoeff]
  -- Combine by linearity of `ampTaylorCoeff`!
  have hA_uG1 : AnalyticAt ℂ (fun ε => k5GraphU (φ₁ ε (false, false) j (J_of (G₁ (false, false)) (ε, w)))) 0 :=
    d3b_an_comp_of (f := fun ε : ℂ => (ε, J_of (G₁ (false, false)) (ε, w)))
      (analyticAt_id.prod (d3b_an_pi fun m => d3b_an_slice_fst (hJ_an _ hG1_an m (0, w)
        ⟨Metric.mem_ball_self hrε, hwU.1⟩))) (by rw [← hJ_h1_0 w hwU.1]; exact hU_an_z)
  have hA_uh1 : AnalyticAt ℂ (fun ε => k5GraphU (φ₁ ε (false, false) j (J_of (h₁ (false, false)) (ε, w)))) 0 :=
    d3b_an_add (d3b_an_slice_fst (hφJ_an1 0 (0, w) ⟨Metric.mem_ball_self hη, hw⟩))
      (d3b_an_mul (d3b_an_slice_fst (hφJ_an1 2 (0, w) ⟨Metric.mem_ball_self hη, hw⟩))
        (d3b_an_slice_fst (hφJ_an1 1 (0, w) ⟨Metric.mem_ball_self hη, hw⟩)))
  have hA_u2 : AnalyticAt ℂ (fun ε => k5GraphU (φ₂ ε (false, false) j (J_of (G₂ (false, false)) (ε, w)))) 0 :=
    d3b_an_add (d3b_an_slice_fst (hφJ_an2 0 (0, w) ⟨Metric.mem_ball_self hη, hw⟩))
      (d3b_an_mul (d3b_an_slice_fst (hφJ_an2 2 (0, w) ⟨Metric.mem_ball_self hη, hw⟩))
        (d3b_an_slice_fst (hφJ_an2 1 (0, w) ⟨Metric.mem_ball_self hη, hw⟩)))
  have hA_QG1 : AnalyticAt ℂ (fun ε => G₁ j (ε, Q_G1 (ε, w))) 0 :=
    d3b_an_comp_of (analyticAt_id.prod (d3b_an_pi fun k => Fin.addCases (m := 4) (n := 2)
        (fun a => by simp [Q_G1, Fin.append_left]; exact analyticAt_const)
        (fun b => by
          have hJG1 : AnalyticAt ℂ (fun ε => J_of (G₁ (false, false)) (ε, w)) 0 :=
            d3b_an_pi fun m => d3b_an_slice_fst (hJ_an _ hG1_an m (0, w) ⟨Metric.mem_ball_self hrε, hwU.1⟩)
          have hJm1 : J_of (G₁ (false, false)) (0, w) ∈ Vj := by rw [← hJ_h1_0 w hwU.1]; exact hJm_w
          simp only [Q_G1, Fin.append_right]
          fin_cases b
          · change AnalyticAt ℂ (fun ε => φ₁ ε (false, false) j (J_of (G₁ (false, false)) (ε, w)) 2) 0
            exact d3b_an_comp_of (f := fun ε => (ε, J_of (G₁ (false, false)) (ε, w))) (analyticAt_id.prod hJG1) (((hAll j).1 2).1 _ ⟨Metric.mem_ball_self hrε, hJm1⟩)
          · change AnalyticAt ℂ (fun ε => φ₁ ε (false, false) j (J_of (G₁ (false, false)) (ε, w)) 4) 0
            exact d3b_an_comp_of (f := fun ε => (ε, J_of (G₁ (false, false)) (ε, w))) (analyticAt_id.prod hJG1) (((hAll j).1 4).1 _ ⟨Metric.mem_ball_self hrε, hJm1⟩)) k)) (hG1j_an (0, Q_G1 (0, w)) ⟨Metric.mem_ball_self hrε, by rw [hQ0w.2.1]; exact hQ0w.2.2.2⟩)
  have hA_Qh1_G : AnalyticAt ℂ (fun ε => G₁ j (ε, Q_h1 (ε, w))) 0 :=
    d3b_an_comp_of (analyticAt_id.prod (d3b_an_pi fun k => Fin.addCases (m := 4) (n := 2)
        (fun a => by simp [Q_h1, Fin.append_left]; exact analyticAt_const)
        (fun b => by
          simp only [Q_h1, Fin.append_right]
          fin_cases b
          · change AnalyticAt ℂ (fun ε => φ₁ ε (false, false) j (J_of (h₁ (false, false)) (ε, w)) 2) 0
            exact d3b_an_slice_fst (hφJ_an1 2 (0, w) ⟨Metric.mem_ball_self hη, hw⟩)
          · change AnalyticAt ℂ (fun ε => φ₁ ε (false, false) j (J_of (h₁ (false, false)) (ε, w)) 4) 0
            exact d3b_an_slice_fst (hφJ_an1 4 (0, w) ⟨Metric.mem_ball_self hη, hw⟩)) k)) (hG1j_an (0, Q_h1 (0, w)) ⟨Metric.mem_ball_self hrε, hQ0w.2.2.2⟩)
  have hA_Qh1_h : AnalyticAt ℂ (fun ε => h₁ j (ε, Q_h1 (ε, w))) 0 :=
    d3b_an_comp_of (analyticAt_id.prod (d3b_an_pi fun k => Fin.addCases (m := 4) (n := 2)
        (fun a => by simp [Q_h1, Fin.append_left]; exact analyticAt_const)
        (fun b => by
          simp only [Q_h1, Fin.append_right]
          fin_cases b
          · change AnalyticAt ℂ (fun ε => φ₁ ε (false, false) j (J_of (h₁ (false, false)) (ε, w)) 2) 0
            exact d3b_an_slice_fst (hφJ_an1 2 (0, w) ⟨Metric.mem_ball_self hη, hw⟩)
          · change AnalyticAt ℂ (fun ε => φ₁ ε (false, false) j (J_of (h₁ (false, false)) (ε, w)) 4) 0
            exact d3b_an_slice_fst (hφJ_an1 4 (0, w) ⟨Metric.mem_ball_self hη, hw⟩)) k)) (hh1An_U6 j (0, Q_h1 (0, w)) ⟨Metric.mem_ball_self hrε, hQ0w.2.2.2⟩)
  have hA_Q2 : AnalyticAt ℂ (fun ε => G₂ j (ε, Q_2 (ε, w))) 0 :=
    d3b_an_comp_of (analyticAt_id.prod (d3b_an_pi fun k => Fin.addCases (m := 4) (n := 2)
        (fun a => by simp [Q_2, Fin.append_left]; exact analyticAt_const)
        (fun b => by
          simp only [Q_2, Fin.append_right]
          fin_cases b
          · change AnalyticAt ℂ (fun ε => φ₂ ε (false, false) j (J_of (G₂ (false, false)) (ε, w)) 2) 0
            exact d3b_an_slice_fst (hφJ_an2 2 (0, w) ⟨Metric.mem_ball_self hη, hw⟩)
          · change AnalyticAt ℂ (fun ε => φ₂ ε (false, false) j (J_of (G₂ (false, false)) (ε, w)) 4) 0
            exact d3b_an_slice_fst (hφJ_an2 4 (0, w) ⟨Metric.mem_ball_self hη, hw⟩)) k)) (hG2j_an (0, Q_2 (0, w)) ⟨Metric.mem_ball_self hrε, by rw [hQ0w.2.2.1]; exact hQ0w.2.2.2⟩)
  have e1 := d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA_Qh1_h hA_Q2 (L + 1)
  have e2 := d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA_uh1 hA_u2 (L + 1)
  have e3 := d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA_uG1 hA_uh1 (L + 1)
  have e4 := d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA_QG1 hA_Qh1_G (L + 1)
  have e5 := d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA_Qh1_G hA_Qh1_h (L + 1)
  have ga1 := hGA_eq true; simp only [↓reduceIte] at ga1
  have ga2 := hGA_eq false; simp only [Bool.false_eq_true, ↓reduceIte] at ga2
  change ampTaylorCoeff (fun ε => h₁ j (ε, Q_h1 (ε, w)) - G₂ j (ε, Q_2 (ε, w))) (L + 1) -
      ampTaylorCoeff (fun ε => k5GraphU (φ₁ ε (false, false) j (J_of (h₁ (false, false)) (ε, w))) -
        k5GraphU (φ₂ ε (false, false) j (J_of (G₂ (false, false)) (ε, w)))) (L + 1) = _
  rw [← hQ0w.1]
  linear_combination e1 - e2 - e3 + e4 + e5 + hLHS_pert - hRHS_pert_0 - hRHS_pert_g - ga1 + ga2

/-- Standalone Step B of Clause 1: deduce `g i ∈ k5LocIdeal {0,1,2,3} U6s (Dnew + 1)` from the
4-corner vanishing and gluing equations via `d3b_O11_four_corner_zero`. Extracted from
`d3b_clause1_contact_to_graph` to keep elaboration well below the 200k heartbeat limit. -/
private theorem d3b_clause1_stepB_ideal
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    (hCirc : T_6_jet_amp_coeff_circle)
    {M L Dnew : ℕ} (hLM : L + 1 ≤ M)
    (C₁ C₂ : GenerationStage M) (R₁ R₂ : SourceStageReadout)
    (rε_g rPt0 rPt R' Rann : ℝ)
    (hrε_g : 0 < rε_g) (hrPt0 : 0 < rPt0) (hrPt : 0 < rPt)
    (hrPt_le0 : rPt ≤ rPt0) (hrPt0_le : rPt0 < min R₁.pointRadius R₂.pointRadius)
    (h1R' : 1 < R') (hR'_le : R' ≤ min R₁.directionRadius R₂.directionRadius)
    (h1Rann : 1 < Rann) (hRannR' : Rann < R')
    (hSR₁ : IsSourceStageReadout C₁ R₁) (hSR₂ : IsSourceStageReadout C₂ R₂)
    (hGr₁ : ∀ x ∈ ball (0 : MPt) R₁.pointRadius,
      (∀ i (q : K5Dir), ‖q‖ < R₁.directionRadius → residue M (C₁.graph i x q) = ft2FlatScalar i x q) ∧
      ∀ a₁ b₁ : Bool, C₁.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0]))
    (hGr₂ : ∀ x ∈ ball (0 : MPt) R₂.pointRadius,
      (∀ i (q : K5Dir), ‖q‖ < R₂.directionRadius → residue M (C₂.graph i x q) = ft2FlatScalar i x q) ∧
      ∀ a₁ b₁ : Bool, C₂.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0]))
    (U6 U6s : Set (Fin 6 → ℂ))
    (hU6s_eq : U6s = {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'})
    (hU6s_open : IsOpen U6s) (hU6s_sub : U6s ⊆ U6)
    (G₁ G₂ : K5Chart → ℂ × (Fin 6 → ℂ) → ℂ)
    (hG₁_eq : ∀ i u, G₁ i u = R₁.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5])
    (hG₂_eq : ∀ i u, G₂ i u = R₂.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5])
    (hGAn_U6 : ∀ i, AnalyticOnNhd ℂ (G₁ i) (ball 0 rε_g ×ˢ U6) ∧ AnalyticOnNhd ℂ (G₂ i) (ball 0 rε_g ×ˢ U6))
    (g : K5Chart → (Fin 6 → ℂ) → ℂ)
    (hg_eq : ∀ i w, g i w = ampTaylorCoeff (fun ε => G₁ i (ε, w) - G₂ i (ε, w)) (L + 1))
    (hgAn : ∀ i, AnalyticOnNhd ℂ (g i) U6s)
    (hGlue : ∀ j : K5Chart,
      let Uann : Set (Fin 6 → ℂ) :=
        {w ∈ U6s | (j.2 = true → (Rann)⁻¹ < ‖w 4‖) ∧ (j.1 = true → (Rann)⁻¹ < ‖w 5‖)}
      (fun w : Fin 6 → ℂ =>
        ((if false = j.1 then (1 : ℂ) else (w 5)⁻¹) * (if false = j.2 then 1 else (w 4)⁻¹)) *
          g (false, false) w -
        g j (Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k))
          ![if false = j.2 then w 4 else (w 4)⁻¹, if false = j.1 then w 5 else (w 5)⁻¹])) ∈
        k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6)) Uann (Dnew + 1)) :
    ∀ i : K5Chart, g i ∈ k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6)) U6s (Dnew + 1) := by
  let S6 : Finset (Fin 6) := {0, 1, 2, 3}
  have hU6s_mem : ∀ {w : Fin 6 → ℂ}, w ∈ U6s ↔ (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R' := by
    intro w; rw [hU6s_eq]; rfl
  have hpd_mul : ∀ (ls : List (Fin 6)), (∀ k ∈ ls, k ∈ S6) →
      ∀ (U : Set (Fin 6 → ℂ)), IsOpen U → ∀ (c : ℂ → ℂ → ℂ) (f : (Fin 6 → ℂ) → ℂ),
        AnalyticOnNhd ℂ (fun y : Fin 6 → ℂ => c (y 4) (y 5)) U →
        AnalyticOnNhd ℂ f U →
        ∀ w ∈ U, ls.foldr k5PD (fun y => c (y 4) (y 5) * f y) w =
          c (w 4) (w 5) * ls.foldr k5PD f w := by
    intro ls
    induction ls with
    | nil => intro _ _ _ _ _ _ _ _ _; rfl
    | cons a t ih =>
      intro hat U hU c f hc hf w hw
      have haS : a ∈ S6 := hat a (by simp)
      have htS : ∀ k ∈ t, k ∈ S6 := fun k hk => hat k (by simp [hk])
      have hne4 : a ≠ 4 := fun h => by subst h; simp [S6] at haS
      have hne5 : a ≠ 5 := fun h => by subst h; simp [S6] at haS
      have ht_an : AnalyticOnNhd ℂ (t.foldr k5PD f) U := by
        clear ih htS hat; induction t with
        | nil => exact hf
        | cons b t' iht => exact (hId 6 S6 U hU).2.2.2.2.2.2.1 _ b iht
      have ht_eq : t.foldr k5PD (fun y => c (y 4) (y 5) * f y) =ᶠ[𝓝 w]
          (fun y => c (y 4) (y 5) * t.foldr k5PD f y) := by
        filter_upwards [hU.mem_nhds hw] with y hy
        exact ih htS U hU c f hc hf y hy
      have hl : HasDerivAt (fun z : ℂ => w + z • Pi.single a (1 : ℂ)) (Pi.single a (1 : ℂ)) 0 := by
        have h1 := (hasDerivAt_const (0 : ℂ) w).add ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a (1 : ℂ)))
        rw [zero_add, one_smul] at h1
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have h0w : w + (0 : ℂ) • Pi.single a (1 : ℂ) = w := by simp
      have hAn_cf : AnalyticAt ℂ (t.foldr k5PD (fun y => c (y 4) (y 5) * f y)) w :=
        (d3b_an_mul (hc w hw) (ht_an w hw)).congr ht_eq.symm
      have hd_f : HasDerivAt (fun z : ℂ => t.foldr k5PD f (w + z • Pi.single a (1 : ℂ)))
          (k5PD a (t.foldr k5PD f) w) 0 :=
        d3b_hasDerivAt_line (ht_an w hw)
      have hd_cf : HasDerivAt (fun z : ℂ => t.foldr k5PD (fun y => c (y 4) (y 5) * f y) (w + z • Pi.single a (1 : ℂ)))
          (c (w 4) (w 5) * k5PD a (t.foldr k5PD f) w) 0 := by
        refine (hd_f.const_mul (c (w 4) (w 5))).congr_of_eventuallyEq ?_
        filter_upwards [hl.continuousAt.preimage_mem_nhds (by rw [h0w]; exact ht_eq)] with z hz
        rw [hz]; dsimp only
        rw [show (w + z • (Pi.single a (1 : ℂ) : Fin 6 → ℂ)) 4 = w 4 by simp [Ne.symm hne4],
          show (w + z • (Pi.single a (1 : ℂ) : Fin 6 → ℂ)) 5 = w 5 by simp [Ne.symm hne5]]
      have hd_k5 : HasDerivAt (fun z : ℂ => t.foldr k5PD (fun y => c (y 4) (y 5) * f y) (w + z • Pi.single a (1 : ℂ)))
          (k5PD a (t.foldr k5PD (fun y => c (y 4) (y 5) * f y)) w) 0 :=
        d3b_hasDerivAt_line hAn_cf
      exact hd_k5.unique hd_cf
  have hpd_comp : ∀ (ls : List (Fin 6)), (∀ k ∈ ls, k ∈ S6) →
      ∀ (U : Set (Fin 6 → ℂ)), IsOpen U → ∀ (ψ : ℂ → ℂ → K5Dir) (f : (Fin 6 → ℂ) → ℂ),
        (∀ y ∈ U, Fin.append (fun k : Fin 4 => y (Fin.castAdd 2 k)) (ψ (y 4) (y 5)) ∈ U6s) →
        AnalyticOnNhd ℂ (fun y : Fin 6 → ℂ => Fin.append (fun k : Fin 4 => y (Fin.castAdd 2 k)) (ψ (y 4) (y 5))) U →
        AnalyticOnNhd ℂ f U6s →
        ∀ w ∈ U, ls.foldr k5PD (fun y => f (Fin.append (fun k : Fin 4 => y (Fin.castAdd 2 k)) (ψ (y 4) (y 5)))) w =
          (ls.foldr k5PD f) (Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k)) (ψ (w 4) (w 5))) := by
    intro ls
    induction ls with
    | nil => intro _ _ _ _ _ _ _ _ _ _; rfl
    | cons a t ih =>
      intro hat U hU ψ f hmap hψ hf w hw
      have haS : a ∈ S6 := hat a (by simp)
      have htS : ∀ k ∈ t, k ∈ S6 := fun k hk => hat k (by simp [hk])
      have hne4 : a ≠ 4 := fun h => by subst h; simp [S6] at haS
      have hne5 : a ≠ 5 := fun h => by subst h; simp [S6] at haS
      have ht_an : AnalyticOnNhd ℂ (t.foldr k5PD f) U6s := by
        clear ih htS hat; induction t with
        | nil => exact hf
        | cons b t' iht => exact (hId 6 S6 U6s hU6s_open).2.2.2.2.2.2.1 _ b iht
      have ht_eq : t.foldr k5PD (fun y => f (Fin.append (fun k : Fin 4 => y (Fin.castAdd 2 k)) (ψ (y 4) (y 5)))) =ᶠ[𝓝 w]
          (fun y => (t.foldr k5PD f) (Fin.append (fun k : Fin 4 => y (Fin.castAdd 2 k)) (ψ (y 4) (y 5)))) := by
        filter_upwards [hU.mem_nhds hw] with y hy
        exact ih htS U hU ψ f hmap hψ hf y hy
      have hl : HasDerivAt (fun z : ℂ => w + z • Pi.single a (1 : ℂ)) (Pi.single a (1 : ℂ)) 0 := by
        have h1 := (hasDerivAt_const (0 : ℂ) w).add ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a (1 : ℂ)))
        rw [zero_add, one_smul] at h1
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have h0w : w + (0 : ℂ) • Pi.single a (1 : ℂ) = w := by simp
      let w' := Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k)) (ψ (w 4) (w 5))
      have hshift : ∀ z : ℂ,
          Fin.append (fun k : Fin 4 => (w + z • (Pi.single a (1 : ℂ) : Fin 6 → ℂ)) (Fin.castAdd 2 k))
            (ψ ((w + z • (Pi.single a (1 : ℂ) : Fin 6 → ℂ)) 4) ((w + z • (Pi.single a (1 : ℂ) : Fin 6 → ℂ)) 5)) =
          w' + z • (Pi.single a (1 : ℂ) : Fin 6 → ℂ) := by
        intro z
        have h4 : (w + z • (Pi.single a (1 : ℂ) : Fin 6 → ℂ)) 4 = w 4 := by simp [Ne.symm hne4]
        have h5 : (w + z • (Pi.single a (1 : ℂ) : Fin 6 → ℂ)) 5 = w 5 := by simp [Ne.symm hne5]
        rw [h4, h5]
        ext k
        refine Fin.addCases (m := 4) (n := 2) (fun c => ?_) (fun b => ?_) k
        · simp [w', Fin.append_left]
        · have hne : Fin.natAdd 4 b ≠ a := fun h => by
            rw [← h] at haS; fin_cases b <;> simp [S6] at haS
          simp [w', Fin.append_right, Pi.single_eq_of_ne hne]
      have hAn_comp : AnalyticAt ℂ (t.foldr k5PD (fun y => f (Fin.append (fun k : Fin 4 => y (Fin.castAdd 2 k)) (ψ (y 4) (y 5))))) w :=
        (d3b_an_comp_of (hψ w hw) (ht_an w' (hmap w hw))).congr ht_eq.symm
      have hd_rhs : HasDerivAt (fun z : ℂ => t.foldr k5PD (fun y => f (Fin.append (fun k : Fin 4 => y (Fin.castAdd 2 k)) (ψ (y 4) (y 5)))) (w + z • Pi.single a (1 : ℂ)))
          (k5PD a (t.foldr k5PD f) w') 0 := by
        refine (d3b_hasDerivAt_line (v := Pi.single a (1 : ℂ)) (ht_an w' (hmap w hw))).congr_of_eventuallyEq ?_
        filter_upwards [hl.continuousAt.preimage_mem_nhds (by rw [h0w]; exact ht_eq)] with z hz
        rw [hz, hshift z]
      have hd_lhs : HasDerivAt (fun z : ℂ => t.foldr k5PD (fun y => f (Fin.append (fun k : Fin 4 => y (Fin.castAdd 2 k)) (ψ (y 4) (y 5)))) (w + z • Pi.single a (1 : ℂ)))
          (k5PD a (t.foldr k5PD (fun y => f (Fin.append (fun k : Fin 4 => y (Fin.castAdd 2 k)) (ψ (y 4) (y 5))))) w) 0 :=
        d3b_hasDerivAt_line hAn_comp
      exact hd_lhs.unique hd_rhs
  have hall_van : ∀ (ls : List (Fin 6)), ls.length < Dnew + 1 → (∀ k ∈ ls, k ∈ S6) →
      ∀ i (q : K5Dir), ‖q 0‖ < R' → ‖q 1‖ < R' → ls.foldr k5PD (g i) (Fin.append 0 q) = 0 := by
    intro ls hlen hls
    let H : K5Chart → K5Dir → ℂ := fun i q => ls.foldr k5PD (g i) (Fin.append 0 q)
    have hls_an : ∀ i, AnalyticOnNhd ℂ (ls.foldr k5PD (g i)) U6s := fun i => by
      clear hlen hls
      induction ls with
      | nil => exact hgAn i
      | cons a t ih => exact (hId 6 S6 U6s hU6s_open).2.2.2.2.2.2.1 _ a ih
    have hH_an : ∀ i, AnalyticOnNhd ℂ (H i) {q : K5Dir | ‖q 0‖ < R' ∧ ‖q 1‖ < R'} := by
      intro i q hq
      have hmem : Fin.append (0 : Fin 4 → ℂ) q ∈ U6s := hU6s_mem.mpr
        ⟨fun k => by simpa [Fin.append_left] using hrPt,
         by simpa [d3b_append_4] using hq.1,
         by simpa [d3b_append_5] using hq.2⟩
      exact d3b_an_comp_of (d3b_an_pi fun k => Fin.addCases (m := 4) (n := 2)
        (fun _ => by simp [Fin.append_left]; exact analyticAt_const)
        (fun b => by simp [Fin.append_right]; exact d3b_an_proj b q) k) (hls_an i _ hmem)
    have hCorner : ∀ a b : Bool, H (false, false) ![if a then 1 else 0, if b then 1 else 0] = 0 := by
      intro a b
      let q0 : K5Dir := ![if a then 1 else 0, if b then 1 else 0]
      have hq0_0 : ‖q0 0‖ < R' := by cases a <;> simp [q0, lt_trans zero_lt_one h1R', h1R']
      have hq0_1 : ‖q0 1‖ < R' := by cases b <;> simp [q0, lt_trans zero_lt_one h1R', h1R']
      have hzero_x : ∀ y : Fin 4 → ℂ, (∀ k : Fin 4, ‖y k‖ < rPt) →
          g (false, false) (Fin.append y q0) = 0 := by
        intro y hy
        let x : MPt := fun idx => y (finProdFinEquiv idx)
        have hx1 : x ∈ ball (0 : MPt) R₁.pointRadius := by
          rw [Metric.mem_ball, dist_zero_right]
          refine lt_of_lt_of_le ?_ (le_trans (le_of_lt hrPt0_le) (min_le_left _ _))
          rw [pi_norm_lt_iff hrPt0]; intro idx; exact lt_of_lt_of_le (hy _) hrPt_le0
        have hx2 : x ∈ ball (0 : MPt) R₂.pointRadius := by
          rw [Metric.mem_ball, dist_zero_right]
          refine lt_of_lt_of_le ?_ (le_trans (le_of_lt hrPt0_le) (min_le_right _ _))
          rw [pi_norm_lt_iff hrPt0]; intro idx; exact lt_of_lt_of_le (hy _) hrPt_le0
        have hq1 : ‖q0‖ < R₁.directionRadius := by
          refine lt_of_lt_of_le ?_ (le_trans hR'_le (min_le_left _ _))
          rw [pi_norm_lt_iff (lt_trans zero_lt_one h1R')]; intro s; fin_cases s <;> [exact hq0_0; exact hq0_1]
        have hq2 : ‖q0‖ < R₂.directionRadius := by
          refine lt_of_lt_of_le ?_ (le_trans hR'_le (min_le_right _ _))
          rw [pi_norm_lt_iff (lt_trans zero_lt_one h1R')]; intro s; fin_cases s <;> [exact hq0_0; exact hq0_1]
        have hc1 := (hSR₁.2.2.1.1 (false, false) x hx1 q0 hq1).symm.trans ((hGr₁ x hx1).2 a b)
        have hc2 := (hSR₂.2.2.1.1 (false, false) x hx2 q0 hq2).symm.trans ((hGr₂ x hx2).2 a b)
        have h1 := congrArg (fun u => jetCoeff M u (L + 1)) hc1
        have h2 := congrArg (fun u => jetCoeff M u (L + 1)) hc2
        rw [hTrunc M _ (L + 1), (hBasic M).2.2.2.1 _ (L + 1)] at h1 h2
        simp only [hLM, ↓reduceIte, Nat.succ_ne_zero] at h1 h2
        have hmem : Fin.append y q0 ∈ U6s := hU6s_mem.mpr ⟨fun k => by simpa [Fin.append_left] using hy k,
          by simpa [d3b_append_4] using hq0_0,
          by simpa [d3b_append_5] using hq0_1⟩
        have hA1 : AnalyticAt ℂ (fun ε => G₁ (false, false) (ε, Fin.append y q0)) 0 :=
          d3b_an_slice_fst ((hGAn_U6 (false, false)).1 (0, Fin.append y q0) ⟨Metric.mem_ball_self hrε_g, hU6s_sub hmem⟩)
        have hA2 : AnalyticAt ℂ (fun ε => G₂ (false, false) (ε, Fin.append y q0)) 0 :=
          d3b_an_slice_fst ((hGAn_U6 (false, false)).2 (0, Fin.append y q0) ⟨Metric.mem_ball_self hrε_g, hU6s_sub hmem⟩)
        have hG1eq : (fun ε => G₁ (false, false) (ε, Fin.append y q0)) = (fun ε => R₁.lift.graph ε (false, false) x q0) := by
          funext ε; rw [hG₁_eq]
          have hx' : (fun idx : Index => Fin.append y q0 (Fin.castAdd 2 (finProdFinEquiv idx))) = x :=
            funext fun idx => by simp [x, Fin.append_left]
          have hq' : (![Fin.append y q0 4, Fin.append y q0 5] : K5Dir) = q0 := by
            ext s; fin_cases s <;> simp [d3b_append_4, d3b_append_5]
          rw [hx', hq']
        have hG2eq : (fun ε => G₂ (false, false) (ε, Fin.append y q0)) = (fun ε => R₂.lift.graph ε (false, false) x q0) := by
          funext ε; rw [hG₂_eq]
          have hx' : (fun idx : Index => Fin.append y q0 (Fin.castAdd 2 (finProdFinEquiv idx))) = x :=
            funext fun idx => by simp [x, Fin.append_left]
          have hq' : (![Fin.append y q0 4, Fin.append y q0 5] : K5Dir) = q0 := by
            ext s; fin_cases s <;> simp [d3b_append_4, d3b_append_5]
          rw [hx', hq']
        rw [hg_eq, d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1 hA2 (L + 1), hG1eq, hG2eq, h1, h2, sub_self]
      have hpd0 : ∀ (l' : List (Fin 6)), (∀ k ∈ l', k ∈ S6) →
          ∀ y : Fin 4 → ℂ, (∀ k : Fin 4, ‖y k‖ < rPt) →
            l'.foldr k5PD (g (false, false)) (Fin.append y q0) = 0 := by
        intro l'
        induction l' with
        | nil => intro _ y hy; exact hzero_x y hy
        | cons c t iht =>
          intro hct y hy
          have hcS : c ∈ S6 := hct c (by simp)
          have htS : ∀ k ∈ t, k ∈ S6 := fun k hk => hct k (by simp [hk])
          have ht_an : AnalyticOnNhd ℂ (t.foldr k5PD (g (false, false))) U6s := by
            clear iht htS hct; induction t with
            | nil => exact hgAn (false, false)
            | cons d t' ihd => exact (hId 6 S6 U6s hU6s_open).2.2.2.2.2.2.1 _ d ihd
          have hmem : Fin.append y q0 ∈ U6s := hU6s_mem.mpr ⟨fun k => by simpa [Fin.append_left] using hy k,
            by simpa [d3b_append_4] using hq0_0,
            by simpa [d3b_append_5] using hq0_1⟩
          have hl : HasDerivAt (fun z : ℂ => Fin.append y q0 + z • Pi.single c (1 : ℂ)) (Pi.single c 1) 0 := by
            have h1 := (hasDerivAt_const (0 : ℂ) (Fin.append y q0)).add ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single c 1))
            rw [zero_add, one_smul] at h1; exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
          have h0' : Fin.append y q0 + (0 : ℂ) • Pi.single c (1 : ℂ) = Fin.append y q0 := by simp
          have hd1 := d3b_hasDerivAt_line (v := Pi.single c (1 : ℂ)) (ht_an _ hmem)
          have hzero_line : (fun z : ℂ => t.foldr k5PD (g (false, false)) (Fin.append y q0 + z • Pi.single c (1 : ℂ))) =ᶠ[𝓝 (0 : ℂ)]
              (fun _ => (0 : ℂ)) := by
            filter_upwards [hl.continuousAt.preimage_mem_nhds (by rw [h0']; exact hU6s_open.mem_nhds hmem)] with z hz
            have heq : Fin.append y q0 + z • (Pi.single c (1 : ℂ) : Fin 6 → ℂ) =
                Fin.append (fun k : Fin 4 => (Fin.append y q0 + z • (Pi.single c (1 : ℂ) : Fin 6 → ℂ)) (Fin.castAdd 2 k)) q0 := by
              ext k; refine Fin.addCases (m := 4) (n := 2) (fun a => by simp [Fin.append_left])
                (fun b => by
                  have hne : Fin.natAdd 4 b ≠ c := fun h => by
                    rw [← h] at hcS; fin_cases b <;> simp [S6] at hcS
                  simp [Fin.append_right, Pi.single_eq_of_ne hne]) k
            rw [heq]
            exact iht htS _ (fun k => (hU6s_mem.mp hz).1 k)
          exact hd1.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hzero_line)
      exact hpd0 ls hls 0 (fun _ => by simpa using hrPt)
    have hH_glue : ∀ (j : K5Chart) (q : K5Dir), ‖q 0‖ < R' → ‖q 1‖ < R' →
        (j.2 = true → ‖q 0‖ = 1) → (j.1 = true → ‖q 1‖ = 1) →
        H (false, false) q =
          ((if false = j.1 then (1 : ℂ) else q 1) * (if false = j.2 then 1 else q 0)) *
            H j ![if false = j.2 then q 0 else (q 0)⁻¹, if false = j.1 then q 1 else (q 1)⁻¹] := by
      intro j q hq0 hq1 hn0 hn1
      let Uann : Set (Fin 6 → ℂ) :=
        {w ∈ U6s | (j.2 = true → (Rann)⁻¹ < ‖w 4‖) ∧ (j.1 = true → (Rann)⁻¹ < ‖w 5‖)}
      have hUann_open : IsOpen Uann := by
        have heq : Uann = U6s ∩
            ((if j.2 = true then {w : Fin 6 → ℂ | (Rann)⁻¹ < ‖w 4‖} else Set.univ) ∩
             (if j.1 = true then {w : Fin 6 → ℂ | (Rann)⁻¹ < ‖w 5‖} else Set.univ)) := by
          ext w; by_cases h1 : j.2 = true <;> by_cases h2 : j.1 = true <;> simp [Uann, h1, h2, and_assoc] <;> tauto
        rw [heq]
        exact hU6s_open.inter
          (IsOpen.inter (by split_ifs; exact isOpen_lt continuous_const (continuous_norm.comp (continuous_apply (4 : Fin 6))); exact isOpen_univ)
           (by split_ifs; exact isOpen_lt continuous_const (continuous_norm.comp (continuous_apply (5 : Fin 6))); exact isOpen_univ))
      have hUann_sub : Uann ⊆ U6s := fun _ hw => hw.1
      have hgl := hGlue j
      have hgl_van := (hCalc.1 6 S6 Uann hUann_open (Dnew + 1) _
        (d3b_ideal_analytic hCalc hId hUann_open hgl)).1 hgl
      let w : Fin 6 → ℂ := Fin.append 0 q
      have hw_Uann : w ∈ Uann := by
        refine ⟨hU6s_mem.mpr ⟨fun k => by simpa [w, Fin.append_left] using hrPt,
          by simpa [w, d3b_append_4] using hq0,
          by simpa [w, d3b_append_5] using hq1⟩,
          fun hj => by
            simp only [w, d3b_append_4, hn0 hj]
            exact inv_lt_one_of_one_lt₀ h1Rann,
          fun hj => by
            simp only [w, d3b_append_5, hn1 hj]
            exact inv_lt_one_of_one_lt₀ h1Rann⟩
      have hw0 : ∀ k ∈ S6, w k = 0 := fun k hk => by
        have hklt : (k : ℕ) < 4 := by fin_cases k <;> first | decide | simp [S6] at hk
        have hkeq : k = Fin.castAdd 2 ⟨k.val, hklt⟩ := Fin.ext rfl
        change Fin.append (0 : Fin 4 → ℂ) q k = 0
        rw [hkeq, Fin.append_left]; rfl
      have hv0 := hgl_van w hw_Uann hw0 ls hlen hls
      have hmul_an : AnalyticOnNhd ℂ (fun y : Fin 6 → ℂ =>
          (if false = j.1 then (1 : ℂ) else (y 5)⁻¹) * (if false = j.2 then 1 else (y 4)⁻¹)) Uann := by
        intro y hy
        refine d3b_an_mul ?_ ?_
        · cases hj1 : j.1
          · simp; exact analyticAt_const
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact d3b_an_inv (d3b_an_proj 5 y) (norm_ne_zero_iff.mp (ne_of_gt (lt_trans (inv_pos.mpr (lt_trans zero_lt_one h1Rann)) (hy.2.2 hj1))))
        · cases hj2 : j.2
          · simp; exact analyticAt_const
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact d3b_an_inv (d3b_an_proj 4 y) (norm_ne_zero_iff.mp (ne_of_gt (lt_trans (inv_pos.mpr (lt_trans zero_lt_one h1Rann)) (hy.2.1 hj2))))
      have hψ_map : ∀ y ∈ Uann, Fin.append (fun k : Fin 4 => y (Fin.castAdd 2 k))
          ![if false = j.2 then y 4 else (y 4)⁻¹, if false = j.1 then y 5 else (y 5)⁻¹] ∈ U6s := by
        intro y hy
        have hy6 := hU6s_mem.mp hy.1
        refine hU6s_mem.mpr ⟨fun k => by simpa [Fin.append_left] using hy6.1 k, ?_, ?_⟩
        · simp only [d3b_append_4, Matrix.cons_val_zero]
          cases hj2 : j.2
          · simp [hy6.2.1]
          · simp only [Bool.false_eq_true, ↓reduceIte, norm_inv]
            have hlo := hy.2.1 hj2
            exact lt_trans ((inv_lt_comm₀ (lt_trans (inv_pos.mpr (lt_trans zero_lt_one h1Rann)) hlo) (lt_trans zero_lt_one h1Rann)).mpr hlo) hRannR'
        · simp only [d3b_append_5, Matrix.cons_val_one, Matrix.cons_val_zero]
          cases hj1 : j.1
          · simp [hy6.2.2]
          · simp only [Bool.false_eq_true, ↓reduceIte, norm_inv]
            have hlo := hy.2.2 hj1
            exact lt_trans ((inv_lt_comm₀ (lt_trans (inv_pos.mpr (lt_trans zero_lt_one h1Rann)) hlo) (lt_trans zero_lt_one h1Rann)).mpr hlo) hRannR'
      have hψ_an : AnalyticOnNhd ℂ (fun y : Fin 6 → ℂ => Fin.append (fun k : Fin 4 => y (Fin.castAdd 2 k))
          ![if false = j.2 then y 4 else (y 4)⁻¹, if false = j.1 then y 5 else (y 5)⁻¹]) Uann := by
        intro y hy
        exact d3b_an_pi (u := y) fun k => Fin.addCases (m := 4) (n := 2)
          (fun a => by
            have h : (fun w : Fin 6 → ℂ => Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k))
                ![if false = j.2 then w 4 else (w 4)⁻¹, if false = j.1 then w 5 else (w 5)⁻¹] (Fin.castAdd 2 a)) =
                fun w => w (Fin.castAdd 2 a) := funext fun w => Fin.append_left _ _ a
            rw [h]; exact d3b_an_proj (Fin.castAdd 2 a) y)
          (fun b => by
            fin_cases b
            · have h : (fun w : Fin 6 → ℂ => Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k))
                  ![if false = j.2 then w 4 else (w 4)⁻¹, if false = j.1 then w 5 else (w 5)⁻¹] (Fin.natAdd 4 0)) =
                  fun w => if false = j.2 then w 4 else (w 4)⁻¹ := funext fun w => by rw [Fin.append_right]; rfl
              change AnalyticAt ℂ (fun w : Fin 6 → ℂ => Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k))
                  ![if false = j.2 then w 4 else (w 4)⁻¹, if false = j.1 then w 5 else (w 5)⁻¹] (Fin.natAdd 4 0)) y
              rw [h]
              cases hj2 : j.2
              · simp; exact d3b_an_proj 4 y
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact d3b_an_inv (d3b_an_proj 4 y) (norm_ne_zero_iff.mp (ne_of_gt (lt_trans (inv_pos.mpr (lt_trans zero_lt_one h1Rann)) (hy.2.1 hj2))))
            · have h : (fun w : Fin 6 → ℂ => Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k))
                  ![if false = j.2 then w 4 else (w 4)⁻¹, if false = j.1 then w 5 else (w 5)⁻¹] (Fin.natAdd 4 1)) =
                  fun w => if false = j.1 then w 5 else (w 5)⁻¹ := funext fun w => by rw [Fin.append_right]; rfl
              change AnalyticAt ℂ (fun w : Fin 6 → ℂ => Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k))
                  ![if false = j.2 then w 4 else (w 4)⁻¹, if false = j.1 then w 5 else (w 5)⁻¹] (Fin.natAdd 4 1)) y
              rw [h]
              cases hj1 : j.1
              · simp; exact d3b_an_proj 5 y
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact d3b_an_inv (d3b_an_proj 5 y) (norm_ne_zero_iff.mp (ne_of_gt (lt_trans (inv_pos.mpr (lt_trans zero_lt_one h1Rann)) (hy.2.2 hj1))))) k
      have hpd_sub : ∀ (l' : List (Fin 6)) (f1 f2 : (Fin 6 → ℂ) → ℂ),
          AnalyticOnNhd ℂ f1 Uann → AnalyticOnNhd ℂ f2 Uann →
          ∀ y ∈ Uann, l'.foldr k5PD (fun z => f1 z - f2 z) y = l'.foldr k5PD f1 y - l'.foldr k5PD f2 y := by
        intro l'
        induction l' with
        | nil => intro _ _ _ _ _ _; rfl
        | cons a t iht =>
          intro f1 f2 hf1 hf2 y hy
          have h1a : AnalyticOnNhd ℂ (t.foldr k5PD f1) Uann := by
            clear iht; induction t with | nil => exact hf1 | cons b t' ihb => exact (hId 6 S6 Uann hUann_open).2.2.2.2.2.2.1 _ b ihb
          have h2a : AnalyticOnNhd ℂ (t.foldr k5PD f2) Uann := by
            clear iht h1a; induction t with | nil => exact hf2 | cons b t' ihb => exact (hId 6 S6 Uann hUann_open).2.2.2.2.2.2.1 _ b ihb
          have heq : t.foldr k5PD (fun z => f1 z - f2 z) =ᶠ[𝓝 y] (fun z => t.foldr k5PD f1 z - t.foldr k5PD f2 z) :=
            Filter.Eventually.mono (hUann_open.mem_nhds hy) fun z hz => iht f1 f2 hf1 hf2 z hz
          change fderiv ℂ (t.foldr k5PD (fun z => f1 z - f2 z)) y (Pi.single a 1) = _
          rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) heq,
            ((h1a y hy).differentiableAt.hasFDerivAt.fun_sub (h2a y hy).differentiableAt.hasFDerivAt).fderiv]
          rfl
      rw [hpd_sub ls
          (fun y => ((if false = j.1 then (1 : ℂ) else (y 5)⁻¹) * (if false = j.2 then 1 else (y 4)⁻¹)) * g (false, false) y)
          (fun y => g j (Fin.append (fun k : Fin 4 => y (Fin.castAdd 2 k))
            ![if false = j.2 then y 4 else (y 4)⁻¹, if false = j.1 then y 5 else (y 5)⁻¹]))
          (fun y hy => d3b_an_mul (hmul_an y hy) (hgAn (false, false) y hy.1))
          (fun y hy => d3b_an_comp_of (hψ_an y hy) (hgAn j _ (hψ_map y hy))) w hw_Uann,
        hpd_mul ls hls Uann hUann_open (fun u v => (if false = j.1 then (1 : ℂ) else v⁻¹) * (if false = j.2 then 1 else u⁻¹))
          (g (false, false)) hmul_an ((hgAn (false, false)).mono hUann_sub) w hw_Uann,
        hpd_comp ls hls Uann hUann_open (fun u v => ![if false = j.2 then u else u⁻¹, if false = j.1 then v else v⁻¹])
          (g j) hψ_map hψ_an (hgAn j) w hw_Uann] at hv0
      have hw4 : w 4 = q 0 := by simp [w, d3b_append_4]
      have hw5 : w 5 = q 1 := by simp [w, d3b_append_5]
      have h0eq : (fun k : Fin 4 => w (Fin.castAdd 2 k)) = 0 := by ext k; simp [w, Fin.append_left]
      rw [hw4, hw5, h0eq] at hv0
      change ((if false = j.1 then (1 : ℂ) else (q 1)⁻¹) * (if false = j.2 then 1 else (q 0)⁻¹)) * H (false, false) q -
          H j ![if false = j.2 then q 0 else (q 0)⁻¹, if false = j.1 then q 1 else (q 1)⁻¹] = 0 at hv0
      have hq0ne : j.2 = true → q 0 ≠ 0 := fun hj => norm_ne_zero_iff.mp (by rw [hn0 hj]; norm_num)
      have hq1ne : j.1 = true → q 1 ≠ 0 := fun hj => norm_ne_zero_iff.mp (by rw [hn1 hj]; norm_num)
      have hprod : ((if false = j.1 then (1 : ℂ) else q 1) * (if false = j.2 then 1 else q 0)) *
          ((if false = j.1 then (1 : ℂ) else (q 1)⁻¹) * (if false = j.2 then 1 else (q 0)⁻¹)) = 1 := by
        rcases j with ⟨j1, j2⟩; cases j1 <;> cases j2 <;>
          simp only [↓reduceIte, Bool.false_eq_true, mul_one, one_mul]
        · have := hq0ne rfl; field_simp [this]
        · have := hq1ne rfl; field_simp [this]
        · have h0 := hq0ne rfl; have h1 := hq1ne rfl; field_simp [h0, h1]
      have hstep := congrArg (fun u => ((if false = j.1 then (1 : ℂ) else q 1) * (if false = j.2 then 1 else q 0)) * u) hv0
      simp only [mul_sub, ← mul_assoc, hprod, one_mul, mul_zero] at hstep
      exact sub_eq_zero.mp hstep
    exact d3b_O11_four_corner_zero hCirc h1R' H hH_an hCorner
      (fun q h0 h1 => by simpa using hH_glue (false, true) q (by simp [h0, h1R']) h1 (fun _ => h0) (fun h => by simp at h))
      (fun q h0 h1 => by simpa using hH_glue (true, false) q h0 (by simp [h1, h1R']) (fun h => by simp at h) (fun _ => h1))
      (fun q h0 h1 => by simpa [mul_comm] using hH_glue (true, true) q (by simp [h0, h1R']) (by simp [h1, h1R']) (fun _ => h0) (fun _ => h1))
  intro i
  rw [hCalc.1 6 S6 U6s hU6s_open (Dnew + 1) (g i) (hgAn i)]
  intro w hw hw0 ls hlen hls
  have hweq : w = Fin.append 0 ![w 4, w 5] := by
    ext k
    refine Fin.addCases (m := 4) (n := 2) (fun a => ?_) (fun b => ?_) k
    · simp only [Fin.append_left, Pi.zero_apply]
      exact hw0 (Fin.castAdd 2 a) (by fin_cases a <;> decide)
    · fin_cases b <;> rfl
  rw [hweq]
  exact hall_van ls hlen hls i ![w 4, w 5] (hU6s_mem.mp hw).2.1 (hU6s_mem.mp hw).2.2

private theorem d3b_clause1_contact_to_graph
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hSD : T_6_jet_coeff_spatial_deriv)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    (hCirc : T_6_jet_amp_coeff_circle)
    (M d : ℕ) :
    ∃ D : ℕ,
      ∀ (C₁ C₂ : GenerationStage M) (R₁ R₂ : SourceStageReadout) (δ R : ℝ),
        0 < δ → 1 < R →
        IsFiniteContactStage C₁ → IsFiniteContactStage C₂ →
        IsSourceStageReadout C₁ R₁ → IsSourceStageReadout C₂ R₂ →
        IsAnalyticSourceReadout C₁ R₁ → IsAnalyticSourceReadout C₂ R₂ →
        (∀ i j, supplementTubeOverlap δ R i j ⊆ C₁.overlap i j ∩ C₂.overlap i j) →
        (∀ i j, ∀ z ∈ supplementTubeOverlap δ R i j,
          (fun q => residue M (C₁.point i j z q)) = k5Transition i j z ∧
          (fun q => residue M (C₂.point i j z q)) = k5Transition i j z) →
        (∀ x ∈ ball (0 : MPt) R₁.pointRadius,
          (∀ i (q : K5Dir), ‖q‖ < R₁.directionRadius →
            residue M (C₁.graph i x q) = ft2FlatScalar i x q) ∧
          ∀ a₁ b₁ : Bool,
            C₁.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
              algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) →
        (∀ x ∈ ball (0 : MPt) R₂.pointRadius,
          (∀ i (q : K5Dir), ‖q‖ < R₂.directionRadius →
            residue M (C₂.graph i x q) = ft2FlatScalar i x q) ∧
          ∀ a₁ b₁ : Bool,
            C₂.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
              algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) →
        (∀ i j, ∀ q : Fin 5,
          ContactNormalJetEq M D (supplementTubeOverlap δ R i j)
            (fun z => C₁.point i j z q) (fun z => C₂.point i j z q)) →
        ∃ (rε rPt R' : ℝ), 0 < rε ∧ 0 < rPt ∧ 1 < R' ∧
          rPt ≤ min R₁.pointRadius R₂.pointRadius ∧
          R' ≤ min R₁.directionRadius R₂.directionRadius ∧
          (∀ i, AnalyticOnNhd ℂ
            (fun u : ℂ × (Fin 6 → ℂ) =>
              R₁.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))
                ![u.2 4, u.2 5])
            (ball 0 rε ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧
              ‖w 4‖ < R' ∧ ‖w 5‖ < R'}) ∧
          AnalyticOnNhd ℂ
            (fun u : ℂ × (Fin 6 → ℂ) =>
              R₂.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))
                ![u.2 4, u.2 5])
            (ball 0 rε ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧
              ‖w 4‖ < R' ∧ ‖w 5‖ < R'}) ∧
          ∀ l ≤ M,
            (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
              R₁.lift.graph ε i (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5] -
              R₂.lift.graph ε i (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5]) l) ∈
            k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6))
              {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧
                ‖w 4‖ < R' ∧ ‖w 5‖ < R'} (d + 1)) ∧
          (∀ i, ∀ q : K5Dir, ‖q‖ < R' →
            SpatialJetEqAtMarkV2 M d (fun x => C₁.graph i x q) (fun x => C₂.graph i x q)) := by
  let _ := hSD
  refine ⟨d + M * (M + 1), ?_⟩
  intro C₁ C₂ R₁ R₂ δ R hδ hR _ _ hSR₁ hSR₂ hAn₁ hAn₂ hOvSub hPtRes hGr₁ hGr₂ hPtJet
  -- Pick direction radii `1 < R' < R1' < min R (min R₁.directionRadius R₂.directionRadius)`
  let Rmax : ℝ := min R (min R₁.directionRadius R₂.directionRadius)
  have hRmax : 1 < Rmax := lt_min hR (lt_min hSR₁.2.1 hSR₂.2.1)
  let R1' : ℝ := (1 + Rmax) / 2
  have h1R1 : 1 < R1' := by simp only [R1']; linarith
  have hR1max : R1' < Rmax := by simp only [R1']; linarith
  let R' : ℝ := (1 + R1') / 2
  have h1R' : 1 < R' := by simp only [R']; linarith
  have hR'R1 : R' < R1' := by simp only [R']; linarith
  have hR'_le : R' ≤ min R₁.directionRadius R₂.directionRadius :=
    le_trans (le_of_lt (lt_trans hR'R1 hR1max)) (min_le_right _ _)
  -- Pick a small spatial radius `rPt0` such that `k5Jet1 (ft2FlatScalar i x) q ∈ supplementTubeOverlap (δ/2) R1' i j`
  -- whenever `‖x‖ ≤ rPt0` and `q` is on the unit circle / overlap annulus for `(false, false) → j`.
  let rPtMax : ℝ := min R₁.pointRadius R₂.pointRadius
  have hrPtMax : 0 < rPtMax := lt_min hSR₁.1 hSR₂.1
  let rPt0 : ℝ := min (rPtMax / 2) (δ / (32 * Rmax ^ 2))
  have hrPt0 : 0 < rPt0 := lt_min (half_pos hrPtMax) (div_pos hδ (by positivity))
  have hrPt0_le : rPt0 < rPtMax := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrPtMax)
  -- Helper: flat `ε = 0` values of `R_k.lift.graph` and `R_k.lift.raw` transitions
  have hG0₁ : ∀ i, ∀ x ∈ ball (0 : MPt) R₁.pointRadius, ∀ q : K5Dir, ‖q‖ < R₁.directionRadius →
      R₁.lift.graph 0 i x q = ft2FlatScalar i x q := by
    intro i x hx q hq
    have h1 := congrArg (fun a => residue M a) (hSR₁.2.2.1.1 i x hx q hq)
    rw [(hGr₁ x hx).1 i q hq, d3b_residue_jetTrunc] at h1
    exact h1.symm
  have hG0₂ : ∀ i, ∀ x ∈ ball (0 : MPt) R₂.pointRadius, ∀ q : K5Dir, ‖q‖ < R₂.directionRadius →
      R₂.lift.graph 0 i x q = ft2FlatScalar i x q := by
    intro i x hx q hq
    have h1 := congrArg (fun a => residue M a) (hSR₂.2.2.1.1 i x hx q hq)
    rw [(hGr₂ x hx).1 i q hq, d3b_residue_jetTrunc] at h1
    exact h1.symm
  let φ₁ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt :=
    fun ε => match R₁.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ
  let φ₂ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt :=
    fun ε => match R₂.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ
  have hφ0 : ∀ i j, ∀ z ∈ supplementTubeOverlap δ R i j,
      φ₁ 0 i j z = k5Transition i j z ∧ φ₂ 0 i j z = k5Transition i j z := by
    intro i j z hz
    have hOv := hOvSub i j hz
    constructor
    · ext q
      have h1 := congrArg (fun a => residue M a) ((hSR₁.2.2.2.2 i j z hOv.1 q).2)
      have h2 := congrFun (hPtRes i j z hz).1 q
      rw [h2, d3b_residue_jetTrunc] at h1
      exact h1.symm
    · ext q
      have h1 := congrArg (fun a => residue M a) ((hSR₂.2.2.2.2 i j z hOv.2 q).2)
      have h2 := congrFun (hPtRes i j z hz).2 q
      rw [h2, d3b_residue_jetTrunc] at h1
      exact h1.symm
  -- Compact domain for uniform `rε`: `K6 := closedBall 0 rPt0 ×ˢ closedBall 0 R1'` in `Fin 6 → ℂ`
  let K6 : Set (Fin 6 → ℂ) :=
    {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ ≤ rPt0) ∧ ‖w 4‖ ≤ R1' ∧ ‖w 5‖ ≤ R1'}
  have hK6_comp : IsCompact K6 := by
    have heq : K6 = Set.pi Set.univ (fun k : Fin 6 =>
        if (k : ℕ) < 4 then closedBall (0 : ℂ) rPt0 else closedBall (0 : ℂ) R1') := by
      ext w; simp only [K6, Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro ⟨h4, h4', h5'⟩ k
        refine Fin.addCases (m := 4) (n := 2) (fun a => ?_) (fun b => ?_) k
        · have ha : ((Fin.castAdd 2 a : Fin 6) : ℕ) < 4 := by simp [a.isLt]
          simp only [ha, ↓reduceIte, Metric.mem_closedBall, dist_zero_right]; exact h4 a
        · fin_cases b
          · simp [Metric.mem_closedBall, dist_zero_right]; exact h4'
          · simp [Metric.mem_closedBall, dist_zero_right]; exact h5'
      · intro h
        refine ⟨fun a => ?_, ?_, ?_⟩
        · have := h (Fin.castAdd 2 a)
          have ha : ((Fin.castAdd 2 a : Fin 6) : ℕ) < 4 := by simp [a.isLt]
          simpa only [ha, ↓reduceIte, Metric.mem_closedBall, dist_zero_right] using this
        · simpa using h 4
        · simpa using h 5
    rw [heq]
    exact isCompact_univ_pi fun k => by split_ifs <;> exact isCompact_closedBall _ _
  let G₁ : K5Chart → ℂ × (Fin 6 → ℂ) → ℂ := fun i u =>
    R₁.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]
  let G₂ : K5Chart → ℂ × (Fin 6 → ℂ) → ℂ := fun i u =>
    R₂.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]
  have hG_an_K6 : ∀ i, ∀ w ∈ K6, AnalyticAt ℂ (G₁ i) (0, w) ∧ AnalyticAt ℂ (G₂ i) (0, w) := by
    intro i w hw
    let x : MPt := fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))
    let q : K5Dir := ![w 4, w 5]
    have hx_norm : ‖x‖ < rPtMax := by
      refine lt_of_le_of_lt ?_ hrPt0_le
      rw [pi_norm_le_iff_of_nonneg (le_of_lt hrPt0)]
      intro idx; exact hw.1 (finProdFinEquiv idx)
    have hq_norm : ‖q‖ < Rmax := by
      refine lt_of_le_of_lt ?_ hR1max
      rw [pi_norm_le_iff_of_nonneg (by linarith)]
      intro k; fin_cases k <;> [exact hw.2.1; exact hw.2.2]
    have hmap : AnalyticAt ℂ
        (fun u : ℂ × (Fin 6 → ℂ) =>
          (u.1, (fun idx : Index => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))), ![u.2 4, u.2 5]))
        (0, w) :=
      analyticAt_fst.prod
        ((d3b_an_pi (u := ((0 : ℂ), w)) fun idx : Index => d3b_an_comp_of (analyticAt_snd (p := ((0 : ℂ), w))) (d3b_an_proj _ w)).prod
          (d3b_an_pi (u := ((0 : ℂ), w)) fun k : Fin 2 => by
            fin_cases k
            · change AnalyticAt ℂ (fun u : ℂ × (Fin 6 → ℂ) => u.2 4) (0, w)
              exact d3b_an_comp_of (analyticAt_snd (p := ((0 : ℂ), w))) (d3b_an_proj 4 w)
            · change AnalyticAt ℂ (fun u : ℂ × (Fin 6 → ℂ) => u.2 5) (0, w)
              exact d3b_an_comp_of (analyticAt_snd (p := ((0 : ℂ), w))) (d3b_an_proj 5 w)))
    constructor
    · exact d3b_an_comp_of hmap (hAn₁.1 i x (by simpa [Metric.mem_ball] using lt_of_lt_of_le hx_norm (min_le_left _ _))
        q (lt_of_lt_of_le hq_norm (le_trans (min_le_right _ _) (min_le_left _ _))))
    · exact d3b_an_comp_of hmap (hAn₂.1 i x (by simpa [Metric.mem_ball] using lt_of_lt_of_le hx_norm (min_le_right _ _))
        q (lt_of_lt_of_le hq_norm (le_trans (min_le_right _ _) (min_le_right _ _))))
  -- Get a uniform `rε_g > 0` for `G₁ i, G₂ i` on `ball 0 rε_g ×ˢ W_g` with `K6 ⊆ W_g`
  have hreg_G : ∃ rε_g > (0 : ℝ), ∀ i,
      AnalyticOnNhd ℂ (G₁ i) (ball 0 rε_g ×ˢ {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt0) ∧
        ‖w 4‖ < R1' ∧ ‖w 5‖ < R1'}) ∧
      AnalyticOnNhd ℂ (G₂ i) (ball 0 rε_g ×ˢ {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt0) ∧
        ‖w 4‖ < R1' ∧ ‖w 5‖ < R1'}) := by
    have hpair : ∀ i, ∃ ri > (0 : ℝ), ∃ Wi : Set (Fin 6 → ℂ), IsOpen Wi ∧ K6 ⊆ Wi ∧
        AnalyticOnNhd ℂ (fun u => (G₁ i u, G₂ i u)) (ball 0 ri ×ˢ Wi) := fun i =>
      d3b_compact_eps_radius hK6_comp fun w hw => (hG_an_K6 i w hw).1.prod (hG_an_K6 i w hw).2
    choose ri hri Wi _ hKWi hAnWi using hpair
    let rε_g : ℝ := Finset.univ.inf' Finset.univ_nonempty ri
    have hrε_g : 0 < rε_g := (Finset.lt_inf'_iff _).mpr fun i _ => hri i
    refine ⟨rε_g, hrε_g, fun i => ?_⟩
    have hsub : ball (0 : ℂ) rε_g ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt0) ∧
        ‖w 4‖ < R1' ∧ ‖w 5‖ < R1'} ⊆ ball (0 : ℂ) (ri i) ×ˢ Wi i := by
      intro u hu
      refine ⟨Metric.ball_subset_ball (Finset.inf'_le ri (Finset.mem_univ i)) hu.1, hKWi i ?_⟩
      exact ⟨fun k => le_of_lt (hu.2.1 k), le_of_lt hu.2.2.1, le_of_lt hu.2.2.2⟩
    have hAnP : AnalyticOnNhd ℂ (fun u => (G₁ i u, G₂ i u)) (ball (0 : ℂ) rε_g ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt0) ∧ ‖w 4‖ < R1' ∧ ‖w 5‖ < R1'}) := fun u hu => hAnWi i u (hsub hu)
    exact ⟨fun u hu => d3b_an_comp_of (hAnP u hu) analyticAt_fst,
      fun u hu => d3b_an_comp_of (hAnP u hu) analyticAt_snd⟩
  obtain ⟨rε_g, hrε_g, hGAn⟩ := hreg_G
  -- Define `U6` on `(rPt0, R')`
  let U6 : Set (Fin 6 → ℂ) :=
    {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt0) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}
  have hU6_open : IsOpen U6 := by
    have h1 : IsOpen {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt0} := by
      rw [show {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt0} =
          ⋂ k : Fin 4, {w : Fin 6 → ℂ | ‖w (Fin.castAdd 2 k)‖ < rPt0} by ext; simp]
      exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
    exact h1.inter ((isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply 5)) continuous_const))
  have hU6_sub : U6 ⊆ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt0) ∧
      ‖w 4‖ < R1' ∧ ‖w 5‖ < R1'} :=
    fun w hw => ⟨hw.1, lt_trans hw.2.1 hR'R1, lt_trans hw.2.2 hR'R1⟩
  have hGAn_U6 : ∀ i, AnalyticOnNhd ℂ (G₁ i) (ball 0 rε_g ×ˢ U6) ∧
      AnalyticOnNhd ℂ (G₂ i) (ball 0 rε_g ×ˢ U6) :=
    fun i => ⟨(hGAn i).1.mono (prod_mono Subset.rfl hU6_sub),
      (hGAn i).2.mono (prod_mono Subset.rfl hU6_sub)⟩
  -- For any `j : K5Chart` (`j ≠ (false, false)`), define an open neighborhood `A_j ⊆ U6` around the
  -- unit-circle overlap `{w ∈ U6 | (j.2 = true → (R')⁻¹ < ‖w 4‖) ∧ (j.1 = true → (R')⁻¹ < ‖w 5‖)}`
  -- and shrink spatial radius `rPt ≤ rPt0` so that on `A_j`, `k5Jet1 (ft2FlatScalar (0,0) x) q ∈ supplementTubeOverlap δ R (0,0) j`.
  let Rann : ℝ := (1 + R') / 2
  have h1Rann : 1 < Rann := by simp only [Rann]; linarith
  have hRannR' : Rann < R' := by simp only [Rann]; linarith
  -- Choose a single small `rPt ≤ rPt0` so `k5Jet1 (ft2FlatScalar (false, false) x) q ∈ supplementTubeOverlap (δ/2) R1' (false, false) j`
  -- on every compact overlap annulus `K_j := {w | ∀ k < 4, ‖w k‖ ≤ rPt, ‖w 4‖ ≤ R', ‖w 5‖ ≤ R', (j.2 → R'⁻¹ ≤ ‖w 4‖), (j.1 → R'⁻¹ ≤ ‖w 5‖)}`.
  obtain ⟨rPt, hrPt, hrPt_le0, hJetInTube⟩ := d3b_flat_jet1_in_overlap hδ h1R' hR'R1 hrPt0
  -- Now work on `U6_small := {w | (∀ k : Fin 4, ‖w k‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}`
  let U6s : Set (Fin 6 → ℂ) :=
    {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}
  have hU6s_open : IsOpen U6s := by
    have h1 : IsOpen {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt} := by
      rw [show {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt} =
          ⋂ k : Fin 4, {w : Fin 6 → ℂ | ‖w (Fin.castAdd 2 k)‖ < rPt} by ext; simp]
      exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
    exact h1.inter ((isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply 5)) continuous_const))
  have hU6s_sub : U6s ⊆ U6 := fun w hw => ⟨fun k => lt_of_lt_of_le (hw.1 k) hrPt_le0, hw.2.1, hw.2.2⟩
  -- Compact overlap tube for `(false, false) → j`: `V_j := supplementTubeOverlap (δ / 2) R1' (false, false) j`
  -- has `closure V_j ⊆ supplementTubeOverlap δ R (false, false) j`, so `φ₁, φ₂` are analytic on `ball 0 rε ×ˢ V_j`!
  have hreg_all : ∃ rε > (0 : ℝ), rε ≤ rε_g ∧
      ∀ j : K5Chart,
        let Vj : Set P9Pt := supplementTubeOverlap (δ / 2) R1' (false, false) j
        (∀ m : Fin 5,
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => φ₁ u.1 (false, false) j u.2 m) (ball 0 rε ×ˢ Vj) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => φ₂ u.1 (false, false) j u.2 m) (ball 0 rε ×ˢ Vj)) ∧
        ∀ w ∈ U6s, (j.2 = true → (Rann)⁻¹ < ‖w 4‖) → (j.1 = true → (Rann)⁻¹ < ‖w 5‖) →
          ∀ ε ∈ ball (0 : ℂ) rε,
            let x : MPt := fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))
            let q : K5Dir := ![w 4, w 5]
            k5Jet1 (R₁.lift.graph ε (false, false) x) q ∈ Vj ∧
            k5Jet1 (R₂.lift.graph ε (false, false) x) q ∈ Vj ∧
            ‖k5DirProj (φ₁ ε (false, false) j) (R₁.lift.graph ε (false, false) x) q 0‖ < R1' ∧
            ‖k5DirProj (φ₁ ε (false, false) j) (R₁.lift.graph ε (false, false) x) q 1‖ < R1' ∧
            ‖k5DirProj (φ₂ ε (false, false) j) (R₂.lift.graph ε (false, false) x) q 0‖ < R1' ∧
            ‖k5DirProj (φ₂ ε (false, false) j) (R₂.lift.graph ε (false, false) x) q 1‖ < R1' := by
    -- Compact closure of `supplementTubeOverlap (δ / 2) R1' (false, false) j` inside `supplementTubeOverlap δ R (false, false) j`
    have hφ_comp : ∀ j : K5Chart, ∃ rj > (0 : ℝ),
        ∀ m : Fin 5,
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => φ₁ u.1 (false, false) j u.2 m)
            (ball 0 rj ×ˢ supplementTubeOverlap (δ / 2) R1' (false, false) j) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => φ₂ u.1 (false, false) j u.2 m)
            (ball 0 rj ×ˢ supplementTubeOverlap (δ / 2) R1' (false, false) j) := by
      intro j
      let Kj : Set P9Pt := {z | ‖z 0‖ ≤ δ / 2 ∧ ‖z 1‖ ≤ δ / 2 ∧ ‖z 3‖ ≤ δ / 2 ∧
        ‖z 2‖ ≤ R1' ∧ ‖z 4‖ ≤ R1' ∧
        (j.2 = true → R1'⁻¹ ≤ ‖z 2‖) ∧ (j.1 = true → R1'⁻¹ ≤ ‖z 4‖) ∧
        ‖k5Transition (false, false) j z 0‖ ≤ δ / 2 ∧
        ‖k5Transition (false, false) j z 1‖ ≤ δ / 2 ∧
        ‖k5Transition (false, false) j z 3‖ ≤ δ / 2}
      have hKj_sub : Kj ⊆ supplementTubeOverlap δ R (false, false) j := by
        intro z hz
        have hR1R : R1' < R := lt_of_lt_of_le hR1max (min_le_left _ _)
        have hR1pos : 0 < R1' := lt_trans zero_lt_one h1R1
        have hz2ne : j.2 = true → z 2 ≠ 0 := fun hj =>
          norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hR1pos) (hz.2.2.2.2.2.1 hj)))
        have hz4ne : j.1 = true → z 4 ≠ 0 := fun hj =>
          norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hR1pos) (hz.2.2.2.2.2.2.1 hj)))
        refine ⟨⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1],
            lt_of_le_of_lt hz.2.2.2.1 hR1R, lt_of_le_of_lt hz.2.2.2.2.1 hR1R⟩,
          ⟨fun h => hz4ne (by cases h1 : j.1 <;> simp [h1] at h ⊢),
           fun h => hz2ne (by cases h2 : j.2 <;> simp [h2] at h ⊢)⟩,
          ⟨by linarith [hz.2.2.2.2.2.2.2.1], by linarith [hz.2.2.2.2.2.2.2.2.1],
           by linarith [hz.2.2.2.2.2.2.2.2.2], ?_, ?_⟩⟩
        · rcases j with ⟨j1, j2⟩
          cases j1 <;> cases j2
          · simp only [k5Transition, ↓reduceIte]; exact lt_of_le_of_lt hz.2.2.2.1 hR1R
          · simp only [k5Transition, k5FlipKappa, ↓reduceIte, Bool.false_eq_true,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, norm_inv]
            exact lt_of_le_of_lt ((inv_le_comm₀ (norm_pos_iff.mpr (hz2ne rfl)) hR1pos).mpr
              (hz.2.2.2.2.2.1 rfl)) hR1R
          · simp only [k5Transition, k5FlipPi, ↓reduceIte, Bool.false_eq_true,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            exact lt_of_le_of_lt hz.2.2.2.1 hR1R
          · simp only [k5Transition, k5FlipPi, k5FlipKappa, ↓reduceIte, Bool.false_eq_true,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, norm_inv]
            exact lt_of_le_of_lt ((inv_le_comm₀ (norm_pos_iff.mpr (hz2ne rfl)) hR1pos).mpr
              (hz.2.2.2.2.2.1 rfl)) hR1R
        · rcases j with ⟨j1, j2⟩
          cases j1 <;> cases j2
          · simp only [k5Transition, ↓reduceIte]; exact lt_of_le_of_lt hz.2.2.2.2.1 hR1R
          · simp only [k5Transition, k5FlipKappa, ↓reduceIte, Bool.false_eq_true,
              Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
            exact lt_of_le_of_lt hz.2.2.2.2.1 hR1R
          · simp only [k5Transition, k5FlipPi, ↓reduceIte, Bool.false_eq_true,
              Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, norm_inv]
            exact lt_of_le_of_lt ((inv_le_comm₀ (norm_pos_iff.mpr (hz4ne rfl)) hR1pos).mpr
              (hz.2.2.2.2.2.2.1 rfl)) hR1R
          · simp only [k5Transition, k5FlipPi, k5FlipKappa, ↓reduceIte, Bool.false_eq_true,
              Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, norm_inv]
            exact lt_of_le_of_lt ((inv_le_comm₀ (norm_pos_iff.mpr (hz4ne rfl)) hR1pos).mpr
              (hz.2.2.2.2.2.2.1 rfl)) hR1R
      have hV_sub_Kj : supplementTubeOverlap (δ / 2) R1' (false, false) j ⊆ Kj := by
        intro z hz
        have hR1pos : 0 < R1' := lt_trans zero_lt_one h1R1
        refine ⟨le_of_lt hz.1.1, le_of_lt hz.1.2.1, le_of_lt hz.1.2.2.1,
          le_of_lt hz.1.2.2.2.1, le_of_lt hz.1.2.2.2.2, ?_, ?_,
          le_of_lt hz.2.2.1, le_of_lt hz.2.2.2.1, le_of_lt hz.2.2.2.2.1⟩
        · intro hj2
          have hne : z 2 ≠ 0 := hz.2.1.2 (by simp [hj2])
          have htr := hz.2.2.2.2.2.1
          rcases j with ⟨j1, j2⟩; subst hj2
          cases j1 <;> simp only [k5Transition, k5FlipKappa, k5FlipPi, ↓reduceIte, Bool.false_eq_true,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, norm_inv] at htr
          all_goals exact le_of_lt ((inv_lt_comm₀ hR1pos (norm_pos_iff.mpr hne)).mpr htr)
        · intro hj1
          have hne : z 4 ≠ 0 := hz.2.1.1 (by simp [hj1])
          have htr := hz.2.2.2.2.2.2
          rcases j with ⟨j1, j2⟩; subst hj1
          cases j2 <;> simp only [k5Transition, k5FlipKappa, k5FlipPi, ↓reduceIte, Bool.false_eq_true,
            Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, norm_inv] at htr
          all_goals exact le_of_lt ((inv_lt_comm₀ hR1pos (norm_pos_iff.mpr hne)).mpr htr)
      have hKj_comp : IsCompact Kj := by
        let B : Set P9Pt := {z | ‖z 0‖ ≤ δ / 2 ∧ ‖z 1‖ ≤ δ / 2 ∧ ‖z 3‖ ≤ δ / 2 ∧
          ‖z 2‖ ≤ R1' ∧ ‖z 4‖ ≤ R1' ∧ (j.2 = true → R1'⁻¹ ≤ ‖z 2‖) ∧ (j.1 = true → R1'⁻¹ ≤ ‖z 4‖)}
        have hBcomp : IsCompact B := by
          have hBsub : B ⊆ closedBall (0 : P9Pt) (max (δ / 2) R1') := fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
            intro k; fin_cases k
            · exact le_trans hz.1 (le_max_left _ _)
            · exact le_trans hz.2.1 (le_max_left _ _)
            · exact le_trans hz.2.2.2.1 (le_max_right _ _)
            · exact le_trans hz.2.2.1 (le_max_left _ _)
            · exact le_trans hz.2.2.2.2.1 (le_max_right _ _)
          have hBclosed : IsClosed B := by
            have heq : B =
                {z : P9Pt | ‖z 0‖ ≤ δ / 2} ∩ ({z : P9Pt | ‖z 1‖ ≤ δ / 2} ∩
                  ({z : P9Pt | ‖z 3‖ ≤ δ / 2} ∩ ({z : P9Pt | ‖z 2‖ ≤ R1'} ∩
                    ({z : P9Pt | ‖z 4‖ ≤ R1'} ∩
                      ((if j.2 = true then {z : P9Pt | (R1')⁻¹ ≤ ‖z 2‖} else Set.univ) ∩
                       (if j.1 = true then {z : P9Pt | (R1')⁻¹ ≤ ‖z 4‖} else Set.univ)))))) := by
              ext z; by_cases h1 : j.2 = true <;> by_cases h2 : j.1 = true <;> simp [B, h1, h2]
            rw [heq]
            exact (isClosed_le (continuous_norm.comp (continuous_apply (0 : Fin 5))) continuous_const).inter
              ((isClosed_le (continuous_norm.comp (continuous_apply (1 : Fin 5))) continuous_const).inter
                ((isClosed_le (continuous_norm.comp (continuous_apply (3 : Fin 5))) continuous_const).inter
                  ((isClosed_le (continuous_norm.comp (continuous_apply (2 : Fin 5))) continuous_const).inter
                    ((isClosed_le (continuous_norm.comp (continuous_apply (4 : Fin 5))) continuous_const).inter
                      (IsClosed.inter (by split_ifs; exact isClosed_le continuous_const (continuous_norm.comp (continuous_apply (2 : Fin 5))); exact isClosed_univ)
                       (by split_ifs; exact isClosed_le continuous_const (continuous_norm.comp (continuous_apply (4 : Fin 5))); exact isClosed_univ))))))
          exact (isCompact_closedBall _ _).of_isClosed_subset hBclosed hBsub
        have hcont_tr : ContinuousOn (k5Transition (false, false) j) B :=
          (d3b_continuousOn_k5Transition (false, false) j).mono fun z hz => by
            have hR1pos : 0 < R1' := lt_trans zero_lt_one h1R1
            exact ⟨fun h => norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hR1pos)
                (hz.2.2.2.2.2.2 (by cases h1 : j.1 <;> simp [h1] at h ⊢)))),
              fun h => norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hR1pos)
                (hz.2.2.2.2.2.1 (by cases h2 : j.2 <;> simp [h2] at h ⊢))))⟩
        have hKj_eq : Kj = B ∩ (k5Transition (false, false) j) ⁻¹'
            {y : P9Pt | ‖y 0‖ ≤ δ / 2 ∧ ‖y 1‖ ≤ δ / 2 ∧ ‖y 3‖ ≤ δ / 2} := by
          ext z; simp only [Kj, B, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]; tauto
        rw [hKj_eq]
        have hTclosed : IsClosed {y : P9Pt | ‖y 0‖ ≤ δ / 2 ∧ ‖y 1‖ ≤ δ / 2 ∧ ‖y 3‖ ≤ δ / 2} :=
          (isClosed_le (continuous_norm.comp (continuous_apply (0 : Fin 5))) continuous_const).inter
            ((isClosed_le (continuous_norm.comp (continuous_apply (1 : Fin 5))) continuous_const).inter
              (isClosed_le (continuous_norm.comp (continuous_apply (3 : Fin 5))) continuous_const))
        exact hBcomp.of_isClosed_subset
          ((hcont_tr.preimage_isClosed_of_isClosed hBcomp.isClosed hTclosed))
          Set.inter_subset_left
      obtain ⟨rj, hrj, Wj, _, hKjWj, hAnWj⟩ := d3b_compact_eps_radius hKj_comp
        (f := fun u : ℂ × P9Pt => (fun m : Fin 5 => φ₁ u.1 (false, false) j u.2 m,
          fun m : Fin 5 => φ₂ u.1 (false, false) j u.2 m))
        fun z hz =>
          (d3b_an_pi fun m => (hSR₁.2.2.2.2 (false, false) j z (hOvSub _ _ (hKj_sub hz)).1 m).1).prod
          (d3b_an_pi fun m => (hSR₂.2.2.2.2 (false, false) j z (hOvSub _ _ (hKj_sub hz)).2 m).1)
      refine ⟨rj, hrj, fun m => ⟨fun u hu => ?_, fun u hu => ?_⟩⟩
      · exact d3b_an_comp_of (d3b_an_comp_of (hAnWj u ⟨hu.1, hKjWj (hV_sub_Kj hu.2)⟩) analyticAt_fst) (d3b_an_proj m _)
      · exact d3b_an_comp_of (d3b_an_comp_of (hAnWj u ⟨hu.1, hKjWj (hV_sub_Kj hu.2)⟩) analyticAt_snd) (d3b_an_proj m _)
    choose rφ hrφ hφAn using hφ_comp
    -- Now for each `j`, use continuity on the compact annulus `K_ann j` to get `rε_j ≤ min rε_g (rφ j)`
    -- so that `k5Jet1` stays in `Vj` and `k5DirProj` stays in `ball 0 R1'`.
    have hstay : ∀ j : K5Chart, ∃ rj > (0 : ℝ), rj ≤ min rε_g (rφ j) ∧
        ∀ w ∈ U6s, (j.2 = true → (Rann)⁻¹ < ‖w 4‖) → (j.1 = true → (Rann)⁻¹ < ‖w 5‖) →
          ∀ ε ∈ ball (0 : ℂ) rj,
            let x : MPt := fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))
            let q : K5Dir := ![w 4, w 5]
            k5Jet1 (R₁.lift.graph ε (false, false) x) q ∈ supplementTubeOverlap (δ / 2) R1' (false, false) j ∧
            k5Jet1 (R₂.lift.graph ε (false, false) x) q ∈ supplementTubeOverlap (δ / 2) R1' (false, false) j ∧
            ‖k5DirProj (φ₁ ε (false, false) j) (R₁.lift.graph ε (false, false) x) q 0‖ < R1' ∧
            ‖k5DirProj (φ₁ ε (false, false) j) (R₁.lift.graph ε (false, false) x) q 1‖ < R1' ∧
            ‖k5DirProj (φ₂ ε (false, false) j) (R₂.lift.graph ε (false, false) x) q 0‖ < R1' ∧
            ‖k5DirProj (φ₂ ε (false, false) j) (R₂.lift.graph ε (false, false) x) q 1‖ < R1' := by
      intro j
      let rbase := min rε_g (rφ j)
      have hrbase : 0 < rbase := lt_min hrε_g (hrφ j)
      let Kann : Set (Fin 6 → ℂ) :=
        {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ ≤ rPt) ∧ ‖w 4‖ ≤ R' ∧ ‖w 5‖ ≤ R' ∧
          (j.2 = true → (Rann)⁻¹ ≤ ‖w 4‖) ∧ (j.1 = true → (Rann)⁻¹ ≤ ‖w 5‖)}
      have hKann_comp : IsCompact Kann := by
        have hsub : Kann ⊆ closedBall (0 : Fin 6 → ℂ) (max rPt R') := fun w hw => by
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
          intro k; refine Fin.addCases (m := 4) (n := 2) (fun a => le_trans (hw.1 a) (le_max_left _ _))
            (fun b => by fin_cases b <;> [exact le_trans hw.2.1 (le_max_right _ _);
              exact le_trans hw.2.2.1 (le_max_right _ _)]) k
        have hcl : IsClosed Kann := by
          have h1 : IsClosed {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ ≤ rPt} := by
            have : {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ ≤ rPt} =
                ⋂ k : Fin 4, {w | ‖w (Fin.castAdd 2 k)‖ ≤ rPt} := by ext; simp
            rw [this]
            exact isClosed_iInter fun k => isClosed_le (continuous_norm.comp (continuous_apply _)) continuous_const
          have heq : Kann =
              {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ ≤ rPt} ∩
                ({w : Fin 6 → ℂ | ‖w 4‖ ≤ R'} ∩ ({w : Fin 6 → ℂ | ‖w 5‖ ≤ R'} ∩
                  ((if j.2 = true then {w : Fin 6 → ℂ | (Rann)⁻¹ ≤ ‖w 4‖} else Set.univ) ∩
                   (if j.1 = true then {w : Fin 6 → ℂ | (Rann)⁻¹ ≤ ‖w 5‖} else Set.univ)))) := by
            ext w; by_cases h1 : j.2 = true <;> by_cases h2 : j.1 = true <;> simp [Kann, h1, h2]
          rw [heq]
          exact h1.inter ((isClosed_le (continuous_norm.comp (continuous_apply (4 : Fin 6))) continuous_const).inter
            ((isClosed_le (continuous_norm.comp (continuous_apply (5 : Fin 6))) continuous_const).inter
              (IsClosed.inter (by split_ifs; exact isClosed_le continuous_const (continuous_norm.comp (continuous_apply (4 : Fin 6))); exact isClosed_univ)
               (by split_ifs; exact isClosed_le continuous_const (continuous_norm.comp (continuous_apply (5 : Fin 6))); exact isClosed_univ))))
        exact (isCompact_closedBall _ _).of_isClosed_subset hcl hsub
      let U6big : Set (Fin 6 → ℂ) :=
        {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt0) ∧ ‖w 4‖ < R1' ∧ ‖w 5‖ < R1'}
      -- Actually `rPt ≤ rPt0`, wait: `Kann` has `‖w k‖ ≤ rPt`, which could equal `rPt0` if `rPt = rPt0`!
      -- Use `K6_an` (since `K6` is already in `Wi` where `G₁, G₂` are analytic!), so `G₁, G₂` are
      -- `AnalyticAt ℂ` at `(0, w)` for ALL `w ∈ Kann`!
      have hVopen : IsOpen (supplementTubeOverlap (δ / 2) R1' (false, false) j) :=
        d3b_isOpen_supplementTubeOverlap (δ / 2) R1' (false, false) j
      -- For each `w ∈ Kann`, at `ε = 0` the jet and projected directions lie strictly inside the open targets
      have hloc : ∀ w ∈ Kann, ∃ rw > (0 : ℝ), rw ≤ rbase ∧ ∃ δw > (0 : ℝ),
          ∀ u : ℂ × (Fin 6 → ℂ), u.1 ∈ ball 0 rw → u.2 ∈ ball w δw →
            let x : MPt := fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))
            let q : K5Dir := ![u.2 4, u.2 5]
            k5Jet1 (R₁.lift.graph u.1 (false, false) x) q ∈ supplementTubeOverlap (δ / 2) R1' (false, false) j ∧
            k5Jet1 (R₂.lift.graph u.1 (false, false) x) q ∈ supplementTubeOverlap (δ / 2) R1' (false, false) j ∧
            ‖k5DirProj (φ₁ u.1 (false, false) j) (R₁.lift.graph u.1 (false, false) x) q 0‖ < R1' ∧
            ‖k5DirProj (φ₁ u.1 (false, false) j) (R₁.lift.graph u.1 (false, false) x) q 1‖ < R1' ∧
            ‖k5DirProj (φ₂ u.1 (false, false) j) (R₂.lift.graph u.1 (false, false) x) q 0‖ < R1' ∧
            ‖k5DirProj (φ₂ u.1 (false, false) j) (R₂.lift.graph u.1 (false, false) x) q 1‖ < R1' := by
        intro w hw
        have hwK6 : w ∈ K6 := ⟨fun k => le_trans (hw.1 k) hrPt_le0,
          le_trans hw.2.1 (le_of_lt hR'R1), le_trans hw.2.2.1 (le_of_lt hR'R1)⟩
        have hlo4' : j.2 = true → (R')⁻¹ ≤ ‖w 4‖ := fun hj =>
          le_trans (inv_anti₀ (lt_trans zero_lt_one h1Rann) (le_of_lt hRannR')) (hw.2.2.2.1 hj)
        have hlo5' : j.1 = true → (R')⁻¹ ≤ ‖w 5‖ := fun hj =>
          le_trans (inv_anti₀ (lt_trans zero_lt_one h1Rann) (le_of_lt hRannR')) (hw.2.2.2.2 hj)
        have hJet0 := hJetInTube j w hw.1 hw.2.1 hw.2.2.1 hlo4' hlo5'
        -- Continuity of `J_k(ε, w) := k5Jet1 (R_k.lift.graph ε (false, false) x) q` at `(0, w)`!
        have hAn1 := (hG_an_K6 (false, false) w hwK6).1
        have hAn2 := (hG_an_K6 (false, false) w hwK6).2
        have hJ_cont : ContinuousAt
            (fun u : ℂ × (Fin 6 → ℂ) =>
              k5Jet1 (R₁.lift.graph u.1 (false, false)
                (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))) ![u.2 4, u.2 5]) (0, w) ∧
            ContinuousAt
            (fun u : ℂ × (Fin 6 → ℂ) =>
              k5Jet1 (R₂.lift.graph u.1 (false, false)
                (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))) ![u.2 4, u.2 5]) (0, w) := by
          have hmk : ∀ (G : ℂ × (Fin 6 → ℂ) → ℂ)
              (Rlift : ℂ → K5Chart → MPt → K5Dir → ℂ),
              (∀ u, G u = Rlift u.1 (false, false) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]) →
              AnalyticAt ℂ G (0, w) →
              ContinuousAt (fun u : ℂ × (Fin 6 → ℂ) =>
                k5Jet1 (Rlift u.1 (false, false)
                  (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))) ![u.2 4, u.2 5]) (0, w) := by
            intro G Rlift hGeq hG0
            have hball : ∃ η > (0 : ℝ), ∀ q ∈ ball ((0 : ℂ), w) η, AnalyticAt ℂ G q :=
              Metric.eventually_nhds_iff_ball.mp hG0.eventually_analyticAt
            obtain ⟨η, hη, hGb⟩ := hball
            have hAnOn : AnalyticOnNhd ℂ G (ball 0 η ×ˢ ball w η) := fun q hq => hGb q (by
              rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
              exact ⟨by simpa [Metric.mem_ball] using hq.1, by simpa [Metric.mem_ball] using hq.2⟩)
            have hAn4 := d3b_an_k5PD_joint isOpen_ball hη hAnOn 4 (0, w)
              ⟨Metric.mem_ball_self hη, Metric.mem_ball_self hη⟩
            have hAn5 := d3b_an_k5PD_joint isOpen_ball hη hAnOn 5 (0, w)
              ⟨Metric.mem_ball_self hη, Metric.mem_ball_self hη⟩
            have hJ_an : AnalyticAt ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
                ![G u - u.2 4 * k5PD 4 (fun y => G (u.1, y)) u.2,
                  k5PD 4 (fun y => G (u.1, y)) u.2, u.2 4,
                  -k5PD 5 (fun y => G (u.1, y)) u.2, u.2 5]) (0, w) := by
              refine d3b_an_pi fun m => ?_
              fin_cases m
              · change AnalyticAt ℂ (fun u : ℂ × (Fin 6 → ℂ) => G u - u.2 4 * k5PD 4 (fun y => G (u.1, y)) u.2) (0, w)
                exact d3b_an_sub hG0 (d3b_an_mul (d3b_an_comp_of (f := fun u : ℂ × (Fin 6 → ℂ) => u.2) (analyticAt_snd (p := ((0 : ℂ), w))) (d3b_an_proj (4 : Fin 6) w)) hAn4)
              · exact hAn4
              · change AnalyticAt ℂ (fun u : ℂ × (Fin 6 → ℂ) => u.2 4) (0, w)
                exact d3b_an_comp_of (f := fun u : ℂ × (Fin 6 → ℂ) => u.2) (analyticAt_snd (p := ((0 : ℂ), w))) (d3b_an_proj (4 : Fin 6) w)
              · exact d3b_an_neg hAn5
              · change AnalyticAt ℂ (fun u : ℂ × (Fin 6 → ℂ) => u.2 5) (0, w)
                exact d3b_an_comp_of (f := fun u : ℂ × (Fin 6 → ℂ) => u.2) (analyticAt_snd (p := ((0 : ℂ), w))) (d3b_an_proj (5 : Fin 6) w)
            refine hJ_an.continuousAt.congr ?_
            have hmem : ball (0 : ℂ) η ×ˢ ball w η ∈ 𝓝 ((0 : ℂ), w) :=
              (isOpen_ball.prod isOpen_ball).mem_nhds ⟨Metric.mem_ball_self hη, Metric.mem_ball_self hη⟩
            filter_upwards [hmem] with u hu
            have hG_slice : AnalyticOnNhd ℂ (fun y => G (u.1, y)) (ball w η) :=
              fun y hy => d3b_an_slice_snd (hAnOn (u.1, y) ⟨hu.1, hy⟩)
            have hpd := d3b_k5Jet1_in_fin6 isOpen_ball hG_slice hu.2
            have hfeq : (fun q' : K5Dir => G (u.1, Fin.append (fun k : Fin 4 => u.2 (Fin.castAdd 2 k)) q')) =
                Rlift u.1 (false, false) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) := by
              funext q'
              rw [hGeq]
              congr 1
              · ext idx; simp [Fin.append_left]
              · ext s; fin_cases s <;> simp [d3b_append_4, d3b_append_5]
            rw [hfeq] at hpd
            have hGu : G u = Rlift u.1 (false, false)
                (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5] := hGeq u
            ext m; fin_cases m
            · simp [k5Jet1, hpd.1, hGu]
            · simp [k5Jet1, hpd.1]
            · simp [k5Jet1]
            · simp [k5Jet1, hpd.2]
            · simp [k5Jet1]
          exact ⟨hmk (G₁ (false, false)) R₁.lift.graph (fun _ => rfl) hAn1,
            hmk (G₂ (false, false)) R₂.lift.graph (fun _ => rfl) hAn2⟩
        -- Value at `(0, w)` equals `k5Jet1 (ft2FlatScalar (false, false) x) q`
        have hJ0_eq : ∀ (Rlift : ℂ → K5Chart → MPt → K5Dir → ℂ),
            (∀ q' : K5Dir, ‖q'‖ < Rmax →
              Rlift 0 (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) q' =
              ft2FlatScalar (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) q') →
            k5Jet1 (Rlift 0 (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5] =
              k5Jet1 (ft2FlatScalar (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5] := by
          intro Rlift hReq
          have hqnorm : ‖(![w 4, w 5] : K5Dir)‖ < Rmax := by
            refine lt_of_le_of_lt ?_ (lt_trans hR'R1 hR1max)
            rw [pi_norm_le_iff_of_nonneg (by linarith)]
            intro k; fin_cases k <;> [exact hw.2.1; exact hw.2.2.1]
          have heq_nhds : Rlift 0 (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) =ᶠ[𝓝 ![w 4, w 5]]
              ft2FlatScalar (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) := by
            have hqball : (![w 4, w 5] : K5Dir) ∈ ball (0 : K5Dir) Rmax := by
              rw [Metric.mem_ball, dist_zero_right]; exact hqnorm
            filter_upwards [isOpen_ball.mem_nhds hqball] with q' hq'
            exact hReq q' (by simpa [Metric.mem_ball] using hq')
          have hfd_eq := Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) heq_nhds
          have hval := heq_nhds.self_of_nhds
          simp only [k5Jet1, hfd_eq, hval]
        have hx1 : (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ∈ ball (0 : MPt) R₁.pointRadius := by
          rw [Metric.mem_ball, dist_zero_right]
          refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hrPt0_le (min_le_left _ _))
          rw [pi_norm_le_iff_of_nonneg (le_of_lt hrPt0)]
          intro idx; exact le_trans (hw.1 _) hrPt_le0
        have hx2 : (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ∈ ball (0 : MPt) R₂.pointRadius := by
          rw [Metric.mem_ball, dist_zero_right]
          refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hrPt0_le (min_le_right _ _))
          rw [pi_norm_le_iff_of_nonneg (le_of_lt hrPt0)]
          intro idx; exact le_trans (hw.1 _) hrPt_le0
        have hJ01 := hJ0_eq R₁.lift.graph fun q' hq' =>
          hG0₁ (false, false) _ hx1 q' (lt_of_lt_of_le hq' (le_trans (min_le_right _ _) (min_le_left _ _)))
        have hJ02 := hJ0_eq R₂.lift.graph fun q' hq' =>
          hG0₂ (false, false) _ hx2 q' (lt_of_lt_of_le hq' (le_trans (min_le_right _ _) (min_le_right _ _)))
        have hJ0_sub : supplementTubeOverlap (δ / 2) R1' (false, false) j ⊆
            supplementTubeOverlap δ R (false, false) j := by
          intro z hz
          have hR1R : R1' < R := lt_of_lt_of_le hR1max (min_le_left _ _)
          exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2.1], by linarith [hz.1.2.2.1],
              lt_trans hz.1.2.2.2.1 hR1R, lt_trans hz.1.2.2.2.2 hR1R⟩, hz.2.1,
            ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2.1], by linarith [hz.2.2.2.2.1],
              lt_trans hz.2.2.2.2.2.1 hR1R, lt_trans hz.2.2.2.2.2.2 hR1R⟩⟩
        -- Continuity of `φ_k (ε, J_k(ε, w))` at `(0, w)` and value `< R1'` at `(0, w)`!
        have hφ1_c : ContinuousAt (fun u : ℂ × (Fin 6 → ℂ) =>
            k5DirProj (φ₁ u.1 (false, false) j)
              (R₁.lift.graph u.1 (false, false) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))))
              ![u.2 4, u.2 5]) (0, w) := by
          apply continuousAt_pi.mpr
          intro s
          have hcomp : ContinuousAt (fun u : ℂ × (Fin 6 → ℂ) =>
              φ₁ u.1 (false, false) j (k5Jet1 (R₁.lift.graph u.1 (false, false)
                (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))) ![u.2 4, u.2 5])
                (if s = 0 then 2 else 4)) (0, w) := by
            have hA := ((hφAn j (if s = 0 then 2 else 4)).1
              (0, k5Jet1 (ft2FlatScalar (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5])
              ⟨Metric.mem_ball_self (hrφ j), hJet0⟩).continuousAt
            rw [← hJ01] at hA
            exact ContinuousAt.comp
              (g := fun p : ℂ × P9Pt => φ₁ p.1 (false, false) j p.2 (if s = 0 then 2 else 4))
              (f := fun u : ℂ × (Fin 6 → ℂ) => (u.1, k5Jet1 (R₁.lift.graph u.1 (false, false)
                (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))) ![u.2 4, u.2 5]))
              hA (continuousAt_fst.prodMk hJ_cont.1)
          fin_cases s <;> simpa [k5DirProj] using hcomp
        have hφ2_c : ContinuousAt (fun u : ℂ × (Fin 6 → ℂ) =>
            k5DirProj (φ₂ u.1 (false, false) j)
              (R₂.lift.graph u.1 (false, false) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))))
              ![u.2 4, u.2 5]) (0, w) := by
          apply continuousAt_pi.mpr
          intro s
          have hcomp : ContinuousAt (fun u : ℂ × (Fin 6 → ℂ) =>
              φ₂ u.1 (false, false) j (k5Jet1 (R₂.lift.graph u.1 (false, false)
                (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))) ![u.2 4, u.2 5])
                (if s = 0 then 2 else 4)) (0, w) := by
            have hA := ((hφAn j (if s = 0 then 2 else 4)).2
              (0, k5Jet1 (ft2FlatScalar (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)))) ![w 4, w 5])
              ⟨Metric.mem_ball_self (hrφ j), hJet0⟩).continuousAt
            rw [← hJ02] at hA
            exact ContinuousAt.comp
              (g := fun p : ℂ × P9Pt => φ₂ p.1 (false, false) j p.2 (if s = 0 then 2 else 4))
              (f := fun u : ℂ × (Fin 6 → ℂ) => (u.1, k5Jet1 (R₂.lift.graph u.1 (false, false)
                (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))) ![u.2 4, u.2 5]))
              hA (continuousAt_fst.prodMk hJ_cont.2)
          fin_cases s <;> simpa [k5DirProj] using hcomp
        have hdir0 :
            ‖k5DirProj (φ₁ 0 (false, false) j)
              (R₁.lift.graph 0 (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))))
              ![w 4, w 5] 0‖ < R1' ∧
            ‖k5DirProj (φ₁ 0 (false, false) j)
              (R₁.lift.graph 0 (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))))
              ![w 4, w 5] 1‖ < R1' ∧
            ‖k5DirProj (φ₂ 0 (false, false) j)
              (R₂.lift.graph 0 (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))))
              ![w 4, w 5] 0‖ < R1' ∧
            ‖k5DirProj (φ₂ 0 (false, false) j)
              (R₂.lift.graph 0 (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))))
              ![w 4, w 5] 1‖ < R1' := by
          simp only [k5DirProj, hJ01, hJ02, (hφ0 (false, false) j _ (hJ0_sub hJet0)).1,
            (hφ0 (false, false) j _ (hJ0_sub hJet0)).2, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact ⟨hJet0.2.2.2.2.2.1, hJet0.2.2.2.2.2.2, hJet0.2.2.2.2.2.1, hJet0.2.2.2.2.2.2⟩
        have hev : ∀ᶠ u : ℂ × (Fin 6 → ℂ) in 𝓝 ((0 : ℂ), w),
            let x : MPt := fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))
            let q : K5Dir := ![u.2 4, u.2 5]
            k5Jet1 (R₁.lift.graph u.1 (false, false) x) q ∈ supplementTubeOverlap (δ / 2) R1' (false, false) j ∧
            k5Jet1 (R₂.lift.graph u.1 (false, false) x) q ∈ supplementTubeOverlap (δ / 2) R1' (false, false) j ∧
            ‖k5DirProj (φ₁ u.1 (false, false) j) (R₁.lift.graph u.1 (false, false) x) q 0‖ < R1' ∧
            ‖k5DirProj (φ₁ u.1 (false, false) j) (R₁.lift.graph u.1 (false, false) x) q 1‖ < R1' ∧
            ‖k5DirProj (φ₂ u.1 (false, false) j) (R₂.lift.graph u.1 (false, false) x) q 0‖ < R1' ∧
            ‖k5DirProj (φ₂ u.1 (false, false) j) (R₂.lift.graph u.1 (false, false) x) q 1‖ < R1' := by
          have e1 := hJ_cont.1.preimage_mem_nhds (hVopen.mem_nhds (by rw [hJ01]; exact hJet0))
          have e2 := hJ_cont.2.preimage_mem_nhds (hVopen.mem_nhds (by rw [hJ02]; exact hJet0))
          have e3 := ((continuous_apply (0 : Fin 2)).continuousAt.comp hφ1_c).norm.eventually_lt continuousAt_const hdir0.1
          have e4 := ((continuous_apply (1 : Fin 2)).continuousAt.comp hφ1_c).norm.eventually_lt continuousAt_const hdir0.2.1
          have e5 := ((continuous_apply (0 : Fin 2)).continuousAt.comp hφ2_c).norm.eventually_lt continuousAt_const hdir0.2.2.1
          have e6 := ((continuous_apply (1 : Fin 2)).continuousAt.comp hφ2_c).norm.eventually_lt continuousAt_const hdir0.2.2.2
          filter_upwards [e1, e2, e3, e4, e5, e6] with u h1 h2 h3 h4 h5 h6
          exact ⟨h1, h2, h3, h4, h5, h6⟩
        rw [Metric.eventually_nhds_iff_ball] at hev
        obtain ⟨η, hη, hb⟩ := hev
        refine ⟨min η rbase, lt_min hη hrbase, min_le_right _ _, η, hη, fun u hu1 hu2 => hb u ?_⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu1) (min_le_left _ _),
          Metric.mem_ball.mp hu2⟩
      classical
      choose rw hrw hrw_le δw hδw hball_ok using hloc
      obtain ⟨t, -, ht⟩ := hKann_comp.elim_nhds_subcover
        (fun w => if hw : w ∈ Kann then ball w (δw w hw) else ∅)
        fun w hw => by simp only [hw, ↓reduceDIte]; exact Metric.ball_mem_nhds w (hδw w hw)
      by_cases htE : t.Nonempty
      · let rj := t.inf' htE (fun w => if hw : w ∈ Kann then rw w hw else rbase)
        have hrj : 0 < rj := (Finset.lt_inf'_iff _).mpr fun w _ => by
          by_cases hw : w ∈ Kann
          · simp only [hw, ↓reduceDIte]; exact hrw w hw
          · simp only [hw, ↓reduceDIte]; exact hrbase
        have hrj_le : rj ≤ rbase := by
          obtain ⟨w0, hw0⟩ := htE
          have h1 := Finset.inf'_le (f := fun w => if hw : w ∈ Kann then rw w hw else rbase) hw0
          by_cases hw : w0 ∈ Kann
          · simp only [hw, ↓reduceDIte] at h1; exact le_trans h1 (hrw_le w0 hw)
          · simp only [hw, ↓reduceDIte] at h1; exact h1
        refine ⟨rj, hrj, hrj_le, fun w hwU h4 h5 ε hε => ?_⟩
        have hwK : w ∈ Kann := ⟨fun k => le_of_lt (hwU.1 k), le_of_lt hwU.2.1, le_of_lt hwU.2.2,
          fun hj => le_of_lt (h4 hj), fun hj => le_of_lt (h5 hj)⟩
        obtain ⟨w0, hw0t, hmem⟩ := Set.mem_iUnion₂.mp (ht hwK)
        by_cases hw0 : w0 ∈ Kann
        · simp only [hw0, ↓reduceDIte] at hmem
          have hle : rj ≤ rw w0 hw0 := by
            have := Finset.inf'_le (f := fun y => if hy : y ∈ Kann then rw y hy else rbase) hw0t
            simpa only [hw0, ↓reduceDIte] using this
          exact hball_ok w0 hw0 (ε, w) (Metric.ball_subset_ball hle hε) hmem
        · simp only [hw0, ↓reduceDIte] at hmem; exact False.elim hmem
      · rw [Finset.not_nonempty_iff_eq_empty] at htE
        subst htE
        refine ⟨rbase, hrbase, le_rfl, fun w hwU h4 h5 _ _ => ?_⟩
        have hwK : w ∈ Kann := ⟨fun k => le_of_lt (hwU.1 k), le_of_lt hwU.2.1, le_of_lt hwU.2.2,
          fun hj => le_of_lt (h4 hj), fun hj => le_of_lt (h5 hj)⟩
        exact False.elim (by simpa using ht hwK)
    choose rj hrj hrj_le hstay_j using hstay
    let rε := Finset.univ.inf' Finset.univ_nonempty rj
    have hrε : 0 < rε := (Finset.lt_inf'_iff _).mpr fun j _ => hrj j
    have hrε_le_g : rε ≤ rε_g := by
      have h1 := Finset.inf'_le rj (Finset.mem_univ (false, false))
      exact le_trans h1 (le_trans (hrj_le (false, false)) (min_le_left _ _))
    refine ⟨rε, hrε, hrε_le_g, fun j => ⟨fun m => ?_, fun w hwU h4 h5 ε hε => ?_⟩⟩
    · have hle : rε ≤ rφ j := le_trans (Finset.inf'_le rj (Finset.mem_univ j))
        (le_trans (hrj_le j) (min_le_right _ _))
      exact ⟨(hφAn j m).1.mono (prod_mono (Metric.ball_subset_ball hle) Subset.rfl),
        (hφAn j m).2.mono (prod_mono (Metric.ball_subset_ball hle) Subset.rfl)⟩
    · exact hstay_j j w hwU h4 h5 ε (Metric.ball_subset_ball (Finset.inf'_le rj (Finset.mem_univ j)) hε)
  obtain ⟨rε, hrε, hrε_le_g, hAll⟩ := hreg_all
  -- Outer induction on `L ≤ M`: `D3bJetEq {0,1,2,3} U6s L (d + M*(M+1) - L*(L+1)) (G₁ i) (G₂ i)` for all `i`!
  let S6 : Finset (Fin 6) := {0, 1, 2, 3}
  have hMain : ∀ L ≤ M, ∀ i : K5Chart,
      D3bJetEq S6 U6s L (d + M * (M + 1) - L * (L + 1)) (G₁ i) (G₂ i) := by
    intro L
    induction L with
    | zero =>
      intro _ i l hl
      have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
      subst hl0
      refine (hId 6 S6 U6s hU6s_open).2.2.2.2.2.2.2.2.2.1 _ _ _
        (d3b_ideal_zero hU6s_open _) fun w hw => ?_
      rw [d3b_ampTaylorCoeff_zero]
      have hx1 : (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ∈ ball (0 : MPt) R₁.pointRadius := by
        rw [Metric.mem_ball, dist_zero_right]
        refine lt_of_lt_of_le ?_ (le_trans (le_of_lt hrPt0_le) (min_le_left _ _))
        rw [pi_norm_lt_iff hrPt0]
        intro idx; exact lt_of_lt_of_le (hw.1 _) hrPt_le0
      have hx2 : (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ∈ ball (0 : MPt) R₂.pointRadius := by
        rw [Metric.mem_ball, dist_zero_right]
        refine lt_of_lt_of_le ?_ (le_trans (le_of_lt hrPt0_le) (min_le_right _ _))
        rw [pi_norm_lt_iff hrPt0]
        intro idx; exact lt_of_lt_of_le (hw.1 _) hrPt_le0
      have hq1 : ‖(![w 4, w 5] : K5Dir)‖ < R₁.directionRadius := by
        refine lt_of_lt_of_le ?_ (le_trans hR'_le (min_le_left _ _))
        rw [pi_norm_lt_iff (lt_trans zero_lt_one h1R')]
        intro k; fin_cases k <;> [exact hw.2.1; exact hw.2.2]
      have hq2 : ‖(![w 4, w 5] : K5Dir)‖ < R₂.directionRadius := by
        refine lt_of_lt_of_le ?_ (le_trans hR'_le (min_le_right _ _))
        rw [pi_norm_lt_iff (lt_trans zero_lt_one h1R')]
        intro k; fin_cases k <;> [exact hw.2.1; exact hw.2.2]
      simp only [G₁, G₂, hG0₁ i _ hx1 _ hq1, hG0₂ i _ hx2 _ hq2, sub_self]
    | succ L ih =>
      intro hLM
      have hLM' : L ≤ M := by omega
      have ih' := ih hLM'
      let Dprev : ℕ := d + M * (M + 1) - L * (L + 1)
      let Dnew : ℕ := d + M * (M + 1) - (L + 1) * (L + 2)
      have hD_rel : Dnew = Dprev - 2 * (L + 1) := by
        have hle1 : (L + 1) * (L + 2) ≤ M * (M + 1) := Nat.mul_le_mul hLM (Nat.add_le_add_right hLM 1)
        have hstep : (L + 1) * (L + 2) = L * (L + 1) + 2 * (L + 1) := by ring
        omega
      have hDprev_ge : 2 * (L + 1) ≤ Dprev := by
        have hle1 : (L + 1) * (L + 2) ≤ M * (M + 1) := Nat.mul_le_mul hLM (Nat.add_le_add_right hLM 1)
        have hstep : (L + 1) * (L + 2) = L * (L + 1) + 2 * (L + 1) := by ring
        omega
      have hDprev_le : Dprev ≤ d + M * (M + 1) := Nat.sub_le _ _
      -- Define `g i w := ampTaylorCoeff (fun ε => G₁ i (ε, w) - G₂ i (ε, w)) (L + 1)`
      let g : K5Chart → (Fin 6 → ℂ) → ℂ := fun i w =>
        ampTaylorCoeff (fun ε => G₁ i (ε, w) - G₂ i (ε, w)) (L + 1)
      have hgAn : ∀ i, AnalyticOnNhd ℂ (g i) U6s := by
        intro i
        have hAnSub : AnalyticOnNhd ℂ (fun u => G₁ i u - G₂ i u) (ball 0 rε ×ˢ U6s) :=
          d3b_anOn_sub ((hGAn_U6 i).1.mono (prod_mono (Metric.ball_subset_ball hrε_le_g) hU6s_sub))
            ((hGAn_U6 i).2.mono (prod_mono (Metric.ball_subset_ball hrε_le_g) hU6s_sub))
        exact d3b_anOn_ampTaylorCoeff hU6s_open hrε hAnSub (L + 1)
      -- Step A: On each overlap annulus `Uann j ⊆ U6s`, prove the `𝒪(1, 1)` gluing congruence via standalone `d3b_clause1_stepA_glue`!
      have hGlue : ∀ j : K5Chart,
          let Uann : Set (Fin 6 → ℂ) :=
            {w ∈ U6s | (j.2 = true → (Rann)⁻¹ < ‖w 4‖) ∧ (j.1 = true → (Rann)⁻¹ < ‖w 5‖)}
          (fun w : Fin 6 → ℂ =>
            ((if false = j.1 then (1 : ℂ) else (w 5)⁻¹) * (if false = j.2 then 1 else (w 4)⁻¹)) *
              g (false, false) w -
            g j (Fin.append (fun k : Fin 4 => w (Fin.castAdd 2 k))
              ![if false = j.2 then w 4 else (w 4)⁻¹, if false = j.1 then w 5 else (w 5)⁻¹])) ∈
            k5LocIdeal S6 Uann (Dnew + 1) :=
        d3b_clause1_stepA_glue hCalc hEng hId hTrunc hRing hBasic hLM C₁ C₂ R₁ R₂
          δ R R1' R' rPt0 Rann rPt rε_g rε hδ hR h1R1 (lt_of_lt_of_le hR1max (min_le_left _ _))
          h1R' hR'R1 hR'_le hrPt0 hrPt0_le h1Rann hRannR' hrPt hrPt_le0 hrε_g hrε hrε_le_g
          hSR₁ hSR₂ hOvSub hPtJet hG0₁ hG0₂ hφ0 hJetInTube U6 hU6s_open hU6s_sub hGAn_U6 hAll ih' hgAn
      -- Step B: Deduce `g i ∈ k5LocIdeal S6 U6s (Dnew + 1)` via standalone `d3b_clause1_stepB_ideal`!
      have hg_ideal : ∀ i : K5Chart, g i ∈ k5LocIdeal S6 U6s (Dnew + 1) :=
        d3b_clause1_stepB_ideal hCalc hId hTrunc hRing hBasic hCirc hLM C₁ C₂ R₁ R₂
          rε_g rPt0 rPt R' Rann hrε_g hrPt0 hrPt hrPt_le0 hrPt0_le h1R' hR'_le h1Rann hRannR'
          hSR₁ hSR₂ hGr₁ hGr₂ U6 U6s rfl hU6s_open hU6s_sub G₁ G₂ (fun _ _ => rfl) (fun _ _ => rfl)
          hGAn_U6 g (fun _ _ => rfl) hgAn hGlue
      intro i l hl
      by_cases hlt : l ≤ L
      · exact hCalc.2.2.2.2.1 6 S6 U6s hU6s_open _ (Nat.add_le_add_right (Nat.sub_le_sub_left (by nlinarith) _) 1) (ih' i l hlt)
      · have heq : l = L + 1 := by omega
        subst heq; exact hg_ideal i
  -- Return `(rε, rPt, R')` and read off `SpatialJetEqAtMarkV2`!
  refine ⟨rε, rPt, R', hrε, hrPt, h1R', le_trans hrPt_le0 (le_of_lt hrPt0_le), hR'_le, fun i => ?_, fun i q hq => ?_⟩
  · refine ⟨(hGAn_U6 i).1.mono (prod_mono (Metric.ball_subset_ball hrε_le_g) hU6s_sub),
      (hGAn_U6 i).2.mono (prod_mono (Metric.ball_subset_ball hrε_le_g) hU6s_sub), ?_⟩
    have hM := hMain M le_rfl i
    have hD0 : d + M * (M + 1) - M * (M + 1) = d := Nat.add_sub_cancel d (M * (M + 1))
    simpa only [hD0] using hM
  · -- Pull back `hMain M le_rfl i` along `x ↦ (x, q)` and apply `hCalc.2.2.2.2.2.2`!
    have hM := hMain M le_rfl i
    have hD0 : d + M * (M + 1) - M * (M + 1) = d := Nat.add_sub_cancel d (M * (M + 1))
    rw [hD0] at hM
    have hq0 : ‖q 0‖ < R' := lt_of_le_of_lt (norm_le_pi_norm q 0) hq
    have hq1 : ‖q 1‖ < R' := lt_of_le_of_lt (norm_le_pi_norm q 1) hq
    have hG1q : AnalyticOnNhd ℂ (fun u : ℂ × MPt => R₁.lift.graph u.1 i u.2 q) (ball 0 rε ×ˢ ball 0 rPt) := by
      intro u hu
      have hmem : (u.1, Fin.append (d3bPointEquiv.symm u.2) q) ∈ ball (0 : ℂ) rε ×ˢ U6s := by
        refine ⟨hu.1, fun k => ?_, by simpa [d3b_append_4] using hq0,
          by simpa [d3b_append_5] using hq1⟩
        simp only [Fin.append_left]
        exact lt_of_le_of_lt (norm_le_pi_norm (d3bPointEquiv.symm u.2) k)
          (by rw [d3bPointEquiv.symm.norm_map]; simpa [Metric.mem_ball] using hu.2)
      have hAn := ((hGAn_U6 i).1.mono (prod_mono (Metric.ball_subset_ball hrε_le_g) hU6s_sub)) _ hmem
      have hmap : AnalyticAt ℂ (fun v : ℂ × MPt => (v.1, Fin.append (d3bPointEquiv.symm v.2) q)) u :=
        analyticAt_fst.prod (d3b_an_pi (u := u) fun k => Fin.addCases (m := 4) (n := 2)
          (fun a => by
            have heq : (fun v : ℂ × MPt => Fin.append (d3bPointEquiv.symm v.2) q (Fin.castAdd 2 a)) =
                fun v => v.2 (finProdFinEquiv.symm a) := funext fun v => by rw [Fin.append_left]; rfl
            rw [heq]
            exact d3b_an_comp_of (analyticAt_snd (p := u)) (d3b_an_proj (finProdFinEquiv.symm a) u.2))
          (fun b => by
            have heq : (fun v : ℂ × MPt => Fin.append (d3bPointEquiv.symm v.2) q (Fin.natAdd 4 b)) =
                fun _ => q b := funext fun v => Fin.append_right _ _ b
            rw [heq]
            exact analyticAt_const) k)
      refine (d3b_an_comp_of hmap hAn).congr (Eventually.of_forall fun v => ?_)
      simp only [G₁]
      congr 1
      · ext idx; rw [Fin.append_left, d3b_fromPoint_toPoint_symm]
      · ext s; fin_cases s <;> simp [d3b_append_4, d3b_append_5]
    have hG2q : AnalyticOnNhd ℂ (fun u : ℂ × MPt => R₂.lift.graph u.1 i u.2 q) (ball 0 rε ×ˢ ball 0 rPt) := by
      intro u hu
      have hmem : (u.1, Fin.append (d3bPointEquiv.symm u.2) q) ∈ ball (0 : ℂ) rε ×ˢ U6s := by
        refine ⟨hu.1, fun k => ?_, by simpa [d3b_append_4] using hq0,
          by simpa [d3b_append_5] using hq1⟩
        simp only [Fin.append_left]
        exact lt_of_le_of_lt (norm_le_pi_norm (d3bPointEquiv.symm u.2) k)
          (by rw [d3bPointEquiv.symm.norm_map]; simpa [Metric.mem_ball] using hu.2)
      have hAn := ((hGAn_U6 i).2.mono (prod_mono (Metric.ball_subset_ball hrε_le_g) hU6s_sub)) _ hmem
      have hmap : AnalyticAt ℂ (fun v : ℂ × MPt => (v.1, Fin.append (d3bPointEquiv.symm v.2) q)) u :=
        analyticAt_fst.prod (d3b_an_pi (u := u) fun k => Fin.addCases (m := 4) (n := 2)
          (fun a => by
            have heq : (fun v : ℂ × MPt => Fin.append (d3bPointEquiv.symm v.2) q (Fin.castAdd 2 a)) =
                fun v => v.2 (finProdFinEquiv.symm a) := funext fun v => by rw [Fin.append_left]; rfl
            rw [heq]
            exact d3b_an_comp_of (analyticAt_snd (p := u)) (d3b_an_proj (finProdFinEquiv.symm a) u.2))
          (fun b => by
            have heq : (fun v : ℂ × MPt => Fin.append (d3bPointEquiv.symm v.2) q (Fin.natAdd 4 b)) =
                fun _ => q b := funext fun v => Fin.append_right _ _ b
            rw [heq]
            exact analyticAt_const) k)
      refine (d3b_an_comp_of hmap hAn).congr (Eventually.of_forall fun v => ?_)
      simp only [G₂]
      congr 1
      · ext idx; rw [Fin.append_left, d3b_fromPoint_toPoint_symm]
      · ext s; fin_cases s <;> simp [d3b_append_4, d3b_append_5]
    have hC1_eq : ∀ l ≤ M, (fun x => jetCoeff M (C₁.graph i x q) l) =ᶠ[𝓝 (0 : MPt)]
        (fun x => ampTaylorCoeff (fun ε => R₁.lift.graph ε i x q) l) := by
      intro l hl
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrPt)] with x hx
      have hx1 : x ∈ ball (0 : MPt) R₁.pointRadius :=
        Metric.ball_subset_ball (le_trans hrPt_le0 (le_trans (le_of_lt hrPt0_le) (min_le_left _ _))) hx
      have hq1 : ‖q‖ < R₁.directionRadius := lt_of_lt_of_le hq (le_trans hR'_le (min_le_left _ _))
      rw [hSR₁.2.2.1.1 i x hx1 q hq1, hTrunc M _ l]; simp [hl]
    have hC2_eq : ∀ l ≤ M, (fun x => jetCoeff M (C₂.graph i x q) l) =ᶠ[𝓝 (0 : MPt)]
        (fun x => ampTaylorCoeff (fun ε => R₂.lift.graph ε i x q) l) := by
      intro l hl
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrPt)] with x hx
      have hx2 : x ∈ ball (0 : MPt) R₂.pointRadius :=
        Metric.ball_subset_ball (le_trans hrPt_le0 (le_trans (le_of_lt hrPt0_le) (min_le_right _ _))) hx
      have hq2 : ‖q‖ < R₂.directionRadius := lt_of_lt_of_le hq (le_trans hR'_le (min_le_right _ _))
      rw [hSR₂.2.2.1.1 i x hx2 q hq2, hTrunc M _ l]; simp [hl]
    refine ⟨fun l hl => ?_, fun l hl m hm => ?_⟩
    · have hA1 := d3b_anOn_ampTaylorCoeff isOpen_ball hrε hG1q l 0 (Metric.mem_ball_self hrPt)
      have hA2 := d3b_anOn_ampTaylorCoeff isOpen_ball hrε hG2q l 0 (Metric.mem_ball_self hrPt)
      exact ⟨hA1.congr (hC1_eq l hl).symm, hA2.congr (hC2_eq l hl).symm⟩
    · have hpb : (fun y : Fin 4 → ℂ =>
          ampTaylorCoeff (fun ε => R₁.lift.graph ε i (d3bPointEquiv y) q - R₂.lift.graph ε i (d3bPointEquiv y) q) l) ∈
          k5LocIdeal Finset.univ (ball (0 : Fin 4 → ℂ) rPt) (d + 1) := by
        have h1 := hEng.2.2.1.1 4 6 Finset.univ S6 (ball 0 rPt) U6s
          (fun y => Fin.append y q) (d + 1) _ isOpen_ball hU6s_open
          (fun k => Fin.addCases (m := 4) (n := 2) (fun a => fun y _ => by simpa [Fin.append_left] using d3b_an_proj a y)
            (fun b => fun _ _ => by simp [Fin.append_right]; exact analyticAt_const) k)
          (fun y hy => ⟨fun k => by
              simp only [Fin.append_left]
              exact lt_of_le_of_lt (norm_le_pi_norm y k) (by simpa [Metric.mem_ball] using hy),
            by simpa [d3b_append_4] using hq0,
            by simpa [d3b_append_5] using hq1⟩)
          (fun y _ hy0 k hk => by
            have hklt : (k : ℕ) < 4 := by fin_cases k <;> first | decide | simp [S6] at hk
            have hkeq : k = Fin.castAdd 2 ⟨k.val, hklt⟩ := Fin.ext rfl
            rw [hkeq, Fin.append_left]; exact hy0 _ (Finset.mem_univ _))
          (hM l hl)
        refine (hId 4 Finset.univ (ball 0 rPt) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ h1 fun y _ => ?_
        congr 1; funext ε
        have hq4 : (![Fin.append y q 4, Fin.append y q 5] : K5Dir) = q := by
          ext s; fin_cases s <;> simp [d3b_append_4, d3b_append_5]
        have hx4 : (fun idx : Index => Fin.append y q (Fin.castAdd 2 (finProdFinEquiv idx))) = d3bPointEquiv y := by
          ext idx; rw [Fin.append_left]; rfl
        simp only [G₁, G₂, hq4, hx4]
      have hvan4 := hCalc.2.2.2.2.2.2 4 Finset.univ (ball 0 rPt) isOpen_ball d _ hpb 0
        (Metric.mem_ball_self hrPt) (fun _ _ => rfl) m hm
      -- Transfer `iteratedFDeriv ℂ m _ 0 = 0` from `Fin 4 → ℂ` to `MPt` via `d3bPointEquiv`!
      rw [((hC1_eq l hl).iteratedFDeriv ℂ m).eq_of_nhds, ((hC2_eq l hl).iteratedFDeriv ℂ m).eq_of_nhds]
      have hAn1 : AnalyticAt ℂ (fun x => ampTaylorCoeff (fun ε => R₁.lift.graph ε i x q) l) 0 :=
        d3b_anOn_ampTaylorCoeff isOpen_ball hrε hG1q l 0 (Metric.mem_ball_self hrPt)
      have hAn2 : AnalyticAt ℂ (fun x => ampTaylorCoeff (fun ε => R₂.lift.graph ε i x q) l) 0 :=
        d3b_anOn_ampTaylorCoeff isOpen_ball hrε hG2q l 0 (Metric.mem_ball_self hrPt)
      have hsub_eq : (fun x => ampTaylorCoeff (fun ε => R₁.lift.graph ε i x q - R₂.lift.graph ε i x q) l) =ᶠ[𝓝 (0 : MPt)]
          (fun x => ampTaylorCoeff (fun ε => R₁.lift.graph ε i x q) l -
            ampTaylorCoeff (fun ε => R₂.lift.graph ε i x q) l) := by
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrPt)] with x hx
        exact d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
          (d3b_an_slice_fst (hG1q (0, x) ⟨Metric.mem_ball_self hrε, hx⟩))
          (d3b_an_slice_fst (hG2q (0, x) ⟨Metric.mem_ball_self hrε, hx⟩)) l
      have hcomp0 : iteratedFDeriv ℂ m
          ((fun x => ampTaylorCoeff (fun ε => R₁.lift.graph ε i x q - R₂.lift.graph ε i x q) l) ∘
            d3bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap) 0 = 0 := hvan4
      rw [d3b_iteratedFDeriv_comp_clm d3bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap
        (by simpa [map_zero] using (d3b_an_sub hAn1 hAn2).congr hsub_eq.symm) m] at hcomp0
      have hsub0 : iteratedFDeriv ℂ m
          (fun x => ampTaylorCoeff (fun ε => R₁.lift.graph ε i x q - R₂.lift.graph ε i x q) l) 0 = 0 := by
        ext v
        have h1 := congrArg (fun T : ContinuousMultilinearMap ℂ (fun _ : Fin m => Fin 4 → ℂ) ℂ =>
          T (fun s => d3bPointEquiv.symm (v s))) hcomp0
        simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply] using h1
      rw [(hsub_eq.iteratedFDeriv ℂ m).eq_of_nhds] at hsub0
      change iteratedFDeriv ℂ m
        ((fun x => ampTaylorCoeff (fun ε => R₁.lift.graph ε i x q) l) -
          (fun x => ampTaylorCoeff (fun ε => R₂.lift.graph ε i x q) l)) 0 = 0 at hsub0
      rw [iteratedFDeriv_sub_apply (hAn1.contDiffAt.of_le le_top) (hAn2.contDiffAt.of_le le_top)] at hsub0
      exact sub_eq_zero.mp hsub0

/-! ## Section 2: Curvature/Riemann-jet engine + Clause 2 (Graph + Density → Metrics, Curvature, Free Records) -/



theorem S_5_9_stage_graph_prefix_v1_v1
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hSD : T_6_jet_coeff_spatial_deriv)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    (hCirc : T_6_jet_amp_coeff_circle) :
    T_5_9_stage_graph_prefix_v1 :=
  d3b_clause1_contact_to_graph hCalc hEng hId hSD hTrunc hRing hBasic hCirc

end ProjectiveTwistorEinsteinGerms.Cards

end
