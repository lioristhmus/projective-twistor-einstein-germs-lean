module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_cauchy_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normal_ideal_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_jet_ode_implicit_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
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

/-! ## Section 4: Clause 4 — Scalar Graph + AuxMetric + Density + Transverse Slice → Cauchy State -/

/-- Standalone invertibility of the 4×4 `y`-Jacobian in the chart-`i` transverse ray-origin slice. -/
private theorem d3b_cauchy_jac_det (i : K5Chart) (z : P9Pt) (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hA_mulVec : ∀ v : Fin 4 → ℂ,
      A.mulVec v = ![v (finProdFinEquiv (p1Hat i.2, p1Hat i.1)) + z 4 * v (finProdFinEquiv (p1Hat i.2, p1Other i.1)),
        v (finProdFinEquiv (p1Other i.2, p1Hat i.1)) + z 4 * v (finProdFinEquiv (p1Other i.2, p1Other i.1)),
        -v (finProdFinEquiv (p1Hat i.2, p1Other i.1)) - z 2 * v (finProdFinEquiv (p1Other i.2, p1Other i.1)),
        v (finProdFinEquiv (p1Other i.2, p1Other i.1))]) :
    A.det ≠ 0 := by
  let B : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun k r =>
    ft2Coord i
      (if r = 0 then 1 else if r = 2 then z 4 else if r = 3 then z 2 * z 4 else 0)
      (if r = 1 then 1 else if r = 3 then -z 4 else 0)
      (if r = 2 then -1 else if r = 3 then -z 2 else 0)
      (if r = 3 then 1 else 0) (finProdFinEquiv.symm k)
  have hft1 : ∀ a b c d : ℂ, ft2Coord i a b c d (p1Hat i.2, p1Hat i.1) = a := by
    intro a b c d; rcases i with ⟨i1, i2⟩; cases i1 <;> cases i2 <;> simp [ft2Coord, p1Hat]
  have hft2 : ∀ a b c d : ℂ, ft2Coord i a b c d (p1Other i.2, p1Hat i.1) = b := by
    intro a b c d; rcases i with ⟨i1, i2⟩; cases i1 <;> cases i2 <;> simp [ft2Coord, p1Hat, p1Other]
  have hft3 : ∀ a b c d : ℂ, ft2Coord i a b c d (p1Hat i.2, p1Other i.1) = c := by
    intro a b c d; rcases i with ⟨i1, i2⟩; cases i1 <;> cases i2 <;> simp [ft2Coord, p1Hat, p1Other]
  have hft4 : ∀ a b c d : ℂ, ft2Coord i a b c d (p1Other i.2, p1Other i.1) = d := by
    intro a b c d; rcases i with ⟨i1, i2⟩; cases i1 <;> cases i2 <;> simp [ft2Coord, p1Hat, p1Other]
  have hB : ∀ idx (r : Fin 4), B (finProdFinEquiv idx) r =
      ft2Coord i
        (if r = 0 then 1 else if r = 2 then z 4 else if r = 3 then z 2 * z 4 else 0)
        (if r = 1 then 1 else if r = 3 then -z 4 else 0)
        (if r = 2 then -1 else if r = 3 then -z 2 else 0)
        (if r = 3 then 1 else 0) idx := fun idx r => by
    simp [B]
  have hAB : A * B = 1 := by
    ext a r
    have hcol : (A * B) a r = A.mulVec (fun k => B k r) a := rfl
    rw [hcol, hA_mulVec]
    fin_cases a <;> fin_cases r <;>
      (simp [hB, hft1, hft2, hft3, hft4]; try ring)
  exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse hAB)

/-- Opaque-variable `jetTrunc` linear combination equality over `Index`. -/
private theorem d3b_jetTrunc_idx_sum_mul_eq
    (hRing : T_6_jet_trunc_ring_hom) {M : ℕ}
    (c v w : Index → ℂ → ℂ)
    (hc : ∀ a, AnalyticAt ℂ (c a) 0)
    (hv : ∀ a, AnalyticAt ℂ (v a) 0)
    (hw : ∀ a, AnalyticAt ℂ (w a) 0)
    (hvw : ∀ a, jetTrunc M (v a) = jetTrunc M (w a)) :
    jetTrunc M (fun ε => ∑ a : Index, c a ε * v a ε) =
      jetTrunc M (fun ε => ∑ a : Index, c a ε * w a ε) := by
  have hjt_sum : ∀ (s : Finset Index) (f : Index → ℂ → ℂ), (∀ i ∈ s, AnalyticAt ℂ (f i) 0) →
      jetTrunc M (fun ε => ∑ i ∈ s, f i ε) = ∑ i ∈ s, jetTrunc M (f i) := by
    intro s f hf; classical
    induction s using Finset.induction with
    | empty => simpa using (hRing M (fun _ => 0) (fun _ => 0) analyticAt_const analyticAt_const).2.2 0
    | @insert x t hx ih =>
      have heq : (fun ε => ∑ i ∈ insert x t, f i ε) = fun ε => f x ε + ∑ i ∈ t, f i ε :=
        funext fun ε => Finset.sum_insert hx
      rw [heq, Finset.sum_insert hx,
        (hRing M _ _ (hf x (Finset.mem_insert_self x t))
          (d3b_an_finset_sum t _ fun i hi => hf i (Finset.mem_insert_of_mem hi))).1,
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
  rw [hjt_sum Finset.univ (fun a ε => c a ε * v a ε) (fun a _ => d3b_an_mul (hc a) (hv a)),
    hjt_sum Finset.univ (fun a ε => c a ε * w a ε) (fun a _ => d3b_an_mul (hc a) (hw a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(hRing M _ _ (hc a) (hv a)).2.1, (hRing M _ _ (hc a) (hw a)).2.1, hvw a]

/-- Single-stage proof that `C.cauchy i z 1 = jetTrunc M (fun ε => V (ε, z))` without `if is1`
branching or `Matrix.inv` unfolding. -/
private theorem d3b_clause4_eval_cauchy1_one
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {M : ℕ} (C : GenerationStage M) (R : SourceStageReadout)
    (rε rPt R_box r_d rε' : ℝ)
    (hrε : 0 < rε) (hr_d : 0 < r_d) (hrε' : 0 < rε')
    (hrPt_s_le : r_d / 2 ≤ rPt) (hrε'_le_d : rε' ≤ r_d)
    (hFC : IsFiniteContactStage C) (hSR : IsSourceStageReadout C R) (hAn : IsAnalyticSourceReadout C R)
    (i : K5Chart) (z : P9Pt) (hzCh : z ∈ C.chart i) (hzRay0 : (0 : ℂ) ∈ R.rayDomain i z)
    (hDir0 : R.lift.rayDir 0 i z 0 = (z 2, z 4)) (hz2 : ‖z 2‖ < R_box) (hz4 : ‖z 4‖ < R_box)
    (y : ℂ × P9Pt → Fin 4 → ℂ) (hy_def : ∀ ε, d3bPointEquiv (y (ε, z)) = R.lift.rayPoint ε i z 0)
    (hy_an : ∀ k : Fin 4, AnalyticAt ℂ (fun ε => y (ε, z) k) 0)
    (hy_ball : ∀ ε ∈ ball (0 : ℂ) rε', y (ε, z) ∈ ball (0 : Fin 4 → ℂ) (r_d / 2))
    (hAux : ∀ a b : Index, AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R.lift.auxMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt))
    (hAuxDet : ∀ u ∈ ball (0 : ℂ) r_d ×ˢ ball (0 : Fin 4 → ℂ) r_d, ((R.lift.auxMetric u.1 (d3bPointEquiv u.2))ᵀ).det ≠ 0)
    (hDAn : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R.lift.density u.1 (d3bPointEquiv u.2)) (ball 0 rε' ×ˢ ball 0 (r_d / 2)))
    (G : ℂ × (Fin 6 → ℂ) → ℂ)
    (hG_eq : ∀ u, G u = R.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5])
    (hG_an : AnalyticOnNhd ℂ G (ball 0 rε' ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < r_d / 2) ∧ ‖w 4‖ < R_box ∧ ‖w 5‖ < R_box}))
    (dσ : Index → ℂ × (Fin 4 → ℂ) → ℂ)
    (hdσ_eq : ∀ a u, dσ a u = k5PD (finProdFinEquiv a) (fun w => R.lift.density u.1 (d3bPointEquiv w)) u.2)
    (hdσ_an : ∀ a, AnalyticAt ℂ (fun ε => dσ a (ε, y (ε, z))) 0)
    (invAT : Index → Index → ℂ × (Fin 4 → ℂ) → ℂ)
    (hinvAT_eq : ∀ a b u, invAT a b u = ((R.lift.auxMetric u.1 (d3bPointEquiv u.2))ᵀ)⁻¹ a b)
    (hinvAT_an : ∀ a b, AnalyticAt ℂ (fun ε => invAT a b (ε, y (ε, z))) 0)
    (dG : Index → ℂ × (Fin 6 → ℂ) → ℂ)
    (hdG_eq : ∀ b u, dG b u = k5PD (Fin.castAdd 2 (finProdFinEquiv b)) (fun w => G (u.1, w)) u.2)
    (hdG_anOn : ∀ b, AnalyticOnNhd ℂ (dG b) (ball 0 rε' ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < r_d / 2) ∧ ‖w 4‖ < R_box ∧ ‖w 5‖ < R_box}))
    (hdG_an : ∀ b, AnalyticAt ℂ (fun ε => dG b (ε, Fin.append (y (ε, z)) ![z 2, z 4])) 0)
    (hRepDir1 : ∀ (Φ : ℂ × K5Dir → ℂ), AnalyticAt ℂ Φ (0, ![z 2, z 4]) →
      jetTrunc M (fun ε => Φ (ε, ![(R.lift.rayDir ε i z 0).1, (R.lift.rayDir ε i z 0).2])) =
      jetTrunc M (fun ε => Φ (ε, ![z 2, z 4]))) :
    C.cauchy i z 1 = jetTrunc M (fun ε =>
      ∑ a : Index, dσ a (ε, y (ε, z)) *
        ∑ b : Index, invAT a b (ε, y (ε, z)) * dG b (ε, Fin.append (y (ε, z)) ![z 2, z 4])) := by
  let U6s : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < r_d / 2) ∧ ‖w 4‖ < R_box ∧ ‖w 5‖ < R_box}
  have hjt_congr : ∀ {f1 f2 : ℂ → ℂ}, f1 =ᶠ[𝓝 (0 : ℂ)] f2 → jetTrunc M f1 = jetTrunc M f2 := by
    intro f1 f2 hf; apply (hBasic M).2.2.2.2.2; intro l hl
    rw [hTrunc M _ l, hTrunc M _ l]; simp only [hl, ↓reduceIte]; exact d3b_ampTaylorCoeff_congr_eq hf l
  have hEv_all : ∀ᶠ q : ℂ × ℂ in 𝓝 ((0 : ℂ), (0 : ℂ)), ∀ c : Index, AnalyticAt ℂ (fun u : ℂ × ℂ => R.lift.rayPoint u.1 i z u.2 c) q :=
    Filter.eventually_all.mpr fun c => ((hAn.2.2.2.1 i z (Or.inl hzCh) 0 hzRay0).1 c).eventually_analyticAt
  obtain ⟨η, hη, hη_ok⟩ := Metric.eventually_nhds_iff.mp hEv_all
  have hvel_an : ∀ b : Index, AnalyticAt ℂ (fun ε => deriv (R.lift.rayPoint ε i z) 0 b) 0 := by
    intro b
    have hAnOn : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 1 → ℂ) => R.lift.rayPoint u.1 i z (u.2 0) b) (ball 0 η ×ˢ ball 0 η) := fun u hu =>
      d3b_an_comp_of (analyticAt_fst.prod (d3b_an_comp_of analyticAt_snd (d3b_an_proj 0 u.2)))
        (hη_ok (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hu.1, lt_of_le_of_lt (by simpa [dist_zero_right] using norm_le_pi_norm u.2 0) (Metric.mem_ball.mp hu.2)⟩) b)
    have hpd : AnalyticAt ℂ (fun ε => k5PD (0 : Fin 1) (fun v : Fin 1 → ℂ => R.lift.rayPoint ε i z (v 0) b) 0) 0 :=
      d3b_an_slice_fst (d3b_an_k5PD_joint isOpen_ball hη hAnOn 0 (0, 0) ⟨Metric.mem_ball_self hη, Metric.mem_ball_self hη⟩)
    refine hpd.congr (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hη)) fun ε hε => ?_)
    have hAc : ∀ c : Index, AnalyticAt ℂ (fun t => R.lift.rayPoint ε i z t c) 0 := fun c =>
      d3b_an_slice_snd (hη_ok (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hε, by simpa using hη⟩) c)
    have hfd := ((hAc b).differentiableAt.hasDerivAt.hasFDerivAt.comp (0 : Fin 1 → ℂ)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)).hasFDerivAt).fderiv
    have hk5 : k5PD (0 : Fin 1) (fun v : Fin 1 → ℂ => R.lift.rayPoint ε i z (v 0) b) 0 = deriv (fun t => R.lift.rayPoint ε i z t b) 0 := by
      change fderiv ℂ ((fun t => R.lift.rayPoint ε i z t b) ∘ ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)) (0 : Fin 1 → ℂ) (Pi.single 0 1) = _
      rw [hfd]; simp
    have hpi : HasDerivAt (fun t => R.lift.rayPoint ε i z t b) (deriv (R.lift.rayPoint ε i z) 0 b) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).hasFDerivAt.comp_hasDerivAt 0
        (differentiableAt_pi.mpr fun c => (hAc c).differentiableAt).hasDerivAt
    exact hk5.trans hpi.deriv
  have hDir_an : AnalyticAt ℂ (fun ε => (![(R.lift.rayDir ε i z 0).1, (R.lift.rayDir ε i z 0).2] : K5Dir)) 0 := by
    have hrd : AnalyticAt ℂ (fun ε => R.lift.rayDir ε i z 0) 0 :=
      d3b_an_slice_fst (hAn.2.2.2.1 i z (Or.inl hzCh) 0 hzRay0).2.1
    refine d3b_an_pi fun s => ?_
    fin_cases s
    · change AnalyticAt ℂ (fun ε => (R.lift.rayDir ε i z 0).1) 0
      exact d3b_an_comp_of hrd analyticAt_fst
    · change AnalyticAt ℂ (fun ε => (R.lift.rayDir ε i z 0).2) 0
      exact d3b_an_comp_of hrd analyticAt_snd
  have hvel_jt : ∀ a : Index,
      jetTrunc M (fun ε => deriv (R.lift.rayPoint ε i z) 0 a) =
        jetTrunc M (fun ε => ∑ b : Index, invAT a b (ε, y (ε, z)) * dG b (ε, Fin.append (y (ε, z)) ![z 2, z 4])) := by
    have hrow_jt : ∀ b : Index,
        jetTrunc M (fun ε => ∑ c : Index, (R.lift.auxMetric ε (R.lift.rayPoint ε i z 0))ᵀ b c *
            deriv (R.lift.rayPoint ε i z) 0 c) =
          jetTrunc M (fun ε => dG b (ε, Fin.append (y (ε, z)) ![z 2, z 4])) := by
      intro b
      have hray := (hSR.2.2.1.2.2.2.2.2 i i z (by rw [(hFC.2.2.1 i).1]; exact hzCh)).2.2.2.1 0 hzRay0 (Pi.single b (1 : ℂ))
      have hmp : ∀ (A : Matrix Index Index ℂ) (u : MPt),
          metricPair A u (Pi.single b (1 : ℂ)) = ∑ c : Index, Aᵀ b c * u c := by
        intro A u; simp [metricPair, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.single_apply, mul_comm]
      simp_rw [hmp] at hray; rw [hray]
      let Ψ : ℂ × K5Dir → ℂ := fun p => dG b (p.1, Fin.append (y (p.1, z)) p.2)
      have hΨ_an : AnalyticAt ℂ Ψ (0, ![z 2, z 4]) := by
        have hmapΨ : AnalyticAt ℂ (fun p : ℂ × K5Dir => (p.1, Fin.append (y (p.1, z)) p.2)) (0, ![z 2, z 4]) :=
          analyticAt_fst.prod (d3b_an_pi fun k => Fin.addCases (m := 4) (n := 2)
            (fun a => by simp only [Fin.append_left]; exact d3b_an_comp_of (f := fun p : ℂ × K5Dir => p.1) (analyticAt_fst (p := ((0 : ℂ), (![z 2, z 4] : K5Dir)))) (hy_an a))
            (fun s => by simp only [Fin.append_right]; exact d3b_an_comp_of (f := fun p : ℂ × K5Dir => p.2) (analyticAt_snd (p := ((0 : ℂ), (![z 2, z 4] : K5Dir)))) (d3b_an_proj s _)) k)
        have h0mem : (0, Fin.append (y (0, z)) ![z 2, z 4]) ∈ ball (0 : ℂ) rε' ×ˢ U6s :=
          ⟨Metric.mem_ball_self hrε',
            fun k => by simp only [Fin.append_left]; exact lt_of_le_of_lt (norm_le_pi_norm (y (0, z)) k) (by simpa [Metric.mem_ball] using hy_ball 0 (Metric.mem_ball_self hrε')),
            by simp only [d3b_append_4, Matrix.cons_val_zero]; exact hz2,
            by simp only [d3b_append_5, Matrix.cons_val_one, Matrix.cons_val_zero]; exact hz4⟩
        exact d3b_an_comp_of (f := fun p : ℂ × K5Dir => (p.1, Fin.append (y (p.1, z)) p.2)) hmapΨ (hdG_anOn b _ h0mem)
      have hrep := hRepDir1 Ψ hΨ_an
      have hΨ_eq : (fun ε => fderiv ℂ (fun w => R.lift.graph ε i w ![(R.lift.rayDir ε i z 0).1, (R.lift.rayDir ε i z 0).2])
          (R.lift.rayPoint ε i z 0) (Pi.single b 1)) =ᶠ[𝓝 (0 : ℂ)]
          (fun ε => Ψ (ε, ![(R.lift.rayDir ε i z 0).1, (R.lift.rayDir ε i z 0).2])) := by
        have hq_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ‖(R.lift.rayDir ε i z 0).1‖ < R_box ∧ ‖(R.lift.rayDir ε i z 0).2‖ < R_box := by
          have hq0 : (![z 2, z 4] : K5Dir) ∈ {q : K5Dir | ‖q 0‖ < R_box ∧ ‖q 1‖ < R_box} := ⟨hz2, hz4⟩
          have hqO : IsOpen {q : K5Dir | ‖q 0‖ < R_box ∧ ‖q 1‖ < R_box} :=
            (isOpen_lt (continuous_norm.comp (continuous_apply (0 : Fin 2))) continuous_const).inter
              (isOpen_lt (continuous_norm.comp (continuous_apply (1 : Fin 2))) continuous_const)
          exact Filter.Eventually.mono (hDir_an.continuousAt.preimage_mem_nhds (by rw [show (![(R.lift.rayDir 0 i z 0).1, (R.lift.rayDir 0 i z 0).2] : K5Dir) = ![z 2, z 4] by ext s; fin_cases s <;> simp [hDir0]]; exact hqO.mem_nhds hq0)) fun ε hε => hε
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrε'), hq_ev] with ε hε hqb
        let q0 : K5Dir := ![(R.lift.rayDir ε i z 0).1, (R.lift.rayDir ε i z 0).2]
        let x0 : MPt := R.lift.rayPoint ε i z 0
        have hx0_ball : y (ε, z) ∈ ball (0 : Fin 4 → ℂ) (r_d / 2) := hy_ball ε hε
        have hw0 : Fin.append (y (ε, z)) q0 ∈ U6s :=
          ⟨fun k => by simp only [Fin.append_left]; exact lt_of_le_of_lt (norm_le_pi_norm (y (ε, z)) k) (by simpa [Metric.mem_ball] using hx0_ball),
           by simp only [d3b_append_4]; exact hqb.1, by simp only [d3b_append_5]; exact hqb.2⟩
        let L : MPt →L[ℂ] (Fin 6 → ℂ) := ContinuousLinearMap.pi fun k =>
          Fin.addCases (m := 4) (n := 2) (fun a => ContinuousLinearMap.proj (R := ℂ) (finProdFinEquiv.symm a)) (fun _ => 0) k
        let c0 : Fin 6 → ℂ := Fin.append (0 : Fin 4 → ℂ) q0
        have hL4 : ∀ w : MPt, L w 4 = 0 := fun w => by
          change (Fin.addCases (m := 4) (n := 2) (motive := fun _ => MPt →L[ℂ] ℂ)
            (fun a => ContinuousLinearMap.proj (R := ℂ) (finProdFinEquiv.symm a)) (fun _ => (0 : MPt →L[ℂ] ℂ)) (Fin.natAdd 4 0)) w = 0
          rw [Fin.addCases_right]; rfl
        have hL5 : ∀ w : MPt, L w 5 = 0 := fun w => by
          change (Fin.addCases (m := 4) (n := 2) (motive := fun _ => MPt →L[ℂ] ℂ)
            (fun a => ContinuousLinearMap.proj (R := ℂ) (finProdFinEquiv.symm a)) (fun _ => (0 : MPt →L[ℂ] ℂ)) (Fin.natAdd 4 1)) w = 0
          rw [Fin.addCases_right]; rfl
        have hcomp : (fun w : MPt => R.lift.graph ε i w q0) = (fun u : Fin 6 → ℂ => G (ε, u)) ∘ (fun w : MPt => L w + c0) := by
          funext w; simp only [Function.comp_apply, hG_eq]
          have hpt : (fun idx : Index => (L w + c0) (Fin.castAdd 2 (finProdFinEquiv idx))) = w := by
            ext idx; simp [L, c0, Fin.append_left]
          have hq : (![(L w + c0) 4, (L w + c0) 5] : K5Dir) = q0 := by
            ext s; fin_cases s
            · change L w 4 + c0 4 = q0 0; rw [hL4 w, zero_add]; exact d3b_append_4 _ q0
            · change L w 5 + c0 5 = q0 1; rw [hL5 w, zero_add]; exact d3b_append_5 _ q0
          rw [hpt, hq]
        have hval : L x0 + c0 = Fin.append (y (ε, z)) q0 := by
          ext k; refine Fin.addCases (m := 4) (n := 2) (fun a => ?_) (fun s => ?_) k
          · simp only [Pi.add_apply, L, ContinuousLinearMap.pi_apply, Fin.addCases_left, ContinuousLinearMap.proj_apply,
              c0, Fin.append_left, Pi.zero_apply, add_zero, x0, ← hy_def ε]
            simp [d3bPointEquiv, d3bToPoint]
          · simp only [Pi.add_apply, L, ContinuousLinearMap.pi_apply, Fin.addCases_right,
              zero_apply, zero_add, c0, Fin.append_right]
        have hGdiff : DifferentiableAt ℂ (fun u => G (ε, u)) (L x0 + c0) := by
          rw [hval]; exact (d3b_an_slice_snd (hG_an (ε, Fin.append (y (ε, z)) q0) ⟨hε, hw0⟩)).differentiableAt
        have hfd := (hGdiff.hasFDerivAt.comp x0 (L.hasFDerivAt.add_const c0)).fderiv
        rw [hcomp, hfd]; simp only [ContinuousLinearMap.comp_apply]
        have hLb : L (Pi.single b (1 : ℂ)) = Pi.single (Fin.castAdd 2 (finProdFinEquiv b)) (1 : ℂ) := by
          ext k; refine Fin.addCases (m := 4) (n := 2) (fun a => ?_) (fun s => ?_) k
          · simp only [L, ContinuousLinearMap.pi_apply, Fin.addCases_left, ContinuousLinearMap.proj_apply]
            by_cases h : a = finProdFinEquiv b
            · subst h; simp
            · rw [Pi.single_eq_of_ne (fun he => h (by simpa using congrArg finProdFinEquiv he)),
                Pi.single_eq_of_ne (fun he => h (Fin.ext (by simpa using congrArg Fin.val he)))]
          · simp only [L, ContinuousLinearMap.pi_apply, Fin.addCases_right, zero_apply]
            rw [Pi.single_eq_of_ne (by intro h; have hv := congrArg Fin.val h; simp at hv; omega)]
        dsimp only [Ψ]; rw [hval, hLb, hdG_eq]; rfl
      rw [hjt_congr hΨ_eq, hrep]
    intro a
    have hA_AT : ∀ b c : Index, AnalyticAt ℂ (fun ε => (R.lift.auxMetric ε (R.lift.rayPoint ε i z 0))ᵀ b c) 0 := fun b c =>
      (d3b_an_comp_of (analyticAt_id.prod (d3b_an_pi hy_an))
        (hAux c b (0, y (0, z)) ⟨Metric.mem_ball_self hrε, Metric.ball_subset_ball hrPt_s_le (hy_ball 0 (Metric.mem_ball_self hrε'))⟩)).congr
        (Eventually.of_forall fun ε => by simp [hy_def])
    have hcancel : (fun ε => deriv (R.lift.rayPoint ε i z) 0 a) =ᶠ[𝓝 (0 : ℂ)]
        (fun ε => ∑ b : Index, invAT a b (ε, y (ε, z)) *
          ∑ c : Index, (R.lift.auxMetric ε (R.lift.rayPoint ε i z 0))ᵀ b c * deriv (R.lift.rayPoint ε i z) 0 c) := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrε')] with ε hε
      have hdet := hAuxDet (ε, y (ε, z)) ⟨Metric.ball_subset_ball hrε'_le_d hε,
        Metric.ball_subset_ball (le_of_lt (half_lt_self hr_d)) (hy_ball ε hε)⟩
      have hmat : ∀ (A : Matrix Index Index ℂ) (v : Index → ℂ), A.det ≠ 0 →
          v a = ∑ b : Index, A⁻¹ a b * ∑ c : Index, A b c * v c := fun A v hA => by
        have h1 := congrFun (Matrix.mulVec_mulVec v A⁻¹ A) a
        rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec] at h1
        simpa [Matrix.mulVec, dotProduct] using h1.symm
      simpa [hinvAT_eq, hy_def] using hmat ((R.lift.auxMetric ε (R.lift.rayPoint ε i z 0))ᵀ) (deriv (R.lift.rayPoint ε i z) 0) (by simpa [hy_def] using hdet)
    rw [hjt_congr hcancel]
    exact d3b_jetTrunc_idx_sum_mul_eq hRing (fun b ε => invAT a b (ε, y (ε, z)))
      (fun b ε => ∑ c : Index, (R.lift.auxMetric ε (R.lift.rayPoint ε i z 0))ᵀ b c * deriv (R.lift.rayPoint ε i z) 0 c)
      (fun b ε => dG b (ε, Fin.append (y (ε, z)) ![z 2, z 4]))
      (fun b => hinvAT_an a b)
      (fun b => d3b_an_finset_sum Finset.univ _ fun c _ => d3b_an_mul (hA_AT b c) (hvel_an c))
      hdG_an hrow_jt
  rw [hSR.2.2.1.2.2.2.2.1 i z hzCh 1]
  have hchain : (fun ε => deriv (fun t => R.lift.density ε (R.lift.rayPoint ε i z t)) 0) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => ∑ a : Index, dσ a (ε, y (ε, z)) * deriv (R.lift.rayPoint ε i z) 0 a) := by
    have hray_t : ∀ᶠ ε : ℂ in 𝓝 (0 : ℂ), ∀ b : Index, AnalyticAt ℂ (fun t => R.lift.rayPoint ε i z t b) 0 :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hη)) fun ε hε b =>
        d3b_an_slice_snd (hη_ok (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hε, by simpa using hη⟩) b)
    filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrε'), hray_t] with ε hε hrt
    have hy_symm : d3bPointEquiv.symm (R.lift.rayPoint ε i z 0) = y (ε, z) := by
      rw [← hy_def ε, d3bPointEquiv.symm_apply_apply]
    have hD_raw : AnalyticAt ℂ (fun w : MPt => R.lift.density ε (d3bPointEquiv (d3bPointEquiv.symm w))) (R.lift.rayPoint ε i z 0) :=
      d3b_an_comp_of (f := fun w : MPt => d3bPointEquiv.symm w)
        (d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _)
        (by rw [hy_symm]; exact d3b_an_slice_snd (hDAn (ε, y (ε, z)) ⟨hε, hy_ball ε hε⟩))
    have hD_x : AnalyticAt ℂ (R.lift.density ε) (R.lift.rayPoint ε i z 0) :=
      hD_raw.congr (Eventually.of_forall fun w => by simp)
    have hr_d : HasDerivAt (R.lift.rayPoint ε i z) (deriv (R.lift.rayPoint ε i z) 0) 0 :=
      (differentiableAt_pi.mpr fun b => (hrt b).differentiableAt).hasDerivAt
    change deriv (R.lift.density ε ∘ R.lift.rayPoint ε i z) 0 = _
    rw [(hD_x.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hr_d).deriv]
    have hv_exp : deriv (R.lift.rayPoint ε i z) 0 = ∑ a : Index, deriv (R.lift.rayPoint ε i z) 0 a • Pi.single a (1 : ℂ) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]; congr 1
    have hD_x' : AnalyticAt ℂ (R.lift.density ε) (d3bPointEquiv (y (ε, z))) := by
      rw [hy_def ε]; exact hD_x
    simpa [hdσ_eq, hy_def] using d3b_fderiv_point_eq_k5PD hD_x' a
  have hRHS_an : ∀ a : Index, AnalyticAt ℂ (fun ε => ∑ b : Index, invAT a b (ε, y (ε, z)) * dG b (ε, Fin.append (y (ε, z)) ![z 2, z 4])) 0 :=
    fun a => d3b_an_finset_sum Finset.univ _ fun b _ => d3b_an_mul (hinvAT_an a b) (hdG_an b)
  change jetTrunc M (fun ε => deriv (fun t => R.lift.density ε (R.lift.rayPoint ε i z t)) 0) = _
  rw [hjt_congr hchain]
  exact d3b_jetTrunc_idx_sum_mul_eq hRing (fun a ε => dσ a (ε, y (ε, z)))
    (fun a ε => deriv (R.lift.rayPoint ε i z) 0 a)
    (fun a ε => ∑ b : Index, invAT a b (ε, y (ε, z)) * dG b (ε, Fin.append (y (ε, z)) ![z 2, z 4]))
    hdσ_an hvel_an hRHS_an hvel_jt

private theorem d3b_clause4_step5_eval
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {M d : ℕ} (C₁ C₂ : GenerationStage M) (R₁ R₂ : SourceStageReadout)
    (rε rPt : ℝ) (hrε : 0 < rε)
    (hFC₁ : IsFiniteContactStage C₁) (hFC₂ : IsFiniteContactStage C₂)
    (hSR₁ : IsSourceStageReadout C₁ R₁) (hSR₂ : IsSourceStageReadout C₂ R₂)
    (hAn₁ : IsAnalyticSourceReadout C₁ R₁) (hAn₂ : IsAnalyticSourceReadout C₂ R₂)
    (hAux : ∀ a b : Index,
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₁.lift.auxMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) => R₂.lift.auxMetric u.1 (d3bPointEquiv u.2) a b) (ball 0 rε ×ˢ ball 0 rPt) ∧
      (∀ x ∈ ball (0 : MPt) rPt,
        R₁.lift.auxMetric 0 x a b = FixedTangent.metric a b ∧
        R₂.lift.auxMetric 0 x a b = FixedTangent.metric a b) ∧
      ∀ l ≤ M,
        (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε =>
          R₁.lift.auxMetric ε (d3bPointEquiv y) a b - R₂.lift.auxMetric ε (d3bPointEquiv y) a b) l) ∈
        k5LocIdeal Finset.univ (ball (0 : Fin 4 → ℂ) rPt) (d + M * (M + 1) + M + 1 + 1))
    (hSlice₁ : ∀ i : K5Chart, ∀ z ∈ C₁.chart i,
      R₁.lift.rayPoint 0 i z 0 = ft2RayBase i z ∧
      R₁.lift.rayDir 0 i z 0 = (z 2, z 4) ∧
      jetTrunc M (fun ε => R₁.lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0)
    (hSlice₂ : ∀ i : K5Chart, ∀ z ∈ C₂.chart i,
      R₂.lift.rayPoint 0 i z 0 = ft2RayBase i z ∧
      R₂.lift.rayDir 0 i z 0 = (z 2, z 4) ∧
      jetTrunc M (fun ε => R₂.lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0)
    (hRay0₁ : ∀ i : K5Chart, ∀ z ∈ C₁.chart i, (0 : ℂ) ∈ R₁.rayDomain i z)
    (hRay0₂ : ∀ i : K5Chart, ∀ z ∈ C₂.chart i, (0 : ℂ) ∈ R₂.rayDomain i z)
    (δ' R_tube R_box r_d rε' : ℝ)
    (hr_d : 0 < r_d) (hrε' : 0 < rε')
    (hrPt_s_le : r_d / 2 ≤ rPt)
    (hRtube_box : R_tube < R_box)
    (hrε'_le_d : rε' ≤ r_d) (hrε'_le_rε : rε' ≤ rε)
    (hD1An : AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₁.lift.density q.1 (d3bPointEquiv q.2)) (ball 0 r_d ×ˢ ball 0 r_d))
    (hD2An : AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₂.lift.density q.1 (d3bPointEquiv q.2)) (ball 0 r_d ×ˢ ball 0 r_d))
    (hAuxDet : ∀ q ∈ ball (0 : ℂ) r_d ×ˢ ball (0 : Fin 4 → ℂ) r_d,
      ((R₁.lift.auxMetric q.1 (d3bPointEquiv q.2))ᵀ).det ≠ 0 ∧
      ((R₂.lift.auxMetric q.1 (d3bPointEquiv q.2))ᵀ).det ≠ 0)
    (hTubeSub : ∀ i : K5Chart, k5Tube δ' R_tube ⊆ C₁.chart i ∩ C₂.chart i)
    (hRayAn : ∀ i : K5Chart,
      (∀ b : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => R₁.lift.rayPoint u.1 i u.2 0 b) (ball 0 rε' ×ˢ k5Tube δ' R_tube) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => R₂.lift.rayPoint u.1 i u.2 0 b) (ball 0 rε' ×ˢ k5Tube δ' R_tube)) ∧
      (∀ u ∈ ball (0 : ℂ) rε' ×ˢ k5Tube δ' R_tube,
        ‖R₁.lift.rayPoint u.1 i u.2 0‖ < r_d / 2 ∧ ‖R₂.lift.rayPoint u.1 i u.2 0‖ < r_d / 2))
    (hDenJetId : D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) (r_d / 2)) M (d + M * (M + 1) + M + 1)
      (fun q => R₁.lift.density q.1 (d3bPointEquiv q.2))
      (fun q => R₂.lift.density q.1 (d3bPointEquiv q.2)))
    (hRepDir : ∀ (is1 : Bool) (i : K5Chart) (z : P9Pt), z ∈ k5Tube δ' R_tube →
      ∀ (Φ : ℂ × K5Dir → ℂ), AnalyticAt ℂ Φ (0, ![z 2, z 4]) →
        jetTrunc M (fun ε => Φ (ε, ![(if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).1,
          (if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).2])) =
        jetTrunc M (fun ε => Φ (ε, ![z 2, z 4])))
    (i : K5Chart)
    (hUopen : IsOpen (k5Tube δ' R_tube))
    (hU6s_open : IsOpen {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < r_d / 2) ∧ ‖w 4‖ < R_box ∧ ‖w 5‖ < R_box})
    (hG1_an : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
      R₁.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5])
      (ball 0 rε' ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < r_d / 2) ∧ ‖w 4‖ < R_box ∧ ‖w 5‖ < R_box}))
    (hG2_an : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
      R₂.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5])
      (ball 0 rε' ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < r_d / 2) ∧ ‖w 4‖ < R_box ∧ ‖w 5‖ < R_box}))
    (hG_jet : D3bJetEq ({0, 1, 2, 3} : Finset (Fin 6))
      {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < r_d / 2) ∧ ‖w 4‖ < R_box ∧ ‖w 5‖ < R_box}
      M (d + M * (M + 1) + M + 1)
      (fun u : ℂ × (Fin 6 → ℂ) => R₁.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5])
      (fun u : ℂ × (Fin 6 → ℂ) => R₂.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]))
    (hy_an : ∀ a : Fin 4,
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => d3bPointEquiv.symm (R₁.lift.rayPoint u.1 i u.2 0) a) (ball 0 rε' ×ˢ k5Tube δ' R_tube) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => d3bPointEquiv.symm (R₂.lift.rayPoint u.1 i u.2 0) a) (ball 0 rε' ×ˢ k5Tube δ' R_tube))
    (hy_jet : ∀ a : Fin 4, D3bJetEq ({0, 1, 3} : Finset (Fin 5)) (k5Tube δ' R_tube) M
      ((d + M * (M + 1) + M + 1) - M * (M + 1))
      (fun u : ℂ × P9Pt => d3bPointEquiv.symm (R₁.lift.rayPoint u.1 i u.2 0) a)
      (fun u : ℂ × P9Pt => d3bPointEquiv.symm (R₂.lift.rayPoint u.1 i u.2 0) a)) :
    ∀ s : Fin 2, ∀ l ≤ M,
      (fun z : P9Pt => jetCoeff M (C₁.cauchy i z s - C₂.cauchy i z s) l) ∈
        k5Ideal (k5Tube δ' R_tube) (d + 1) := by
  let D : ℕ := d + M * (M + 1) + M + 1
  let rPt_s : ℝ := r_d / 2
  let U : Set P9Pt := k5Tube δ' R_tube
  let S5 : Finset (Fin 5) := {0, 1, 3}
  let S6 : Finset (Fin 6) := {0, 1, 2, 3}
  let U6s : Set (Fin 6 → ℂ) := {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_box ∧ ‖w 5‖ < R_box}
  let G1 : ℂ × (Fin 6 → ℂ) → ℂ := fun u =>
    R₁.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]
  let G2 : ℂ × (Fin 6 → ℂ) → ℂ := fun u =>
    R₂.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]
  let y₁ : ℂ × P9Pt → (Fin 4 → ℂ) := fun u => d3bPointEquiv.symm (R₁.lift.rayPoint u.1 i u.2 0)
  let y₂ : ℂ × P9Pt → (Fin 4 → ℂ) := fun u => d3bPointEquiv.symm (R₂.lift.rayPoint u.1 i u.2 0)
  -- Step 5: Compute `C.cauchy i z 0` and `C.cauchy i z 1`!
  let D1 : ℕ := min (D - 1) (D - M * (M + 1))
  have hD1_ge : d ≤ D1 - M := by
    have : M * (M + 1) ≥ 0 := Nat.zero_le _
    by_cases hM : M = 0
    · subst hM; simp [D1, D]
    · have hge2 : 1 ≤ M * (M + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hM) (Nat.succ_pos M)
      simp only [D1, D]; omega
  have hD1_le_y : D1 ≤ D - M * (M + 1) := min_le_right _ _
  have hD1_le_D : D1 ≤ D := le_trans hD1_le_y (Nat.sub_le _ _)
  have hD1_le_Dm1 : D1 ≤ D - 1 := min_le_left _ _
  have hy_jet_D1 : ∀ a : Fin 4, D3bJetEq S5 U M D1 (fun u => y₁ u a) (fun u => y₂ u a) := fun a l hl =>
    hCalc.2.2.2.2.1 5 S5 U hUopen _ (Nat.add_le_add_right hD1_le_y 1) (hy_jet a l hl)
  have hy0_zero : ∀ z ∈ U, (∀ s ∈ S5, z s = 0) → ∀ a ∈ (Finset.univ : Finset (Fin 4)), y₁ (0, z) a = 0 := by
    intro z hz hz0 a _
    have h0 : z 0 = 0 := hz0 0 (by decide)
    have h1 : z 1 = 0 := hz0 1 (by decide)
    have h3 : z 3 = 0 := hz0 3 (by decide)
    simp only [y₁, (hSlice₁ i z (hTubeSub i hz).1).1]
    change ft2RayBase i z (finProdFinEquiv.symm a) = 0
    unfold ft2RayBase ft2Coord; simp [h0, h1, h3]
  have hy_in_ball : ∀ u ∈ ball (0 : ℂ) rε' ×ˢ U, y₁ u ∈ ball (0 : Fin 4 → ℂ) rPt_s ∧ y₂ u ∈ ball (0 : Fin 4 → ℂ) rPt_s := by
    intro u hu
    have hbd := (hRayAn i).2 u hu
    exact ⟨by rw [Metric.mem_ball, dist_zero_right]; dsimp only [y₁]; rw [d3bPointEquiv.symm.norm_map]; exact hbd.1,
      by rw [Metric.mem_ball, dist_zero_right]; dsimp only [y₂]; rw [d3bPointEquiv.symm.norm_map]; exact hbd.2⟩
  intro s; fin_cases s
  · change ∀ l ≤ M, (fun z : P9Pt => jetCoeff M (C₁.cauchy i z 0 - C₂.cauchy i z 0) l) ∈ k5Ideal (k5Tube δ' R_tube) (d + 1)
    -- `s = 0`: `C_k.cauchy i z 0 = jetTrunc M (fun ε => R_k.lift.density ε (d3bPointEquiv (y_k (ε, z))))`!
    have hc0_jet := hEng.2.2.1.2 5 4 S5 Finset.univ U (ball 0 rPt_s) rε' M D1 y₁ y₂
      (fun q => R₁.lift.density q.1 (d3bPointEquiv q.2))
      (fun q => R₂.lift.density q.1 (d3bPointEquiv q.2))
      hUopen isOpen_ball hrε' (by omega)
      (fun a => (hy_an a).1) (fun a => (hy_an a).2) hy_in_ball
      (fun z hz => by simp [y₁, y₂, (hSlice₁ i z (hTubeSub i hz).1).1, (hSlice₂ i z (hTubeSub i hz).2).1])
      hy0_zero hy_jet_D1
      (hD1An.mono (prod_mono (Metric.ball_subset_ball hrε'_le_d) (Metric.ball_subset_ball (le_of_lt (half_lt_self hr_d)))))
      (hD2An.mono (prod_mono (Metric.ball_subset_ball hrε'_le_d) (Metric.ball_subset_ball (le_of_lt (half_lt_self hr_d)))))
      (fun l hl => hCalc.2.2.2.2.1 4 Finset.univ (ball 0 rPt_s) isOpen_ball _ (Nat.add_le_add_right hD1_le_D 1) (hDenJetId l hl))
    intro l hl
    have hmono := hCalc.2.2.2.2.1 5 S5 U hUopen _ (Nat.add_le_add_right hD1_ge 1) (hc0_jet l hl)
    refine (hId 5 S5 U hUopen).2.2.2.2.2.2.2.2.2.1 _ _ _ hmono fun z hz => ?_
    have hzCh := hTubeSub i hz
    have h1 := congrArg (fun v => jetCoeff M v l) (hSR₁.2.2.1.2.2.2.2.1 i z hzCh.1 0)
    have h2 := congrArg (fun v => jetCoeff M v l) (hSR₂.2.2.1.2.2.2.2.1 i z hzCh.2 0)
    rw [hTrunc M _ l] at h1 h2; simp only [hl, ↓reduceIte] at h1 h2
    have hsub_jc : ∀ a b : JetAlgebra M, jetCoeff M (a - b) l = jetCoeff M a l - jetCoeff M b l := by
      intro a b; have h := (hBasic M).1 (a - b) b l; rw [sub_add_cancel] at h; linear_combination h.symm
    have hA1 : AnalyticAt ℂ (fun ε => R₁.lift.density ε (R₁.lift.rayPoint ε i z 0)) 0 :=
      (d3b_an_comp_of (analyticAt_id.prod (d3b_an_pi fun a => d3b_an_slice_fst ((hy_an a).1 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))) (hD1An (0, y₁ (0, z)) ⟨Metric.mem_ball_self hr_d, Metric.ball_subset_ball (le_of_lt (half_lt_self hr_d)) (hy_in_ball (0, z) ⟨Metric.mem_ball_self hrε', hz⟩).1⟩)).congr
        (Eventually.of_forall fun ε => by simp)
    have hA2 : AnalyticAt ℂ (fun ε => R₂.lift.density ε (R₂.lift.rayPoint ε i z 0)) 0 :=
      (d3b_an_comp_of (analyticAt_id.prod (d3b_an_pi fun a => d3b_an_slice_fst ((hy_an a).2 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))) (hD2An (0, y₂ (0, z)) ⟨Metric.mem_ball_self hr_d, Metric.ball_subset_ball (le_of_lt (half_lt_self hr_d)) (hy_in_ball (0, z) ⟨Metric.mem_ball_self hrε', hz⟩).2⟩)).congr
        (Eventually.of_forall fun ε => by simp)
    rw [hsub_jc, h1, h2]
    change ampTaylorCoeff (fun ε => R₁.lift.density ε (d3bPointEquiv (y₁ (ε, z))) - R₂.lift.density ε (d3bPointEquiv (y₂ (ε, z)))) l =
      ampTaylorCoeff (fun ε => R₁.lift.density ε (R₁.lift.rayPoint ε i z 0)) l -
      ampTaylorCoeff (fun ε => R₂.lift.density ε (R₂.lift.rayPoint ε i z 0)) l
    simpa [y₁, y₂] using d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1 hA2 l
  · change ∀ l ≤ M, (fun z : P9Pt => jetCoeff M (C₁.cauchy i z 1 - C₂.cauchy i z 1) l) ∈ k5Ideal (k5Tube δ' R_tube) (d + 1)
    -- `s = 1`: `C_k.cauchy i z 1 = jetTrunc M (fun ε => ∑ a b, ∂_a σ_k(y_k) * ((A_kᵀ)⁻¹)_{ab} * ∂_b G_k(y_k, ![z 2, z 4]))`!
    let U4s : Set (Fin 4 → ℂ) := ball 0 rPt_s
    let dσ1 : Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a q =>
      k5PD (finProdFinEquiv a) (fun y => R₁.lift.density q.1 (d3bPointEquiv y)) q.2
    let dσ2 : Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a q =>
      k5PD (finProdFinEquiv a) (fun y => R₂.lift.density q.1 (d3bPointEquiv y)) q.2
    let invAT1 : Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a b q =>
      ((R₁.lift.auxMetric q.1 (d3bPointEquiv q.2))ᵀ)⁻¹ a b
    let invAT2 : Index → Index → ℂ × (Fin 4 → ℂ) → ℂ := fun a b q =>
      ((R₂.lift.auxMetric q.1 (d3bPointEquiv q.2))ᵀ)⁻¹ a b
    let dG1 : Index → ℂ × (Fin 6 → ℂ) → ℂ := fun b u =>
      k5PD (Fin.castAdd 2 (finProdFinEquiv b)) (fun w => G1 (u.1, w)) u.2
    let dG2 : Index → ℂ × (Fin 6 → ℂ) → ℂ := fun b u =>
      k5PD (Fin.castAdd 2 (finProdFinEquiv b)) (fun w => G2 (u.1, w)) u.2
    let w6_1 : ℂ × P9Pt → (Fin 6 → ℂ) := fun u => Fin.append (y₁ u) ![u.2 2, u.2 4]
    let w6_2 : ℂ × P9Pt → (Fin 6 → ℂ) := fun u => Fin.append (y₂ u) ![u.2 2, u.2 4]
    let V1 : ℂ × P9Pt → ℂ := fun u =>
      ∑ a : Index, dσ1 a (u.1, y₁ u) * ∑ b : Index, invAT1 a b (u.1, y₁ u) * dG1 b (u.1, w6_1 u)
    let V2 : ℂ × P9Pt → ℂ := fun u =>
      ∑ a : Index, dσ2 a (u.1, y₂ u) * ∑ b : Index, invAT2 a b (u.1, y₂ u) * dG2 b (u.1, w6_2 u)
    have hD1An_s := hD1An.mono (prod_mono (Metric.ball_subset_ball hrε'_le_d) (Metric.ball_subset_ball (le_of_lt (half_lt_self hr_d))))
    have hD2An_s := hD2An.mono (prod_mono (Metric.ball_subset_ball hrε'_le_d) (Metric.ball_subset_ball (le_of_lt (half_lt_self hr_d))))
    have hdσ_an : ∀ a : Index, AnalyticOnNhd ℂ (dσ1 a) (ball 0 rε' ×ˢ U4s) ∧ AnalyticOnNhd ℂ (dσ2 a) (ball 0 rε' ×ˢ U4s) :=
      fun a => ⟨d3b_an_k5PD_joint isOpen_ball hrε' hD1An_s _, d3b_an_k5PD_joint isOpen_ball hrε' hD2An_s _⟩
    have hdσ_jet : ∀ a : Index, D3bJetEq Finset.univ U4s M D1 (dσ1 a) (dσ2 a) := fun a l hl =>
      hCalc.2.2.2.2.1 4 Finset.univ U4s isOpen_ball _ (Nat.add_le_add_right hD1_le_Dm1 1)
        ((hEng.2.1 4 Finset.univ U4s rε' M D _ _ isOpen_ball hrε' hD1An_s hD2An_s hDenJetId).2 (by omega) (finProdFinEquiv a) l hl)
    have hAT_an : ∀ a b : Index, AnalyticOnNhd ℂ (invAT1 a b) (ball 0 rε' ×ˢ U4s) ∧ AnalyticOnNhd ℂ (invAT2 a b) (ball 0 rε' ×ˢ U4s) := by
      intro a b; constructor
      · intro q hq
        exact d3b_an_matrix_inv (fun p r => (hAux r p).1 q ⟨Metric.ball_subset_ball hrε'_le_rε hq.1, Metric.ball_subset_ball hrPt_s_le hq.2⟩)
          (hAuxDet q ⟨Metric.ball_subset_ball hrε'_le_d hq.1, Metric.ball_subset_ball (le_of_lt (half_lt_self hr_d)) hq.2⟩).1 a b
      · intro q hq
        exact d3b_an_matrix_inv (fun p r => (hAux r p).2.1 q ⟨Metric.ball_subset_ball hrε'_le_rε hq.1, Metric.ball_subset_ball hrPt_s_le hq.2⟩)
          (hAuxDet q ⟨Metric.ball_subset_ball hrε'_le_d hq.1, Metric.ball_subset_ball (le_of_lt (half_lt_self hr_d)) hq.2⟩).2 a b
    have hAT_jet : ∀ a b : Index, D3bJetEq Finset.univ U4s M D1 (invAT1 a b) (invAT2 a b) := by
      have hinv := (hEng.1 4 Finset.univ U4s rε' M D isOpen_ball hrε').2.2 4
        (fun q => Matrix.reindex finProdFinEquiv finProdFinEquiv ((R₁.lift.auxMetric q.1 (d3bPointEquiv q.2))ᵀ))
        (fun q => Matrix.reindex finProdFinEquiv finProdFinEquiv ((R₂.lift.auxMetric q.1 (d3bPointEquiv q.2))ᵀ))
        (fun p r => ((hAux (finProdFinEquiv.symm r) (finProdFinEquiv.symm p)).1.mono (prod_mono (Metric.ball_subset_ball hrε'_le_rε) (Metric.ball_subset_ball hrPt_s_le))))
        (fun p r => ((hAux (finProdFinEquiv.symm r) (finProdFinEquiv.symm p)).2.1.mono (prod_mono (Metric.ball_subset_ball hrε'_le_rε) (Metric.ball_subset_ball hrPt_s_le))))
        (fun y hy => by
          have hyPt : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
            rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]; exact lt_of_lt_of_le (by simpa [U4s, Metric.mem_ball] using hy) hrPt_s_le
          refine ⟨by rw [Matrix.det_reindex_self]; exact (hAuxDet (0, y) ⟨Metric.mem_ball_self hr_d, Metric.ball_subset_ball (le_of_lt (half_lt_self hr_d)) hy⟩).1, ?_⟩
          ext p r; simp [((hAux (finProdFinEquiv.symm r) (finProdFinEquiv.symm p)).2.2.1 _ hyPt).1,
            ((hAux (finProdFinEquiv.symm r) (finProdFinEquiv.symm p)).2.2.1 _ hyPt).2])
        (fun p r l hl => (hId 4 Finset.univ (ball 0 rPt) isOpen_ball).2.2.2.2.2.2.2.2.2.2.1 _ _ U4s isOpen_ball
          (Metric.ball_subset_ball hrPt_s_le) ((hAux (finProdFinEquiv.symm r) (finProdFinEquiv.symm p)).2.2.2 l hl))
      intro a b l hl
      have h1 := hCalc.2.2.2.2.1 4 Finset.univ U4s isOpen_ball _ (Nat.add_le_add_right hD1_le_D 1) (hinv (finProdFinEquiv a) (finProdFinEquiv b) l hl)
      refine (hId 4 Finset.univ U4s isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ h1 fun y hy => ?_
      apply d3b_ampTaylorCoeff_congr_eq
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrε')] with ε hε
      have hdet := hAuxDet (ε, y) ⟨Metric.ball_subset_ball hrε'_le_d hε, Metric.ball_subset_ball (le_of_lt (half_lt_self hr_d)) hy⟩
      have h1e := (d3b_matrix_inv_reindex ((R₁.lift.auxMetric ε (d3bPointEquiv y))ᵀ) hdet.1).2 a b
      have h2e := (d3b_matrix_inv_reindex ((R₂.lift.auxMetric ε (d3bPointEquiv y))ᵀ) hdet.2).2 a b
      simp only [invAT1, invAT2, h1e, h2e]
      rfl
    have hdG_an : ∀ b : Index, AnalyticOnNhd ℂ (dG1 b) (ball 0 rε' ×ˢ U6s) ∧ AnalyticOnNhd ℂ (dG2 b) (ball 0 rε' ×ˢ U6s) :=
      fun b => ⟨d3b_an_k5PD_joint hU6s_open hrε' hG1_an _, d3b_an_k5PD_joint hU6s_open hrε' hG2_an _⟩
    have hdG_jet : ∀ b : Index, D3bJetEq S6 U6s M D1 (dG1 b) (dG2 b) := fun b l hl =>
      hCalc.2.2.2.2.1 6 S6 U6s hU6s_open _ (Nat.add_le_add_right hD1_le_Dm1 1)
        ((hEng.2.1 6 S6 U6s rε' M D G1 G2 hU6s_open hrε' hG1_an hG2_an hG_jet).2 (by omega) (Fin.castAdd 2 (finProdFinEquiv b)) l hl)
    have hw6_an : ∀ k : Fin 6, AnalyticOnNhd ℂ (fun u => w6_1 u k) (ball 0 rε' ×ˢ U) ∧ AnalyticOnNhd ℂ (fun u => w6_2 u k) (ball 0 rε' ×ˢ U) :=
      fun k => Fin.addCases (m := 4) (n := 2)
        (fun a => by
          have h1 : (fun u => w6_1 u (Fin.castAdd 2 a)) = fun u => y₁ u a := funext fun u => Fin.append_left _ _ a
          have h2 : (fun u => w6_2 u (Fin.castAdd 2 a)) = fun u => y₂ u a := funext fun u => Fin.append_left _ _ a
          rw [h1, h2]; exact hy_an a)
        (fun s => by
          have h1 : (fun u => w6_1 u (Fin.natAdd 4 s)) = fun u => (![u.2 2, u.2 4] : K5Dir) s := funext fun u => Fin.append_right _ _ s
          have h2 : (fun u => w6_2 u (Fin.natAdd 4 s)) = fun u => (![u.2 2, u.2 4] : K5Dir) s := funext fun u => Fin.append_right _ _ s
          rw [h1, h2]; fin_cases s
          · change AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => u.2 2) _ ∧ AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => u.2 2) _
            exact ⟨fun u _ => d3b_an_comp_of analyticAt_snd (d3b_an_proj (2 : Fin 5) u.2), fun u _ => d3b_an_comp_of analyticAt_snd (d3b_an_proj (2 : Fin 5) u.2)⟩
          · change AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => u.2 4) _ ∧ AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => u.2 4) _
            exact ⟨fun u _ => d3b_an_comp_of analyticAt_snd (d3b_an_proj (4 : Fin 5) u.2), fun u _ => d3b_an_comp_of analyticAt_snd (d3b_an_proj (4 : Fin 5) u.2)⟩) k
    have hw6_mem : ∀ u ∈ ball (0 : ℂ) rε' ×ˢ U, w6_1 u ∈ U6s ∧ w6_2 u ∈ U6s := fun u hu =>
      ⟨⟨fun k => by simp only [w6_1, Fin.append_left]; exact lt_of_le_of_lt (norm_le_pi_norm (y₁ u) k) (by simpa [Metric.mem_ball] using (hy_in_ball u hu).1),
          by simp only [w6_1, d3b_append_4]; exact lt_trans hu.2.2.2.2.1 hRtube_box,
          by simp only [w6_1, d3b_append_5]; exact lt_trans hu.2.2.2.2.2 hRtube_box⟩,
       ⟨fun k => by simp only [w6_2, Fin.append_left]; exact lt_of_le_of_lt (norm_le_pi_norm (y₂ u) k) (by simpa [Metric.mem_ball] using (hy_in_ball u hu).2),
          by simp only [w6_2, d3b_append_4]; exact lt_trans hu.2.2.2.2.1 hRtube_box,
          by simp only [w6_2, d3b_append_5]; exact lt_trans hu.2.2.2.2.2 hRtube_box⟩⟩
    have hw6_jet : ∀ k : Fin 6, D3bJetEq S5 U M D1 (fun u => w6_1 u k) (fun u => w6_2 u k) :=
      fun k => Fin.addCases (m := 4) (n := 2) (fun a => by simpa [w6_1, w6_2, Fin.append_left] using hy_jet_D1 a)
        (fun s => fun l _ => (hId 5 S5 U hUopen).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero hUopen _)
          fun _ _ => by fin_cases s <;> simp [w6_1, w6_2, d3b_append_4, d3b_append_5, ampTaylorCoeff]) k
    -- Compose all 3 factors with `y_k` / `w6_k` via Engine Clause 3.2 (gives `D1 - M ≥ d`)!
    have hcomp_dσ : ∀ a : Index, D3bJetEq S5 U M (D1 - M) (fun u => dσ1 a (u.1, y₁ u)) (fun u => dσ2 a (u.1, y₂ u)) := fun a =>
      hEng.2.2.1.2 5 4 S5 Finset.univ U U4s rε' M D1 y₁ y₂ (dσ1 a) (dσ2 a) hUopen isOpen_ball hrε' (by omega)
        (fun k => (hy_an k).1) (fun k => (hy_an k).2) hy_in_ball
        (fun z hz => by simp [y₁, y₂, (hSlice₁ i z (hTubeSub i hz).1).1, (hSlice₂ i z (hTubeSub i hz).2).1])
        hy0_zero hy_jet_D1 (hdσ_an a).1 (hdσ_an a).2 (hdσ_jet a)
    have hcomp_AT : ∀ a b : Index, D3bJetEq S5 U M (D1 - M) (fun u => invAT1 a b (u.1, y₁ u)) (fun u => invAT2 a b (u.1, y₂ u)) := fun a b =>
      hEng.2.2.1.2 5 4 S5 Finset.univ U U4s rε' M D1 y₁ y₂ (invAT1 a b) (invAT2 a b) hUopen isOpen_ball hrε' (by omega)
        (fun k => (hy_an k).1) (fun k => (hy_an k).2) hy_in_ball
        (fun z hz => by simp [y₁, y₂, (hSlice₁ i z (hTubeSub i hz).1).1, (hSlice₂ i z (hTubeSub i hz).2).1])
        hy0_zero hy_jet_D1 (hAT_an a b).1 (hAT_an a b).2 (hAT_jet a b)
    have hcomp_dG : ∀ b : Index, D3bJetEq S5 U M (D1 - M) (fun u => dG1 b (u.1, w6_1 u)) (fun u => dG2 b (u.1, w6_2 u)) := fun b =>
      hEng.2.2.1.2 5 6 S5 S6 U U6s rε' M D1 w6_1 w6_2 (dG1 b) (dG2 b) hUopen hU6s_open hrε' (by omega)
        (fun k => (hw6_an k).1) (fun k => (hw6_an k).2) hw6_mem
        (fun z hz => by
          have hy0 : y₁ (0, z) = y₂ (0, z) := by simp [y₁, y₂, (hSlice₁ i z (hTubeSub i hz).1).1, (hSlice₂ i z (hTubeSub i hz).2).1]
          simp [w6_1, w6_2, hy0])
        (fun z hz hz0 k hk => by
          have hlt : (k : ℕ) < 4 := by fin_cases k <;> simp [S6] at hk ⊢
          have hkeq : k = Fin.castAdd 2 ⟨k.val, hlt⟩ := Fin.ext rfl
          rw [hkeq]; simp only [w6_1, Fin.append_left]; exact hy0_zero z hz hz0 _ (Finset.mem_univ _))
        hw6_jet (hdG_an b).1 (hdG_an b).2 (hdG_jet b)
    -- Combine sums and products via Engine Clause 1 → `D3bJetEq S5 U M (D1 - M) V1 V2`!
    have hAn_dσc : ∀ a : Index, AnalyticOnNhd ℂ (fun u => dσ1 a (u.1, y₁ u)) (ball 0 rε' ×ˢ U) ∧
        AnalyticOnNhd ℂ (fun u => dσ2 a (u.1, y₂ u)) (ball 0 rε' ×ˢ U) := fun a =>
      ⟨fun u hu => d3b_an_comp_of (analyticAt_fst.prod (d3b_an_pi fun k => (hy_an k).1 u hu)) ((hdσ_an a).1 (u.1, y₁ u) ⟨hu.1, (hy_in_ball u hu).1⟩),
       fun u hu => d3b_an_comp_of (analyticAt_fst.prod (d3b_an_pi fun k => (hy_an k).2 u hu)) ((hdσ_an a).2 (u.1, y₂ u) ⟨hu.1, (hy_in_ball u hu).2⟩)⟩
    have hAn_ATc : ∀ a b : Index, AnalyticOnNhd ℂ (fun u => invAT1 a b (u.1, y₁ u)) (ball 0 rε' ×ˢ U) ∧
        AnalyticOnNhd ℂ (fun u => invAT2 a b (u.1, y₂ u)) (ball 0 rε' ×ˢ U) := fun a b =>
      ⟨fun u hu => d3b_an_comp_of (analyticAt_fst.prod (d3b_an_pi fun k => (hy_an k).1 u hu)) ((hAT_an a b).1 (u.1, y₁ u) ⟨hu.1, (hy_in_ball u hu).1⟩),
       fun u hu => d3b_an_comp_of (analyticAt_fst.prod (d3b_an_pi fun k => (hy_an k).2 u hu)) ((hAT_an a b).2 (u.1, y₂ u) ⟨hu.1, (hy_in_ball u hu).2⟩)⟩
    have hAn_dGc : ∀ b : Index, AnalyticOnNhd ℂ (fun u => dG1 b (u.1, w6_1 u)) (ball 0 rε' ×ˢ U) ∧
        AnalyticOnNhd ℂ (fun u => dG2 b (u.1, w6_2 u)) (ball 0 rε' ×ˢ U) := fun b =>
      ⟨fun u hu => d3b_an_comp_of (analyticAt_fst.prod (d3b_an_pi fun k => (hw6_an k).1 u hu)) ((hdG_an b).1 (u.1, w6_1 u) ⟨hu.1, (hw6_mem u hu).1⟩),
       fun u hu => d3b_an_comp_of (analyticAt_fst.prod (d3b_an_pi fun k => (hw6_an k).2 u hu)) ((hdG_an b).2 (u.1, w6_2 u) ⟨hu.1, (hw6_mem u hu).2⟩)⟩
    have hV_jet : D3bJetEq S5 U M (D1 - M) V1 V2 := by
      have hterm_jet : ∀ a : Index, D3bJetEq S5 U M (D1 - M)
          (fun u => dσ1 a (u.1, y₁ u) * ∑ b : Index, invAT1 a b (u.1, y₁ u) * dG1 b (u.1, w6_1 u))
          (fun u => dσ2 a (u.1, y₂ u) * ∑ b : Index, invAT2 a b (u.1, y₂ u) * dG2 b (u.1, w6_2 u)) := by
        intro a
        have hinner : D3bJetEq S5 U M (D1 - M)
            (fun u => ∑ b : Index, invAT1 a b (u.1, y₁ u) * dG1 b (u.1, w6_1 u))
            (fun u => ∑ b : Index, invAT2 a b (u.1, y₂ u) * dG2 b (u.1, w6_2 u)) := by
          intro l hl
          have hsum := d3b_ideal_finset_sum hId hUopen (D1 - M + 1) Finset.univ
            (fun b z => ampTaylorCoeff (fun ε => invAT1 a b (ε, y₁ (ε, z)) * dG1 b (ε, w6_1 (ε, z)) -
              invAT2 a b (ε, y₂ (ε, z)) * dG2 b (ε, w6_2 (ε, z))) l)
            fun b _ => ((hEng.1 5 S5 U rε' M (D1 - M) hUopen hrε').1 _ _ _ _
              (hAn_ATc a b).1 (hAn_ATc a b).2 (hAn_dGc b).1 (hAn_dGc b).2 (hcomp_AT a b) (hcomp_dG b)).2.2 l hl
          refine (hId 5 S5 U hUopen).2.2.2.2.2.2.2.2.2.1 _ _ _ hsum fun z hz => ?_
          rw [← d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun b _ => d3b_an_sub
            (d3b_an_mul (d3b_an_slice_fst ((hAn_ATc a b).1 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
              (d3b_an_slice_fst ((hAn_dGc b).1 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩)))
            (d3b_an_mul (d3b_an_slice_fst ((hAn_ATc a b).2 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
              (d3b_an_slice_fst ((hAn_dGc b).2 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩)))) l]
          congr 1; funext ε; rw [Finset.sum_sub_distrib]
        exact ((hEng.1 5 S5 U rε' M (D1 - M) hUopen hrε').1 _ _ _ _ (hAn_dσc a).1 (hAn_dσc a).2
          (fun u hu => d3b_an_finset_sum Finset.univ _ fun b _ => d3b_an_mul ((hAn_ATc a b).1 u hu) ((hAn_dGc b).1 u hu))
          (fun u hu => d3b_an_finset_sum Finset.univ _ fun b _ => d3b_an_mul ((hAn_ATc a b).2 u hu) ((hAn_dGc b).2 u hu))
          (hcomp_dσ a) hinner).2.2
      intro l hl
      have hsum := d3b_ideal_finset_sum hId hUopen (D1 - M + 1) Finset.univ _ fun a _ => hterm_jet a l hl
      refine (hId 5 S5 U hUopen).2.2.2.2.2.2.2.2.2.1 _ _ _ hsum fun z hz => ?_
      rw [← d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun a _ => d3b_an_sub
        (d3b_an_mul (d3b_an_slice_fst ((hAn_dσc a).1 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
          (d3b_an_finset_sum Finset.univ _ fun b _ => d3b_an_mul
            (d3b_an_slice_fst ((hAn_ATc a b).1 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
            (d3b_an_slice_fst ((hAn_dGc b).1 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))))
        (d3b_an_mul (d3b_an_slice_fst ((hAn_dσc a).2 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
          (d3b_an_finset_sum Finset.univ _ fun b _ => d3b_an_mul
            (d3b_an_slice_fst ((hAn_ATc a b).2 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
            (d3b_an_slice_fst ((hAn_dGc b).2 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))))) l]
      congr 1; funext ε; simp only [V1, V2, Finset.sum_sub_distrib]
    -- Show `C_k.cauchy i z 1 = jetTrunc M (fun ε => V_k (ε, z))` for all `z ∈ U`!
    have hV_eq_cauchy : ∀ (is1 : Bool) (z : P9Pt), z ∈ U →
        (if is1 then C₁.cauchy i z 1 else C₂.cauchy i z 1) = jetTrunc M (fun ε => if is1 then V1 (ε, z) else V2 (ε, z)) := by
      intro is1 z hz
      have hzCh := hTubeSub i hz
      cases is1
      · exact d3b_clause4_eval_cauchy1_one hTrunc hRing hBasic C₂ R₂ rε rPt R_box r_d rε'
          hrε hr_d hrε' hrPt_s_le hrε'_le_d hFC₂ hSR₂ hAn₂ i z hzCh.2 (hRay0₂ i z hzCh.2)
          (hSlice₂ i z hzCh.2).2.1 (lt_trans hz.2.2.2.1 hRtube_box) (lt_trans hz.2.2.2.2 hRtube_box)
          y₂ (fun _ => by simp [y₂]) (fun k => d3b_an_slice_fst ((hy_an k).2 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
          (fun ε hε => (hy_in_ball (ε, z) ⟨hε, hz⟩).2)
          (fun a b => (hAux a b).2.1) (fun u hu => (hAuxDet u hu).2) hD2An_s G2 (fun _ => rfl) hG2_an
          dσ2 (fun _ _ => rfl) (fun a => d3b_an_slice_fst ((hAn_dσc a).2 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
          invAT2 (fun _ _ _ => rfl) (fun a b => d3b_an_slice_fst ((hAn_ATc a b).2 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
          dG2 (fun _ _ => rfl) (fun b => (hdG_an b).2)
          (fun b => d3b_an_slice_fst ((hAn_dGc b).2 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
          (fun Φ hΦ => by simpa using hRepDir false i z hz Φ hΦ)
      · exact d3b_clause4_eval_cauchy1_one hTrunc hRing hBasic C₁ R₁ rε rPt R_box r_d rε'
          hrε hr_d hrε' hrPt_s_le hrε'_le_d hFC₁ hSR₁ hAn₁ i z hzCh.1 (hRay0₁ i z hzCh.1)
          (hSlice₁ i z hzCh.1).2.1 (lt_trans hz.2.2.2.1 hRtube_box) (lt_trans hz.2.2.2.2 hRtube_box)
          y₁ (fun _ => by simp [y₁]) (fun k => d3b_an_slice_fst ((hy_an k).1 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
          (fun ε hε => (hy_in_ball (ε, z) ⟨hε, hz⟩).1)
          (fun a b => (hAux a b).1) (fun u hu => (hAuxDet u hu).1) hD1An_s G1 (fun _ => rfl) hG1_an
          dσ1 (fun _ _ => rfl) (fun a => d3b_an_slice_fst ((hAn_dσc a).1 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
          invAT1 (fun _ _ _ => rfl) (fun a b => d3b_an_slice_fst ((hAn_ATc a b).1 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
          dG1 (fun _ _ => rfl) (fun b => (hdG_an b).1)
          (fun b => d3b_an_slice_fst ((hAn_dGc b).1 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
          (fun Φ hΦ => by simpa using hRepDir true i z hz Φ hΦ)
    intro l hl
    have hmono := hCalc.2.2.2.2.1 5 S5 U hUopen _ (Nat.add_le_add_right hD1_ge 1) (hV_jet l hl)
    refine (hId 5 S5 U hUopen).2.2.2.2.2.2.2.2.2.1 _ _ _ hmono fun z hz => ?_
    have h1 := congrArg (fun v => jetCoeff M v l) (hV_eq_cauchy true z hz)
    have h2 := congrArg (fun v => jetCoeff M v l) (hV_eq_cauchy false z hz)
    simp only [↓reduceIte, Bool.false_eq_true, hTrunc M _ l, hl] at h1 h2
    have hsub_jc : ∀ a b : JetAlgebra M, jetCoeff M (a - b) l = jetCoeff M a l - jetCoeff M b l := by
      intro a b; have h := (hBasic M).1 (a - b) b l; rw [sub_add_cancel] at h; linear_combination h.symm
    have hA1 : AnalyticAt ℂ (fun ε => V1 (ε, z)) 0 :=
      d3b_an_finset_sum Finset.univ _ fun a _ => d3b_an_mul
        (d3b_an_slice_fst ((hAn_dσc a).1 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
        (d3b_an_finset_sum Finset.univ _ fun b _ => d3b_an_mul
          (d3b_an_slice_fst ((hAn_ATc a b).1 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
          (d3b_an_slice_fst ((hAn_dGc b).1 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩)))
    have hA2 : AnalyticAt ℂ (fun ε => V2 (ε, z)) 0 :=
      d3b_an_finset_sum Finset.univ _ fun a _ => d3b_an_mul
        (d3b_an_slice_fst ((hAn_dσc a).2 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
        (d3b_an_finset_sum Finset.univ _ fun b _ => d3b_an_mul
          (d3b_an_slice_fst ((hAn_ATc a b).2 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
          (d3b_an_slice_fst ((hAn_dGc b).2 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩)))
    rw [hsub_jc, h1, h2]
    exact d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1 hA2 l

/-- Standalone 4×4 Jacobian invertibility helper for `d3b_clause4_step4_origin` (keeps heartbeats well under 200k). -/
private theorem d3b_clause4_step4_jac_det
    {rε' rPt R' rPt_s R_box : ℝ} (hrε' : 0 < rε') (hrPt : 0 < rPt) (h1R' : 1 < R')
    (hRbox_R' : R_box < R') (hrPt_s_le : rPt_s ≤ rPt)
    (i : K5Chart) (U : Set P9Pt)
    (V9 : Set (Fin 9 → ℂ)) (hV9_open : IsOpen V9)
    (hV9_def : ∀ w ∈ V9, (fun k : Fin 5 => w (Fin.castAdd 4 k)) ∈ U ∧ ∀ a : Fin 4, ‖w (Fin.natAdd 5 a)‖ < rPt_s)
    (hπ_maps : ∀ w ∈ V9,
      let πw : Fin 6 → ℂ := Fin.append (fun a : Fin 4 => w (Fin.natAdd 5 a)) ![w 2, w 4]
      (∀ k : Fin 4, ‖πw (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖πw 4‖ < R_box ∧ ‖πw 5‖ < R_box)
    (graph0 : MPt → K5Dir → ℂ)
    (hFlat0 : ∀ x ∈ ball (0 : MPt) rPt, ∀ q : K5Dir, ‖q‖ < R' → graph0 x q = ft2FlatScalar i x q)
    (r₁ : ℂ × P9Pt → (Fin 4 → ℂ))
    (hr_an : ∀ a : Fin 4, AnalyticOnNhd ℂ (fun u => r₁ u a) (ball 0 rε' ×ˢ U))
    (F1_0 : (Fin 9 → ℂ) → (Fin 4 → ℂ))
    (hF1_eq : ∀ w ∈ V9,
      let πw : Fin 6 → ℂ := Fin.append (fun a : Fin 4 => w (Fin.natAdd 5 a)) ![w 2, w 4]
      let J := k5Jet1 (graph0 (fun idx => πw (Fin.castAdd 2 (finProdFinEquiv idx)))) ![πw 4, πw 5]
      F1_0 w 0 = (J 0 - w 0) - r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 0 ∧
      F1_0 w 1 = (J 1 - w 1) - r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 1 ∧
      F1_0 w 2 = (J 3 - w 3) - r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 2 ∧
      F1_0 w 3 = w (Fin.natAdd 5 (finProdFinEquiv (p1Other i.2, p1Other i.1))) -
        r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 3)
    (z : P9Pt) (y0 : Fin 4 → ℂ) (hw0V : Fin.append z y0 ∈ V9) :
    (Matrix.of fun a b : Fin 4 =>
      k5PD (Fin.natAdd 5 b) (fun w => F1_0 w a) (Fin.append z y0)).det ≠ 0 := by
  let w0 : Fin 9 → ℂ := Fin.append z y0
  let π96 : (Fin 9 → ℂ) → (Fin 6 → ℂ) := fun w => Fin.append (fun a : Fin 4 => w (Fin.natAdd 5 a)) ![w 2, w 4]
  have hlin_F1 : ∀ a : Fin 4,
      (fun w : Fin 9 → ℂ => F1_0 w a) =ᶠ[𝓝 w0]
        (fun w => (match a with
          | 0 => w (Fin.natAdd 5 (finProdFinEquiv (p1Hat i.2, p1Hat i.1))) + w 4 * w (Fin.natAdd 5 (finProdFinEquiv (p1Hat i.2, p1Other i.1))) - w 0
          | 1 => w (Fin.natAdd 5 (finProdFinEquiv (p1Other i.2, p1Hat i.1))) + w 4 * w (Fin.natAdd 5 (finProdFinEquiv (p1Other i.2, p1Other i.1))) - w 1
          | 2 => -w (Fin.natAdd 5 (finProdFinEquiv (p1Hat i.2, p1Other i.1))) - w 2 * w (Fin.natAdd 5 (finProdFinEquiv (p1Other i.2, p1Other i.1))) - w 3
          | 3 => w (Fin.natAdd 5 (finProdFinEquiv (p1Other i.2, p1Other i.1)))) -
          r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) a) := by
    intro a
    filter_upwards [hV9_open.mem_nhds hw0V] with w hw
    have hπm := hπ_maps w hw
    have hFe := hF1_eq w hw
    have hflat : graph0 (fun idx => π96 w (Fin.castAdd 2 (finProdFinEquiv idx))) =ᶠ[𝓝 ![π96 w 4, π96 w 5]]
        ft2FlatScalar i (fun idx => π96 w (Fin.castAdd 2 (finProdFinEquiv idx))) := by
      have hqlt : ‖(![π96 w 4, π96 w 5] : K5Dir)‖ < R' := by
        rw [pi_norm_lt_iff (lt_trans zero_lt_one h1R')]; intro s
        fin_cases s <;> exact lt_trans (by first | exact hπm.2.1 | exact hπm.2.2) hRbox_R'
      have hxPt : (fun idx => π96 w (Fin.castAdd 2 (finProdFinEquiv idx))) ∈ ball (0 : MPt) rPt := by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hrPt]; intro idx
        exact lt_of_lt_of_le (hπm.1 _) hrPt_s_le
      filter_upwards [isOpen_ball.mem_nhds (show (![π96 w 4, π96 w 5] : K5Dir) ∈ ball (0 : K5Dir) R' by rw [Metric.mem_ball, dist_zero_right]; exact hqlt)] with q' hq'
      exact hFlat0 _ hxPt q' (by simpa [Metric.mem_ball, dist_zero_right] using hq')
    have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hflat
    have hv := hflat.self_of_nhds
    have hft_fd : ∀ (x : MPt) (q : K5Dir),
        fderiv ℂ (ft2FlatScalar i x) q (Pi.single 0 1) = x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1) ∧
        fderiv ℂ (ft2FlatScalar i x) q (Pi.single 1 1) = x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1) := by
      intro x q
      have h1 : HasFDerivAt (fun q' : K5Dir => ft2FlatScalar i x q')
          ((x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2) +
           (x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)) q := by
        have ha : HasFDerivAt (fun _ : K5Dir => x (p1Hat i.2, p1Hat i.1)) (0 : K5Dir →L[ℂ] ℂ) q := hasFDerivAt_const (𝕜 := ℂ) _ _
        have hb : HasFDerivAt (fun q' : K5Dir => q' 0 * x (p1Other i.2, p1Hat i.1))
            (x (p1Other i.2, p1Hat i.1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)) q := by
          simpa [mul_comm] using (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2) |>.hasFDerivAt (x := q)).const_mul (x (p1Other i.2, p1Hat i.1))
        have hc : HasFDerivAt (fun q' : K5Dir => q' 1 * x (p1Hat i.2, p1Other i.1))
            (x (p1Hat i.2, p1Other i.1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)) q := by
          simpa [mul_comm] using (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2) |>.hasFDerivAt (x := q)).const_mul (x (p1Hat i.2, p1Other i.1))
        have hd : HasFDerivAt (fun q' : K5Dir => q' 0 * q' 1 * x (p1Other i.2, p1Other i.1))
            ((q 1 * x (p1Other i.2, p1Other i.1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2) +
             (q 0 * x (p1Other i.2, p1Other i.1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)) q := by
          have hp := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2) |>.hasFDerivAt (x := q)).mul
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2) |>.hasFDerivAt (x := q))).mul_const (x (p1Other i.2, p1Other i.1))
          have hdeq' : ((q 1 * x (p1Other i.2, p1Other i.1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2) +
              (q 0 * x (p1Other i.2, p1Other i.1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)) =
              x (p1Other i.2, p1Other i.1) • (q 0 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2) + q 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)) := by
            ext v; simp; ring
          rw [hdeq']; exact hp
        have hft_eq : (fun q' : K5Dir => ft2FlatScalar i x q') =
            fun q' => ((x (p1Hat i.2, p1Hat i.1) + q' 0 * x (p1Other i.2, p1Hat i.1)) +
              q' 1 * x (p1Hat i.2, p1Other i.1)) + q' 0 * q' 1 * x (p1Other i.2, p1Other i.1) := by
          funext q'; unfold ft2FlatScalar; ring
        have hsum_eq :
            ((x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2) +
             (x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)) =
            (((0 : K5Dir →L[ℂ] ℂ) + x (p1Other i.2, p1Hat i.1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)) +
              x (p1Hat i.2, p1Other i.1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)) +
              ((q 1 * x (p1Other i.2, p1Other i.1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2) +
               (q 0 * x (p1Other i.2, p1Other i.1)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)) := by
          ext v; simp; ring
        rw [hft_eq, hsum_eq]
        exact ((ha.add hb).add hc).add hd
      rw [h1.fderiv]; constructor <;> simp
    have hfd0 := (hft_fd (fun idx => π96 w (Fin.castAdd 2 (finProdFinEquiv idx))) ![π96 w 4, π96 w 5]).1
    have hfd1 := (hft_fd (fun idx => π96 w (Fin.castAdd 2 (finProdFinEquiv idx))) ![π96 w 4, π96 w 5]).2
    have hq4 : π96 w 4 = w 2 := d3b_append_4 _ _
    have hq5 : π96 w 5 = w 4 := d3b_append_5 _ _
    have hπc : ∀ idx : Index, π96 w (Fin.castAdd 2 (finProdFinEquiv idx)) = w (Fin.natAdd 5 (finProdFinEquiv idx)) :=
      fun idx => by simp [π96, Fin.append_left]
    fin_cases a
    · change F1_0 w 0 = _; rw [hFe.1]
      change (graph0 (fun idx => π96 w (Fin.castAdd 2 (finProdFinEquiv idx))) ![π96 w 4, π96 w 5] -
          (![π96 w 4, π96 w 5] : K5Dir) 0 * fderiv ℂ (graph0 (fun idx => π96 w (Fin.castAdd 2 (finProdFinEquiv idx))))
            ![π96 w 4, π96 w 5] (Pi.single 0 1) - w 0) - _ = _
      rw [hv, hfd, hfd0]; unfold ft2FlatScalar
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hq4, hq5, hπc]
      exact congrArg (· - r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 0) (by ring)
    · change F1_0 w 1 = _; rw [hFe.2.1]
      change (fderiv ℂ (graph0 (fun idx => π96 w (Fin.castAdd 2 (finProdFinEquiv idx))))
          ![π96 w 4, π96 w 5] (Pi.single 0 1) - w 1) - _ = _
      rw [hfd, hfd0]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hq5, hπc]
      exact congrArg (· - r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 1) (by ring)
    · change F1_0 w 2 = _; rw [hFe.2.2.1]
      change (-fderiv ℂ (graph0 (fun idx => π96 w (Fin.castAdd 2 (finProdFinEquiv idx))))
          ![π96 w 4, π96 w 5] (Pi.single 1 1) - w 3) - _ = _
      rw [hfd, hfd1]
      simp only [Matrix.cons_val_zero, hq4, hπc]
      exact congrArg (· - r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 2) (by ring)
    · exact hFe.2.2.2
  let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun a b =>
    k5PD (Fin.natAdd 5 b) (fun w => F1_0 w a) w0
  have hr_pd0 : ∀ a b : Fin 4, k5PD (Fin.natAdd 5 b) (fun w : Fin 9 → ℂ => r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) a) w0 = 0 := by
    intro a b
    let π5 : (Fin 9 → ℂ) →L[ℂ] P9Pt :=
      ContinuousLinearMap.pi fun k : Fin 5 => ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd 4 k)
    have h1 : HasFDerivAt (fun w : Fin 9 → ℂ => r₁ (0, π5 w) a)
        ((fderiv ℂ (fun z' => r₁ (0, z') a) (π5 w0)).comp π5) w0 :=
      (d3b_an_slice_snd ((hr_an a) (0, π5 w0) ⟨Metric.mem_ball_self hrε', (hV9_def w0 hw0V).1⟩)).differentiableAt.hasFDerivAt.comp w0 π5.hasFDerivAt
    change fderiv ℂ (fun w : Fin 9 → ℂ => r₁ (0, π5 w) a) w0 (Pi.single (Fin.natAdd 5 b) (1 : ℂ) : Fin 9 → ℂ) = 0
    rw [h1.fderiv]
    have harg : π5 (Pi.single (Fin.natAdd 5 b) (1 : ℂ) : Fin 9 → ℂ) = 0 := by
      ext k; simp only [π5, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.zero_apply]
      exact Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega) 1
    simp [harg]
  have hna : ∀ x y : Fin 4, (Fin.natAdd 5 x = Fin.natAdd 5 y) ↔ x = y := fun _ _ => Fin.natAdd_inj 5
  have hA_mulVec : ∀ v : Fin 4 → ℂ,
      A.mulVec v = ![v (finProdFinEquiv (p1Hat i.2, p1Hat i.1)) + z 4 * v (finProdFinEquiv (p1Hat i.2, p1Other i.1)),
        v (finProdFinEquiv (p1Other i.2, p1Hat i.1)) + z 4 * v (finProdFinEquiv (p1Other i.2, p1Other i.1)),
        -v (finProdFinEquiv (p1Hat i.2, p1Other i.1)) - z 2 * v (finProdFinEquiv (p1Other i.2, p1Other i.1)),
        v (finProdFinEquiv (p1Other i.2, p1Other i.1))] := by
    intro v
    have hA_entry : ∀ a b : Fin 4, A a b =
        match a with
        | 0 => (if b = finProdFinEquiv (p1Hat i.2, p1Hat i.1) then 1 else 0) +
            z 4 * (if b = finProdFinEquiv (p1Hat i.2, p1Other i.1) then 1 else 0)
        | 1 => (if b = finProdFinEquiv (p1Other i.2, p1Hat i.1) then 1 else 0) +
            z 4 * (if b = finProdFinEquiv (p1Other i.2, p1Other i.1) then 1 else 0)
        | 2 => -(if b = finProdFinEquiv (p1Hat i.2, p1Other i.1) then 1 else 0) -
            z 2 * (if b = finProdFinEquiv (p1Other i.2, p1Other i.1) then 1 else 0)
        | 3 => if b = finProdFinEquiv (p1Other i.2, p1Other i.1) then 1 else 0 := by
      intro a b
      change fderiv ℂ (fun w => F1_0 w a) w0 (Pi.single (Fin.natAdd 5 b) 1) = _
      rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (hlin_F1 a)]
      have hr_diff : DifferentiableAt ℂ (fun w : Fin 9 → ℂ => r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) a) w0 :=
        (d3b_an_comp_of (analyticAt_const.prod (d3b_an_pi fun k => d3b_an_proj (Fin.castAdd 4 k) w0)) ((hr_an a) (0, fun k => w0 (Fin.castAdd 4 k)) ⟨Metric.mem_ball_self hrε', (hV9_def w0 hw0V).1⟩)).differentiableAt
      have hp := fun k : Fin 9 => (ContinuousLinearMap.proj (R := ℂ) k : (Fin 9 → ℂ) →L[ℂ] ℂ).hasFDerivAt (x := w0)
      have hsing : ∀ (k : Fin 9), (Pi.single (Fin.natAdd 5 b) (1 : ℂ) : Fin 9 → ℂ) k =
          if k = Fin.natAdd 5 b then 1 else 0 := fun k => by
        by_cases hk : k = Fin.natAdd 5 b
        · subst hk; simp
        · simp [hk, Pi.single_eq_of_ne]
      have hw0_2 : w0 2 = z 2 := Fin.append_left z y0 2
      have hw0_4 : w0 4 = z 4 := Fin.append_left z y0 4
      fin_cases a
      · dsimp only at hr_diff ⊢
        have hr0 : DifferentiableAt ℂ (fun w : Fin 9 → ℂ => r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 0) w0 := hr_diff
        have hfd := ((((hp (Fin.natAdd 5 (finProdFinEquiv (p1Hat i.2, p1Hat i.1)))).fun_add
          ((hp 4).fun_mul (hp (Fin.natAdd 5 (finProdFinEquiv (p1Hat i.2, p1Other i.1)))))).fun_sub (hp 0)).fun_sub hr0.hasFDerivAt).fderiv
        have hne4 : (4 : Fin 9) ≠ Fin.natAdd 5 b := by intro h; have := congrArg Fin.val h; simp at this; omega
        have hne0 : (0 : Fin 9) ≠ Fin.natAdd 5 b := by intro h; have := congrArg Fin.val h; simp at this; omega
        change fderiv ℂ (fun w : Fin 9 → ℂ =>
          (ContinuousLinearMap.proj (R := ℂ) (Fin.natAdd 5 (finProdFinEquiv (p1Hat i.2, p1Hat i.1)))) w +
          (ContinuousLinearMap.proj (R := ℂ) 4) w * (ContinuousLinearMap.proj (R := ℂ) (Fin.natAdd 5 (finProdFinEquiv (p1Hat i.2, p1Other i.1)))) w -
          (ContinuousLinearMap.proj (R := ℂ) 0) w -
          r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 0) w0 (Pi.single (Fin.natAdd 5 b) 1) = _
        rw [hfd]
        simp [show fderiv ℂ (fun w : Fin 9 → ℂ => r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 0) w0 (Pi.single (Fin.natAdd 5 b) 1) = 0 from hr_pd0 0 b,
          hw0_4, hsing, hne4, hne0, hna, eq_comm]
      · dsimp only at hr_diff ⊢
        have hr1 : DifferentiableAt ℂ (fun w : Fin 9 → ℂ => r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 1) w0 := hr_diff
        have hfd := ((((hp (Fin.natAdd 5 (finProdFinEquiv (p1Other i.2, p1Hat i.1)))).fun_add
          ((hp 4).fun_mul (hp (Fin.natAdd 5 (finProdFinEquiv (p1Other i.2, p1Other i.1)))))).fun_sub (hp 1)).fun_sub hr1.hasFDerivAt).fderiv
        have hne4 : (4 : Fin 9) ≠ Fin.natAdd 5 b := by intro h; have := congrArg Fin.val h; simp at this; omega
        have hne1 : (1 : Fin 9) ≠ Fin.natAdd 5 b := by intro h; have := congrArg Fin.val h; simp at this; omega
        change fderiv ℂ (fun w : Fin 9 → ℂ =>
          (ContinuousLinearMap.proj (R := ℂ) (Fin.natAdd 5 (finProdFinEquiv (p1Other i.2, p1Hat i.1)))) w +
          (ContinuousLinearMap.proj (R := ℂ) 4) w * (ContinuousLinearMap.proj (R := ℂ) (Fin.natAdd 5 (finProdFinEquiv (p1Other i.2, p1Other i.1)))) w -
          (ContinuousLinearMap.proj (R := ℂ) 1) w -
          r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 1) w0 (Pi.single (Fin.natAdd 5 b) 1) = _
        rw [hfd]
        simp [show fderiv ℂ (fun w : Fin 9 → ℂ => r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 1) w0 (Pi.single (Fin.natAdd 5 b) 1) = 0 from hr_pd0 1 b,
          hw0_4, hsing, hne4, hne1, hna, eq_comm]
      · dsimp only at hr_diff ⊢
        have hr2 : DifferentiableAt ℂ (fun w : Fin 9 → ℂ => r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 2) w0 := hr_diff
        have hfd := (((((hp (Fin.natAdd 5 (finProdFinEquiv (p1Hat i.2, p1Other i.1)))).fun_neg).fun_sub
          ((hp 2).fun_mul (hp (Fin.natAdd 5 (finProdFinEquiv (p1Other i.2, p1Other i.1)))))).fun_sub (hp 3)).fun_sub hr2.hasFDerivAt).fderiv
        have hne2 : (2 : Fin 9) ≠ Fin.natAdd 5 b := by intro h; have := congrArg Fin.val h; simp at this; omega
        have hne3 : (3 : Fin 9) ≠ Fin.natAdd 5 b := by intro h; have := congrArg Fin.val h; simp at this; omega
        change fderiv ℂ (fun w : Fin 9 → ℂ =>
          -(ContinuousLinearMap.proj (R := ℂ) (Fin.natAdd 5 (finProdFinEquiv (p1Hat i.2, p1Other i.1)))) w -
          (ContinuousLinearMap.proj (R := ℂ) 2) w * (ContinuousLinearMap.proj (R := ℂ) (Fin.natAdd 5 (finProdFinEquiv (p1Other i.2, p1Other i.1)))) w -
          (ContinuousLinearMap.proj (R := ℂ) 3) w -
          r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 2) w0 (Pi.single (Fin.natAdd 5 b) 1) = _
        rw [hfd]
        simp [show fderiv ℂ (fun w : Fin 9 → ℂ => r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 2) w0 (Pi.single (Fin.natAdd 5 b) 1) = 0 from hr_pd0 2 b,
          hw0_2, hsing, hne2, hne3, hna, eq_comm]
      · dsimp only at hr_diff ⊢
        have hr3 : DifferentiableAt ℂ (fun w : Fin 9 → ℂ => r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 3) w0 := hr_diff
        have hfd := ((hp (Fin.natAdd 5 (finProdFinEquiv (p1Other i.2, p1Other i.1)))).fun_sub hr3.hasFDerivAt).fderiv
        change fderiv ℂ (fun w : Fin 9 → ℂ =>
          (ContinuousLinearMap.proj (R := ℂ) (Fin.natAdd 5 (finProdFinEquiv (p1Other i.2, p1Other i.1)))) w -
          r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 3) w0 (Pi.single (Fin.natAdd 5 b) 1) = _
        rw [hfd]
        simp [show fderiv ℂ (fun w : Fin 9 → ℂ => r₁ (0, fun k : Fin 5 => w (Fin.castAdd 4 k)) 3) w0 (Pi.single (Fin.natAdd 5 b) 1) = 0 from hr_pd0 3 b,
          hsing, hna, eq_comm]
    ext a; fin_cases a
    · simp [Matrix.mulVec, dotProduct, hA_entry, add_mul, Finset.sum_add_distrib]
    · simp [Matrix.mulVec, dotProduct, hA_entry, add_mul, Finset.sum_add_distrib]
    · simp [Matrix.mulVec, dotProduct, hA_entry, sub_mul, Finset.sum_sub_distrib]
    · simp [Matrix.mulVec, dotProduct, hA_entry]
  exact d3b_cauchy_jac_det i z A hA_mulVec

/-- Standalone Step 4 of Clause 4: solve the 4×4 incidence+slice implicit system for `rayPoint · i · 0`
via Engine Clause 4 (`hEng.2.2.2.1`) to obtain `D3bJetEq {0,1,3} (k5Tube δ' R_tube) M (D - M*(M+1))`
for `y₁, y₂`. Extracted from `d3b_clause4_cauchy_state` to stay well under the 200k heartbeat limit. -/
private theorem d3b_clause4_step4_origin
    (_hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {M d : ℕ}
    (C₁ C₂ : GenerationStage M) (R₁ R₂ : SourceStageReadout)
    (rPt R' : ℝ) (hrPt : 0 < rPt) (h1R' : 1 < R')
    (hFC₁ : IsFiniteContactStage C₁) (hFC₂ : IsFiniteContactStage C₂)
    (hSR₁ : IsSourceStageReadout C₁ R₁) (hSR₂ : IsSourceStageReadout C₂ R₂)
    (hAn₁ : IsAnalyticSourceReadout C₁ R₁) (hAn₂ : IsAnalyticSourceReadout C₂ R₂)
    (hFlat0 : ∀ x ∈ ball (0 : MPt) rPt,
      R₁.lift.density 0 x = 1 ∧ R₂.lift.density 0 x = 1 ∧
      ∀ i (q : K5Dir), ‖q‖ < R' →
        R₁.lift.graph 0 i x q = ft2FlatScalar i x q ∧
        R₂.lift.graph 0 i x q = ft2FlatScalar i x q)
    (hRay0₁ : ∀ i, ∀ z ∈ C₁.chart i, (0 : ℂ) ∈ R₁.rayDomain i z)
    (hRay0₂ : ∀ i, ∀ z ∈ C₂.chart i, (0 : ℂ) ∈ R₂.rayDomain i z)
    (hSlice₁ : ∀ i, ∀ z ∈ C₁.chart i,
      R₁.lift.rayPoint 0 i z 0 = ft2RayBase i z ∧
      R₁.lift.rayDir 0 i z 0 = (z 2, z 4) ∧
      jetTrunc M (fun ε => R₁.lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0)
    (hSlice₂ : ∀ i, ∀ z ∈ C₂.chart i,
      R₂.lift.rayPoint 0 i z 0 = ft2RayBase i z ∧
      R₂.lift.rayDir 0 i z 0 = (z 2, z 4) ∧
      jetTrunc M (fun ε => R₂.lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0)
    (δ' R_tube R_box rPt_s rε' : ℝ)
    (hRtube_box : R_tube < R_box) (hRbox_R' : R_box < R')
    (hrPt_s_le : rPt_s ≤ rPt) (hrε' : 0 < rε')
    (hTubeSub : ∀ i, k5Tube δ' R_tube ⊆ C₁.chart i ∩ C₂.chart i)
    (hRayAn : ∀ i : K5Chart,
      (∀ b : Index,
        AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => R₁.lift.rayPoint q.1 i q.2 0 b) (ball 0 rε' ×ˢ k5Tube δ' R_tube) ∧
        AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => R₂.lift.rayPoint q.1 i q.2 0 b) (ball 0 rε' ×ˢ k5Tube δ' R_tube)) ∧
      ∀ q ∈ ball (0 : ℂ) rε' ×ˢ k5Tube δ' R_tube,
        ‖R₁.lift.rayPoint q.1 i q.2 0‖ < rPt_s ∧ ‖R₂.lift.rayPoint q.1 i q.2 0‖ < rPt_s)
    (hRepDir : ∀ (is1 : Bool) (i : K5Chart) (z : P9Pt), z ∈ k5Tube δ' R_tube →
      ∀ (Φ : ℂ × K5Dir → ℂ), AnalyticAt ℂ Φ (0, ![z 2, z 4]) →
        jetTrunc M (fun ε => Φ (ε, ![(if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).1,
          (if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).2])) =
        jetTrunc M (fun ε => Φ (ε, ![z 2, z 4])))
    (i : K5Chart)
    (hUopen : IsOpen (k5Tube δ' R_tube))
    (hU6s_open : IsOpen {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_box ∧ ‖w 5‖ < R_box})
    (hG1_an : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
      R₁.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5])
      (ball 0 rε' ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_box ∧ ‖w 5‖ < R_box}))
    (hG2_an : AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
      R₂.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5])
      (ball 0 rε' ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_box ∧ ‖w 5‖ < R_box}))
    (hG_jet : D3bJetEq ({0, 1, 2, 3} : Finset (Fin 6))
      {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_box ∧ ‖w 5‖ < R_box} M (d + M * (M + 1) + M + 1)
      (fun u : ℂ × (Fin 6 → ℂ) => R₁.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5])
      (fun u : ℂ × (Fin 6 → ℂ) => R₂.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5])) :
    ∀ a : Fin 4, D3bJetEq ({0, 1, 3} : Finset (Fin 5)) (k5Tube δ' R_tube) M
      ((d + M * (M + 1) + M + 1) - M * (M + 1))
      (fun u : ℂ × P9Pt => d3bPointEquiv.symm (R₁.lift.rayPoint u.1 i u.2 0) a)
      (fun u : ℂ × P9Pt => d3bPointEquiv.symm (R₂.lift.rayPoint u.1 i u.2 0) a) := by
  let D : ℕ := d + M * (M + 1) + M + 1
  let S6 : Finset (Fin 6) := {0, 1, 2, 3}
  let U : Set P9Pt := k5Tube δ' R_tube
  let U6s : Set (Fin 6 → ℂ) := {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_box ∧ ‖w 5‖ < R_box}
  let G1 : ℂ × (Fin 6 → ℂ) → ℂ := fun u =>
    R₁.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]
  let G2 : ℂ × (Fin 6 → ℂ) → ℂ := fun u =>
    R₂.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]
  let S5 : Finset (Fin 5) := {0, 1, 3}
  let T9 : Finset (Fin 9) := {0, 1, 3, 5, 6, 7, 8}
  let V9 : Set (Fin 9 → ℂ) := {w : Fin 9 → ℂ | (fun k : Fin 5 => w (Fin.castAdd 4 k)) ∈ U ∧
    ∀ a : Fin 4, ‖w (Fin.natAdd 5 a)‖ < rPt_s}
  have hV9_open : IsOpen V9 := by
    have h1 : IsOpen {w : Fin 9 → ℂ | (fun k : Fin 5 => w (Fin.castAdd 4 k)) ∈ U} :=
      hUopen.preimage (continuous_pi fun k => continuous_apply _)
    have h2 : IsOpen {w : Fin 9 → ℂ | ∀ a : Fin 4, ‖w (Fin.natAdd 5 a)‖ < rPt_s} := by
      rw [show {w : Fin 9 → ℂ | ∀ a : Fin 4, ‖w (Fin.natAdd 5 a)‖ < rPt_s} =
          ⋂ a : Fin 4, {w : Fin 9 → ℂ | ‖w (Fin.natAdd 5 a)‖ < rPt_s} by ext; simp]
      exact isOpen_iInter_of_finite fun a => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
    exact h1.inter h2
  let J_of : (ℂ × (Fin 6 → ℂ) → ℂ) → ℂ × (Fin 6 → ℂ) → P9Pt := fun G u =>
    ![G u - u.2 4 * k5PD 4 (fun y => G (u.1, y)) u.2,
      k5PD 4 (fun y => G (u.1, y)) u.2, u.2 4,
      -k5PD 5 (fun y => G (u.1, y)) u.2, u.2 5]
  have hJ_an : ∀ (G : ℂ × (Fin 6 → ℂ) → ℂ), AnalyticOnNhd ℂ G (ball 0 rε' ×ˢ U6s) →
      ∀ m : Fin 5, AnalyticOnNhd ℂ (fun u => J_of G u m) (ball 0 rε' ×ˢ U6s) := by
    intro G hG m
    have h4 := d3b_an_k5PD_joint hU6s_open hrε' hG 4
    have h5 := d3b_an_k5PD_joint hU6s_open hrε' hG 5
    fin_cases m
    · exact fun u hu => d3b_an_sub (hG u hu) (d3b_an_mul (d3b_an_comp_of analyticAt_snd (d3b_an_proj 4 u.2)) (h4 u hu))
    · exact h4
    · exact fun u _ => d3b_an_comp_of analyticAt_snd (d3b_an_proj 4 u.2)
    · exact fun u hu => d3b_an_neg (h5 u hu)
    · exact fun u _ => d3b_an_comp_of analyticAt_snd (d3b_an_proj 5 u.2)
  have hJ_eq : ∀ (G : ℂ × (Fin 6 → ℂ) → ℂ) (Rlift : ℂ → K5Chart → MPt → K5Dir → ℂ),
      (∀ u, G u = Rlift u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]) →
      AnalyticOnNhd ℂ G (ball 0 rε' ×ˢ U6s) →
      ∀ u ∈ ball (0 : ℂ) rε' ×ˢ U6s,
        J_of G u = k5Jet1 (Rlift u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))) ![u.2 4, u.2 5] := by
    intro G Rlift hGeq hG u hu
    have hslice : AnalyticOnNhd ℂ (fun y => G (u.1, y)) U6s :=
      fun y hy => d3b_an_slice_snd (hG (u.1, y) ⟨hu.1, hy⟩)
    have hpd := d3b_k5Jet1_in_fin6 hU6s_open hslice hu.2
    have hfeq : (fun q' : K5Dir => G (u.1, Fin.append (fun k : Fin 4 => u.2 (Fin.castAdd 2 k)) q')) =
        Rlift u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) := by
      funext q'; rw [hGeq]; congr 1
      · ext idx; simp [Fin.append_left]
      · ext s; fin_cases s
        · change Fin.append (fun k : Fin 4 => u.2 (Fin.castAdd 2 k)) q' 4 = q' 0
          exact d3b_append_4 _ q'
        · change Fin.append (fun k : Fin 4 => u.2 (Fin.castAdd 2 k)) q' 5 = q' 1
          exact d3b_append_5 _ q'
    rw [hfeq] at hpd
    ext m; fin_cases m <;> simp [J_of, k5Jet1, hpd.1, hpd.2, hGeq u]
  have hJ_jet : ∀ m : Fin 5, D3bJetEq S6 U6s M D (fun u => J_of G1 u m) (fun u => J_of G2 u m) := by
    have h4_jet := (hEng.2.1 6 S6 U6s rε' M D G1 G2 hU6s_open hrε' hG1_an hG2_an hG_jet).1 4 (by decide)
    have h5_jet := (hEng.2.1 6 S6 U6s rε' M D G1 G2 hU6s_open hrε' hG1_an hG2_an hG_jet).1 5 (by decide)
    have h4_an1 := d3b_an_k5PD_joint hU6s_open hrε' hG1_an 4
    have h4_an2 := d3b_an_k5PD_joint hU6s_open hrε' hG2_an 4
    have h5_an1 := d3b_an_k5PD_joint hU6s_open hrε' hG1_an 5
    have h5_an2 := d3b_an_k5PD_joint hU6s_open hrε' hG2_an 5
    have hproj : ∀ k : Fin 6, D3bJetEq S6 U6s M D (fun u => u.2 k) (fun u => u.2 k) := fun k l _ =>
      (hId 6 S6 U6s hU6s_open).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero hU6s_open _) fun _ _ => by simp [ampTaylorCoeff]
    intro m; fin_cases m
    · have hmul := ((hEng.1 6 S6 U6s rε' M D hU6s_open hrε').1 _ _ _ _
        (fun u _ => d3b_an_comp_of analyticAt_snd (d3b_an_proj 4 u.2))
        (fun u _ => d3b_an_comp_of analyticAt_snd (d3b_an_proj 4 u.2))
        h4_an1 h4_an2 (hproj 4) h4_jet).2.2
      exact ((hEng.1 6 S6 U6s rε' M D hU6s_open hrε').1 _ _ _ _ hG1_an hG2_an
        (fun u hu => d3b_an_mul (d3b_an_comp_of analyticAt_snd (d3b_an_proj 4 u.2)) (h4_an1 u hu))
        (fun u hu => d3b_an_mul (d3b_an_comp_of analyticAt_snd (d3b_an_proj 4 u.2)) (h4_an2 u hu))
        hG_jet hmul).2.1
    · exact h4_jet
    · exact hproj 4
    · intro l hl
      have hneg := ((hEng.1 6 S6 U6s rε' M D hU6s_open hrε').1 (fun _ => 0) (fun _ => 0) _ _
        analyticOnNhd_const analyticOnNhd_const h5_an1 h5_an2
        (fun _ _ => by simpa [ampTaylorCoeff] using d3b_ideal_zero hU6s_open (D + 1)) h5_jet).2.1 l hl
      exact (hId 6 S6 U6s hU6s_open).2.2.2.2.2.2.2.2.2.1 _ _ _ hneg fun _ _ => by congr 1; funext ε; change (0 - k5PD 5 _ _) - (0 - k5PD 5 _ _) = (-k5PD 5 _ _) - (-k5PD 5 _ _); ring
    · exact hproj 5
  -- Map `π : Fin 9 → Fin 6`, `(z, y) ↦ (y, ![z 2, z 4])`
  let π96 : (Fin 9 → ℂ) → (Fin 6 → ℂ) := fun w =>
    Fin.append (fun a : Fin 4 => w (Fin.natAdd 5 a)) ![w 2, w 4]
  have hπ_an : ∀ k : Fin 6, AnalyticOnNhd ℂ (fun w => π96 w k) V9 := fun k =>
    Fin.addCases (m := 4) (n := 2)
      (fun a w _ => by
        have h : (fun w : Fin 9 → ℂ => π96 w (Fin.castAdd 2 a)) = fun w => w (Fin.natAdd 5 a) := funext fun w => Fin.append_left _ _ a
        rw [h]; exact d3b_an_proj (Fin.natAdd 5 a) w)
      (fun b w _ => by
        have h : (fun w : Fin 9 → ℂ => π96 w (Fin.natAdd 4 b)) = fun w => (![w 2, w 4] : K5Dir) b := funext fun w => Fin.append_right _ _ b
        rw [h]; fin_cases b
        · exact d3b_an_proj 2 w
        · exact d3b_an_proj 4 w) k
  have hπ_maps : MapsTo π96 V9 U6s := fun w hw =>
    ⟨fun k => by simp only [π96, Fin.append_left]; exact hw.2 k,
      by simp only [π96, d3b_append_4]; exact lt_trans hw.1.2.2.2.1 hRtube_box,
      by simp only [π96, d3b_append_5]; exact lt_trans hw.1.2.2.2.2 hRtube_box⟩
  have hπ_zero : ∀ w ∈ V9, (∀ k ∈ T9, w k = 0) → ∀ k ∈ S6, π96 w k = 0 := by
    intro w _ hw0 k hk
    have hlt : (k : ℕ) < 4 := by fin_cases k <;> simp [S6] at hk ⊢
    have hkeq : k = Fin.castAdd 2 ⟨k.val, hlt⟩ := Fin.ext rfl
    rw [hkeq]; simp only [π96, Fin.append_left]
    apply hw0
    generalize hj : Fin.natAdd 5 ⟨k.val, hlt⟩ = j
    have hjv : j.val = 5 + k.val := by rw [← hj]; rfl
    have : (5 : ℕ) ≤ j.val := by omega
    fin_cases j <;> simp [T9] at this ⊢
  let y₁ : ℂ × P9Pt → (Fin 4 → ℂ) := fun u => d3bPointEquiv.symm (R₁.lift.rayPoint u.1 i u.2 0)
  let y₂ : ℂ × P9Pt → (Fin 4 → ℂ) := fun u => d3bPointEquiv.symm (R₂.lift.rayPoint u.1 i u.2 0)
  have hy_an : ∀ a : Fin 4, AnalyticOnNhd ℂ (fun u => y₁ u a) (ball 0 rε' ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun u => y₂ u a) (ball 0 rε' ×ˢ U) := fun a =>
    ⟨(hRayAn i).1 (finProdFinEquiv.symm a) |>.1, (hRayAn i).1 (finProdFinEquiv.symm a) |>.2⟩
  have hy_mem : ∀ u ∈ ball (0 : ℂ) rε' ×ˢ U, Fin.append u.2 (y₁ u) ∈ V9 ∧ Fin.append u.2 (y₂ u) ∈ V9 := by
    intro u hu
    have hbd := (hRayAn i).2 u hu
    constructor
    · refine ⟨by simpa [Fin.append_left] using hu.2, fun a => ?_⟩
      rw [Fin.append_right]; exact lt_of_le_of_lt (norm_le_pi_norm (R₁.lift.rayPoint u.1 i u.2 0) (finProdFinEquiv.symm a)) hbd.1
    · refine ⟨by simpa [Fin.append_left] using hu.2, fun a => ?_⟩
      rw [Fin.append_right]; exact lt_of_le_of_lt (norm_le_pi_norm (R₂.lift.rayPoint u.1 i u.2 0) (finProdFinEquiv.symm a)) hbd.2
  let H_of : (ℂ × (Fin 6 → ℂ) → ℂ) → ℂ × (Fin 9 → ℂ) → (Fin 4 → ℂ) := fun G u =>
    ![J_of G (u.1, π96 u.2) 0 - u.2 0, J_of G (u.1, π96 u.2) 1 - u.2 1,
      J_of G (u.1, π96 u.2) 3 - u.2 3, u.2 (Fin.natAdd 5 (finProdFinEquiv (p1Other i.2, p1Other i.1)))]
  let r₁ : ℂ × P9Pt → (Fin 4 → ℂ) := fun u => H_of G1 (u.1, Fin.append u.2 (y₁ u))
  let r₂ : ℂ × P9Pt → (Fin 4 → ℂ) := fun u => H_of G2 (u.1, Fin.append u.2 (y₂ u))
  let F₁ : ℂ × (Fin 9 → ℂ) → (Fin 4 → ℂ) := fun u a => H_of G1 u a - r₁ (u.1, fun k : Fin 5 => u.2 (Fin.castAdd 4 k)) a
  let F₂ : ℂ × (Fin 9 → ℂ) → (Fin 4 → ℂ) := fun u a => H_of G2 u a - r₂ (u.1, fun k : Fin 5 => u.2 (Fin.castAdd 4 k)) a
  have hH_an : ∀ (G : ℂ × (Fin 6 → ℂ) → ℂ), AnalyticOnNhd ℂ G (ball 0 rε' ×ˢ U6s) →
      ∀ a : Fin 4, AnalyticOnNhd ℂ (fun u => H_of G u a) (ball 0 rε' ×ˢ V9) := by
    intro G hG a
    have hπu : ∀ u ∈ ball (0 : ℂ) rε' ×ˢ V9, AnalyticAt ℂ (fun v : ℂ × (Fin 9 → ℂ) => (v.1, π96 v.2)) u :=
      fun u hu => analyticAt_fst.prod (d3b_an_pi fun k => d3b_an_comp_of analyticAt_snd (hπ_an k u.2 hu.2))
    fin_cases a
    · exact fun u hu => d3b_an_sub (d3b_an_comp_of (hπu u hu) (hJ_an G hG 0 (u.1, π96 u.2) ⟨hu.1, hπ_maps hu.2⟩))
        (d3b_an_comp_of analyticAt_snd (d3b_an_proj 0 u.2))
    · exact fun u hu => d3b_an_sub (d3b_an_comp_of (hπu u hu) (hJ_an G hG 1 (u.1, π96 u.2) ⟨hu.1, hπ_maps hu.2⟩))
        (d3b_an_comp_of analyticAt_snd (d3b_an_proj 1 u.2))
    · exact fun u hu => d3b_an_sub (d3b_an_comp_of (hπu u hu) (hJ_an G hG 3 (u.1, π96 u.2) ⟨hu.1, hπ_maps hu.2⟩))
        (d3b_an_comp_of analyticAt_snd (d3b_an_proj 3 u.2))
    · exact fun u _ => d3b_an_comp_of analyticAt_snd (d3b_an_proj _ u.2)
  have hr_an : ∀ a : Fin 4, AnalyticOnNhd ℂ (fun u => r₁ u a) (ball 0 rε' ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun u => r₂ u a) (ball 0 rε' ×ˢ U) := by
    intro a
    constructor
    · intro u hu
      refine d3b_an_comp_of (analyticAt_fst.prod (d3b_an_pi fun k => Fin.addCases (m := 5) (n := 4)
          (fun s => by
            have h : (fun v : ℂ × P9Pt => Fin.append v.2 (y₁ v) (Fin.castAdd 4 s)) = fun v => v.2 s := funext fun v => Fin.append_left _ _ s
            rw [h]; exact d3b_an_comp_of analyticAt_snd (d3b_an_proj s u.2))
          (fun b => by
            have h : (fun v : ℂ × P9Pt => Fin.append v.2 (y₁ v) (Fin.natAdd 5 b)) = fun v => y₁ v b := funext fun v => Fin.append_right _ _ b
            rw [h]; exact (hy_an b).1 u hu) k)) (hH_an G1 hG1_an a (u.1, Fin.append u.2 (y₁ u)) ⟨hu.1, (hy_mem u hu).1⟩)
    · intro u hu
      refine d3b_an_comp_of (analyticAt_fst.prod (d3b_an_pi fun k => Fin.addCases (m := 5) (n := 4)
          (fun s => by
            have h : (fun v : ℂ × P9Pt => Fin.append v.2 (y₂ v) (Fin.castAdd 4 s)) = fun v => v.2 s := funext fun v => Fin.append_left _ _ s
            rw [h]; exact d3b_an_comp_of analyticAt_snd (d3b_an_proj s u.2))
          (fun b => by
            have h : (fun v : ℂ × P9Pt => Fin.append v.2 (y₂ v) (Fin.natAdd 5 b)) = fun v => y₂ v b := funext fun v => Fin.append_right _ _ b
            rw [h]; exact (hy_an b).2 u hu) k)) (hH_an G2 hG2_an a (u.1, Fin.append u.2 (y₂ u)) ⟨hu.1, (hy_mem u hu).2⟩)
  -- Key: `jetTrunc M (fun ε => r_k (ε, z) a) = 0` for all `z ∈ U` and `a : Fin 4`!
  have hr_zero_jt : ∀ (is1 : Bool) (z : P9Pt), z ∈ U → ∀ a : Fin 4,
      jetTrunc M (fun ε => (if is1 then r₁ (ε, z) else r₂ (ε, z)) a) = 0 := by
    intro is1 z hz a
    have hzCh := hTubeSub i hz
    have hslice_a3 : jetTrunc M (fun ε => (if is1 then r₁ (ε, z) else r₂ (ε, z)) 3) = 0 := by
      cases is1
      · change jetTrunc M (fun ε => (Fin.append z (y₂ (ε, z))) (Fin.natAdd 5 (finProdFinEquiv (p1Other i.2, p1Other i.1)))) = 0
        simp only [Fin.append_right, y₂, d3b_fromPoint_toPoint_symm]
        exact (hSlice₂ i z hzCh.2).2.2
      · change jetTrunc M (fun ε => (Fin.append z (y₁ (ε, z))) (Fin.natAdd 5 (finProdFinEquiv (p1Other i.2, p1Other i.1)))) = 0
        simp only [Fin.append_right, y₁, d3b_fromPoint_toPoint_symm]
        exact (hSlice₁ i z hzCh.1).2.2
    have hinc_m : ∀ (m : Fin 5),
        jetTrunc M (fun ε => J_of (if is1 then G1 else G2) (ε, π96 (Fin.append z ((if is1 then y₁ else y₂) (ε, z)))) m - z m) = 0 := by
      intro m
      let Φ : ℂ × K5Dir → ℂ := fun p =>
        J_of (if is1 then G1 else G2) (p.1, Fin.append ((if is1 then y₁ else y₂) (p.1, z)) p.2) m
      have hΦ_an : AnalyticAt ℂ Φ (0, ![z 2, z 4]) := by
        have hG_an_b : AnalyticOnNhd ℂ (if is1 then G1 else G2) (ball 0 rε' ×ˢ U6s) := by
          cases is1; exact hG2_an; exact hG1_an
        have h0mem : (0, Fin.append ((if is1 then y₁ else y₂) (0, z)) ![z 2, z 4]) ∈ ball (0 : ℂ) rε' ×ˢ U6s := by
          refine ⟨Metric.mem_ball_self hrε', fun k => ?_,
            by dsimp only; rw [d3b_append_4]; exact lt_trans hz.2.2.2.1 hRtube_box,
            by dsimp only; rw [d3b_append_5]; exact lt_trans hz.2.2.2.2 hRtube_box⟩
          have hbd := (hRayAn i).2 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩
          dsimp only; rw [Fin.append_left]; cases is1
          · exact lt_of_le_of_lt (norm_le_pi_norm (R₂.lift.rayPoint 0 i z 0) (finProdFinEquiv.symm k)) hbd.2
          · exact lt_of_le_of_lt (norm_le_pi_norm (R₁.lift.rayPoint 0 i z 0) (finProdFinEquiv.symm k)) hbd.1
        have hmapΦ : AnalyticAt ℂ (fun p : ℂ × K5Dir => (p.1, Fin.append ((if is1 then y₁ else y₂) (p.1, z)) p.2)) (0, ![z 2, z 4]) :=
          (analyticAt_fst (p := ((0 : ℂ), (![z 2, z 4] : K5Dir)))).prod
            (d3b_an_pi (u := ((0 : ℂ), (![z 2, z 4] : K5Dir))) fun k => Fin.addCases (m := 4) (n := 2)
              (fun b => by
                have h : (fun p : ℂ × K5Dir => Fin.append ((if is1 then y₁ else y₂) (p.1, z)) p.2 (Fin.castAdd 2 b)) =
                    fun p => (if is1 then y₁ else y₂) (p.1, z) b := funext fun p => Fin.append_left _ _ b
                rw [h]
                have hya : AnalyticAt ℂ (fun ε => (if is1 then y₁ else y₂) (ε, z) b) 0 := by
                  cases is1
                  · exact d3b_an_slice_fst ((hy_an b).2 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩)
                  · exact d3b_an_slice_fst ((hy_an b).1 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩)
                exact d3b_an_comp_of (analyticAt_fst (p := ((0 : ℂ), (![z 2, z 4] : K5Dir)))) hya)
              (fun s => by
                have h : (fun p : ℂ × K5Dir => Fin.append ((if is1 then y₁ else y₂) (p.1, z)) p.2 (Fin.natAdd 4 s)) =
                    fun p => p.2 s := funext fun p => Fin.append_right _ _ s
                rw [h]; exact d3b_an_comp_of (analyticAt_snd (p := ((0 : ℂ), (![z 2, z 4] : K5Dir)))) (d3b_an_proj s ![z 2, z 4])) k)
        exact d3b_an_comp_of hmapΦ (hJ_an _ hG_an_b m _ h0mem)
      have hrep := hRepDir is1 i z hz Φ hΦ_an
      have hπeq : ∀ ε, π96 (Fin.append z ((if is1 then y₁ else y₂) (ε, z))) =
          Fin.append ((if is1 then y₁ else y₂) (ε, z)) ![z 2, z 4] := fun ε => by
        ext k; refine Fin.addCases (m := 4) (n := 2) (fun b => by simp [π96, Fin.append_left, Fin.append_right])
          (fun s => by
            simp only [π96, Fin.append_right]
            fin_cases s
            · show (Fin.append z ((if is1 then y₁ else y₂) (ε, z))) (Fin.castAdd 4 2) = z 2; exact Fin.append_left _ _ 2
            · show (Fin.append z ((if is1 then y₁ else y₂) (ε, z))) (Fin.castAdd 4 4) = z 4; exact Fin.append_left _ _ 4) k
      have hPhi_eq : (fun ε => Φ (ε, ![(if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).1,
          (if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).2])) =ᶠ[𝓝 (0 : ℂ)]
          (fun ε => k5Jet1 ((if is1 then R₁.lift.graph else R₂.lift.graph) ε i
            ((if is1 then R₁.lift.rayPoint else R₂.lift.rayPoint) ε i z 0))
            ![(if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).1,
              (if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).2] m) := by
        have hdirC : ContinuousAt (fun ε => ![(if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).1,
            (if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).2]) 0 := by
          cases is1
          · have hA := d3b_an_slice_fst ((hAn₂.2.2.2.1 i z (Or.inl hzCh.2) 0 (hRay0₂ i z hzCh.2)).2.1)
            exact continuousAt_pi.mpr fun s => by fin_cases s <;> [exact continuousAt_fst.comp hA.continuousAt; exact continuousAt_snd.comp hA.continuousAt]
          · have hA := d3b_an_slice_fst ((hAn₁.2.2.2.1 i z (Or.inl hzCh.1) 0 (hRay0₁ i z hzCh.1)).2.1)
            exact continuousAt_pi.mpr fun s => by fin_cases s <;> [exact continuousAt_fst.comp hA.continuousAt; exact continuousAt_snd.comp hA.continuousAt]
        have hq0b : (![(if is1 then R₁.lift.rayDir 0 i z 0 else R₂.lift.rayDir 0 i z 0).1,
            (if is1 then R₁.lift.rayDir 0 i z 0 else R₂.lift.rayDir 0 i z 0).2] : K5Dir) ∈
            {q : K5Dir | ‖q 0‖ < R_box ∧ ‖q 1‖ < R_box} := by
          have h0 : (if is1 then R₁.lift.rayDir 0 i z 0 else R₂.lift.rayDir 0 i z 0) = (z 2, z 4) := by
            cases is1; exact (hSlice₂ i z hzCh.2).2.1; exact (hSlice₁ i z hzCh.1).2.1
          simp [h0, lt_trans hz.2.2.2.1 hRtube_box, lt_trans hz.2.2.2.2 hRtube_box]
        have hOp : IsOpen {q : K5Dir | ‖q 0‖ < R_box ∧ ‖q 1‖ < R_box} :=
          (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_apply 1)) continuous_const)
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrε'), hdirC.preimage_mem_nhds (hOp.mem_nhds hq0b)] with ε hε hqb
        have hbd := (hRayAn i).2 (ε, z) ⟨hε, hz⟩
        cases is1
        · have hu : (ε, Fin.append (y₂ (ε, z)) ![(R₂.lift.rayDir ε i z 0).1, (R₂.lift.rayDir ε i z 0).2]) ∈ ball 0 rε' ×ˢ U6s :=
            ⟨hε, fun k => by
                dsimp only; rw [Fin.append_left]; exact lt_of_le_of_lt (norm_le_pi_norm (R₂.lift.rayPoint ε i z 0) (finProdFinEquiv.symm k)) hbd.2,
              by dsimp only; rw [d3b_append_4]; exact hqb.1,
              by dsimp only; rw [d3b_append_5]; exact hqb.2⟩
          have h1 := congrFun (hJ_eq G2 R₂.lift.graph (fun _ => rfl) hG2_an _ hu) m
          simpa only [Φ, Bool.false_eq_true, ↓reduceIte, Fin.append_left, d3b_append_4, d3b_append_5,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, y₂, d3b_fromPoint_toPoint_symm] using h1
        · have hu : (ε, Fin.append (y₁ (ε, z)) ![(R₁.lift.rayDir ε i z 0).1, (R₁.lift.rayDir ε i z 0).2]) ∈ ball 0 rε' ×ˢ U6s :=
            ⟨hε, fun k => by
                dsimp only; rw [Fin.append_left]; exact lt_of_le_of_lt (norm_le_pi_norm (R₁.lift.rayPoint ε i z 0) (finProdFinEquiv.symm k)) hbd.1,
              by dsimp only; rw [d3b_append_4]; exact hqb.1,
              by dsimp only; rw [d3b_append_5]; exact hqb.2⟩
          have h1 := congrFun (hJ_eq G1 R₁.lift.graph (fun _ => rfl) hG1_an _ hu) m
          simpa only [Φ, ↓reduceIte, Fin.append_left, d3b_append_4, d3b_append_5,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, y₁, d3b_fromPoint_toPoint_symm] using h1
      have hjt_inc : jetTrunc M (fun ε => Φ (ε, ![z 2, z 4])) = jetTrunc M (fun _ => z m) := by
        rw [← hrep]
        have hcongr : jetTrunc M (fun ε => Φ (ε, ![(if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).1,
            (if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).2])) =
            jetTrunc M (fun ε => k5Jet1 ((if is1 then R₁.lift.graph else R₂.lift.graph) ε i
              ((if is1 then R₁.lift.rayPoint else R₂.lift.rayPoint) ε i z 0))
              ![(if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).1,
                (if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).2] m) := by
          apply (hBasic M).2.2.2.2.2; intro l hl
          rw [hTrunc M _ l, hTrunc M _ l]; simp only [hl, ↓reduceIte]
          exact d3b_ampTaylorCoeff_congr_eq hPhi_eq l
        rw [hcongr]
        cases is1
        · exact (hSR₂.2.2.1.2.2.2.2.2 i i z (by rw [(hFC₂.2.2.1 i).1]; exact hzCh.2)).2.2.1 0 (hRay0₂ i z hzCh.2) m
        · exact (hSR₁.2.2.1.2.2.2.2.2 i i z (by rw [(hFC₁.2.2.1 i).1]; exact hzCh.1)).2.2.1 0 (hRay0₁ i z hzCh.1) m
      have hAnPhi0 : AnalyticAt ℂ (fun ε => Φ (ε, ![z 2, z 4])) 0 := d3b_an_slice_fst hΦ_an
      apply (hBasic M).2.2.2.2.2; intro l hl
      rw [hTrunc M _ l]; simp only [hl, ↓reduceIte, show jetCoeff M 0 l = 0 from by
        have hz := (hBasic M).2.2.2.1 0 l; rw [map_zero] at hz; simp [hz]]
      have hrew : (fun ε => J_of (if is1 then G1 else G2) (ε, π96 (Fin.append z ((if is1 then y₁ else y₂) (ε, z)))) m - z m) =
          (fun ε => Φ (ε, ![z 2, z 4]) - z m) := funext fun ε => by simp [Φ, hπeq ε]
      rw [hrew, d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hAnPhi0 analyticAt_const l]
      have h1 := congrArg (fun v => jetCoeff M v l) hjt_inc
      rw [hTrunc M _ l, hTrunc M _ l] at h1; simp only [hl, ↓reduceIte] at h1
      rw [h1, sub_self]
    fin_cases a
    · cases is1
      · change jetTrunc M (fun ε => J_of G2 (ε, π96 (Fin.append z (y₂ (ε, z)))) 0 - (Fin.append z (y₂ (ε, z))) (Fin.castAdd 4 0)) = 0
        simp only [Fin.append_left]; exact hinc_m 0
      · change jetTrunc M (fun ε => J_of G1 (ε, π96 (Fin.append z (y₁ (ε, z)))) 0 - (Fin.append z (y₁ (ε, z))) (Fin.castAdd 4 0)) = 0
        simp only [Fin.append_left]; exact hinc_m 0
    · cases is1
      · change jetTrunc M (fun ε => J_of G2 (ε, π96 (Fin.append z (y₂ (ε, z)))) 1 - (Fin.append z (y₂ (ε, z))) (Fin.castAdd 4 1)) = 0
        simp only [Fin.append_left]; exact hinc_m 1
      · change jetTrunc M (fun ε => J_of G1 (ε, π96 (Fin.append z (y₁ (ε, z)))) 1 - (Fin.append z (y₁ (ε, z))) (Fin.castAdd 4 1)) = 0
        simp only [Fin.append_left]; exact hinc_m 1
    · cases is1
      · change jetTrunc M (fun ε => J_of G2 (ε, π96 (Fin.append z (y₂ (ε, z)))) 3 - (Fin.append z (y₂ (ε, z))) (Fin.castAdd 4 3)) = 0
        simp only [Fin.append_left]; exact hinc_m 3
      · change jetTrunc M (fun ε => J_of G1 (ε, π96 (Fin.append z (y₁ (ε, z)))) 3 - (Fin.append z (y₁ (ε, z))) (Fin.castAdd 4 3)) = 0
        simp only [Fin.append_left]; exact hinc_m 3
    · exact hslice_a3
  -- Now verify all hypotheses of Engine Clause 4 (`hEng.2.2.2.1`) for `F₁, F₂, y₁, y₂`!
  have hF_an : ∀ a : Fin 4, AnalyticOnNhd ℂ (fun u => F₁ u a) (ball 0 rε' ×ˢ V9) ∧
      AnalyticOnNhd ℂ (fun u => F₂ u a) (ball 0 rε' ×ˢ V9) := fun a =>
    ⟨fun u hu => d3b_an_sub (hH_an G1 hG1_an a u hu) (d3b_an_comp_of (analyticAt_fst.prod (d3b_an_pi fun k => d3b_an_comp_of analyticAt_snd (d3b_an_proj (Fin.castAdd 4 k) u.2))) ((hr_an a).1 (u.1, fun k => u.2 (Fin.castAdd 4 k)) ⟨hu.1, hu.2.1⟩)),
     fun u hu => d3b_an_sub (hH_an G2 hG2_an a u hu) (d3b_an_comp_of (analyticAt_fst.prod (d3b_an_pi fun k => d3b_an_comp_of analyticAt_snd (d3b_an_proj (Fin.castAdd 4 k) u.2))) ((hr_an a).2 (u.1, fun k => u.2 (Fin.castAdd 4 k)) ⟨hu.1, hu.2.1⟩))⟩
  have hF_jet : ∀ a : Fin 4, D3bJetEq T9 V9 M D (fun u => F₁ u a) (fun u => F₂ u a) := by
    intro a l hl
    have hr_diff0 : ∀ z ∈ U, ampTaylorCoeff (fun ε => r₁ (ε, z) a - r₂ (ε, z) a) l = 0 := by
      intro z hz
      rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
        (d3b_an_slice_fst ((hr_an a).1 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩))
        (d3b_an_slice_fst ((hr_an a).2 (0, z) ⟨Metric.mem_ball_self hrε', hz⟩)) l]
      have h1 := congrArg (fun v => jetCoeff M v l) (hr_zero_jt true z hz a)
      have h2 := congrArg (fun v => jetCoeff M v l) (hr_zero_jt false z hz a)
      have hz0 : jetCoeff M 0 l = 0 := by have h := (hBasic M).2.2.2.1 0 l; rw [map_zero] at h; simp [h]
      rw [hTrunc M _ l, hz0] at h1 h2; simp only [hl, ↓reduceIte, Bool.false_eq_true] at h1 h2
      rw [h1, h2, sub_self]
    have hH_mem : (fun w => ampTaylorCoeff (fun ε => H_of G1 (ε, w) a - H_of G2 (ε, w) a) l) ∈ k5LocIdeal T9 V9 (D + 1) := by
      fin_cases a
      · have h1 := hEng.2.2.1.1 9 6 T9 S6 V9 U6s π96 (D + 1) _ hV9_open hU6s_open hπ_an hπ_maps hπ_zero (hJ_jet 0 l hl)
        exact (hId 9 T9 V9 hV9_open).2.2.2.2.2.2.2.2.2.1 _ _ _ h1 fun w _ => by congr 1; funext ε; simp [H_of]
      · have h1 := hEng.2.2.1.1 9 6 T9 S6 V9 U6s π96 (D + 1) _ hV9_open hU6s_open hπ_an hπ_maps hπ_zero (hJ_jet 1 l hl)
        exact (hId 9 T9 V9 hV9_open).2.2.2.2.2.2.2.2.2.1 _ _ _ h1 fun w _ => by congr 1; funext ε; simp [H_of]
      · have h1 := hEng.2.2.1.1 9 6 T9 S6 V9 U6s π96 (D + 1) _ hV9_open hU6s_open hπ_an hπ_maps hπ_zero (hJ_jet 3 l hl)
        exact (hId 9 T9 V9 hV9_open).2.2.2.2.2.2.2.2.2.1 _ _ _ h1 fun w _ => by congr 1; funext ε; simp [H_of]
      · exact (hId 9 T9 V9 hV9_open).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero hV9_open _) fun w _ => by simp [H_of, ampTaylorCoeff]
    refine (hId 9 T9 V9 hV9_open).2.2.2.2.2.2.2.2.2.1 _ _ _ hH_mem fun w hw => ?_
    have hrew : (fun ε => F₁ (ε, w) a - F₂ (ε, w) a) = (fun ε => (H_of G1 (ε, w) a - H_of G2 (ε, w) a) -
        (r₁ (ε, fun k => w (Fin.castAdd 4 k)) a - r₂ (ε, fun k => w (Fin.castAdd 4 k)) a)) := funext fun ε => by simp [F₁, F₂]; ring
    rw [hrew, d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
      (d3b_an_sub (d3b_an_slice_fst (hH_an G1 hG1_an a (0, w) ⟨Metric.mem_ball_self hrε', hw⟩))
        (d3b_an_slice_fst (hH_an G2 hG2_an a (0, w) ⟨Metric.mem_ball_self hrε', hw⟩)))
      (d3b_an_sub (d3b_an_slice_fst ((hr_an a).1 (0, fun k => w (Fin.castAdd 4 k)) ⟨Metric.mem_ball_self hrε', hw.1⟩))
        (d3b_an_slice_fst ((hr_an a).2 (0, fun k => w (Fin.castAdd 4 k)) ⟨Metric.mem_ball_self hrε', hw.1⟩))) l,
      hr_diff0 _ hw.1, sub_zero]
  -- Check invertibility of the 4×4 `y`-Jacobian of `F₁(0, z, y)` at `(z, y₁(0, z))` via helper!
  have hJac_det : ∀ z ∈ U, (Matrix.of fun a b : Fin 4 =>
      k5PD (Fin.natAdd 5 b) (fun w => F₁ (0, w) a) (Fin.append z (y₁ (0, z)))).det ≠ 0 := fun z hz =>
    d3b_clause4_step4_jac_det hrε' hrPt h1R' hRbox_R' hrPt_s_le i U V9 hV9_open
      (fun _ hw => hw) (fun w hw => hπ_maps hw) (R₁.lift.graph 0 i)
      (fun x hx q hq => ((hFlat0 x hx).2.2 i q hq).1) r₁ (fun a => (hr_an a).1) (fun w => F₁ (0, w))
      (fun w hw => by
        have hJ := hJ_eq G1 R₁.lift.graph (fun _ => rfl) hG1_an (0, π96 w) ⟨Metric.mem_ball_self hrε', hπ_maps hw⟩
        exact ⟨by change (J_of G1 (0, π96 w) 0 - w 0) - _ = _; rw [hJ],
          by change (J_of G1 (0, π96 w) 1 - w 1) - _ = _; rw [hJ],
          by change (J_of G1 (0, π96 w) 3 - w 3) - _ = _; rw [hJ], rfl⟩)
      z (y₁ (0, z)) (hy_mem (0, z) ⟨Metric.mem_ball_self hrε', hz⟩).1
  -- Apply Engine Clause 4 (`hEng.2.2.2.1`) to get `y₁, y₂` jet agreement to order `D - M * (M + 1)`!
  have hy_jet : ∀ a : Fin 4, D3bJetEq S5 U M (D - M * (M + 1)) (fun u => y₁ u a) (fun u => y₂ u a) :=
    hEng.2.2.2.1 5 4 S5 T9 U V9 rε' M D F₁ F₂ y₁ y₂ hUopen hV9_open hrε' (by omega)
      (fun a => (hF_an a).1) (fun a => (hF_an a).2) hF_jet
      (fun a => (hy_an a).1) (fun a => (hy_an a).2) hy_mem
      (fun z hz => by dsimp only [y₁, y₂]; rw [(hSlice₁ i z (hTubeSub i hz).1).1, (hSlice₂ i z (hTubeSub i hz).2).1])
      (fun z hz hz0 j hj => by
        have hy0 : y₁ (0, z) = 0 := by
          ext a; simp only [y₁, (hSlice₁ i z (hTubeSub i hz).1).1, Pi.zero_apply]
          have h0 : z 0 = 0 := hz0 0 (by decide)
          have h1 : z 1 = 0 := hz0 1 (by decide)
          have h3 : z 3 = 0 := hz0 3 (by decide)
          change ft2RayBase i z (finProdFinEquiv.symm a) = 0
          unfold ft2RayBase ft2Coord; simp [h0, h1, h3]
        revert hj
        refine Fin.addCases (m := 5) (n := 4) (fun s hj => by
          rw [Fin.append_left]; apply hz0 s
          fin_cases s <;> simp [S5, T9] at hj ⊢) (fun b _ => by rw [Fin.append_right, hy0]; rfl) j)
      (fun u _ => by
        have h1 : (fun k : Fin 5 => Fin.append u.2 (y₁ u) (Fin.castAdd 4 k)) = u.2 :=
          funext fun k => Fin.append_left u.2 (y₁ u) k
        have h2 : (fun k : Fin 5 => Fin.append u.2 (y₂ u) (Fin.castAdd 4 k)) = u.2 :=
          funext fun k => Fin.append_left u.2 (y₂ u) k
        ext a; dsimp only [F₁, F₂]; rw [h1, h2]
        exact (sub_self (r₁ u a)).trans (sub_self (r₂ u a)).symm)
      hJac_det
  exact hy_jet

/-- Clause 4 of `T_5_9_stage_graph_metric_prefix_v1`: Graph + AuxMetric + Density + Slice → Cauchy State. -/
private theorem d3b_clause4_cauchy_state
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hSD : T_6_jet_coeff_spatial_deriv)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    (M d : ℕ) :
    ∃ D : ℕ,
      ∀ (C₁ C₂ : GenerationStage M) (R₁ R₂ : SourceStageReadout) (rε rPt R' : ℝ),
        0 < rε → 0 < rPt → 1 < R' →
        rPt ≤ min R₁.pointRadius R₂.pointRadius →
        R' ≤ min R₁.directionRadius R₂.directionRadius →
        IsFiniteContactStage C₁ → IsFiniteContactStage C₂ →
        IsSourceStageReadout C₁ R₁ → IsSourceStageReadout C₂ R₂ →
        IsAnalyticSourceReadout C₁ R₁ → IsAnalyticSourceReadout C₂ R₂ →
        (∀ x ∈ ball (0 : MPt) rPt,
          R₁.lift.density 0 x = 1 ∧ R₂.lift.density 0 x = 1 ∧
          ∀ i (q : K5Dir), ‖q‖ < R' →
            R₁.lift.graph 0 i x q = ft2FlatScalar i x q ∧
            R₂.lift.graph 0 i x q = ft2FlatScalar i x q) →
        (∀ i, ∀ z ∈ C₁.chart i, (0 : ℂ) ∈ R₁.rayDomain i z) →
        (∀ i, ∀ z ∈ C₂.chart i, (0 : ℂ) ∈ R₂.rayDomain i z) →
        (∀ i, ∀ z ∈ C₁.chart i,
          R₁.lift.rayPoint 0 i z 0 = ft2RayBase i z ∧
          R₁.lift.rayDir 0 i z 0 = (z 2, z 4) ∧
          jetTrunc M (fun ε => R₁.lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0) →
        (∀ i, ∀ z ∈ C₂.chart i,
          R₂.lift.rayPoint 0 i z 0 = ft2RayBase i z ∧
          R₂.lift.rayDir 0 i z 0 = (z 2, z 4) ∧
          jetTrunc M (fun ε => R₂.lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0) →
        (∀ i, ∀ l ≤ M,
          (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
            R₁.lift.graph ε i (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5] -
            R₂.lift.graph ε i (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5]) l) ∈
          k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6))
            {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧
              ‖w 4‖ < R' ∧ ‖w 5‖ < R'} (D + 1)) →
        (∀ a b : Index,
          AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
            R₁.lift.auxMetric u.1 (fun idx => u.2 (finProdFinEquiv idx)) a b)
            (ball 0 rε ×ˢ ball 0 rPt) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
            R₂.lift.auxMetric u.1 (fun idx => u.2 (finProdFinEquiv idx)) a b)
            (ball 0 rε ×ˢ ball 0 rPt) ∧
          (∀ x ∈ ball (0 : MPt) rPt,
            R₁.lift.auxMetric 0 x a b = FixedTangent.metric a b ∧
            R₂.lift.auxMetric 0 x a b = FixedTangent.metric a b) ∧
          ∀ l ≤ M,
            (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε =>
              R₁.lift.auxMetric ε (fun idx => y (finProdFinEquiv idx)) a b -
              R₂.lift.auxMetric ε (fun idx => y (finProdFinEquiv idx)) a b) l) ∈
            k5LocIdeal Finset.univ (ball (0 : Fin 4 → ℂ) rPt) (D + 1)) →
        SpatialJetEqAtMarkV2 M D C₁.density C₂.density →
        ∃ δ' R'' : ℝ, 0 < δ' ∧ 1 < R'' ∧
          (∀ i, k5Tube δ' R'' ⊆ C₁.chart i ∩ C₂.chart i) ∧
          ∀ i, ∀ s : Fin 2,
            ContactNormalJetEq M d (k5Tube δ' R'')
              (fun z => C₁.cauchy i z s) (fun z => C₂.cauchy i z s) := by
  let _ := hSD
  refine ⟨d + M * (M + 1) + M + 1, ?_⟩
  let D : ℕ := d + M * (M + 1) + M + 1
  intro C₁ C₂ R₁ R₂ rε rPt R' hrε hrPt h1R' hrPt_le hR'_le hFC₁ hFC₂ hSR₁ hSR₂ hAn₁ hAn₂
    hFlat0 hRay0₁ hRay0₂ hSlice₁ hSlice₂ hGrJet hAux hDenJet
  let S6 : Finset (Fin 6) := {0, 1, 2, 3}
  let U6 : Set (Fin 6 → ℂ) := {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}
  have hU6_open : IsOpen U6 := by
    have h1 : IsOpen {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt} := by
      rw [show {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt} =
          ⋂ k : Fin 4, {w : Fin 6 → ℂ | ‖w (Fin.castAdd 2 k)‖ < rPt} by ext; simp]
      exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
    exact h1.inter ((isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply 5)) continuous_const))
  -- Step 1: Common `(r_d, R_box, R_tube, δ', rε')` where density, auxMetric, auxMetricᵀ⁻¹ (invertible), graph, and rayPoint(·, 0) are jointly analytic!
  have hη_det : (FixedTangent.metric : Matrix Index Index ℂ).det ≠ 0 :=
    isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)
  have hDenBox : ∃ r_d > (0 : ℝ), r_d ≤ min rε rPt ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₁.lift.density q.1 (d3bPointEquiv q.2)) (ball 0 r_d ×ˢ ball 0 r_d) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₂.lift.density q.1 (d3bPointEquiv q.2)) (ball 0 r_d ×ˢ ball 0 r_d) ∧
      ∀ q ∈ ball (0 : ℂ) r_d ×ˢ ball (0 : Fin 4 → ℂ) r_d,
        ((R₁.lift.auxMetric q.1 (d3bPointEquiv q.2))ᵀ).det ≠ 0 ∧
        ((R₂.lift.auxMetric q.1 (d3bPointEquiv q.2))ᵀ).det ≠ 0 := by
    have hmap0 : AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => (q.1, d3bPointEquiv q.2)) (0, 0) :=
      analyticAt_fst.prod (d3b_an_comp_of (analyticAt_snd (p := ((0 : ℂ), (0 : Fin 4 → ℂ)))) (d3bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (0 : Fin 4 → ℂ)))
    have hD1 : AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₁.lift.density q.1 (d3bPointEquiv q.2)) (0, 0) :=
      d3b_an_comp_of hmap0 (by simpa using (hSR₁.2.2.2.1 0 (Metric.mem_ball_self hSR₁.1)).1)
    have hD2 : AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₂.lift.density q.1 (d3bPointEquiv q.2)) (0, 0) :=
      d3b_an_comp_of hmap0 (by simpa using (hSR₂.2.2.2.1 0 (Metric.mem_ball_self hSR₂.1)).1)
    have hA1_0 : R₁.lift.auxMetric 0 0 = FixedTangent.metric := by
      ext a b; exact ((hAux a b).2.2.1 0 (Metric.mem_ball_self hrPt)).1
    have hA2_0 : R₂.lift.auxMetric 0 0 = FixedTangent.metric := by
      ext a b; exact ((hAux a b).2.2.1 0 (Metric.mem_ball_self hrPt)).2
    have e1 := (d3b_an_matrix_det (A := fun q : ℂ × (Fin 4 → ℂ) => (R₁.lift.auxMetric q.1 (d3bPointEquiv q.2))ᵀ)
      fun a b => (hAux b a).1 (0, 0) ⟨Metric.mem_ball_self hrε, Metric.mem_ball_self hrPt⟩).continuousAt.eventually_ne
      (by simpa [Matrix.det_transpose, hA1_0] using hη_det)
    have e2 := (d3b_an_matrix_det (A := fun q : ℂ × (Fin 4 → ℂ) => (R₂.lift.auxMetric q.1 (d3bPointEquiv q.2))ᵀ)
      fun a b => (hAux b a).2.1 (0, 0) ⟨Metric.mem_ball_self hrε, Metric.mem_ball_self hrPt⟩).continuousAt.eventually_ne
      (by simpa [Matrix.det_transpose, hA2_0] using hη_det)
    have hev : ∀ᶠ q : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
        AnalyticAt ℂ (fun v : ℂ × (Fin 4 → ℂ) => R₁.lift.density v.1 (d3bPointEquiv v.2)) q ∧
        AnalyticAt ℂ (fun v : ℂ × (Fin 4 → ℂ) => R₂.lift.density v.1 (d3bPointEquiv v.2)) q ∧
        ((R₁.lift.auxMetric q.1 (d3bPointEquiv q.2))ᵀ).det ≠ 0 ∧
        ((R₂.lift.auxMetric q.1 (d3bPointEquiv q.2))ᵀ).det ≠ 0 := by
      filter_upwards [hD1.eventually_analyticAt, hD2.eventually_analyticAt, e1, e2] with q h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    rw [Metric.eventually_nhds_iff_ball] at hev
    obtain ⟨η, hη, hηb⟩ := hev
    let r_d := min η (min rε rPt)
    have hr_d : 0 < r_d := lt_min hη (lt_min hrε hrPt)
    have hsub : ∀ q ∈ ball (0 : ℂ) r_d ×ˢ ball (0 : Fin 4 → ℂ) r_d, q ∈ ball ((0 : ℂ), (0 : Fin 4 → ℂ)) η :=
      fun q hq => by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (min_le_left _ _),
          lt_of_lt_of_le (Metric.mem_ball.mp hq.2) (min_le_left _ _)⟩
    exact ⟨r_d, hr_d, min_le_right _ _,
      fun q hq => (hηb q (hsub q hq)).1, fun q hq => (hηb q (hsub q hq)).2.1,
      fun q hq => (hηb q (hsub q hq)).2.2⟩
  obtain ⟨r_d, hr_d, hr_d_le, hD1An, hD2An, hAuxDet⟩ := hDenBox
  obtain ⟨δ₁, R₁c, hδ₁, h1R₁c, hT1⟩ := hFC₁.1
  obtain ⟨δ₂, R₂c, hδ₂, h1R₂c, hT2⟩ := hFC₂.1
  let Rmin : ℝ := min R' (min R₁c R₂c)
  have h1Rmin : 1 < Rmin := lt_min h1R' (lt_min h1R₁c h1R₂c)
  let R_tube : ℝ := (2 + Rmin) / 3
  let R_box : ℝ := (1 + 2 * Rmin) / 3
  have h1Rtube : 1 < R_tube := by simp only [R_tube]; linarith
  have hRtube_box : R_tube < R_box := by simp only [R_tube, R_box]; linarith
  have hRbox_min : R_box < Rmin := by simp only [R_box]; linarith
  let rPt_s : ℝ := r_d / 2
  have hrPt_s : 0 < rPt_s := half_pos hr_d
  have hrPt_s_le : rPt_s ≤ rPt := le_trans (le_of_lt (half_lt_self hr_d)) (le_trans hr_d_le (min_le_right _ _))
  let δ' : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (min (rPt_s / (2 * (1 + R_tube))) (rPt_s / 4))
  have hδ' : 0 < δ' := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂))
    (lt_min (div_pos hrPt_s (by positivity)) (by positivity))
  have hTubeSub : ∀ i : K5Chart, k5Tube δ' R_tube ⊆ C₁.chart i ∩ C₂.chart i := by
    intro i z hz
    have hδ1 : δ' < δ₁ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hδ₁)
    have hδ2 : δ' < δ₂ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hδ₂)
    have hR1 : R_tube < R₁c := lt_of_lt_of_le (lt_trans hRtube_box hRbox_min) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hR2 : R_tube < R₂c := lt_of_lt_of_le (lt_trans hRtube_box hRbox_min) (le_trans (min_le_right _ _) (min_le_right _ _))
    exact ⟨hT1 i ⟨lt_trans hz.1 hδ1, lt_trans hz.2.1 hδ1, lt_trans hz.2.2.1 hδ1,
        lt_trans hz.2.2.2.1 hR1, lt_trans hz.2.2.2.2 hR1⟩,
      hT2 i ⟨lt_trans hz.1 hδ2, lt_trans hz.2.1 hδ2, lt_trans hz.2.2.1 hδ2,
        lt_trans hz.2.2.2.1 hR2, lt_trans hz.2.2.2.2 hR2⟩⟩
  -- Compact box `K6` for uniform graph analyticity on `ball 0 rε_g ×ˢ U6s`
  let U6s : Set (Fin 6 → ℂ) := {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_box ∧ ‖w 5‖ < R_box}
  have hU6s_open : IsOpen U6s := by
    have h1 : IsOpen {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s} := by
      rw [show {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s} =
          ⋂ k : Fin 4, {w : Fin 6 → ℂ | ‖w (Fin.castAdd 2 k)‖ < rPt_s} by ext; simp]
      exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
    exact h1.inter ((isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply 5)) continuous_const))
  have hU6s_sub : U6s ⊆ U6 := fun w hw =>
    ⟨fun k => lt_of_lt_of_le (hw.1 k) hrPt_s_le,
      lt_trans hw.2.1 (lt_of_lt_of_le hRbox_min (min_le_left _ _)),
      lt_trans hw.2.2 (lt_of_lt_of_le hRbox_min (min_le_left _ _))⟩
  have hGrBox : ∃ rε_g > (0 : ℝ), rε_g ≤ r_d ∧
      ∀ i : K5Chart,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
          R₁.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5])
          (ball 0 rε_g ×ˢ U6s) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
          R₂.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5])
          (ball 0 rε_g ×ˢ U6s) := by
    let K6 : Set (Fin 6 → ℂ) := {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ ≤ rPt_s) ∧ ‖w 4‖ ≤ R_box ∧ ‖w 5‖ ≤ R_box}
    have hK6_comp : IsCompact K6 := by
      have hcl : IsClosed K6 := by
        have h1 : IsClosed {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ ≤ rPt_s} := by
          rw [show {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ ≤ rPt_s} =
              ⋂ k : Fin 4, {w : Fin 6 → ℂ | ‖w (Fin.castAdd 2 k)‖ ≤ rPt_s} by ext; simp]
          exact isClosed_iInter fun k => isClosed_le (continuous_norm.comp (continuous_apply _)) continuous_const
        exact h1.inter ((isClosed_le (continuous_norm.comp (continuous_apply 4)) continuous_const).inter
          (isClosed_le (continuous_norm.comp (continuous_apply 5)) continuous_const))
      refine (isCompact_closedBall (0 : Fin 6 → ℂ) (max rPt_s R_box)).of_isClosed_subset hcl fun w hw => ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_of_le_left (le_of_lt hrPt_s))]
      intro k
      refine Fin.addCases (m := 4) (n := 2) (fun a => le_trans (hw.1 a) (le_max_left _ _))
        (fun b => by fin_cases b <;> [exact le_trans hw.2.1 (le_max_right _ _); exact le_trans hw.2.2 (le_max_right _ _)]) k
    have hmap : ∀ w : Fin 6 → ℂ, AnalyticAt ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
        (u.1, ((fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) : MPt), (![u.2 4, u.2 5] : K5Dir))) (0, w) := fun w =>
      analyticAt_fst.prod ((d3b_an_pi (u := ((0 : ℂ), w)) fun idx : Index => d3b_an_comp_of (analyticAt_snd (p := ((0 : ℂ), w))) (d3b_an_proj (Fin.castAdd 2 (finProdFinEquiv idx)) w)).prod
        (d3b_an_pi (u := ((0 : ℂ), w)) fun s : Fin 2 => by
          fin_cases s
          · change AnalyticAt ℂ (fun u : ℂ × (Fin 6 → ℂ) => u.2 4) (0, w)
            exact d3b_an_comp_of (analyticAt_snd (p := ((0 : ℂ), w))) (d3b_an_proj 4 w)
          · change AnalyticAt ℂ (fun u : ℂ × (Fin 6 → ℂ) => u.2 5) (0, w)
            exact d3b_an_comp_of (analyticAt_snd (p := ((0 : ℂ), w))) (d3b_an_proj 5 w)))
    have hloc : ∀ w ∈ K6, ∃ rw > (0 : ℝ), rw ≤ r_d ∧ ∃ δw > (0 : ℝ),
        ∀ u ∈ ball (0 : ℂ) rw ×ˢ ball w δw, ∀ i : K5Chart,
          AnalyticAt ℂ (fun v : ℂ × (Fin 6 → ℂ) =>
            R₁.lift.graph v.1 i (fun idx => v.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![v.2 4, v.2 5]) u ∧
          AnalyticAt ℂ (fun v : ℂ × (Fin 6 → ℂ) =>
            R₂.lift.graph v.1 i (fun idx => v.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![v.2 4, v.2 5]) u := by
      intro w hw
      have hx_in1 : (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ∈ ball (0 : MPt) R₁.pointRadius := by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hSR₁.1]; intro idx
        exact lt_of_le_of_lt (hw.1 _) (lt_of_lt_of_le (half_lt_self hr_d) (le_trans hr_d_le (le_trans (min_le_right _ _) (le_trans hrPt_le (min_le_left _ _)))))
      have hx_in2 : (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ∈ ball (0 : MPt) R₂.pointRadius := by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hSR₂.1]; intro idx
        exact lt_of_le_of_lt (hw.1 _) (lt_of_lt_of_le (half_lt_self hr_d) (le_trans hr_d_le (le_trans (min_le_right _ _) (le_trans hrPt_le (min_le_right _ _)))))
      have hq_in1 : ‖(![w 4, w 5] : K5Dir)‖ < R₁.directionRadius := by
        rw [pi_norm_lt_iff (lt_trans zero_lt_one hSR₁.2.1)]; intro s
        fin_cases s <;> exact lt_of_le_of_lt (by first | exact hw.2.1 | exact hw.2.2)
          (lt_of_lt_of_le hRbox_min (le_trans (min_le_left _ _) (le_trans hR'_le (min_le_left _ _))))
      have hq_in2 : ‖(![w 4, w 5] : K5Dir)‖ < R₂.directionRadius := by
        rw [pi_norm_lt_iff (lt_trans zero_lt_one hSR₂.2.1)]; intro s
        fin_cases s <;> exact lt_of_le_of_lt (by first | exact hw.2.1 | exact hw.2.2)
          (lt_of_lt_of_le hRbox_min (le_trans (min_le_left _ _) (le_trans hR'_le (min_le_right _ _))))
      have hev := Filter.eventually_all.mpr fun i : K5Chart =>
        (d3b_an_comp_of (hmap w) (hAn₁.1 i _ hx_in1 _ hq_in1)).eventually_analyticAt.and
        (d3b_an_comp_of (hmap w) (hAn₂.1 i _ hx_in2 _ hq_in2)).eventually_analyticAt
      rw [Metric.eventually_nhds_iff_ball] at hev
      obtain ⟨η, hη, hηb⟩ := hev
      refine ⟨min η r_d, lt_min hη hr_d, min_le_right _ _, η, hη, fun u hu => hηb u ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_left _ _), Metric.mem_ball.mp hu.2⟩
    classical
    choose rw hrw hrw_le δw hδw hok using hloc
    obtain ⟨t, -, ht⟩ := hK6_comp.elim_nhds_subcover (fun w => if hw : w ∈ K6 then ball w (δw w hw) else ∅)
      fun w hw => by simp only [hw, ↓reduceDIte]; exact Metric.ball_mem_nhds w (hδw w hw)
    have htE : t.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; subst he
      have h0K : (0 : Fin 6 → ℂ) ∈ K6 := ⟨fun _ => by simpa using le_of_lt hrPt_s,
        by simpa using le_of_lt (lt_trans zero_lt_one (lt_trans h1Rtube hRtube_box)),
        by simpa using le_of_lt (lt_trans zero_lt_one (lt_trans h1Rtube hRtube_box))⟩
      have := ht h0K; simp at this
    let rε_g := t.inf' htE (fun w => if hw : w ∈ K6 then rw w hw else r_d)
    have hrε_g : 0 < rε_g := (Finset.lt_inf'_iff _).mpr fun w _ => by
      by_cases hw : w ∈ K6
      · simp only [hw, ↓reduceDIte]; exact hrw w hw
      · simp only [hw, ↓reduceDIte]; exact hr_d
    have hrε_g_le : rε_g ≤ r_d := by
      obtain ⟨w0, hw0⟩ := htE
      have h1 := Finset.inf'_le (f := fun w => if hw : w ∈ K6 then rw w hw else r_d) hw0
      by_cases hw : w0 ∈ K6
      · simp only [hw, ↓reduceDIte] at h1; exact le_trans h1 (hrw_le w0 hw)
      · simp only [hw, ↓reduceDIte] at h1; exact h1
    refine ⟨rε_g, hrε_g, hrε_g_le, fun i => ⟨fun u hu => ?_, fun u hu => ?_⟩⟩
    · have huK : u.2 ∈ K6 := ⟨fun k => le_of_lt (hu.2.1 k), le_of_lt hu.2.2.1, le_of_lt hu.2.2.2⟩
      obtain ⟨w0, hw0t, hmem⟩ := Set.mem_iUnion₂.mp (ht huK)
      by_cases hw0 : w0 ∈ K6
      · simp only [hw0, ↓reduceDIte] at hmem
        have hle : rε_g ≤ rw w0 hw0 := by
          simpa only [hw0, ↓reduceDIte] using Finset.inf'_le (f := fun w => if hw : w ∈ K6 then rw w hw else r_d) hw0t
        exact (hok w0 hw0 u ⟨Metric.ball_subset_ball hle hu.1, hmem⟩ i).1
      · simp only [hw0, ↓reduceDIte] at hmem; exact False.elim hmem
    · have huK : u.2 ∈ K6 := ⟨fun k => le_of_lt (hu.2.1 k), le_of_lt hu.2.2.1, le_of_lt hu.2.2.2⟩
      obtain ⟨w0, hw0t, hmem⟩ := Set.mem_iUnion₂.mp (ht huK)
      by_cases hw0 : w0 ∈ K6
      · simp only [hw0, ↓reduceDIte] at hmem
        have hle : rε_g ≤ rw w0 hw0 := by
          simpa only [hw0, ↓reduceDIte] using Finset.inf'_le (f := fun w => if hw : w ∈ K6 then rw w hw else r_d) hw0t
        exact (hok w0 hw0 u ⟨Metric.ball_subset_ball hle hu.1, hmem⟩ i).2
      · simp only [hw0, ↓reduceDIte] at hmem; exact False.elim hmem
  obtain ⟨rε_g, hrε_g, hrε_g_le, hGrAn⟩ := hGrBox
  -- Uniform `rε' ≤ rε_g` on compact `K_tube` for `rayPoint · i · 0` analyticity and range `ball 0 rPt_s`
  have hRayBox : ∃ rε' > (0 : ℝ), rε' ≤ rε_g ∧
      ∀ i : K5Chart,
        (∀ b : Index,
          AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => R₁.lift.rayPoint q.1 i q.2 0 b) (ball 0 rε' ×ˢ k5Tube δ' R_tube) ∧
          AnalyticOnNhd ℂ (fun q : ℂ × P9Pt => R₂.lift.rayPoint q.1 i q.2 0 b) (ball 0 rε' ×ˢ k5Tube δ' R_tube)) ∧
        ∀ q ∈ ball (0 : ℂ) rε' ×ˢ k5Tube δ' R_tube,
          ‖R₁.lift.rayPoint q.1 i q.2 0‖ < rPt_s ∧ ‖R₂.lift.rayPoint q.1 i q.2 0‖ < rPt_s := by
    let Kt : Set P9Pt := {z : P9Pt | ‖z 0‖ ≤ δ' ∧ ‖z 1‖ ≤ δ' ∧ ‖z 3‖ ≤ δ' ∧ ‖z 2‖ ≤ R_tube ∧ ‖z 4‖ ≤ R_tube}
    have hKt_comp : IsCompact Kt := by
      have hcl : IsClosed Kt :=
        (isClosed_le (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
        ((isClosed_le (continuous_norm.comp (continuous_apply 1)) continuous_const).inter
        ((isClosed_le (continuous_norm.comp (continuous_apply 3)) continuous_const).inter
        ((isClosed_le (continuous_norm.comp (continuous_apply 2)) continuous_const).inter
         (isClosed_le (continuous_norm.comp (continuous_apply 4)) continuous_const))))
      refine (isCompact_closedBall (0 : P9Pt) (max δ' R_tube)).of_isClosed_subset hcl fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_of_le_left (le_of_lt hδ'))]
      intro k; fin_cases k
      · exact le_trans hz.1 (le_max_left _ _)
      · exact le_trans hz.2.1 (le_max_left _ _)
      · exact le_trans hz.2.2.2.1 (le_max_right _ _)
      · exact le_trans hz.2.2.1 (le_max_left _ _)
      · exact le_trans hz.2.2.2.2 (le_max_right _ _)
    have hKt_ch : ∀ i : K5Chart, Kt ⊆ C₁.chart i ∩ C₂.chart i := by
      intro i z hz
      have hδ1 : δ' < δ₁ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hδ₁)
      have hδ2 : δ' < δ₂ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hδ₂)
      have hR1 : R_tube < R₁c := lt_of_lt_of_le (lt_trans hRtube_box hRbox_min) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hR2 : R_tube < R₂c := lt_of_lt_of_le (lt_trans hRtube_box hRbox_min) (le_trans (min_le_right _ _) (min_le_right _ _))
      exact ⟨hT1 i ⟨lt_of_le_of_lt hz.1 hδ1, lt_of_le_of_lt hz.2.1 hδ1, lt_of_le_of_lt hz.2.2.1 hδ1,
          lt_of_le_of_lt hz.2.2.2.1 hR1, lt_of_le_of_lt hz.2.2.2.2 hR1⟩,
        hT2 i ⟨lt_of_le_of_lt hz.1 hδ2, lt_of_le_of_lt hz.2.1 hδ2, lt_of_le_of_lt hz.2.2.1 hδ2,
          lt_of_le_of_lt hz.2.2.2.1 hR2, lt_of_le_of_lt hz.2.2.2.2 hR2⟩⟩
    have hBase_lt : ∀ i : K5Chart, ∀ z ∈ Kt, ‖ft2RayBase i z‖ < rPt_s := by
      intro i z hz
      rw [pi_norm_lt_iff hrPt_s]; intro u
      have hδb : δ' ≤ rPt_s / (2 * (1 + R_tube)) := le_trans (min_le_right _ _) (min_le_left _ _)
      have h1pos : 0 < 1 + R_tube := by linarith
      have hmul : (1 + R_tube) * δ' ≤ rPt_s / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hδb (le_of_lt h1pos)
        calc (1 + R_tube) * δ' ≤ (1 + R_tube) * (rPt_s / (2 * (1 + R_tube))) := h1
          _ = rPt_s / 2 := by field_simp
      have h01 : ‖z 0 + z 4 * z 3‖ < rPt_s := by
        calc ‖z 0 + z 4 * z 3‖ ≤ ‖z 0‖ + ‖z 4‖ * ‖z 3‖ := (norm_add_le _ _).trans (by rw [norm_mul])
          _ ≤ δ' + R_tube * δ' := add_le_add hz.1 (mul_le_mul hz.2.2.2.2 hz.2.2.1 (norm_nonneg _) (by linarith))
          _ = (1 + R_tube) * δ' := by ring
          _ ≤ rPt_s / 2 := hmul
          _ < rPt_s := half_lt_self hrPt_s
      have hδlt : δ' < rPt_s := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
      unfold ft2RayBase ft2Coord
      split_ifs
      · exact h01
      · exact lt_of_le_of_lt hz.2.1 hδlt
      · simpa [norm_neg] using lt_of_le_of_lt hz.2.2.1 hδlt
      · simpa using hrPt_s
    have hloc : ∀ z ∈ Kt, ∃ rz > (0 : ℝ), rz ≤ rε_g ∧ ∃ δz > (0 : ℝ),
        ∀ q ∈ ball (0 : ℂ) rz ×ˢ ball z δz, ∀ i : K5Chart,
          (∀ b : Index,
            AnalyticAt ℂ (fun v : ℂ × P9Pt => R₁.lift.rayPoint v.1 i v.2 0 b) q ∧
            AnalyticAt ℂ (fun v : ℂ × P9Pt => R₂.lift.rayPoint v.1 i v.2 0 b) q) ∧
          ‖R₁.lift.rayPoint q.1 i q.2 0‖ < rPt_s ∧ ‖R₂.lift.rayPoint q.1 i q.2 0‖ < rPt_s := by
      intro z hz
      have hAn_i : ∀ i : K5Chart, ∀ b : Index,
          AnalyticAt ℂ (fun v : ℂ × P9Pt => R₁.lift.rayPoint v.1 i v.2 0 b) (0, z) ∧
          AnalyticAt ℂ (fun v : ℂ × P9Pt => R₂.lift.rayPoint v.1 i v.2 0 b) (0, z) := by
        intro i b
        have hz1 : z ∈ readoutRayBase C₁ R₁ i := Or.inl (Or.inl (hKt_ch i hz).1)
        have hz2 : z ∈ readoutRayBase C₂ R₂ i := Or.inl (Or.inl (hKt_ch i hz).2)
        have h1 := (hAn₁.2.2.2.2.1 i z hz1).1 b
        have h2 := (hAn₂.2.2.2.2.1 i z hz2).1 b
        have hmp : AnalyticAt ℂ (fun v : ℂ × P9Pt => (v.1, (v.2, (0 : ℂ)))) (0, z) :=
          analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
        exact ⟨d3b_an_comp_of hmp h1, d3b_an_comp_of hmp h2⟩
      have hev := Filter.eventually_all.mpr fun i : K5Chart => by
        have hA := Filter.eventually_all.mpr fun b : Index =>
          (hAn_i i b).1.eventually_analyticAt.and (hAn_i i b).2.eventually_analyticAt
        have hC1 : ContinuousAt (fun v : ℂ × P9Pt => R₁.lift.rayPoint v.1 i v.2 0) (0, z) :=
          continuousAt_pi.mpr fun b => (hAn_i i b).1.continuousAt
        have hC2 : ContinuousAt (fun v : ℂ × P9Pt => R₂.lift.rayPoint v.1 i v.2 0) (0, z) :=
          continuousAt_pi.mpr fun b => (hAn_i i b).2.continuousAt
        have hN1 : ∀ᶠ v in 𝓝 ((0 : ℂ), z), ‖R₁.lift.rayPoint v.1 i v.2 0‖ < rPt_s :=
          (continuous_norm.continuousAt.comp hC1).eventually (Iio_mem_nhds (by show ‖R₁.lift.rayPoint 0 i z 0‖ < rPt_s; rw [(hSlice₁ i z (hKt_ch i hz).1).1]; exact hBase_lt i z hz))
        have hN2 : ∀ᶠ v in 𝓝 ((0 : ℂ), z), ‖R₂.lift.rayPoint v.1 i v.2 0‖ < rPt_s :=
          (continuous_norm.continuousAt.comp hC2).eventually (Iio_mem_nhds (by show ‖R₂.lift.rayPoint 0 i z 0‖ < rPt_s; rw [(hSlice₂ i z (hKt_ch i hz).2).1]; exact hBase_lt i z hz))
        filter_upwards [hA, hN1, hN2] with q h1 h2 h3
        exact (⟨h1, h2, h3⟩ : (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt => R₁.lift.rayPoint v.1 i v.2 0 b) q ∧ AnalyticAt ℂ (fun v : ℂ × P9Pt => R₂.lift.rayPoint v.1 i v.2 0 b) q) ∧ ‖R₁.lift.rayPoint q.1 i q.2 0‖ < rPt_s ∧ ‖R₂.lift.rayPoint q.1 i q.2 0‖ < rPt_s)
      rw [Metric.eventually_nhds_iff_ball] at hev
      obtain ⟨η, hη, hηb⟩ := hev
      refine ⟨min η rε_g, lt_min hη hrε_g, min_le_right _ _, η, hη, fun q hq => hηb q ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (min_le_left _ _), Metric.mem_ball.mp hq.2⟩
    classical
    choose rz hrz hrz_le δz hδz hok using hloc
    obtain ⟨t, -, ht⟩ := hKt_comp.elim_nhds_subcover (fun z => if hz : z ∈ Kt then ball z (δz z hz) else ∅)
      fun z hz => by simp only [hz, ↓reduceDIte]; exact Metric.ball_mem_nhds z (hδz z hz)
    have htE : t.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; subst he
      have h0K : (0 : P9Pt) ∈ Kt := ⟨by simpa using le_of_lt hδ', by simpa using le_of_lt hδ',
        by simpa using le_of_lt hδ', by simpa using le_of_lt (lt_trans zero_lt_one h1Rtube),
        by simpa using le_of_lt (lt_trans zero_lt_one h1Rtube)⟩
      have := ht h0K; simp at this
    let rε' := t.inf' htE (fun z => if hz : z ∈ Kt then rz z hz else rε_g)
    have hrε' : 0 < rε' := (Finset.lt_inf'_iff _).mpr fun z _ => by
      by_cases hz : z ∈ Kt
      · simp only [hz, ↓reduceDIte]; exact hrz z hz
      · simp only [hz, ↓reduceDIte]; exact hrε_g
    have hrε'_le : rε' ≤ rε_g := by
      obtain ⟨z0, hz0⟩ := htE
      have h1 := Finset.inf'_le (f := fun z => if hz : z ∈ Kt then rz z hz else rε_g) hz0
      by_cases hz : z0 ∈ Kt
      · simp only [hz, ↓reduceDIte] at h1; exact le_trans h1 (hrz_le z0 hz)
      · simp only [hz, ↓reduceDIte] at h1; exact h1
    refine ⟨rε', hrε', hrε'_le, fun i => ?_⟩
    have hall : ∀ q ∈ ball (0 : ℂ) rε' ×ˢ k5Tube δ' R_tube,
        (∀ b : Index,
          AnalyticAt ℂ (fun v : ℂ × P9Pt => R₁.lift.rayPoint v.1 i v.2 0 b) q ∧
          AnalyticAt ℂ (fun v : ℂ × P9Pt => R₂.lift.rayPoint v.1 i v.2 0 b) q) ∧
        ‖R₁.lift.rayPoint q.1 i q.2 0‖ < rPt_s ∧ ‖R₂.lift.rayPoint q.1 i q.2 0‖ < rPt_s := by
      intro q hq
      have hqK : q.2 ∈ Kt := ⟨le_of_lt hq.2.1, le_of_lt hq.2.2.1, le_of_lt hq.2.2.2.1,
        le_of_lt hq.2.2.2.2.1, le_of_lt hq.2.2.2.2.2⟩
      obtain ⟨z0, hz0t, hmem⟩ := Set.mem_iUnion₂.mp (ht hqK)
      by_cases hz0 : z0 ∈ Kt
      · simp only [hz0, ↓reduceDIte] at hmem
        have hle : rε' ≤ rz z0 hz0 := by
          simpa only [hz0, ↓reduceDIte] using Finset.inf'_le (f := fun z => if hz : z ∈ Kt then rz z hz else rε_g) hz0t
        exact hok z0 hz0 q ⟨Metric.ball_subset_ball hle hq.1, hmem⟩ i
      · simp only [hz0, ↓reduceDIte] at hmem; exact False.elim hmem
    exact ⟨fun b => ⟨fun q hq => ((hall q hq).1 b).1, fun q hq => ((hall q hq).1 b).2⟩,
      fun q hq => (hall q hq).2⟩
  obtain ⟨rε', hrε', hrε'_le, hRayAn⟩ := hRayBox
  have hrε'_le_d : rε' ≤ r_d := le_trans hrε'_le hrε_g_le
  have hrε'_le_rε : rε' ≤ rε := le_trans hrε'_le_d (le_trans hr_d_le (min_le_left _ _))
  -- Step 2: Convert `SpatialJetEqAtMarkV2 M D C₁.density C₂.density` into `D3bJetEq Finset.univ (ball 0 rPt_s) M D`
  have hDenJetId : D3bJetEq Finset.univ (ball (0 : Fin 4 → ℂ) rPt_s) M D
      (fun q => R₁.lift.density q.1 (d3bPointEquiv q.2))
      (fun q => R₂.lift.density q.1 (d3bPointEquiv q.2)) := by
    intro l hl
    have hfAn : AnalyticOnNhd ℂ (fun y : Fin 4 → ℂ =>
        ampTaylorCoeff (fun ε => R₁.lift.density ε (d3bPointEquiv y) - R₂.lift.density ε (d3bPointEquiv y)) l)
        (ball 0 rPt_s) := by
      exact d3b_anOn_ampTaylorCoeff isOpen_ball hrε'
        (d3b_anOn_sub (hD1An.mono (prod_mono (Metric.ball_subset_ball hrε'_le_d) (Metric.ball_subset_ball (le_of_lt (half_lt_self hr_d)))))
          (hD2An.mono (prod_mono (Metric.ball_subset_ball hrε'_le_d) (Metric.ball_subset_ball (le_of_lt (half_lt_self hr_d)))))) l
    rw [hCalc.1 4 Finset.univ (ball 0 rPt_s) isOpen_ball (D + 1) _ hfAn]
    intro y _ hy0 ls hls _
    have hyz : y = 0 := funext fun k => hy0 k (Finset.mem_univ k)
    subst hyz
    have hpd := hCalc.2.2.2.2.2.1 4 (ball 0 rPt_s) isOpen_ball _ hfAn ls.length 0 (Metric.mem_ball_self hrPt_s) (fun r => ls.get r)
    rw [List.ofFn_get] at hpd
    rw [← hpd]
    have hev : (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => R₁.lift.density ε (d3bPointEquiv y) -
          R₂.lift.density ε (d3bPointEquiv y)) l) =ᶠ[𝓝 (0 : Fin 4 → ℂ)]
        (fun y => jetCoeff M (C₁.density (d3bPointEquiv y)) l - jetCoeff M (C₂.density (d3bPointEquiv y)) l) := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrPt_s)] with w hw
      have hwPt : d3bPointEquiv w ∈ ball (0 : MPt) rPt := by
        rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
        exact lt_of_lt_of_le (by simpa [Metric.mem_ball] using hw) hrPt_s_le
      have hA1 := d3b_an_slice_fst (hD1An (0, w) ⟨Metric.mem_ball_self hr_d, Metric.ball_subset_ball (le_of_lt (half_lt_self hr_d)) hw⟩)
      have hA2 := d3b_an_slice_fst (hD2An (0, w) ⟨Metric.mem_ball_self hr_d, Metric.ball_subset_ball (le_of_lt (half_lt_self hr_d)) hw⟩)
      rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1 hA2 l,
        (hSR₁.2.2.1.2.2.2.1 _ (Metric.ball_subset_ball (le_trans hrPt_le (min_le_left _ _)) hwPt)).1,
        (hSR₂.2.2.1.2.2.2.1 _ (Metric.ball_subset_ball (le_trans hrPt_le (min_le_right _ _)) hwPt)).1,
        hTrunc M _ l, hTrunc M _ l]
      simp [hl]
    rw [(hev.iteratedFDeriv ℂ ls.length).eq_of_nhds]
    have hrew : (fun y : Fin 4 → ℂ => jetCoeff M (C₁.density (d3bPointEquiv y)) l - jetCoeff M (C₂.density (d3bPointEquiv y)) l) =
        (fun x : Point => jetCoeff M (C₁.density x) l - jetCoeff M (C₂.density x) l) ∘ d3bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap := rfl
    rw [hrew, d3b_iteratedFDeriv_comp_clm d3bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap
      (by simpa [map_zero] using d3b_an_sub (hDenJet.1 l hl).1 (hDenJet.1 l hl).2) ls.length]
    have hdiff0 : iteratedFDeriv ℂ ls.length (fun x : Point => jetCoeff M (C₁.density x) l - jetCoeff M (C₂.density x) l) 0 = 0 := by
      change iteratedFDeriv ℂ ls.length ((fun x : Point => jetCoeff M (C₁.density x) l) - (fun x : Point => jetCoeff M (C₂.density x) l)) 0 = 0
      rw [iteratedFDeriv_sub_apply ((hDenJet.1 l hl).1.contDiffAt.of_le le_top) ((hDenJet.1 l hl).2.contDiffAt.of_le le_top),
        hDenJet.2 l hl ls.length (by omega), sub_self]
    simp [hdiff0]
  -- Step 3: 1-variable `p = 0` rayDir-replacement helper: replacing `rayDir ε i z 0` by `![z 2, z 4]` preserves `jetTrunc M`!
  have hRepDir : ∀ (is1 : Bool) (i : K5Chart) (z : P9Pt), z ∈ k5Tube δ' R_tube →
      ∀ (Φ : ℂ × K5Dir → ℂ), AnalyticAt ℂ Φ (0, ![z 2, z 4]) →
        jetTrunc M (fun ε => Φ (ε, ![(if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).1,
          (if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).2])) =
        jetTrunc M (fun ε => Φ (ε, ![z 2, z 4])) := by
    intro is1 i z hz Φ hΦ
    have hzCh : z ∈ C₁.chart i ∧ z ∈ C₂.chart i := hTubeSub i hz
    have hdirAn : AnalyticAt ℂ (fun ε => if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0) 0 := by
      cases is1
      · exact d3b_an_slice_fst ((hAn₂.2.2.2.1 i z (Or.inl hzCh.2) 0 (hRay0₂ i z hzCh.2)).2.1)
      · exact d3b_an_slice_fst ((hAn₁.2.2.2.1 i z (Or.inl hzCh.1) 0 (hRay0₁ i z hzCh.1)).2.1)
    have hdir0 : (if is1 then R₁.lift.rayDir 0 i z 0 else R₂.lift.rayDir 0 i z 0) = (z 2, z 4) := by
      cases is1; exact (hSlice₂ i z hzCh.2).2.1; exact (hSlice₁ i z hzCh.1).2.1
    have hdirJT : jetTrunc M (fun ε => (if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).1) = jetTrunc M (fun _ => z 2) ∧
        jetTrunc M (fun ε => (if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).2) = jetTrunc M (fun _ => z 4) := by
      cases is1
      · have hov : z ∈ C₂.overlap i i := by rw [(hFC₂.2.2.1 i).1]; exact hzCh.2
        have hinc := (hSR₂.2.2.1.2.2.2.2.2 i i z hov).2.2.1 0 (hRay0₂ i z hzCh.2)
        exact ⟨by simpa [k5Jet1] using hinc 2, by simpa [k5Jet1] using hinc 4⟩
      · have hov : z ∈ C₁.overlap i i := by rw [(hFC₁.2.2.1 i).1]; exact hzCh.1
        have hinc := (hSR₁.2.2.1.2.2.2.2.2 i i z hov).2.2.1 0 (hRay0₁ i z hzCh.1)
        exact ⟨by simpa [k5Jet1] using hinc 2, by simpa [k5Jet1] using hinc 4⟩
    let q0 : K5Dir := ![z 2, z 4]
    let qv : ℂ → K5Dir := fun ε => ![(if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).1,
      (if is1 then R₁.lift.rayDir ε i z 0 else R₂.lift.rayDir ε i z 0).2]
    have hqvAn : ∀ s : Fin 2, AnalyticAt ℂ (fun ε => qv ε s) 0 := fun s => by
      fin_cases s
      · exact (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _ |>.comp hdirAn
      · exact (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _ |>.comp hdirAn
    have hqv0 : qv 0 = q0 := by ext s; fin_cases s <;> simp [qv, q0, hdir0]
    have hevΦ : ∀ᶠ u : ℂ × K5Dir in 𝓝 (0, q0), AnalyticAt ℂ Φ u := hΦ.eventually_analyticAt
    rw [Metric.eventually_nhds_iff_ball] at hevΦ
    obtain ⟨ρ, hρ, hρb⟩ := hevΦ
    have hevq : ∀ᶠ ε : ℂ in 𝓝 (0 : ℂ), (∀ s : Fin 2, AnalyticAt ℂ (fun t => qv t s) ε) ∧ qv ε ∈ ball q0 ρ := by
      have hC : ContinuousAt qv 0 := continuousAt_pi.mpr fun s => (hqvAn s).continuousAt
      filter_upwards [Filter.eventually_all.mpr fun s => (hqvAn s).eventually_analyticAt,
        hC.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hqv0]; exact Metric.mem_ball_self hρ))] with ε h1 h2
      exact ⟨h1, h2⟩
    rw [Metric.eventually_nhds_iff_ball] at hevq
    obtain ⟨r0', hr0', hr0'b⟩ := hevq
    let r0 := min r0' ρ
    have hr0 : 0 < r0 := lt_min hr0' hρ
    have hEng3 := hEng.2.2.1.2 0 2 ∅ ∅ Set.univ (ball q0 ρ) r0 M M
      (fun u => qv u.1) (fun _ => q0) Φ Φ isOpen_univ isOpen_ball hr0 le_rfl
      (fun s u hu => d3b_an_comp_of analyticAt_fst ((hr0'b u.1 (Metric.ball_subset_ball (min_le_left _ _) hu.1)).1 s))
      (fun _ => analyticOnNhd_const)
      (fun u hu => ⟨(hr0'b u.1 (Metric.ball_subset_ball (min_le_left _ _) hu.1)).2, Metric.mem_ball_self hρ⟩)
      (fun _ _ => hqv0)
      (fun _ _ _ _ hj => False.elim (Finset.notMem_empty _ hj))
      (fun s l hl => by
        refine (hId 0 ∅ Set.univ isOpen_univ).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero isOpen_univ _) fun _ _ => ?_
        rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic (hqvAn s) analyticAt_const l]
        have h1 : jetCoeff M (jetTrunc M (fun ε => qv ε s)) l = jetCoeff M (jetTrunc M (fun _ => q0 s)) l := by
          fin_cases s
          · exact congrArg (fun v => jetCoeff M v l) hdirJT.1
          · exact congrArg (fun v => jetCoeff M v l) hdirJT.2
        rw [hTrunc M _ l, hTrunc M _ l] at h1; simp only [hl, ↓reduceIte] at h1
        rw [h1, sub_self])
      (fun u hu => hρb u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_right _ _), Metric.mem_ball.mp hu.2⟩))
      (fun u hu => hρb u (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hu.1) (min_le_right _ _), Metric.mem_ball.mp hu.2⟩))
      (fun l _ => (hId 2 ∅ (ball q0 ρ) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero isOpen_ball _)
        fun _ _ => by simp [ampTaylorCoeff])
    apply (hBasic M).2.2.2.2.2
    intro l hl
    rw [hTrunc M _ l, hTrunc M _ l]; simp only [hl, ↓reduceIte]
    have h0 := (hId 0 ∅ Set.univ isOpen_univ).2.2.2.2.2.1 0 _ (by simpa using hEng3 l hl) (0 : Fin 0 → ℂ) trivial (by simp)
    have hA1 : AnalyticAt ℂ (fun ε => Φ (ε, qv ε)) 0 :=
      d3b_an_comp_of (analyticAt_id.prod (d3b_an_pi hqvAn)) (by simpa [hqv0] using hΦ)
    have hA2 : AnalyticAt ℂ (fun ε => Φ (ε, q0)) 0 :=
      d3b_an_slice_fst hΦ
    exact sub_eq_zero.mp ((d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1 hA2 l).symm.trans h0)
  -- Step 4: For each chart `i`, solve the 4×4 incidence+slice implicit system for `rayPoint · i · 0` and read off `C.cauchy i`!
  refine ⟨δ', R_tube, hδ', h1Rtube, hTubeSub, fun i => ?_⟩
  let U : Set P9Pt := k5Tube δ' R_tube
  have hUopen : IsOpen U :=
    (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_apply 1)) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_apply 3)) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_apply 2)) continuous_const).inter
     (isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const))))
  let G1 : ℂ × (Fin 6 → ℂ) → ℂ := fun u =>
    R₁.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]
  let G2 : ℂ × (Fin 6 → ℂ) → ℂ := fun u =>
    R₂.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) ![u.2 4, u.2 5]
  have hG1_an : AnalyticOnNhd ℂ G1 (ball 0 rε' ×ˢ U6s) :=
    (hGrAn i).1.mono (prod_mono (Metric.ball_subset_ball hrε'_le) Subset.rfl)
  have hG2_an : AnalyticOnNhd ℂ G2 (ball 0 rε' ×ˢ U6s) :=
    (hGrAn i).2.mono (prod_mono (Metric.ball_subset_ball hrε'_le) Subset.rfl)
  have hG_jet : D3bJetEq S6 U6s M D G1 G2 := fun l hl =>
    (hId 6 S6 U6 hU6_open).2.2.2.2.2.2.2.2.2.2.1 _ _ U6s hU6s_open hU6s_sub (hGrJet i l hl)
  have hy_an : ∀ a : Fin 4, AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => d3bPointEquiv.symm (R₁.lift.rayPoint u.1 i u.2 0) a) (ball 0 rε' ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => d3bPointEquiv.symm (R₂.lift.rayPoint u.1 i u.2 0) a) (ball 0 rε' ×ˢ U) :=
    fun a => ⟨((hRayAn i).1 (finProdFinEquiv.symm a)).1, ((hRayAn i).1 (finProdFinEquiv.symm a)).2⟩
  have hy_jet : ∀ a : Fin 4, D3bJetEq ({0, 1, 3} : Finset (Fin 5)) U M (D - M * (M + 1))
      (fun u : ℂ × P9Pt => d3bPointEquiv.symm (R₁.lift.rayPoint u.1 i u.2 0) a)
      (fun u : ℂ × P9Pt => d3bPointEquiv.symm (R₂.lift.rayPoint u.1 i u.2 0) a) :=
    d3b_clause4_step4_origin hCalc hEng hId hTrunc hRing hBasic C₁ C₂ R₁ R₂ rPt R' hrPt h1R'
      hFC₁ hFC₂ hSR₁ hSR₂ hAn₁ hAn₂ hFlat0 hRay0₁ hRay0₂ hSlice₁ hSlice₂
      δ' R_tube R_box rPt_s rε' hRtube_box (lt_of_lt_of_le hRbox_min (min_le_left _ _))
      hrPt_s_le hrε' hTubeSub hRayAn hRepDir
      i hUopen hU6s_open hG1_an hG2_an hG_jet
  exact d3b_clause4_step5_eval hCalc hEng hId hTrunc hRing hBasic C₁ C₂ R₁ R₂ rε rPt hrε
    hFC₁ hFC₂ hSR₁ hSR₂ hAn₁ hAn₂ hAux hSlice₁ hSlice₂ hRay0₁ hRay0₂
    δ' R_tube R_box r_d rε' hr_d hrε' hrPt_s_le hRtube_box hrε'_le_d hrε'_le_rε
    hD1An hD2An hAuxDet hTubeSub hRayAn hDenJetId hRepDir i hUopen hU6s_open
    hG1_an hG2_an hG_jet hy_an hy_jet

theorem S_5_9_stage_cauchy_prefix_v1_v1
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hSD : T_6_jet_coeff_spatial_deriv)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic) :
    T_5_9_stage_cauchy_prefix_v1 :=
  d3b_clause4_cauchy_state hCalc hEng hId hSD hTrunc hRing hBasic

end ProjectiveTwistorEinsteinGerms.Cards

end
