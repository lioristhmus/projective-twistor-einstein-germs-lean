module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_density_prefix_v1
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

private theorem d3b_ampTaylorCoeff_mul_diff_B0_zero
    (hTrunc : T_6_jet_coeff_trunc_formula) (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    {L : ℕ} (hL : 1 ≤ L) {A₁ A₂ B₁ B₂ : ℂ → ℂ}
    (hA1 : AnalyticAt ℂ A₁ 0) (hA2 : AnalyticAt ℂ A₂ 0)
    (hB1 : AnalyticAt ℂ B₁ 0) (hB2 : AnalyticAt ℂ B₂ 0)
    (hB01 : B₁ 0 = 0) (hB02 : B₂ 0 = 0)
    (hA_lt : ∀ k < L, ampTaylorCoeff A₁ k = ampTaylorCoeff A₂ k)
    (hB_lt : ∀ k < L, ampTaylorCoeff B₁ k = ampTaylorCoeff B₂ k) :
    ampTaylorCoeff (fun ε => A₁ ε * B₁ ε - A₂ ε * B₂ ε) L =
      A₁ 0 * ampTaylorCoeff (fun ε => B₁ ε - B₂ ε) L := by
  rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic (d3b_an_mul hA1 hB1) (d3b_an_mul hA2 hB2) L,
    d3b_ampTaylorCoeff_mul_cauchy hTrunc hRing hBasic hA1 hB1 L,
    d3b_ampTaylorCoeff_mul_cauchy hTrunc hRing hBasic hA2 hB2 L,
    ← Finset.sum_sub_distrib,
    d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hB1 hB2 L]
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero, d3b_ampTaylorCoeff_zero]
    have hA0 : A₁ 0 = A₂ 0 := by simpa [d3b_ampTaylorCoeff_zero] using hA_lt 0 (by omega)
    rw [hA0]; ring
  · intro k hk hkne
    have hkle : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkL : k = L
    · subst hkL; simp [d3b_ampTaylorCoeff_zero, hB01, hB02]
    · have hk_lt : k < L := by omega
      have hLk_lt : L - k < L := by omega
      rw [hA_lt k hk_lt, hB_lt (L - k) hLk_lt, sub_self]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos L)) hnot

/-- Exact conformal Ricci linearization at flat `ε = 0` background (`g₁(0) = g₂(0) = η`):
if `g₁ - g₂ = -2 ε^L u η + O(ε^{L+1})` (`1 ≤ L`), then
`[ε^L](Ric(g₁) - Ric(g₂))_{bc} = 2 ∂_b ∂_c u + η_{bc} Δu`. -/
private theorem d3b_conformal_ricci_linearization
    (hSD : T_6_jet_coeff_spatial_deriv) (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom) (hBasic : T_5_jet_coeff_basic)
    {rε rPt : ℝ} (hrε : 0 < rε) (_hrPt : 0 < rPt) {L : ℕ} (hL : 1 ≤ L)
    (g₁ g₂ : ℂ → MetricField) (u : (Fin 4 → ℂ) → ℂ)
    (hg1 : ∀ a b : Index, AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => g₁ q.1 (d3bPointEquiv q.2) a b)
      (ball 0 rε ×ˢ ball 0 rPt))
    (hg2 : ∀ a b : Index, AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => g₂ q.1 (d3bPointEquiv q.2) a b)
      (ball 0 rε ×ˢ ball 0 rPt))
    (hdet1 : ∀ q ∈ ball (0 : ℂ) rε ×ˢ ball (0 : Fin 4 → ℂ) rPt, (g₁ q.1 (d3bPointEquiv q.2)).det ≠ 0)
    (hdet2 : ∀ q ∈ ball (0 : ℂ) rε ×ˢ ball (0 : Fin 4 → ℂ) rPt, (g₂ q.1 (d3bPointEquiv q.2)).det ≠ 0)
    (hg0 : ∀ y ∈ ball (0 : Fin 4 → ℂ) rPt, g₁ 0 (d3bPointEquiv y) = FixedTangent.metric ∧
      g₂ 0 (d3bPointEquiv y) = FixedTangent.metric)
    (huAn : AnalyticOnNhd ℂ u (ball 0 rPt))
    (hlt : ∀ k < L, ∀ y ∈ ball (0 : Fin 4 → ℂ) rPt, ∀ a b : Index,
      ampTaylorCoeff (fun ε => g₁ ε (d3bPointEquiv y) a b) k =
        ampTaylorCoeff (fun ε => g₂ ε (d3bPointEquiv y) a b) k)
    (hAtL : ∀ y ∈ ball (0 : Fin 4 → ℂ) rPt, ∀ a b : Index,
      ampTaylorCoeff (fun ε => g₁ ε (d3bPointEquiv y) a b - g₂ ε (d3bPointEquiv y) a b) L =
        -2 * u y * FixedTangent.metric a b) :
    ∀ y ∈ ball (0 : Fin 4 → ℂ) rPt, ∀ b c : Index,
      ampTaylorCoeff (fun ε => generationRicci (g₁ ε) (d3bPointEquiv y) b c -
        generationRicci (g₂ ε) (d3bPointEquiv y) b c) L =
      2 * k5PD (finProdFinEquiv b) (k5PD (finProdFinEquiv c) u) y +
      FixedTangent.metric b c * ∑ p : Index, ∑ q : Index,
        FixedTangent.metric p q * k5PD (finProdFinEquiv p) (k5PD (finProdFinEquiv q) u) y := by
  let U : Set (Fin 4 → ℂ) := ball 0 rPt
  have hU : IsOpen U := isOpen_ball
  -- Helper: `ampTaylorCoeff` commutes with `coordPartial a`!
  have hCP_comm : ∀ (F₁ F₂ : ℂ → Point → ℂ),
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => F₁ q.1 (d3bPointEquiv q.2)) (ball 0 rε ×ˢ U) →
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => F₂ q.1 (d3bPointEquiv q.2)) (ball 0 rε ×ˢ U) →
      ∀ (a : Index) (n : ℕ), ∀ y ∈ U,
        ampTaylorCoeff (fun ε => coordPartial a (F₁ ε) (d3bPointEquiv y) - coordPartial a (F₂ ε) (d3bPointEquiv y)) n =
          k5PD (finProdFinEquiv a) (fun w => ampTaylorCoeff (fun ε => F₁ ε (d3bPointEquiv w) - F₂ ε (d3bPointEquiv w)) n) y := by
    intro F₁ F₂ hF1 hF2 a n y hy
    have hsubAn := d3b_anOn_sub hF1 hF2
    have hcomm := (hSD (Fin 4 → ℂ) U rε (fun q => F₁ q.1 (d3bPointEquiv q.2) - F₂ q.1 (d3bPointEquiv q.2)) n hU hrε hsubAn).2
      1 y hy (fun _ => Pi.single (finProdFinEquiv a) (1 : ℂ)) n
    rw [hTrunc n _ n] at hcomm; simp only [le_rfl, ↓reduceIte] at hcomm
    have hlhs : iteratedFDeriv ℂ 1 (fun w => jetCoeff n (jetTrunc n (fun ε => F₁ ε (d3bPointEquiv w) - F₂ ε (d3bPointEquiv w))) n) y
        (fun _ => Pi.single (finProdFinEquiv a) (1 : ℂ)) =
        k5PD (finProdFinEquiv a) (fun w => ampTaylorCoeff (fun ε => F₁ ε (d3bPointEquiv w) - F₂ ε (d3bPointEquiv w)) n) y := by
      rw [iteratedFDeriv_one_apply]
      have hev : (fun w => jetCoeff n (jetTrunc n (fun ε => F₁ ε (d3bPointEquiv w) - F₂ ε (d3bPointEquiv w))) n) =ᶠ[𝓝 y]
          (fun w => ampTaylorCoeff (fun ε => F₁ ε (d3bPointEquiv w) - F₂ ε (d3bPointEquiv w)) n) :=
        Eventually.of_forall fun w => by dsimp only; rw [hTrunc n _ n]; simp
      rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hev]; rfl
    have hrhs : (fun ε => iteratedFDeriv ℂ 1 (fun w => F₁ ε (d3bPointEquiv w) - F₂ ε (d3bPointEquiv w)) y
          (fun _ => Pi.single (finProdFinEquiv a) (1 : ℂ))) =ᶠ[𝓝 (0 : ℂ)]
        (fun ε => coordPartial a (F₁ ε) (d3bPointEquiv y) - coordPartial a (F₂ ε) (d3bPointEquiv y)) := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrε)] with ε hε
      rw [iteratedFDeriv_one_apply]
      have h1 : AnalyticAt ℂ (fun w => F₁ ε (d3bPointEquiv w)) y := d3b_an_slice_snd (hF1 (ε, y) ⟨hε, hy⟩)
      have h2 : AnalyticAt ℂ (fun w => F₂ ε (d3bPointEquiv w)) y := d3b_an_slice_snd (hF2 (ε, y) ⟨hε, hy⟩)
      rw [(h1.differentiableAt.hasFDerivAt.fun_sub h2.differentiableAt.hasFDerivAt).fderiv]
      have h1p : AnalyticAt ℂ (F₁ ε) (d3bPointEquiv y) :=
        (d3b_an_comp_of (d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _) (by simpa using h1)).congr
          (Eventually.of_forall fun x => by simp)
      have h2p : AnalyticAt ℂ (F₂ ε) (d3bPointEquiv y) :=
        (d3b_an_comp_of (d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _) (by simpa using h2)).congr
          (Eventually.of_forall fun x => by simp)
      rw [d3b_coordPartial_eq_k5PD h1p a, d3b_coordPartial_eq_k5PD h2p a]; rfl
    rw [hlhs, d3b_ampTaylorCoeff_congr_eq hrhs n] at hcomm
    exact hcomm.symm
  -- Helper: analyticity & `0`-values & `< L` equality for `inv`, `metricFirst`, `lowerConnection`, `connection`, `raisedCurvature`, `curvature`
  have hInv_an : ∀ a b, AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ q.1) (d3bPointEquiv q.2) a b) (ball 0 rε ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ q.1) (d3bPointEquiv q.2) a b) (ball 0 rε ×ˢ U) :=
    fun a b => ⟨fun q hq => d3b_an_matrix_inv (fun p r => hg1 p r q hq) (hdet1 q hq) a b,
      fun q hq => d3b_an_matrix_inv (fun p r => hg2 p r q hq) (hdet2 q hq) a b⟩
  have hInv0 : ∀ y ∈ U, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ 0) (d3bPointEquiv y) = FixedTangent.metric ∧
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ 0) (d3bPointEquiv y) = FixedTangent.metric := by
    intro y hy
    have hηinv : FixedTangent.metric⁻¹ = FixedTangent.metric := Matrix.inv_eq_right_inv FixedTangent.metric_mul_self
    exact ⟨by change (g₁ 0 (d3bPointEquiv y))⁻¹ = _; rw [(hg0 y hy).1, hηinv],
      by change (g₂ 0 (d3bPointEquiv y))⁻¹ = _; rw [(hg0 y hy).2, hηinv]⟩
  -- `< L` equality of `ordinaryMetricInverse` by induction on `k < L` from `g * g⁻¹ = 1`!
  have hInv_lt : ∀ k < L, ∀ y ∈ U, ∀ a b : Index,
      ampTaylorCoeff (fun ε => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε) (d3bPointEquiv y) a b) k =
        ampTaylorCoeff (fun ε => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε) (d3bPointEquiv y) a b) k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk y hy
      rcases k with _ | k
      · intro a b; simp [d3b_ampTaylorCoeff_zero, (hInv0 y hy).1, (hInv0 y hy).2]
      · -- From `∑ c, g_i(ε) a c * g_i⁻¹(ε) c b = δ a b`, take `ampTaylorCoeff (k + 1)`!
        have hmul_eq : ∀ a b : Index,
            ∑ c : Index, FixedTangent.metric a c *
              (ampTaylorCoeff (fun ε => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε) (d3bPointEquiv y) c b) (k + 1) -
               ampTaylorCoeff (fun ε => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε) (d3bPointEquiv y) c b) (k + 1)) = 0 := by
          intro a b
          have h1 : (fun ε => ∑ c : Index, g₁ ε (d3bPointEquiv y) a c * ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε) (d3bPointEquiv y) c b) =ᶠ[𝓝 (0 : ℂ)]
              (fun _ => if a = b then (1 : ℂ) else 0) :=
            Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε)) fun ε hε => by
              have hm := congrFun (congrFun (Matrix.mul_nonsing_inv (g₁ ε (d3bPointEquiv y)) (isUnit_iff_ne_zero.mpr (hdet1 (ε, y) ⟨hε, hy⟩))) a) b
              simpa [Matrix.mul_apply, Matrix.one_apply, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse] using hm
          have h2 : (fun ε => ∑ c : Index, g₂ ε (d3bPointEquiv y) a c * ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε) (d3bPointEquiv y) c b) =ᶠ[𝓝 (0 : ℂ)]
              (fun _ => if a = b then (1 : ℂ) else 0) :=
            Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε)) fun ε hε => by
              have hm := congrFun (congrFun (Matrix.mul_nonsing_inv (g₂ ε (d3bPointEquiv y)) (isUnit_iff_ne_zero.mpr (hdet2 (ε, y) ⟨hε, hy⟩))) a) b
              simpa [Matrix.mul_apply, Matrix.one_apply, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse] using hm
          have heq := (d3b_ampTaylorCoeff_congr_eq h1 (k + 1)).trans (d3b_ampTaylorCoeff_congr_eq h2 (k + 1)).symm
          rw [d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun c _ =>
              d3b_an_mul (d3b_an_slice_fst (hg1 a c (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
                (d3b_an_slice_fst ((hInv_an c b).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))) (k + 1),
            d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun c _ =>
              d3b_an_mul (d3b_an_slice_fst (hg2 a c (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
                (d3b_an_slice_fst ((hInv_an c b).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))) (k + 1)] at heq
          have hsub0 : ∑ c : Index,
              (ampTaylorCoeff (fun ε => g₁ ε (d3bPointEquiv y) a c * ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε) (d3bPointEquiv y) c b) (k + 1) -
               ampTaylorCoeff (fun ε => g₂ ε (d3bPointEquiv y) a c * ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε) (d3bPointEquiv y) c b) (k + 1)) = 0 := by
            rw [Finset.sum_sub_distrib, heq, sub_self]
          rw [← hsub0]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [d3b_ampTaylorCoeff_mul_cauchy hTrunc hRing hBasic
              (d3b_an_slice_fst (hg1 a c (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
              (d3b_an_slice_fst ((hInv_an c b).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) (k + 1),
            d3b_ampTaylorCoeff_mul_cauchy hTrunc hRing hBasic
              (d3b_an_slice_fst (hg2 a c (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
              (d3b_an_slice_fst ((hInv_an c b).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) (k + 1),
            ← Finset.sum_sub_distrib]
          symm
          rw [Finset.sum_eq_single 0]
          · simp only [Nat.sub_zero, d3b_ampTaylorCoeff_zero, (hg0 y hy).1, (hg0 y hy).2]; ring
          · intro j hj hj0
            have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [hlt j (by omega) y hy a c, ih (k + 1 - j) (by omega) (by omega) y hy c b, sub_self]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
        -- Multiply on left by `FixedTangent.metric` (`η * η = 1`)!
        intro p b
        have hsum := Finset.sum_eq_zero (s := Finset.univ) (f := fun a : Index => FixedTangent.metric p a *
          ∑ c : Index, FixedTangent.metric a c *
            (ampTaylorCoeff (fun ε => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε) (d3bPointEquiv y) c b) (k + 1) -
             ampTaylorCoeff (fun ε => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε) (d3bPointEquiv y) c b) (k + 1)))
          (fun a _ => by rw [hmul_eq a b, mul_zero])
        have hswap : (∑ a : Index, FixedTangent.metric p a * ∑ c : Index, FixedTangent.metric a c *
            (ampTaylorCoeff (fun ε => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε) (d3bPointEquiv y) c b) (k + 1) -
             ampTaylorCoeff (fun ε => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε) (d3bPointEquiv y) c b) (k + 1))) =
            ampTaylorCoeff (fun ε => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε) (d3bPointEquiv y) p b) (k + 1) -
            ampTaylorCoeff (fun ε => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε) (d3bPointEquiv y) p b) (k + 1) := by
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          have h1 : ∀ c : Index, (∑ a : Index, FixedTangent.metric p a * FixedTangent.metric a c *
              (ampTaylorCoeff (fun ε => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε) (d3bPointEquiv y) c b) (k + 1) -
               ampTaylorCoeff (fun ε => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε) (d3bPointEquiv y) c b) (k + 1))) =
              (if p = c then (1 : ℂ) else 0) *
              (ampTaylorCoeff (fun ε => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε) (d3bPointEquiv y) c b) (k + 1) -
               ampTaylorCoeff (fun ε => ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε) (d3bPointEquiv y) c b) (k + 1)) := by
            intro c; rw [← Finset.sum_mul]
            have hη := congrFun (congrFun FixedTangent.metric_mul_self p) c
            simp only [Matrix.mul_apply, Matrix.one_apply] at hη
            rw [hη]
          simp only [h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hswap] at hsum
        exact sub_eq_zero.mp hsum
  -- 1. `metricFirst` analytic, vanishes at `ε = 0`, matches for `k < L`, and at `L` equals `-2 ∂_i u * η a b`!
  have hMF_an : ∀ i a b : Index,
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => metricFirst (g₁ q.1) (d3bPointEquiv q.2) i a b) (ball 0 rε ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => metricFirst (g₂ q.1) (d3bPointEquiv q.2) i a b) (ball 0 rε ×ˢ U) := by
    intro i a b
    have hmk : ∀ (g : ℂ → MetricField),
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => g q.1 (d3bPointEquiv q.2) a b) (ball 0 rε ×ˢ U) →
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => metricFirst (g q.1) (d3bPointEquiv q.2) i a b) (ball 0 rε ×ˢ U) := by
      intro g hg q hq
      refine (d3b_an_k5PD_joint hU hrε hg (finProdFinEquiv i) q hq).congr
        (Filter.Eventually.mono ((isOpen_ball.prod hU).mem_nhds hq) fun q' hq' => ?_)
      have hA : AnalyticAt ℂ (fun x => g q'.1 x a b) (d3bPointEquiv q'.2) :=
        (d3b_an_comp_of (d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _) (by simpa using d3b_an_slice_snd (hg q' hq'))).congr
          (Eventually.of_forall fun x => by simp)
      exact (d3b_coordPartial_eq_k5PD hA i).symm
    exact ⟨hmk g₁ (hg1 a b), hmk g₂ (hg2 a b)⟩
  have hMF0 : ∀ y ∈ U, ∀ i a b : Index,
      metricFirst (g₁ 0) (d3bPointEquiv y) i a b = 0 ∧ metricFirst (g₂ 0) (d3bPointEquiv y) i a b = 0 := by
    intro y hy i a b
    have hyB : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
      rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
      simpa [U, Metric.mem_ball] using hy
    have he1 : (fun x => g₁ 0 x a b) =ᶠ[𝓝 (d3bPointEquiv y)] (fun _ => FixedTangent.metric a b) :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hyB) fun x hx => by
        have hxU : d3bPointEquiv.symm x ∈ U := by
          rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.symm.norm_map]
          simpa [Metric.mem_ball] using hx
        have := (hg0 (d3bPointEquiv.symm x) hxU).1
        simpa using congrFun (congrFun this a) b
    have he2 : (fun x => g₂ 0 x a b) =ᶠ[𝓝 (d3bPointEquiv y)] (fun _ => FixedTangent.metric a b) :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hyB) fun x hx => by
        have hxU : d3bPointEquiv.symm x ∈ U := by
          rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.symm.norm_map]
          simpa [Metric.mem_ball] using hx
        have := (hg0 (d3bPointEquiv.symm x) hxU).2
        simpa using congrFun (congrFun this a) b
    have hshift : Tendsto (shift (d3bPointEquiv y) i) (𝓝 (0 : ℂ)) (𝓝 (d3bPointEquiv y)) := by
      simpa only [CoordinateFields.shift_zero] using ((CoordinateFields.continuous_shift (d3bPointEquiv y) i).continuousAt (x := (0 : ℂ))).tendsto
    exact ⟨by change deriv ((fun x => g₁ 0 x a b) ∘ shift (d3bPointEquiv y) i) 0 = 0
              rw [Filter.EventuallyEq.deriv_eq (he1.comp_tendsto hshift)]; exact deriv_const 0 _,
      by change deriv ((fun x => g₂ 0 x a b) ∘ shift (d3bPointEquiv y) i) 0 = 0
         rw [Filter.EventuallyEq.deriv_eq (he2.comp_tendsto hshift)]; exact deriv_const 0 _⟩
  have hMF_lt : ∀ k < L, ∀ y ∈ U, ∀ i a b : Index,
      ampTaylorCoeff (fun ε => metricFirst (g₁ ε) (d3bPointEquiv y) i a b) k =
        ampTaylorCoeff (fun ε => metricFirst (g₂ ε) (d3bPointEquiv y) i a b) k := by
    intro k hk y hy i a b
    have hA1 : AnalyticAt ℂ (fun ε => metricFirst (g₁ ε) (d3bPointEquiv y) i a b) 0 :=
      d3b_an_slice_fst ((hMF_an i a b).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)
    have hA2 : AnalyticAt ℂ (fun ε => metricFirst (g₂ ε) (d3bPointEquiv y) i a b) 0 :=
      d3b_an_slice_fst ((hMF_an i a b).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)
    apply sub_eq_zero.mp
    rw [← d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1 hA2 k]
    simp only [metricFirst]
    rw [hCP_comm (fun ε x => g₁ ε x a b) (fun ε x => g₂ ε x a b) (hg1 a b) (hg2 a b) i k y hy]
    have hev : (fun w => ampTaylorCoeff (fun ε => g₁ ε (d3bPointEquiv w) a b - g₂ ε (d3bPointEquiv w) a b) k) =ᶠ[𝓝 y] (fun _ => 0) :=
      Filter.Eventually.mono (hU.mem_nhds hy) fun w hw => by
        dsimp only
        rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
          (d3b_an_slice_fst (hg1 a b (0, w) ⟨Metric.mem_ball_self hrε, hw⟩))
          (d3b_an_slice_fst (hg2 a b (0, w) ⟨Metric.mem_ball_self hrε, hw⟩)) k,
          hlt k hk w hw a b, sub_self]
    change fderiv ℂ _ y (Pi.single (finProdFinEquiv i) 1) = 0
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hev]; simp
  have hMF_L : ∀ y ∈ U, ∀ i a b : Index,
      ampTaylorCoeff (fun ε => metricFirst (g₁ ε) (d3bPointEquiv y) i a b - metricFirst (g₂ ε) (d3bPointEquiv y) i a b) L =
        -2 * k5PD (finProdFinEquiv i) u y * FixedTangent.metric a b := by
    intro y hy i a b
    simp only [metricFirst]
    rw [hCP_comm (fun ε x => g₁ ε x a b) (fun ε x => g₂ ε x a b) (hg1 a b) (hg2 a b) i L y hy]
    have hev : (fun w => ampTaylorCoeff (fun ε => g₁ ε (d3bPointEquiv w) a b - g₂ ε (d3bPointEquiv w) a b) L) =ᶠ[𝓝 y]
        (fun w => (-2 * FixedTangent.metric a b) * u w) :=
      Filter.Eventually.mono (hU.mem_nhds hy) fun w hw => by dsimp only; rw [hAtL w hw a b]; ring
    change fderiv ℂ _ y (Pi.single (finProdFinEquiv i) 1) = _
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hev, ((huAn y hy).differentiableAt.hasFDerivAt.const_mul (-2 * FixedTangent.metric a b)).fderiv]
    simp [k5PD]; ring
  -- 2. `connection` analytic, vanishes at `ε = 0`, matches for `k < L`, and at `L` equals
  -- `-∂_b u δ_{mc} - ∂_c u δ_{mb} + (∑ n, η_{mn} ∂_n u) η_{bc}`!
  have hConn_an : ∀ b c m : Index,
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => connection (g₁ q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ q.1)) (d3bPointEquiv q.2) b c m) (ball 0 rε ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => connection (g₂ q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ q.1)) (d3bPointEquiv q.2) b c m) (ball 0 rε ×ˢ U) := by
    intro b c m
    refine ⟨fun q hq => d3b_an_finset_sum Finset.univ _ fun n _ =>
        d3b_an_mul ((hInv_an m n).1 q hq) (d3b_an_div (d3b_an_sub (d3b_an_add ((hMF_an b c n).1 q hq) ((hMF_an c b n).1 q hq)) ((hMF_an n b c).1 q hq)) analyticAt_const (by norm_num)),
      fun q hq => d3b_an_finset_sum Finset.univ _ fun n _ =>
        d3b_an_mul ((hInv_an m n).2 q hq) (d3b_an_div (d3b_an_sub (d3b_an_add ((hMF_an b c n).2 q hq) ((hMF_an c b n).2 q hq)) ((hMF_an n b c).2 q hq)) analyticAt_const (by norm_num))⟩
  have hConn0 : ∀ y ∈ U, ∀ b c m : Index,
      connection (g₁ 0) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ 0)) (d3bPointEquiv y) b c m = 0 ∧
      connection (g₂ 0) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ 0)) (d3bPointEquiv y) b c m = 0 := by
    intro y hy b c m
    constructor <;>
    · simp only [connection, Matrix.mulVec, dotProduct, CoordinateCurvature.lowerConnection]
      refine Finset.sum_eq_zero fun n _ => ?_
      simp [(hMF0 y hy b c n), (hMF0 y hy c b n), (hMF0 y hy n b c)]
  have hConn_lt : ∀ k < L, ∀ y ∈ U, ∀ b c m : Index,
      ampTaylorCoeff (fun ε => connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) b c m) k =
        ampTaylorCoeff (fun ε => connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) b c m) k := by
    intro k hk y hy b c m
    have hlow_an : ∀ (is1 : Bool) (n : Index), AnalyticAt ℂ (fun ε =>
        CoordinateCurvature.lowerConnection (metricFirst ((if is1 then g₁ else g₂) ε) (d3bPointEquiv y)) b c n) 0 := fun is1 n => by
      cases is1
      · exact d3b_an_div (d3b_an_sub (d3b_an_add (d3b_an_slice_fst ((hMF_an b c n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hMF_an c b n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
          (d3b_an_slice_fst ((hMF_an n b c).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))) analyticAt_const (by norm_num)
      · exact d3b_an_div (d3b_an_sub (d3b_an_add (d3b_an_slice_fst ((hMF_an b c n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hMF_an c b n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
          (d3b_an_slice_fst ((hMF_an n b c).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))) analyticAt_const (by norm_num)
    simp only [connection, Matrix.mulVec, dotProduct]
    rw [d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun n _ =>
        d3b_an_mul (d3b_an_slice_fst ((hInv_an m n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) (by simpa using hlow_an true n)) k,
      d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun n _ =>
        d3b_an_mul (d3b_an_slice_fst ((hInv_an m n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) (by simpa using hlow_an false n)) k]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [d3b_ampTaylorCoeff_mul_cauchy hTrunc hRing hBasic
        (d3b_an_slice_fst ((hInv_an m n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) (by simpa using hlow_an true n) k,
      d3b_ampTaylorCoeff_mul_cauchy hTrunc hRing hBasic
        (d3b_an_slice_fst ((hInv_an m n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) (by simpa using hlow_an false n) k]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hInv_lt j (by omega) y hy m n]; congr 1
    have hlow_eq : ∀ r < L, ampTaylorCoeff (fun ε => CoordinateCurvature.lowerConnection (metricFirst (g₁ ε) (d3bPointEquiv y)) b c n) r =
        ampTaylorCoeff (fun ε => CoordinateCurvature.lowerConnection (metricFirst (g₂ ε) (d3bPointEquiv y)) b c n) r := by
      intro r hr
      unfold CoordinateCurvature.lowerConnection
      have hdiv : ∀ (f : ℂ → ℂ), (fun ε => f ε / 2) = (fun ε => (2 : ℂ)⁻¹ * f ε) := fun f => funext fun ε => div_eq_inv_mul _ _
      rw [hdiv, hdiv,
        d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ (d3b_an_sub (d3b_an_add (d3b_an_slice_fst ((hMF_an b c n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hMF_an c b n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
          (d3b_an_slice_fst ((hMF_an n b c).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))) r,
        d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ (d3b_an_sub (d3b_an_add (d3b_an_slice_fst ((hMF_an b c n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hMF_an c b n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
          (d3b_an_slice_fst ((hMF_an n b c).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))) r,
        d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic (d3b_an_add (d3b_an_slice_fst ((hMF_an b c n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hMF_an c b n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
          (d3b_an_slice_fst ((hMF_an n b c).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) r,
        d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic (d3b_an_add (d3b_an_slice_fst ((hMF_an b c n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hMF_an c b n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
          (d3b_an_slice_fst ((hMF_an n b c).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) r,
        d3b_ampTaylorCoeff_add_lin hTrunc hRing hBasic
          (d3b_an_slice_fst ((hMF_an b c n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hMF_an c b n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) r,
        d3b_ampTaylorCoeff_add_lin hTrunc hRing hBasic
          (d3b_an_slice_fst ((hMF_an b c n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hMF_an c b n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) r,
        hMF_lt r hr y hy b c n, hMF_lt r hr y hy c b n, hMF_lt r hr y hy n b c]
    exact hlow_eq (k - j) (by omega)
  have hConn_L : ∀ y ∈ U, ∀ b c m : Index,
      ampTaylorCoeff (fun ε => connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) b c m -
        connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) b c m) L =
      -(if m = c then k5PD (finProdFinEquiv b) u y else 0) -
      (if m = b then k5PD (finProdFinEquiv c) u y else 0) +
      (∑ n : Index, FixedTangent.metric m n * k5PD (finProdFinEquiv n) u y) * FixedTangent.metric b c := by
    intro y hy b c m
    have hsum_rew : (fun ε => connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) b c m -
        connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) b c m) =
        (fun ε => ∑ n : Index,
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε) (d3bPointEquiv y) m n *
            CoordinateCurvature.lowerConnection (metricFirst (g₁ ε) (d3bPointEquiv y)) b c n -
          ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε) (d3bPointEquiv y) m n *
            CoordinateCurvature.lowerConnection (metricFirst (g₂ ε) (d3bPointEquiv y)) b c n)) := by
      funext ε; simp only [connection, Matrix.mulVec, dotProduct, Finset.sum_sub_distrib]
    rw [hsum_rew]
    have hlow_an : ∀ (is1 : Bool) (n : Index), AnalyticAt ℂ (fun ε =>
        CoordinateCurvature.lowerConnection (metricFirst ((if is1 then g₁ else g₂) ε) (d3bPointEquiv y)) b c n) 0 := fun is1 n => by
      cases is1
      · exact d3b_an_div (d3b_an_sub (d3b_an_add (d3b_an_slice_fst ((hMF_an b c n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hMF_an c b n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
          (d3b_an_slice_fst ((hMF_an n b c).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))) analyticAt_const (by norm_num)
      · exact d3b_an_div (d3b_an_sub (d3b_an_add (d3b_an_slice_fst ((hMF_an b c n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hMF_an c b n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
          (d3b_an_slice_fst ((hMF_an n b c).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))) analyticAt_const (by norm_num)
    rw [d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun n _ =>
      d3b_an_sub (d3b_an_mul (d3b_an_slice_fst ((hInv_an m n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) (by simpa using hlow_an true n))
        (d3b_an_mul (d3b_an_slice_fst ((hInv_an m n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) (by simpa using hlow_an false n))) L]
    have hterm : ∀ n : Index,
        ampTaylorCoeff (fun ε =>
          ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε) (d3bPointEquiv y) m n *
            CoordinateCurvature.lowerConnection (metricFirst (g₁ ε) (d3bPointEquiv y)) b c n -
          ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε) (d3bPointEquiv y) m n *
            CoordinateCurvature.lowerConnection (metricFirst (g₂ ε) (d3bPointEquiv y)) b c n) L =
        FixedTangent.metric m n *
          (-k5PD (finProdFinEquiv b) u y * FixedTangent.metric c n -
           k5PD (finProdFinEquiv c) u y * FixedTangent.metric b n +
           k5PD (finProdFinEquiv n) u y * FixedTangent.metric b c) := by
      intro n
      have hB_lt : ∀ k < L, ampTaylorCoeff (fun ε => CoordinateCurvature.lowerConnection (metricFirst (g₁ ε) (d3bPointEquiv y)) b c n) k =
          ampTaylorCoeff (fun ε => CoordinateCurvature.lowerConnection (metricFirst (g₂ ε) (d3bPointEquiv y)) b c n) k := by
        intro k hk
        unfold CoordinateCurvature.lowerConnection
        have hdiv : ∀ (f : ℂ → ℂ), (fun ε => f ε / 2) = (fun ε => (2 : ℂ)⁻¹ * f ε) := fun f => funext fun ε => div_eq_inv_mul _ _
        rw [hdiv, hdiv,
          d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ (d3b_an_sub (d3b_an_add (d3b_an_slice_fst ((hMF_an b c n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
            (d3b_an_slice_fst ((hMF_an c b n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
            (d3b_an_slice_fst ((hMF_an n b c).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))) k,
          d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ (d3b_an_sub (d3b_an_add (d3b_an_slice_fst ((hMF_an b c n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
            (d3b_an_slice_fst ((hMF_an c b n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
            (d3b_an_slice_fst ((hMF_an n b c).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))) k,
          d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic (d3b_an_add (d3b_an_slice_fst ((hMF_an b c n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
            (d3b_an_slice_fst ((hMF_an c b n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
            (d3b_an_slice_fst ((hMF_an n b c).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) k,
          d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic (d3b_an_add (d3b_an_slice_fst ((hMF_an b c n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
            (d3b_an_slice_fst ((hMF_an c b n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
            (d3b_an_slice_fst ((hMF_an n b c).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) k,
          d3b_ampTaylorCoeff_add_lin hTrunc hRing hBasic
            (d3b_an_slice_fst ((hMF_an b c n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
            (d3b_an_slice_fst ((hMF_an c b n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) k,
          d3b_ampTaylorCoeff_add_lin hTrunc hRing hBasic
            (d3b_an_slice_fst ((hMF_an b c n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
            (d3b_an_slice_fst ((hMF_an c b n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) k,
          hMF_lt k hk y hy b c n, hMF_lt k hk y hy c b n, hMF_lt k hk y hy n b c]
      rw [d3b_ampTaylorCoeff_mul_diff_B0_zero hTrunc hRing hBasic hL
        (d3b_an_slice_fst ((hInv_an m n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (d3b_an_slice_fst ((hInv_an m n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (by simpa using hlow_an true n) (by simpa using hlow_an false n)
        (by simp [CoordinateCurvature.lowerConnection, (hMF0 y hy b c n).1, (hMF0 y hy c b n).1, (hMF0 y hy n b c).1])
        (by simp [CoordinateCurvature.lowerConnection, (hMF0 y hy b c n).2, (hMF0 y hy c b n).2, (hMF0 y hy n b c).2])
        (fun k hk => hInv_lt k hk y hy m n) hB_lt]
      rw [(hInv0 y hy).1]; congr 1
      have hdiff_low : (fun ε => CoordinateCurvature.lowerConnection (metricFirst (g₁ ε) (d3bPointEquiv y)) b c n -
          CoordinateCurvature.lowerConnection (metricFirst (g₂ ε) (d3bPointEquiv y)) b c n) =
          (fun ε => (2 : ℂ)⁻¹ * ((metricFirst (g₁ ε) (d3bPointEquiv y) b c n - metricFirst (g₂ ε) (d3bPointEquiv y) b c n) +
            (metricFirst (g₁ ε) (d3bPointEquiv y) c b n - metricFirst (g₂ ε) (d3bPointEquiv y) c b n) -
            (metricFirst (g₁ ε) (d3bPointEquiv y) n b c - metricFirst (g₂ ε) (d3bPointEquiv y) n b c))) := by
        funext ε; simp only [CoordinateCurvature.lowerConnection]; ring
      rw [hdiff_low]
      have hd1 := d3b_an_sub (d3b_an_slice_fst ((hMF_an b c n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (d3b_an_slice_fst ((hMF_an b c n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
      have hd2 := d3b_an_sub (d3b_an_slice_fst ((hMF_an c b n).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (d3b_an_slice_fst ((hMF_an c b n).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
      have hd3 := d3b_an_sub (d3b_an_slice_fst ((hMF_an n b c).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (d3b_an_slice_fst ((hMF_an n b c).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
      rw [d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic _ (d3b_an_sub (d3b_an_add hd1 hd2) hd3) L,
        d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic (d3b_an_add hd1 hd2) hd3 L,
        d3b_ampTaylorCoeff_add_lin hTrunc hRing hBasic hd1 hd2 L,
        hMF_L y hy b c n, hMF_L y hy c b n, hMF_L y hy n b c]
      ring
    simp_rw [hterm, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hη_id : ∀ x : Index, (∑ n : Index, FixedTangent.metric m n * FixedTangent.metric x n) =
        if m = x then 1 else 0 := by
      intro x
      have h1 := congrFun (congrFun FixedTangent.metric_mul_self m) x
      simp only [Matrix.mul_apply, Matrix.one_apply] at h1
      rw [← h1]; refine Finset.sum_congr rfl fun n _ => by rw [FixedTangent.metric_symmetric x n]
    have hs1 : (∑ n : Index, FixedTangent.metric m n * (-k5PD (finProdFinEquiv b) u y * FixedTangent.metric c n)) =
        -(if m = c then k5PD (finProdFinEquiv b) u y else 0) := by
      have : (∑ n : Index, FixedTangent.metric m n * (-k5PD (finProdFinEquiv b) u y * FixedTangent.metric c n)) =
          (-k5PD (finProdFinEquiv b) u y) * ∑ n : Index, FixedTangent.metric m n * FixedTangent.metric c n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      rw [this, hη_id c]; split_ifs <;> ring
    have hs2 : (∑ n : Index, FixedTangent.metric m n * (k5PD (finProdFinEquiv c) u y * FixedTangent.metric b n)) =
        if m = b then k5PD (finProdFinEquiv c) u y else 0 := by
      have : (∑ n : Index, FixedTangent.metric m n * (k5PD (finProdFinEquiv c) u y * FixedTangent.metric b n)) =
          (k5PD (finProdFinEquiv c) u y) * ∑ n : Index, FixedTangent.metric m n * FixedTangent.metric b n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      rw [this, hη_id b]; split_ifs <;> ring
    have hs3 : (∑ n : Index, FixedTangent.metric m n * (k5PD (finProdFinEquiv n) u y * FixedTangent.metric b c)) =
        (∑ n : Index, FixedTangent.metric m n * k5PD (finProdFinEquiv n) u y) * FixedTangent.metric b c := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => by ring
    rw [hs1, hs2, hs3]
  -- 3. `raisedCurvature`, `curvature`, and `generationRicci`!
  -- Because `connection 0 = 0`, all quadratic `Γ * Γ` terms contribute `0` at order `L`,
  -- `g * raisedCurvature` multiplies by `η`, and `g⁻¹ * curvature` multiplies by `η`!
  have hRC_an : ∀ a b c m : Index,
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => raisedCurvature (g₁ q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ q.1)) (d3bPointEquiv q.2) a b c m) (ball 0 rε ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => raisedCurvature (g₂ q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ q.1)) (d3bPointEquiv q.2) a b c m) (ball 0 rε ×ˢ U) := by
    intro a b c m
    have hmk : ∀ (is1 : Bool),
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => raisedCurvature ((if is1 then g₁ else g₂) q.1)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse ((if is1 then g₁ else g₂) q.1)) (d3bPointEquiv q.2) a b c m) (ball 0 rε ×ˢ U) := by
      intro is1
      have hC : ∀ p r s, AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => connection ((if is1 then g₁ else g₂) q.1)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse ((if is1 then g₁ else g₂) q.1)) (d3bPointEquiv q.2) p r s) (ball 0 rε ×ˢ U) :=
        fun p r s => by cases is1; exact (hConn_an p r s).2; exact (hConn_an p r s).1
      have hd_an : ∀ (d0 p r : Index), AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) =>
          coordPartial d0 (fun x => connection ((if is1 then g₁ else g₂) q.1)
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse ((if is1 then g₁ else g₂) q.1)) x p r m) (d3bPointEquiv q.2)) (ball 0 rε ×ˢ U) := by
        intro d0 p r q hq
        refine (d3b_an_k5PD_joint hU hrε (hC p r m) (finProdFinEquiv d0) q hq).congr
          (Filter.Eventually.mono ((isOpen_ball.prod hU).mem_nhds hq) fun q' hq' => ?_)
        have hA : AnalyticAt ℂ (fun x => connection ((if is1 then g₁ else g₂) q'.1)
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse ((if is1 then g₁ else g₂) q'.1)) x p r m) (d3bPointEquiv q'.2) :=
          (d3b_an_comp_of (d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _) (by simpa using d3b_an_slice_snd (hC p r m q' hq'))).congr
            (Eventually.of_forall fun x => by simp)
        exact (d3b_coordPartial_eq_k5PD hA d0).symm
      exact fun q hq => d3b_an_add (d3b_an_sub (hd_an a b c q hq) (hd_an b a c q hq))
        (d3b_an_finset_sum Finset.univ _ fun n _ => d3b_an_sub (d3b_an_mul (hC a n m q hq) (hC b c n q hq))
          (d3b_an_mul (hC b n m q hq) (hC a c n q hq)))
    exact ⟨by simpa using hmk true, by simpa using hmk false⟩
  have hRC0 : ∀ y ∈ U, ∀ a b c m : Index,
      raisedCurvature (g₁ 0) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ 0)) (d3bPointEquiv y) a b c m = 0 ∧
      raisedCurvature (g₂ 0) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ 0)) (d3bPointEquiv y) a b c m = 0 := by
    intro y hy a b c m
    have hyB : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
      rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
      simpa [U, Metric.mem_ball] using hy
    have hshift : ∀ d0 : Index, Tendsto (shift (d3bPointEquiv y) d0) (𝓝 (0 : ℂ)) (𝓝 (d3bPointEquiv y)) := fun d0 => by
      simpa only [CoordinateFields.shift_zero] using ((CoordinateFields.continuous_shift (d3bPointEquiv y) d0).continuousAt (x := (0 : ℂ))).tendsto
    have hcp0 : ∀ (is1 : Bool) (d0 p r : Index), coordPartial d0 (fun x => connection ((if is1 then g₁ else g₂) 0)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse ((if is1 then g₁ else g₂) 0)) x p r m) (d3bPointEquiv y) = 0 := by
      intro is1 d0 p r
      have hev : (fun x => connection ((if is1 then g₁ else g₂) 0)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse ((if is1 then g₁ else g₂) 0)) x p r m) =ᶠ[𝓝 (d3bPointEquiv y)] (fun _ => 0) :=
        Filter.Eventually.mono (isOpen_ball.mem_nhds hyB) fun x hx => by
          have hw : d3bPointEquiv.symm x ∈ U := by
            rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.symm.norm_map]
            simpa [Metric.mem_ball] using hx
          cases is1; simpa using (hConn0 _ hw p r m).2; simpa using (hConn0 _ hw p r m).1
      change deriv ((fun x => connection ((if is1 then g₁ else g₂) 0)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse ((if is1 then g₁ else g₂) 0)) x p r m) ∘
        shift (d3bPointEquiv y) d0) 0 = 0
      rw [Filter.EventuallyEq.deriv_eq (hev.comp_tendsto (hshift d0))]; exact deriv_const 0 _
    have hcp1 : ∀ d0 p r : Index, coordPartial d0 (fun x => connection (g₁ 0) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ 0)) x p r m) (d3bPointEquiv y) = 0 :=
      fun d0 p r => by simpa using hcp0 true d0 p r
    have hcp2 : ∀ d0 p r : Index, coordPartial d0 (fun x => connection (g₂ 0) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ 0)) x p r m) (d3bPointEquiv y) = 0 :=
      fun d0 p r => by simpa using hcp0 false d0 p r
    exact ⟨by unfold raisedCurvature; simp [hcp1, hConn0 y hy],
      by unfold raisedCurvature; simp [hcp2, hConn0 y hy]⟩
  have hRC_lt : ∀ k < L, ∀ y ∈ U, ∀ a b c m : Index,
      ampTaylorCoeff (fun ε => raisedCurvature (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a b c m) k =
        ampTaylorCoeff (fun ε => raisedCurvature (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a b c m) k := by
    intro k hk y hy a b c m
    have hA1 := d3b_an_slice_fst ((hRC_an a b c m).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)
    have hA2 := d3b_an_slice_fst ((hRC_an a b c m).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)
    apply sub_eq_zero.mp; rw [← d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1 hA2 k]
    have hcp_lt : ∀ d0 p r : Index, ampTaylorCoeff (fun ε =>
        coordPartial d0 (fun x => connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) x p r m) (d3bPointEquiv y) -
        coordPartial d0 (fun x => connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) x p r m) (d3bPointEquiv y)) k = 0 := by
      intro d0 p r
      rw [hCP_comm _ _ (hConn_an p r m).1 (hConn_an p r m).2 d0 k y hy]
      have hev : (fun w => ampTaylorCoeff (fun ε =>
          connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv w) p r m -
          connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv w) p r m) k) =ᶠ[𝓝 y] (fun _ => 0) :=
        Filter.Eventually.mono (hU.mem_nhds hy) fun w hw => by
          dsimp only
          rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
            (d3b_an_slice_fst ((hConn_an p r m).1 (0, w) ⟨Metric.mem_ball_self hrε, hw⟩))
            (d3b_an_slice_fst ((hConn_an p r m).2 (0, w) ⟨Metric.mem_ball_self hrε, hw⟩)) k,
            hConn_lt k hk w hw p r m, sub_self]
      change fderiv ℂ _ y (Pi.single (finProdFinEquiv d0) 1) = 0; rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hev]; simp
    have hquad_lt : ∀ p r s p' r' s' : Index, ampTaylorCoeff (fun ε =>
        connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) p r s *
        connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) p' r' s' -
        connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) p r s *
        connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) p' r' s') k = 0 := by
      intro p r s p' r' s'
      rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
          (d3b_an_mul (d3b_an_slice_fst ((hConn_an p r s).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
            (d3b_an_slice_fst ((hConn_an p' r' s').1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
          (d3b_an_mul (d3b_an_slice_fst ((hConn_an p r s).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
            (d3b_an_slice_fst ((hConn_an p' r' s').2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))) k,
        d3b_ampTaylorCoeff_mul_cauchy hTrunc hRing hBasic
          (d3b_an_slice_fst ((hConn_an p r s).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hConn_an p' r' s').1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) k,
        d3b_ampTaylorCoeff_mul_cauchy hTrunc hRing hBasic
          (d3b_an_slice_fst ((hConn_an p r s).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hConn_an p' r' s').2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) k,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hConn_lt j (by omega) y hy p r s, hConn_lt (k - j) (by omega) y hy p' r' s', sub_self]
    have hrew : (fun ε => raisedCurvature (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a b c m -
        raisedCurvature (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a b c m) =
        (fun ε => (coordPartial a (fun x => connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) x b c m) (d3bPointEquiv y) -
          coordPartial a (fun x => connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) x b c m) (d3bPointEquiv y)) -
          (coordPartial b (fun x => connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) x a c m) (d3bPointEquiv y) -
          coordPartial b (fun x => connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) x a c m) (d3bPointEquiv y)) +
          ∑ n : Index, ((connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a n m *
            connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) b c n -
            connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a n m *
            connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) b c n) -
            (connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) b n m *
            connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a c n -
            connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) b n m *
            connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a c n))) := by
      funext ε
      have hsum : (∑ n : Index, (connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a n m *
          connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) b c n -
          connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) b n m *
          connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a c n)) -
        (∑ n : Index, (connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a n m *
          connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) b c n -
          connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) b n m *
          connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a c n)) =
        ∑ n : Index, ((connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a n m *
          connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) b c n -
          connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a n m *
          connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) b c n) -
          (connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) b n m *
          connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a c n -
          connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) b n m *
          connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a c n)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => by ring
      simp only [raisedCurvature]; linear_combination hsum
    have hd_an_eps : ∀ (is1 : Bool) (d0 p r : Index), AnalyticAt ℂ (fun ε =>
        coordPartial d0 (fun x => connection ((if is1 then g₁ else g₂) ε)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse ((if is1 then g₁ else g₂) ε)) x p r m) (d3bPointEquiv y)) 0 := by
      intro is1 d0 p r
      have hC : AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => connection ((if is1 then g₁ else g₂) q.1)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse ((if is1 then g₁ else g₂) q.1)) (d3bPointEquiv q.2) p r m) (ball 0 rε ×ˢ U) := by
        cases is1; exact (hConn_an p r m).2; exact (hConn_an p r m).1
      have hpd := d3b_an_k5PD_joint hU hrε hC (finProdFinEquiv d0) (0, y) ⟨Metric.mem_ball_self hrε, hy⟩
      refine (d3b_an_slice_fst hpd).congr
        (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε)) fun ε hε => ?_)
      have hA : AnalyticAt ℂ (fun x => connection ((if is1 then g₁ else g₂) ε)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse ((if is1 then g₁ else g₂) ε)) x p r m) (d3bPointEquiv y) :=
        (d3b_an_comp_of (d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _) (by simpa using d3b_an_slice_snd (hC (ε, y) ⟨hε, hy⟩))).congr
          (Eventually.of_forall fun x => by simp)
      exact (d3b_coordPartial_eq_k5PD hA d0).symm
    have hq_an : ∀ p r s p' r' s', AnalyticAt ℂ (fun ε =>
        connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) p r s *
        connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) p' r' s' -
        connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) p r s *
        connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) p' r' s') 0 :=
      fun p r s p' r' s' => d3b_an_sub
        (d3b_an_mul (d3b_an_slice_fst ((hConn_an p r s).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hConn_an p' r' s').1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
        (d3b_an_mul (d3b_an_slice_fst ((hConn_an p r s).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hConn_an p' r' s').2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
    rw [hrew,
      d3b_ampTaylorCoeff_add_lin hTrunc hRing hBasic
        (d3b_an_sub (d3b_an_sub (by simpa using hd_an_eps true a b c) (by simpa using hd_an_eps false a b c))
          (d3b_an_sub (by simpa using hd_an_eps true b a c) (by simpa using hd_an_eps false b a c)))
        (d3b_an_finset_sum Finset.univ _ fun n _ => d3b_an_sub (hq_an a n m b c n) (hq_an b n m a c n)) k,
      d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
        (d3b_an_sub (by simpa using hd_an_eps true a b c) (by simpa using hd_an_eps false a b c))
        (d3b_an_sub (by simpa using hd_an_eps true b a c) (by simpa using hd_an_eps false b a c)) k,
      d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun n _ => d3b_an_sub (hq_an a n m b c n) (hq_an b n m a c n)) k,
      hcp_lt a b c, hcp_lt b a c, sub_self, zero_add]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic (hq_an a n m b c n) (hq_an b n m a c n) k,
      hquad_lt a n m b c n, hquad_lt b n m a c n, sub_self]
  -- At order `L`, `raisedCurvature` difference is `∂_a (δΓ^m_{bc}) - ∂_b (δΓ^m_{ac})`!
  have hRC_L : ∀ y ∈ U, ∀ a b c m : Index,
      ampTaylorCoeff (fun ε => raisedCurvature (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a b c m -
        raisedCurvature (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a b c m) L =
      k5PD (finProdFinEquiv a) (fun w => -(if m = c then k5PD (finProdFinEquiv b) u w else 0) -
          (if m = b then k5PD (finProdFinEquiv c) u w else 0) +
          (∑ n : Index, FixedTangent.metric m n * k5PD (finProdFinEquiv n) u w) * FixedTangent.metric b c) y -
      k5PD (finProdFinEquiv b) (fun w => -(if m = c then k5PD (finProdFinEquiv a) u w else 0) -
          (if m = a then k5PD (finProdFinEquiv c) u w else 0) +
          (∑ n : Index, FixedTangent.metric m n * k5PD (finProdFinEquiv n) u w) * FixedTangent.metric a c) y := by
    intro y hy a b c m
    have hd_an_eps : ∀ (is1 : Bool) (d0 p r : Index), AnalyticAt ℂ (fun ε =>
        coordPartial d0 (fun x => connection ((if is1 then g₁ else g₂) ε)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse ((if is1 then g₁ else g₂) ε)) x p r m) (d3bPointEquiv y)) 0 := by
      intro is1 d0 p r
      have hC : AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => connection ((if is1 then g₁ else g₂) q.1)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse ((if is1 then g₁ else g₂) q.1)) (d3bPointEquiv q.2) p r m) (ball 0 rε ×ˢ U) := by
        cases is1; exact (hConn_an p r m).2; exact (hConn_an p r m).1
      have hpd := d3b_an_k5PD_joint hU hrε hC (finProdFinEquiv d0) (0, y) ⟨Metric.mem_ball_self hrε, hy⟩
      refine (d3b_an_slice_fst hpd).congr
        (Filter.Eventually.mono (isOpen_ball.mem_nhds (Metric.mem_ball_self hrε)) fun ε hε => ?_)
      have hA : AnalyticAt ℂ (fun x => connection ((if is1 then g₁ else g₂) ε)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse ((if is1 then g₁ else g₂) ε)) x p r m) (d3bPointEquiv y) :=
        (d3b_an_comp_of (d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _) (by simpa using d3b_an_slice_snd (hC (ε, y) ⟨hε, hy⟩))).congr
          (Eventually.of_forall fun x => by simp)
      exact (d3b_coordPartial_eq_k5PD hA d0).symm
    have hq_an : ∀ p r s p' r' s', AnalyticAt ℂ (fun ε =>
        connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) p r s *
        connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) p' r' s' -
        connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) p r s *
        connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) p' r' s') 0 :=
      fun p r s p' r' s' => d3b_an_sub
        (d3b_an_mul (d3b_an_slice_fst ((hConn_an p r s).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hConn_an p' r' s').1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
        (d3b_an_mul (d3b_an_slice_fst ((hConn_an p r s).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hConn_an p' r' s').2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
    have hrew : (fun ε => raisedCurvature (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a b c m -
        raisedCurvature (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a b c m) =
        (fun ε => (coordPartial a (fun x => connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) x b c m) (d3bPointEquiv y) -
          coordPartial a (fun x => connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) x b c m) (d3bPointEquiv y)) -
          (coordPartial b (fun x => connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) x a c m) (d3bPointEquiv y) -
          coordPartial b (fun x => connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) x a c m) (d3bPointEquiv y)) +
          ∑ n : Index, ((connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a n m *
            connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) b c n -
            connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a n m *
            connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) b c n) -
            (connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) b n m *
            connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a c n -
            connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) b n m *
            connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a c n))) := by
      funext ε
      have hsum : (∑ n : Index, (connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a n m *
          connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) b c n -
          connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) b n m *
          connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a c n)) -
        (∑ n : Index, (connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a n m *
          connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) b c n -
          connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) b n m *
          connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a c n)) =
        ∑ n : Index, ((connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a n m *
          connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) b c n -
          connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a n m *
          connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) b c n) -
          (connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) b n m *
          connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a c n -
          connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) b n m *
          connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a c n)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => by ring
      simp only [raisedCurvature]; linear_combination hsum
    rw [hrew,
      d3b_ampTaylorCoeff_add_lin hTrunc hRing hBasic
        (d3b_an_sub (d3b_an_sub (by simpa using hd_an_eps true a b c) (by simpa using hd_an_eps false a b c))
          (d3b_an_sub (by simpa using hd_an_eps true b a c) (by simpa using hd_an_eps false b a c)))
        (d3b_an_finset_sum Finset.univ _ fun n _ => d3b_an_sub (hq_an a n m b c n) (hq_an b n m a c n)) L,
      d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
        (d3b_an_sub (by simpa using hd_an_eps true a b c) (by simpa using hd_an_eps false a b c))
        (d3b_an_sub (by simpa using hd_an_eps true b a c) (by simpa using hd_an_eps false b a c)) L,
      d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun n _ => d3b_an_sub (hq_an a n m b c n) (hq_an b n m a c n)) L]
    have hq_zero : ∀ p r s p' r' s', ampTaylorCoeff (fun ε =>
        connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) p r s *
        connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) p' r' s' -
        connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) p r s *
        connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) p' r' s') L = 0 := by
      intro p r s p' r' s'
      rw [d3b_ampTaylorCoeff_mul_diff_B0_zero hTrunc hRing hBasic hL
        (d3b_an_slice_fst ((hConn_an p r s).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (d3b_an_slice_fst ((hConn_an p r s).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (d3b_an_slice_fst ((hConn_an p' r' s').1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (d3b_an_slice_fst ((hConn_an p' r' s').2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (hConn0 y hy p' r' s').1 (hConn0 y hy p' r' s').2
        (fun k hk => hConn_lt k hk y hy p r s) (fun k hk => hConn_lt k hk y hy p' r' s'),
        (hConn0 y hy p r s).1, zero_mul]
    have hsum0 : ∑ n : Index, ampTaylorCoeff (fun ε =>
        (connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a n m *
         connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) b c n -
         connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a n m *
         connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) b c n) -
        (connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) b n m *
         connection (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a c n -
         connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) b n m *
         connection (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a c n)) L = 0 :=
      Finset.sum_eq_zero fun n _ => by
        rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic (hq_an a n m b c n) (hq_an b n m a c n) L,
          hq_zero a n m b c n, hq_zero b n m a c n, sub_self]
    rw [hsum0, add_zero, hCP_comm _ _ (hConn_an b c m).1 (hConn_an b c m).2 a L y hy,
      hCP_comm _ _ (hConn_an a c m).1 (hConn_an a c m).2 b L y hy]
    congr 1
    · change fderiv ℂ _ y (Pi.single (finProdFinEquiv a) 1) = fderiv ℂ _ y (Pi.single (finProdFinEquiv a) 1)
      rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (Filter.Eventually.mono (hU.mem_nhds hy) fun w hw => hConn_L w hw b c m)]
    · change fderiv ℂ _ y (Pi.single (finProdFinEquiv b) 1) = fderiv ℂ _ y (Pi.single (finProdFinEquiv b) 1)
      rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (Filter.Eventually.mono (hU.mem_nhds hy) fun w hw => hConn_L w hw a c m)]
  -- 4. Contract `raisedCurvature` into `generationRicci`: `∑ a, d, m, η^{ad} η_{dm} δR^m_{abc} = ∑ a, δR^a_{abc}`!
  intro y hy b c
  have hcurv_an : ∀ a d : Index,
      AnalyticAt ℂ (fun ε => curvature (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a b c d) 0 ∧
      AnalyticAt ℂ (fun ε => curvature (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a b c d) 0 :=
    fun a d => ⟨d3b_an_finset_sum Finset.univ _ fun m _ =>
        d3b_an_mul (d3b_an_slice_fst (hg1 d m (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hRC_an a b c m).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)),
      d3b_an_finset_sum Finset.univ _ fun m _ =>
        d3b_an_mul (d3b_an_slice_fst (hg2 d m (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hRC_an a b c m).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))⟩
  have hcurv_lt : ∀ k < L, ∀ a d : Index,
      ampTaylorCoeff (fun ε => curvature (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a b c d) k =
        ampTaylorCoeff (fun ε => curvature (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a b c d) k := by
    intro k hk a d
    simp only [curvature]
    rw [d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun m _ =>
        d3b_an_mul (d3b_an_slice_fst (hg1 d m (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hRC_an a b c m).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))) k,
      d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun m _ =>
        d3b_an_mul (d3b_an_slice_fst (hg2 d m (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hRC_an a b c m).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))) k]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [d3b_ampTaylorCoeff_mul_cauchy hTrunc hRing hBasic
        (d3b_an_slice_fst (hg1 d m (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (d3b_an_slice_fst ((hRC_an a b c m).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) k,
      d3b_ampTaylorCoeff_mul_cauchy hTrunc hRing hBasic
        (d3b_an_slice_fst (hg2 d m (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (d3b_an_slice_fst ((hRC_an a b c m).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) k]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hlt j (by omega) y hy d m, hRC_lt (k - j) (by omega) y hy a b c m]
  have hric_rew : (fun ε => generationRicci (g₁ ε) (d3bPointEquiv y) b c - generationRicci (g₂ ε) (d3bPointEquiv y) b c) =
      (fun ε => ∑ a : Index, ∑ d : Index,
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε) (d3bPointEquiv y) a d *
          curvature (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a b c d -
         ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε) (d3bPointEquiv y) a d *
          curvature (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a b c d)) := by
    funext ε; simp only [generationRicci, WaveMetricGeometry.ricci, ← Finset.sum_sub_distrib]
  rw [hric_rew, d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun a _ =>
    d3b_an_finset_sum Finset.univ _ fun d _ => d3b_an_sub
      (d3b_an_mul (d3b_an_slice_fst ((hInv_an a d).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) (hcurv_an a d).1)
      (d3b_an_mul (d3b_an_slice_fst ((hInv_an a d).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) (hcurv_an a d).2)) L]
  have hinner : ∀ a : Index,
      ampTaylorCoeff (fun ε => ∑ d : Index,
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε) (d3bPointEquiv y) a d *
          curvature (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a b c d -
         ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε) (d3bPointEquiv y) a d *
          curvature (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a b c d)) L =
      ampTaylorCoeff (fun ε => raisedCurvature (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a b c a -
        raisedCurvature (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a b c a) L := by
    intro a
    rw [d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun d _ => d3b_an_sub
      (d3b_an_mul (d3b_an_slice_fst ((hInv_an a d).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) (hcurv_an a d).1)
      (d3b_an_mul (d3b_an_slice_fst ((hInv_an a d).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)) (hcurv_an a d).2)) L]
    have hstep1 : ∀ d : Index,
        ampTaylorCoeff (fun ε =>
          ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε) (d3bPointEquiv y) a d *
            curvature (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a b c d -
          ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε) (d3bPointEquiv y) a d *
            curvature (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a b c d) L =
        FixedTangent.metric a d * ∑ m : Index, FixedTangent.metric d m *
          ampTaylorCoeff (fun ε => raisedCurvature (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a b c m -
            raisedCurvature (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a b c m) L := by
      intro d
      rw [d3b_ampTaylorCoeff_mul_diff_B0_zero hTrunc hRing hBasic hL
        (d3b_an_slice_fst ((hInv_an a d).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (d3b_an_slice_fst ((hInv_an a d).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (hcurv_an a d).1 (hcurv_an a d).2
        (by simp [curvature, (hRC0 y hy)]) (by simp [curvature, (hRC0 y hy)])
        (fun k hk => hInv_lt k hk y hy a d) (fun k hk => hcurv_lt k hk a d),
        (hInv0 y hy).1]
      congr 1
      have hcr : (fun ε => curvature (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a b c d -
          curvature (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a b c d) =
          (fun ε => ∑ m : Index,
            (g₁ ε (d3bPointEquiv y) d m * raisedCurvature (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a b c m -
             g₂ ε (d3bPointEquiv y) d m * raisedCurvature (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a b c m)) := by
        funext ε; simp only [curvature, ← Finset.sum_sub_distrib]
      rw [hcr, d3b_ampTaylorCoeff_finset_sum hTrunc hRing hBasic Finset.univ _ (fun m _ => d3b_an_sub
        (d3b_an_mul (d3b_an_slice_fst (hg1 d m (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hRC_an a b c m).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))
        (d3b_an_mul (d3b_an_slice_fst (hg2 d m (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
          (d3b_an_slice_fst ((hRC_an a b c m).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩)))) L]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [d3b_ampTaylorCoeff_mul_diff_B0_zero hTrunc hRing hBasic hL
        (d3b_an_slice_fst (hg1 d m (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (d3b_an_slice_fst (hg2 d m (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (d3b_an_slice_fst ((hRC_an a b c m).1 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (d3b_an_slice_fst ((hRC_an a b c m).2 (0, y) ⟨Metric.mem_ball_self hrε, hy⟩))
        (hRC0 y hy a b c m).1 (hRC0 y hy a b c m).2
        (fun k hk => hlt k hk y hy d m) (fun k hk => hRC_lt k hk y hy a b c m), (hg0 y hy).1]
    simp_rw [hstep1, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hη_mul : ∀ m : Index, (∑ d : Index, FixedTangent.metric a d * FixedTangent.metric d m *
        ampTaylorCoeff (fun ε => raisedCurvature (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a b c m -
          raisedCurvature (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a b c m) L) =
        (if a = m then (1 : ℂ) else 0) *
        ampTaylorCoeff (fun ε => raisedCurvature (g₁ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₁ ε)) (d3bPointEquiv y) a b c m -
          raisedCurvature (g₂ ε) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g₂ ε)) (d3bPointEquiv y) a b c m) L := by
      intro m; rw [← Finset.sum_mul]
      have h1 := congrFun (congrFun FixedTangent.metric_mul_self a) m
      simp only [Matrix.mul_apply, Matrix.one_apply] at h1
      rw [h1]
    simp only [hη_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  -- Expand the `k5PD` derivatives of the linear combinations of `k5PD u` and simplify using Schwarz symmetry!
  have hu_pd_an : ∀ p : Index, AnalyticOnNhd ℂ (k5PD (finProdFinEquiv p) u) U := by
    intro p w hw
    have hfd : AnalyticAt ℂ (fderiv ℂ u) w := (huAn w hw).fderiv
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single (finProdFinEquiv p) (1 : ℂ))).analyticAt _).comp hfd
  have hschwarz : ∀ p q : Index, k5PD (finProdFinEquiv p) (k5PD (finProdFinEquiv q) u) y =
      k5PD (finProdFinEquiv q) (k5PD (finProdFinEquiv p) u) y := by
    intro p q
    have hsym := (huAn y hy).contDiffAt.isSymmSndFDerivAt_of_omega
    have h1 : k5PD (finProdFinEquiv p) (k5PD (finProdFinEquiv q) u) y =
        fderiv ℂ (fderiv ℂ u) y (Pi.single (finProdFinEquiv p) 1) (Pi.single (finProdFinEquiv q) 1) := by
      have hfd := ((ContinuousLinearMap.apply ℂ ℂ (Pi.single (finProdFinEquiv q) (1 : ℂ))).hasFDerivAt.comp y
        (huAn y hy).fderiv.differentiableAt.hasFDerivAt).fderiv
      change fderiv ℂ ((ContinuousLinearMap.apply ℂ ℂ (Pi.single (finProdFinEquiv q) (1 : ℂ))) ∘ fderiv ℂ u) y
        (Pi.single (finProdFinEquiv p) 1) = _
      rw [hfd]; rfl
    have h2 : k5PD (finProdFinEquiv q) (k5PD (finProdFinEquiv p) u) y =
        fderiv ℂ (fderiv ℂ u) y (Pi.single (finProdFinEquiv q) 1) (Pi.single (finProdFinEquiv p) 1) := by
      have hfd := ((ContinuousLinearMap.apply ℂ ℂ (Pi.single (finProdFinEquiv p) (1 : ℂ))).hasFDerivAt.comp y
        (huAn y hy).fderiv.differentiableAt.hasFDerivAt).fderiv
      change fderiv ℂ ((ContinuousLinearMap.apply ℂ ℂ (Pi.single (finProdFinEquiv p) (1 : ℂ))) ∘ fderiv ℂ u) y
        (Pi.single (finProdFinEquiv q) 1) = _
      rw [hfd]; rfl
    rw [h1, h2]; exact hsym.eq _ _
  have hpd_exp : ∀ (d0 m p r : Index),
      k5PD (finProdFinEquiv d0) (fun w => -(if m = r then k5PD (finProdFinEquiv p) u w else 0) -
          (if m = p then k5PD (finProdFinEquiv r) u w else 0) +
          (∑ n : Index, FixedTangent.metric m n * k5PD (finProdFinEquiv n) u w) * FixedTangent.metric p r) y =
        -(if m = r then k5PD (finProdFinEquiv d0) (k5PD (finProdFinEquiv p) u) y else 0) -
        (if m = p then k5PD (finProdFinEquiv d0) (k5PD (finProdFinEquiv r) u) y else 0) +
        (∑ n : Index, FixedTangent.metric m n * k5PD (finProdFinEquiv d0) (k5PD (finProdFinEquiv n) u) y) * FixedTangent.metric p r := by
    intro d0 m p r
    have hfd_ite : ∀ (P : Prop) [Decidable P] (f : (Fin 4 → ℂ) → ℂ), DifferentiableAt ℂ f y →
        HasFDerivAt (fun w => if P then f w else (0 : ℂ)) (if P then fderiv ℂ f y else 0) y := by
      intro P _ f hf; split_ifs; exact hf.hasFDerivAt; exact hasFDerivAt_const 0 y
    have hsum_fd : HasFDerivAt (fun w => ∑ n : Index, FixedTangent.metric m n * k5PD (finProdFinEquiv n) u w)
        (∑ n : Index, FixedTangent.metric m n • fderiv ℂ (k5PD (finProdFinEquiv n) u) y) y := by
      simpa using HasFDerivAt.fun_sum (u := Finset.univ) (fun n _ =>
        ((hu_pd_an n y hy).differentiableAt.hasFDerivAt.const_mul (FixedTangent.metric m n)))
    have htot := (((hfd_ite (m = r) (k5PD (finProdFinEquiv p) u) (hu_pd_an p y hy).differentiableAt).fun_neg.fun_sub
      (hfd_ite (m = p) (k5PD (finProdFinEquiv r) u) (hu_pd_an r y hy).differentiableAt)).fun_add
      (hsum_fd.mul_const (FixedTangent.metric p r)))
    change fderiv ℂ _ y (Pi.single (finProdFinEquiv d0) 1) = _
    rw [htot.fderiv]
    split_ifs <;> simp [k5PD] <;> ring
  have hterm_rw : ∀ a : Index,
      k5PD (finProdFinEquiv a) (fun w => -(if a = c then k5PD (finProdFinEquiv b) u w else 0) -
          (if a = b then k5PD (finProdFinEquiv c) u w else 0) +
          (∑ n : Index, FixedTangent.metric a n * k5PD (finProdFinEquiv n) u w) * FixedTangent.metric b c) y -
      k5PD (finProdFinEquiv b) (fun w => -(if a = c then k5PD (finProdFinEquiv a) u w else 0) -
          (if a = a then k5PD (finProdFinEquiv c) u w else 0) +
          (∑ n : Index, FixedTangent.metric a n * k5PD (finProdFinEquiv n) u w) * FixedTangent.metric a c) y =
      (-(if a = c then k5PD (finProdFinEquiv a) (k5PD (finProdFinEquiv b) u) y else 0) -
        (if a = b then k5PD (finProdFinEquiv a) (k5PD (finProdFinEquiv c) u) y else 0) +
        (∑ n : Index, FixedTangent.metric a n * k5PD (finProdFinEquiv a) (k5PD (finProdFinEquiv n) u) y) * FixedTangent.metric b c) -
      (-(if a = c then k5PD (finProdFinEquiv b) (k5PD (finProdFinEquiv a) u) y else 0) -
        k5PD (finProdFinEquiv b) (k5PD (finProdFinEquiv c) u) y +
        (∑ n : Index, FixedTangent.metric a n * k5PD (finProdFinEquiv b) (k5PD (finProdFinEquiv n) u) y) * FixedTangent.metric a c) :=
    fun a => by rw [hpd_exp a a b c, hpd_exp b a a c]; simp only [↓reduceIte]
  rw [Finset.sum_congr rfl fun a _ => (hinner a).trans ((hRC_L y hy a b c a).trans (hterm_rw a))]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card Index : ℂ) = 4 := by norm_num
  have htr_canc : (∑ a : Index, (∑ n : Index, FixedTangent.metric a n * k5PD (finProdFinEquiv b) (k5PD (finProdFinEquiv n) u) y) *
      FixedTangent.metric a c) = k5PD (finProdFinEquiv b) (k5PD (finProdFinEquiv c) u) y := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ n : Index, (∑ a : Index, FixedTangent.metric a n * k5PD (finProdFinEquiv b) (k5PD (finProdFinEquiv n) u) y *
        FixedTangent.metric a c) = (if n = c then (1 : ℂ) else 0) * k5PD (finProdFinEquiv b) (k5PD (finProdFinEquiv n) u) y := by
      intro n
      have h2 : (∑ a : Index, FixedTangent.metric a n * k5PD (finProdFinEquiv b) (k5PD (finProdFinEquiv n) u) y *
          FixedTangent.metric a c) = (∑ a : Index, FixedTangent.metric n a * FixedTangent.metric a c) *
          k5PD (finProdFinEquiv b) (k5PD (finProdFinEquiv n) u) y := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by rw [FixedTangent.metric_symmetric n a]; ring
      rw [h2]
      have hη := congrFun (congrFun FixedTangent.metric_mul_self n) c
      simp only [Matrix.mul_apply, Matrix.one_apply] at hη
      rw [hη]
    simp only [h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hcard, htr_canc, hschwarz c b, ← Finset.sum_mul, mul_comm _ (FixedTangent.metric b c)]
  ring

/-- Clause 3 of `T_5_9_stage_graph_metric_prefix_v1`: AuxMetric + Einstein Congruence → Corrected Density. -/
private theorem d3b_clause3_aux_einstein_to_density
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hSD : T_6_jet_coeff_spatial_deriv)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic)
    (M d : ℕ) :
    ∃ D : ℕ,
      ∀ (Λ : ℂ) (a₁ a₂ : OriginalInputRep) (C₁ C₂ : GenerationStage M) (R₁ R₂ : SourceStageReadout)
        (rε rPt : ℝ),
        0 < rε → 0 < rPt → rPt ≤ min R₁.pointRadius R₂.pointRadius →
        IsCorrectedSourceStage Λ a₁ C₁ R₁ → IsCorrectedSourceStage Λ a₂ C₂ R₂ →
        IsAnalyticSourceReadout C₁ R₁ → IsAnalyticSourceReadout C₂ R₂ →
        (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a b : Index,
          R₁.lift.rawMetric q.1 q.2 a b = R₁.lift.rawMetric q.1 q.2 b a ∧
          R₂.lift.rawMetric q.1 q.2 a b = R₂.lift.rawMetric q.1 q.2 b a) →
        (∀ x ∈ ball (0 : MPt) rPt,
          residue M (C₁.density x) = 1 ∧ residue M (C₂.density x) = 1) →
        (∀ v : MPt, generationJetDerivative M C₁.density 0 v = generationJetDerivative M C₂.density 0 v) →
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
        SpatialJetEqAtMarkV2 M d C₁.density C₂.density := by
  refine ⟨d + 2, ?_⟩
  intro Λ a₁ a₂ C₁ C₂ R₁ R₂ rε rPt hrε hrPt hrPt_le hCorr₁ hCorr₂ _ _ _ hDenRes hDenDeriv hAux
  let hSR₁ := hCorr₁.1
  let hSR₂ := hCorr₂.1
  -- Shrink `(rε', rPt')` so `density`, `auxMetric`, `rawMetric` are analytic, `density ≠ 0`, `det ≠ 0`
  have hDen0 : ∀ x ∈ ball (0 : MPt) rPt, R₁.lift.density 0 x = 1 ∧ R₂.lift.density 0 x = 1 := by
    intro x hx
    have h1 := congrArg (fun u => residue M u) (hSR₁.2.2.1.2.2.2.1 x (Metric.ball_subset_ball (le_trans hrPt_le (min_le_left _ _)) hx)).1
    have h2 := congrArg (fun u => residue M u) (hSR₂.2.2.1.2.2.2.1 x (Metric.ball_subset_ball (le_trans hrPt_le (min_le_right _ _)) hx)).1
    rw [(hDenRes x hx).1, d3b_residue_jetTrunc] at h1
    rw [(hDenRes x hx).2, d3b_residue_jetTrunc] at h2
    exact ⟨h1.symm, h2.symm⟩
  have hRaw0_pt : ∀ x ∈ ball (0 : MPt) rPt, R₁.lift.rawMetric 0 x = FixedTangent.metric ∧ R₂.lift.rawMetric 0 x = FixedTangent.metric := by
    intro x hx
    constructor
    · ext a b
      have h1 := congrArg (fun u => jetCoeff M u 0)
        ((hSR₁.2.2.1.2.2.2.1 x (Metric.ball_subset_ball (le_trans hrPt_le (min_le_left _ _)) hx)).2 a b)
      rw [hTrunc M _ 0, hTrunc M _ 0] at h1
      simp only [Nat.zero_le, ↓reduceIte, d3b_ampTaylorCoeff_zero, (hDen0 x hx).1, one_pow, one_mul,
        (hAux a b).2.2.1 x hx] at h1
      exact h1.symm
    · ext a b
      have h1 := congrArg (fun u => jetCoeff M u 0)
        ((hSR₂.2.2.1.2.2.2.1 x (Metric.ball_subset_ball (le_trans hrPt_le (min_le_right _ _)) hx)).2 a b)
      rw [hTrunc M _ 0, hTrunc M _ 0] at h1
      simp only [Nat.zero_le, ↓reduceIte, d3b_ampTaylorCoeff_zero, (hDen0 x hx).2, one_pow, one_mul,
        (hAux a b).2.2.1 x hx] at h1
      exact h1.symm
  have hbox_ex : ∃ rε' rPt' : ℝ, 0 < rε' ∧ 0 < rPt' ∧ rε' ≤ rε ∧ rPt' ≤ rPt ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₁.lift.density q.1 (d3bPointEquiv q.2)) (ball 0 rε' ×ˢ ball 0 rPt') ∧
      AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₂.lift.density q.1 (d3bPointEquiv q.2)) (ball 0 rε' ×ˢ ball 0 rPt') ∧
      (∀ a b : Index,
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₁.lift.rawMetric q.1 (d3bPointEquiv q.2) a b) (ball 0 rε' ×ˢ ball 0 rPt') ∧
        AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₂.lift.rawMetric q.1 (d3bPointEquiv q.2) a b) (ball 0 rε' ×ˢ ball 0 rPt')) ∧
      ∀ q ∈ ball (0 : ℂ) rε' ×ˢ ball (0 : Fin 4 → ℂ) rPt',
        R₁.lift.density q.1 (d3bPointEquiv q.2) ≠ 0 ∧ R₂.lift.density q.1 (d3bPointEquiv q.2) ≠ 0 ∧
        (R₁.lift.auxMetric q.1 (d3bPointEquiv q.2)).det ≠ 0 ∧ (R₂.lift.auxMetric q.1 (d3bPointEquiv q.2)).det ≠ 0 ∧
        (R₁.lift.rawMetric q.1 (d3bPointEquiv q.2)).det ≠ 0 ∧ (R₂.lift.rawMetric q.1 (d3bPointEquiv q.2)).det ≠ 0 := by
    have hmap : AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => (q.1, d3bPointEquiv q.2)) (0, 0) :=
      analyticAt_fst.prod (d3b_an_comp_of analyticAt_snd (d3bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0))
    have hD1 := d3b_an_comp_of hmap (by simpa using (hSR₁.2.2.2.1 0 (Metric.mem_ball_self hSR₁.1)).1)
    have hD2 := d3b_an_comp_of hmap (by simpa using (hSR₂.2.2.2.1 0 (Metric.mem_ball_self hSR₂.1)).1)
    have hR1 : ∀ a b, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₁.lift.rawMetric q.1 (d3bPointEquiv q.2) a b) (0, 0) :=
      fun a b => d3b_an_comp_of hmap ((hSR₁.2.2.2.1 0 (Metric.mem_ball_self hSR₁.1)).2 a b)
    have hR2 : ∀ a b, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₂.lift.rawMetric q.1 (d3bPointEquiv q.2) a b) (0, 0) :=
      fun a b => d3b_an_comp_of hmap ((hSR₂.2.2.2.1 0 (Metric.mem_ball_self hSR₂.1)).2 a b)
    have hη_det : FixedTangent.metric.det ≠ 0 :=
      isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)
    have hA1_0 : R₁.lift.auxMetric 0 0 = FixedTangent.metric := by
      ext a b; exact ((hAux a b).2.2.1 0 (Metric.mem_ball_self hrPt)).1
    have hA2_0 : R₂.lift.auxMetric 0 0 = FixedTangent.metric := by
      ext a b; exact ((hAux a b).2.2.1 0 (Metric.mem_ball_self hrPt)).2
    have hev : ∀ᶠ q : ℂ × (Fin 4 → ℂ) in 𝓝 ((0 : ℂ), (0 : Fin 4 → ℂ)),
        AnalyticAt ℂ (fun v : ℂ × (Fin 4 → ℂ) => R₁.lift.density v.1 (d3bPointEquiv v.2)) q ∧
        AnalyticAt ℂ (fun v : ℂ × (Fin 4 → ℂ) => R₂.lift.density v.1 (d3bPointEquiv v.2)) q ∧
        (∀ a b : Index, AnalyticAt ℂ (fun v : ℂ × (Fin 4 → ℂ) => R₁.lift.rawMetric v.1 (d3bPointEquiv v.2) a b) q ∧
          AnalyticAt ℂ (fun v : ℂ × (Fin 4 → ℂ) => R₂.lift.rawMetric v.1 (d3bPointEquiv v.2) a b) q) ∧
        R₁.lift.density q.1 (d3bPointEquiv q.2) ≠ 0 ∧ R₂.lift.density q.1 (d3bPointEquiv q.2) ≠ 0 ∧
        (R₁.lift.auxMetric q.1 (d3bPointEquiv q.2)).det ≠ 0 ∧ (R₂.lift.auxMetric q.1 (d3bPointEquiv q.2)).det ≠ 0 ∧
        (R₁.lift.rawMetric q.1 (d3bPointEquiv q.2)).det ≠ 0 ∧ (R₂.lift.rawMetric q.1 (d3bPointEquiv q.2)).det ≠ 0 := by
      have hm := Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
        (hR1 a b).eventually_analyticAt.and (hR2 a b).eventually_analyticAt
      have e1 := hD1.continuousAt.eventually_ne (by dsimp only; rw [map_zero, (hDen0 0 (Metric.mem_ball_self hrPt)).1]; exact one_ne_zero)
      have e2 := hD2.continuousAt.eventually_ne (by dsimp only; rw [map_zero, (hDen0 0 (Metric.mem_ball_self hrPt)).2]; exact one_ne_zero)
      have e3 := (d3b_an_matrix_det fun a b => (hAux a b).1 (0, 0) ⟨Metric.mem_ball_self hrε, Metric.mem_ball_self hrPt⟩).continuousAt.eventually_ne (by
        dsimp only; change (R₁.lift.auxMetric 0 (d3bPointEquiv 0)).det ≠ 0; rw [map_zero, hA1_0]; exact hη_det)
      have e4 := (d3b_an_matrix_det fun a b => (hAux a b).2.1 (0, 0) ⟨Metric.mem_ball_self hrε, Metric.mem_ball_self hrPt⟩).continuousAt.eventually_ne (by
        dsimp only; change (R₂.lift.auxMetric 0 (d3bPointEquiv 0)).det ≠ 0; rw [map_zero, hA2_0]; exact hη_det)
      have e5 := (d3b_an_matrix_det hR1).continuousAt.eventually_ne (by
        dsimp only; rw [map_zero, (hRaw0_pt 0 (Metric.mem_ball_self hrPt)).1]; exact hη_det)
      have e6 := (d3b_an_matrix_det hR2).continuousAt.eventually_ne (by
        dsimp only; rw [map_zero, (hRaw0_pt 0 (Metric.mem_ball_self hrPt)).2]; exact hη_det)
      filter_upwards [hD1.eventually_analyticAt, hD2.eventually_analyticAt, hm, e1, e2, e3, e4, e5, e6]
        with q h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    rw [Metric.eventually_nhds_iff_ball] at hev
    obtain ⟨η, hη, hηb⟩ := hev
    let r0 := min η (min rε rPt)
    have hr0 : 0 < r0 := lt_min hη (lt_min hrε hrPt)
    have hsub : ∀ q ∈ ball (0 : ℂ) r0 ×ˢ ball (0 : Fin 4 → ℂ) r0, q ∈ ball ((0 : ℂ), (0 : Fin 4 → ℂ)) η :=
      fun q hq => by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (min_le_left _ _),
          lt_of_lt_of_le (Metric.mem_ball.mp hq.2) (min_le_left _ _)⟩
    exact ⟨r0, r0, hr0, hr0, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _),
      fun q hq => (hηb q (hsub q hq)).1, fun q hq => (hηb q (hsub q hq)).2.1,
      fun a b => ⟨fun q hq => ((hηb q (hsub q hq)).2.2.1 a b).1, fun q hq => ((hηb q (hsub q hq)).2.2.1 a b).2⟩,
      fun q hq => (hηb q (hsub q hq)).2.2.2⟩
  obtain ⟨rε', rPt', hrε', hrPt', hrε'_le, hrPt'_le, hD1An, hD2An, hRAn, hBoxOk⟩ := hbox_ex
  let U4 : Set (Fin 4 → ℂ) := ball 0 rPt'
  have hU4 : IsOpen U4 := isOpen_ball
  -- Zero-loss induction on `L ≤ M`: `D3bJetEq Finset.univ U4 L (d + 2)` for `R₁.lift.density` and `R₂.lift.density`!
  have hInd : ∀ L ≤ M, D3bJetEq Finset.univ U4 L (d + 2)
      (fun q => R₁.lift.density q.1 (d3bPointEquiv q.2))
      (fun q => R₂.lift.density q.1 (d3bPointEquiv q.2)) := by
    intro L
    induction L with
    | zero =>
      intro _ l hl
      have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl; subst hl0
      refine (hId 4 Finset.univ U4 hU4).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero hU4 _) fun y hy => ?_
      have hyPt : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
        rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
        exact lt_of_lt_of_le (by simpa [U4, Metric.mem_ball] using hy) hrPt'_le
      dsimp only; rw [d3b_ampTaylorCoeff_zero, (hDen0 _ hyPt).1, (hDen0 _ hyPt).2, sub_self]
    | succ L ih =>
      intro hLM
      have ih' := ih (by omega)
      -- Let `u y := ampTaylorCoeff (fun ε => σ₁ ε (e4 y) - σ₂ ε (e4 y)) (L + 1)`
      let u : (Fin 4 → ℂ) → ℂ := fun y =>
        ampTaylorCoeff (fun ε => R₁.lift.density ε (d3bPointEquiv y) - R₂.lift.density ε (d3bPointEquiv y)) (L + 1)
      have huAn : AnalyticOnNhd ℂ u U4 := d3b_anOn_ampTaylorCoeff hU4 hrε' (d3b_anOn_sub hD1An hD2An) (L + 1)
      -- Define `σt₁(ε, x) := σ₁(ε, x) - ε^(L+1) * u(e4⁻¹ x)`, `ĝ₁ := σ₁⁻² A₁`, `g̃₁ := σt₁⁻² A₁`, `g̃₂ := σ₂⁻² A₂`!
      -- Shrink `r1 ≤ rε'` so `σt₁ ≠ 0` on `ball 0 r1 ×ˢ ball 0 (rPt' / 2)`!
      let rPt1 : ℝ := rPt' / 2
      have hrPt1 : 0 < rPt1 := half_pos hrPt'
      let U1 : Set (Fin 4 → ℂ) := ball 0 rPt1
      have hU1 : IsOpen U1 := isOpen_ball
      have hU1_sub : U1 ⊆ U4 := Metric.ball_subset_ball (le_of_lt (half_lt_self hrPt'))
      have hu_bd : ∃ r1 > (0 : ℝ), r1 ≤ rε' ∧ ∀ q ∈ ball (0 : ℂ) r1 ×ˢ U1,
          R₁.lift.density q.1 (d3bPointEquiv q.2) - q.1 ^ (L + 1) * u q.2 ≠ 0 := by
        have hcb_comp : IsCompact (closedBall (0 : Fin 4 → ℂ) rPt1) := isCompact_closedBall _ _
        have hcont : ContinuousOn (fun q : ℂ × (Fin 4 → ℂ) => R₁.lift.density q.1 (d3bPointEquiv q.2) - q.1 ^ (L + 1) * u q.2)
            (ball 0 rε' ×ˢ U4) :=
          (d3b_anOn_sub hD1An (fun q hq => d3b_an_mul (d3b_an_comp_of analyticAt_fst (d3b_an_pow_id (L + 1) q.1))
            (d3b_an_comp_of analyticAt_snd (huAn q.2 hq.2)))).continuousOn
        have hloc : ∀ y ∈ closedBall (0 : Fin 4 → ℂ) rPt1, ∃ ry > (0 : ℝ), ry ≤ rε' ∧ ∃ δy > (0 : ℝ),
            ∀ q : ℂ × (Fin 4 → ℂ), q.1 ∈ ball 0 ry → q.2 ∈ ball y δy →
              R₁.lift.density q.1 (d3bPointEquiv q.2) - q.1 ^ (L + 1) * u q.2 ≠ 0 := by
          intro y hy
          have hyU4 : y ∈ U4 := closedBall_subset_ball (half_lt_self hrPt') hy
          have h0ne : R₁.lift.density 0 (d3bPointEquiv y) - (0 : ℂ) ^ (L + 1) * u y ≠ 0 := by
            rw [zero_pow (Nat.succ_ne_zero L), zero_mul, sub_zero]
            exact (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hyU4⟩).1
          have hca : ContinuousAt (fun q : ℂ × (Fin 4 → ℂ) => R₁.lift.density q.1 (d3bPointEquiv q.2) - q.1 ^ (L + 1) * u q.2) ((0 : ℂ), y) :=
            hcont.continuousAt ((isOpen_ball.prod hU4).mem_nhds ⟨Metric.mem_ball_self hrε', hyU4⟩)
          have hev := hca.eventually_ne h0ne
          rw [Metric.eventually_nhds_iff_ball] at hev
          obtain ⟨η, hη, hb⟩ := hev
          refine ⟨min η rε', lt_min hη hrε', min_le_right _ _, η, hη, fun q hq1 hq2 => hb q ?_⟩
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hq1) (min_le_left _ _), Metric.mem_ball.mp hq2⟩
        classical
        choose ry hry hry_le δy hδy hok using hloc
        obtain ⟨t, -, ht⟩ := hcb_comp.elim_nhds_subcover (fun y => if hy : y ∈ closedBall (0 : Fin 4 → ℂ) rPt1 then ball y (δy y hy) else ∅)
          fun y hy => by simp only [hy, ↓reduceDIte]; exact Metric.ball_mem_nhds y (hδy y hy)
        have htE : t.Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; subst he
          have := ht (Metric.mem_closedBall_self (le_of_lt hrPt1)); simp at this
        let r1 := t.inf' htE (fun y => if hy : y ∈ closedBall (0 : Fin 4 → ℂ) rPt1 then ry y hy else rε')
        have hr1 : 0 < r1 := (Finset.lt_inf'_iff _).mpr fun y _ => by
          by_cases hy : y ∈ closedBall (0 : Fin 4 → ℂ) rPt1
          · simp only [hy, ↓reduceDIte]; exact hry y hy
          · simp only [hy, ↓reduceDIte]; exact hrε'
        have hr1_le : r1 ≤ rε' := by
          obtain ⟨y0, hy0⟩ := htE
          have h1 := Finset.inf'_le (f := fun y => if hy : y ∈ closedBall (0 : Fin 4 → ℂ) rPt1 then ry y hy else rε') hy0
          by_cases hy : y0 ∈ closedBall (0 : Fin 4 → ℂ) rPt1
          · simp only [hy, ↓reduceDIte] at h1; exact le_trans h1 (hry_le y0 hy)
          · simp only [hy, ↓reduceDIte] at h1; exact h1
        refine ⟨r1, hr1, hr1_le, fun q hq => ?_⟩
        obtain ⟨y0, hy0t, hmem⟩ := Set.mem_iUnion₂.mp (ht (ball_subset_closedBall hq.2))
        by_cases hy0 : y0 ∈ closedBall (0 : Fin 4 → ℂ) rPt1
        · simp only [hy0, ↓reduceDIte] at hmem
          have hle : r1 ≤ ry y0 hy0 := by
            have := Finset.inf'_le (f := fun y => if hy : y ∈ closedBall (0 : Fin 4 → ℂ) rPt1 then ry y hy else rε') hy0t
            simpa only [hy0, ↓reduceDIte] using this
          exact hok y0 hy0 q (Metric.ball_subset_ball hle hq.1) hmem
        · simp only [hy0, ↓reduceDIte] at hmem; exact False.elim hmem
      obtain ⟨r1, hr1, hr1_le, hσt_ne⟩ := hu_bd
      let σt₁ : ℂ → Point → ℂ := fun ε x => R₁.lift.density ε x - ε ^ (L + 1) * u (d3bPointEquiv.symm x)
      let ghat₁ : ℂ → MetricField := fun ε x => ((R₁.lift.density ε x ^ 2)⁻¹ : ℂ) • R₁.lift.auxMetric ε x
      let gtilde₁ : ℂ → MetricField := fun ε x => ((σt₁ ε x ^ 2)⁻¹ : ℂ) • R₁.lift.auxMetric ε x
      let gtilde₂ : ℂ → MetricField := fun ε x => ((R₂.lift.density ε x ^ 2)⁻¹ : ℂ) • R₂.lift.auxMetric ε x
      have hdet_smul : ∀ (c : ℂ) (A : Matrix Index Index ℂ), c ≠ 0 → A.det ≠ 0 → (c • A).det ≠ 0 := by
        intro c A hc hA; rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hc) hA
      have hghat1_an : ∀ a b, AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => ghat₁ q.1 (d3bPointEquiv q.2) a b) (ball 0 r1 ×ˢ U1) := by
        intro a b q hq
        have hsq : AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₁.lift.density q.1 (d3bPointEquiv q.2) ^ 2) q := by
          simpa only [sq] using d3b_an_mul (hD1An q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩)
            (hD1An q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩)
        exact d3b_an_mul (d3b_an_inv hsq (pow_ne_zero 2 (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).1))
          ((hAux a b).1 q ⟨Metric.ball_subset_ball (le_trans hr1_le hrε'_le) hq.1, Metric.ball_subset_ball hrPt'_le (hU1_sub hq.2)⟩)
      have hσt_an : AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => σt₁ q.1 (d3bPointEquiv q.2)) (ball 0 r1 ×ˢ U1) :=
        fun q hq => by
          simpa [σt₁] using d3b_an_sub (hD1An q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩)
            (d3b_an_mul (d3b_an_comp_of analyticAt_fst (d3b_an_pow_id (L + 1) q.1))
              (d3b_an_comp_of analyticAt_snd (huAn q.2 (hU1_sub hq.2))))
      have hgt1_an : ∀ a b, AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => gtilde₁ q.1 (d3bPointEquiv q.2) a b) (ball 0 r1 ×ˢ U1) := by
        intro a b q hq
        have hsq : AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => σt₁ q.1 (d3bPointEquiv q.2) ^ 2) q := by
          simpa only [sq] using d3b_an_mul (hσt_an q hq) (hσt_an q hq)
        exact d3b_an_mul (d3b_an_inv hsq (pow_ne_zero 2 (by simpa [σt₁] using hσt_ne q hq)))
          ((hAux a b).1 q ⟨Metric.ball_subset_ball (le_trans hr1_le hrε'_le) hq.1, Metric.ball_subset_ball hrPt'_le (hU1_sub hq.2)⟩)
      have hgt2_an : ∀ a b, AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => gtilde₂ q.1 (d3bPointEquiv q.2) a b) (ball 0 r1 ×ˢ U1) := by
        intro a b q hq
        have hsq : AnalyticAt ℂ (fun q : ℂ × (Fin 4 → ℂ) => R₂.lift.density q.1 (d3bPointEquiv q.2) ^ 2) q := by
          simpa only [sq] using d3b_an_mul (hD2An q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩)
            (hD2An q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩)
        exact d3b_an_mul (d3b_an_inv hsq (pow_ne_zero 2 (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).2.1))
          ((hAux a b).2.1 q ⟨Metric.ball_subset_ball (le_trans hr1_le hrε'_le) hq.1, Metric.ball_subset_ball hrPt'_le (hU1_sub hq.2)⟩)
      -- 1. `σt₁` and `σ₂` have `D3bJetEq Finset.univ U1 (L + 1) (d + 2)`!
      have hσt_jet : D3bJetEq Finset.univ U1 (L + 1) (d + 2)
          (fun q => σt₁ q.1 (d3bPointEquiv q.2)) (fun q => R₂.lift.density q.1 (d3bPointEquiv q.2)) := by
        intro l hl
        by_cases hlt : l ≤ L
        · have hr := (hId 4 Finset.univ U4 hU4).2.2.2.2.2.2.2.2.2.2.1 _ _ U1 hU1 hU1_sub (ih' l hlt)
          refine (hId 4 Finset.univ U1 hU1).2.2.2.2.2.2.2.2.2.1 _ _ _ hr fun y hy => ?_
          have hrew : (fun ε => σt₁ ε (d3bPointEquiv y) - R₂.lift.density ε (d3bPointEquiv y)) =
              (fun ε => (R₁.lift.density ε (d3bPointEquiv y) - R₂.lift.density ε (d3bPointEquiv y)) - ε ^ (L + 1) * u y) := by
            funext ε; simp [σt₁]; ring
          rw [hrew, d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
            (d3b_an_sub (d3b_an_slice_fst (hD1An (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩))
              (d3b_an_slice_fst (hD2An (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩)))
            (d3b_an_mul (d3b_an_pow_id (L + 1) 0) analyticAt_const) l,
            d3b_ampTaylorCoeff_pow_mul hTrunc hRing hBasic (L + 1) analyticAt_const l]
          have hnot : ¬(L + 1 ≤ l) := by omega
          simp [hnot]
        · have heq : l = L + 1 := by omega
          subst heq
          refine (hId 4 Finset.univ U1 hU1).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero hU1 _) fun y hy => ?_
          have hrew : (fun ε => σt₁ ε (d3bPointEquiv y) - R₂.lift.density ε (d3bPointEquiv y)) =
              (fun ε => (R₁.lift.density ε (d3bPointEquiv y) - R₂.lift.density ε (d3bPointEquiv y)) - ε ^ (L + 1) * u y) := by
            funext ε; simp [σt₁]; ring
          rw [hrew, d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
            (d3b_an_sub (d3b_an_slice_fst (hD1An (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩))
              (d3b_an_slice_fst (hD2An (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩)))
            (d3b_an_mul (d3b_an_pow_id (L + 1) 0) analyticAt_const) (L + 1),
            d3b_ampTaylorCoeff_pow_mul hTrunc hRing hBasic (L + 1) analyticAt_const (L + 1)]
          simp [u, ampTaylorCoeff]
      -- 2. Hence `gtilde₁` and `gtilde₂` have `D3bJetEq Finset.univ U1 (L + 1) (d + 2)`, so
      -- `generationRicci gtilde₁ - generationRicci gtilde₂` has `ε^(L+1)`-coeff in `k5LocIdeal Finset.univ U1 (d + 1)`!
      have hgt_jet : ∀ a b : Index, D3bJetEq Finset.univ U1 (L + 1) (d + 2)
          (fun q => gtilde₁ q.1 (d3bPointEquiv q.2) a b) (fun q => gtilde₂ q.1 (d3bPointEquiv q.2) a b) := by
        have hsq := ((hEng.1 4 Finset.univ U1 r1 (L + 1) (d + 2) hU1 hr1).1 _ _ _ _
          hσt_an (hD2An.mono (prod_mono (Metric.ball_subset_ball hr1_le) hU1_sub))
          hσt_an (hD2An.mono (prod_mono (Metric.ball_subset_ball hr1_le) hU1_sub)) hσt_jet hσt_jet).2.2
        have hsq_inv := (hEng.1 4 Finset.univ U1 r1 (L + 1) (d + 2) hU1 hr1).2.1 _ _
          (fun q hq => d3b_an_mul (hσt_an q hq) (hσt_an q hq))
          (fun q hq => d3b_an_mul (hD2An q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩)
            (hD2An q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩))
          (fun y hy => by
            have hyPt : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
              rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
              exact lt_of_lt_of_le (by simpa [U4, Metric.mem_ball] using hU1_sub hy) hrPt'_le
            simp [σt₁, zero_pow (Nat.succ_ne_zero L), (hDen0 _ hyPt).1, (hDen0 _ hyPt).2])
          hsq
        intro a b
        have hA_U1 : D3bJetEq Finset.univ U1 (L + 1) (d + 2)
            (fun q => R₁.lift.auxMetric q.1 (d3bPointEquiv q.2) a b)
            (fun q => R₂.lift.auxMetric q.1 (d3bPointEquiv q.2) a b) := fun l hl =>
          (hId 4 Finset.univ (ball 0 rPt) isOpen_ball).2.2.2.2.2.2.2.2.2.2.1 _ _ U1 hU1
            (Subset.trans hU1_sub (Metric.ball_subset_ball hrPt'_le)) ((hAux a b).2.2.2 l (by omega))
        have hmul := ((hEng.1 4 Finset.univ U1 r1 (L + 1) (d + 2) hU1 hr1).1 _ _ _ _
          (fun q hq => d3b_an_inv (d3b_an_mul (hσt_an q hq) (hσt_an q hq)) (mul_ne_zero (by simpa [σt₁] using hσt_ne q hq) (by simpa [σt₁] using hσt_ne q hq)))
          (fun q hq => d3b_an_inv (d3b_an_mul (hD2An q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩) (hD2An q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩))
            (mul_ne_zero (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).2.1 (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).2.1))
          ((hAux a b).1.mono (prod_mono (Metric.ball_subset_ball (le_trans hr1_le hrε'_le)) (Subset.trans hU1_sub (Metric.ball_subset_ball hrPt'_le))))
          ((hAux a b).2.1.mono (prod_mono (Metric.ball_subset_ball (le_trans hr1_le hrε'_le)) (Subset.trans hU1_sub (Metric.ball_subset_ball hrPt'_le))))
          hsq_inv hA_U1).2.2
        intro l hl
        refine (hId 4 Finset.univ U1 hU1).2.2.2.2.2.2.2.2.2.1 _ _ _ (hmul l hl) fun y _ => ?_
        congr 1; funext ε; simp only [gtilde₁, gtilde₂, sq, Matrix.smul_apply, smul_eq_mul]; rfl
      have hgt0 : ∀ y ∈ U1, gtilde₁ 0 (d3bPointEquiv y) = FixedTangent.metric ∧ gtilde₂ 0 (d3bPointEquiv y) = FixedTangent.metric := by
        intro y hy
        have hyPt : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
          rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
          exact lt_of_lt_of_le (by simpa [U4, Metric.mem_ball] using hU1_sub hy) hrPt'_le
        exact ⟨by ext a b; simp [gtilde₁, σt₁, zero_pow (Nat.succ_ne_zero L), (hDen0 _ hyPt).1, ((hAux a b).2.2.1 _ hyPt).1],
          by ext a b; simp [gtilde₂, (hDen0 _ hyPt).2, ((hAux a b).2.2.1 _ hyPt).2]⟩
      have hRic_gt := (d3b_curvature_riemannJet_prefix hCalc hEng hId hr1 hrPt1 (by omega) gtilde₁ gtilde₂
        hgt1_an hgt2_an
        (fun q hq => hdet_smul _ _ (inv_ne_zero (pow_ne_zero 2 (by simpa [σt₁] using hσt_ne q hq))) (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).2.2.1)
        (fun q hq => hdet_smul _ _ (inv_ne_zero (pow_ne_zero 2 (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).2.1)) (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).2.2.2.1)
        (fun y hy => (hgt0 y hy).1.trans (hgt0 y hy).2.symm) hgt_jet).1
      -- 3. Also `ghat₁` and `R₁.lift.rawMetric` (resp. `gtilde₂` and `R₂.lift.rawMetric`) match identically modulo `ε^(M+1)`,
      -- so `generationRicci ghat₁` and `generationRicci gtilde₂` satisfy the Einstein congruence `= ε Λ g` modulo `ε^(M+1)`!
      have hEin_eq : ∀ b c : Index,
          (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => generationRicci (ghat₁ ε) (d3bPointEquiv y) b c -
            generationRicci (gtilde₂ ε) (d3bPointEquiv y) b c) (L + 1)) ∈ k5LocIdeal Finset.univ U1 (d + 1) := by
        -- Compare `ghat₁` with `R₁.lift.rawMetric`, and `gtilde₂` with `R₂.lift.rawMetric` using `d3b_curvature_riemannJet_prefix` at order `D = 2`!
        have hhat_raw : ∀ (is1 : Bool) (a b : Index), D3bJetEq Finset.univ U1 M 2
            (fun q => (if is1 then ghat₁ else gtilde₂) q.1 (d3bPointEquiv q.2) a b)
            (fun q => (if is1 then R₁.lift.rawMetric else R₂.lift.rawMetric) q.1 (d3bPointEquiv q.2) a b) := by
          intro is1 a b l hl
          refine (hId 4 Finset.univ U1 hU1).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero hU1 3) fun y hy => ?_
          have hyPt : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
            rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
            exact lt_of_lt_of_le (by simpa [U4, Metric.mem_ball] using hU1_sub hy) hrPt'_le
          have hd_an : AnalyticAt ℂ (fun ε => (if is1 then R₁.lift.density else R₂.lift.density) ε (d3bPointEquiv y)) 0 := by
            cases is1; exact d3b_an_slice_fst (hD2An (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩)
            exact d3b_an_slice_fst (hD1An (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩)
          have hd_ne : (if is1 then R₁.lift.density else R₂.lift.density) 0 (d3bPointEquiv y) ≠ 0 := by
            cases is1; exact (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩).2.1
            exact (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩).1
          have ha_an : AnalyticAt ℂ (fun ε => (if is1 then R₁.lift.auxMetric else R₂.lift.auxMetric) ε (d3bPointEquiv y) a b) 0 := by
            cases is1; exact d3b_an_slice_fst ((hAux a b).2.1 (0, y) ⟨Metric.mem_ball_self hrε, Metric.ball_subset_ball hrPt'_le (hU1_sub hy)⟩)
            exact d3b_an_slice_fst ((hAux a b).1 (0, y) ⟨Metric.mem_ball_self hrε, Metric.ball_subset_ball hrPt'_le (hU1_sub hy)⟩)
          have hr_an : AnalyticAt ℂ (fun ε => (if is1 then R₁.lift.rawMetric else R₂.lift.rawMetric) ε (d3bPointEquiv y) a b) 0 := by
            cases is1; exact d3b_an_slice_fst ((hRAn a b).2 (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩)
            exact d3b_an_slice_fst ((hRAn a b).1 (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩)
          have hjt : jetTrunc M (fun ε => (if is1 then R₁.lift.auxMetric else R₂.lift.auxMetric) ε (d3bPointEquiv y) a b) =
              jetTrunc M (fun ε => (if is1 then R₁.lift.density else R₂.lift.density) ε (d3bPointEquiv y) ^ 2 *
                (if is1 then R₁.lift.rawMetric else R₂.lift.rawMetric) ε (d3bPointEquiv y) a b) := by
            cases is1
            · exact (hSR₂.2.2.1.2.2.2.1 _ (Metric.ball_subset_ball (le_trans hrPt_le (min_le_right _ _)) hyPt)).2 a b
            · exact (hSR₁.2.2.1.2.2.2.1 _ (Metric.ball_subset_ball (le_trans hrPt_le (min_le_left _ _)) hyPt)).2 a b
          have hsq : AnalyticAt ℂ (fun ε => (if is1 then R₁.lift.density else R₂.lift.density) ε (d3bPointEquiv y) ^ 2) 0 := by
            simpa only [sq] using d3b_an_mul hd_an hd_an
          have hinv_an := d3b_an_inv hsq (pow_ne_zero 2 hd_ne)
          have h1 := (hRing M _ _ hinv_an ha_an).2.1
          rw [hjt, ← (hRing M _ _ hinv_an (d3b_an_mul hsq hr_an)).2.1] at h1
          have hcancel : (fun ε => ((if is1 then R₁.lift.density else R₂.lift.density) ε (d3bPointEquiv y) ^ 2)⁻¹ *
              ((if is1 then R₁.lift.density else R₂.lift.density) ε (d3bPointEquiv y) ^ 2 *
                (if is1 then R₁.lift.rawMetric else R₂.lift.rawMetric) ε (d3bPointEquiv y) a b)) =ᶠ[𝓝 (0 : ℂ)]
              (fun ε => (if is1 then R₁.lift.rawMetric else R₂.lift.rawMetric) ε (d3bPointEquiv y) a b) :=
            Filter.Eventually.mono (hd_an.continuousAt.eventually_ne hd_ne) fun ε hε => by field_simp [hε]
          have h2 := congrArg (fun v => jetCoeff M v l) h1
          rw [hTrunc M _ l, hTrunc M _ l] at h2; simp only [hl, ↓reduceIte] at h2
          have h3 := h2.trans (d3b_ampTaylorCoeff_congr_eq hcancel l)
          have hsub := d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic (d3b_an_mul hinv_an ha_an) hr_an l
          have hfeq : (fun ε => (if is1 then ghat₁ else gtilde₂) ε (d3bPointEquiv y) a b -
              (if is1 then R₁.lift.rawMetric else R₂.lift.rawMetric) ε (d3bPointEquiv y) a b) =
              (fun ε => ((if is1 then R₁.lift.density else R₂.lift.density) ε (d3bPointEquiv y) ^ 2)⁻¹ *
                (if is1 then R₁.lift.auxMetric else R₂.lift.auxMetric) ε (d3bPointEquiv y) a b -
                (if is1 then R₁.lift.rawMetric else R₂.lift.rawMetric) ε (d3bPointEquiv y) a b) := by
            funext ε; cases is1 <;> simp [ghat₁, gtilde₂]
          rw [hfeq, hsub, h3, sub_self]
        have hRic_hat1 := (d3b_curvature_riemannJet_prefix hCalc hEng hId hr1 hrPt1 le_rfl ghat₁ R₁.lift.rawMetric
          hghat1_an (fun a b => (hRAn a b).1.mono (prod_mono (Metric.ball_subset_ball hr1_le) hU1_sub))
          (fun q hq => hdet_smul _ _ (inv_ne_zero (pow_ne_zero 2 (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).1))
            (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).2.2.1)
          (fun q hq => (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).2.2.2.2.1)
          (fun y hy => by
            have hyPt : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
              rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
              exact lt_of_lt_of_le (by simpa [U4, Metric.mem_ball] using hU1_sub hy) hrPt'_le
            rw [(hRaw0_pt _ hyPt).1]; ext a b; simp [ghat₁, (hDen0 _ hyPt).1, ((hAux a b).2.2.1 _ hyPt).1])
          (fun a b => by simpa using hhat_raw true a b)).1
        have hRic_t2 := (d3b_curvature_riemannJet_prefix hCalc hEng hId hr1 hrPt1 le_rfl gtilde₂ R₂.lift.rawMetric
          hgt2_an (fun a b => (hRAn a b).2.mono (prod_mono (Metric.ball_subset_ball hr1_le) hU1_sub))
          (fun q hq => hdet_smul _ _ (inv_ne_zero (pow_ne_zero 2 (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).2.1))
            (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).2.2.2.1)
          (fun q hq => (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).2.2.2.2.2)
          (fun y hy => by
            have hyPt : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
              rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
              exact lt_of_lt_of_le (by simpa [U4, Metric.mem_ball] using hU1_sub hy) hrPt'_le
            rw [(hRaw0_pt _ hyPt).2, (hgt0 y hy).2])
          (fun a b => by simpa using hhat_raw false a b)).1
        -- On `U1`, `Ric(ghat₁) - Ric(gtilde₂)` at `ε^(L+1)` = `Λ * [ε^L](gtilde₁ - gtilde₂)`!
        intro b c
        have hprev := d3b_ideal_const_mul hId hU1 (d + 1) Λ
          (hCalc.2.2.2.2.1 4 Finset.univ U1 hU1 _ (by omega) (hgt_jet b c L (Nat.le_succ L)))
        refine (hId 4 Finset.univ U1 hU1).2.2.2.2.2.2.2.2.2.1 _ _ _ hprev fun y hy => ?_
        have hyPt : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
          rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
          exact lt_of_lt_of_le (by simpa [U4, Metric.mem_ball] using hU1_sub hy) hrPt'_le
        have hric_an1 := d3b_an_slice_fst ((hRic_hat1 b c).1 (0, y) ⟨Metric.mem_ball_self hr1, hy⟩)
        have hric_an2 := d3b_an_slice_fst ((hRic_t2 b c).1 (0, y) ⟨Metric.mem_ball_self hr1, hy⟩)
        have hric_r1 := d3b_an_slice_fst ((hRic_hat1 b c).2.1 (0, y) ⟨Metric.mem_ball_self hr1, hy⟩)
        have hric_r2 := d3b_an_slice_fst ((hRic_t2 b c).2.1 (0, y) ⟨Metric.mem_ball_self hr1, hy⟩)
        -- `Ric(ghat₁) = Ric(raw₁)` and `Ric(gtilde₂) = Ric(raw₂)` at order `L + 1` (even pointwise on `U1` since `hhat_raw` holds identically on `U1`!)
        have hsame1 : ampTaylorCoeff (fun ε => generationRicci (ghat₁ ε) (d3bPointEquiv y) b c) (L + 1) =
            ampTaylorCoeff (fun ε => generationRicci (R₁.lift.rawMetric ε) (d3bPointEquiv y) b c) (L + 1) := by
          -- Apply `d3b_curvature_riemannJet_prefix` at `U1`? Wait: `hRic_hat1` gives `k5LocIdeal Finset.univ U1 1` (vanishes only at `y = 0`).
          -- Use `hhat_raw` shifted to `y` (or even simpler: on ANY ball `ball y ρ ⊆ U1`, `ghat₁` and `raw₁` have identical `ampTaylorCoeff` for all `l ≤ M`, hence `Ric(ghat₁) - Ric(raw₁)` has `ampTaylorCoeff (L+1) = 0` at `y`!).
          -- Better: prove `hRic_pointwise` via `d3b_curvature_riemannJet_prefix` on `ball 0 ρ` centered at `y` (`fun q => g q.1 (d3bPointEquiv (q.2 + y))`)!
          obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp hU1 y hy
          have hsh : ∀ (g : ℂ → MetricField), AnalyticOnNhd ℂ (fun q : ℂ × (Fin 4 → ℂ) => g q.1 (d3bPointEquiv q.2) b c) (ball 0 r1 ×ˢ U1) →
              True := fun _ _ => trivial
          have hshift_eq : ∀ (gA gB : ℂ → MetricField),
              (∀ p q, AnalyticOnNhd ℂ (fun v : ℂ × (Fin 4 → ℂ) => gA v.1 (d3bPointEquiv v.2) p q) (ball 0 r1 ×ˢ U1)) →
              (∀ p q, AnalyticOnNhd ℂ (fun v : ℂ × (Fin 4 → ℂ) => gB v.1 (d3bPointEquiv v.2) p q) (ball 0 r1 ×ˢ U1)) →
              (∀ v ∈ ball (0 : ℂ) r1 ×ˢ U1, (gA v.1 (d3bPointEquiv v.2)).det ≠ 0 ∧ (gB v.1 (d3bPointEquiv v.2)).det ≠ 0) →
              (∀ w ∈ U1, ∀ p q, ∀ l ≤ M, ampTaylorCoeff (fun ε => gA ε (d3bPointEquiv w) p q - gB ε (d3bPointEquiv w) p q) l = 0) →
              ampTaylorCoeff (fun ε => generationRicci (gA ε) (d3bPointEquiv y) b c - generationRicci (gB ε) (d3bPointEquiv y) b c) (L + 1) = 0 := by
            intro gA gB hA hB hdet h0
            let gA' : ℂ → MetricField := fun ε x => gA ε (x + d3bPointEquiv y)
            let gB' : ℂ → MetricField := fun ε x => gB ε (x + d3bPointEquiv y)
            have hshift_an : ∀ (g : ℂ → MetricField),
                (∀ p q, AnalyticOnNhd ℂ (fun v : ℂ × (Fin 4 → ℂ) => g v.1 (d3bPointEquiv v.2) p q) (ball 0 r1 ×ˢ U1)) →
                ∀ p q, AnalyticOnNhd ℂ (fun v : ℂ × (Fin 4 → ℂ) => g v.1 (d3bPointEquiv v.2 + d3bPointEquiv y) p q) (ball 0 r1 ×ˢ ball 0 ρ) := by
              intro g hg p q v hv
              have hvU1 : v.2 + y ∈ U1 := hρsub (by simpa [Metric.mem_ball, dist_eq_norm] using hv.2)
              have h1 := d3b_an_comp_of (analyticAt_fst.prod (d3b_an_add analyticAt_snd analyticAt_const)) (hg p q (v.1, v.2 + y) ⟨hv.1, hvU1⟩)
              exact h1.congr (Eventually.of_forall fun w => by simp [map_add])
            have hR_sh := (d3b_curvature_riemannJet_prefix hCalc hEng hId hr1 hρ le_rfl gA' gB'
              (hshift_an gA hA) (hshift_an gB hB)
              (fun v hv => by
                have hvU1 : v.2 + y ∈ U1 := hρsub (by simpa [Metric.mem_ball, dist_eq_norm] using hv.2)
                simpa [gA', ← map_add] using (hdet (v.1, v.2 + y) ⟨hv.1, hvU1⟩).1)
              (fun v hv => by
                have hvU1 : v.2 + y ∈ U1 := hρsub (by simpa [Metric.mem_ball, dist_eq_norm] using hv.2)
                simpa [gB', ← map_add] using (hdet (v.1, v.2 + y) ⟨hv.1, hvU1⟩).2)
              (fun w hw => by
                have hwU1 : w + y ∈ U1 := hρsub (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
                ext p q; have := h0 (w + y) hwU1 p q 0 (Nat.zero_le M)
                rw [d3b_ampTaylorCoeff_zero] at this
                simpa [gA', gB', ← map_add] using sub_eq_zero.mp this)
              (fun p q l hl => (hId 4 Finset.univ (ball 0 ρ) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero isOpen_ball 3) fun w hw => by
                have hwU1 : w + y ∈ U1 := hρsub (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
                simpa [gA', gB', ← map_add] using (h0 (w + y) hwU1 p q l hl).symm)).1 b c
            have hval0 := (hId 4 Finset.univ (ball 0 ρ) isOpen_ball).2.2.2.2.2.1 0 _ (hR_sh.2.2 (L + 1) hLM) 0
              (Metric.mem_ball_self hρ) (fun _ _ => rfl)
            -- `generationRicci (g' ε) 0 = generationRicci (g ε) (d3bPointEquiv y)` (translation invariance of `coordPartial`!)
            have htr_ric : ∀ (g : MetricField), generationRicci (fun x => g (x + d3bPointEquiv y)) 0 b c =
                generationRicci g (d3bPointEquiv y) b c := by
              intro g
              have hcp_tr : ∀ (f : Point → ℂ) (x : Point) (i : Index),
                  coordPartial i (fun z => f (z + d3bPointEquiv y)) x = coordPartial i f (x + d3bPointEquiv y) := by
                intro f x i; unfold coordPartial
                congr 1; funext t; exact congrArg f (by ext j; simp [shift]; ring)
              have hmf_tr : ∀ x, metricFirst (fun z => g (z + d3bPointEquiv y)) x = metricFirst g (x + d3bPointEquiv y) := by
                intro x; funext i p q; exact hcp_tr (fun z => g z p q) x i
              have hconn_tr : ∀ x, connection (fun z => g (z + d3bPointEquiv y))
                  (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => g (z + d3bPointEquiv y))) x =
                  connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (x + d3bPointEquiv y) := by
                intro x; funext p q m; simp only [connection, hmf_tr, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse]
              have hrc_tr : ∀ a d0, raisedCurvature (fun z => g (z + d3bPointEquiv y))
                  (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => g (z + d3bPointEquiv y))) 0 a b c d0 =
                  raisedCurvature g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (d3bPointEquiv y) a b c d0 := by
                intro a d0; unfold raisedCurvature
                simp only [hconn_tr, zero_add]
                rw [hcp_tr (fun z => connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) z b c d0) 0 a,
                  hcp_tr (fun z => connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) z a c d0) 0 b,
                  zero_add]
              simp only [generationRicci, WaveMetricGeometry.ricci, curvature,
                ActualMetricCovariantSlotCommutator.ordinaryMetricInverse, zero_add, hrc_tr]
            simpa [gA', gB', htr_ric] using hval0
          have h0 := hshift_eq ghat₁ R₁.lift.rawMetric hghat1_an
            (fun p q => (hRAn p q).1.mono (prod_mono (Metric.ball_subset_ball hr1_le) hU1_sub))
            (fun v hv => ⟨hdet_smul _ _ (inv_ne_zero (pow_ne_zero 2 (hBoxOk v ⟨Metric.ball_subset_ball hr1_le hv.1, hU1_sub hv.2⟩).1))
              (hBoxOk v ⟨Metric.ball_subset_ball hr1_le hv.1, hU1_sub hv.2⟩).2.2.1,
              (hBoxOk v ⟨Metric.ball_subset_ball hr1_le hv.1, hU1_sub hv.2⟩).2.2.2.2.1⟩)
            (fun w hw p q l hl => by
              have h1 := (hId 4 Finset.univ U1 hU1).2.2.2.2.2.1 2 _ (by simpa using hhat_raw true p q l hl)
              -- Actually prove pointwise vanishing directly!
              have hwPt : d3bPointEquiv w ∈ ball (0 : MPt) rPt := by
                rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
                exact lt_of_lt_of_le (by simpa [U4, Metric.mem_ball] using hU1_sub hw) hrPt'_le
              have hd_an := d3b_an_slice_fst (hD1An (0, w) ⟨Metric.mem_ball_self hrε', hU1_sub hw⟩)
              have hd_ne := (hBoxOk (0, w) ⟨Metric.mem_ball_self hrε', hU1_sub hw⟩).1
              have ha_an : AnalyticAt ℂ (fun ε => R₁.lift.auxMetric ε (d3bPointEquiv w) p q) 0 := d3b_an_slice_fst ((hAux p q).1 (0, w) ⟨Metric.mem_ball_self hrε, Metric.ball_subset_ball hrPt'_le (hU1_sub hw)⟩)
              have hr_an : AnalyticAt ℂ (fun ε => R₁.lift.rawMetric ε (d3bPointEquiv w) p q) 0 :=
                d3b_an_slice_fst ((hRAn p q).1 (0, w) ⟨Metric.mem_ball_self hrε', hU1_sub hw⟩)
              have hsq : AnalyticAt ℂ (fun ε => R₁.lift.density ε (d3bPointEquiv w) ^ 2) 0 := by
                simpa only [sq] using d3b_an_mul hd_an hd_an
              have hinv_an := d3b_an_inv hsq (pow_ne_zero 2 hd_ne)
              have hjt := (hSR₁.2.2.1.2.2.2.1 _ (Metric.ball_subset_ball (le_trans hrPt_le (min_le_left _ _)) hwPt)).2 p q
              have hm := (hRing M _ _ hinv_an ha_an).2.1
              rw [hjt, ← (hRing M _ _ hinv_an (d3b_an_mul hsq hr_an)).2.1] at hm
              have hc : (fun ε => (R₁.lift.density ε (d3bPointEquiv w) ^ 2)⁻¹ * (R₁.lift.density ε (d3bPointEquiv w) ^ 2 * R₁.lift.rawMetric ε (d3bPointEquiv w) p q)) =ᶠ[𝓝 (0 : ℂ)]
                  (fun ε => R₁.lift.rawMetric ε (d3bPointEquiv w) p q) :=
                Filter.Eventually.mono (hd_an.continuousAt.eventually_ne hd_ne) fun ε hε => by field_simp [hε]
              have h2 := congrArg (fun v => jetCoeff M v l) hm
              rw [hTrunc M _ l, hTrunc M _ l] at h2; simp only [hl, ↓reduceIte] at h2
              change ampTaylorCoeff (fun ε => (R₁.lift.density ε (d3bPointEquiv w) ^ 2)⁻¹ *
                R₁.lift.auxMetric ε (d3bPointEquiv w) p q - R₁.lift.rawMetric ε (d3bPointEquiv w) p q) l = 0
              rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic (d3b_an_mul hinv_an ha_an) hr_an l,
                h2.trans (d3b_ampTaylorCoeff_congr_eq hc l), sub_self])
          exact sub_eq_zero.mp ((d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hric_an1 hric_r1 (L + 1)).symm.trans h0)
        have hsame2 : ampTaylorCoeff (fun ε => generationRicci (gtilde₂ ε) (d3bPointEquiv y) b c) (L + 1) =
            ampTaylorCoeff (fun ε => generationRicci (R₂.lift.rawMetric ε) (d3bPointEquiv y) b c) (L + 1) := by
          obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp hU1 y hy
          have hshift_eq : ampTaylorCoeff (fun ε => generationRicci (gtilde₂ ε) (d3bPointEquiv y) b c -
              generationRicci (R₂.lift.rawMetric ε) (d3bPointEquiv y) b c) (L + 1) = 0 := by
            let gA' : ℂ → MetricField := fun ε x => gtilde₂ ε (x + d3bPointEquiv y)
            let gB' : ℂ → MetricField := fun ε x => R₂.lift.rawMetric ε (x + d3bPointEquiv y)
            have hshift_an : ∀ (g : ℂ → MetricField),
                (∀ p q, AnalyticOnNhd ℂ (fun v : ℂ × (Fin 4 → ℂ) => g v.1 (d3bPointEquiv v.2) p q) (ball 0 r1 ×ˢ U1)) →
                ∀ p q, AnalyticOnNhd ℂ (fun v : ℂ × (Fin 4 → ℂ) => g v.1 (d3bPointEquiv v.2 + d3bPointEquiv y) p q) (ball 0 r1 ×ˢ ball 0 ρ) := by
              intro g hg p q v hv
              have hvU1 : v.2 + y ∈ U1 := hρsub (by simpa [Metric.mem_ball, dist_eq_norm] using hv.2)
              exact (d3b_an_comp_of (analyticAt_fst.prod (d3b_an_add analyticAt_snd analyticAt_const)) (hg p q (v.1, v.2 + y) ⟨hv.1, hvU1⟩)).congr (Eventually.of_forall fun w => by simp [map_add])
            have h0_pt : ∀ w ∈ U1, ∀ p q, ∀ l ≤ M,
                ampTaylorCoeff (fun ε => gtilde₂ ε (d3bPointEquiv w) p q - R₂.lift.rawMetric ε (d3bPointEquiv w) p q) l = 0 := by
              intro w hw p q l hl
              have hwPt : d3bPointEquiv w ∈ ball (0 : MPt) rPt := by
                rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
                exact lt_of_lt_of_le (by simpa [U4, Metric.mem_ball] using hU1_sub hw) hrPt'_le
              have hd_an := d3b_an_slice_fst (hD2An (0, w) ⟨Metric.mem_ball_self hrε', hU1_sub hw⟩)
              have hd_ne := (hBoxOk (0, w) ⟨Metric.mem_ball_self hrε', hU1_sub hw⟩).2.1
              have ha_an : AnalyticAt ℂ (fun ε => R₂.lift.auxMetric ε (d3bPointEquiv w) p q) 0 := d3b_an_slice_fst ((hAux p q).2.1 (0, w) ⟨Metric.mem_ball_self hrε, Metric.ball_subset_ball hrPt'_le (hU1_sub hw)⟩)
              have hr_an : AnalyticAt ℂ (fun ε => R₂.lift.rawMetric ε (d3bPointEquiv w) p q) 0 :=
                d3b_an_slice_fst ((hRAn p q).2 (0, w) ⟨Metric.mem_ball_self hrε', hU1_sub hw⟩)
              have hsq : AnalyticAt ℂ (fun ε => R₂.lift.density ε (d3bPointEquiv w) ^ 2) 0 := by
                simpa only [sq] using d3b_an_mul hd_an hd_an
              have hinv_an := d3b_an_inv hsq (pow_ne_zero 2 hd_ne)
              have hjt := (hSR₂.2.2.1.2.2.2.1 _ (Metric.ball_subset_ball (le_trans hrPt_le (min_le_right _ _)) hwPt)).2 p q
              have hm := (hRing M _ _ hinv_an ha_an).2.1
              rw [hjt, ← (hRing M _ _ hinv_an (d3b_an_mul hsq hr_an)).2.1] at hm
              have hc : (fun ε => (R₂.lift.density ε (d3bPointEquiv w) ^ 2)⁻¹ * (R₂.lift.density ε (d3bPointEquiv w) ^ 2 * R₂.lift.rawMetric ε (d3bPointEquiv w) p q)) =ᶠ[𝓝 (0 : ℂ)]
                  (fun ε => R₂.lift.rawMetric ε (d3bPointEquiv w) p q) :=
                Filter.Eventually.mono (hd_an.continuousAt.eventually_ne hd_ne) fun ε hε => by field_simp [hε]
              have h2 := congrArg (fun v => jetCoeff M v l) hm
              rw [hTrunc M _ l, hTrunc M _ l] at h2; simp only [hl, ↓reduceIte] at h2
              change ampTaylorCoeff (fun ε => (R₂.lift.density ε (d3bPointEquiv w) ^ 2)⁻¹ *
                R₂.lift.auxMetric ε (d3bPointEquiv w) p q - R₂.lift.rawMetric ε (d3bPointEquiv w) p q) l = 0
              rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic (d3b_an_mul hinv_an ha_an) hr_an l,
                h2.trans (d3b_ampTaylorCoeff_congr_eq hc l), sub_self]
            have hR_sh := (d3b_curvature_riemannJet_prefix hCalc hEng hId hr1 hρ le_rfl gA' gB'
              (hshift_an gtilde₂ hgt2_an) (hshift_an R₂.lift.rawMetric fun p q => (hRAn p q).2.mono (prod_mono (Metric.ball_subset_ball hr1_le) hU1_sub))
              (fun v hv => by
                have hvU1 : v.2 + y ∈ U1 := hρsub (by simpa [Metric.mem_ball, dist_eq_norm] using hv.2)
                change (gtilde₂ v.1 (d3bPointEquiv v.2 + d3bPointEquiv y)).det ≠ 0
                rw [← map_add]
                exact hdet_smul _ _ (inv_ne_zero (pow_ne_zero 2 (hBoxOk (v.1, v.2 + y) ⟨Metric.ball_subset_ball hr1_le hv.1, hU1_sub hvU1⟩).2.1))
                  (hBoxOk (v.1, v.2 + y) ⟨Metric.ball_subset_ball hr1_le hv.1, hU1_sub hvU1⟩).2.2.2.1)
              (fun v hv => by
                have hvU1 : v.2 + y ∈ U1 := hρsub (by simpa [Metric.mem_ball, dist_eq_norm] using hv.2)
                simpa [gB', ← map_add] using (hBoxOk (v.1, v.2 + y) ⟨Metric.ball_subset_ball hr1_le hv.1, hU1_sub hvU1⟩).2.2.2.2.2)
              (fun w hw => by
                have hwU1 : w + y ∈ U1 := hρsub (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
                ext p q; have := h0_pt (w + y) hwU1 p q 0 (Nat.zero_le M); rw [d3b_ampTaylorCoeff_zero] at this
                simpa [gA', gB', ← map_add] using sub_eq_zero.mp this)
              (fun p q l hl => (hId 4 Finset.univ (ball 0 ρ) isOpen_ball).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero isOpen_ball 3) fun w hw => by
                have hwU1 : w + y ∈ U1 := hρsub (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
                simpa [gA', gB', ← map_add] using (h0_pt (w + y) hwU1 p q l hl).symm)).1 b c
            have hval0 := (hId 4 Finset.univ (ball 0 ρ) isOpen_ball).2.2.2.2.2.1 0 _ (hR_sh.2.2 (L + 1) hLM) 0
              (Metric.mem_ball_self hρ) (fun _ _ => rfl)
            have htr_ric : ∀ (g : MetricField), generationRicci (fun x => g (x + d3bPointEquiv y)) 0 b c =
                generationRicci g (d3bPointEquiv y) b c := by
              intro g
              have hcp_tr : ∀ (f : Point → ℂ) (x : Point) (i : Index),
                  coordPartial i (fun z => f (z + d3bPointEquiv y)) x = coordPartial i f (x + d3bPointEquiv y) := by
                intro f x i; unfold coordPartial; congr 1; funext t; exact congrArg f (by ext j; simp [shift]; ring)
              have hmf_tr : ∀ x, metricFirst (fun z => g (z + d3bPointEquiv y)) x = metricFirst g (x + d3bPointEquiv y) := by
                intro x; funext i p q; exact hcp_tr (fun z => g z p q) x i
              have hconn_tr : ∀ x, connection (fun z => g (z + d3bPointEquiv y))
                  (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => g (z + d3bPointEquiv y))) x =
                  connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (x + d3bPointEquiv y) := by
                intro x; funext p q m; simp only [connection, hmf_tr, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse]
              have hrc_tr : ∀ a d0, raisedCurvature (fun z => g (z + d3bPointEquiv y))
                  (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => g (z + d3bPointEquiv y))) 0 a b c d0 =
                  raisedCurvature g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (d3bPointEquiv y) a b c d0 := by
                intro a d0; unfold raisedCurvature; simp only [hconn_tr, zero_add]
                rw [hcp_tr (fun z => connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) z b c d0) 0 a,
                  hcp_tr (fun z => connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) z a c d0) 0 b, zero_add]
              simp only [generationRicci, WaveMetricGeometry.ricci, curvature,
                ActualMetricCovariantSlotCommutator.ordinaryMetricInverse, zero_add, hrc_tr]
            simpa [gA', gB', htr_ric] using hval0
          exact sub_eq_zero.mp ((d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hric_an2 hric_r2 (L + 1)).symm.trans hshift_eq)
        have hEin1 := congrArg (fun v => jetCoeff M v (L + 1))
          (hCorr₁.2.2.2.2.2.1 _ (Metric.ball_subset_ball (le_trans hrPt_le (min_le_left _ _)) hyPt) b c)
        have hEin2 := congrArg (fun v => jetCoeff M v (L + 1))
          (hCorr₂.2.2.2.2.2.1 _ (Metric.ball_subset_ball (le_trans hrPt_le (min_le_right _ _)) hyPt) b c)
        rw [hTrunc M _ (L + 1), hTrunc M _ (L + 1)] at hEin1 hEin2
        simp only [hLM, ↓reduceIte] at hEin1 hEin2
        have hmul_ε : ∀ (f : ℂ → ℂ), AnalyticAt ℂ f 0 →
            ampTaylorCoeff (fun ε => (ε * Λ) * f ε) (L + 1) = Λ * ampTaylorCoeff f L := by
          intro f hf
          have hrew : (fun ε => (ε * Λ) * f ε) = (fun ε => ε ^ 1 * (Λ * f ε)) := funext fun ε => by ring
          rw [hrew, d3b_ampTaylorCoeff_pow_mul hTrunc hRing hBasic 1 (d3b_an_mul analyticAt_const hf) (L + 1)]
          simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel]
          exact d3b_ampTaylorCoeff_const_mul hTrunc hRing hBasic Λ hf L
        rw [hmul_ε _ (d3b_an_slice_fst ((hRAn b c).1 (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩))] at hEin1
        rw [hmul_ε _ (d3b_an_slice_fst ((hRAn b c).2 (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩))] at hEin2
        -- And at order `L`, `R₁.lift.rawMetric` = `ghat₁` = `gtilde₁` and `R₂.lift.rawMetric` = `gtilde₂`!
        have hgt_L_eq1 : ampTaylorCoeff (fun ε => R₁.lift.rawMetric ε (d3bPointEquiv y) b c) L =
            ampTaylorCoeff (fun ε => gtilde₁ ε (d3bPointEquiv y) b c) L := by
          have hgh_r : ampTaylorCoeff (fun ε => ghat₁ ε (d3bPointEquiv y) b c) L =
              ampTaylorCoeff (fun ε => R₁.lift.rawMetric ε (d3bPointEquiv y) b c) L := by
            have hd_an := d3b_an_slice_fst (hD1An (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩)
            have hd_ne := (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩).1
            have ha_an : AnalyticAt ℂ (fun ε => R₁.lift.auxMetric ε (d3bPointEquiv y) b c) 0 := d3b_an_slice_fst ((hAux b c).1 (0, y) ⟨Metric.mem_ball_self hrε, Metric.ball_subset_ball hrPt'_le (hU1_sub hy)⟩)
            have hr_an := d3b_an_slice_fst ((hRAn b c).1 (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩)
            have hsq : AnalyticAt ℂ (fun ε => R₁.lift.density ε (d3bPointEquiv y) ^ 2) 0 := by
              simpa only [sq] using d3b_an_mul hd_an hd_an
            have hinv_an := d3b_an_inv hsq (pow_ne_zero 2 hd_ne)
            have hjt := (hSR₁.2.2.1.2.2.2.1 _ (Metric.ball_subset_ball (le_trans hrPt_le (min_le_left _ _)) hyPt)).2 b c
            have hm := (hRing M _ _ hinv_an ha_an).2.1
            rw [hjt, ← (hRing M _ _ hinv_an (d3b_an_mul hsq hr_an)).2.1] at hm
            have hc : (fun ε => (R₁.lift.density ε (d3bPointEquiv y) ^ 2)⁻¹ * (R₁.lift.density ε (d3bPointEquiv y) ^ 2 * R₁.lift.rawMetric ε (d3bPointEquiv y) b c)) =ᶠ[𝓝 (0 : ℂ)]
                (fun ε => R₁.lift.rawMetric ε (d3bPointEquiv y) b c) :=
              Filter.Eventually.mono (hd_an.continuousAt.eventually_ne hd_ne) fun ε hε => by field_simp [hε]
            have h2 := congrArg (fun v => jetCoeff M v L) hm
            rw [hTrunc M _ L, hTrunc M _ L] at h2; simp only [show L ≤ M by omega, ↓reduceIte] at h2
            exact h2.trans (d3b_ampTaylorCoeff_congr_eq hc L)
          have hsq2 : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2 ^ 2) (0, σt₁ 0 (d3bPointEquiv y)) := by
            simpa only [sq] using d3b_an_mul analyticAt_snd analyticAt_snd
          have hpert := (d3b_ampTaylorCoeff_perturb hCalc hTrunc hRing hBasic (u y) (Nat.succ_pos L)
            (F := fun q : ℂ × ℂ => (q.2 ^ 2)⁻¹ * R₁.lift.auxMetric q.1 (d3bPointEquiv y) b c)
            (y := fun ε => σt₁ ε (d3bPointEquiv y))
            (d3b_an_mul (d3b_an_inv hsq2 (by
              simp [σt₁, zero_pow (Nat.succ_ne_zero L), (hDen0 _ hyPt).1]))
              (d3b_an_comp_of (u := (0, σt₁ 0 (d3bPointEquiv y))) (f := fun q : ℂ × ℂ => q.1)
                analyticAt_fst
                (show AnalyticAt ℂ (fun ε => R₁.lift.auxMetric ε (d3bPointEquiv y) b c) 0 from
                  d3b_an_slice_fst ((hAux b c).1 (0, y) ⟨Metric.mem_ball_self hrε, Metric.ball_subset_ball hrPt'_le (hU1_sub hy)⟩))))
            (d3b_an_slice_fst (hσt_an (0, y) ⟨Metric.mem_ball_self hr1, hy⟩))).1 L (Nat.lt_succ_self L)
          have hrew : (fun ε => ((σt₁ ε (d3bPointEquiv y) + ε ^ (L + 1) * u y) ^ 2)⁻¹ * R₁.lift.auxMetric ε (d3bPointEquiv y) b c -
              (σt₁ ε (d3bPointEquiv y) ^ 2)⁻¹ * R₁.lift.auxMetric ε (d3bPointEquiv y) b c) =
              (fun ε => ghat₁ ε (d3bPointEquiv y) b c - gtilde₁ ε (d3bPointEquiv y) b c) := by
            funext ε; simp [ghat₁, gtilde₁, σt₁]
          simp only [smul_eq_mul] at hpert; rw [hrew] at hpert
          rw [← hgh_r]
          exact sub_eq_zero.mp ((d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
            (d3b_an_slice_fst (hghat1_an b c (0, y) ⟨Metric.mem_ball_self hr1, hy⟩))
            (d3b_an_slice_fst (hgt1_an b c (0, y) ⟨Metric.mem_ball_self hr1, hy⟩)) L).symm.trans hpert)
        have hgt_L_eq2 : ampTaylorCoeff (fun ε => R₂.lift.rawMetric ε (d3bPointEquiv y) b c) L =
            ampTaylorCoeff (fun ε => gtilde₂ ε (d3bPointEquiv y) b c) L := by
          have hd_an := d3b_an_slice_fst (hD2An (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩)
          have hd_ne := (hBoxOk (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩).2.1
          have ha_an : AnalyticAt ℂ (fun ε => R₂.lift.auxMetric ε (d3bPointEquiv y) b c) 0 := d3b_an_slice_fst ((hAux b c).2.1 (0, y) ⟨Metric.mem_ball_self hrε, Metric.ball_subset_ball hrPt'_le (hU1_sub hy)⟩)
          have hr_an := d3b_an_slice_fst ((hRAn b c).2 (0, y) ⟨Metric.mem_ball_self hrε', hU1_sub hy⟩)
          have hsq : AnalyticAt ℂ (fun ε => R₂.lift.density ε (d3bPointEquiv y) ^ 2) 0 := by
            simpa only [sq] using d3b_an_mul hd_an hd_an
          have hinv_an := d3b_an_inv hsq (pow_ne_zero 2 hd_ne)
          have hjt := (hSR₂.2.2.1.2.2.2.1 _ (Metric.ball_subset_ball (le_trans hrPt_le (min_le_right _ _)) hyPt)).2 b c
          have hm := (hRing M _ _ hinv_an ha_an).2.1
          rw [hjt, ← (hRing M _ _ hinv_an (d3b_an_mul hsq hr_an)).2.1] at hm
          have hc : (fun ε => (R₂.lift.density ε (d3bPointEquiv y) ^ 2)⁻¹ * (R₂.lift.density ε (d3bPointEquiv y) ^ 2 * R₂.lift.rawMetric ε (d3bPointEquiv y) b c)) =ᶠ[𝓝 (0 : ℂ)]
              (fun ε => R₂.lift.rawMetric ε (d3bPointEquiv y) b c) :=
            Filter.Eventually.mono (hd_an.continuousAt.eventually_ne hd_ne) fun ε hε => by field_simp [hε]
          have h2 := congrArg (fun v => jetCoeff M v L) hm
          rw [hTrunc M _ L, hTrunc M _ L] at h2; simp only [show L ≤ M by omega, ↓reduceIte] at h2
          exact (h2.trans (d3b_ampTaylorCoeff_congr_eq hc L)).symm
        rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hric_an1 hric_an2 (L + 1),
          hsame1, hsame2, hEin1, hEin2, hgt_L_eq1, hgt_L_eq2,
          d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
            (d3b_an_slice_fst (hgt1_an b c (0, y) ⟨Metric.mem_ball_self hr1, hy⟩))
            (d3b_an_slice_fst (hgt2_an b c (0, y) ⟨Metric.mem_ball_self hr1, hy⟩)) L]
        ring
      -- 4. Subtract `hRic_gt` from `hEin_eq` and apply `d3b_conformal_ricci_linearization` to `(ghat₁, gtilde₁)`!
      have hLin_mem : ∀ b c : Index,
          (fun y : Fin 4 → ℂ => 2 * k5PD (finProdFinEquiv b) (k5PD (finProdFinEquiv c) u) y +
            FixedTangent.metric b c * ∑ p : Index, ∑ q : Index,
              FixedTangent.metric p q * k5PD (finProdFinEquiv p) (k5PD (finProdFinEquiv q) u) y) ∈
            k5LocIdeal Finset.univ U1 (d + 1) := by
        -- First verify `ghat₁ - gtilde₁ = -2 ε^(L+1) u η + O(ε^(L+2))` via `d3b_ampTaylorCoeff_perturb`!
        have hpert_g : ∀ y ∈ U1, ∀ a b : Index,
            (∀ k < L + 1, ampTaylorCoeff (fun ε => ghat₁ ε (d3bPointEquiv y) a b) k = ampTaylorCoeff (fun ε => gtilde₁ ε (d3bPointEquiv y) a b) k) ∧
            ampTaylorCoeff (fun ε => ghat₁ ε (d3bPointEquiv y) a b - gtilde₁ ε (d3bPointEquiv y) a b) (L + 1) =
              -2 * u y * FixedTangent.metric a b := by
          intro y hy a b
          have hyPt : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
            rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
            exact lt_of_lt_of_le (by simpa [U4, Metric.mem_ball] using hU1_sub hy) hrPt'_le
          have hσt0 : σt₁ 0 (d3bPointEquiv y) = 1 := by simp [σt₁, zero_pow (Nat.succ_ne_zero L), (hDen0 _ hyPt).1]
          have hsq2 : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2 ^ 2) (0, σt₁ 0 (d3bPointEquiv y)) := by
            simpa only [sq] using d3b_an_mul analyticAt_snd analyticAt_snd
          have hF : AnalyticAt ℂ (fun q : ℂ × ℂ => (q.2 ^ 2)⁻¹ * R₁.lift.auxMetric q.1 (d3bPointEquiv y) a b) (0, σt₁ 0 (d3bPointEquiv y)) :=
            d3b_an_mul (d3b_an_inv hsq2 (by simp [hσt0]))
              (d3b_an_comp_of (u := (0, σt₁ 0 (d3bPointEquiv y))) (f := fun q : ℂ × ℂ => q.1)
                analyticAt_fst
                (show AnalyticAt ℂ (fun ε => R₁.lift.auxMetric ε (d3bPointEquiv y) a b) 0 from
                  d3b_an_slice_fst ((hAux a b).1 (0, y) ⟨Metric.mem_ball_self hrε, Metric.ball_subset_ball hrPt'_le (hU1_sub hy)⟩)))
          have hp := d3b_ampTaylorCoeff_perturb hCalc hTrunc hRing hBasic (u y) (Nat.succ_pos L) hF
            (d3b_an_slice_fst (hσt_an (0, y) ⟨Metric.mem_ball_self hr1, hy⟩))
          have hrew : (fun ε => ((σt₁ ε (d3bPointEquiv y) + ε ^ (L + 1) • u y) ^ 2)⁻¹ * R₁.lift.auxMetric ε (d3bPointEquiv y) a b -
              (σt₁ ε (d3bPointEquiv y) ^ 2)⁻¹ * R₁.lift.auxMetric ε (d3bPointEquiv y) a b) =
              (fun ε => ghat₁ ε (d3bPointEquiv y) a b - gtilde₁ ε (d3bPointEquiv y) a b) := by
            funext ε; simp [ghat₁, gtilde₁, σt₁, smul_eq_mul]
          rw [hrew] at hp
          refine ⟨fun k hk => sub_eq_zero.mp ((d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic
            (d3b_an_slice_fst (hghat1_an a b (0, y) ⟨Metric.mem_ball_self hr1, hy⟩))
            (d3b_an_slice_fst (hgt1_an a b (0, y) ⟨Metric.mem_ball_self hr1, hy⟩)) k).symm.trans (hp.1 k hk)), ?_⟩
          rw [hp.2, hσt0]; dsimp only; rw [((hAux a b).2.2.1 _ hyPt).1]
          have hdv : HasDerivAt (fun t : ℂ => (t ^ 2)⁻¹ * FixedTangent.metric a b) (-2 * FixedTangent.metric a b) 1 := by
            have h1 : HasDerivAt (fun t : ℂ => t ^ 2) (2 : ℂ) 1 := by simpa using hasDerivAt_pow 2 (1 : ℂ)
            have h2 := (h1.inv (by norm_num)).mul_const (FixedTangent.metric a b)
            convert h2 using 1; norm_num
          have hfd := hdv.hasFDerivAt.fderiv
          rw [hfd, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring
        have hlin := d3b_conformal_ricci_linearization hSD hTrunc hRing hBasic hr1 hrPt1 (Nat.succ_pos L)
          ghat₁ gtilde₁ u hghat1_an hgt1_an
          (fun q hq => hdet_smul _ _ (inv_ne_zero (pow_ne_zero 2 (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).1))
            (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).2.2.1)
          (fun q hq => hdet_smul _ _ (inv_ne_zero (pow_ne_zero 2 (by simpa [σt₁] using hσt_ne q hq)))
            (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).2.2.1)
          (fun y hy => by
            have hyPt : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
              rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
              exact lt_of_lt_of_le (by simpa [U4, Metric.mem_ball] using hU1_sub hy) hrPt'_le
            exact ⟨by ext a b; simp [ghat₁, (hDen0 _ hyPt).1, ((hAux a b).2.2.1 _ hyPt).1], (hgt0 y hy).1⟩)
          (huAn.mono hU1_sub) (fun k hk y hy a b => (hpert_g y hy a b).1 k hk) (fun y hy a b => (hpert_g y hy a b).2)
        have hRic_ghat_an := (d3b_curvature_riemannJet_prefix (M := 0) (D := 2) hCalc hEng hId hr1 hrPt1 le_rfl ghat₁ ghat₁
          hghat1_an hghat1_an
          (fun q hq => hdet_smul _ _ (inv_ne_zero (pow_ne_zero 2 (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).1))
            (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).2.2.1)
          (fun q hq => hdet_smul _ _ (inv_ne_zero (pow_ne_zero 2 (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).1))
            (hBoxOk q ⟨Metric.ball_subset_ball hr1_le hq.1, hU1_sub hq.2⟩).2.2.1)
          (fun _ _ => rfl)
          (fun a b l _ => (hId 4 Finset.univ U1 hU1).2.2.2.2.2.2.2.2.2.1 _ _ _ (d3b_ideal_zero hU1 3)
            fun _ _ => by simp [ampTaylorCoeff])).1
        intro b c
        have hdiff := ((hId 4 Finset.univ U1 hU1).2.2.1 (d + 1) _ _ (hEin_eq b c)
          (by simpa only [Nat.add_sub_cancel] using (hRic_gt b c).2.2 (L + 1) le_rfl)).2
        refine (hId 4 Finset.univ U1 hU1).2.2.2.2.2.2.2.2.2.1 _ _ _ hdiff fun y hy => ?_
        have hA1 : AnalyticAt ℂ (fun ε => generationRicci (ghat₁ ε) (d3bPointEquiv y) b c) 0 :=
          d3b_an_slice_fst ((hRic_ghat_an b c).1 (0, y) ⟨Metric.mem_ball_self hr1, hy⟩)
        have hB1 : AnalyticAt ℂ (fun ε => generationRicci (gtilde₁ ε) (d3bPointEquiv y) b c) 0 :=
          d3b_an_slice_fst ((hRic_gt b c).1 (0, y) ⟨Metric.mem_ball_self hr1, hy⟩)
        have hC1 : AnalyticAt ℂ (fun ε => generationRicci (gtilde₂ ε) (d3bPointEquiv y) b c) 0 :=
          d3b_an_slice_fst ((hRic_gt b c).2.1 (0, y) ⟨Metric.mem_ball_self hr1, hy⟩)
        dsimp only [Pi.sub_apply]
        rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1 hC1 (L + 1),
          d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hB1 hC1 (L + 1)]
        have hsub : ampTaylorCoeff (fun ε => generationRicci (ghat₁ ε) (d3bPointEquiv y) b c) (L + 1) -
            ampTaylorCoeff (fun ε => generationRicci (gtilde₂ ε) (d3bPointEquiv y) b c) (L + 1) -
            (ampTaylorCoeff (fun ε => generationRicci (gtilde₁ ε) (d3bPointEquiv y) b c) (L + 1) -
              ampTaylorCoeff (fun ε => generationRicci (gtilde₂ ε) (d3bPointEquiv y) b c) (L + 1)) =
            ampTaylorCoeff (fun ε => generationRicci (ghat₁ ε) (d3bPointEquiv y) b c -
              generationRicci (gtilde₁ ε) (d3bPointEquiv y) b c) (L + 1) := by
          rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1 hB1 (L + 1)]; ring
        rw [hsub, hlin y hy b c]
      -- 5. Trace `6 Δu` → `k5PD b (k5PD c u) ∈ I^(d+1)` → `u ∈ I^(d+3)` using `u(0) = 0, ∇u(0) = 0`!
      let Δu : (Fin 4 → ℂ) → ℂ := fun y =>
        ∑ p : Index, ∑ q : Index, FixedTangent.metric p q * k5PD (finProdFinEquiv p) (k5PD (finProdFinEquiv q) u) y
      have h6Δ : (fun y => (6 : ℂ) * Δu y) ∈ k5LocIdeal Finset.univ U1 (d + 1) := by
        have hsum := d3b_ideal_finset_sum hId hU1 (d + 1) Finset.univ
          (fun b y => ∑ c : Index, FixedTangent.metric b c *
            (2 * k5PD (finProdFinEquiv b) (k5PD (finProdFinEquiv c) u) y + FixedTangent.metric b c * Δu y))
          fun b _ => d3b_ideal_finset_sum hId hU1 (d + 1) Finset.univ _
            fun c _ => d3b_ideal_const_mul hId hU1 (d + 1) (FixedTangent.metric b c) (hLin_mem b c)
        refine (hId 4 Finset.univ U1 hU1).2.2.2.2.2.2.2.2.2.1 _ _ _ hsum fun y _ => ?_
        have hηsq : ∑ b : Index, ∑ c : Index, FixedTangent.metric b c * FixedTangent.metric b c = (4 : ℂ) := by
          have hrow : ∀ b : Index, ∑ c : Index, FixedTangent.metric b c * FixedTangent.metric b c = 1 := by
            intro b
            have h1 := congrFun (congrFun FixedTangent.metric_mul_self b) b
            simpa [Matrix.mul_apply, FixedTangent.metric_symmetric] using h1
          simp [hrow]
        calc
          ∑ b : Index, ∑ c : Index, FixedTangent.metric b c *
              (2 * k5PD (finProdFinEquiv b) (k5PD (finProdFinEquiv c) u) y + FixedTangent.metric b c * Δu y)
              = 2 * Δu y + (∑ b : Index, ∑ c : Index, FixedTangent.metric b c * FixedTangent.metric b c) * Δu y := by
            simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
            congr 1
            simp only [Δu, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
          _ = (6 : ℂ) * Δu y := by rw [hηsq]; ring
      have hΔ_mem : Δu ∈ k5LocIdeal Finset.univ U1 (d + 1) := by
        have h1 := d3b_ideal_const_mul hId hU1 (d + 1) (6 : ℂ)⁻¹ h6Δ
        exact (hId 4 Finset.univ U1 hU1).2.2.2.2.2.2.2.2.2.1 _ _ _ h1 fun y _ => by
          rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (6 : ℂ) ≠ 0), one_mul]
      have hHess_mem : ∀ b c : Fin 4, k5PD b (k5PD c u) ∈ k5LocIdeal Finset.univ U1 (d + 1) := by
        intro b c
        have hsub := ((hId 4 Finset.univ U1 hU1).2.2.1 (d + 1) _ _
          (hLin_mem (finProdFinEquiv.symm b) (finProdFinEquiv.symm c))
          (d3b_ideal_const_mul hId hU1 (d + 1) (FixedTangent.metric (finProdFinEquiv.symm b) (finProdFinEquiv.symm c)) hΔ_mem)).2
        have hhalf := d3b_ideal_const_mul hId hU1 (d + 1) (2 : ℂ)⁻¹ hsub
        refine (hId 4 Finset.univ U1 hU1).2.2.2.2.2.2.2.2.2.1 _ _ _ hhalf fun y _ => ?_
        simp only [Pi.sub_apply, Equiv.apply_symm_apply, Δu]
        ring
      have hu0 : u 0 = 0 := by
        have h1 := congrArg (fun v => jetCoeff M v (L + 1)) (hSR₁.2.2.1.2.2.2.1 0 (Metric.mem_ball_self hSR₁.1)).1
        have h2 := congrArg (fun v => jetCoeff M v (L + 1)) (hSR₂.2.2.1.2.2.2.1 0 (Metric.mem_ball_self hSR₂.1)).1
        rw [hCorr₁.2.2.2.2.1] at h1; rw [hCorr₂.2.2.2.2.1] at h2
        rw [hTrunc M _ (L + 1)] at h1 h2; simp only [hLM, ↓reduceIte] at h1 h2
        have hA1 : AnalyticAt ℂ (fun ε => R₁.lift.density ε 0) 0 := by
          simpa [map_zero] using d3b_an_slice_fst (hD1An (0, 0) ⟨Metric.mem_ball_self hrε', Metric.mem_ball_self hrPt'⟩)
        have hA2 : AnalyticAt ℂ (fun ε => R₂.lift.density ε 0) 0 := by
          simpa [map_zero] using d3b_an_slice_fst (hD2An (0, 0) ⟨Metric.mem_ball_self hrε', Metric.mem_ball_self hrPt'⟩)
        change ampTaylorCoeff (fun ε => R₁.lift.density ε 0 - R₂.lift.density ε 0) (L + 1) = 0
        rw [d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1 hA2 (L + 1), ← h1, ← h2, sub_self]
      have hdu0 : ∀ k : Fin 4, k5PD k u 0 = 0 := by
        intro k
        have hjgd : ∀ (f : MPt → JetAlgebra M) (v : MPt),
            jetCoeff M (generationJetDerivative M f 0 v) (L + 1) =
              fderiv ℂ (fun y => jetCoeff M (f y) (L + 1)) 0 v := by
          intro f v
          unfold generationJetDerivative
          have hsum : ∀ (s : Finset ℕ) (F : ℕ → JetAlgebra M),
              jetCoeff M (∑ j ∈ s, F j) (L + 1) = ∑ j ∈ s, jetCoeff M (F j) (L + 1) := by
            intro s F; classical
            induction s using Finset.induction with
            | empty =>
              have hz := (hBasic M).2.2.2.1 0 (L + 1)
              rw [map_zero] at hz; simp [hz]
            | @insert a t ha ihs =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, (hBasic M).1, ihs]
          rw [hsum]
          have hterm : ∀ j ∈ Finset.range (M + 1),
              jetCoeff M (parameter M ^ j * algebraMap ℂ _ (fderiv ℂ (fun y => jetCoeff M (f y) j) 0 v)) (L + 1) =
                if L + 1 = j then fderiv ℂ (fun y => jetCoeff M (f y) j) 0 v else 0 := by
            intro j hj
            have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [mul_comm, ← Algebra.smul_def, (hBasic M).2.1, (hBasic M).2.2.2.2.1 j (L + 1) hjM]
            split_ifs <;> ring
          trans (∑ j ∈ Finset.range (M + 1), if L + 1 = j then fderiv ℂ (fun y => jetCoeff M (f y) j) 0 v else 0)
          · exact Finset.sum_congr rfl hterm
          · simp [Finset.sum_ite_eq, Finset.mem_range, show L + 1 < M + 1 by omega]
        have hd_eq := congrArg (fun v => jetCoeff M v (L + 1)) (hDenDeriv (d3bPointEquiv (Pi.single k 1)))
        rw [hjgd C₁.density, hjgd C₂.density] at hd_eq
        have hcomp_eq : ∀ (is1 : Bool),
            (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => (if is1 then R₁.lift.density else R₂.lift.density) ε (d3bPointEquiv y)) (L + 1)) =ᶠ[𝓝 (0 : Fin 4 → ℂ)]
              (fun y => jetCoeff M ((if is1 then C₁.density else C₂.density) (d3bPointEquiv y)) (L + 1)) := by
          intro is1
          filter_upwards [hU4.mem_nhds (Metric.mem_ball_self hrPt')] with y hy
          have hyPt : d3bPointEquiv y ∈ ball (0 : MPt) rPt := by
            rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.norm_map]
            exact lt_of_lt_of_le (by simpa [U4, Metric.mem_ball] using hy) hrPt'_le
          cases is1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [(hSR₂.2.2.1.2.2.2.1 _ (Metric.ball_subset_ball (le_trans hrPt_le (min_le_right _ _)) hyPt)).1,
              hTrunc M _ (L + 1)]; simp [hLM]
          · simp only [↓reduceIte]
            rw [(hSR₁.2.2.1.2.2.2.1 _ (Metric.ball_subset_ball (le_trans hrPt_le (min_le_left _ _)) hyPt)).1,
              hTrunc M _ (L + 1)]; simp [hLM]
        have hu_ev : u =ᶠ[𝓝 (0 : Fin 4 → ℂ)]
            (fun y => jetCoeff M (C₁.density (d3bPointEquiv y)) (L + 1) -
              jetCoeff M (C₂.density (d3bPointEquiv y)) (L + 1)) := by
          filter_upwards [hU4.mem_nhds (Metric.mem_ball_self hrPt'), hcomp_eq true, hcomp_eq false] with y hy h1 h2
          have hA1 := d3b_an_slice_fst (hD1An (0, y) ⟨Metric.mem_ball_self hrε', hy⟩)
          have hA2 := d3b_an_slice_fst (hD2An (0, y) ⟨Metric.mem_ball_self hrε', hy⟩)
          simp only [u, d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1 hA2 (L + 1)]
          simpa using congrArg₂ (· - ·) h1 h2
        have hAnC1 : AnalyticAt ℂ (fun x => jetCoeff M (C₁.density x) (L + 1)) 0 := by
          have h1 := d3b_anOn_ampTaylorCoeff hU4 hrε' hD1An (L + 1) 0 (Metric.mem_ball_self hrPt')
          have h2 : AnalyticAt ℂ (fun x => ampTaylorCoeff (fun ε => R₁.lift.density ε x) (L + 1)) 0 :=
            (d3b_an_comp_of (d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0) (by simpa using h1)).congr
              (Eventually.of_forall fun x => by simp)
          refine h2.congr ?_
          filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrPt)] with x hx
          rw [(hSR₁.2.2.1.2.2.2.1 x (Metric.ball_subset_ball (le_trans hrPt_le (min_le_left _ _)) hx)).1, hTrunc M _ (L + 1)]
          simp [hLM]
        have hAnC2 : AnalyticAt ℂ (fun x => jetCoeff M (C₂.density x) (L + 1)) 0 := by
          have h1 := d3b_anOn_ampTaylorCoeff hU4 hrε' hD2An (L + 1) 0 (Metric.mem_ball_self hrPt')
          have h2 : AnalyticAt ℂ (fun x => ampTaylorCoeff (fun ε => R₂.lift.density ε x) (L + 1)) 0 :=
            (d3b_an_comp_of (d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0) (by simpa using h1)).congr
              (Eventually.of_forall fun x => by simp)
          refine h2.congr ?_
          filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrPt)] with x hx
          rw [(hSR₂.2.2.1.2.2.2.1 x (Metric.ball_subset_ball (le_trans hrPt_le (min_le_right _ _)) hx)).1, hTrunc M _ (L + 1)]
          simp [hLM]
        change fderiv ℂ u 0 (Pi.single k 1) = 0
        rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hu_ev]
        have hfd1 := hAnC1.differentiableAt.hasFDerivAt.comp (0 : Fin 4 → ℂ)
          d3bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
        have hfd2 := hAnC2.differentiableAt.hasFDerivAt.comp (0 : Fin 4 → ℂ)
          d3bPointEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
        have hfd := (hfd1.fun_sub hfd2).fderiv
        exact (congrArg (fun T : (Fin 4 → ℂ) →L[ℂ] ℂ => T (Pi.single k 1)) hfd).trans (by simp [hd_eq])
      have hu_ideal : u ∈ k5LocIdeal Finset.univ U4 (d + 3) := by
        rw [hCalc.1 4 Finset.univ U4 hU4 (d + 3) u huAn]
        intro x _ hx0 ls hls _
        have hx_zero : x = 0 := funext fun i => hx0 i (Finset.mem_univ i)
        subst hx_zero
        rcases hrev : ls.reverse with _ | ⟨c, _ | ⟨b, rest⟩⟩
        · have hls0 : ls = [] := by simpa using congrArg List.reverse hrev
          subst hls0; exact hu0
        · have hls1 : ls = [c] := by simpa using congrArg List.reverse hrev
          subst hls1; exact hdu0 c
        · have hls2 : ls = rest.reverse ++ [b, c] := by
            have := congrArg List.reverse hrev
            simpa [List.reverse_cons, List.append_assoc] using this
          have hlen : rest.reverse.length < d + 1 := by
            have h1 := congrArg List.length hls2
            simp only [List.length_append, List.length_cons, List.length_nil] at h1
            omega
          rw [hls2, List.foldr_append]
          change rest.reverse.foldr k5PD (k5PD b (k5PD c u)) 0 = 0
          have hbc_an : AnalyticOnNhd ℂ (k5PD b (k5PD c u)) U1 :=
            d3b_ideal_analytic hCalc hId hU1 (hHess_mem b c)
          exact ((hCalc.1 4 Finset.univ U1 hU1 (d + 1) _ hbc_an).mp (hHess_mem b c))
            0 (Metric.mem_ball_self hrPt1) (fun _ _ => rfl) rest.reverse hlen (fun _ _ => Finset.mem_univ _)
      -- Complete the inductive step `L + 1`!
      intro l hl
      by_cases hlt : l ≤ L
      · exact ih' l hlt
      · have heq : l = L + 1 := by omega
        subst heq; exact hu_ideal
  -- Read off `SpatialJetEqAtMarkV2 M d C₁.density C₂.density` from `hInd M le_rfl`!
  have hAnC : ∀ l ≤ M,
      AnalyticAt ℂ (fun x => jetCoeff M (C₁.density x) l) 0 ∧
      AnalyticAt ℂ (fun x => jetCoeff M (C₂.density x) l) 0 := by
    intro l hl
    constructor
    · have h1 := d3b_anOn_ampTaylorCoeff hU4 hrε' hD1An l 0 (Metric.mem_ball_self hrPt')
      have h2 : AnalyticAt ℂ (fun x => ampTaylorCoeff (fun ε => R₁.lift.density ε x) l) 0 :=
        (d3b_an_comp_of (d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0) (by simpa using h1)).congr
          (Eventually.of_forall fun x => by simp)
      refine h2.congr ?_
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrPt)] with x hx
      rw [(hSR₁.2.2.1.2.2.2.1 x (Metric.ball_subset_ball (le_trans hrPt_le (min_le_left _ _)) hx)).1, hTrunc M _ l]
      simp [hl]
    · have h1 := d3b_anOn_ampTaylorCoeff hU4 hrε' hD2An l 0 (Metric.mem_ball_self hrPt')
      have h2 : AnalyticAt ℂ (fun x => ampTaylorCoeff (fun ε => R₂.lift.density ε x) l) 0 :=
        (d3b_an_comp_of (d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt 0) (by simpa using h1)).congr
          (Eventually.of_forall fun x => by simp)
      refine h2.congr ?_
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrPt)] with x hx
      rw [(hSR₂.2.2.1.2.2.2.1 x (Metric.ball_subset_ball (le_trans hrPt_le (min_le_right _ _)) hx)).1, hTrunc M _ l]
      simp [hl]
  refine ⟨hAnC, fun l hl m hm => ?_⟩
  have hmem := hCalc.2.2.2.2.1 4 Finset.univ U4 hU4 _ (by omega : d + 1 ≤ d + 3) (hInd M le_rfl l hl)
  have hit0 := hCalc.2.2.2.2.2.2 4 Finset.univ U4 hU4 d _ hmem 0 (Metric.mem_ball_self hrPt') (fun _ _ => rfl) m hm
  have hev : (fun x : Point => jetCoeff M (C₁.density x) l - jetCoeff M (C₂.density x) l) =ᶠ[𝓝 (0 : Point)]
      (fun x => ampTaylorCoeff (fun ε => R₁.lift.density ε x - R₂.lift.density ε x) l) := by
    filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hrPt')] with x hx
    have hxU4 : d3bPointEquiv.symm x ∈ U4 := by rw [Metric.mem_ball, dist_zero_right, d3bPointEquiv.symm.norm_map]; simpa [Metric.mem_ball] using hx
    have hxPt : x ∈ ball (0 : MPt) rPt := Metric.ball_subset_ball hrPt'_le hx
    rw [(hSR₁.2.2.1.2.2.2.1 x (Metric.ball_subset_ball (le_trans hrPt_le (min_le_left _ _)) hxPt)).1,
      (hSR₂.2.2.1.2.2.2.1 x (Metric.ball_subset_ball (le_trans hrPt_le (min_le_right _ _)) hxPt)).1,
      hTrunc M _ l, hTrunc M _ l]
    simp only [hl, ↓reduceIte]
    have hA1 := d3b_an_slice_fst (hD1An (0, d3bPointEquiv.symm x) ⟨Metric.mem_ball_self hrε', hxU4⟩)
    have hA2 := d3b_an_slice_fst (hD2An (0, d3bPointEquiv.symm x) ⟨Metric.mem_ball_self hrε', hxU4⟩)
    simpa using (d3b_ampTaylorCoeff_sub_lin hTrunc hRing hBasic hA1 hA2 l).symm
  have hcomp : iteratedFDeriv ℂ m (fun x : Point => jetCoeff M (C₁.density x) l - jetCoeff M (C₂.density x) l) 0 = 0 := by
    rw [(hev.iteratedFDeriv ℂ m).eq_of_nhds]
    have hrew : (fun x : Point => ampTaylorCoeff (fun ε => R₁.lift.density ε x - R₂.lift.density ε x) l) =
        (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => R₁.lift.density ε (d3bPointEquiv y) -
          R₂.lift.density ε (d3bPointEquiv y)) l) ∘ d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
      funext x; simp
    rw [hrew, d3b_iteratedFDeriv_comp_clm d3bPointEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
      (by simpa [map_zero] using d3b_ideal_analytic hCalc hId hU4 hmem 0 (Metric.mem_ball_self hrPt')) m]
    have hhit' : iteratedFDeriv ℂ m (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε => R₁.lift.density ε (d3bPointEquiv y) -
        R₂.lift.density ε (d3bPointEquiv y)) l) 0 = 0 := hit0
    rw [map_zero, hhit']; ext v; simp [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hsub := iteratedFDeriv_sub_apply ((hAnC l hl).1.contDiffAt.of_le le_top) ((hAnC l hl).2.contDiffAt.of_le le_top) (i := m)
  exact sub_eq_zero.mp (hsub.symm.trans hcomp)



theorem S_5_9_stage_density_prefix_v1_v1
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hEng : T_5_9_jet_ode_implicit_prefix_v1)
    (hId : T_5_ideal_calculus)
    (hSD : T_6_jet_coeff_spatial_deriv)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hRing : T_6_jet_trunc_ring_hom)
    (hBasic : T_5_jet_coeff_basic) :
    T_5_9_stage_density_prefix_v1 :=
  d3b_clause3_aux_einstein_to_density hCalc hEng hId hSD hTrunc hRing hBasic

end ProjectiveTwistorEinsteinGerms.Cards

end
