module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_first_lift_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_poisson_ideal_filtration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normal_ideal_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_local_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_ray_moore_penrose
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_amp_coeff_circle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_factorial_iff_exp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_encoder_supported
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Proof of Block I-D Card D3a (`T_5_9_first_lift_prefix_v1`)

Proves all 4 clauses without any Cartan `W` or `Closed.C_*` dependencies:
1. Radial-scaling `HasSum` tail via 1D Cauchy circle estimates along lines `t ↦ x₀ + t • v` and
   mixed-partial polarization.
2. S-4 `P.liftCorrection` `HasSum` tail by exact radial homogeneity `t ^ (r + 3)` of
   `appendixCGuardedReadFixedLift` + Clause (1).
3. `p59FirstLiftLog` finite prefix by applying Clause (1) to `residueEncoderPlus` and
   `derivedDualClass` on a common `cechOverlapDomain` and pulling back along `p59AmbientSpinFoot`.
4. `generationPointFromLog` filtration via Eq. (37) (`T_5_9_poisson_ideal_filtration_v1`) and
   pullback along `k5Transition`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude MvPolynomial Metric Set Filter
open scoped NNReal Topology BigOperators

/-! ## Section 0: Shared analytic & `k5PD` permutation helpers -/

private theorem p59_d3a_ideal_zero {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)}
    (hU : IsOpen U) (m : ℕ) : (fun _ : Fin p → ℂ => (0 : ℂ)) ∈ k5LocIdeal S U m := by
  intro x hx
  refine ⟨U, hU, hx, Subset.rfl, ?_⟩
  induction m with
  | zero => exact analyticOnNhd_const
  | succ k ih => exact ⟨fun _ _ => 0, fun _ _ => ih, fun _ _ => by simp⟩

private theorem p59_d3a_ideal_finset_sum (hId : T_5_ideal_calculus)
    {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} (hU : IsOpen U) (m : ℕ)
    {ι : Type*} (s : Finset ι) (F : ι → (Fin p → ℂ) → ℂ)
    (hF : ∀ t ∈ s, F t ∈ k5LocIdeal S U m) :
    (fun x => ∑ t ∈ s, F t x) ∈ k5LocIdeal S U m := by
  classical
  obtain ⟨_, _, addSub, _, _, _, _, _, _, congr, _, _⟩ := hId p S U hU
  induction s using Finset.induction with
  | empty => simpa using p59_d3a_ideal_zero hU m
  | @insert t s' ht ih =>
    exact congr m _ _
      (addSub m _ _ (hF t (Finset.mem_insert_self t s'))
        (ih fun u hu => hF u (Finset.mem_insert_of_mem hu))).1
      fun _ _ => by simp [Finset.sum_insert ht]

private theorem p59_d3a_an_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {f g : E → F}
    (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun v => f v + g v) u :=
  (hf.add hg).congr (Eventually.of_forall fun _ => rfl)

private theorem p59_d3a_an_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {f g : E → F}
    (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun v => f v - g v) u :=
  (hf.sub hg).congr (Eventually.of_forall fun _ => rfl)

private theorem p59_d3a_an_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E} {f g : E → ℂ} (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun v => f v * g v) u :=
  (hf.mul hg).congr (Eventually.of_forall fun _ => rfl)

private theorem p59_d3a_an_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {u : E} {c : E → ℂ} {f : E → F}
    (hc : AnalyticAt ℂ c u) (hf : AnalyticAt ℂ f u) :
    AnalyticAt ℂ (fun v => c v • f v) u :=
  (hc.smul hf).congr (Eventually.of_forall fun _ => rfl)

private theorem p59_d3a_an_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {u : E} {f : E → F} {g : F → G} (hg : AnalyticAt ℂ g (f u)) (hf : AnalyticAt ℂ f u) :
    AnalyticAt ℂ (fun v => g (f v)) u :=
  (hg.comp hf).congr (Eventually.of_forall fun _ => rfl)

private theorem p59_d3a_an_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E} {f : E → ℂ} (hf : AnalyticAt ℂ f u) :
    AnalyticAt ℂ (fun v => -f v) u :=
  hf.neg.congr (Eventually.of_forall fun _ => rfl)

private theorem p59_d3a_an_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E} {f : E → ℂ} (hf : AnalyticAt ℂ f u) (h0 : f u ≠ 0) :
    AnalyticAt ℂ (fun v => (f v)⁻¹) u :=
  (hf.inv h0).congr (Eventually.of_forall fun _ => rfl)

private theorem p59_d3a_an_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E} {f g : E → ℂ} (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) (h0 : g u ≠ 0) :
    AnalyticAt ℂ (fun v => f v / g v) u :=
  (hf.div hg h0).congr (Eventually.of_forall fun _ => rfl)

private theorem p59_d3a_an_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} {u : E} (s : Finset ι) (f : ι → E → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) u) :
    AnalyticAt ℂ (fun v => ∏ i ∈ s, f i v) u := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (analyticAt_const (v := (1 : ℂ)))
  | @insert a t ha ih =>
    refine (p59_d3a_an_mul (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))).congr (Eventually.of_forall fun v => ?_)
    simp [Finset.prod_insert ha]

private theorem p59_d3a_an_proj {m : ℕ} (i : Fin m) (x : Fin m → ℂ) :
    AnalyticAt ℂ (fun y : Fin m → ℂ => y i) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt x).congr
    (Eventually.of_forall fun _ => rfl)

private theorem p59_d3a_an_finset_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {ι : Type*} {u : E} (s : Finset ι)
    (f : ι → E → F) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) u) :
    AnalyticAt ℂ (fun v => ∑ i ∈ s, f i v) u := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (analyticAt_const (v := (0 : F)))
  | @insert a t ha ih =>
    refine (p59_d3a_an_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))).congr (Eventually.of_forall fun v => ?_)
    simp [Finset.sum_insert ha]

private theorem p59_d3a_an_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {u : E} {f : E → Fin m → ℂ} (hf : ∀ i : Fin m, AnalyticAt ℂ (fun v => f v i) u) :
    AnalyticAt ℂ f u := by
  refine (p59_d3a_an_finset_sum Finset.univ
    (fun i v => f v i • Pi.single (M := fun _ : Fin m => ℂ) i (1 : ℂ))
    fun i _ => p59_d3a_an_smul (hf i) analyticAt_const).congr (Eventually.of_forall fun v => ?_)
  funext j
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

private theorem p59_d3a_k5PD_comm {p : ℕ} {U : Set (Fin p → ℂ)}
    {f : (Fin p → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) (i j : Fin p) {x : Fin p → ℂ} (hx : x ∈ U) :
    k5PD i (k5PD j f) x = k5PD j (k5PD i f) x := by
  have hsym := (hf x hx).contDiffAt (n := (⊤ : WithTop ℕ∞)) |>.isSymmSndFDerivAt (by simp)
  have hpair : ∀ (a b : Fin p), k5PD a (k5PD b f) x =
      fderiv ℂ (fderiv ℂ f) x (Pi.single (M := fun _ : Fin p => ℂ) a (1 : ℂ))
        (Pi.single (M := fun _ : Fin p => ℂ) b (1 : ℂ)) := by
    intro a b
    have hcomp := (ContinuousLinearMap.apply ℂ ℂ
      (Pi.single (M := fun _ : Fin p => ℂ) b (1 : ℂ))).hasFDerivAt.comp x
      (hf x hx).fderiv.differentiableAt.hasFDerivAt
    exact congrArg (fun L : (Fin p → ℂ) →L[ℂ] ℂ =>
      L (Pi.single (M := fun _ : Fin p => ℂ) a (1 : ℂ))) hcomp.fderiv
  rw [hpair i j, hpair j i]
  exact hsym.eq _ _

private theorem p59_d3a_foldr_k5PD_analytic {p : ℕ} {U : Set (Fin p → ℂ)}
    (ls : List (Fin p)) : ∀ {f : (Fin p → ℂ) → ℂ}, AnalyticOnNhd ℂ f U →
      AnalyticOnNhd ℂ (ls.foldr k5PD f) U := by
  induction ls with
  | nil => intro f hf; exact hf
  | cons i rest ih =>
    intro f hf x hx
    exact ((ContinuousLinearMap.apply ℂ ℂ
      (Pi.single (M := fun _ : Fin p => ℂ) i (1 : ℂ))).analyticAt _).comp (ih hf x hx).fderiv

private theorem p59_d3a_foldr_k5PD_congr {p : ℕ} {U : Set (Fin p → ℂ)} (hU : IsOpen U)
    (ls : List (Fin p)) : ∀ {f g : (Fin p → ℂ) → ℂ}, Set.EqOn f g U →
      ∀ x ∈ U, ls.foldr k5PD f x = ls.foldr k5PD g x := by
  induction ls with
  | nil => intro _ _ h x hx; exact h hx
  | cons i rest ih =>
    intro f g h x hx
    have hEq : Set.EqOn (rest.foldr k5PD f) (rest.foldr k5PD g) U := fun y hy => ih h y hy
    exact congrArg (fun T : (Fin p → ℂ) →L[ℂ] ℂ => T (Pi.single (M := fun _ : Fin p => ℂ) i (1 : ℂ)))
      (hEq.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq

private theorem p59_d3a_foldr_k5PD_perm {p : ℕ} {U : Set (Fin p → ℂ)} (hU : IsOpen U)
    {l₁ l₂ : List (Fin p)} (hp : l₁.Perm l₂) :
    ∀ {f : (Fin p → ℂ) → ℂ}, AnalyticOnNhd ℂ f U →
      ∀ x ∈ U, l₁.foldr k5PD f x = l₂.foldr k5PD f x := by
  induction hp with
  | nil => intro _ _ _ _; rfl
  | cons a _ ih =>
    intro f hf x hx
    have hEq : Set.EqOn (_ ) (_) U := fun y hy => ih hf y hy
    exact congrArg (fun T : (Fin p → ℂ) →L[ℂ] ℂ => T (Pi.single (M := fun _ : Fin p => ℂ) a (1 : ℂ)))
      (hEq.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq
  | swap a b rest =>
    intro f hf x hx
    exact p59_d3a_k5PD_comm (p59_d3a_foldr_k5PD_analytic rest hf) b a hx
  | trans _ _ ih1 ih2 =>
    intro f hf x hx
    exact (ih1 hf x hx).trans (ih2 hf x hx)

private theorem p59_d3a_fixed_pullback
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hId : T_5_ideal_calculus)
    {p q : ℕ} {S : Finset (Fin p)} {T : Finset (Fin q)} (m : ℕ) :
    ∀ {U : Set (Fin p → ℂ)} {V : Set (Fin q → ℂ)} {φ₀ : (Fin p → ℂ) → (Fin q → ℂ)}
      (f : (Fin q → ℂ) → ℂ),
      IsOpen U → IsOpen V →
      (∀ j, AnalyticOnNhd ℂ (fun x => φ₀ x j) U) →
      MapsTo φ₀ U V →
      (∀ x ∈ U, (∀ i ∈ S, x i = 0) → ∀ j ∈ T, φ₀ x j = 0) →
      f ∈ k5LocIdeal T V m →
      (fun x => f (φ₀ x)) ∈ k5LocIdeal S U m := by
  induction m with
  | zero =>
    intro U V φ₀ f hU hV hφ hMaps _ hf
    have hφ_an : AnalyticOnNhd ℂ φ₀ U := fun x hx => p59_d3a_an_pi fun j => hφ j x hx
    have hf_an : AnalyticOnNhd ℂ f V := ((hId q T V hV).1 f).1 hf
    exact ((hId p S U hU).1 _).2 fun x hx => (hf_an (φ₀ x) (hMaps hx)).comp (hφ_an x hx)
  | succ m ih =>
    intro U V φ₀ f hU hV hφ hMaps hZero hf
    have hφ_an : AnalyticOnNhd ℂ φ₀ U := fun x hx => p59_d3a_an_pi fun j => hφ j x hx
    refine (hId p S U hU).2.2.2.2.2.2.2.2.2.2.2 (m + 1) _ fun x₀ hx₀ => ?_
    obtain ⟨W, hW_open, hφx₀, _, g, hg_gen, hdecomp⟩ := hf (φ₀ x₀) (hMaps hx₀)
    let W' : Set (Fin p → ℂ) := U ∩ φ₀ ⁻¹' W
    have hW'_open : IsOpen W' := hφ_an.continuousOn.isOpen_inter_preimage hU hW_open
    refine ⟨W', hW'_open, ⟨hx₀, hφx₀⟩, inter_subset_left, ?_⟩
    obtain ⟨_, _, _, mulW', _, _, _, _, _, congrW', _, _⟩ := hId p S W' hW'_open
    have hsum : (fun x => ∑ j ∈ T, φ₀ x j * g j (φ₀ x)) ∈ k5LocIdeal S W' (m + 1) := by
      refine p59_d3a_ideal_finset_sum hId hW'_open (m + 1) T _ fun j hj => ?_
      have hcoord : (fun x => φ₀ x j) ∈ k5LocIdeal S W' 1 := by
        refine (hCalc.1 p S W' hW'_open 1 (fun x => φ₀ x j) ((hφ j).mono inter_subset_left)).2
          fun x hx hxS L hL _ => ?_
        cases L with
        | nil => exact hZero x hx.1 hxS j hj
        | cons _ _ => simp at hL
      have hgj : (fun x => g j (φ₀ x)) ∈ k5LocIdeal S W' m :=
        ih (g j) hW'_open hW_open (fun k => (hφ k).mono inter_subset_left) (fun _ hx => hx.2)
          (fun x hx => hZero x hx.1) (fun y hy => ⟨W, hW_open, hy, Subset.rfl, hg_gen j hj⟩)
      exact congrW' (m + 1) _ _ (add_comm m 1 ▸ mulW' 1 m _ _ hcoord hgj) fun _ _ => rfl
    exact congrW' (m + 1) _ _ hsum fun x hx => (hdecomp hx.2).symm

/-! ## Section 1: Clause 1 (Radial-scaling `HasSum` tail lemma) -/

private theorem p59_d3a_iteratedDeriv_scale (k : ℕ) (c : ℂ) :
    ∀ (g : ℂ → ℂ) (s : ℂ),
      iteratedDeriv k (fun t => g (t * c)) s = c ^ k * iteratedDeriv k g (s * c) := by
  induction k with
  | zero => intro g s; simp
  | succ k ih =>
    intro g s
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun t => g (t * c)) = fun t => c ^ k * iteratedDeriv k g (t * c) :=
      funext fun t => ih g t
    rw [hfun]
    have h1 : deriv (fun t => c ^ k * iteratedDeriv k g (t * c)) s =
        c ^ k * deriv (fun t => iteratedDeriv k g (t * c)) s := deriv_const_mul_field (c ^ k)
    rw [h1]
    have hcomp : deriv (fun t => iteratedDeriv k g (t * c)) s =
        c * deriv (iteratedDeriv k g) (s * c) := by
      have hr : (fun t => iteratedDeriv k g (t * c)) = fun t => iteratedDeriv k g (c * t) :=
        funext fun t => by rw [mul_comm]
      rw [hr, deriv_comp_mul_left c (iteratedDeriv k g) s, smul_eq_mul, mul_comm s c]
    rw [hcomp, pow_succ]; ring

private theorem p59_d3a_iteratedDeriv_line {p : ℕ} {U : Set (Fin p → ℂ)} (hU : IsOpen U)
    (n : ℕ) :
    ∀ {G : (Fin p → ℂ) → ℂ}, AnalyticOnNhd ℂ G U →
      ∀ x ∈ U, ∀ v : Fin p → ℂ,
        iteratedDeriv n (fun t : ℂ => G (x + t • v)) 0 =
          ∑ f : Fin n → Fin p, (∏ j : Fin n, v (f j)) * (List.ofFn f).foldr k5PD G x := by
  induction n with
  | zero =>
    intro G _ x _ _
    simp
  | succ n ih =>
    intro G hG x hx v
    rw [iteratedDeriv_succ']
    have hcont : ContinuousAt (fun t : ℂ => x + t • v) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hev : (deriv fun t : ℂ => G (x + t • v)) =ᶠ[𝓝 (0 : ℂ)]
        fun t => ∑ a : Fin p, v a * k5PD a G (x + t • v) := by
      filter_upwards [hcont.eventually (hU.mem_nhds (by simpa using hx))] with t ht
      have hline : HasDerivAt (fun s : ℂ => x + s • v) v t := by
        have h := (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)
        rw [zero_add, one_smul] at h
        exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have hd : HasDerivAt (fun s : ℂ => G (x + s • v)) ((fderiv ℂ G (x + t • v)) v) t := by
        have hc := (hG (x + t • v) ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t hline
        exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      rw [hd.deriv]
      have hv_dec : v = ∑ a : Fin p, v a • Pi.single (M := fun _ : Fin p => ℂ) a (1 : ℂ) := by
        funext i; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      conv_lhs => arg 2; rw [hv_dec]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul]; rfl
    rw [hev.iteratedDeriv_eq]
    have hGsum_an : AnalyticOnNhd ℂ (fun y => ∑ a : Fin p, v a * k5PD a G y) U := fun y hy =>
      p59_d3a_an_finset_sum Finset.univ _ fun a _ =>
        p59_d3a_an_mul analyticAt_const (p59_d3a_foldr_k5PD_analytic [a] hG y hy)
    rw [ih hGsum_an x hx v]
    have hlin_foldr : ∀ (ls : List (Fin p)) (y : Fin p → ℂ), y ∈ U →
        ls.foldr k5PD (fun z => ∑ a : Fin p, v a * k5PD a G z) y =
          ∑ a : Fin p, v a * ls.foldr k5PD (k5PD a G) y := by
      intro ls
      induction ls with
      | nil => intro y _; rfl
      | cons j rest ihr =>
        intro y hy
        have hEq : Set.EqOn (rest.foldr k5PD (fun z => ∑ a : Fin p, v a * k5PD a G z))
            (fun z => ∑ a : Fin p, v a * rest.foldr k5PD (k5PD a G) z) U := fun z hz => ihr z hz
        have h1 := congrArg (fun T : (Fin p → ℂ) →L[ℂ] ℂ => T (Pi.single (M := fun _ : Fin p => ℂ) j (1 : ℂ)))
          (hEq.eventuallyEq_of_mem (hU.mem_nhds hy)).fderiv_eq
        have hdiff : ∀ a : Fin p, HasFDerivAt (fun z => v a * rest.foldr k5PD (k5PD a G) z)
            (v a • fderiv ℂ (rest.foldr k5PD (k5PD a G)) y) y := fun a =>
          (p59_d3a_foldr_k5PD_analytic rest (p59_d3a_foldr_k5PD_analytic [a] hG) y hy).differentiableAt.hasFDerivAt.const_mul _
        change fderiv ℂ _ y (Pi.single j 1) = _
        rw [h1, (HasFDerivAt.fun_sum fun a _ => hdiff a).fderiv, sum_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_apply, smul_eq_mul]; rfl
    have hstep : ∑ f : Fin n → Fin p, (∏ j : Fin n, v (f j)) *
          (List.ofFn f).foldr k5PD (fun z => ∑ a : Fin p, v a * k5PD a G z) x =
        ∑ f : Fin n → Fin p, ∑ a : Fin p,
          (v a * ∏ j : Fin n, v (f j)) * ((List.ofFn f).foldr k5PD (k5PD a G) x) := by
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hlin_foldr (List.ofFn f) x hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hstep, Finset.sum_comm]
    -- Reindex `(a, f) : Fin p × (Fin n → Fin p)` via `Fin.cons` to `Fin (n + 1) → Fin p`
    let e : (Fin p × (Fin n → Fin p)) ≃ (Fin (n + 1) → Fin p) :=
      (Fin.consEquiv (fun _ : Fin (n + 1) => Fin p))
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun af _ => ?_
    rcases af with ⟨a, f⟩
    have hprod : (∏ j : Fin (n + 1), v (Fin.cons (α := fun _ => Fin p) a f j)) = v a * ∏ j : Fin n, v (f j) := by
      simpa only [Fin.cons_zero, Fin.cons_succ] using
        Fin.prod_univ_succ (fun j : Fin (n + 1) => v (Fin.cons (α := fun _ => Fin p) a f j))
    have hlist : (List.ofFn (Fin.cons a f)).foldr k5PD G x =
        (List.ofFn f).foldr k5PD (k5PD a G) x := by
      have hperm : (List.ofFn (Fin.cons a f)).Perm (List.ofFn f ++ [a]) := by
        rw [List.ofFn_succ]
        exact List.perm_append_singleton a (List.ofFn f) |>.symm
      rw [p59_d3a_foldr_k5PD_perm hU hperm hG x hx, List.foldr_append]
      rfl
    have he_val : e (a, f) = Fin.cons (α := fun _ => Fin p) a f := rfl
    rw [he_val, hprod, hlist]

private theorem p59_d3a_monomial_mixed_pd {k : ℕ} (ls : List (Fin k)) (hnd : ls.Nodup) :
    ∀ (f : Fin k → Fin k) (x : Fin k → ℂ),
      (∀ i ∈ ls, ¬ ∃ j : Fin k, f j = i) →
      ls.foldr k5PD (fun y : Fin k → ℂ => ∏ j : Fin k, y (f j)) x =
        if ls = [] then ∏ j : Fin k, x (f j) else 0 := by
  cases ls with
  | nil => intro f x _; simp
  | cons a rest =>
    intro f x hmiss
    have ha_miss : ∀ j : Fin k, f j ≠ a := fun j hj =>
      hmiss a List.mem_cons_self ⟨j, hj⟩
    have hconst : ∀ (y : Fin k → ℂ),
        (fun t : ℂ => ∏ j : Fin k, (y + t • Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ)) (f j)) =
          fun _ => ∏ j : Fin k, y (f j) := by
      intro y; funext t
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [ha_miss j]
    have hpd0 : ∀ y : Fin k → ℂ, k5PD a (fun z : Fin k → ℂ => ∏ j : Fin k, z (f j)) y = 0 := by
      intro y
      have hdiff : DifferentiableAt ℂ (fun z : Fin k → ℂ => ∏ j : Fin k, z (f j)) y :=
        (p59_d3a_an_finset_prod Finset.univ (fun j z => z (f j)) fun j _ =>
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) (f j)).analyticAt y).congr
            (Eventually.of_forall fun _ => rfl)).differentiableAt
      have hline : HasDerivAt (fun t : ℂ => y + t • Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ))
          (Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ)) 0 := by
        have h := (hasDerivAt_const (0 : ℂ) y).add ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ)))
        rw [zero_add, one_smul] at h
        exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have hd : HasDerivAt (fun t : ℂ => ∏ j : Fin k, (y + t • Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ)) (f j))
          (k5PD a (fun z : Fin k → ℂ => ∏ j : Fin k, z (f j)) y) 0 := by
        have hfd : HasFDerivAt (fun z : Fin k → ℂ => ∏ j : Fin k, z (f j))
            (fderiv ℂ (fun z : Fin k → ℂ => ∏ j : Fin k, z (f j)) y)
            (y + (0 : ℂ) • Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ)) := by
          simpa using hdiff.hasFDerivAt
        have hc := hfd.comp_hasDerivAt 0 hline
        exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have hd0 : deriv (fun t : ℂ => ∏ j : Fin k, (y + t • Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ)) (f j)) 0 = 0 := by
        rw [hconst y]; exact deriv_const 0 _
      have h1 : k5PD a (fun z : Fin k → ℂ => ∏ j : Fin k, z (f j)) y =
          deriv (fun t : ℂ => ∏ j : Fin k, (y + t • Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ)) (f j)) 0 :=
        hd.deriv.symm
      rw [h1, hd0]
    -- Use `p59_d3a_foldr_k5PD_perm` to push `a` to the right (innermost), then `hpd0` kills it!
    have hAn : AnalyticOnNhd ℂ (fun z : Fin k → ℂ => ∏ j : Fin k, z (f j)) Set.univ := by
      intro y _
      have hprod : ∀ s : Finset (Fin k), AnalyticAt ℂ (fun z : Fin k → ℂ => ∏ j ∈ s, z (f j)) y := by
        classical
        intro s; induction s using Finset.induction with
        | empty => simpa using (analyticAt_const (v := (1 : ℂ)))
        | @insert j t hj ih =>
          refine (p59_d3a_an_mul
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) (f j)).analyticAt y).congr
              (Eventually.of_forall fun _ => rfl)) ih).congr (Eventually.of_forall fun z => ?_)
          simp [Finset.prod_insert hj]
      exact hprod Finset.univ
    have hperm : (a :: rest).Perm (rest ++ [a]) := (List.perm_append_singleton a rest).symm
    rw [p59_d3a_foldr_k5PD_perm isOpen_univ hperm hAn x trivial, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil, reduceCtorEq, ↓reduceIte]
    have hz : Set.EqOn (k5PD a (fun z : Fin k → ℂ => ∏ j : Fin k, z (f j))) (fun _ => 0) Set.univ :=
      fun y _ => hpd0 y
    rw [p59_d3a_foldr_k5PD_congr isOpen_univ rest hz x trivial]
    clear hz hperm hAn hpd0 hconst ha_miss hmiss hnd
    induction rest generalizing x with
    | nil => rfl
    | cons b r' ihr =>
      have h0 : Set.EqOn (r'.foldr k5PD (fun _ : Fin k → ℂ => (0 : ℂ))) (fun _ => 0) Set.univ :=
        fun y _ => ihr y
      change fderiv ℂ (r'.foldr k5PD fun _ => (0 : ℂ)) x (Pi.single b 1) = 0
      rw [(h0.eventuallyEq_of_mem (isOpen_univ.mem_nhds trivial)).fderiv_eq,
        (hasFDerivAt_const (0 : ℂ) x).fderiv, zero_apply]

private theorem p59_d3a_prod_mixed_pd {k : ℕ} (ls : List (Fin k)) (hnd : ls.Nodup) :
    ∀ (s : Finset (Fin k)), (∀ i ∈ ls, i ∈ s) →
      ∀ x : Fin k → ℂ,
        ls.foldr k5PD (fun y : Fin k → ℂ => ∏ i ∈ s, y i) x =
          ∏ i ∈ s \ ls.toFinset, x i := by
  induction ls with
  | nil => intro s _ x; simp
  | cons a rest ih =>
    intro s hmem x
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    have ha_not : a ∉ rest := (List.nodup_cons.mp hnd).1
    have ha_s : a ∈ s := hmem a List.mem_cons_self
    have hrest_eq : Set.EqOn (rest.foldr k5PD (fun y : Fin k → ℂ => ∏ i ∈ s, y i))
        (fun y => ∏ i ∈ s \ rest.toFinset, y i) Set.univ :=
      fun y _ => ih hnd_r s (fun i hi => hmem i (List.mem_cons_of_mem _ hi)) y
    have h1 := congrArg (fun T : (Fin k → ℂ) →L[ℂ] ℂ => T (Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ)))
      (hrest_eq.eventuallyEq_of_mem (isOpen_univ.mem_nhds (Set.mem_univ x))).fderiv_eq
    change k5PD a (rest.foldr k5PD fun y => ∏ i ∈ s, y i) x = _
    have h2 : k5PD a (rest.foldr k5PD fun y => ∏ i ∈ s, y i) x =
        k5PD a (fun y => ∏ i ∈ s \ rest.toFinset, y i) x := h1
    rw [h2]
    have ha_rem : a ∈ s \ rest.toFinset := Finset.mem_sdiff.mpr ⟨ha_s, by simpa using ha_not⟩
    have hsplit : (fun y : Fin k → ℂ => ∏ i ∈ s \ rest.toFinset, y i) =
        fun y => y a * ∏ i ∈ (s \ rest.toFinset).erase a, y i := funext fun y =>
      (Finset.mul_prod_erase (s \ rest.toFinset) (fun i => y i) ha_rem).symm
    have herase : (s \ rest.toFinset).erase a = s \ (a :: rest).toFinset := by
      ext i; simp [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons]; tauto
    rw [hsplit, herase]
    have hrest_const : ∀ t : ℂ,
        ∏ i ∈ s \ (a :: rest).toFinset, (x + t • Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ)) i =
          ∏ i ∈ s \ (a :: rest).toFinset, x i := by
      intro t
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ a := by
        intro h; subst h; simp [Finset.mem_sdiff, List.toFinset_cons] at hi
      simp [hne]
    have hdiff : DifferentiableAt ℂ (fun y : Fin k → ℂ => y a * ∏ i ∈ s \ (a :: rest).toFinset, y i) x :=
      (p59_d3a_an_mul (p59_d3a_an_proj a x)
        (p59_d3a_an_finset_prod (s \ (a :: rest).toFinset) (fun i y => y i) fun i _ =>
          p59_d3a_an_proj i x)).differentiableAt
    have hline : HasDerivAt (fun t : ℂ => x + t • Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ))
        (Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ)) 0 := by
      have h := (hasDerivAt_const (0 : ℂ) x).add ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ)))
      rw [zero_add, one_smul] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hd : HasDerivAt (fun t : ℂ =>
        (x + t • Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ)) a *
          ∏ i ∈ s \ (a :: rest).toFinset, (x + t • Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ)) i)
        (k5PD a (fun y => y a * ∏ i ∈ s \ (a :: rest).toFinset, y i) x) 0 := by
      have hfd : HasFDerivAt (fun y : Fin k → ℂ => y a * ∏ i ∈ s \ (a :: rest).toFinset, y i)
          (fderiv ℂ (fun y : Fin k → ℂ => y a * ∏ i ∈ s \ (a :: rest).toFinset, y i) x)
          (x + (0 : ℂ) • Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ)) := by
        simpa using hdiff.hasFDerivAt
      have hc := hfd.comp_hasDerivAt 0 hline
      exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hline_fn : (fun t : ℂ =>
        (x + t • Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ)) a *
          ∏ i ∈ s \ (a :: rest).toFinset, (x + t • Pi.single (M := fun _ : Fin k => ℂ) a (1 : ℂ)) i) =
        fun t => (x a + t) * ∏ i ∈ s \ (a :: rest).toFinset, x i := by
      funext t; rw [hrest_const t]; simp
    have hd_val : deriv (fun t : ℂ => (x a + t) * ∏ i ∈ s \ (a :: rest).toFinset, x i) 0 =
        ∏ i ∈ s \ (a :: rest).toFinset, x i := by
      have h : HasDerivAt (fun t : ℂ => (x a + t) * ∏ i ∈ s \ (a :: rest).toFinset, x i)
          ((0 + 1) * ∏ i ∈ s \ (a :: rest).toFinset, x i) 0 :=
        (((hasDerivAt_const (0 : ℂ) (x a)).add (hasDerivAt_id (0 : ℂ))).mul_const
          (∏ i ∈ s \ (a :: rest).toFinset, x i)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      rw [zero_add, one_mul] at h
      exact h.deriv
    have h3 : k5PD a (fun y => y a * ∏ i ∈ s \ (a :: rest).toFinset, y i) x =
        deriv (fun t : ℂ => (x a + t) * ∏ i ∈ s \ (a :: rest).toFinset, x i) 0 := by
      rw [← hline_fn]; exact hd.deriv.symm
    rw [h3, hd_val]

private theorem p59_d3a_clause1_radial_hasSum
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hCirc : T_6_jet_amp_coeff_circle)
    {p : ℕ} {S : Finset (Fin p)} {U : Set (Fin p → ℂ)} (hU : IsOpen U)
    {m : ℕ} {F : (Fin p → ℂ) → ℂ} {f : ℕ → (Fin p → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F U)
    (hSum : ∀ x ∈ U, HasSum (fun n => f n x) (F x))
    (hZero : ∀ n < m, ∀ x ∈ U, f n x = 0)
    (hScale : ∀ n, ∀ x ∈ U, ∀ t : ℂ, (fun i => if i ∈ S then t * x i else x i) ∈ U →
      f n (fun i => if i ∈ S then t * x i else x i) = t ^ n * f n x) :
    F ∈ k5LocIdeal S U m := by
  refine (hCalc.1 p S U hU m F hF).2 fun x₀ hx₀ hx₀S ls hlen hlsS => ?_
  -- Step 1: 1D radial vanishing along every `v` supported in `S`
  have h1d : ∀ v : Fin p → ℂ, (∀ i ∉ S, v i = 0) → ∀ k < m,
      iteratedDeriv k (fun t : ℂ => F (x₀ + t • v)) 0 = 0 := by
    intro v hv k hkm
    have hcont : ContinuousAt (fun t : ℂ => x₀ + t • v) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hcont.eventually (hU.mem_nhds (by simpa using hx₀)))
    let t₀ : ℝ := r₀ / 2
    have ht₀ : 0 < t₀ := by positivity
    have ht₀_lt : t₀ < r₀ := by dsimp [t₀]; linarith
    let x₁ : Fin p → ℂ := x₀ + (t₀ : ℂ) • v
    have hx₁ : x₁ ∈ U := hball (t₀ : ℂ) (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht₀.le]; exact ht₀_lt)
    have hscale_pt : ∀ s : ℂ, (fun i => if i ∈ S then s * x₁ i else x₁ i) = x₀ + (s * (t₀ : ℂ)) • v := by
      intro s; funext i
      by_cases hi : i ∈ S
      · simp [hi, x₁, hx₀S i hi, mul_assoc]
      · simp [hi, x₁, hv i hi]
    -- Terms `f n x₁` tend to 0, hence are bounded by some `M ≥ 0`
    have hLim0 : Tendsto (fun n => f n x₁) atTop (𝓝 0) := (hSum x₁ hx₁).summable.tendsto_atTop_zero
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hLim0) 1 zero_lt_one
    let M : ℝ := 1 + ∑ n ∈ Finset.range N₀, ‖f n x₁‖
    have hM_nn : 0 ≤ M := by
      dsimp [M]
      exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hM_bd : ∀ n : ℕ, ‖f n x₁‖ ≤ M := by
      intro n
      by_cases hn : n < N₀
      · have hle : ‖f n x₁‖ ≤ ∑ j ∈ Finset.range N₀, ‖f j x₁‖ :=
          Finset.single_le_sum (f := fun j => ‖f j x₁‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hn)
        dsimp [M]; linarith
      · have h1 : ‖f n x₁‖ < 1 := by
          simpa [dist_zero_right] using hN₀ n (not_lt.mp hn)
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N₀, ‖f j x₁‖ :=
          Finset.sum_nonneg fun _ _ => norm_nonneg _
        dsimp [M]; linarith
    let g : ℂ → ℂ := fun s => F (x₀ + (s * (t₀ : ℂ)) • v)
    have hg_an : AnalyticOnNhd ℂ g (ball 0 1) := by
      intro s hs
      have hs_mem : x₀ + (s * (t₀ : ℂ)) • v ∈ U := by
        apply hball
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀.le]
        have hs1 : ‖s‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hs
        nlinarith
      have harg : AnalyticAt ℂ (fun z : ℂ => x₀ + (z * (t₀ : ℂ)) • v) s :=
        p59_d3a_an_add analyticAt_const (p59_d3a_an_smul (p59_d3a_an_mul analyticAt_id analyticAt_const) analyticAt_const)
      exact p59_d3a_an_comp (g := F) (hF _ hs_mem) harg
    have hg_bd : ∀ s ∈ closedBall (0 : ℂ) (1 / 2), ‖g s‖ ≤ ‖s‖ ^ m * (2 * M) := by
      intro s hs
      have hs_half : ‖s‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hs
      have hs_mem : x₀ + (s * (t₀ : ℂ)) • v ∈ U := by
        apply hball
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀.le]
        nlinarith
      have hS1 : HasSum (fun n => s ^ n * f n x₁) (g s) := by
        have h := hSum (x₀ + (s * (t₀ : ℂ)) • v) hs_mem
        have hterm : (fun n => f n (x₀ + (s * (t₀ : ℂ)) • v)) = fun n => s ^ n * f n x₁ := by
          funext n
          rw [← hscale_pt s]
          exact hScale n x₁ hx₁ s (by rw [hscale_pt s]; exact hs_mem)
        rwa [hterm] at h
      have hS2 : HasSum (fun n => s ^ (n + m) * f (n + m) x₁) (g s) := by
        have hpref : ∑ n ∈ Finset.range m, s ^ n * f n x₁ = 0 :=
          Finset.sum_eq_zero fun n hn => by rw [hZero n (Finset.mem_range.mp hn) x₁ hx₁, mul_zero]
        have hsh := (hasSum_nat_add_iff' (f := fun n => s ^ n * f n x₁) m).mpr hS1
        simpa [hpref] using hsh
      have hdom_sum : Summable (fun n : ℕ => ‖s‖ ^ m * (M * (1 / 2 : ℝ) ^ n)) :=
        ((summable_geometric_two).mul_left M).mul_left (‖s‖ ^ m)
      have hdom : ∀ n, ‖s ^ (n + m) * f (n + m) x₁‖ ≤ ‖s‖ ^ m * (M * (1 / 2 : ℝ) ^ n) := by
        intro n
        rw [norm_mul, norm_pow, pow_add]
        have hpow : ‖s‖ ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg s) hs_half n
        calc ‖s‖ ^ n * ‖s‖ ^ m * ‖f (n + m) x₁‖
            ≤ (1 / 2 : ℝ) ^ n * ‖s‖ ^ m * M :=
              mul_le_mul (mul_le_mul_of_nonneg_right hpow (by positivity)) (hM_bd (n + m)) (norm_nonneg _) (by positivity)
          _ = ‖s‖ ^ m * (M * (1 / 2 : ℝ) ^ n) := by ring
      have hnorm_sum : Summable (fun n => ‖s ^ (n + m) * f (n + m) x₁‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hdom_sum
      calc ‖g s‖ = ‖∑' n, s ^ (n + m) * f (n + m) x₁‖ := by rw [hS2.tsum_eq]
        _ ≤ ∑' n, ‖s ^ (n + m) * f (n + m) x₁‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' n, ‖s‖ ^ m * (M * (1 / 2 : ℝ) ^ n) := hnorm_sum.tsum_le_tsum hdom hdom_sum
        _ = ‖s‖ ^ m * (M * ∑' n : ℕ, (1 / 2 : ℝ) ^ n) := by rw [tsum_mul_left, tsum_mul_left]
        _ = ‖s‖ ^ m * (2 * M) := by rw [tsum_geometric_two]; ring
    -- Cauchy circle integral bound on `|s| = ρ` for all `0 < ρ ≤ 1 / 2`
    have hcoeff0 : ampTaylorCoeff g k = 0 := by
      by_contra hne
      have hpos : 0 < ‖ampTaylorCoeff g k‖ := norm_pos_iff.mpr hne
      let ρ : ℝ := min (1 / 2) (‖ampTaylorCoeff g k‖ / (4 * M + 1))
      have hρ : 0 < ρ := lt_min (by norm_num) (div_pos hpos (by linarith))
      have hρ_half : ρ ≤ 1 / 2 := min_le_left _ _
      have hρ_lt1 : ρ < 1 := hρ_half.trans_lt (by norm_num)
      have hdiff : DifferentiableOn ℂ g (closedBall 0 ρ) := fun z hz =>
        (hg_an z (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hρ_lt1))).differentiableAt.differentiableWithinAt
      have hci := hCirc g ρ hρ hdiff k
      have hnorm : ∀ z ∈ sphere (0 : ℂ) ρ,
          ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (z ^ (k + 1))⁻¹) * g z‖ ≤
            (2 * Real.pi * ρ)⁻¹ * (ρ * (2 * M)) := by
        intro z hz
        have hzn : ‖z‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        have hz_cb : z ∈ closedBall (0 : ℂ) (1 / 2) := by
          rw [Metric.mem_closedBall, dist_zero_right, hzn]; exact hρ_half
        have hgz := hg_bd z hz_cb
        rw [hzn] at hgz
        have hpi : 0 < Real.pi := Real.pi_pos
        have hnorm_c : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
          rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg hpi.le, Complex.norm_I, mul_one]
        have hpow_le : ρ ^ m ≤ ρ ^ (k + 1) := pow_le_pow_of_le_one hρ.le hρ_lt1.le (Nat.succ_le_of_lt hkm)
        rw [norm_mul, norm_mul, hnorm_c, norm_inv, norm_pow, hzn]
        calc (2 * Real.pi)⁻¹ * (ρ ^ (k + 1))⁻¹ * ‖g z‖
            ≤ (2 * Real.pi)⁻¹ * (ρ ^ (k + 1))⁻¹ * (ρ ^ m * (2 * M)) :=
              mul_le_mul_of_nonneg_left hgz (by positivity)
          _ ≤ (2 * Real.pi)⁻¹ * (ρ ^ (k + 1))⁻¹ * (ρ ^ (k + 1) * (2 * M)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (by linarith)) (by positivity)
          _ = (2 * Real.pi * ρ)⁻¹ * (ρ * (2 * M)) := by
              have h1 : ρ ^ (k + 1) ≠ 0 := pow_ne_zero _ hρ.ne'
              have h2 : (2 * Real.pi) ≠ 0 := by positivity
              field_simp [h1, h2, hρ.ne']
      have hint := circleIntegral.norm_integral_le_of_norm_le_const hρ.le hnorm
      have hle : ‖ampTaylorCoeff g k‖ ≤ ρ * (2 * M) := by
        rw [hci]
        calc ‖circleIntegral _ 0 ρ‖
            ≤ 2 * Real.pi * ρ * ((2 * Real.pi * ρ)⁻¹ * (ρ * (2 * M))) := hint
          _ = ρ * (2 * M) := by
              have h2 : 2 * Real.pi * ρ ≠ 0 := by positivity
              field_simp [h2]
      have hρ_le : ρ ≤ ‖ampTaylorCoeff g k‖ / (4 * M + 1) := min_le_right _ _
      have hbd2 : ρ * (2 * M) ≤ (‖ampTaylorCoeff g k‖ / (4 * M + 1)) * (2 * M) :=
        mul_le_mul_of_nonneg_right hρ_le (by linarith)
      have hlt : (‖ampTaylorCoeff g k‖ / (4 * M + 1)) * (2 * M) < ‖ampTaylorCoeff g k‖ := by
        have hden : 0 < 4 * M + 1 := by linarith
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith
      linarith
    have hit0 : iteratedDeriv k g 0 = 0 := by
      simp only [ampTaylorCoeff, smul_eq_mul] at hcoeff0
      exact (mul_eq_zero.mp hcoeff0).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
    have hsc := p59_d3a_iteratedDeriv_scale k (t₀ : ℂ) (fun t => F (x₀ + t • v)) 0
    have hg_eq : (fun t : ℂ => F (x₀ + (t * (t₀ : ℂ)) • v)) = g := rfl
    rw [hg_eq, hit0, zero_mul] at hsc
    have ht₀_ne : (t₀ : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr ht₀.ne')
    exact (mul_eq_zero.mp hsc.symm).resolve_left ht₀_ne
  -- Step 2: Mixed-partial polarization to extract `ls.foldr k5PD F x₀ = 0`
  let k : ℕ := ls.length
  let idx : Fin k → Fin p := fun r => ls.get r
  have hofFn : List.ofFn idx = ls := List.ofFn_get ls
  rw [← hofFn]
  have hP0 : ∀ c : Fin k → ℂ,
      ∑ σ : Fin k → Fin k, (∏ j : Fin k, c (σ j)) * (List.ofFn (idx ∘ σ)).foldr k5PD F x₀ = 0 := by
    intro c
    let v : Fin p → ℂ := ∑ r : Fin k, c r • Pi.single (M := fun _ : Fin p => ℂ) (idx r) (1 : ℂ)
    have hvS : ∀ i ∉ S, v i = 0 := by
      intro i hi
      dsimp only [v]
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hrS : idx r ∈ S := hlsS (idx r) (List.get_mem ls r)
      have hne : i ≠ idx r := fun h => hi (h ▸ hrS)
      simp [hne]
    have hvan := h1d v hvS k hlen
    rw [p59_d3a_iteratedDeriv_line hU k hF x₀ hx₀ v] at hvan
    have hprod_exp : ∀ f : Fin k → Fin p,
        ∏ j : Fin k, v (f j) = ∑ σ : Fin k → Fin k, ∏ j : Fin k,
          (if f j = idx (σ j) then c (σ j) else 0) := by
      intro f
      have hterm : ∀ j : Fin k, v (f j) = ∑ r : Fin k, (if f j = idx r then c r else 0) := by
        intro j; dsimp only [v]; rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun r _ => by simp [Pi.single_apply]
      simp_rw [hterm]
      exact Fintype.prod_sum fun j r => if f j = idx r then c r else 0
    have hrew : ∑ f : Fin k → Fin p, (∏ j : Fin k, v (f j)) * (List.ofFn f).foldr k5PD F x₀ =
        ∑ σ : Fin k → Fin k, (∏ j : Fin k, c (σ j)) * (List.ofFn (idx ∘ σ)).foldr k5PD F x₀ := by
      simp_rw [hprod_exp, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single (idx ∘ σ)]
      · simp
      · intro f _ hne
        have hex : ∃ j : Fin k, f j ≠ idx (σ j) := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨j, hj⟩ := hex
        have hzero : ∏ i : Fin k, (if f i = idx (σ i) then c (σ i) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
        rw [hzero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hrew]; exact hvan
  -- Differentiate `P(c) = 0` along `List.ofFn (id : Fin k → Fin k)` at `0`!
  let allIdx : List (Fin k) := List.ofFn id
  have hall_nd : allIdx.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have hP_zero : Set.EqOn
      (fun c : Fin k → ℂ => ∑ σ : Fin k → Fin k, (∏ j : Fin k, c (σ j)) * (List.ofFn (idx ∘ σ)).foldr k5PD F x₀)
      (fun _ => 0) Set.univ := fun c _ => hP0 c
  have hdiff_zero : allIdx.foldr k5PD
      (fun c : Fin k → ℂ => ∑ σ : Fin k → Fin k, (∏ j : Fin k, c (σ j)) * (List.ofFn (idx ∘ σ)).foldr k5PD F x₀) 0 = 0 := by
    rw [p59_d3a_foldr_k5PD_congr isOpen_univ allIdx hP_zero 0 trivial]
    clear hP_zero hP0
    have h0 : ∀ (l : List (Fin k)) (x : Fin k → ℂ), l.foldr k5PD (fun _ : Fin k → ℂ => (0 : ℂ)) x = 0 := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons j r ih =>
        intro x
        have hEq : Set.EqOn (r.foldr k5PD (fun _ : Fin k → ℂ => (0 : ℂ))) (fun _ => 0) Set.univ := fun y _ => ih y
        change fderiv ℂ _ x (Pi.single j 1) = 0
        rw [(hEq.eventuallyEq_of_mem (isOpen_univ.mem_nhds trivial)).fderiv_eq,
          (hasFDerivAt_const (0 : ℂ) x).fderiv, zero_apply]
    exact h0 allIdx 0
  have hdiff_lin : ∀ (l : List (Fin k)) (x : Fin k → ℂ),
      l.foldr k5PD (fun c : Fin k → ℂ => ∑ σ : Fin k → Fin k,
          (∏ j : Fin k, c (σ j)) * (List.ofFn (idx ∘ σ)).foldr k5PD F x₀) x =
        ∑ σ : Fin k → Fin k,
          l.foldr k5PD (fun c : Fin k → ℂ => ∏ j : Fin k, c (σ j)) x *
            (List.ofFn (idx ∘ σ)).foldr k5PD F x₀ := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a r ih =>
      intro x
      have hEq : Set.EqOn (r.foldr k5PD (fun c => ∑ σ : Fin k → Fin k,
            (∏ j : Fin k, c (σ j)) * (List.ofFn (idx ∘ σ)).foldr k5PD F x₀))
          (fun c => ∑ σ : Fin k → Fin k,
            r.foldr k5PD (fun y => ∏ j : Fin k, y (σ j)) c * (List.ofFn (idx ∘ σ)).foldr k5PD F x₀) Set.univ :=
        fun c _ => ih c
      have hAn_term : ∀ σ : Fin k → Fin k, AnalyticOnNhd ℂ (fun c : Fin k → ℂ => ∏ j : Fin k, c (σ j)) Set.univ := by
        intro σ y _
        have hpr : ∀ s : Finset (Fin k), AnalyticAt ℂ (fun c : Fin k → ℂ => ∏ j ∈ s, c (σ j)) y := by
          classical
          intro s; induction s using Finset.induction with
          | empty => simpa using (analyticAt_const (v := (1 : ℂ)))
          | @insert j t hj iht =>
            refine (p59_d3a_an_mul (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) (σ j)).analyticAt y).congr
              (Eventually.of_forall fun _ => rfl)) iht).congr (Eventually.of_forall fun c => ?_)
            simp [Finset.prod_insert hj]
        exact hpr Finset.univ
      have hterm_diff : ∀ σ : Fin k → Fin k, HasFDerivAt
          (fun c => r.foldr k5PD (fun y => ∏ j : Fin k, y (σ j)) c * (List.ofFn (idx ∘ σ)).foldr k5PD F x₀)
          (((List.ofFn (idx ∘ σ)).foldr k5PD F x₀) •
            fderiv ℂ (r.foldr k5PD (fun y => ∏ j : Fin k, y (σ j))) x) x := fun σ =>
        (p59_d3a_foldr_k5PD_analytic r (hAn_term σ) x trivial).differentiableAt.hasFDerivAt.mul_const _
      change fderiv ℂ _ x (Pi.single a 1) = _
      rw [(hEq.eventuallyEq_of_mem (isOpen_univ.mem_nhds trivial)).fderiv_eq,
        (HasFDerivAt.fun_sum fun σ _ => hterm_diff σ).fderiv, sum_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [smul_apply, smul_eq_mul, mul_comm]; rfl
  rw [hdiff_lin allIdx 0] at hdiff_zero
  -- Evaluate each term `σ`: 0 if not bijective, `(List.ofFn idx).foldr k5PD F x₀` if bijective!
  have hterm_eval : ∀ σ : Fin k → Fin k,
      allIdx.foldr k5PD (fun c : Fin k → ℂ => ∏ j : Fin k, c (σ j)) 0 *
        (List.ofFn (idx ∘ σ)).foldr k5PD F x₀ =
      if Function.Bijective σ then (List.ofFn idx).foldr k5PD F x₀ else 0 := by
    intro σ
    by_cases hbij : Function.Bijective σ
    · simp only [hbij, ↓reduceIte]
      let e : Equiv.Perm (Fin k) := Equiv.ofBijective σ hbij
      have hprod_eq : (fun c : Fin k → ℂ => ∏ j : Fin k, c (σ j)) = fun c => ∏ i : Fin k, c i :=
        funext fun c => Fintype.prod_bijective σ hbij _ _ fun _ => rfl
      rw [hprod_eq]
      have hpd1 : allIdx.foldr k5PD (fun c : Fin k → ℂ => ∏ i ∈ (Finset.univ : Finset (Fin k)), c i) 0 = 1 := by
        rw [p59_d3a_prod_mixed_pd allIdx hall_nd Finset.univ (fun _ _ => Finset.mem_univ _) 0]
        have hsd : (Finset.univ : Finset (Fin k)) \ allIdx.toFinset = ∅ := by
          ext i; simp [allIdx]
        rw [hsd, Finset.prod_empty]
      rw [hpd1, one_mul]
      have hperm : (List.ofFn (idx ∘ σ)).Perm (List.ofFn idx) := by
        have h1 : List.ofFn (idx ∘ σ) = (List.ofFn σ).map idx := by rw [List.map_ofFn]
        have h2 : List.ofFn idx = (List.ofFn id).map idx := by rw [List.map_ofFn]; rfl
        rw [h1, h2]
        refine List.Perm.map idx ?_
        refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hbij.1)
          (List.nodup_ofFn.mpr Function.injective_id)).mpr fun a => ?_
        have hmem1 : a ∈ List.ofFn σ := by
          obtain ⟨j, rfl⟩ := hbij.2 a
          exact List.mem_ofFn.mpr ⟨j, rfl⟩
        have hmem2 : a ∈ List.ofFn (id : Fin k → Fin k) := List.mem_ofFn.mpr ⟨a, rfl⟩
        exact ⟨fun _ => hmem2, fun _ => hmem1⟩
      exact p59_d3a_foldr_k5PD_perm hU hperm hF x₀ hx₀
    · simp only [hbij, ↓reduceIte]
      have hnsurj : ¬ Function.Surjective σ := fun hs =>
        hbij ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
      obtain ⟨i₀, hi₀⟩ := not_forall.mp hnsurj
      have hperm : allIdx.Perm (i₀ :: allIdx.erase i₀) := by
        have hmem : i₀ ∈ allIdx := List.mem_ofFn.mpr ⟨i₀, rfl⟩
        exact List.perm_cons_erase hmem
      have hAn_σ : AnalyticOnNhd ℂ (fun c : Fin k → ℂ => ∏ j : Fin k, c (σ j)) Set.univ := by
        intro y _
        have hpr : ∀ s : Finset (Fin k), AnalyticAt ℂ (fun c : Fin k → ℂ => ∏ j ∈ s, c (σ j)) y := by
          classical
          intro s; induction s using Finset.induction with
          | empty => simpa using (analyticAt_const (v := (1 : ℂ)))
          | @insert j t hj iht =>
            refine (p59_d3a_an_mul (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) (σ j)).analyticAt y).congr
              (Eventually.of_forall fun _ => rfl)) iht).congr (Eventually.of_forall fun c => ?_)
            simp [Finset.prod_insert hj]
        exact hpr Finset.univ
      rw [p59_d3a_foldr_k5PD_perm isOpen_univ hperm hAn_σ 0 trivial]
      have hmiss : ∀ i ∈ ([i₀] : List (Fin k)), ¬ ∃ j : Fin k, σ j = i := by
        intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact hi₀
      have hperm2 : (i₀ :: allIdx.erase i₀).Perm (allIdx.erase i₀ ++ [i₀]) :=
        (List.perm_append_singleton i₀ _).symm
      rw [p59_d3a_foldr_k5PD_perm isOpen_univ hperm2 hAn_σ 0 trivial, List.foldr_append]
      have hinner0 : Set.EqOn (([i₀] : List (Fin k)).foldr k5PD (fun c : Fin k → ℂ => ∏ j : Fin k, c (σ j)))
          (fun _ => 0) Set.univ := fun y _ => by
        simpa using p59_d3a_monomial_mixed_pd [i₀] (List.nodup_singleton i₀) σ y hmiss
      rw [p59_d3a_foldr_k5PD_congr isOpen_univ (allIdx.erase i₀) hinner0 0 trivial]
      have h0 : ∀ (l : List (Fin k)) (x : Fin k → ℂ), l.foldr k5PD (fun _ : Fin k → ℂ => (0 : ℂ)) x = 0 := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons j r ih =>
          intro x
          have hEq : Set.EqOn (r.foldr k5PD (fun _ : Fin k → ℂ => (0 : ℂ))) (fun _ => 0) Set.univ := fun y _ => ih y
          change fderiv ℂ _ x (Pi.single j 1) = 0
          rw [(hEq.eventuallyEq_of_mem (isOpen_univ.mem_nhds trivial)).fderiv_eq,
            (hasFDerivAt_const (0 : ℂ) x).fderiv, zero_apply]
      rw [h0, zero_mul]
  simp_rw [hterm_eval] at hdiff_zero
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hdiff_zero
  have hcard_pos : 0 < (Finset.univ.filter (fun σ : Fin k → Fin k => Function.Bijective σ)).card := by
    refine Finset.card_pos.mpr ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.bijective_id⟩⟩
  exact (mul_eq_zero.mp hdiff_zero).resolve_left (Nat.cast_ne_zero.mpr hcard_pos.ne')

/-! ## Section 2: Clause 2 (S-4 `P.liftCorrection` `HasSum` tail) -/

private theorem p59_d3a_c1_homogeneous_partial : C1HomogeneousPartial := by
  intro k i p hp
  have hp' : p.IsHomogeneous k := hp
  refine ⟨?_, fun hk => ?_⟩
  · show pderiv i p ∈ d5Hom (k - 1)
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hdeg : d.degree = k := by
      by_contra h
      exact (mem_support_iff.mp hd) (hp'.coeff_eq_zero h)
    rw [pderiv_monomial]
    rcases Nat.eq_zero_or_pos (d i) with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero, map_zero]
      exact Submodule.zero_mem _
    · show IsHomogeneous _ (k - 1)
      refine isHomogeneous_monomial _ ?_
      have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr hpos
      have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
      rw [map_add, Finsupp.degree_single] at h
      omega
  · subst hk
    have hc : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous Index).mpr hp')
    show pderiv i p = 0
    rw [hc, pderiv_C]

private theorem p59_d3a_c1_computed_wscalar
    (hLoc : T_c_1_local_primitive) (hMP : T_c_1_ray_moore_penrose.{0})
    (P : GenerationPresentation) (m : ℕ) (c : D5C m) :
    WScalar0 (3 : ℝ) (m + 1) (appendixCComputedClassPrimitives P p59_d3a_c1_homogeneous_partial 3 m c) := by
  have hpiv : ∀ s q, appendixCUnitChartRay P s q (appendixCUnitChartPivot P s) = 1 := fun s q => by
    simp [appendixCUnitChartRay, appendixCUnitChartPivot, nullDir, p1Spinor]
  have hrayC : ∀ s a, Continuous (fun q => appendixCUnitChartRay P s q a) := fun s a => by
    have spin (b : Bool) (j : Fin 2) (f : ℂ × ℂ → ℂ) (hf : Continuous f) :
        Continuous (fun q => p1Spinor b (f q) j) := by
      unfold p1Spinor
      split <;> first | exact continuous_const | exact hf
    exact (spin _ _ _ continuous_fst.neg).mul (spin _ _ _ continuous_snd.neg)
  have hinC : ∀ s e, Continuous (fun q => (appendixCClassRayInput P m c s q).1.coeff e) := by
    intro s e
    let read : D5Poly →ₗ[ℂ] ℂ :=
      (Finsupp.lapply e).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
    change Continuous (fun q => read (appendixCUnitChartInput P m (appendixCFischerClassSection m c) s q))
    simp only [appendixCUnitChartInput, wTensorValue, map_smul, map_sum, smul_eq_mul]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => ?_)
    exact ((hrayC s i).mul (hrayC s j)).mul continuous_const
  have hA_cont : ∀ s e, ContinuousOn (fun q => (appendixCClassMoorePenrose P p59_d3a_c1_homogeneous_partial m c s q).coeff e)
      (sphere (0 : ℂ) (3 : ℝ≥0) ×ˢ sphere (0 : ℂ) (3 : ℝ≥0)) := fun s e =>
    ((hMP p59_d3a_c1_homogeneous_partial).2.1 m (appendixCUnitChartRay P s)
      (appendixCUnitChartPivot P s) (hpiv s) (hrayC s) (appendixCClassRayInput P m c s)
      (hinC s) e).continuousOn
  have hdA : ∀ s, ∀ q ∈ p1p1ChartDomain (3 : ℝ≥0),
      wRayD (appendixCUnitChartRay P s q) (appendixCClassMoorePenrose P p59_d3a_c1_homogeneous_partial m c s q) =
        ((m : ℂ) + 1) • appendixCUnitChartInput P m (appendixCFischerClassSection m c) s q :=
    fun s q _ => (hMP p59_d3a_c1_homogeneous_partial).1 m (appendixCUnitChartRay P s q)
      (appendixCUnitChartPivot P s) (hpiv s q) (appendixCClassRayInput P m c s q)
  exact (hLoc.1 P (3 : ℝ≥0) (by norm_num) 1 m (appendixCFischerClassSection m c)
    (appendixCClassMoorePenrose P p59_d3a_c1_homogeneous_partial m c) hA_cont hdA).1

private theorem p59_d3a_k5Transition_scale (j i : K5Chart) (t : ℂ) (w : P9Pt) :
    k5Transition j i (fun k => if k ∈ k5NormalIdx then t * w k else w k) =
      fun k => if k ∈ k5NormalIdx then t * (k5Transition j i w k) else k5Transition j i w k := by
  have hfk : ∀ z : P9Pt, k5FlipKappa (fun k => if k ∈ k5NormalIdx then t * z k else z k) =
      fun k => if k ∈ k5NormalIdx then t * k5FlipKappa z k else k5FlipKappa z k := by
    intro z; funext k; fin_cases k <;> simp [k5FlipKappa, k5NormalIdx, mul_div_assoc]
  have hfp : ∀ z : P9Pt, k5FlipPi (fun k => if k ∈ k5NormalIdx then t * z k else z k) =
      fun k => if k ∈ k5NormalIdx then t * k5FlipPi z k else k5FlipPi z k := by
    intro z; funext k; fin_cases k <;> simp [k5FlipPi, k5NormalIdx, mul_div_assoc]; ring
  unfold k5Transition
  by_cases h2 : j.2 = i.2 <;> by_cases h1 : j.1 = i.1 <;> simp [h2, h1, hfk, hfp]

private theorem p59_d3a_eval_hom_scale {m : ℕ} {q : D5Poly} (hq : q ∈ d5Hom m)
    (t : ℂ) (x : Index → ℂ) :
    eval (t • x) q = t ^ m * eval x q := by
  have hhom : q.IsHomogeneous m := hq
  rw [q.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : e.degree = m := by
    by_contra h
    exact (mem_support_iff.mp he) (hhom.coeff_eq_zero h)
  simp only [eval_monomial, Pi.smul_apply, smul_eq_mul]
  rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ a : Index, e a = m := by
    rw [← hdeg, Finsupp.degree_apply]
    exact (Finsupp.sum_fintype e (fun _ n => n) (fun _ => rfl)).symm
  rw [hsum]; ring

private theorem p59_d3a_clause2_s4_hasSum
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hCirc : T_6_jet_amp_coeff_circle)
    (hLoc : T_c_1_local_primitive) (hMP : T_c_1_ray_moore_penrose.{0})
    (P : GenerationPresentation) (hP : IsP59RepairPresentation P)
    (d : ℕ) (i j : K5Chart) (U : Set P9Pt) (hU : IsOpen U)
    (c₁ c₂ : (r : ℕ) → D5C (r + 2)) (F₁ F₂ : P9Pt → ℂ)
    (hF₁ : AnalyticOnNhd ℂ F₁ U) (hF₂ : AnalyticOnNhd ℂ F₂ U)
    (hEq : ∀ r < d, c₁ r = c₂ r)
    (hS₁ : ∀ w ∈ U, HasSum (fun r : ℕ => P.liftCorrection (r + 2) (c₁ r) i j w) (F₁ w))
    (hS₂ : ∀ w ∈ U, HasSum (fun r : ℕ => P.liftCorrection (r + 2) (c₂ r) i j w) (F₂ w)) :
    (fun w => F₁ w - F₂ w) ∈ k5Ideal U (d + 3) := by
  let f : ℕ → P9Pt → ℂ := fun n w =>
    match n with
    | 0 | 1 | 2 => 0
    | r + 3 => P.liftCorrection (r + 2) (c₁ r - c₂ r) i j w
  have hlin : ∀ r : ℕ, ∀ w,
      P.liftCorrection (r + 2) (c₁ r - c₂ r) i j w =
        P.liftCorrection (r + 2) (c₁ r) i j w - P.liftCorrection (r + 2) (c₂ r) i j w := by
    intro r w
    have h1 := (hP.2.1.1 (r + 2) (by omega)).2 (c₁ r) (c₂ r) (-1)
    have h2 : c₁ r + (-1 : ℂ) • c₂ r = c₁ r - c₂ r := by rw [neg_one_smul, sub_eq_add_neg]
    rw [h2] at h1
    have hv := congrArg (fun g : K5Chart → K5Chart → P9Pt → ℂ => g i j w) h1
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg] using hv
  have hSum_f : ∀ w ∈ U, HasSum (fun n => f n w) (F₁ w - F₂ w) := by
    intro w hw
    have hsub : HasSum (fun r : ℕ => f (r + 3) w) (F₁ w - F₂ w) := by
      simpa only [f, hlin] using (hS₁ w hw).sub (hS₂ w hw)
    have hpref : ∑ n ∈ Finset.range 3, f n w = 0 := by
      simp [Finset.sum_range_succ, f]
    have hsh : HasSum (fun n => f n w) (F₁ w - F₂ w) :=
      (hasSum_nat_add_iff' (f := fun n => f n w) 3).mp (by rw [hpref, sub_zero]; exact hsub)
    exact hsh
  have hZero_f : ∀ n < d + 3, ∀ w ∈ U, f n w = 0 := by
    intro n hn w _
    match n with
    | 0 | 1 | 2 => rfl
    | r + 3 =>
      have hlt : r < d := by omega
      change P.liftCorrection (r + 2) (c₁ r - c₂ r) i j w = 0
      rw [hEq r hlt, sub_self, (hP.2.1.1 (r + 2) (by omega)).1]
      rfl
  have hScale_f : ∀ n, ∀ w ∈ U, ∀ t : ℂ, (fun k => if k ∈ k5NormalIdx then t * w k else w k) ∈ U →
      f n (fun k => if k ∈ k5NormalIdx then t * w k else w k) = t ^ n * f n w := by
    classical
    intro n w _ t _
    match n with
    | 0 | 1 | 2 => simp [f]
    | r + 3 =>
      change P.liftCorrection (r + 2) (c₁ r - c₂ r) i j (fun k => if k ∈ k5NormalIdx then t * w k else w k) =
        t ^ (r + 3) * P.liftCorrection (r + 2) (c₁ r - c₂ r) i j w
      have hL := hP.2.2.2.1 p59_d3a_c1_homogeneous_partial
      rw [hL]
      dsimp only [appendixCGuardedC1Presentation, appendixCGuardedReadFixedLift]
      let a := appendixCComputedClassPrimitives P p59_d3a_c1_homogeneous_partial 3 (r + 2) (c₁ r - c₂ r)
      have ha_ws : WScalar0 ((3 : ℝ≥0) : ℝ) (r + 3) a :=
        p59_d3a_c1_computed_wscalar hLoc hMP P (r + 2) _
      let wt : P9Pt := fun k => if k ∈ k5NormalIdx then t * w k else w k
      have htr := p59_d3a_k5Transition_scale j i t w
      have hwt2 : wt 2 = w 2 := by simp [wt, k5NormalIdx]
      have hwt4 : wt 4 = w 4 := by simp [wt, k5NormalIdx]
      have htr0 : k5Transition j i wt 0 = t * k5Transition j i w 0 := by rw [htr]; simp [k5NormalIdx]
      have htr1 : k5Transition j i wt 1 = t * k5Transition j i w 1 := by rw [htr]; simp [k5NormalIdx]
      have htr2 : k5Transition j i wt 2 = k5Transition j i w 2 := by rw [htr]; simp [k5NormalIdx]
      have htr3 : k5Transition j i wt 3 = t * k5Transition j i w 3 := by rw [htr]; simp [k5NormalIdx]
      have htr4 : k5Transition j i wt 4 = k5Transition j i w 4 := by rw [htr]; simp [k5NormalIdx]
      have hmem_iff : wt ∈ appendixCAngularLiftOverlap ((3 : ℝ≥0) : ℝ) i j ↔
          w ∈ appendixCAngularLiftOverlap ((3 : ℝ≥0) : ℝ) i j := by
        change (wt ∈ k5Overlap j i ∧ (wt 2, wt 4) ∈ p1p1ChartDomain ((3 : ℝ≥0) : ℝ) ∧
            (k5Transition j i wt 2, k5Transition j i wt 4) ∈ p1p1ChartDomain ((3 : ℝ≥0) : ℝ)) ↔
          (w ∈ k5Overlap j i ∧ (w 2, w 4) ∈ p1p1ChartDomain ((3 : ℝ≥0) : ℝ) ∧
            (k5Transition j i w 2, k5Transition j i w 4) ∈ p1p1ChartDomain ((3 : ℝ≥0) : ℝ))
        simp only [k5Overlap, Set.mem_ofPred_eq, hwt2, hwt4, htr2, htr4]
      by_cases hw_ov : w ∈ appendixCAngularLiftOverlap ((3 : ℝ≥0) : ℝ) i j
      · have hwt_ov : wt ∈ appendixCAngularLiftOverlap ((3 : ℝ≥0) : ℝ) i j := hmem_iff.mpr hw_ov
        change (if wt ∈ appendixCAngularLiftOverlap ((3 : ℝ≥0) : ℝ) i j then appendixCReadFixedLift P a i j wt else 0) =
          t ^ (r + 3) * (if w ∈ appendixCAngularLiftOverlap ((3 : ℝ≥0) : ℝ) i j then appendixCReadFixedLift P a i j w else 0)
        simp only [hwt_ov, hw_ov, ↓reduceIte, appendixCReadFixedLift]
        have hmult : k5Multiplier i j (k5Transition j i wt) = k5Multiplier i j (k5Transition j i w) := by
          simp only [k5Multiplier, htr2, htr4]
        have hcut : hitBase (P.physicalChart i) (generationFlatToPhysical (k5Transition j i wt)) =
            t • hitBase (P.physicalChart i) (generationFlatToPhysical (k5Transition j i w)) := by
          funext idx
          simp only [hitBase, generationFlatToPhysical, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, htr0, htr1, htr3, htr4]
          split_ifs <;> ring
        have hzw2 : (k5Transition j i wt 2, k5Transition j i wt 4) = (k5Transition j i w 2, k5Transition j i w 4) := by
          rw [htr2, htr4]
        have hwt24 : (wt 2, wt 4) = (w 2, w 4) := by rw [hwt2, hwt4]
        have hhom_i : a i.swap (k5Transition j i w 2, k5Transition j i w 4) ∈ d5Hom (r + 3) :=
          ha_ws.2 i.swap _ hw_ov.2.2
        have hhom_j : a j.swap (w 2, w 4) ∈ d5Hom (r + 3) :=
          ha_ws.2 j.swap _ hw_ov.2.1
        rw [hmult, hcut, hzw2, hwt24, p59_d3a_eval_hom_scale hhom_i, p59_d3a_eval_hom_scale hhom_j]
        ring
      · have hwt_ov : wt ∉ appendixCAngularLiftOverlap ((3 : ℝ≥0) : ℝ) i j := mt hmem_iff.mp hw_ov
        change (if wt ∈ appendixCAngularLiftOverlap ((3 : ℝ≥0) : ℝ) i j then appendixCReadFixedLift P a i j wt else 0) =
          t ^ (r + 3) * (if w ∈ appendixCAngularLiftOverlap ((3 : ℝ≥0) : ℝ) i j then appendixCReadFixedLift P a i j w else 0)
        simp only [hwt_ov, hw_ov, ↓reduceIte, mul_zero]
  exact p59_d3a_clause1_radial_hasSum hCalc hCirc hU
    (fun w hw => p59_d3a_an_sub (hF₁ w hw) (hF₂ w hw)) hSum_f hZero_f hScale_f

/-! ## Section 3: Clause 3 (`p59FirstLiftLog` finite prefix) -/

private theorem p59_d3a_original_encoder_hasSum
    (hCorr : T_3_1_residue_correspondence)
    (hRep : T_3_1_residue_contour_rep_independent)
    (hFac : T_3_1_residue_factorial_iff_exp)
    (hSupp : T_3_1_residue_encoder_supported)
    (hDual : T_5_derived_dual_germ)
    (a : OriginalInputRep) (ha : IsOriginalInput a) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 1 < ρ ∧
      DifferentiableOn ℂ (residueEncoderPlus (generationPlus a)) (cechOverlapDomain δ ρ) ∧
      DifferentiableOn ℂ (derivedDualClass (residueMinusArray (generationMinus a))) (cechOverlapDomain δ ρ) ∧
      (∀ p ∈ cechOverlapDomain δ ρ,
        HasSum (fun n => cechNormalTerm 2 (residuePlusArray (generationPlus a)) n p)
          (residueEncoderPlus (generationPlus a) p)) ∧
      (∀ p ∈ cechOverlapDomain δ ρ,
        HasSum (fun n => cechNormalTerm 2 (derivedDualArray (residueMinusArray (generationMinus a))) n p)
          (derivedDualClass (residueMinusArray (generationMinus a)) p)) := by
  -- Positive side
  obtain ⟨Uplus, hUplus_fac, δ1', ρ1', hδ1', hρ1', hδ1'le, hρ1'le, aN1, aS1, haN1, haS1, hS1⟩ :=
    hCorr.1.1 a.1.1 a.1.2.1 a.1.2.2 ha.1
  obtain ⟨δ1, ρ1, hR1, hSum1⟩ := hCorr.1.2.2 Uplus hUplus_fac
  have hcoh1 : CechCohomologous 2 a.1.1 a.1.2.1 a.1.2.2 δ1 ρ1 (residueEncoderPlus Uplus) := by
    refine ⟨min δ1' δ1, min ρ1' ρ1, lt_min hδ1' hR1.1, lt_min hρ1' hR1.2.1,
      (min_le_left _ _).trans hδ1'le, min_le_right _ _,
      (min_le_left _ _).trans hρ1'le, min_le_right _ _, aN1, aS1,
      haN1.mono (fun p hp => ⟨hp.1.trans_le (min_le_left _ _), hp.2.trans_le (min_le_left _ _)⟩),
      haS1.mono (fun p hp => ⟨hp.1.trans_le (min_le_left _ _), hp.2.trans_le (min_le_left _ _)⟩),
      fun p hp => ?_⟩
    have hp1 : p ∈ cechOverlapDomain δ1' ρ1' :=
      ⟨⟨hp.1.1.trans_le (min_le_left _ _), hp.1.2.trans_le (min_le_left _ _)⟩, hp.2.1,
        ⟨hp.2.2.1.trans_le (min_le_left _ _), hp.2.2.2.trans_le (min_le_left _ _)⟩⟩
    have heq := (hS1 p hp1).tsum_eq
    change a.1.2.2 p - residueEncoderPlus Uplus p = cechDiff 2 aN1 aS1 p
    dsimp only [residueEncoderPlus, cechNormalSeries]
    linear_combination -heq
  have hgenP : generationPlus a = Uplus := by
    obtain ⟨_, _, _, hrec⟩ := hRep.1.2 Uplus hUplus_fac a.1.1 a.1.2.1 a.1.2.2 δ1 ρ1 ha.1 hcoh1
    funext r; exact hrec r
  -- Negative side
  obtain ⟨Uminus, hUminus_fac, δ2', ρ2', hδ2', hρ2', hδ2'le, hρ2'le, aN2, aS2, haN2, haS2, hS2⟩ :=
    hCorr.2.1 a.2.1 a.2.2.1 a.2.2.2 ha.2
  obtain ⟨δ2m, ρ2m, hR2m, _⟩ := hCorr.2.2.2 Uminus hUminus_fac
  have hcoh2 : CechCohomologous (-6) a.2.1 a.2.2.1 a.2.2.2 δ2m ρ2m (residueEncoderMinus Uminus) := by
    refine ⟨min δ2' δ2m, min ρ2' ρ2m, lt_min hδ2' hR2m.1, lt_min hρ2' hR2m.2.1,
      (min_le_left _ _).trans hδ2'le, min_le_right _ _,
      (min_le_left _ _).trans hρ2'le, min_le_right _ _, aN2, aS2,
      haN2.mono (fun p hp => ⟨hp.1.trans_le (min_le_left _ _), hp.2.trans_le (min_le_left _ _)⟩),
      haS2.mono (fun p hp => ⟨hp.1.trans_le (min_le_left _ _), hp.2.trans_le (min_le_left _ _)⟩),
      fun p hp => ?_⟩
    have hp2 : p ∈ cechOverlapDomain δ2' ρ2' :=
      ⟨⟨hp.1.1.trans_le (min_le_left _ _), hp.1.2.trans_le (min_le_left _ _)⟩, hp.2.1,
        ⟨hp.2.2.1.trans_le (min_le_left _ _), hp.2.2.2.trans_le (min_le_left _ _)⟩⟩
    have heq := (hS2 p hp2).tsum_eq
    change a.2.2.2 p - residueEncoderMinus Uminus p = cechDiff (-6) aN2 aS2 p
    dsimp only [residueEncoderMinus, cechNormalSeries]
    linear_combination -heq
  have hgenM : generationMinus a = Uminus := by
    obtain ⟨_, _, _, hrec⟩ := hRep.2.2 Uminus hUminus_fac a.2.1 a.2.2.1 a.2.2.2 δ2m ρ2m ha.2 hcoh2
    funext r; exact hrec r
  have hNarr : CechNormalArray (-6) (residueMinusArray Uminus) :=
    ⟨hSupp.2 Uminus, (hFac.2 Uminus).1 hUminus_fac⟩
  obtain ⟨δ2, ρ2, hR2, hSum2⟩ := hDual.1 (residueMinusArray Uminus) hNarr
  have hsub1 : cechOverlapDomain (min δ1 δ2) (min ρ1 ρ2) ⊆ cechOverlapDomain δ1 ρ1 := fun p hp =>
    ⟨⟨hp.1.1.trans_le (min_le_left _ _), hp.1.2.trans_le (min_le_left _ _)⟩, hp.2.1,
      ⟨hp.2.2.1.trans_le (min_le_left _ _), hp.2.2.2.trans_le (min_le_left _ _)⟩⟩
  have hsub2 : cechOverlapDomain (min δ1 δ2) (min ρ1 ρ2) ⊆ cechOverlapDomain δ2 ρ2 := fun p hp =>
    ⟨⟨hp.1.1.trans_le (min_le_right _ _), hp.1.2.trans_le (min_le_right _ _)⟩, hp.2.1,
      ⟨hp.2.2.1.trans_le (min_le_right _ _), hp.2.2.2.trans_le (min_le_right _ _)⟩⟩
  rw [hgenP, hgenM]
  exact ⟨min δ1 δ2, min ρ1 ρ2, lt_min hR1.1 hR2.1, lt_min hR1.2.1 hR2.2.1,
    hR1.2.2.mono hsub1, hR2.2.2.mono hsub2,
    fun p hp => hSum1 p (hsub1 hp), fun p hp => hSum2 p (hsub2 hp)⟩

private theorem p59_d3a_isOpen_cechBase (δ ρ : ℝ) :
    IsOpen {w : P9Base | ((![w 0, w 1], w 2) : CechPt) ∈ cechOverlapDomain δ ρ} := by
  let emb : P9Base → CechPt := fun w => (![w 0, w 1], w 2)
  have hemb : Continuous emb :=
    (continuous_pi fun i : Fin 2 => by fin_cases i <;> exact continuous_apply _).prodMk (continuous_apply 2)
  have hchart : IsOpen (cechChartDomain δ ρ) :=
    (isOpen_lt continuous_norm continuous_const).preimage continuous_fst |>.inter
      ((isOpen_lt continuous_norm continuous_const).preimage continuous_snd)
  have hne : IsOpen {p : CechPt | p.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  have hsouth : ContinuousOn cechSouthCoord {p : CechPt | p.2 ≠ 0} :=
    (continuousOn_pi.mpr fun i => ((continuous_apply i).comp continuous_fst).continuousOn.div
      continuous_snd.continuousOn fun _ hp => hp).prodMk
      (continuous_snd.continuousOn.inv₀ fun _ hp => hp)
  have hov : IsOpen (cechOverlapDomain δ ρ) := by
    have h1 : cechOverlapDomain δ ρ =
        cechChartDomain δ ρ ∩ ({p : CechPt | p.2 ≠ 0} ∩ cechSouthCoord ⁻¹' cechChartDomain δ ρ) := by
      ext p
      change (p ∈ cechChartDomain δ ρ ∧ p.2 ≠ 0 ∧ cechSouthCoord p ∈ cechChartDomain δ ρ) ↔
        (p ∈ cechChartDomain δ ρ ∧ p.2 ≠ 0 ∧ cechSouthCoord p ∈ cechChartDomain δ ρ)
      rfl
    rw [h1]
    exact hchart.inter (hsouth.isOpen_inter_preimage hne hchart)
  exact hov.preimage hemb

private theorem p59_d3a_clause3_first_lift_prefix
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hId : T_5_ideal_calculus)
    (hCirc : T_6_jet_amp_coeff_circle) (hOsg : T_holo_osgood)
    (hCorr : T_3_1_residue_correspondence)
    (hRep : T_3_1_residue_contour_rep_independent)
    (hFac : T_3_1_residue_factorial_iff_exp)
    (hSupp : T_3_1_residue_encoder_supported)
    (hDual : T_5_derived_dual_germ)
    (d : ℕ) (a₁ a₂ : OriginalInputRep) (ha₁ : IsOriginalInput a₁) (ha₂ : IsOriginalInput a₂)
    (hEq : ∀ r ≤ d, generationPlus a₁ r = generationPlus a₂ r ∧
      generationMinus a₁ r = generationMinus a₂ r) :
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧ ∀ i j : K5Chart,
      (fun z => p59FirstLiftLog a₁ i j z - p59FirstLiftLog a₂ i j z) ∈
        k5Ideal (supplementTubeOverlap δ R j i) (d + 1) := by
  obtain ⟨δ₁, ρ₁, hδ₁, hρ₁, hD₁P, hD₁M, hS₁P, hS₁M⟩ :=
    p59_d3a_original_encoder_hasSum hCorr hRep hFac hSupp hDual a₁ ha₁
  obtain ⟨δ₂, ρ₂, hδ₂, hρ₂, hD₂P, hD₂M, hS₂P, hS₂M⟩ :=
    p59_d3a_original_encoder_hasSum hCorr hRep hFac hSupp hDual a₂ ha₂
  let δ₀ : ℝ := min δ₁ δ₂
  let ρ₀ : ℝ := min ρ₁ ρ₂
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
  have hρ₀ : 1 < ρ₀ := lt_min hρ₁ hρ₂
  let V : Set P9Base := {w : P9Base | ((![w 0, w 1], w 2) : CechPt) ∈ cechOverlapDomain δ₀ ρ₀}
  have hV_open : IsOpen V := p59_d3a_isOpen_cechBase δ₀ ρ₀
  have hsub₁ : cechOverlapDomain δ₀ ρ₀ ⊆ cechOverlapDomain δ₁ ρ₁ := fun p hp =>
    ⟨⟨hp.1.1.trans_le (min_le_left _ _), hp.1.2.trans_le (min_le_left _ _)⟩, hp.2.1,
      ⟨hp.2.2.1.trans_le (min_le_left _ _), hp.2.2.2.trans_le (min_le_left _ _)⟩⟩
  have hsub₂ : cechOverlapDomain δ₀ ρ₀ ⊆ cechOverlapDomain δ₂ ρ₂ := fun p hp =>
    ⟨⟨hp.1.1.trans_le (min_le_right _ _), hp.1.2.trans_le (min_le_right _ _)⟩, hp.2.1,
      ⟨hp.2.2.1.trans_le (min_le_right _ _), hp.2.2.2.trans_le (min_le_right _ _)⟩⟩
  have hemb_diff : Differentiable ℂ (fun w : P9Base => ((![w 0, w 1], w 2) : CechPt)) :=
    (differentiable_pi.mpr fun i : Fin 2 => by fin_cases i <;> exact differentiable_apply _).prodMk
      (differentiable_apply 2)
  let FdiffP : P9Base → ℂ := fun w =>
    residueEncoderPlus (generationPlus a₁) (![w 0, w 1], w 2) -
      residueEncoderPlus (generationPlus a₂) (![w 0, w 1], w 2)
  let FdiffM : P9Base → ℂ := fun w =>
    derivedDualClass (residueMinusArray (generationMinus a₁)) (![w 0, w 1], w 2) -
      derivedDualClass (residueMinusArray (generationMinus a₂)) (![w 0, w 1], w 2)
  have hFdiffP_an : AnalyticOnNhd ℂ FdiffP V :=
    hOsg P9Base V FdiffP hV_open
      (((hD₁P.mono hsub₁).comp hemb_diff.differentiableOn fun _ hw => hw).sub
        ((hD₂P.mono hsub₂).comp hemb_diff.differentiableOn fun _ hw => hw))
  have hFdiffM_an : AnalyticOnNhd ℂ FdiffM V :=
    hOsg P9Base V FdiffM hV_open
      (((hD₁M.mono hsub₁).comp hemb_diff.differentiableOn fun _ hw => hw).sub
        ((hD₂M.mono hsub₂).comp hemb_diff.differentiableOn fun _ hw => hw))
  have hscale_cech : ∀ (c : ℕ → ℕ → ℕ → ℂ) (n : ℕ) (w : P9Base) (t : ℂ),
      cechNormalTerm 2 c n (![t * w 0, t * w 1], w 2) = t ^ n * cechNormalTerm 2 c n (![w 0, w 1], w 2) := by
    intro c n w t
    simp only [cechNormalTerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cechNormalMonomial, cechFiberMonomial, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_pow]
    have hpow : t ^ (n - a) * t ^ a = t ^ n := by rw [← pow_add, Nat.sub_add_cancel han]
    linear_combination (c n a j * w 0 ^ (n - a) * w 1 ^ a * w 2 ^ (-(j : ℤ) - 1)) * hpow
  -- Apply Clause 1 to `FdiffP` and `FdiffM` on `V` with `S = {0, 1}` and `m = d + 5`!
  have hFP_ideal : FdiffP ∈ k5BaseIdeal V (d + 5) := by
    refine p59_d3a_clause1_radial_hasSum hCalc hCirc hV_open hFdiffP_an
      (fun w hw => (hS₁P _ (hsub₁ hw)).sub (hS₂P _ (hsub₂ hw))) ?_ ?_
    · intro n hn w _
      by_cases h4 : 4 ≤ n
      · have hle : n - 4 ≤ d := by omega
        simp only [cechNormalTerm, residuePlusArray, h4, ↓reduceIte, (hEq (n - 4) hle).1, sub_self]
      · simp only [cechNormalTerm, residuePlusArray, h4, ↓reduceIte, zero_mul,
          Finset.sum_const_zero, sub_self]
    · intro n w _ t _
      have hvec : (![(if (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) then t * w 0 else w 0),
          (if (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) then t * w 1 else w 1)],
          (if (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) then t * w 2 else w 2)) =
          ((![t * w 0, t * w 1], w 2) : CechPt) := by simp
      rw [hvec, hscale_cech, hscale_cech, ← mul_sub]
  have hFM_ideal : FdiffM ∈ k5BaseIdeal V (d + 5) := by
    refine p59_d3a_clause1_radial_hasSum hCalc hCirc hV_open hFdiffM_an
      (fun w hw => (hS₁M _ (hsub₁ hw)).sub (hS₂M _ (hsub₂ hw))) ?_ ?_
    · intro n hn w _
      by_cases h4 : 4 ≤ n
      · have hle : n - 4 ≤ d := by omega
        simp only [cechNormalTerm, derivedDualArray, residueMinusArray, h4, ↓reduceIte,
          (hEq (n - 4) hle).2, sub_self]
      · simp only [cechNormalTerm, derivedDualArray, h4, ↓reduceIte, zero_mul,
          Finset.sum_const_zero, sub_self]
    · intro n w _ t _
      have hvec : (![(if (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) then t * w 0 else w 0),
          (if (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) then t * w 1 else w 1)],
          (if (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) then t * w 2 else w 2)) =
          ((![t * w 0, t * w 1], w 2) : CechPt) := by simp
      rw [hvec, hscale_cech, hscale_cech, ← mul_sub]
  -- Choose `(δ, R)` so that `p59AmbientSpinFoot` maps `supplementTubeOverlap δ R j i` into `V`!
  let R : ℝ := (1 + ρ₀) / 2
  have hR1 : 1 < R := by dsimp [R]; linarith
  have hR_lt : R < ρ₀ := by dsimp [R]; linarith
  have hR0 : 0 < R := zero_lt_one.trans hR1
  let δ : ℝ := δ₀ / (4 * R ^ 2 * (1 + 2 * R))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, R, hδ, hR1, fun i j => ?_⟩
  let U : Set P9Pt := supplementTubeOverlap δ R j i
  have hU_open : IsOpen U := by
    have ht : IsOpen (k5Tube δ R) :=
      (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp (continuous_apply 1)) continuous_const).inter
          ((isOpen_lt (continuous_norm.comp (continuous_apply 3)) continuous_const).inter
            ((isOpen_lt (continuous_norm.comp (continuous_apply 2)) continuous_const).inter
              (isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const))))
    have hov : IsOpen (k5Overlap j i) := by
      have h1 : IsOpen {z : P9Pt | j.1 ≠ i.1 → z 4 ≠ 0} := by
        by_cases h : j.1 ≠ i.1
        · simpa [h] using isOpen_ne.preimage (continuous_apply 4)
        · simp [h]
      have h2 : IsOpen {z : P9Pt | j.2 ≠ i.2 → z 2 ≠ 0} := by
        by_cases h : j.2 ≠ i.2
        · simpa [h] using isOpen_ne.preimage (continuous_apply 2)
        · simp [h]
      exact h1.inter h2
    have hcont : ContinuousOn (k5Transition j i) (k5Overlap j i) := by
      have hfk : ∀ {S₀ : Set P9Pt}, (∀ z ∈ S₀, z 2 ≠ 0) → ContinuousOn k5FlipKappa S₀ := fun hne =>
        continuousOn_pi.mpr fun k => by
          fin_cases k
          · exact (continuous_apply 1).continuousOn
          · exact (continuous_apply 0).continuousOn
          · exact (continuous_apply 2).continuousOn.inv₀ hne
          · exact (continuous_apply 3).continuousOn.div (continuous_apply 2).continuousOn hne
          · exact (continuous_apply 4).continuousOn
      have hfp : ∀ {S₀ : Set P9Pt}, (∀ z ∈ S₀, z 4 ≠ 0) → ContinuousOn k5FlipPi S₀ := fun hne =>
        continuousOn_pi.mpr fun k => by
          fin_cases k
          · exact (continuous_apply 0).continuousOn.div (continuous_apply 4).continuousOn hne
          · exact (continuous_apply 1).continuousOn.div (continuous_apply 4).continuousOn hne
          · exact (continuous_apply 2).continuousOn
          · exact ((((continuous_apply 0).add ((continuous_apply 2).mul (continuous_apply 1))).add
              ((continuous_apply 4).mul (continuous_apply 3))).neg).continuousOn
          · exact (continuous_apply 4).continuousOn.inv₀ hne
      unfold k5Transition
      by_cases h2 : j.2 = i.2 <;> by_cases h1 : j.1 = i.1 <;> simp only [h2, h1, ↓reduceIte]
      · exact continuousOn_id
      · exact hfp fun z hz => hz.1 h1
      · exact hfk fun z hz => hz.2 h2
      · exact (hfp (S₀ := k5FlipKappa '' k5Overlap j i) fun y hy => by
          rcases hy with ⟨z, hz, rfl⟩; simpa [k5FlipKappa] using hz.1 h1).comp
          (hfk (S₀ := k5Overlap j i) fun z hz => hz.2 h2) (fun z hz => ⟨z, hz, rfl⟩)
    have heq : U = k5Tube δ R ∩ (k5Overlap j i ∩ k5Transition j i ⁻¹' k5Tube δ R) := by
      ext z
      change (z ∈ k5Tube δ R ∧ z ∈ k5Overlap j i ∧ k5Transition j i z ∈ k5Tube δ R) ↔
        (z ∈ k5Tube δ R ∧ z ∈ k5Overlap j i ∧ k5Transition j i z ∈ k5Tube δ R)
      rfl
    rw [heq]
    exact ht.inter (hcont.isOpen_inter_preimage hov ht)
  obtain ⟨c0U, _, addSubU, mulU, _, _, _, _, _, congrU, _, _⟩ := hId 5 k5NormalIdx U hU_open
  let σ : P1P1Chart := j.swap
  let τ : P1P1Chart := i.swap
  -- Helper: bound `p59AmbientSpinFoot` into `V` whenever the corresponding factor flips
  have hmaps_pos : τ.2 ≠ σ.2 → MapsTo (p59AmbientSpinFoot false σ) U V := by
    intro hne z hz
    have hj1 : j.1 ≠ i.1 := fun h => hne (by simp [τ, σ, Prod.swap, h])
    have hz4_ne : z 4 ≠ 0 := hz.2.1.1 hj1
    have hz4_hi : ‖z 4‖ < R := hz.1.2.2.2.2
    have htr4 : ‖(z 4)⁻¹‖ < R := by
      have h := hz.2.2.2.2.2.2
      have hval : k5Transition j i z 4 = (z 4)⁻¹ := by
        unfold k5Transition
        by_cases h2 : j.2 = i.2 <;> simp [h2, hj1, k5FlipKappa, k5FlipPi]
      rwa [hval] at h
    have hz4_lo : R⁻¹ < ‖z 4‖ := by
      rw [norm_inv] at htr4
      exact (inv_lt_comm₀ hR0 (norm_pos_iff.mpr hz4_ne)).mpr htr4
    have hδ_le : R ^ 2 * δ < δ₀ := by
      dsimp [δ]
      have h1 : 0 < 4 * R ^ 2 * (1 + 2 * R) := by positivity
      have hR2 : 0 < R ^ 2 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ h1]
      nlinarith [mul_pos hδ₀ hR2]
    have hδ_le1 : R * δ < δ₀ := by nlinarith
    have hδ_le0 : δ < δ₀ := by nlinarith
    have hnorm_w : ∀ a b : ℂ, ‖a‖ < δ → ‖b‖ < δ →
        (![if σ.2 then a / z 4 else a, if σ.2 then b / z 4 else b], p59SpinNorthAngle σ.2 (z 4)) ∈
          cechOverlapDomain δ₀ ρ₀ := by
      intro a b ha hb
      have hab : ∀ c : ℂ, ‖c‖ < δ → ‖if σ.2 then c / z 4 else c‖ < δ₀ ∧
          ‖(if σ.2 then c / z 4 else c) / p59SpinNorthAngle σ.2 (z 4)‖ < δ₀ := by
        intro c hc
        cases σ.2 <;> simp only [p59SpinNorthAngle, Bool.false_eq_true, ↓reduceIte]
        · refine ⟨hc.trans hδ_le0, ?_⟩
          rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hz4_ne)]
          calc ‖c‖ < δ := hc
            _ < δ₀ / R := by
                rw [lt_div_iff₀ hR0]; nlinarith
            _ = δ₀ * R⁻¹ := div_eq_mul_inv _ _
            _ < δ₀ * ‖z 4‖ := mul_lt_mul_of_pos_left hz4_lo hδ₀
        · refine ⟨?_, ?_⟩
          · rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hz4_ne)]
            calc ‖c‖ < δ := hc
              _ < δ₀ * R⁻¹ := by nlinarith [mul_inv_cancel₀ hR0.ne']
              _ < δ₀ * ‖z 4‖ := mul_lt_mul_of_pos_left hz4_lo hδ₀
          · rw [div_inv_eq_mul, div_mul_cancel₀ _ hz4_ne]
            exact hc.trans hδ_le0
      have hζ_ne : p59SpinNorthAngle σ.2 (z 4) ≠ 0 := by
        cases σ.2 <;> simp [p59SpinNorthAngle, hz4_ne]
      have hζ_hi : ‖p59SpinNorthAngle σ.2 (z 4)‖ < ρ₀ := by
        cases σ.2 <;> simp only [p59SpinNorthAngle, ↓reduceIte, Bool.false_eq_true]
        · exact hz4_hi.trans hR_lt
        · exact htr4.trans hR_lt
      have hζ_inv : ‖(p59SpinNorthAngle σ.2 (z 4))⁻¹‖ < ρ₀ := by
        cases σ.2 <;> simp only [p59SpinNorthAngle, ↓reduceIte, Bool.false_eq_true, inv_inv]
        · exact htr4.trans hR_lt
        · exact hz4_hi.trans hR_lt
      refine ⟨⟨(pi_norm_lt_iff hδ₀).mpr fun k => ?_, hζ_hi⟩, hζ_ne,
        ⟨(pi_norm_lt_iff hδ₀).mpr fun k => ?_, hζ_inv⟩⟩
      · fin_cases k
        · exact (hab a ha).1
        · exact (hab b hb).1
      · fin_cases k
        · exact (hab a ha).2
        · exact (hab b hb).2
    change ((![p59AmbientSpinFoot false σ z 0, p59AmbientSpinFoot false σ z 1], p59AmbientSpinFoot false σ z 2) : CechPt) ∈
      cechOverlapDomain δ₀ ρ₀
    simp only [p59AmbientSpinFoot, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    cases σ.1 <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact hnorm_w (z 0) (z 1) hz.1.1 hz.1.2.1
    · exact hnorm_w (z 1) (z 0) hz.1.2.1 hz.1.1
  have hmaps_neg : τ.1 ≠ σ.1 → MapsTo (p59AmbientSpinFoot true σ) U V := by
    intro hne z hz
    have hj2 : j.2 ≠ i.2 := fun h => hne (by simp [τ, σ, Prod.swap, h])
    have hz2_ne : z 2 ≠ 0 := hz.2.1.2 hj2
    have hz2_hi : ‖z 2‖ < R := hz.1.2.2.2.1
    have htr2 : ‖(z 2)⁻¹‖ < R := by
      have h := hz.2.2.2.2.2.1
      have hval : k5Transition j i z 2 = (z 2)⁻¹ := by
        unfold k5Transition
        by_cases h1 : j.1 = i.1 <;> simp [h1, hj2, k5FlipKappa, k5FlipPi]
      rwa [hval] at h
    have hz2_lo : R⁻¹ < ‖z 2‖ := by
      rw [norm_inv] at htr2
      exact (inv_lt_comm₀ hR0 (norm_pos_iff.mpr hz2_ne)).mpr htr2
    have he_bd : ‖-z 0 - z 2 * z 1 - z 4 * z 3‖ < (1 + 2 * R) * δ := by
      have h0 := hz.1.1; have h1 := hz.1.2.1; have h3 := hz.1.2.2.1
      have h4 := hz.1.2.2.2.2
      calc ‖-z 0 - z 2 * z 1 - z 4 * z 3‖
          ≤ ‖-z 0 - z 2 * z 1‖ + ‖z 4 * z 3‖ := norm_sub_le _ _
        _ ≤ ‖-z 0‖ + ‖z 2 * z 1‖ + ‖z 4 * z 3‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖z 0‖ + ‖z 2‖ * ‖z 1‖ + ‖z 4‖ * ‖z 3‖ := by rw [norm_neg, norm_mul, norm_mul]
        _ < δ + R * δ + R * δ := by
            have m1 : ‖z 2‖ * ‖z 1‖ < R * δ := mul_lt_mul'' hz2_hi h1 (norm_nonneg _) (norm_nonneg _)
            have m2 : ‖z 4‖ * ‖z 3‖ < R * δ := mul_lt_mul'' h4 h3 (norm_nonneg _) (norm_nonneg _)
            linarith
        _ = (1 + 2 * R) * δ := by ring
    have hs_bd : ‖z 3‖ < (1 + 2 * R) * δ := by
      have := hz.1.2.2.1; nlinarith
    let δ' : ℝ := (1 + 2 * R) * δ
    have hδ'_lt : R * δ' < δ₀ := by
      dsimp [δ', δ]
      have h1 : 0 < 4 * R ^ 2 * (1 + 2 * R) := by positivity
      have hR2 : 0 < R * (1 + 2 * R) := by positivity
      rw [mul_div_assoc', mul_div_assoc', div_lt_iff₀ h1]
      nlinarith [mul_pos hδ₀ hR2]
    have hδ'_lt0 : δ' < δ₀ := by nlinarith
    have hnorm_w : ∀ a b : ℂ, ‖a‖ < δ' → ‖b‖ < δ' →
        (![if σ.1 then a / z 2 else a, if σ.1 then b / z 2 else b], p59SpinNorthAngle σ.1 (z 2)) ∈
          cechOverlapDomain δ₀ ρ₀ := by
      intro a b ha hb
      have hab : ∀ c : ℂ, ‖c‖ < δ' → ‖if σ.1 then c / z 2 else c‖ < δ₀ ∧
          ‖(if σ.1 then c / z 2 else c) / p59SpinNorthAngle σ.1 (z 2)‖ < δ₀ := by
        intro c hc
        cases σ.1 <;> simp only [p59SpinNorthAngle, Bool.false_eq_true, ↓reduceIte]
        · refine ⟨hc.trans hδ'_lt0, ?_⟩
          rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hz2_ne)]
          calc ‖c‖ < δ' := hc
            _ < δ₀ * R⁻¹ := by
                have := (lt_div_iff₀ hR0).mpr (by linarith : δ' * R < δ₀)
                rwa [div_eq_mul_inv] at this
            _ < δ₀ * ‖z 2‖ := mul_lt_mul_of_pos_left hz2_lo hδ₀
        · refine ⟨?_, ?_⟩
          · rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hz2_ne)]
            calc ‖c‖ < δ' := hc
              _ < δ₀ * R⁻¹ := by
                  have := (lt_div_iff₀ hR0).mpr (by linarith : δ' * R < δ₀)
                  rwa [div_eq_mul_inv] at this
              _ < δ₀ * ‖z 2‖ := mul_lt_mul_of_pos_left hz2_lo hδ₀
          · rw [div_inv_eq_mul, div_mul_cancel₀ _ hz2_ne]
            exact hc.trans hδ'_lt0
      have hζ_ne : p59SpinNorthAngle σ.1 (z 2) ≠ 0 := by
        cases σ.1 <;> simp [p59SpinNorthAngle, hz2_ne]
      have hζ_hi : ‖p59SpinNorthAngle σ.1 (z 2)‖ < ρ₀ := by
        cases σ.1 <;> simp only [p59SpinNorthAngle, ↓reduceIte, Bool.false_eq_true]
        · exact hz2_hi.trans hR_lt
        · exact htr2.trans hR_lt
      have hζ_inv : ‖(p59SpinNorthAngle σ.1 (z 2))⁻¹‖ < ρ₀ := by
        cases σ.1 <;> simp only [p59SpinNorthAngle, ↓reduceIte, Bool.false_eq_true, inv_inv]
        · exact htr2.trans hR_lt
        · exact hz2_hi.trans hR_lt
      refine ⟨⟨(pi_norm_lt_iff hδ₀).mpr fun k => ?_, hζ_hi⟩, hζ_ne,
        ⟨(pi_norm_lt_iff hδ₀).mpr fun k => ?_, hζ_inv⟩⟩
      · fin_cases k
        · exact (hab a ha).1
        · exact (hab b hb).1
      · fin_cases k
        · exact (hab a ha).2
        · exact (hab b hb).2
    change ((![p59AmbientSpinFoot true σ z 0, p59AmbientSpinFoot true σ z 1], p59AmbientSpinFoot true σ z 2) : CechPt) ∈
      cechOverlapDomain δ₀ ρ₀
    simp only [p59AmbientSpinFoot, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    cases σ.2 <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact hnorm_w (-z 0 - z 2 * z 1 - z 4 * z 3) (z 3) he_bd hs_bd
    · exact hnorm_w (z 3) (-z 0 - z 2 * z 1 - z 4 * z 3) hs_bd he_bd
  -- First summand (positive bare lift difference)
  have htermP : (fun z => (p59SpinChartIndex τ.2 - p59SpinChartIndex σ.2) * p59SpinNorthWeight σ.2 (z 4) *
      (p59SpinLinearRead σ.1 (z 2) (p59OriginalSpinPair a₁ false (p59AmbientSpinFoot false σ z)) -
        p59SpinLinearRead σ.1 (z 2) (p59OriginalSpinPair a₂ false (p59AmbientSpinFoot false σ z)))) ∈
      k5Ideal U (d + 1) := by
    by_cases hne : τ.2 = σ.2
    · refine congrU (d + 1) _ _ (p59_d3a_ideal_zero hU_open (d + 1)) fun _ _ => ?_
      simp [hne]
    · have hj1 : j.1 ≠ i.1 := fun h => hne (by simp [τ, σ, Prod.swap, h])
      have hfoot_an : ∀ k : Fin 3, AnalyticOnNhd ℂ (fun z => p59AmbientSpinFoot false σ z k) U := by
        have hproj : ∀ k : Fin 5, AnalyticOnNhd ℂ (fun z : P9Pt => z k) U := fun k z _ =>
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k).analyticAt z).congr
            (Eventually.of_forall fun _ => rfl)
        intro k z hz
        have hz4 : z 4 ≠ 0 := hz.2.1.1 hj1
        fin_cases k <;> simp [p59AmbientSpinFoot, p59SpinNorthAngle]
        · cases σ.2 <;> cases σ.1 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact hproj 0 z hz
          · exact hproj 1 z hz
          · exact p59_d3a_an_div (hproj 0 z hz) (hproj 4 z hz) hz4
          · exact p59_d3a_an_div (hproj 1 z hz) (hproj 4 z hz) hz4
        · cases σ.2 <;> cases σ.1 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact hproj 1 z hz
          · exact hproj 0 z hz
          · exact p59_d3a_an_div (hproj 1 z hz) (hproj 4 z hz) hz4
          · exact p59_d3a_an_div (hproj 0 z hz) (hproj 4 z hz) hz4
        · cases σ.2 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact hproj 4 z hz
          · exact p59_d3a_an_inv (hproj 4 z hz) hz4
      have hfoot_zero : ∀ z ∈ U, (∀ k ∈ k5NormalIdx, z k = 0) →
          ∀ k ∈ ({0, 1} : Finset (Fin 3)), p59AmbientSpinFoot false σ z k = 0 := by
        intro z _ hzS k hk
        have h0 : z 0 = 0 := hzS 0 (by simp [k5NormalIdx])
        have h1 : z 1 = 0 := hzS 1 (by simp [k5NormalIdx])
        fin_cases k <;> simp [p59AmbientSpinFoot, h0, h1] at hk ⊢
      have hD0_id : k5PD 0 FdiffP ∈ k5BaseIdeal V (d + 4) := (hId 3 {0, 1} V hV_open).2.2.2.2.2.2.2.1 (d + 4) _ 0 hFP_ideal
      have hD1_id : k5PD 1 FdiffP ∈ k5BaseIdeal V (d + 4) := (hId 3 {0, 1} V hV_open).2.2.2.2.2.2.2.1 (d + 4) _ 1 hFP_ideal
      have hpull0 : (fun z => k5PD 0 FdiffP (p59AmbientSpinFoot false σ z)) ∈ k5Ideal U (d + 1) :=
        hCalc.2.2.2.2.1 5 k5NormalIdx U hU_open _ (by omega : d + 1 ≤ d + 4)
          (p59_d3a_fixed_pullback hCalc hId (d + 4) _ hU_open hV_open hfoot_an (hmaps_pos hne) hfoot_zero hD0_id)
      have hpull1 : (fun z => k5PD 1 FdiffP (p59AmbientSpinFoot false σ z)) ∈ k5Ideal U (d + 1) :=
        hCalc.2.2.2.2.1 5 k5NormalIdx U hU_open _ (by omega : d + 1 ≤ d + 4)
          (p59_d3a_fixed_pullback hCalc hId (d + 4) _ hU_open hV_open hfoot_an (hmaps_pos hne) hfoot_zero hD1_id)
      have hD_eq : ∀ (idx : Fin 3) (w : P9Base), w ∈ V →
          p9BaseD idx (fun y => residueEncoderPlus (generationPlus a₁) (![y 0, y 1], y 2)) w -
          p9BaseD idx (fun y => residueEncoderPlus (generationPlus a₂) (![y 0, y 1], y 2)) w =
            k5PD idx FdiffP w := by
        intro idx w hw
        have hd1 : DifferentiableAt ℂ (fun y : P9Base => residueEncoderPlus (generationPlus a₁) (![y 0, y 1], y 2)) w :=
          ((hD₁P.mono hsub₁).comp hemb_diff.differentiableOn (fun _ h => h) w hw).differentiableAt (hV_open.mem_nhds hw)
        have hd2 : DifferentiableAt ℂ (fun y : P9Base => residueEncoderPlus (generationPlus a₂) (![y 0, y 1], y 2)) w :=
          ((hD₂P.mono hsub₂).comp hemb_diff.differentiableOn (fun _ h => h) w hw).differentiableAt (hV_open.mem_nhds hw)
        simp only [p9BaseD, k5PD, FdiffP]
        rw [fderiv_fun_sub hd1 hd2, sub_apply]
      have hcoef1 : AnalyticOnNhd ℂ (fun z : P9Pt => (p59SpinChartIndex τ.2 - p59SpinChartIndex σ.2) *
          p59SpinNorthWeight σ.2 (z 4) * (if σ.1 then z 2 else 1)) U := by
        intro z _
        have h4 : AnalyticAt ℂ (fun w : P9Pt => p59SpinNorthWeight σ.2 (w 4)) z := by
          cases σ.2 <;> simp only [p59SpinNorthWeight, ↓reduceIte, Bool.false_eq_true]
          · exact analyticAt_const
          · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4).analyticAt z).congr
              (Eventually.of_forall fun _ => rfl)
        have h2 : AnalyticAt ℂ (fun w : P9Pt => if σ.1 then w 2 else (1 : ℂ)) z := by
          cases σ.1 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact analyticAt_const
          · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt z).congr
              (Eventually.of_forall fun _ => rfl)
        exact p59_d3a_an_mul (p59_d3a_an_mul analyticAt_const h4) h2
      have hcoef2 : AnalyticOnNhd ℂ (fun z : P9Pt => (p59SpinChartIndex τ.2 - p59SpinChartIndex σ.2) *
          p59SpinNorthWeight σ.2 (z 4) * (if σ.1 then -1 else -z 2)) U := by
        intro z _
        have h4 : AnalyticAt ℂ (fun w : P9Pt => p59SpinNorthWeight σ.2 (w 4)) z := by
          cases σ.2 <;> simp only [p59SpinNorthWeight, ↓reduceIte, Bool.false_eq_true]
          · exact analyticAt_const
          · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4).analyticAt z).congr
              (Eventually.of_forall fun _ => rfl)
        have h2 : AnalyticAt ℂ (fun w : P9Pt => if σ.1 then (-1 : ℂ) else -w 2) z := by
          cases σ.1 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact p59_d3a_an_neg (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt z).congr
              (Eventually.of_forall fun _ => rfl))
          · exact analyticAt_const
        exact p59_d3a_an_mul (p59_d3a_an_mul analyticAt_const h4) h2
      have hsum_mem := (addSubU (d + 1) _ _
        (zero_add (d + 1) ▸ mulU 0 (d + 1) _ _ ((c0U _).2 hcoef1) hpull1)
        (zero_add (d + 1) ▸ mulU 0 (d + 1) _ _ ((c0U _).2 hcoef2) hpull0)).1
      refine congrU (d + 1) _ _ hsum_mem fun z hz => ?_
      have h0 := hD_eq 0 (p59AmbientSpinFoot false σ z) (hmaps_pos hne hz)
      have h1 := hD_eq 1 (p59AmbientSpinFoot false σ z) (hmaps_pos hne hz)
      change _ * k5PD 1 FdiffP _ + _ * k5PD 0 FdiffP _ = _
      rw [← h0, ← h1]
      simp only [p59OriginalSpinPair, p59SpinLinearRead, Bool.false_eq_true, ↓reduceIte]
      cases σ.1 <;> simp <;> ring
  -- Second summand (negative bare lift difference)
  have htermM : (fun z => (p59SpinChartIndex τ.1 - p59SpinChartIndex σ.1) * p59SpinNorthWeight σ.1 (z 2) *
      (p59SpinLinearRead σ.2 (z 4) (p59OriginalSpinPair a₁ true (p59AmbientSpinFoot true σ z)) -
        p59SpinLinearRead σ.2 (z 4) (p59OriginalSpinPair a₂ true (p59AmbientSpinFoot true σ z)))) ∈
      k5Ideal U (d + 1) := by
    by_cases hne : τ.1 = σ.1
    · refine congrU (d + 1) _ _ (p59_d3a_ideal_zero hU_open (d + 1)) fun _ _ => ?_
      simp [hne]
    · have hj2 : j.2 ≠ i.2 := fun h => hne (by simp [τ, σ, Prod.swap, h])
      have hfoot_an : ∀ k : Fin 3, AnalyticOnNhd ℂ (fun z => p59AmbientSpinFoot true σ z k) U := by
        have hproj : ∀ k : Fin 5, AnalyticOnNhd ℂ (fun z : P9Pt => z k) U := fun k z _ =>
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k).analyticAt z).congr
            (Eventually.of_forall fun _ => rfl)
        have he_an : AnalyticOnNhd ℂ (fun z : P9Pt => -z 0 - z 2 * z 1 - z 4 * z 3) U := fun z hz =>
          p59_d3a_an_sub (p59_d3a_an_sub (p59_d3a_an_neg (hproj 0 z hz)) (p59_d3a_an_mul (hproj 2 z hz) (hproj 1 z hz)))
            (p59_d3a_an_mul (hproj 4 z hz) (hproj 3 z hz))
        intro k z hz
        have hz2 : z 2 ≠ 0 := hz.2.1.2 hj2
        fin_cases k <;> simp [p59AmbientSpinFoot, p59SpinNorthAngle]
        · cases σ.1 <;> cases σ.2 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact he_an z hz
          · exact hproj 3 z hz
          · exact p59_d3a_an_div (he_an z hz) (hproj 2 z hz) hz2
          · exact p59_d3a_an_div (hproj 3 z hz) (hproj 2 z hz) hz2
        · cases σ.1 <;> cases σ.2 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact hproj 3 z hz
          · exact he_an z hz
          · exact p59_d3a_an_div (hproj 3 z hz) (hproj 2 z hz) hz2
          · exact p59_d3a_an_div (he_an z hz) (hproj 2 z hz) hz2
        · cases σ.1 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact hproj 2 z hz
          · exact p59_d3a_an_inv (hproj 2 z hz) hz2
      have hfoot_zero : ∀ z ∈ U, (∀ k ∈ k5NormalIdx, z k = 0) →
          ∀ k ∈ ({0, 1} : Finset (Fin 3)), p59AmbientSpinFoot true σ z k = 0 := by
        intro z _ hzS k hk
        have h0 : z 0 = 0 := hzS 0 (by simp [k5NormalIdx])
        have h1 : z 1 = 0 := hzS 1 (by simp [k5NormalIdx])
        have h3 : z 3 = 0 := hzS 3 (by simp [k5NormalIdx])
        fin_cases k <;> simp [p59AmbientSpinFoot, h0, h1, h3] at hk ⊢
      have hD0_id : k5PD 0 FdiffM ∈ k5BaseIdeal V (d + 4) := (hId 3 {0, 1} V hV_open).2.2.2.2.2.2.2.1 (d + 4) _ 0 hFM_ideal
      have hD1_id : k5PD 1 FdiffM ∈ k5BaseIdeal V (d + 4) := (hId 3 {0, 1} V hV_open).2.2.2.2.2.2.2.1 (d + 4) _ 1 hFM_ideal
      have hpull0 : (fun z => k5PD 0 FdiffM (p59AmbientSpinFoot true σ z)) ∈ k5Ideal U (d + 1) :=
        hCalc.2.2.2.2.1 5 k5NormalIdx U hU_open _ (by omega : d + 1 ≤ d + 4)
          (p59_d3a_fixed_pullback hCalc hId (d + 4) _ hU_open hV_open hfoot_an (hmaps_neg hne) hfoot_zero hD0_id)
      have hpull1 : (fun z => k5PD 1 FdiffM (p59AmbientSpinFoot true σ z)) ∈ k5Ideal U (d + 1) :=
        hCalc.2.2.2.2.1 5 k5NormalIdx U hU_open _ (by omega : d + 1 ≤ d + 4)
          (p59_d3a_fixed_pullback hCalc hId (d + 4) _ hU_open hV_open hfoot_an (hmaps_neg hne) hfoot_zero hD1_id)
      have hD_eq : ∀ (idx : Fin 3) (w : P9Base), w ∈ V →
          p9BaseD idx (fun y => derivedDualClass (residueMinusArray (generationMinus a₁)) (![y 0, y 1], y 2)) w -
          p9BaseD idx (fun y => derivedDualClass (residueMinusArray (generationMinus a₂)) (![y 0, y 1], y 2)) w =
            k5PD idx FdiffM w := by
        intro idx w hw
        have hd1 : DifferentiableAt ℂ (fun y : P9Base => derivedDualClass (residueMinusArray (generationMinus a₁)) (![y 0, y 1], y 2)) w :=
          ((hD₁M.mono hsub₁).comp hemb_diff.differentiableOn (fun _ h => h) w hw).differentiableAt (hV_open.mem_nhds hw)
        have hd2 : DifferentiableAt ℂ (fun y : P9Base => derivedDualClass (residueMinusArray (generationMinus a₂)) (![y 0, y 1], y 2)) w :=
          ((hD₂M.mono hsub₂).comp hemb_diff.differentiableOn (fun _ h => h) w hw).differentiableAt (hV_open.mem_nhds hw)
        simp only [p9BaseD, k5PD, FdiffM]
        rw [fderiv_fun_sub hd1 hd2, sub_apply]
      have hcoef1 : AnalyticOnNhd ℂ (fun z : P9Pt => (p59SpinChartIndex τ.1 - p59SpinChartIndex σ.1) *
          p59SpinNorthWeight σ.1 (z 2) * (if σ.2 then -z 4 else -1)) U := by
        intro z _
        have h2 : AnalyticAt ℂ (fun w : P9Pt => p59SpinNorthWeight σ.1 (w 2)) z := by
          cases σ.1 <;> simp only [p59SpinNorthWeight, ↓reduceIte, Bool.false_eq_true]
          · exact analyticAt_const
          · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt z).congr
              (Eventually.of_forall fun _ => rfl)
        have h4 : AnalyticAt ℂ (fun w : P9Pt => if σ.2 then -w 4 else (-1 : ℂ)) z := by
          cases σ.2 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact analyticAt_const
          · exact p59_d3a_an_neg (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4).analyticAt z).congr
              (Eventually.of_forall fun _ => rfl))
        exact p59_d3a_an_mul (p59_d3a_an_mul analyticAt_const h2) h4
      have hcoef2 : AnalyticOnNhd ℂ (fun z : P9Pt => (p59SpinChartIndex τ.1 - p59SpinChartIndex σ.1) *
          p59SpinNorthWeight σ.1 (z 2) * (if σ.2 then 1 else z 4)) U := by
        intro z _
        have h2 : AnalyticAt ℂ (fun w : P9Pt => p59SpinNorthWeight σ.1 (w 2)) z := by
          cases σ.1 <;> simp only [p59SpinNorthWeight, ↓reduceIte, Bool.false_eq_true]
          · exact analyticAt_const
          · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt z).congr
              (Eventually.of_forall fun _ => rfl)
        have h4 : AnalyticAt ℂ (fun w : P9Pt => if σ.2 then (1 : ℂ) else w 4) z := by
          cases σ.2 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4).analyticAt z).congr
              (Eventually.of_forall fun _ => rfl)
          · exact analyticAt_const
        exact p59_d3a_an_mul (p59_d3a_an_mul analyticAt_const h2) h4
      have hsum_mem := (addSubU (d + 1) _ _
        (zero_add (d + 1) ▸ mulU 0 (d + 1) _ _ ((c0U _).2 hcoef1) hpull1)
        (zero_add (d + 1) ▸ mulU 0 (d + 1) _ _ ((c0U _).2 hcoef2) hpull0)).1
      refine congrU (d + 1) _ _ hsum_mem fun z hz => ?_
      have h0 := hD_eq 0 (p59AmbientSpinFoot true σ z) (hmaps_neg hne hz)
      have h1 := hD_eq 1 (p59AmbientSpinFoot true σ z) (hmaps_neg hne hz)
      change _ * k5PD 1 FdiffM _ + _ * k5PD 0 FdiffM _ = _
      rw [← h0, ← h1]
      simp only [p59OriginalSpinPair, p59SpinLinearRead, ↓reduceIte]
      cases σ.2 <;> simp <;> ring
  refine congrU (d + 1) _ _ (addSubU (d + 1) _ _ htermP htermM).1 fun z _ => ?_
  change _ + _ = p59FirstLiftLog a₁ i j z - p59FirstLiftLog a₂ i j z
  simp only [p59FirstLiftLog, σ, τ]
  ring

/-! ## Section 4: Clause 4 (`generationPointFromLog` filtration via Eq. (37) D1) -/

private theorem p59_d3a_contactField_ideal_left
    (hId : T_5_ideal_calculus) {V : Set P9Pt} (hV : IsOpen V) (D : ℕ)
    {δh g : P9Pt → ℂ} (hδh : δh ∈ k5Ideal V (D + 2)) (hg : AnalyticOnNhd ℂ g V) :
    p9ContactField δh g ∈ k5Ideal V (D + 1) := by
  obtain ⟨c0, step, addSub, mul, gen, _, pdAn, pdDrop, pdTang, congr, _, _⟩ := hId 5 k5NormalIdx V hV
  have hδh1 : δh ∈ k5Ideal V (D + 1) := step (D + 1) _ hδh
  have h2_an : AnalyticOnNhd ℂ (fun x : P9Pt => x 2) V := fun x _ =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt x).congr
      (Eventually.of_forall fun _ => rfl)
  have h0_id : k5PD 0 δh ∈ k5Ideal V (D + 1) := pdDrop (D + 1) _ 0 hδh
  have h1_id : k5PD 1 δh ∈ k5Ideal V (D + 1) := pdDrop (D + 1) _ 1 hδh
  have h2_id : k5PD 2 δh ∈ k5Ideal V (D + 1) := step (D + 1) _ (pdTang (D + 2) _ 2 (by decide) hδh)
  have h3_id : k5PD 3 δh ∈ k5Ideal V (D + 1) := pdDrop (D + 1) _ 3 hδh
  have h4_id : k5PD 4 δh ∈ k5Ideal V (D + 1) := step (D + 1) _ (pdTang (D + 2) _ 4 (by decide) hδh)
  have ht1 : (fun x => (δh x - x 2 * p9D 2 δh x - x 3 * p9D 3 δh x) * p9D 0 g x) ∈ k5Ideal V (D + 1) := by
    have ha := (addSub (D + 1) _ _ hδh1 (zero_add (D + 1) ▸ mul 0 (D + 1) _ _ ((c0 _).2 h2_an) h2_id)).2
    have hb := (addSub (D + 1) _ _ ha (step (D + 1) _ (add_comm (D + 1) 1 ▸ mul 1 (D + 1) _ _ (gen 3 (by decide)) h3_id))).2
    exact congr (D + 1) _ _ (add_zero (D + 1) ▸ mul (D + 1) 0 _ _ hb ((c0 _).2 (pdAn g 0 hg))) fun _ _ => rfl
  have ht2 : (fun x => p9D 2 δh x * p9D 1 g x) ∈ k5Ideal V (D + 1) :=
    congr (D + 1) _ _ (add_zero (D + 1) ▸ mul (D + 1) 0 _ _ h2_id ((c0 _).2 (pdAn g 1 hg))) fun _ _ => rfl
  have ht3 : (fun x => p9D 3 δh x * p9D 4 g x) ∈ k5Ideal V (D + 1) :=
    congr (D + 1) _ _ (add_zero (D + 1) ▸ mul (D + 1) 0 _ _ h3_id ((c0 _).2 (pdAn g 4 hg))) fun _ _ => rfl
  have ht4 : (fun x => (x 2 * p9D 0 δh x - p9D 1 δh x) * p9D 2 g x) ∈ k5Ideal V (D + 1) := by
    have ha := (addSub (D + 1) _ _ (zero_add (D + 1) ▸ mul 0 (D + 1) _ _ ((c0 _).2 h2_an) h0_id) h1_id).2
    exact congr (D + 1) _ _ (add_zero (D + 1) ▸ mul (D + 1) 0 _ _ ha ((c0 _).2 (pdAn g 2 hg))) fun _ _ => rfl
  have ht5 : (fun x => (x 3 * p9D 0 δh x - p9D 4 δh x) * p9D 3 g x) ∈ k5Ideal V (D + 1) := by
    have ha := (addSub (D + 1) _ _ (step (D + 1) _ (add_comm (D + 1) 1 ▸ mul 1 (D + 1) _ _ (gen 3 (by decide)) h0_id)) h4_id).2
    exact congr (D + 1) _ _ (add_zero (D + 1) ▸ mul (D + 1) 0 _ _ ha ((c0 _).2 (pdAn g 3 hg))) fun _ _ => rfl
  have h12 := (addSub (D + 1) _ _ ht1 ht2).1
  have h123 := (addSub (D + 1) _ _ h12 ht3).1
  have h1234 := (addSub (D + 1) _ _ h123 ht4).1
  exact congr (D + 1) _ _ (addSub (D + 1) _ _ h1234 ht5).1 fun _ _ => rfl

private theorem p59_d3a_contactField_ideal_right
    (hD1 : T_5_9_poisson_ideal_filtration_v1) (hId : T_5_ideal_calculus)
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    {V : Set P9Pt} (hV : IsOpen V) (D : ℕ)
    {h δg : P9Pt → ℂ} (hh : h ∈ k5CubicGauge V) (hδg : δg ∈ k5Ideal V (D + 1)) :
    p9ContactField h δg ∈ k5Ideal V (D + 1) := by
  obtain ⟨_, _, addSub, mul, _, _, _, pdDrop, _, congr, _, _⟩ := hId 5 k5NormalIdx V hV
  have hbr : p9Bracket h δg ∈ k5Ideal V (3 + (D + 1) - 1) :=
    hD1 V hV 3 (D + 1) (by omega) (Nat.succ_pos D) h δg hh hδg
  have hbr' : p9Bracket h δg ∈ k5Ideal V (D + 1) :=
    hCalc.2.2.2.2.1 5 k5NormalIdx V hV _ (by omega : D + 1 ≤ 3 + (D + 1) - 1) hbr
  have hpd0 : p9D 0 h ∈ k5Ideal V 2 := pdDrop 2 h 0 hh
  have hmul : (fun x => p9D 0 h x * δg x) ∈ k5Ideal V (D + 1) :=
    hCalc.2.2.2.2.1 5 k5NormalIdx V hV _ (by omega : D + 1 ≤ 2 + (D + 1))
      (mul 2 (D + 1) _ _ hpd0 hδg)
  exact congr (D + 1) _ _ (addSub (D + 1) _ _ hbr' hmul).1 fun x _ => by
    change p9Bracket h δg x + p9D 0 h x * δg x = p9ContactField h δg x
    simp [p9Bracket]

private theorem p59_d3a_contactField_analytic
    (hId : T_5_ideal_calculus) {V : Set P9Pt} (hV : IsOpen V)
    {h g : P9Pt → ℂ} (hh : AnalyticOnNhd ℂ h V) (hg : AnalyticOnNhd ℂ g V) :
    AnalyticOnNhd ℂ (p9ContactField h g) V := by
  obtain ⟨c0, _, addSub, mul, _, _, pdAn, _, _, _, _, _⟩ := hId 5 k5NormalIdx V hV
  have hproj : ∀ k : Fin 5, AnalyticOnNhd ℂ (fun x : P9Pt => x k) V := fun k x _ =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k).analyticAt x).congr
      (Eventually.of_forall fun _ => rfl)
  intro x hx
  have hpa : ∀ k : Fin 5, AnalyticAt ℂ (p9D k h) x := fun k => pdAn h k hh x hx
  have hga : ∀ k : Fin 5, AnalyticAt ℂ (p9D k g) x := fun k => pdAn g k hg x hx
  exact p59_d3a_an_add
    (p59_d3a_an_add
      (p59_d3a_an_add
        (p59_d3a_an_add
          (p59_d3a_an_mul
            (p59_d3a_an_sub (p59_d3a_an_sub (hh x hx) (p59_d3a_an_mul (hproj 2 x hx) (hpa 2)))
              (p59_d3a_an_mul (hproj 3 x hx) (hpa 3))) (hga 0))
          (p59_d3a_an_mul (hpa 2) (hga 1)))
        (p59_d3a_an_mul (hpa 3) (hga 4)))
      (p59_d3a_an_mul (p59_d3a_an_sub (p59_d3a_an_mul (hproj 2 x hx) (hpa 0)) (hpa 1)) (hga 2)))
    (p59_d3a_an_mul (p59_d3a_an_sub (p59_d3a_an_mul (hproj 3 x hx) (hpa 0)) (hpa 4)) (hga 3))

private theorem p59_d3a_jetCoeff_logAction
    (hBasic : T_5_jet_coeff_basic)
    (N : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra N) (z : P9Pt) (l : ℕ) (hl : l ≤ N) :
    jetCoeff N (generationLogAction N h f z) l =
      ∑ k ∈ Finset.range l,
        p9ContactField (h (k + 1)) (fun w => jetCoeff N (f w) (l - (k + 1))) z := by
  have hzero : jetCoeff N 0 l = 0 := by
    have h0 := (hBasic N).2.2.2.1 0 l
    rw [map_zero] at h0; simpa using h0
  have hsum : ∀ (s : Finset ℕ) (a : ℕ → JetAlgebra N),
      jetCoeff N (∑ t ∈ s, a t) l = ∑ t ∈ s, jetCoeff N (a t) l := by
    intro s a; induction s using Finset.induction with
    | empty => simp [hzero]
    | @insert t s' ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, (hBasic N).1, ih]
  unfold generationLogAction
  rw [hsum (Finset.range N)]
  have hinner : ∀ k ∈ Finset.range N,
      jetCoeff N (∑ m ∈ Finset.range (N + 1),
        algebraMap ℂ (JetAlgebra N) (p9ContactField (h (k + 1)) (fun w => jetCoeff N (f w) m) z) *
          parameter N ^ (k + 1 + m)) l =
      if k < l then p9ContactField (h (k + 1)) (fun w => jetCoeff N (f w) (l - (k + 1))) z else 0 := by
    intro k _
    rw [hsum (Finset.range (N + 1))]
    have hterm : ∀ m ∈ Finset.range (N + 1),
        jetCoeff N (algebraMap ℂ (JetAlgebra N) (p9ContactField (h (k + 1)) (fun w => jetCoeff N (f w) m) z) *
          parameter N ^ (k + 1 + m)) l =
        if l = k + 1 + m then p9ContactField (h (k + 1)) (fun w => jetCoeff N (f w) m) z else 0 := by
      intro m _
      rw [← Algebra.smul_def, (hBasic N).2.1]
      by_cases hleN : k + 1 + m ≤ N
      · rw [(hBasic N).2.2.2.2.1 (k + 1 + m) l hleN]
        by_cases hlm : l = k + 1 + m
        · simp [hlm]
        · simp [hlm]
      · have hgt : N + 1 ≤ k + 1 + m := by omega
        have hpow0 : parameter N ^ (k + 1 + m) = 0 := by
          have hadd : (N + 1) + (k + 1 + m - (N + 1)) = k + 1 + m := by omega
          rw [← hadd, pow_add, parameter_pow_succ, zero_mul]
        have hne : l ≠ k + 1 + m := by omega
        rw [hpow0, hzero, mul_zero]; simp only [hne, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm]
    by_cases hkl : k < l
    · simp only [hkl, ↓reduceIte]
      rw [Finset.sum_eq_single (l - (k + 1))]
      · have h1 : l = k + 1 + (l - (k + 1)) := by omega
        simp only [← h1, ↓reduceIte]
      · intro m _ hne
        have hne2 : l ≠ k + 1 + m := by omega
        simp [hne2]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hkl, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hne : l ≠ k + 1 + m := by omega
      simp [hne]
  rw [Finset.sum_congr rfl hinner]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range N).filter (fun k => k < l) = Finset.range l := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]

private theorem p59_d3a_clause4_pointFromLog
    (hD1 : T_5_9_poisson_ideal_filtration_v1)
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1) (hId : T_5_ideal_calculus)
    (hBasic : T_5_jet_coeff_basic)
    (N D : ℕ) (i j : K5Chart) (U V : Set P9Pt)
    (hU : IsOpen U) (hV : IsOpen V) (hUov : U ⊆ k5Overlap i j)
    (hMaps : MapsTo (k5Transition i j) U V)
    (h₁ h₂ : ℕ → P9Pt → ℂ)
    (hCub : ∀ k < N, h₁ (k + 1) ∈ k5CubicGauge V ∧ h₂ (k + 1) ∈ k5CubicGauge V)
    (hDiff : ∀ k < N, (fun w => h₁ (k + 1) w - h₂ (k + 1) w) ∈ k5Ideal V (D + 2))
    (q : Fin 5) :
    ContactNormalJetEq N D U
      (fun z => generationPointFromLog N h₁ i j z q)
      (fun z => generationPointFromLog N h₂ i j z q) := by
  let f₀ : P9Pt → JetAlgebra N := fun w => algebraMap ℂ _ (w q)
  have hf₀_an : ∀ l ≤ N, AnalyticOnNhd ℂ (fun w => jetCoeff N (f₀ w) l) V := by
    intro l _
    have hrew : (fun w => jetCoeff N (f₀ w) l) = fun w => if l = 0 then w q else 0 := by
      funext w
      have h := (hBasic N).2.2.2.1 (w q) l
      simpa [f₀] using h
    rw [hrew]
    by_cases hl : l = 0
    · simp only [hl, ↓reduceIte]
      intro w _
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) q).analyticAt w).congr
        (Eventually.of_forall fun _ => rfl)
    · simp only [hl, ↓reduceIte]; exact analyticOnNhd_const
  -- Induction on iterate count `n`: both iterates are analytic and their difference lies in `k5Ideal V (D + 1)`!
  have hIter : ∀ n : ℕ,
      (∀ l ≤ N, AnalyticOnNhd ℂ (fun w => jetCoeff N (((generationLogAction N h₁)^[n]) f₀ w) l) V) ∧
      (∀ l ≤ N, AnalyticOnNhd ℂ (fun w => jetCoeff N (((generationLogAction N h₂)^[n]) f₀ w) l) V) ∧
      ∀ l ≤ N, (fun w => jetCoeff N (((generationLogAction N h₁)^[n]) f₀ w -
          ((generationLogAction N h₂)^[n]) f₀ w) l) ∈ k5Ideal V (D + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hf₀_an, hf₀_an, fun l _ => ?_⟩
      refine (hId 5 k5NormalIdx V hV).2.2.2.2.2.2.2.2.2.1 (D + 1) _ _ (p59_d3a_ideal_zero hV (D + 1)) fun w _ => ?_
      have h0 := (hBasic N).2.2.2.1 0 l; rw [map_zero] at h0
      simpa using h0.symm
    | succ n ih =>
      obtain ⟨hAn1, hAn2, hIdDiff⟩ := ih
      let u₁ := (generationLogAction N h₁)^[n] f₀
      let u₂ := (generationLogAction N h₂)^[n] f₀
      have hstep_an : ∀ (h : ℕ → P9Pt → ℂ) (u : P9Pt → JetAlgebra N),
          (∀ k < N, h (k + 1) ∈ k5CubicGauge V) →
          (∀ l ≤ N, AnalyticOnNhd ℂ (fun w => jetCoeff N (u w) l) V) →
          ∀ l ≤ N, AnalyticOnNhd ℂ (fun w => jetCoeff N (generationLogAction N h u w) l) V := by
        intro h u hh hu l hl
        have hrew : (fun w => jetCoeff N (generationLogAction N h u w) l) =
            fun w => ∑ k ∈ Finset.range l,
              p9ContactField (h (k + 1)) (fun y => jetCoeff N (u y) (l - (k + 1))) w :=
          funext fun w => p59_d3a_jetCoeff_logAction hBasic N h u w l hl
        rw [hrew]
        intro w hw
        refine p59_d3a_an_finset_sum (Finset.range l) _ fun k hk => ?_
        have hkN : k < N := by have := Finset.mem_range.mp hk; omega
        have hh_an : AnalyticOnNhd ℂ (h (k + 1)) V :=
          ((hId 5 k5NormalIdx V hV).1 _).1 (hCalc.2.2.2.2.1 5 k5NormalIdx V hV _ (by omega : 0 ≤ 3) (hh k hkN))
        exact p59_d3a_contactField_analytic hId hV hh_an (hu (l - (k + 1)) (by omega)) w hw
      refine ⟨?_, ?_, ?_⟩
      · intro l hl
        simpa only [Function.iterate_succ_apply'] using hstep_an h₁ u₁ (fun k hk => (hCub k hk).1) hAn1 l hl
      · intro l hl
        simpa only [Function.iterate_succ_apply'] using hstep_an h₂ u₂ (fun k hk => (hCub k hk).2) hAn2 l hl
      · intro l hl
        simp only [Function.iterate_succ_apply']
        obtain ⟨_, _, addSubV, _, _, _, _, _, _, congrV, _, _⟩ := hId 5 k5NormalIdx V hV
        have hsum_mem : (fun w => ∑ k ∈ Finset.range l,
            (p9ContactField (fun y => h₁ (k + 1) y - h₂ (k + 1) y) (fun y => jetCoeff N (u₁ y) (l - (k + 1))) w +
             p9ContactField (h₂ (k + 1)) (fun y => jetCoeff N (u₁ y - u₂ y) (l - (k + 1))) w)) ∈
            k5Ideal V (D + 1) := by
          refine p59_d3a_ideal_finset_sum hId hV (D + 1) (Finset.range l) _ fun k hk => ?_
          have hkN : k < N := by have := Finset.mem_range.mp hk; omega
          have ht1 := p59_d3a_contactField_ideal_left hId hV D (hDiff k hkN) (hAn1 (l - (k + 1)) (by omega))
          have ht2 := p59_d3a_contactField_ideal_right hD1 hId hCalc hV D (hCub k hkN).2
            (hIdDiff (l - (k + 1)) (by omega))
          exact (addSubV (D + 1) _ _ ht1 ht2).1
        refine congrV (D + 1) _ _ hsum_mem fun w hw => ?_
        have hsub : jetCoeff N (generationLogAction N h₁ u₁ w - generationLogAction N h₂ u₂ w) l =
            jetCoeff N (generationLogAction N h₁ u₁ w) l - jetCoeff N (generationLogAction N h₂ u₂ w) l := by
          have h1 := (hBasic N).1 (generationLogAction N h₁ u₁ w - generationLogAction N h₂ u₂ w)
            (generationLogAction N h₂ u₂ w) l
          rw [sub_add_cancel] at h1; linear_combination h1.symm
        rw [hsub, p59_d3a_jetCoeff_logAction hBasic N h₁ u₁ w l hl,
          p59_d3a_jetCoeff_logAction hBasic N h₂ u₂ w l hl, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkN : k < N := by have := Finset.mem_range.mp hk; omega
        have hh1_an : AnalyticOnNhd ℂ (h₁ (k + 1)) V :=
          ((hId 5 k5NormalIdx V hV).1 _).1 (hCalc.2.2.2.2.1 5 k5NormalIdx V hV _ (by omega : 0 ≤ 3) (hCub k hkN).1)
        have hh2_an : AnalyticOnNhd ℂ (h₂ (k + 1)) V :=
          ((hId 5 k5NormalIdx V hV).1 _).1 (hCalc.2.2.2.2.1 5 k5NormalIdx V hV _ (by omega : 0 ≤ 3) (hCub k hkN).2)
        have hu1_an := hAn1 (l - (k + 1)) (by omega)
        have hu2_an := hAn2 (l - (k + 1)) (by omega)
        have hu_sub : (fun y => jetCoeff N (u₁ y - u₂ y) (l - (k + 1))) =
            fun y => jetCoeff N (u₁ y) (l - (k + 1)) - jetCoeff N (u₂ y) (l - (k + 1)) := by
          funext y
          have h1 := (hBasic N).1 (u₁ y - u₂ y) (u₂ y) (l - (k + 1))
          rw [sub_add_cancel] at h1; linear_combination h1.symm
        rw [hu_sub]
        have hpd_sub : ∀ (a b : P9Pt → ℂ), AnalyticOnNhd ℂ a V → AnalyticOnNhd ℂ b V →
            ∀ r : Fin 5, p9D r (fun y => a y - b y) w = p9D r a w - p9D r b w := fun a b ha hb r => by
          simp only [p9D]
          rw [fderiv_fun_sub (ha w hw).differentiableAt (hb w hw).differentiableAt, sub_apply]
        simp only [p9ContactField,
          hpd_sub (h₁ (k + 1)) (h₂ (k + 1)) hh1_an hh2_an,
          hpd_sub (fun y => jetCoeff N (u₁ y) (l - (k + 1))) (fun y => jetCoeff N (u₂ y) (l - (k + 1))) hu1_an hu2_an]
        ring
  -- Now sum over `n ∈ Finset.range (N + 1)` on `V` and pull back along `k5Transition i j : U → V`!
  have htr_an : ∀ r : Fin 5, AnalyticOnNhd ℂ (fun z => k5Transition i j z r) U := by
    have hproj : ∀ r : Fin 5, AnalyticOnNhd ℂ (fun z : P9Pt => z r) U := fun r z _ =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) r).analyticAt z).congr
        (Eventually.of_forall fun _ => rfl)
    have hfk : ∀ z ∈ U, i.2 ≠ j.2 → ∀ r : Fin 5, AnalyticAt ℂ (fun y => k5FlipKappa y r) z := by
      intro z hz hne r
      have hz2 : z 2 ≠ 0 := (hUov hz).2 hne
      fin_cases r <;> simp [k5FlipKappa]
      · exact hproj 1 z hz
      · exact hproj 0 z hz
      · exact p59_d3a_an_inv (hproj 2 z hz) hz2
      · exact p59_d3a_an_div (hproj 3 z hz) (hproj 2 z hz) hz2
      · exact hproj 4 z hz
    have hfp : ∀ y : P9Pt, y 4 ≠ 0 → ∀ r : Fin 5, AnalyticAt ℂ (fun w => k5FlipPi w r) y := by
      intro y hy4 r
      have hp : ∀ k : Fin 5, AnalyticAt ℂ (fun w : P9Pt => w k) y := fun k =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k).analyticAt y).congr
          (Eventually.of_forall fun _ => rfl)
      fin_cases r <;> simp [k5FlipPi]
      · exact p59_d3a_an_div (hp 0) (hp 4) hy4
      · exact p59_d3a_an_div (hp 1) (hp 4) hy4
      · exact hp 2
      · exact (p59_d3a_an_neg (p59_d3a_an_add (p59_d3a_an_add (hp 0) (p59_d3a_an_mul (hp 2) (hp 1)))
          (p59_d3a_an_mul (hp 4) (hp 3)))).congr (Eventually.of_forall fun w => by ring)
      · exact p59_d3a_an_inv (hp 4) hy4
    intro r z hz
    dsimp only [k5Transition]
    by_cases h2 : i.2 = j.2 <;> by_cases h1 : i.1 = j.1 <;> simp only [h2, h1, ↓reduceIte]
    · exact hproj r z hz
    · exact hfp z ((hUov hz).1 h1) r
    · exact hfk z hz h2 r
    · have hfk_pt : AnalyticAt ℂ k5FlipKappa z := p59_d3a_an_pi fun k => hfk z hz h2 k
      have hy4 : k5FlipKappa z 4 ≠ 0 := by simpa [k5FlipKappa] using (hUov hz).1 h1
      exact p59_d3a_an_comp (g := fun w => k5FlipPi w r) (f := k5FlipKappa) (hfp (k5FlipKappa z) hy4 r) hfk_pt
  have htr_zero : ∀ z ∈ U, (∀ r ∈ k5NormalIdx, z r = 0) →
      ∀ r ∈ k5NormalIdx, k5Transition i j z r = 0 := by
    intro z _ hzS r hrS
    have h0 : z 0 = 0 := hzS 0 (by decide)
    have h1 : z 1 = 0 := hzS 1 (by decide)
    have h3 : z 3 = 0 := hzS 3 (by decide)
    have hfk0 : k5FlipKappa z 0 = 0 ∧ k5FlipKappa z 1 = 0 ∧ k5FlipKappa z 3 = 0 := by
      simp [k5FlipKappa, h0, h1, h3]
    have hfp0 : ∀ w : P9Pt, w 0 = 0 → w 1 = 0 → w 3 = 0 →
        k5FlipPi w 0 = 0 ∧ k5FlipPi w 1 = 0 ∧ k5FlipPi w 3 = 0 := fun w w0 w1 w3 => by
      simp [k5FlipPi, w0, w1, w3]
    dsimp only [k5Transition]
    by_cases h2 : i.2 = j.2 <;> by_cases hc1 : i.1 = j.1 <;> simp only [h2, hc1, ↓reduceIte]
    · exact hzS r hrS
    · have hp := hfp0 z h0 h1 h3
      fin_cases r <;> simp [k5NormalIdx] at hrS <;> simp [hp.1, hp.2.1, hp.2.2]
    · fin_cases r <;> simp [k5NormalIdx] at hrS <;> simp [hfk0.1, hfk0.2.1, hfk0.2.2]
    · have hp := hfp0 (k5FlipKappa z) hfk0.1 hfk0.2.1 hfk0.2.2
      fin_cases r <;> simp [k5NormalIdx] at hrS <;> simp [hp.1, hp.2.1, hp.2.2]
  intro l hl
  obtain ⟨c0V, _, _, mulV, _, _, _, _, _, congrV, _, _⟩ := hId 5 k5NormalIdx V hV
  have hV_mem : (fun w => ∑ n ∈ Finset.range (N + 1),
      (((-1 : ℂ) ^ n) / (n.factorial : ℂ)) *
        jetCoeff N (((generationLogAction N h₁)^[n]) f₀ w - ((generationLogAction N h₂)^[n]) f₀ w) l) ∈
      k5Ideal V (D + 1) := by
    refine p59_d3a_ideal_finset_sum hId hV (D + 1) (Finset.range (N + 1)) _ fun n _ => ?_
    exact congrV (D + 1) _ _
      (zero_add (D + 1) ▸ mulV 0 (D + 1) _ _
        ((c0V _).2 (analyticOnNhd_const (v := ((-1 : ℂ) ^ n) / (n.factorial : ℂ))))
        ((hIter n).2.2 l hl))
      fun _ _ => rfl
  have hU_pull := p59_d3a_fixed_pullback hCalc hId (D + 1) _ hU hV htr_an hMaps htr_zero hV_mem
  refine (hId 5 k5NormalIdx U hU).2.2.2.2.2.2.2.2.2.1 (D + 1) _ _ hU_pull fun z _ => ?_
  have hzero : jetCoeff N 0 l = 0 := by
    have h0 := (hBasic N).2.2.2.1 0 l; rw [map_zero] at h0; simpa using h0
  have hsum : ∀ (s : Finset ℕ) (a : ℕ → JetAlgebra N),
      jetCoeff N (∑ t ∈ s, a t) l = ∑ t ∈ s, jetCoeff N (a t) l := by
    intro s a; induction s using Finset.induction with
    | empty => simp [hzero]
    | @insert t s' ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, (hBasic N).1, ih]
  have hsub_jc : ∀ x y : JetAlgebra N, jetCoeff N (x - y) l = jetCoeff N x l - jetCoeff N y l := by
    intro x y
    have h1 := (hBasic N).1 (x - y) y l
    rw [sub_add_cancel] at h1; linear_combination h1.symm
  change ∑ n ∈ Finset.range (N + 1),
      (((-1 : ℂ) ^ n) / (n.factorial : ℂ)) *
        jetCoeff N (((generationLogAction N h₁)^[n]) f₀ (k5Transition i j z) -
          ((generationLogAction N h₂)^[n]) f₀ (k5Transition i j z)) l =
    jetCoeff N (generationPointFromLog N h₁ i j z q - generationPointFromLog N h₂ i j z q) l
  rw [hsub_jc]
  unfold generationPointFromLog
  rw [hsum (Finset.range (N + 1)), hsum (Finset.range (N + 1)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Algebra.smul_def, ← Algebra.smul_def, (hBasic N).2.1, (hBasic N).2.1, hsub_jc]
  ring


private theorem p59_moorePenroseTypeZero.{u} (moorePenrose : T_c_1_ray_moore_penrose.{u}) : T_c_1_ray_moore_penrose.{0} := by
  intro lower
  refine ⟨(moorePenrose lower).1, ?_, (moorePenrose lower).2.2⟩
  intro m X _ k a ka hk b hb e
  have down : Continuous (ULift.down : ULift.{u} X → X) := continuous_uliftDown
  have up : Continuous (ULift.up : X → ULift.{u} X) := continuous_uliftUp
  have lifted := (moorePenrose lower).2.1 m
    (fun q : ULift.{u} X => k q.down) a (fun q => ka q.down)
    (fun i => (hk i).comp down) (fun q => b q.down) (fun j => (hb j).comp down) e
  exact lifted.comp up

theorem S_5_9_first_lift_prefix_v1_v2
    (h_1 : T_5_9_poisson_ideal_filtration_v1)
    (h_2 : T_5_9_normal_ideal_jet_calculus_v1)
    (h_3 : T_5_ideal_calculus)
    (h_4 : T_5_jet_coeff_basic)
    (h_6 : T_c_1_local_primitive)
    (h_7 : T_c_1_ray_moore_penrose)
    (h_8 : T_6_jet_amp_coeff_circle)
    (h_9 : T_3_1_residue_correspondence)
    (h_10 : T_3_1_residue_contour_rep_independent)
    (h_11 : T_3_1_residue_factorial_iff_exp)
    (h_12 : T_3_1_residue_encoder_supported)
    (h_13 : T_5_derived_dual_germ)
    (h_14 : T_holo_osgood) :
    T_5_9_first_lift_prefix_v1 :=
  ⟨fun _ _ _ hU _ _ _ hF hSum hZero hScale =>
      p59_d3a_clause1_radial_hasSum h_2 h_8 hU hF hSum hZero hScale,
    fun P hP d i j U hU c₁ c₂ F₁ F₂ hF₁ hF₂ hEq hS₁ hS₂ =>
      p59_d3a_clause2_s4_hasSum h_2 h_8 h_6 (p59_moorePenroseTypeZero h_7) P hP d i j U hU c₁ c₂ F₁ F₂ hF₁ hF₂ hEq hS₁ hS₂,
    fun d a₁ a₂ ha₁ ha₂ hEq =>
      p59_d3a_clause3_first_lift_prefix h_2 h_3 h_8 h_14 h_9 h_10 h_11 h_12 h_13 d a₁ a₂ ha₁ ha₂ hEq,
    fun N D i j U V hU hV hUov hMaps h₁ h₂ hCub hDiff q =>
      p59_d3a_clause4_pointFromLog h_1 h_2 h_3 h_4 N D i j U V hU hV hUov hMaps h₁ h₂ hCub hDiff q⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
