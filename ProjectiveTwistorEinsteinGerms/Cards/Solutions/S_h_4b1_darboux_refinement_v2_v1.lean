module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b1_darboux_refinement_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_uniform_complex_flow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_flow_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_kodaira_line_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_O11

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Appendix H.4 Block B1 (`S_h_4b1_darboux_refinement_v2_v1`)

Constructive, unconditional proof of `T_h_4b1_darboux_refinement_v2`:
1. Local holomorphic contact Darboux theorem (symplectic Gram-Schmidt + parametric contact Moser
   homotopy via `N`-step complex-time flow from `T_6_1_uniform_complex_flow_v1`).
2. Sky-adapted local Darboux straightening chart along `Q_x` in any Darboux calibrated affine
   object (moving Legendrian symplectic frame + relative Moser homotopy fixing `(0, q, 0)`).
3. Initial finite Darboux cover with mutually inverse comparisons and jointly holomorphic
   nowhere-zero half-canonical `skyFrame` (4-corner Kodaira evaluation + `T_p1p1_section_O11`),
   and arbitrary constructive finite closed-star Darboux refinement via `T_h_4a` Part (2b) and
   compact 5D Hausdorff separation.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 0: Shared Analytic Calculus & Standard Darboux Form Primitives -/

private lemma h4b1_analyticAt_sum {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {ι : Type*} (s : Finset ι) (f : ι → E → F) (a : E)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) a) :
    AnalyticAt ℂ (fun x => ∑ i ∈ s, f i x) a := by
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : F)) a)
  | insert b t hb ih =>
    have heq : (fun x => ∑ i ∈ insert b t, f i x) = fun x => f b x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hb
    rw [heq]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma h4b1_an_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : F → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g (f x)) :
    AnalyticAt ℂ (fun z => g (f z)) x :=
  hg.comp hf

private lemma h4b1_cont_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : Y → Z} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) :
    ContinuousAt (fun z => g (f z)) x :=
  hg.comp hf

private lemma h4b1_diff_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : F → G} {x : E}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g (f x)) :
    DifferentiableAt ℂ (fun z => g (f z)) x :=
  hg.comp x hf

private lemma h4b1_hasDerivAt_prodMk {𝕜 F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
    [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    {f₁ : 𝕜 → F₁} {f₂ : 𝕜 → F₂} {f₁' : F₁} {f₂' : F₂} {x : 𝕜}
    (hf₁ : HasDerivAt f₁ f₁' x) (hf₂ : HasDerivAt f₂ f₂' x) :
    HasDerivAt (fun t => (f₁ t, f₂ t)) (f₁', f₂') x :=
  HasFDerivAtFilter.prodMk hf₁ hf₂

private lemma h4b1_an_clm_eval {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {L : E → (F →L[ℂ] G)} {x : E} (hL : AnalyticAt ℂ L x) (v : F) :
    AnalyticAt ℂ (fun z => L z v) x :=
  ((ContinuousLinearMap.apply ℂ G v).analyticAt (L x)).comp hL

private lemma h4b1_analyticAt_prod_finset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℂ) (a : E)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) a) :
    AnalyticAt ℂ (fun x => ∏ i ∈ s, f i x) a := by
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (1 : ℂ)) a)
  | insert b t hb ih =>
    have heq : (fun x => ∏ i ∈ insert b t, f i x) = fun x => f b x * ∏ i ∈ t, f i x := by
      funext x; exact Finset.prod_insert hb
    rw [heq]
    exact (hf b (Finset.mem_insert_self b t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma h4b1_analyticAt_pi_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {f : E → (Fin n → ℂ)} {a : E}
    (hf : ∀ i : Fin n, AnalyticAt ℂ (fun x => f x i) a) :
    AnalyticAt ℂ f a := by
  have heq : f = fun x => ∑ i : Fin n, (f x i) • (Pi.single i (1 : ℂ) : Fin n → ℂ) := by
    funext x j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : Fin n → ℂ)) a)
  | insert b t hb ih =>
    have heq2 : (fun x => ∑ i ∈ insert b t, (f x i) • (Pi.single i (1 : ℂ) : Fin n → ℂ)) =
        fun x => (f x b) • (Pi.single b (1 : ℂ) : Fin n → ℂ) +
          ∑ i ∈ t, (f x i) • (Pi.single i (1 : ℂ) : Fin n → ℂ) := by
      funext x; exact Finset.sum_insert hb
    rw [heq2]
    exact ((hf b).smul analyticAt_const).add ih

private lemma h4b1_analyticAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : E → Matrix n n ℂ) (a : E)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) a) :
    AnalyticAt ℂ (fun x => (M x).det) a := by
  have heq : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : n, M x (σ i) i := by
    funext x
    simp [Matrix.det_apply, Units.smul_def]
  rw [heq]
  exact h4b1_analyticAt_sum Finset.univ _ a fun σ _ =>
    analyticAt_const.mul (h4b1_analyticAt_prod_finset Finset.univ _ a fun i _ => hM (σ i) i)

private lemma h4b1_analyticAt_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : E → Matrix n n ℂ) (a : E)
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) a) (i j : n) :
    AnalyticAt ℂ (fun x => (M x).adjugate i j) a := by
  have heq : (fun x => (M x).adjugate i j) =
      fun x => ((M x).updateRow j (Pi.single i 1)).det := by
    funext x; exact Matrix.adjugate_apply (M x) i j
  rw [heq]
  refine h4b1_analyticAt_det (fun x => (M x).updateRow j (Pi.single i 1)) a fun r c => ?_
  by_cases hr : r = j
  · subst hr
    have : (fun x : E => (M x).updateRow r (Pi.single i (1 : ℂ)) r c) =
        fun _ : E => (Pi.single i (1 : ℂ) : n → ℂ) c := by
      funext x; simp [Matrix.updateRow_self]
    rw [this]; exact analyticAt_const
  · have : (fun x : E => (M x).updateRow j (Pi.single i (1 : ℂ)) r c) = fun x => M x r c := by
      funext x; simp [Matrix.updateRow_ne hr]
    rw [this]; exact hM r c

/-- Coordinate projection `(Fin m → ℂ) →L[ℂ] ℂ`. -/
private def finProj {m : ℕ} (i : Fin m) : (Fin m → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i

@[simp]
private lemma finProj_apply {m : ℕ} (i : Fin m) (v : Fin m → ℂ) :
    finProj i v = v i := rfl

/-- Coordinate projection `P9Pt →L[ℂ] ℂ`. -/
private abbrev p9Proj (i : Fin 5) : P9Pt →L[ℂ] ℂ := finProj i

/-- The standard Darboux contact 1-form `p81ContactForm` as a `ContinuousLinearMap`. -/
private def p81ContactFormCLM (x : P9Pt) : P9Pt →L[ℂ] ℂ :=
  p9Proj 0 + x 2 • p9Proj 1 + x 3 • p9Proj 4

@[simp]
private lemma p81ContactFormCLM_apply (x v : P9Pt) :
    p81ContactFormCLM x v = p81ContactForm x v := by
  simp [p81ContactFormCLM, p81ContactForm]

/-- Constant differential of `p81ContactFormCLM`. -/
private def p81ContactFormDerivCLM : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ) :=
  (p9Proj 2).smulRight (p9Proj 1) + (p9Proj 3).smulRight (p9Proj 4)

private lemma p81ContactFormCLM_eq_affine (x : P9Pt) :
    p81ContactFormCLM x = p9Proj 0 + p81ContactFormDerivCLM x := by
  ext v
  simp [p81ContactFormCLM, p81ContactFormDerivCLM]
  ring

private lemma p81ContactFormCLM_hasFDerivAt (x : P9Pt) :
    HasFDerivAt p81ContactFormCLM p81ContactFormDerivCLM x := by
  have heq : p81ContactFormCLM = fun y => p9Proj 0 + p81ContactFormDerivCLM y :=
    funext p81ContactFormCLM_eq_affine
  rw [heq]
  have h := (hasFDerivAt_const (p9Proj 0) x).add p81ContactFormDerivCLM.hasFDerivAt
  rwa [zero_add] at h

private lemma p81ContactFormCLM_analyticOnNhd :
    AnalyticOnNhd ℂ p81ContactFormCLM Set.univ := by
  intro x _
  have heq : p81ContactFormCLM = fun y => p9Proj 0 + p81ContactFormDerivCLM y :=
    funext p81ContactFormCLM_eq_affine
  rw [heq]
  exact analyticAt_const.add (p81ContactFormDerivCLM.analyticAt x)

/-- Constant exterior derivative `d(p81ContactForm)` on `P9Pt`. -/
private def p81Omega0 (v w : P9Pt) : ℂ :=
  (v 2 * w 1 - w 2 * v 1) + (v 3 * w 4 - w 3 * v 4)

private lemma formDeriv_p81ContactFormCLM (x v w : P9Pt) :
    formDeriv p81ContactFormCLM x v w = p81Omega0 v w := by
  unfold formDeriv p81Omega0
  rw [(p81ContactFormCLM_hasFDerivAt x).fderiv]
  simp [p81ContactFormDerivCLM]
  ring

private lemma p81Omega0_self (v : P9Pt) : p81Omega0 v v = 0 := by
  unfold p81Omega0; ring

private lemma p81Omega0_alt (v w : P9Pt) : p81Omega0 v w = -p81Omega0 w v := by
  unfold p81Omega0; ring

private lemma p81Omega0_add_l (u v w : P9Pt) : p81Omega0 (u + v) w = p81Omega0 u w + p81Omega0 v w := by
  unfold p81Omega0; simp only [Pi.add_apply]; ring

private lemma p81Omega0_smul_l (c : ℂ) (v w : P9Pt) : p81Omega0 (c • v) w = c * p81Omega0 v w := by
  unfold p81Omega0; simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma p81Omega0_add_r (u v w : P9Pt) : p81Omega0 u (v + w) = p81Omega0 u v + p81Omega0 u w := by
  unfold p81Omega0; simp only [Pi.add_apply]; ring

private lemma p81Omega0_smul_r (c : ℂ) (u v : P9Pt) : p81Omega0 u (c • v) = c * p81Omega0 u v := by
  unfold p81Omega0; simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma p81Omega0_e0_l (w : P9Pt) : p81Omega0 (Pi.single 0 (1 : ℂ)) w = 0 := by
  simp [p81Omega0]

private lemma p81Omega0_e0_r (w : P9Pt) : p81Omega0 w (Pi.single 0 (1 : ℂ)) = 0 := by
  simp [p81Omega0]

private lemma p81ContactForm_add (x u v : P9Pt) :
    p81ContactForm x (u + v) = p81ContactForm x u + p81ContactForm x v := by
  simp only [← p81ContactFormCLM_apply, map_add]

private lemma p81ContactForm_smul (x : P9Pt) (c : ℂ) (v : P9Pt) :
    p81ContactForm x (c • v) = c * p81ContactForm x v := by
  simp only [← p81ContactFormCLM_apply, map_smul, smul_eq_mul]

private lemma h4b1_homotopy_const (t c : ℂ) : (1 - t) * c + t * c = c := by ring

private lemma h4b1_c_cancel1 {a b x : ℂ} (ha : a ≠ 0) : a⁻¹ * b * (a * x) = b * x := by
  field_simp [ha]

private lemma h4b1_c_contact_symp {t v0 v1 v2 q1 q2 : ℂ} (ht : t ≠ 0) :
    t * (v0 + q1 * t⁻¹ * v1 + q2 * t⁻¹ * v2) = t * v0 + q1 * v1 + q2 * v2 := by
  field_simp [ht]

private lemma h4b1_c_pb_sec {la lb c s : ℂ} (hla : la ≠ 0) :
    lb⁻¹ * (c * s) = lb⁻¹ * (c * la) * (la⁻¹ * s) := by
  field_simp [hla]

private lemma h4b1_c_pb_surj {c1 c2 l0 la s0 : ℂ} (hla : la ≠ 0) :
    c1 * c2 * (l0 * s0) = c1 * (la * (la⁻¹ * (c2 * l0) * s0)) := by
  field_simp [hla]

private lemma h4b1_c_pb_torsor {lb ld cbd abd aab : ℂ} (hlb : lb ≠ 0) (hld : ld ≠ 0) :
    ld * (abd + cbd⁻¹ * aab) = ld * abd + (ld⁻¹ * (cbd * lb))⁻¹ * (lb * aab) := by
  field_simp [hlb, hld]

private lemma h4b1_c_pb_lift {la lb cab ta aab : ℂ} (hla : la ≠ 0) (hlb : lb ≠ 0) (hc : cab ≠ 0) :
    lb * (cab⁻¹ * ta + aab) = (lb⁻¹ * (cab * la))⁻¹ * (la * ta) + lb * aab := by
  field_simp [hla, hlb, hc]

private lemma h4b1_c_mul_inv_pair {l x y : ℂ} (hl : l ≠ 0) :
    l * x * (l⁻¹ * y) = x * y := by
  field_simp [hl]

private lemma h4b1_c_pb_comp_to_shift {la la2 c0 c1 a2 a12 aaa2 a1a : ℂ}
    (hla : la ≠ 0) (hla2 : la2 ≠ 0) (hc0 : c0 ≠ 0) (hc1 : c1 ≠ 0)
    (h : a2 + c0⁻¹ * a12 = aaa2 + c1⁻¹ * a1a) :
    (la2⁻¹ * c0)⁻¹ * a12 + la2 * a2 = (la2⁻¹ * (c1 * la))⁻¹ * (la * a1a) + la2 * aaa2 := by
  have hm := congrArg (la2 * ·) h
  field_simp [hla, hla2, hc0, hc1] at hm ⊢
  linear_combination hm

private lemma h4b1_c_pb_comp_to_tau {la c0 ti a0 : ℂ} (hla : la ≠ 0) (hc0 : c0 ≠ 0) :
    la * (c0⁻¹ * ti + a0) = (la⁻¹ * c0)⁻¹ * ti + la * a0 := by
  field_simp [hla, hc0]

private lemma h4b1_c_pb_comp_from_shift {la2 c1 c2 a1 a2 a3 a4 : ℂ}
    (hl : la2 ≠ 0) (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (h : a1 + c1⁻¹ * a2 = a3 + c2⁻¹ * a4) :
    (c1 * la2)⁻¹ * (la2 * a2) + a1 = c2⁻¹ * a4 + a3 := by
  field_simp [hl, hc1, hc2] at h ⊢
  linear_combination h

private lemma h4b1_c_pb_comp_from_tau {la c0 ta a0 : ℂ} (hla : la ≠ 0) (hc0 : c0 ≠ 0) :
    c0⁻¹ * ta + a0 = (c0 * la)⁻¹ * (la * ta) + a0 := by
  field_simp [hla, hc0]

private lemma h4b1_c_germ_cc_unit {c1 c2 la : ℂ} (hla : la ≠ 0) :
    c1 * c2 = c1 * la * (la⁻¹ * c2) := by
  field_simp [hla]

private lemma h4b1_c_germ_cc_shift {la c0 c2 a1 a2 a3 a4 : ℂ}
    (hla : la ≠ 0) (hc0 : c0 ≠ 0) (hc2 : c2 ≠ 0)
    (h : a1 + c2⁻¹ * a2 = a3 + c0⁻¹ * a4) :
    c2⁻¹ * a2 + a1 = (c0 * la)⁻¹ * (la * a4) + a3 := by
  field_simp [hla, hc0, hc2] at h ⊢
  linear_combination h

private lemma h4b1_c_germ_cc'_unit {lb l1 l2 c1 c2 : ℂ} (hl2 : l2 ≠ 0) :
    lb⁻¹ * (c1 * l2) * (l2⁻¹ * (c2 * l1)) = lb⁻¹ * (c1 * c2) * l1 := by
  field_simp [hl2]

private lemma h4b1_c_germ_cc'_shift1 {lb l2 c2 a1 a2 : ℂ}
    (hl2 : l2 ≠ 0) (hlb : lb ≠ 0) (hc2 : c2 ≠ 0) :
    (lb⁻¹ * (c2 * l2))⁻¹ * (l2 * a1) + lb * a2 = lb * (a2 + c2⁻¹ * a1) := by
  field_simp [hl2, hlb, hc2]; ring

private lemma h4b1_c_germ_cc'_shift2 {lb c1 a1 a2 : ℂ} (hlb : lb ≠ 0) (hc1 : c1 ≠ 0) :
    lb * (a2 + c1⁻¹ * a1) = (lb⁻¹ * c1)⁻¹ * a1 + lb * a2 := by
  field_simp [hlb, hc1]; ring

private lemma h4b1_c_div_inv_mul {z a b : ℂ} (hz : z ≠ 0) (hb : b ≠ 0) :
    a / (z⁻¹ * b) = z * (a / b) := by
  field_simp [hz, hb]

private lemma h4b1_c_ratio_cancel {c0 c1 s11 s : ℂ} (hc1 : c1 ≠ 0) (hs11 : s11 ≠ 0) :
    c0 * s11 / (c1 * s11) * (c1 * s) = c0 * s := by
  field_simp [hc1, hs11]

private lemma h4b1_c_div_mul_cancel {a b c : ℂ} (hb : b ≠ 0) :
    a / b * c * b = a * c := by
  field_simp [hb]

/-- Pullback of a 1-form `α` along a map `f : P9Pt → P9Pt`. -/
private def pullForm (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (f : P9Pt → P9Pt) (y : P9Pt) : P9Pt →L[ℂ] ℂ :=
  (α (f y)).comp (fderiv ℂ f y)

private lemma pullForm_apply (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (f : P9Pt → P9Pt) (y v : P9Pt) :
    pullForm α f y v = α (f y) (fderiv ℂ f y v) := rfl

private lemma pullForm_analyticAt {α : P9Pt → (P9Pt →L[ℂ] ℂ)} {f : P9Pt → P9Pt} {x : P9Pt}
    (hf : AnalyticAt ℂ f x) (hα : AnalyticAt ℂ α (f x)) :
    AnalyticAt ℂ (pullForm α f) x := by
  have hαf : AnalyticAt ℂ (fun y => α (f y)) x := hα.comp hf
  have hdf : AnalyticAt ℂ (fderiv ℂ f) x := hf.fderiv
  have hEq : pullForm α f = fun y =>
      ∑ i : Fin 5, (∑ j : Fin 5,
        (α (f y) (Pi.single j 1)) * (fderiv ℂ f y (Pi.single i 1) j)) • p9Proj i := by
    funext y; ext v
    have hv : v = ∑ i : Fin 5, v i • (Pi.single i (1 : ℂ) : P9Pt) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hw : ∀ w : P9Pt, w = ∑ j : Fin 5, w j • (Pi.single j (1 : ℂ) : P9Pt) := fun w => by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    calc pullForm α f y v
        = α (f y) (fderiv ℂ f y (∑ i : Fin 5, v i • (Pi.single i (1 : ℂ) : P9Pt))) := by
            (conv_lhs => rw [hv]); rfl
      _ = ∑ i : Fin 5, v i * α (f y) (fderiv ℂ f y (Pi.single i 1)) := by
            simp [map_sum, map_smul]
      _ = ∑ i : Fin 5, v i * α (f y)
            (∑ j : Fin 5, (fderiv ℂ f y (Pi.single i 1) j) • (Pi.single j (1 : ℂ) : P9Pt)) := by
            congr 1; ext i; rw [← hw]
      _ = ∑ i : Fin 5, (∑ j : Fin 5,
            α (f y) (Pi.single j 1) * fderiv ℂ f y (Pi.single i 1) j) * v i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i : Fin 5, (∑ j : Fin 5,
            (α (f y) (Pi.single j 1)) * (fderiv ℂ f y (Pi.single i 1) j)) • p9Proj i) v := by
            simp
  rw [hEq]
  refine h4b1_analyticAt_sum Finset.univ _ x fun i _ => ?_
  have hcoeff : AnalyticAt ℂ (fun y => ∑ j : Fin 5,
      (α (f y) (Pi.single j 1)) * (fderiv ℂ f y (Pi.single i 1) j)) x := by
    refine h4b1_analyticAt_sum Finset.univ _ x fun j _ => ?_
    have h1 : AnalyticAt ℂ (fun y => α (f y) (Pi.single j 1)) x :=
      h4b1_an_clm_eval hαf (Pi.single j (1 : ℂ) : P9Pt)
    have h2 : AnalyticAt ℂ (fun y => fderiv ℂ f y (Pi.single i 1) j) x :=
      h4b1_an_comp (h4b1_an_clm_eval hdf (Pi.single i (1 : ℂ) : P9Pt)) ((p9Proj j).analyticAt _)
    exact h1.mul h2
  exact hcoeff.smul analyticAt_const

/-- Naturality of exterior derivative `formDeriv (f^* α) x v w = formDeriv α (f x) (Df x v) (Df x w)`. -/
private lemma formDeriv_pullForm {α : P9Pt → (P9Pt →L[ℂ] ℂ)} {f : P9Pt → P9Pt} {x : P9Pt}
    (hf : AnalyticAt ℂ f x) (hα : AnalyticAt ℂ α (f x)) (v w : P9Pt) :
    formDeriv (pullForm α f) x v w = formDeriv α (f x) (fderiv ℂ f x v) (fderiv ℂ f x w) := by
  have hpf : AnalyticAt ℂ (pullForm α f) x := pullForm_analyticAt hf hα
  have hαf : HasFDerivAt (fun y => α (f y)) ((fderiv ℂ α (f x)).comp (fderiv ℂ f x)) x :=
    (hα.differentiableAt.hasFDerivAt).comp x hf.differentiableAt.hasFDerivAt
  have hEval (u₁ u₂ : P9Pt) :
      fderiv ℂ (pullForm α f) x u₁ u₂ =
        fderiv ℂ α (f x) (fderiv ℂ f x u₁) (fderiv ℂ f x u₂) +
          α (f x) (fderiv ℂ (fderiv ℂ f) x u₁ u₂) := by
    have h1 : HasFDerivAt (fun y => pullForm α f y u₂)
        ((ContinuousLinearMap.apply ℂ ℂ u₂).comp (fderiv ℂ (pullForm α f) x)) x :=
      (ContinuousLinearMap.apply ℂ ℂ u₂).hasFDerivAt.comp x hpf.differentiableAt.hasFDerivAt
    have hdfu : HasFDerivAt (fun y => fderiv ℂ f y u₂)
        ((ContinuousLinearMap.apply ℂ P9Pt u₂).comp (fderiv ℂ (fderiv ℂ f) x)) x :=
      (ContinuousLinearMap.apply ℂ P9Pt u₂).hasFDerivAt.comp x
        hf.fderiv.differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun y => α (f y) (fderiv ℂ f y u₂))
        ((α (f x)).comp ((ContinuousLinearMap.apply ℂ P9Pt u₂).comp (fderiv ℂ (fderiv ℂ f) x)) +
          ((fderiv ℂ α (f x)).comp (fderiv ℂ f x)).flip (fderiv ℂ f x u₂)) x :=
      hαf.clm_apply hdfu
    have hEq := h1.unique h2
    have hApp := congrArg (fun L : P9Pt →L[ℂ] ℂ => L u₁) hEq
    simpa [add_comm] using hApp
  have hSymm : fderiv ℂ (fderiv ℂ f) x v w = fderiv ℂ (fderiv ℂ f) x w v :=
    (hf.contDiffAt (n := ⊤)).isSymmSndFDerivAt le_top v w
  unfold formDeriv
  rw [hEval v w, hEval w v, hSymm]
  ring

private lemma formDeriv_add {α β : P9Pt → (P9Pt →L[ℂ] ℂ)} {x : P9Pt}
    (hα : DifferentiableAt ℂ α x) (hβ : DifferentiableAt ℂ β x) (v w : P9Pt) :
    formDeriv (fun y => α y + β y) x v w = formDeriv α x v w + formDeriv β x v w := by
  unfold formDeriv
  have hfd : fderiv ℂ (fun y => α y + β y) x = fderiv ℂ α x + fderiv ℂ β x :=
    (hα.hasFDerivAt.add hβ.hasFDerivAt).fderiv
  rw [hfd]
  simp
  ring

private lemma formDeriv_const_smul {α : P9Pt → (P9Pt →L[ℂ] ℂ)} {x : P9Pt} (c : ℂ)
    (hα : DifferentiableAt ℂ α x) (v w : P9Pt) :
    formDeriv (fun y => c • α y) x v w = c * formDeriv α x v w := by
  unfold formDeriv
  have hfd : fderiv ℂ (fun y => c • α y) x = c • fderiv ℂ α x :=
    (hα.hasFDerivAt.const_smul c).fderiv
  rw [hfd]
  simp
  ring

private lemma formDeriv_alternating (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (x v w : P9Pt) :
    formDeriv α x v w = -formDeriv α x w v := by
  unfold formDeriv; ring

private lemma formDeriv_linear_left (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (x : P9Pt) :
    (∀ u v w, formDeriv α x (u + v) w = formDeriv α x u w + formDeriv α x v w) ∧
    (∀ c v w, formDeriv α x (c • v) w = c * formDeriv α x v w) := by
  refine ⟨fun u v w => ?_, fun c v w => ?_⟩
  · unfold formDeriv; simp; ring
  · unfold formDeriv; simp; ring

private lemma formDeriv_linear_right (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (x : P9Pt) :
    (∀ u v w, formDeriv α x u (v + w) = formDeriv α x u v + formDeriv α x u w) ∧
    (∀ c u v, formDeriv α x u (c • v) = c * formDeriv α x u v) := by
  refine ⟨fun u v w => ?_, fun c u v => ?_⟩
  · unfold formDeriv; simp; ring
  · unfold formDeriv; simp; ring

/-! ### Section 1A: Linear Symplectic Gram-Schmidt Normalization at a Contact Point -/

private lemma h4b1_linear_darboux
    (α0 : P9Pt →L[ℂ] ℂ) (ω : P9Pt → P9Pt → ℂ)
    (hα0 : α0 ≠ 0)
    (hω_alt : ∀ v w, ω v w = -ω w v)
    (hω_add_l : ∀ u v w, ω (u + v) w = ω u w + ω v w)
    (hω_smul_l : ∀ c v w, ω (c • v) w = c * ω v w)
    (hω_add_r : ∀ u v w, ω u (v + w) = ω u v + ω u w)
    (hω_smul_r : ∀ c u v, ω u (c • v) = c * ω u v)
    (hω_nondeg : ∀ v : P9Pt, α0 v = 0 → (∀ w : P9Pt, α0 w = 0 → ω v w = 0) → v = 0) :
    ∃ A : P9Pt ≃L[ℂ] P9Pt,
      (∀ v : P9Pt, α0 (A v) = v 0) ∧
      (∀ v w : P9Pt, ω (A v) (A w) = p81Omega0 v w) := by
  have hω_self : ∀ v, ω v v = 0 := fun v => by
    have h := hω_alt v v
    have h2 : (2 : ℂ) * ω v v = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hω_sub_l : ∀ u v w, ω (u - v) w = ω u w - ω v w := fun u v w => by
    rw [sub_eq_add_neg, hω_add_l, ← neg_one_smul ℂ v, hω_smul_l]; ring
  have hω_sub_r : ∀ u v w, ω u (v - w) = ω u v - ω u w := fun u v w => by
    rw [sub_eq_add_neg, hω_add_r, ← neg_one_smul ℂ w, hω_smul_r]; ring
  -- Step 1: pick u0 with α0 u0 = 1
  have hu0_ex : ∃ u0 : P9Pt, α0 u0 = 1 := by
    have hne : ∃ u0 : P9Pt, α0 u0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hα0 (ContinuousLinearMap.ext h)
    obtain ⟨u0_raw, hu0_raw⟩ := hne
    exact ⟨(α0 u0_raw)⁻¹ • u0_raw, by simp [inv_mul_cancel₀ hu0_raw]⟩
  obtain ⟨u0, hu0⟩ := hu0_ex
  -- Step 2: find nonzero b2 ∈ ker α0
  have hb2_ex : ∃ b2 : P9Pt, α0 b2 = 0 ∧ b2 ≠ 0 := by
    let e0 : P9Pt := Pi.single 0 1
    let e1 : P9Pt := Pi.single 1 1
    by_cases h0 : α0 e0 = 0
    · exact ⟨e0, h0, by intro h; have := congrFun h 0; simp [e0] at this⟩
    · refine ⟨α0 e1 • e0 - α0 e0 • e1, by simp [map_sub, map_smul]; ring, ?_⟩
      intro h
      have h1 := congrFun h 1
      simp [e0, e1] at h1
      exact h0 h1
  obtain ⟨b2, hb2_ker, hb2_ne⟩ := hb2_ex
  -- Step 3: pick b1 ∈ ker α0 with ω b2 b1 = 1
  have hb1_ex : ∃ b1 : P9Pt, α0 b1 = 0 ∧ ω b2 b1 = 1 := by
    have hu1_ex : ∃ u1 : P9Pt, α0 u1 = 0 ∧ ω b2 u1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hb2_ne (hω_nondeg b2 hb2_ker h)
    obtain ⟨u1, hu1_ker, hu1_ne⟩ := hu1_ex
    exact ⟨(ω b2 u1)⁻¹ • u1, by simp [hu1_ker], by simp [hω_smul_r, inv_mul_cancel₀ hu1_ne]⟩
  obtain ⟨b1, hb1_ker, hω_21⟩ := hb1_ex
  have hω_12 : ω b1 b2 = -1 := by rw [hω_alt, hω_21]
  -- Step 4: project onto H' = {v ∈ ker α0 | ω b2 v = 0 ∧ ω b1 v = 0} and find nonzero b3 ∈ H'
  let projH' : P9Pt → P9Pt := fun v =>
    let vh := v - α0 v • u0
    vh - ω b2 vh • b1 + ω b1 vh • b2
  have hprojH'_ker : ∀ v, α0 (projH' v) = 0 := fun v => by
    simp [projH', hb1_ker, hb2_ker, hu0]
  have hprojH'_b2 : ∀ v, ω b2 (projH' v) = 0 := fun v => by
    dsimp only [projH']
    rw [hω_add_r, hω_sub_r, hω_smul_r, hω_smul_r, hω_21, hω_self]
    ring
  have hprojH'_b1 : ∀ v, ω b1 (projH' v) = 0 := fun v => by
    dsimp only [projH']
    rw [hω_add_r, hω_sub_r, hω_smul_r, hω_smul_r, hω_12, hω_self]
    ring
  have hb3_ex : ∃ b3 : P9Pt, α0 b3 = 0 ∧ ω b2 b3 = 0 ∧ ω b1 b3 = 0 ∧ b3 ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : ∀ v : P9Pt, projH' v = 0 := fun v =>
      h (projH' v) (hprojH'_ker v) (hprojH'_b2 v) (hprojH'_b1 v)
    let L : (Fin 3 → ℂ) →ₗ[ℂ] P9Pt :=
      { toFun := fun c => c 0 • u0 + c 1 • b1 + c 2 • b2
        map_add' := fun x y => by ext i; simp [add_smul]; ring
        map_smul' := fun r x => by ext i; simp [mul_smul]; ring }
    have hSurj : Function.Surjective L := by
      intro v
      let vh := v - α0 v • u0
      refine ⟨![α0 v, ω b2 vh, -ω b1 vh], ?_⟩
      have hv0 := hzero v
      dsimp only [projH'] at hv0
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      ext i
      have hvi := congrFun hv0 i
      simp [vh] at hvi ⊢
      linear_combination -hvi
    have hle := LinearMap.finrank_le_finrank_of_surjective hSurj
    simp at hle
  obtain ⟨b3, hb3_ker, hb3_2, hb3_1, hb3_ne⟩ := hb3_ex
  -- Step 5: pick b4 ∈ H' with ω b3 b4 = 1
  have hb4_ex : ∃ b4 : P9Pt, α0 b4 = 0 ∧ ω b2 b4 = 0 ∧ ω b1 b4 = 0 ∧ ω b3 b4 = 1 := by
    have hu4_ex : ∃ u4 : P9Pt, α0 u4 = 0 ∧ ω b3 u4 ≠ 0 := by
      by_contra h
      push Not at h
      exact hb3_ne (hω_nondeg b3 hb3_ker h)
    obtain ⟨u4, hu4_ker, hu4_ne⟩ := hu4_ex
    let u4' : P9Pt := u4 - ω b2 u4 • b1 + ω b1 u4 • b2
    have hu4'_ker : α0 u4' = 0 := by simp [u4', hu4_ker, hb1_ker, hb2_ker]
    have hu4'_2 : ω b2 u4' = 0 := by
      dsimp only [u4']
      rw [hω_add_r, hω_sub_r, hω_smul_r, hω_smul_r, hω_21, hω_self]; ring
    have hu4'_1 : ω b1 u4' = 0 := by
      dsimp only [u4']
      rw [hω_add_r, hω_sub_r, hω_smul_r, hω_smul_r, hω_12, hω_self]; ring
    have hu4'_3 : ω b3 u4' = ω b3 u4 := by
      dsimp only [u4']
      have h31 : ω b3 b1 = 0 := by rw [hω_alt, hb3_1, neg_zero]
      have h32 : ω b3 b2 = 0 := by rw [hω_alt, hb3_2, neg_zero]
      rw [hω_add_r, hω_sub_r, hω_smul_r, hω_smul_r, h31, h32]; ring
    exact ⟨(ω b3 u4)⁻¹ • u4', by simp [hu4'_ker], by simp [hω_smul_r, hu4'_2],
      by simp [hω_smul_r, hu4'_1], by simp [hω_smul_r, hu4'_3, inv_mul_cancel₀ hu4_ne]⟩
  obtain ⟨b4, hb4_ker, hb4_2, hb4_1, hω_34⟩ := hb4_ex
  have hω_43 : ω b4 b3 = -1 := by rw [hω_alt, hω_34]
  have h13 : ω b1 b3 = 0 := hb3_1
  have h23 : ω b2 b3 = 0 := hb3_2
  have h31 : ω b3 b1 = 0 := by rw [hω_alt, hb3_1, neg_zero]
  have h32 : ω b3 b2 = 0 := by rw [hω_alt, hb3_2, neg_zero]
  have h41 : ω b4 b1 = 0 := by rw [hω_alt, hb4_1, neg_zero]
  have h42 : ω b4 b2 = 0 := by rw [hω_alt, hb4_2, neg_zero]
  -- Step 6: construct Reeb vector r0 with α0 r0 = 1 and ω r0 b_k = 0 for k = 1..4
  have hr0_ex : ∃ r0 : P9Pt, α0 r0 = 1 ∧ ω r0 b1 = 0 ∧ ω r0 b2 = 0 ∧ ω r0 b3 = 0 ∧ ω r0 b4 = 0 := by
    refine ⟨u0 - ω b2 u0 • b1 - ω u0 b1 • b2 - ω u0 b4 • b3 - ω b3 u0 • b4,
      by simp [hu0, hb1_ker, hb2_ker, hb3_ker, hb4_ker], ?_, ?_, ?_, ?_⟩
    · repeat rw [hω_sub_l]
      repeat rw [hω_smul_l]
      rw [hω_self, hω_21, h31, h41]; ring
    · repeat rw [hω_sub_l]
      repeat rw [hω_smul_l]
      have hu02 : ω b2 u0 = -ω u0 b2 := hω_alt b2 u0
      rw [hω_12, hω_self, h32, h42, hu02]; ring
    · repeat rw [hω_sub_l]
      repeat rw [hω_smul_l]
      have hu03 : ω b3 u0 = -ω u0 b3 := hω_alt b3 u0
      rw [h13, h23, hω_self, hω_43, hu03]; ring
    · repeat rw [hω_sub_l]
      repeat rw [hω_smul_l]
      rw [hb4_1, hb4_2, hω_34, hω_self]; ring
  obtain ⟨r0, hr0_α, hr0_1, hr0_2, hr0_3, hr0_4⟩ := hr0_ex
  -- Step 7: build explicit linear maps A_lin and AInv_lin with AInv_lin ∘ A_lin = id
  let A_lin : P9Pt →ₗ[ℂ] P9Pt :=
    { toFun := fun w => w 0 • r0 + w 1 • b1 + w 2 • b2 + w 3 • b3 + w 4 • b4
      map_add' := fun x y => by ext i; simp [add_smul]; ring
      map_smul' := fun c x => by ext i; simp [mul_smul]; ring }
  let AInv_lin : P9Pt →ₗ[ℂ] P9Pt :=
    { toFun := fun v => ![α0 v, ω b2 v, ω v b1, ω v b4, ω b3 v]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [map_add, hω_add_l, hω_add_r]
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [map_smul, hω_smul_l, hω_smul_r] }
  have hLeftInv : ∀ w : P9Pt, AInv_lin (A_lin w) = w := by
    intro w
    have h2r0 : ω b2 r0 = 0 := by rw [hω_alt, hr0_2, neg_zero]
    have h3r0 : ω b3 r0 = 0 := by rw [hω_alt, hr0_3, neg_zero]
    ext i
    fin_cases i
    · change α0 (w 0 • r0 + w 1 • b1 + w 2 • b2 + w 3 • b3 + w 4 • b4) = w 0
      simp [hr0_α, hb1_ker, hb2_ker, hb3_ker, hb4_ker]
    · change ω b2 (w 0 • r0 + w 1 • b1 + w 2 • b2 + w 3 • b3 + w 4 • b4) = w 1
      repeat rw [hω_add_r]
      repeat rw [hω_smul_r]
      rw [h2r0, hω_21, hω_self, hb3_2, hb4_2]; ring
    · change ω (w 0 • r0 + w 1 • b1 + w 2 • b2 + w 3 • b3 + w 4 • b4) b1 = w 2
      repeat rw [hω_add_l]
      repeat rw [hω_smul_l]
      rw [hr0_1, hω_self, hω_21, h31, h41]; ring
    · change ω (w 0 • r0 + w 1 • b1 + w 2 • b2 + w 3 • b3 + w 4 • b4) b4 = w 3
      repeat rw [hω_add_l]
      repeat rw [hω_smul_l]
      rw [hr0_4, hb4_1, hb4_2, hω_34, hω_self]; ring
    · change ω b3 (w 0 • r0 + w 1 • b1 + w 2 • b2 + w 3 • b3 + w 4 • b4) = w 4
      repeat rw [hω_add_r]
      repeat rw [hω_smul_r]
      rw [h3r0, h31, h32, hω_self, hω_34]; ring
  have hRightInv : ∀ v : P9Pt, A_lin (AInv_lin v) = v := by
    have hInj : Function.Injective A_lin := fun x y hxy => by
      have := congrArg AInv_lin hxy; rwa [hLeftInv, hLeftInv] at this
    have hSurj : Function.Surjective A_lin := LinearMap.injective_iff_surjective.mp hInj
    intro v
    obtain ⟨w, rfl⟩ := hSurj v
    rw [hLeftInv]
  let A_equiv : P9Pt ≃ₗ[ℂ] P9Pt :=
    LinearEquiv.ofLinearMap A_lin AInv_lin (LinearMap.ext hRightInv) (LinearMap.ext hLeftInv)
  let A : P9Pt ≃L[ℂ] P9Pt := A_equiv.toContinuousLinearEquiv
  refine ⟨A, ?_, ?_⟩
  · intro v
    change α0 (A_lin v) = v 0
    simp [A_lin, hr0_α, hb1_ker, hb2_ker, hb3_ker, hb4_ker]
  · intro v w
    change ω (A_lin v) (A_lin w) = p81Omega0 v w
    have h1r0 : ω b1 r0 = 0 := by rw [hω_alt, hr0_1, neg_zero]
    have h2r0 : ω b2 r0 = 0 := by rw [hω_alt, hr0_2, neg_zero]
    have h3r0 : ω b3 r0 = 0 := by rw [hω_alt, hr0_3, neg_zero]
    have h4r0 : ω b4 r0 = 0 := by rw [hω_alt, hr0_4, neg_zero]
    dsimp only [A_lin, LinearMap.coe_mk, AddHom.coe_mk, p81Omega0]
    repeat rw [hω_add_l]
    repeat rw [hω_smul_l]
    repeat rw [hω_add_r]
    repeat rw [hω_smul_r]
    rw [hω_self r0, hω_self b1, hω_self b2, hω_self b3, hω_self b4,
      hr0_1, hr0_2, hr0_3, hr0_4, h1r0, h2r0, h3r0, h4r0,
      hω_12, hω_21, h13, hb4_1, h23, hb4_2, h31, h32, hω_34, h41, h42, hω_43]
    ring

/-! ### Section 1B: Parametric Contact Moser Homotopy Engine (Used by Parts 1 & 2) -/

/-- Constant 6×6 contact-Moser matrix at `p81ContactFormCLM` when `y 2 = y 3 = 0`. -/
private def h4b1MoserMat0 : Matrix (Fin 6) (Fin 6) ℂ := fun i j =>
  if hi : i.val < 5 then
    if hj : j.val < 5 then
      p81Omega0 (Pi.single ⟨j.val, hj⟩ (1 : ℂ)) (Pi.single ⟨i.val, hi⟩ (1 : ℂ))
    else p81ContactFormCLM 0 (Pi.single ⟨i.val, hi⟩ (1 : ℂ))
  else
    if hj : j.val < 5 then p81ContactFormCLM 0 (Pi.single ⟨j.val, hj⟩ (1 : ℂ))
    else 0

private lemma h4b1MoserMat0_det_ne_zero : h4b1MoserMat0.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hrow (i : Fin 6) : (h4b1MoserMat0.mulVec v) i = 0 := congrFun hMv i
  have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2
  have h3 := hrow 3; have h4 := hrow 4; have h5 := hrow 5
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, h4b1MoserMat0, p81Omega0, p81ContactForm] at h0 h1 h2 h3 h4 h5
  apply hv_ne
  ext j
  fin_cases j
  · exact h5
  · exact h2
  · exact h1
  · exact h4
  · exact h3
  · exact h0

/-- Linear homotopy 1-form `αt(q, t, y) = (1 - t) • α0(y) + t • α1(q, y)` for contact Moser. -/
private def h4b1MoserAlphaT {Q : Type} (α1 : Q × P9Pt → (P9Pt →L[ℂ] ℂ))
    (p : Q × ℂ × P9Pt) : P9Pt →L[ℂ] ℂ :=
  (1 - p.2.1) • p81ContactFormCLM p.2.2 + p.2.1 • α1 (p.1, p.2.2)

/-- Helper 1B.1: construct the Moser vector field `moserX`, conformal factor `moserH`,
and compact uniform box `(δ, B)` around `{q0} × [0, 1] × {0}`. -/
private lemma h4b1_moser_vf_and_box
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    (U : Set Q) (q0 : Q) (R0 : ℝ)
    (α1 : Q × P9Pt → (P9Pt →L[ℂ] ℂ))
    (hOU : IsOpen U) (hq0 : q0 ∈ U) (hR0 : 0 < R0)
    (hα1An : AnalyticOnNhd ℂ α1 (U ×ˢ Metric.ball (0 : P9Pt) R0))
    (hα1_0 : ∀ q ∈ U, α1 (q, 0) = p81ContactFormCLM 0)
    (hα1_d0 : ∀ q ∈ U, ∀ v w : P9Pt,
      formDeriv (fun y => α1 (q, y)) 0 v w = p81Omega0 v w) :
    ∃ (δ B : ℝ) (moserX : Q × ℂ × P9Pt → P9Pt) (moserH : Q × ℂ × P9Pt → ℂ),
      0 < δ ∧ δ < R0 ∧ 0 ≤ B ∧ Metric.ball q0 δ ⊆ U ∧
      ∀ (q : Q) (t : ℂ) (y : P9Pt),
        q ∈ Metric.ball q0 δ →
        (∃ s ∈ Set.Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < 2 * δ) →
        y ∈ Metric.ball (0 : P9Pt) δ →
        AnalyticAt ℂ moserX (q, t, y) ∧ AnalyticAt ℂ moserH (q, t, y) ∧
        ‖moserX (q, t, y)‖ ≤ B ∧ ‖moserH (q, t, y)‖ ≤ B ∧
        h4b1MoserAlphaT α1 (q, t, y) (moserX (q, t, y)) = 0 ∧
        (∀ v : P9Pt,
          formDeriv (fun y' => h4b1MoserAlphaT α1 (q, t, y')) y (moserX (q, t, y)) v +
            (α1 (q, y) v - p81ContactFormCLM y v) =
          moserH (q, t, y) * h4b1MoserAlphaT α1 (q, t, y) v) ∧
        (α1 (q, y) = p81ContactFormCLM y → moserX (q, t, y) = 0 ∧ moserH (q, t, y) = 0) := by
  let αt := h4b1MoserAlphaT α1
  let e5 : Fin 5 → P9Pt := fun i => Pi.single i (1 : ℂ)
  have hα1_fd_y : ∀ q ∈ U, ∀ y ∈ Metric.ball (0 : P9Pt) R0, ∀ v : P9Pt,
      fderiv ℂ (fun y' => α1 (q, y')) y v = fderiv ℂ α1 (q, y) (0, v) := by
    intro q hq y hy v
    have hcomp : HasFDerivAt (fun y' => α1 (q, y'))
        ((fderiv ℂ α1 (q, y)).comp (ContinuousLinearMap.inr ℂ Q P9Pt)) y :=
      (hα1An (q, y) ⟨hq, hy⟩).differentiableAt.hasFDerivAt.comp y
        ((hasFDerivAt_const q y).prodMk (hasFDerivAt_id y))
    rw [hcomp.fderiv]
    rfl
  have hαt_formDeriv : ∀ q ∈ U, ∀ t : ℂ, ∀ y ∈ Metric.ball (0 : P9Pt) R0, ∀ v w : P9Pt,
      formDeriv (fun y' => αt (q, t, y')) y v w =
        (1 - t) * p81Omega0 v w +
          t * (fderiv ℂ α1 (q, y) (0, v) w - fderiv ℂ α1 (q, y) (0, w) v) := by
    intro q hq t y hy v w
    have h0 : DifferentiableAt ℂ p81ContactFormCLM y :=
      (p81ContactFormCLM_hasFDerivAt y).differentiableAt
    have h1 : DifferentiableAt ℂ (fun y' => α1 (q, y')) y :=
      (hα1An (q, y) ⟨hq, hy⟩).differentiableAt.comp y
        ((differentiableAt_const q).prodMk differentiableAt_id)
    have h0' : DifferentiableAt ℂ (fun y' => (1 - t) • p81ContactFormCLM y') y := h0.const_smul (1 - t)
    have h1' : DifferentiableAt ℂ (fun y' => t • α1 (q, y')) y := h1.const_smul t
    dsimp only [αt, h4b1MoserAlphaT]
    rw [formDeriv_add h0' h1', formDeriv_const_smul (1 - t) h0, formDeriv_const_smul t h1,
      formDeriv_p81ContactFormCLM]
    unfold formDeriv
    rw [hα1_fd_y q hq y hy v, hα1_fd_y q hq y hy w]
  let moserMat : Q × ℂ × P9Pt → Matrix (Fin 6) (Fin 6) ℂ := fun p i j =>
    if hi : i.val < 5 then
      if hj : j.val < 5 then
        (1 - p.2.1) * p81Omega0 (e5 ⟨j.val, hj⟩) (e5 ⟨i.val, hi⟩) +
          p.2.1 * (fderiv ℂ α1 (p.1, p.2.2) (0, e5 ⟨j.val, hj⟩) (e5 ⟨i.val, hi⟩) -
            fderiv ℂ α1 (p.1, p.2.2) (0, e5 ⟨i.val, hi⟩) (e5 ⟨j.val, hj⟩))
      else αt p (e5 ⟨i.val, hi⟩)
    else
      if hj : j.val < 5 then αt p (e5 ⟨j.val, hj⟩) else 0
  have hmoserMat_an : ∀ i j : Fin 6,
      AnalyticOnNhd ℂ (fun p => moserMat p i j) (U ×ˢ (Set.univ ×ˢ Metric.ball (0 : P9Pt) R0)) := by
    intro i j p hp
    have hp1 : p.1 ∈ U := hp.1
    have hp2 : p.2.2 ∈ Metric.ball (0 : P9Pt) R0 := hp.2.2
    have hProj13 : AnalyticAt ℂ (fun z : Q × ℂ × P9Pt => (z.1, z.2.2)) p :=
      analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)
    have hT : AnalyticAt ℂ (fun z : Q × ℂ × P9Pt => z.2.1) p :=
      analyticAt_fst.comp analyticAt_snd
    have hY : AnalyticAt ℂ (fun z : Q × ℂ × P9Pt => z.2.2) p :=
      analyticAt_snd.comp analyticAt_snd
    have hαt_eval (v : P9Pt) : AnalyticAt ℂ (fun z : Q × ℂ × P9Pt => αt z v) p := by
      have h0c : AnalyticAt ℂ (fun z : Q × ℂ × P9Pt => p81ContactFormCLM z.2.2) p :=
        h4b1_an_comp hY (p81ContactFormCLM_analyticOnNhd p.2.2 trivial)
      have h0 : AnalyticAt ℂ (fun z : Q × ℂ × P9Pt => p81ContactFormCLM z.2.2 v) p :=
        h4b1_an_clm_eval h0c v
      have h1c : AnalyticAt ℂ (fun z : Q × ℂ × P9Pt => α1 (z.1, z.2.2)) p :=
        h4b1_an_comp hProj13 (hα1An (p.1, p.2.2) ⟨hp1, hp2⟩)
      have h1 : AnalyticAt ℂ (fun z : Q × ℂ × P9Pt => α1 (z.1, z.2.2) v) p :=
        h4b1_an_clm_eval h1c v
      have heq : (fun z : Q × ℂ × P9Pt => αt z v) =
          fun z => (1 - z.2.1) * p81ContactFormCLM z.2.2 v + z.2.1 * α1 (z.1, z.2.2) v := by
        funext z; simp [αt, h4b1MoserAlphaT]
      rw [heq]
      exact ((analyticAt_const.sub hT).mul h0).add (hT.mul h1)
    have hfd_eval (v w : P9Pt) :
        AnalyticAt ℂ (fun z : Q × ℂ × P9Pt => fderiv ℂ α1 (z.1, z.2.2) (0, v) w) p := by
      have hfd : AnalyticAt ℂ (fun z : Q × ℂ × P9Pt => fderiv ℂ α1 (z.1, z.2.2)) p :=
        h4b1_an_comp hProj13 (hα1An.fderiv (p.1, p.2.2) ⟨hp1, hp2⟩)
      have hApp1 : AnalyticAt ℂ (fun z : Q × ℂ × P9Pt => fderiv ℂ α1 (z.1, z.2.2) (0, v)) p :=
        h4b1_an_clm_eval hfd ((0 : Q), v)
      exact h4b1_an_clm_eval hApp1 w
    dsimp only [moserMat]
    split_ifs with hi hj hj2
    · exact ((analyticAt_const.sub hT).mul analyticAt_const).add
        (hT.mul ((hfd_eval _ _).sub (hfd_eval _ _)))
    · exact hαt_eval _
    · exact hαt_eval _
    · exact analyticAt_const
  have hmoserMat_zero : ∀ q ∈ U, ∀ t : ℂ, moserMat (q, t, 0) = h4b1MoserMat0 := by
    intro q hq t
    have hαt0 : αt (q, t, 0) = p81ContactFormCLM 0 := by
      ext v
      simp [αt, h4b1MoserAlphaT, hα1_0 q hq]
      ring
    have hd0 (v w : P9Pt) :
        fderiv ℂ α1 (q, 0) (0, v) w - fderiv ℂ α1 (q, 0) (0, w) v = p81Omega0 v w := by
      have h := hα1_d0 q hq v w
      unfold formDeriv at h
      rw [hα1_fd_y q hq 0 (Metric.mem_ball_self hR0) v,
        hα1_fd_y q hq 0 (Metric.mem_ball_self hR0) w] at h
      exact h
    ext i j
    dsimp only [moserMat, h4b1MoserMat0]
    split_ifs with hi hj hj2
    · rw [hd0, h4b1_homotopy_const]
    · rw [hαt0]
    · rw [hαt0]
    · rfl
  let moserRhs : Q × P9Pt → (Fin 6 → ℂ) := fun p i =>
    if hi : i.val < 5 then -(α1 p (e5 ⟨i.val, hi⟩) - p81ContactFormCLM p.2 (e5 ⟨i.val, hi⟩))
    else 0
  have hmoserRhs_an : ∀ i : Fin 6,
      AnalyticOnNhd ℂ (fun p : Q × P9Pt => moserRhs p i) (U ×ˢ Metric.ball (0 : P9Pt) R0) := by
    intro i p hp
    dsimp only [moserRhs]
    split_ifs with hi
    · have h1 : AnalyticAt ℂ (fun z : Q × P9Pt => α1 z (e5 ⟨i.val, hi⟩)) p :=
        h4b1_an_clm_eval (hα1An p hp) (e5 ⟨i.val, hi⟩)
      have h0c : AnalyticAt ℂ (fun z : Q × P9Pt => p81ContactFormCLM z.2) p :=
        h4b1_an_comp analyticAt_snd (p81ContactFormCLM_analyticOnNhd p.2 trivial)
      have h0 : AnalyticAt ℂ (fun z : Q × P9Pt => p81ContactFormCLM z.2 (e5 ⟨i.val, hi⟩)) p :=
        h4b1_an_clm_eval h0c (e5 ⟨i.val, hi⟩)
      exact (h1.sub h0).neg
    · exact analyticAt_const
  let moserU : Q × ℂ × P9Pt → (Fin 6 → ℂ) := fun p =>
    ((moserMat p).det)⁻¹ • ((moserMat p).adjugate.mulVec (moserRhs (p.1, p.2.2)))
  let moserX : Q × ℂ × P9Pt → P9Pt := fun p j => moserU p j.castSucc
  let moserH : Q × ℂ × P9Pt → ℂ := fun p => -(moserU p 5)
  have hmoserXH_an : ∀ p ∈ U ×ˢ (Set.univ ×ˢ Metric.ball (0 : P9Pt) R0),
      (moserMat p).det ≠ 0 → AnalyticAt ℂ moserX p ∧ AnalyticAt ℂ moserH p := by
    intro p hp hdet
    have hMatAt : ∀ i j, AnalyticAt ℂ (fun z => moserMat z i j) p := fun i j =>
      hmoserMat_an i j p hp
    have hDetAn : AnalyticAt ℂ (fun z => (moserMat z).det) p :=
      h4b1_analyticAt_det moserMat p hMatAt
    have hProj13 : AnalyticAt ℂ (fun z : Q × ℂ × P9Pt => (z.1, z.2.2)) p :=
      analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)
    have hUAt : ∀ i : Fin 6, AnalyticAt ℂ (fun z => moserU z i) p := by
      intro i
      have hmul : AnalyticAt ℂ
          (fun z => ∑ j : Fin 6, (moserMat z).adjugate i j * moserRhs (z.1, z.2.2) j) p :=
        h4b1_analyticAt_sum Finset.univ _ p fun j _ =>
          (h4b1_analyticAt_adjugate moserMat p hMatAt i j).mul
            (h4b1_an_comp hProj13 (hmoserRhs_an j (p.1, p.2.2) ⟨hp.1, hp.2.2⟩))
      have heq : (fun z => moserU z i) =
          fun z => ((moserMat z).det)⁻¹ *
            ∑ j : Fin 6, (moserMat z).adjugate i j * moserRhs (z.1, z.2.2) j := by
        funext z
        simp [moserU, Matrix.mulVec, dotProduct]
      rw [heq]
      exact (hDetAn.inv hdet).mul hmul
    exact ⟨h4b1_analyticAt_pi_fin fun j => hUAt j.castSucc, (hUAt 5).neg⟩
  have hmoser_eqs : ∀ q ∈ U, ∀ t : ℂ, ∀ y ∈ Metric.ball (0 : P9Pt) R0,
      (moserMat (q, t, y)).det ≠ 0 →
      αt (q, t, y) (moserX (q, t, y)) = 0 ∧
      ∀ v : P9Pt,
        formDeriv (fun y' => αt (q, t, y')) y (moserX (q, t, y)) v +
          (α1 (q, y) v - p81ContactFormCLM y v) =
        moserH (q, t, y) * αt (q, t, y) v := by
    intro q hq t y hy hdet
    have hMmul : (moserMat (q, t, y)).mulVec (moserU (q, t, y)) = moserRhs (q, y) := by
      dsimp only [moserU]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    have hmat_ij (i j : Fin 5) :
        moserMat (q, t, y) i.castSucc j.castSucc =
          formDeriv (fun y' => αt (q, t, y')) y (e5 j) (e5 i) := by
      rw [hαt_formDeriv q hq t y hy]
      simp [moserMat, i.isLt, j.isLt]
    have hmat_i5 (i : Fin 5) : moserMat (q, t, y) i.castSucc 5 = αt (q, t, y) (e5 i) := by
      simp [moserMat, i.isLt]
    have hmat_5j (j : Fin 5) : moserMat (q, t, y) 5 j.castSucc = αt (q, t, y) (e5 j) := by
      simp [moserMat, j.isLt]
    have hmat_55 : moserMat (q, t, y) 5 5 = 0 := by
      simp [moserMat]
    have hrow5 : ∑ j : Fin 5, αt (q, t, y) (e5 j) * moserX (q, t, y) j = 0 := by
      have h5 := congrFun hMmul 5
      have hrhs5 : moserRhs (q, y) 5 = 0 := by
        simp [moserRhs]
      rw [hrhs5] at h5
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at h5
      have h5' : (∑ j : Fin 5, αt (q, t, y) (e5 j) * moserX (q, t, y) j) + 0 * moserU (q, t, y) 5 =
          (∑ j : Fin 5, moserMat (q, t, y) 5 j.castSucc * moserU (q, t, y) j.castSucc) +
            moserMat (q, t, y) 5 (Fin.last 5) * moserU (q, t, y) (Fin.last 5) :=
        congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun j _ => by rw [hmat_5j j])
          (by change (0 : ℂ) * moserU (q, t, y) 5 = moserMat (q, t, y) 5 5 * moserU (q, t, y) 5; rw [hmat_55])
      have h5'' := h5'.trans h5
      rw [zero_mul, add_zero] at h5''
      exact h5''
    have hX_decomp : moserX (q, t, y) = ∑ j : Fin 5, moserX (q, t, y) j • e5 j := by
      ext k; simp [e5, Finset.sum_apply, Pi.single_apply]
    have hαX : αt (q, t, y) (moserX (q, t, y)) = 0 := by
      rw [hX_decomp, map_sum]
      have : ∑ j : Fin 5, (αt (q, t, y)) (moserX (q, t, y) j • e5 j) =
          ∑ j : Fin 5, αt (q, t, y) (e5 j) * moserX (q, t, y) j :=
        Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
      rw [this, hrow5]
    refine ⟨hαX, fun v => ?_⟩
    have hv_decomp : v = ∑ i : Fin 5, v i • e5 i := by
      ext k; simp [e5, Finset.sum_apply, Pi.single_apply]
    have hrowi (i : Fin 5) :
        formDeriv (fun y' => αt (q, t, y')) y (moserX (q, t, y)) (e5 i) +
          (α1 (q, y) (e5 i) - p81ContactFormCLM y (e5 i)) =
        moserH (q, t, y) * αt (q, t, y) (e5 i) := by
      have hri := congrFun hMmul i.castSucc
      have hrhs : moserRhs (q, y) i.castSucc = -(α1 (q, y) (e5 i) - p81ContactFormCLM y (e5 i)) := by
        simp [moserRhs, i.isLt]
      rw [hrhs] at hri
      have hlin : formDeriv (fun y' => αt (q, t, y')) y
            (moserX (q, t, y)) (e5 i) =
          ∑ j : Fin 5, moserX (q, t, y) j *
            formDeriv (fun y' => αt (q, t, y')) y (e5 j) (e5 i) := by
        conv_lhs => rw [hX_decomp]
        unfold formDeriv; simp [mul_sub]
      have hri' : (∑ j : Fin 5, formDeriv (fun y' => αt (q, t, y')) y (e5 j) (e5 i) *
            moserX (q, t, y) j) + αt (q, t, y) (e5 i) * moserU (q, t, y) 5 =
          -(α1 (q, y) (e5 i) - p81ContactFormCLM y (e5 i)) := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at hri
        rw [← hri]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hmat_ij i j]
        · change αt (q, t, y) (e5 i) * moserU (q, t, y) 5 =
            moserMat (q, t, y) i.castSucc 5 * moserU (q, t, y) 5
          rw [hmat_i5 i]
      have hsum_comm :
          ∑ j : Fin 5, formDeriv (fun y' => αt (q, t, y')) y (e5 j) (e5 i) * moserX (q, t, y) j =
            formDeriv (fun y' => αt (q, t, y')) y (moserX (q, t, y)) (e5 i) := by
        rw [hlin]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hsum_comm] at hri'
      dsimp only [moserH]
      linear_combination hri'
    rw [hv_decomp]
    have hfd_sum :
        formDeriv (fun y' => αt (q, t, y')) y (moserX (q, t, y)) (∑ i : Fin 5, v i • e5 i) =
          ∑ i : Fin 5, v i * formDeriv (fun y' => αt (q, t, y')) y (moserX (q, t, y)) (e5 i) := by
      unfold formDeriv; simp [map_sum, map_smul, mul_sub]
    rw [hfd_sum, map_sum, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by
      linear_combination v i * hrowi i
  have hmoser_rel : ∀ q t y, α1 (q, y) = p81ContactFormCLM y →
      moserX (q, t, y) = 0 ∧ moserH (q, t, y) = 0 := by
    intro q t y hαeq
    have hrhs0 : moserRhs (q, y) = 0 := by
      ext i; dsimp only [moserRhs]; split_ifs with hi
      · rw [hαeq]; simp
      · rfl
    have hU0 : moserU (q, t, y) = 0 := by simp [moserU, hrhs0]
    exact ⟨by ext j; exact congrFun hU0 j.castSucc, by simp [moserH, hU0]⟩
  have hLoc : ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
      ∃ (ε Bs : ℝ), 0 < ε ∧ ε < R0 ∧ 0 ≤ Bs ∧ Metric.ball q0 ε ⊆ U ∧
        ∀ (q : Q) (t : ℂ) (y : P9Pt),
          q ∈ Metric.ball q0 ε → ‖t - (s : ℂ)‖ < 3 * ε → y ∈ Metric.ball (0 : P9Pt) ε →
          (moserMat (q, t, y)).det ≠ 0 ∧ ‖moserX (q, t, y)‖ ≤ Bs ∧ ‖moserH (q, t, y)‖ ≤ Bs := by
    intro s _
    have hp0 : (q0, (s : ℂ), (0 : P9Pt)) ∈ U ×ˢ (Set.univ ×ˢ Metric.ball (0 : P9Pt) R0) :=
      ⟨hq0, trivial, Metric.mem_ball_self hR0⟩
    have hdet0 : (moserMat (q0, (s : ℂ), 0)).det ≠ 0 := by
      rw [hmoserMat_zero q0 hq0 (s : ℂ)]; exact h4b1MoserMat0_det_ne_zero
    have hDetCont : ContinuousAt (fun p => (moserMat p).det) (q0, (s : ℂ), 0) :=
      (h4b1_analyticAt_det moserMat _ fun i j => hmoserMat_an i j _ hp0).continuousAt
    have hXHAn := hmoserXH_an _ hp0 hdet0
    have hXCont : ContinuousAt moserX (q0, (s : ℂ), 0) := hXHAn.1.continuousAt
    have hHCont : ContinuousAt moserH (q0, (s : ℂ), 0) := hXHAn.2.continuousAt
    have hOpenDet : {p | (moserMat p).det ≠ 0} ∈ 𝓝 (q0, (s : ℂ), (0 : P9Pt)) :=
      hDetCont.preimage_mem_nhds (isOpen_ne.mem_nhds hdet0)
    have hOpenX : {p | ‖moserX p‖ < ‖moserX (q0, (s : ℂ), 0)‖ + 1} ∈
        𝓝 (q0, (s : ℂ), (0 : P9Pt)) :=
      (continuous_norm.continuousAt.comp hXCont).preimage_mem_nhds
        (isOpen_Iio.mem_nhds (lt_add_one _))
    have hOpenH : {p | ‖moserH p‖ < ‖moserH (q0, (s : ℂ), 0)‖ + 1} ∈
        𝓝 (q0, (s : ℂ), (0 : P9Pt)) :=
      (continuous_norm.continuousAt.comp hHCont).preimage_mem_nhds
        (isOpen_Iio.mem_nhds (lt_add_one _))
    have hOpenU : {p : Q × ℂ × P9Pt | p.1 ∈ U} ∈ 𝓝 (q0, (s : ℂ), (0 : P9Pt)) :=
      continuous_fst.continuousAt.preimage_mem_nhds (hOU.mem_nhds hq0)
    have hAll := Filter.inter_mem (Filter.inter_mem hOpenDet hOpenX)
      (Filter.inter_mem hOpenH hOpenU)
    obtain ⟨r, hr, hrSub⟩ := Metric.mem_nhds_iff.mp hAll
    let ε : ℝ := min (r / 4) (R0 / 2)
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    let Bs : ℝ := max (‖moserX (q0, (s : ℂ), 0)‖ + 1) (‖moserH (q0, (s : ℂ), 0)‖ + 1)
    refine ⟨ε, Bs, hε, (min_le_right _ _).trans_lt (half_lt_self hR0),
      le_trans (by positivity) (le_max_left _ _), ?_, ?_⟩
    · intro q hq
      have hmem : (q, (s : ℂ), (0 : P9Pt)) ∈ Metric.ball (q0, (s : ℂ), (0 : P9Pt)) r := by
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
        simp only [dist_self]
        have hq' : dist q q0 < ε := hq
        have hεr : ε ≤ r / 4 := min_le_left _ _
        exact max_lt (by linarith only [hq', hεr, hr]) (max_lt hr hr)
      exact (hrSub hmem).2.2
    · intro q t y hq ht hy
      have hmem : (q, t, y) ∈ Metric.ball (q0, (s : ℂ), (0 : P9Pt)) r := by
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
        have hq' : dist q q0 < ε := hq
        have ht' : dist t (s : ℂ) < 3 * ε := by rwa [dist_eq_norm]
        have hy' : dist y 0 < ε := hy
        have hεr : ε ≤ r / 4 := min_le_left _ _
        exact max_lt (by linarith only [hq', hεr, hr])
          (max_lt (by linarith only [ht', hεr, hr]) (by linarith only [hy', hεr, hr]))
      have hres := hrSub hmem
      exact ⟨hres.1.1, hres.1.2.le.trans (le_max_left _ _), hres.2.1.le.trans (le_max_right _ _)⟩
  choose ε Bs hε_pos hε_lt hBs_nn hε_sub hε_prop using hLoc
  have hCov : Set.Icc (0 : ℝ) 1 ⊆
      ⋃ s : {s : ℝ // s ∈ Set.Icc (0 : ℝ) 1}, Metric.ball s.1 (ε s.1 s.2) := fun s hs =>
    Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hε_pos s hs)⟩
  obtain ⟨F, hFCov⟩ := isCompact_Icc.elim_finite_subcover
    (fun s : {s : ℝ // s ∈ Set.Icc (0 : ℝ) 1} => Metric.ball s.1 (ε s.1 s.2))
    (fun _ => Metric.isOpen_ball) hCov
  have hFne : F.Nonempty := by
    have h0 := hFCov (Set.left_mem_Icc.mpr zero_le_one)
    rcases Set.mem_iUnion₂.mp h0 with ⟨s, hsF, _⟩
    exact ⟨s, hsF⟩
  let δ : ℝ := (F.image fun s => ε s.1 s.2).min' (hFne.image _)
  let B : ℝ := (F.image fun s => Bs s.1 s.2).max' (hFne.image _)
  have hδ_pos : 0 < δ := by
    have hmem : δ ∈ F.image (fun s => ε s.1 s.2) := Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨s, _, hEq⟩
    rw [← hEq]; exact hε_pos s.1 s.2
  have hδ_le : ∀ s ∈ F, δ ≤ ε s.1 s.2 := fun s hs =>
    Finset.min'_le (F.image fun s => ε s.1 s.2) (ε s.1 s.2)
      (Finset.mem_image_of_mem (fun s => ε s.1 s.2) hs)
  have hB_ge : ∀ s ∈ F, Bs s.1 s.2 ≤ B := fun s hs =>
    Finset.le_max' (F.image fun s => Bs s.1 s.2) (Bs s.1 s.2)
      (Finset.mem_image_of_mem (fun s => Bs s.1 s.2) hs)
  obtain ⟨s0, hs0F⟩ := hFne
  have hδ_lt : δ < R0 := (hδ_le s0 hs0F).trans_lt (hε_lt s0.1 s0.2)
  have hδ_sub : Metric.ball q0 δ ⊆ U :=
    (Metric.ball_subset_ball (hδ_le s0 hs0F)).trans (hε_sub s0.1 s0.2)
  refine ⟨δ, B, moserX, moserH, hδ_pos, hδ_lt,
    (hBs_nn s0.1 s0.2).trans (hB_ge s0 hs0F), hδ_sub, ?_⟩
  intro q t y hq ⟨s, hsIcc, hts⟩ hy
  rcases Set.mem_iUnion₂.mp (hFCov hsIcc) with ⟨s1, hs1F, hs_ball⟩
  have hδ1 : δ ≤ ε s1.1 s1.2 := hδ_le s1 hs1F
  have ht1 : ‖t - (s1.1 : ℂ)‖ < 3 * ε s1.1 s1.2 := by
    have hss1 : ‖(s : ℂ) - (s1.1 : ℂ)‖ < ε s1.1 s1.2 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
      exact hs_ball
    calc ‖t - (s1.1 : ℂ)‖ = ‖(t - (s : ℂ)) + ((s : ℂ) - (s1.1 : ℂ))‖ := by ring_nf
      _ ≤ ‖t - (s : ℂ)‖ + ‖(s : ℂ) - (s1.1 : ℂ)‖ := norm_add_le _ _
      _ < 2 * δ + ε s1.1 s1.2 := add_lt_add hts hss1
      _ ≤ 3 * ε s1.1 s1.2 := by linarith only [hδ1]
  have hres := hε_prop s1.1 s1.2 q t y (Metric.ball_subset_ball hδ1 hq) ht1
    (Metric.ball_subset_ball hδ1 hy)
  have hDom : (q, t, y) ∈ U ×ˢ (Set.univ ×ˢ Metric.ball (0 : P9Pt) R0) :=
    ⟨hδ_sub hq, trivial, Metric.ball_subset_ball hδ_lt.le hy⟩
  have hAn := hmoserXH_an _ hDom hres.1
  have hEqs := hmoser_eqs q (hδ_sub hq) t y (Metric.ball_subset_ball hδ_lt.le hy) hres.1
  exact ⟨hAn.1, hAn.2, hres.2.1.trans (hB_ge s1 hs1F), hres.2.2.trans (hB_ge s1 hs1F),
    hEqs.1, hEqs.2, hmoser_rel q t y⟩

/-- Helper 1B.2: Cartan magic formula on a single Moser flow step `t0 → t0 + hStep`. -/
private lemma h4b1_moser_step_pullback
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    (U : Set Q) (q0 : Q) (R0 δ rFlow hStep t0 : ℝ)
    (α1 : Q × P9Pt → (P9Pt →L[ℂ] ℂ))
    (moserX : Q × ℂ × P9Pt → P9Pt) (moserH : Q × ℂ × P9Pt → ℂ)
    (Φ : (Q × ℂ) × ((ℂ × P9Pt × ℂ) × ℂ) → (ℂ × P9Pt × ℂ))
    (hδ_pos : 0 < δ) (hδ_lt : δ < R0) (hδ_sub : Metric.ball q0 δ ⊆ U)
    (hrFlow_pos : 0 < rFlow) (hrFlow_le : rFlow ≤ δ)
    (hhStep_pos : 0 < hStep) (hhStep_lt : hStep < rFlow / 4)
    (ht0_0 : 0 ≤ t0) (ht0_1 : t0 + hStep ≤ 1)
    (hα1An : AnalyticOnNhd ℂ α1 (U ×ˢ Metric.ball (0 : P9Pt) R0))
    (hBox : ∀ (q : Q) (t : ℂ) (y : P9Pt),
      q ∈ Metric.ball q0 δ →
      (∃ s ∈ Set.Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < 2 * δ) →
      y ∈ Metric.ball (0 : P9Pt) δ →
      AnalyticAt ℂ moserX (q, t, y) ∧ AnalyticAt ℂ moserH (q, t, y) ∧
      h4b1MoserAlphaT α1 (q, t, y) (moserX (q, t, y)) = 0 ∧
      (∀ v : P9Pt,
        formDeriv (fun y' => h4b1MoserAlphaT α1 (q, t, y')) y (moserX (q, t, y)) v +
          (α1 (q, y) v - p81ContactFormCLM y v) =
        moserH (q, t, y) * h4b1MoserAlphaT α1 (q, t, y) v))
    (hΦAn : AnalyticOnNhd ℂ Φ
      ((Metric.ball q0 δ ×ˢ {t' : ℂ | ∃ s ∈ Set.Icc (0 : ℝ) 1, ‖t' - (s : ℂ)‖ < δ}) ×ˢ
        Metric.ball ((0 : ℂ × P9Pt × ℂ), (0 : ℂ)) rFlow))
    (hΦ0 : ∀ q ∈ Metric.ball q0 δ, ∀ y ∈ Metric.ball (0 : P9Pt) rFlow,
      Φ ((q, (t0 : ℂ)), ((0, y, 0), 0)) = (0, y, 0))
    (hΦStayODE : ∀ q ∈ Metric.ball q0 δ, ∀ y ∈ Metric.ball (0 : P9Pt) (rFlow / 2),
      ∀ s ∈ Metric.ball (0 : ℂ) (rFlow / 2),
        ‖Φ ((q, (t0 : ℂ)), ((0, y, 0), s))‖ ≤ 3 * δ / 4 ∧
        (Φ ((q, (t0 : ℂ)), ((0, y, 0), s))).1 = s ∧
        HasDerivAt (fun u => Φ ((q, (t0 : ℂ)), ((0, y, 0), u)))
          (1, moserX (q, (t0 : ℂ) + s, (Φ ((q, (t0 : ℂ)), ((0, y, 0), s))).2.1),
            moserH (q, (t0 : ℂ) + s, (Φ ((q, (t0 : ℂ)), ((0, y, 0), s))).2.1)) s)
    (q : Q) (hq : q ∈ Metric.ball q0 δ)
    (y : P9Pt) (hy2 : y ∈ Metric.ball (0 : P9Pt) (rFlow / 2)) (v : P9Pt) :
    h4b1MoserAlphaT α1 (q, ((t0 + hStep : ℝ) : ℂ),
        (Φ ((q, (t0 : ℂ)), ((0, y, 0), (hStep : ℂ)))).2.1)
      (fderiv ℂ (fun y' => (Φ ((q, (t0 : ℂ)), ((0, y', 0), (hStep : ℂ)))).2.1) y v) =
      Complex.exp (Φ ((q, (t0 : ℂ)), ((0, y, 0), (hStep : ℂ)))).2.2 *
        h4b1MoserAlphaT α1 (q, (t0 : ℂ), y) v := by
  let αt := h4b1MoserAlphaT α1
  have hqU : q ∈ U := hδ_sub hq
  have ht0_mem : (t0 : ℂ) ∈ {t' : ℂ | ∃ s ∈ Set.Icc (0 : ℝ) 1, ‖t' - (s : ℂ)‖ < δ} :=
    ⟨t0, ⟨ht0_0, by linarith only [hhStep_pos, ht0_1]⟩, by simp [hδ_pos]⟩
  have hPairMem (y' : P9Pt) (hy' : y' ∈ Metric.ball (0 : P9Pt) (rFlow / 2))
      (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) (rFlow / 2)) :
      (((0 : ℂ), y', (0 : ℂ)), s) ∈ Metric.ball ((0 : ℂ × P9Pt × ℂ), (0 : ℂ)) rFlow := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Prod.norm_def, Prod.norm_def]
    simp only [norm_zero, max_eq_right (norm_nonneg _), max_eq_left (norm_nonneg _)]
    have hyN : ‖y'‖ < rFlow / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy'
    have hsN : ‖s‖ < rFlow / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hs
    exact max_lt (hyN.trans (half_lt_self hrFlow_pos)) (hsN.trans (half_lt_self hrFlow_pos))
  let Ψ : P9Pt × ℂ → P9Pt := fun ys =>
    (Φ ((q, (t0 : ℂ)), ((0, ys.1, 0), ys.2))).2.1
  let gLog : ℂ → ℂ := fun s =>
    (Φ ((q, (t0 : ℂ)), ((0, y, 0), s))).2.2
  have hΨAn : AnalyticOnNhd ℂ Ψ
      (Metric.ball (0 : P9Pt) (rFlow / 2) ×ˢ Metric.ball (0 : ℂ) (rFlow / 2)) := by
    intro ys hys
    have hArg : AnalyticAt ℂ
        (fun z : P9Pt × ℂ => ((q, (t0 : ℂ)), (((0 : ℂ), z.1, (0 : ℂ)), z.2))) ys :=
      analyticAt_const.prod
        ((analyticAt_const.prod (analyticAt_fst.prod analyticAt_const)).prod analyticAt_snd)
    have hΦc := h4b1_an_comp hArg
      (hΦAn _ ⟨⟨hq, ht0_mem⟩, hPairMem ys.1 hys.1 ys.2 hys.2⟩)
    exact h4b1_an_comp (h4b1_an_comp hΦc analyticAt_snd) analyticAt_fst
  let η : ℂ → ℂ := fun s =>
    αt (q, (t0 : ℂ) + s, Ψ (y, s)) (fderiv ℂ (fun y' => Ψ (y', s)) y v)
  have hDerivZero : ∀ s ∈ Metric.ball (0 : ℂ) (rFlow / 2),
      HasDerivAt (fun u => Complex.exp (-gLog u) * η u) 0 s := by
    intro s hs
    have hsN : ‖s‖ < rFlow / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hs
    have hys : (y, s) ∈ Metric.ball (0 : P9Pt) (rFlow / 2) ×ˢ Metric.ball (0 : ℂ) (rFlow / 2) :=
      ⟨hy2, hs⟩
    have hStayAll := hΦStayODE q hq y hy2 s hs
    have hγ_norm : ‖Ψ (y, s)‖ < δ := by
      have h1 := hStayAll.1
      rw [Prod.norm_def, Prod.norm_def] at h1
      have h2 : ‖Ψ (y, s)‖ ≤ 3 * δ / 4 :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) h1)
      linarith only [h2, hδ_pos]
    have hγ_ball : Ψ (y, s) ∈ Metric.ball (0 : P9Pt) δ := by
      rwa [Metric.mem_ball, dist_zero_right]
    have hγ_R0 : Ψ (y, s) ∈ Metric.ball (0 : P9Pt) R0 :=
      Metric.ball_subset_ball hδ_lt.le hγ_ball
    have hts_box : ∃ u ∈ Set.Icc (0 : ℝ) 1, ‖((t0 : ℂ) + s) - (u : ℂ)‖ < 2 * δ :=
      ⟨t0, ⟨ht0_0, by linarith only [hhStep_pos, ht0_1]⟩, by
        rw [add_sub_cancel_left]; linarith only [hsN, hrFlow_le, hδ_pos]⟩
    have hBoxS := hBox q ((t0 : ℂ) + s) (Ψ (y, s)) hq hts_box hγ_ball
    have hgLog_d : HasDerivAt gLog (moserH (q, (t0 : ℂ) + s, Ψ (y, s))) s :=
      ((ContinuousLinearMap.snd ℂ P9Pt ℂ).comp
        (ContinuousLinearMap.snd ℂ ℂ (P9Pt × ℂ))).hasFDerivAt.comp_hasDerivAt s hStayAll.2.2
    have hγ_d : HasDerivAt (fun u => Ψ (y, u)) (moserX (q, (t0 : ℂ) + s, Ψ (y, s))) s :=
      ((ContinuousLinearMap.fst ℂ P9Pt ℂ).comp
        (ContinuousLinearMap.snd ℂ ℂ (P9Pt × ℂ))).hasFDerivAt.comp_hasDerivAt s hStayAll.2.2
    let ξ : ℂ → P9Pt := fun u => fderiv ℂ (fun y' => Ψ (y', u)) y v
    have hξ_eq : ∀ u ∈ Metric.ball (0 : ℂ) (rFlow / 2),
        ξ u = fderiv ℂ Ψ (y, u) (v, 0) := by
      intro u hu
      have hcomp := (hΨAn (y, u) ⟨hy2, hu⟩).differentiableAt.hasFDerivAt.comp y
        ((hasFDerivAt_id (𝕜 := ℂ) y).prodMk (hasFDerivAt_const u y))
      dsimp only [ξ]
      change fderiv ℂ (Ψ ∘ fun x => (id x, u)) y v = _
      rw [hcomp.fderiv]; rfl
    have hξ_d : HasDerivAt ξ
        (fderiv ℂ (fun w => moserX (q, (t0 : ℂ) + s, w)) (Ψ (y, s)) (ξ s)) s := by
      have hSymm := (hΨAn (y, s) hys).contDiffAt (n := ⊤) |>.isSymmSndFDerivAt le_top
        ((0 : P9Pt), (1 : ℂ)) (v, (0 : ℂ))
      have hFderivΨ_an : AnalyticAt ℂ (fderiv ℂ Ψ) (y, s) := (hΨAn (y, s) hys).fderiv
      have hDξ : HasDerivAt (fun u => fderiv ℂ Ψ (y, u) (v, 0))
          (fderiv ℂ (fderiv ℂ Ψ) (y, s) (0, 1) (v, 0)) s := by
        have h1 : HasFDerivAt (fun p : P9Pt × ℂ => fderiv ℂ Ψ p (v, 0))
            ((ContinuousLinearMap.apply ℂ P9Pt (v, (0 : ℂ))).comp (fderiv ℂ (fderiv ℂ Ψ) (y, s)))
            (y, s) :=
          (ContinuousLinearMap.apply ℂ P9Pt (v, (0 : ℂ))).hasFDerivAt.comp (y, s)
            hFderivΨ_an.differentiableAt.hasFDerivAt
        have h2 : HasDerivAt (fun u : ℂ => ((y : P9Pt), u)) ((0 : P9Pt), (1 : ℂ)) s :=
          (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
        exact h1.comp_hasDerivAt s h2
      have hEqOnNhd : (fun p : P9Pt × ℂ => fderiv ℂ Ψ p (0, 1)) =ᶠ[𝓝 (y, s)]
          fun p : P9Pt × ℂ => moserX (q, (t0 : ℂ) + p.2, Ψ p) := by
        filter_upwards [(Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hys] with p hp
        have hpStay := hΦStayODE q hq p.1 hp.1 p.2 hp.2
        have h1 : HasDerivAt (fun u => Ψ (p.1, u)) (fderiv ℂ Ψ p (0, 1)) p.2 := by
          have hLine : HasDerivAt (fun u : ℂ => (p.1, u)) ((0 : P9Pt), (1 : ℂ)) p.2 :=
            (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
          have h := (hΨAn p hp).differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 hLine
          exact h
        have h2 : HasDerivAt (fun u => Ψ (p.1, u)) (moserX (q, (t0 : ℂ) + p.2, Ψ p)) p.2 :=
          ((ContinuousLinearMap.fst ℂ P9Pt ℂ).comp
            (ContinuousLinearMap.snd ℂ ℂ (P9Pt × ℂ))).hasFDerivAt.comp_hasDerivAt p.2 hpStay.2.2
        exact h1.unique h2
      have hRHS_fd :
          fderiv ℂ (fun p : P9Pt × ℂ => moserX (q, (t0 : ℂ) + p.2, Ψ p)) (y, s) (v, 0) =
            fderiv ℂ (fun w => moserX (q, (t0 : ℂ) + s, w)) (Ψ (y, s)) (ξ s) := by
        have hArg : HasFDerivAt
            (fun p : P9Pt × ℂ => (q, (t0 : ℂ) + p.2, Ψ p))
            ((0 : P9Pt × ℂ →L[ℂ] Q).prod
              ((ContinuousLinearMap.snd ℂ P9Pt ℂ).prod (fderiv ℂ Ψ (y, s)))) (y, s) := by
          refine (hasFDerivAt_const q (y, s)).prodMk ?_
          have hadd : HasFDerivAt (fun p : P9Pt × ℂ => (t0 : ℂ) + p.2)
              (ContinuousLinearMap.snd ℂ P9Pt ℂ) (y, s) := by
            have h := (hasFDerivAt_const (t0 : ℂ) (y, s)).add
              (ContinuousLinearMap.snd ℂ P9Pt ℂ).hasFDerivAt
            rwa [zero_add] at h
          exact hadd.prodMk (hΨAn (y, s) hys).differentiableAt.hasFDerivAt
        have hComp1 := hBoxS.1.differentiableAt.hasFDerivAt.comp (y, s) hArg
        have hComp2 : HasFDerivAt (fun w => moserX (q, (t0 : ℂ) + s, w))
            ((fderiv ℂ moserX (q, (t0 : ℂ) + s, Ψ (y, s))).comp
              ((0 : P9Pt →L[ℂ] Q).prod ((0 : P9Pt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ P9Pt))))
            (Ψ (y, s)) :=
          hBoxS.1.differentiableAt.hasFDerivAt.comp (Ψ (y, s))
            ((hasFDerivAt_const q (Ψ (y, s))).prodMk
              ((hasFDerivAt_const ((t0 : ℂ) + s) (Ψ (y, s))).prodMk (hasFDerivAt_id (Ψ (y, s)))))
        change fderiv ℂ (moserX ∘ fun p : P9Pt × ℂ => (q, (t0 : ℂ) + p.2, Ψ p)) (y, s) (v, 0) = _
        rw [hComp1.fderiv, hComp2.fderiv, hξ_eq s hs]
        simp
      have hLHS_fd :
          fderiv ℂ (fun p : P9Pt × ℂ => fderiv ℂ Ψ p (0, 1)) (y, s) (v, 0) =
            fderiv ℂ (fderiv ℂ Ψ) (y, s) (v, 0) (0, 1) := by
        have h1 := (ContinuousLinearMap.apply ℂ P9Pt ((0 : P9Pt), (1 : ℂ))).hasFDerivAt.comp
          (y, s) hFderivΨ_an.differentiableAt.hasFDerivAt
        change fderiv ℂ (⇑(ContinuousLinearMap.apply ℂ P9Pt ((0 : P9Pt), (1 : ℂ))) ∘ fderiv ℂ Ψ) (y, s) (v, 0) = _
        rw [h1.fderiv]; rfl
      have hValEq : fderiv ℂ (fderiv ℂ Ψ) (y, s) (0, 1) (v, 0) =
          fderiv ℂ (fun w => moserX (q, (t0 : ℂ) + s, w)) (Ψ (y, s)) (ξ s) := by
        rw [hSymm, ← hLHS_fd, hEqOnNhd.fderiv_eq, hRHS_fd]
      rw [hValEq] at hDξ
      refine hDξ.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hs] with u hu
      exact hξ_eq u hu
    have hαt_d : HasDerivAt (fun u => αt (q, (t0 : ℂ) + u, Ψ (y, u)))
        ((α1 (q, Ψ (y, s)) - p81ContactFormCLM (Ψ (y, s))) +
          fderiv ℂ (fun w => αt (q, (t0 : ℂ) + s, w)) (Ψ (y, s))
            (moserX (q, (t0 : ℂ) + s, Ψ (y, s)))) s := by
      have hα0_d : HasDerivAt (fun u => p81ContactFormCLM (Ψ (y, u)))
          (fderiv ℂ p81ContactFormCLM (Ψ (y, s)) (moserX (q, (t0 : ℂ) + s, Ψ (y, s)))) s := by
        have h := (p81ContactFormCLM_hasFDerivAt (Ψ (y, s))).comp_hasDerivAt s hγ_d
        rwa [(p81ContactFormCLM_hasFDerivAt (Ψ (y, s))).fderiv]
      have hα1_y_diff : DifferentiableAt ℂ (fun w => α1 (q, w)) (Ψ (y, s)) :=
        (hα1An (q, Ψ (y, s)) ⟨hqU, hγ_R0⟩).differentiableAt.comp (Ψ (y, s))
          ((differentiableAt_const q).prodMk differentiableAt_id)
      have hα1_d : HasDerivAt (fun u => α1 (q, Ψ (y, u)))
          (fderiv ℂ (fun w => α1 (q, w)) (Ψ (y, s)) (moserX (q, (t0 : ℂ) + s, Ψ (y, s)))) s := by
        have h := hα1_y_diff.hasFDerivAt.comp_hasDerivAt s hγ_d
        exact h
      have hadd : HasDerivAt (fun u : ℂ => (t0 : ℂ) + u) (1 : ℂ) s :=
        ((hasDerivAt_const s (t0 : ℂ)).add (hasDerivAt_id s)).congr_deriv (by ring)
      have h1sub : HasDerivAt (fun u : ℂ => 1 - ((t0 : ℂ) + u)) (-1 : ℂ) s :=
        ((hasDerivAt_const s (1 : ℂ)).sub hadd).congr_deriv (by ring)
      have htot := (h1sub.smul hα0_d).add (hadd.smul hα1_d)
      have hfd_αt :
          fderiv ℂ (fun w => αt (q, (t0 : ℂ) + s, w)) (Ψ (y, s)) =
            (1 - ((t0 : ℂ) + s)) • fderiv ℂ p81ContactFormCLM (Ψ (y, s)) +
              ((t0 : ℂ) + s) • fderiv ℂ (fun w => α1 (q, w)) (Ψ (y, s)) := by
        have h0 := (p81ContactFormCLM_hasFDerivAt (Ψ (y, s))).differentiableAt.hasFDerivAt
        have h := (h0.const_smul (1 - ((t0 : ℂ) + s))).add
          (hα1_y_diff.hasFDerivAt.const_smul ((t0 : ℂ) + s))
        exact h.fderiv
      refine htot.congr_deriv ?_
      ext w
      rw [hfd_αt]
      simp
      ring
    have hZeroOnNhd : (fun w => αt (q, (t0 : ℂ) + s, w) (moserX (q, (t0 : ℂ) + s, w))) =ᶠ[𝓝 (Ψ (y, s))]
        fun _ => (0 : ℂ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hγ_ball] with w hw
      exact (hBox q ((t0 : ℂ) + s) w hq hts_box hw).2.2.1
    have hαt_w_diff : DifferentiableAt ℂ (fun w => αt (q, (t0 : ℂ) + s, w)) (Ψ (y, s)) := by
      have h0 := (p81ContactFormCLM_hasFDerivAt (Ψ (y, s))).differentiableAt
      have h1 := (hα1An (q, Ψ (y, s)) ⟨hqU, hγ_R0⟩).differentiableAt.comp (Ψ (y, s))
        ((differentiableAt_const q).prodMk differentiableAt_id)
      dsimp only [αt, h4b1MoserAlphaT]
      exact (h0.const_smul (1 - ((t0 : ℂ) + s))).add (h1.const_smul ((t0 : ℂ) + s))
    have hX_w_diff : DifferentiableAt ℂ (fun w => moserX (q, (t0 : ℂ) + s, w)) (Ψ (y, s)) :=
      hBoxS.1.differentiableAt.comp (Ψ (y, s))
        ((differentiableAt_const q).prodMk
          ((differentiableAt_const ((t0 : ℂ) + s)).prodMk differentiableAt_id))
    have hProdZero :
        αt (q, (t0 : ℂ) + s, Ψ (y, s))
            (fderiv ℂ (fun w => moserX (q, (t0 : ℂ) + s, w)) (Ψ (y, s)) (ξ s)) +
          fderiv ℂ (fun w => αt (q, (t0 : ℂ) + s, w)) (Ψ (y, s)) (ξ s)
            (moserX (q, (t0 : ℂ) + s, Ψ (y, s))) = 0 := by
      have h1 := hαt_w_diff.hasFDerivAt.clm_apply hX_w_diff.hasFDerivAt
      have h2 : HasFDerivAt (fun w : P9Pt => αt (q, (t0 : ℂ) + s, w) (moserX (q, (t0 : ℂ) + s, w)))
          (0 : P9Pt →L[ℂ] ℂ) (Ψ (y, s)) :=
        (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) (Ψ (y, s))).congr_of_eventuallyEq hZeroOnNhd
      have hEq := h1.unique h2
      simpa using congrArg (fun L : P9Pt →L[ℂ] ℂ => L (ξ s)) hEq
    have hη_d : HasDerivAt η (moserH (q, (t0 : ℂ) + s, Ψ (y, s)) * η s) s := by
      have h1 := hαt_d.clm_apply hξ_d
      refine h1.congr_deriv ?_
      have hM2 := hBoxS.2.2.2 (ξ s)
      unfold formDeriv at hM2
      dsimp only [η, ξ]
      simp only [add_apply, sub_apply]
      linear_combination hProdZero + hM2
    have hExp_d : HasDerivAt (fun u => Complex.exp (-gLog u))
        (Complex.exp (-gLog s) * (-moserH (q, (t0 : ℂ) + s, Ψ (y, s)))) s :=
      (Complex.hasDerivAt_exp (-gLog s)).comp s hgLog_d.neg
    refine (hExp_d.mul hη_d).congr_deriv ?_
    ring
  have hhBall : (hStep : ℂ) ∈ Metric.ball (0 : ℂ) (rFlow / 2) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hhStep_pos.le]
    linarith only [hhStep_lt, hrFlow_pos]
  have hConst : Complex.exp (-gLog (hStep : ℂ)) * η (hStep : ℂ) =
      Complex.exp (-gLog 0) * η 0 :=
    (convex_ball (0 : ℂ) (rFlow / 2)).is_const_of_fderivWithin_eq_zero
      (fun u hu => (hDerivZero u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hDerivZero u hu).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (Metric.isOpen_ball.uniqueDiffWithinAt hu)]
        ext; simp)
      hhBall (Metric.mem_ball_self (by positivity))
  have hyF : y ∈ Metric.ball (0 : P9Pt) rFlow :=
    Metric.ball_subset_ball (half_le_self hrFlow_pos.le) hy2
  have hg0 : gLog 0 = 0 := by
    have h0 := hΦ0 q hq y hyF
    exact congrArg (fun r => r.2.2) h0
  have hη0 : η 0 = αt (q, (t0 : ℂ), y) v := by
    have hΨ0 : (fun y' => Ψ (y', 0)) =ᶠ[𝓝 y] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hyF] with y' hy'
      exact congrArg (fun r => r.2.1) (hΦ0 q hq y' hy')
    have hfd0 : fderiv ℂ (fun y' => Ψ (y', 0)) y = ContinuousLinearMap.id ℂ P9Pt := by
      rw [hΨ0.fderiv_eq, fderiv_id]
    have hΨ0y : Ψ (y, 0) = y := hΨ0.self_of_nhds
    dsimp only [η]
    rw [hΨ0y, hfd0]
    simp
  rw [hg0, neg_zero, Complex.exp_zero, one_mul, hη0] at hConst
  have hMul := congrArg (fun z : ℂ => Complex.exp (gLog (hStep : ℂ)) * z) hConst
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul] at hMul
  have htEq : (t0 : ℂ) + (hStep : ℂ) = ((t0 + hStep : ℝ) : ℂ) := by push_cast; ring
  dsimp only [η, Ψ, gLog] at hMul
  rw [htEq] at hMul
  exact hMul

/-- Helper 1B.3: construct single-step forward/backward Moser flows and prove their
analyticity, mutual invertibility, relative fixing, and contact pullback. -/
private lemma h4b1_moser_steps
    (hCpxFlow : T_6_1_uniform_complex_flow_v1)
    (hFlowUniq : T_4_1_flow_uniqueness)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    (U : Set Q) (q0 : Q) (R0 δ B : ℝ)
    (α1 : Q × P9Pt → (P9Pt →L[ℂ] ℂ))
    (moserX : Q × ℂ × P9Pt → P9Pt) (moserH : Q × ℂ × P9Pt → ℂ)
    (hδ_pos : 0 < δ) (hδ_lt : δ < R0) (_hB_nn : 0 ≤ B) (hδ_sub : Metric.ball q0 δ ⊆ U)
    (hα1An : AnalyticOnNhd ℂ α1 (U ×ˢ Metric.ball (0 : P9Pt) R0))
    (hBox : ∀ (q : Q) (t : ℂ) (y : P9Pt),
      q ∈ Metric.ball q0 δ →
      (∃ s ∈ Set.Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < 2 * δ) →
      y ∈ Metric.ball (0 : P9Pt) δ →
      AnalyticAt ℂ moserX (q, t, y) ∧ AnalyticAt ℂ moserH (q, t, y) ∧
      ‖moserX (q, t, y)‖ ≤ B ∧ ‖moserH (q, t, y)‖ ≤ B ∧
      h4b1MoserAlphaT α1 (q, t, y) (moserX (q, t, y)) = 0 ∧
      (∀ v : P9Pt,
        formDeriv (fun y' => h4b1MoserAlphaT α1 (q, t, y')) y (moserX (q, t, y)) v +
          (α1 (q, y) v - p81ContactFormCLM y v) =
        moserH (q, t, y) * h4b1MoserAlphaT α1 (q, t, y) v) ∧
      (α1 (q, y) = p81ContactFormCLM y → moserX (q, t, y) = 0 ∧ moserH (q, t, y) = 0)) :
    ∃ (rFlow : ℝ) (N : ℕ) (stepFwd stepBwd : ℝ → Q → P9Pt → P9Pt) (stepLog : ℝ → Q → P9Pt → ℂ),
      0 < rFlow ∧ rFlow ≤ δ ∧ 0 < N ∧
      ∀ (t0 : ℝ), 0 ≤ t0 → t0 + 1 / (N : ℝ) ≤ 1 →
        ∃ r_st : ℝ, 0 < r_st ∧ r_st < rFlow / 2 ∧
          AnalyticOnNhd ℂ (fun p : Q × P9Pt => stepFwd t0 p.1 p.2)
            (Metric.ball q0 δ ×ˢ Metric.ball (0 : P9Pt) (rFlow / 2)) ∧
          AnalyticOnNhd ℂ (fun p : Q × P9Pt => stepLog t0 p.1 p.2)
            (Metric.ball q0 δ ×ˢ Metric.ball (0 : P9Pt) (rFlow / 2)) ∧
          AnalyticOnNhd ℂ (fun p : Q × P9Pt => stepBwd t0 p.1 p.2)
            (Metric.ball q0 δ ×ˢ Metric.ball (0 : P9Pt) (rFlow / 2)) ∧
          (∀ q ∈ Metric.ball q0 δ, ∀ y ∈ Metric.ball (0 : P9Pt) r_st,
            stepFwd t0 q y ∈ Metric.ball (0 : P9Pt) (rFlow / 2) →
            stepBwd t0 q (stepFwd t0 q y) = y) ∧
          (∀ q ∈ Metric.ball q0 δ, ∀ z ∈ Metric.ball (0 : P9Pt) r_st,
            stepBwd t0 q z ∈ Metric.ball (0 : P9Pt) (rFlow / 2) →
            stepFwd t0 q (stepBwd t0 q z) = z) ∧
          (∀ q ∈ Metric.ball q0 δ, ∀ y ∈ Metric.ball (0 : P9Pt) r_st,
            α1 (q, y) = p81ContactFormCLM y →
            stepFwd t0 q y = y ∧ stepLog t0 q y = 0 ∧ stepBwd t0 q y = y) ∧
          (∀ q ∈ Metric.ball q0 δ, ∀ y ∈ Metric.ball (0 : P9Pt) r_st, ∀ v : P9Pt,
            h4b1MoserAlphaT α1 (q, ((t0 + 1 / (N : ℝ) : ℝ) : ℂ), stepFwd t0 q y)
                (fderiv ℂ (stepFwd t0 q) y v) =
              Complex.exp (stepLog t0 q y) * h4b1MoserAlphaT α1 (q, (t0 : ℂ), y) v) := by
  let W0 : Set Q := Metric.ball q0 δ
  let Vt0 : Set ℂ := {t0 : ℂ | ∃ s ∈ Set.Icc (0 : ℝ) 1, ‖t0 - (s : ℂ)‖ < δ}
  have hOW0 : IsOpen W0 := Metric.isOpen_ball
  have hOVt0 : IsOpen Vt0 := by
    have heq : Vt0 = ⋃ s ∈ Set.Icc (0 : ℝ) 1, Metric.ball (s : ℂ) δ := by
      ext t0; simp [Vt0, Metric.mem_ball, dist_eq_norm]
    rw [heq]
    exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let U' : Set (Q × ℂ) := W0 ×ˢ Vt0
  have hOU' : IsOpen U' := hOW0.prod hOVt0
  let M_bnd : ℝ := max 1 B
  have hM_bnd : 0 ≤ M_bnd := le_trans zero_le_one (le_max_left _ _)
  let F_ode : (Q × ℂ) × (ℂ × P9Pt × ℂ) → (ℂ × P9Pt × ℂ) := fun p =>
    (1, moserX (p.1.1, p.1.2 + p.2.1, p.2.2.1), moserH (p.1.1, p.1.2 + p.2.1, p.2.2.1))
  have hF_inBox : ∀ p ∈ U' ×ˢ Metric.ball (0 : ℂ × P9Pt × ℂ) δ,
      p.1.1 ∈ Metric.ball q0 δ ∧
      (∃ s ∈ Set.Icc (0 : ℝ) 1, ‖(p.1.2 + p.2.1) - (s : ℂ)‖ < 2 * δ) ∧
      p.2.2.1 ∈ Metric.ball (0 : P9Pt) δ := by
    intro p hp
    rcases hp.1.2 with ⟨s, hs, hts⟩
    have hp2 : ‖p.2‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hp.2
    have hτ : ‖p.2.1‖ < δ := (norm_fst_le p.2).trans_lt hp2
    have hy : ‖p.2.2.1‖ < δ :=
      (norm_fst_le p.2.2).trans_lt ((norm_snd_le p.2).trans_lt hp2)
    refine ⟨hp.1.1, ⟨s, hs, ?_⟩, by rwa [Metric.mem_ball, dist_zero_right]⟩
    calc ‖p.1.2 + p.2.1 - (s : ℂ)‖ = ‖(p.1.2 - (s : ℂ)) + p.2.1‖ := by ring_nf
      _ ≤ ‖p.1.2 - (s : ℂ)‖ + ‖p.2.1‖ := norm_add_le _ _
      _ < δ + δ := add_lt_add hts hτ
      _ = 2 * δ := by ring
  have hF_an : AnalyticOnNhd ℂ F_ode (U' ×ˢ Metric.ball (0 : ℂ × P9Pt × ℂ) δ) := by
    intro p hp
    obtain ⟨hq, ht, hy⟩ := hF_inBox p hp
    have hB := hBox _ _ _ hq ht hy
    have hArg : AnalyticAt ℂ
        (fun z : (Q × ℂ) × (ℂ × P9Pt × ℂ) => (z.1.1, z.1.2 + z.2.1, z.2.2.1)) p :=
      (analyticAt_fst.comp analyticAt_fst).prod
        (((analyticAt_snd.comp analyticAt_fst).add (analyticAt_fst.comp analyticAt_snd)).prod
          (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)))
    exact analyticAt_const.prod
      ((h4b1_an_comp hArg hB.1).prod (h4b1_an_comp hArg hB.2.1))
  have hF_bnd : ∀ p ∈ U' ×ˢ Metric.ball (0 : ℂ × P9Pt × ℂ) δ, ‖F_ode p‖ ≤ M_bnd := by
    intro p hp
    obtain ⟨hq, ht, hy⟩ := hF_inBox p hp
    have hb := hBox _ _ _ hq ht hy
    dsimp only [F_ode]
    rw [Prod.norm_def, Prod.norm_def, norm_one]
    exact max_le (le_max_left 1 B)
      (max_le (hb.2.2.1.trans (le_max_right 1 B)) (hb.2.2.2.1.trans (le_max_right 1 B)))
  obtain ⟨rFlow, hrFlow_pos, hrFlow_le, hFlowGen⟩ := hCpxFlow δ M_bnd hδ_pos hM_bnd
  have hrFlow_le_δ : rFlow ≤ δ := hrFlow_le.trans (half_le_self hδ_pos.le)
  obtain ⟨Φ, hΦAn, hΦProps⟩ := hFlowGen (Q × ℂ) (ℂ × P9Pt × ℂ) U' F_ode hOU' hF_an hF_bnd
  let N : ℕ := Nat.floor (4 / rFlow) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let hStep : ℝ := 1 / (N : ℝ)
  have hhStep_pos : 0 < hStep := by positivity
  have hhStep_lt : hStep < rFlow / 4 := by
    have hfl : 4 / rFlow < (N : ℝ) := by
      dsimp only [N]; push_cast; exact Nat.lt_floor_add_one (4 / rFlow)
    have h1 : 4 < (N : ℝ) * rFlow := (div_lt_iff₀ hrFlow_pos).mp hfl
    dsimp only [hStep]
    rw [div_lt_iff₀ hN_real_pos]
    linarith only [h1]
  have hhStep_lt_half : hStep < rFlow / 2 := hhStep_lt.trans (by linarith only [hrFlow_pos])
  have hrFlow_half_lt : rFlow / 2 < rFlow := half_lt_self hrFlow_pos
  have h34_lt : 3 * δ / 4 < δ := by linarith only [hδ_pos]
  have hhStep_le_34 : hStep ≤ 3 * δ / 4 := by linarith only [hhStep_lt, hrFlow_le_δ, hδ_pos]
  have hhStep_lt_2δ : hStep < 2 * δ := lt_of_le_of_lt hhStep_le_34 (by linarith only [hδ_pos])
  have hZeroBall : ∀ (y : P9Pt), y ∈ Metric.ball (0 : P9Pt) rFlow →
      ((0 : ℂ), y, (0 : ℂ)) ∈ Metric.ball (0 : ℂ × P9Pt × ℂ) rFlow := fun y hy => by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def]
    simp only [norm_zero, max_eq_right (norm_nonneg _), max_eq_left (norm_nonneg _)]
    simpa [Metric.mem_ball, dist_zero_right] using hy
  have hΦ_fst_eq : ∀ q ∈ W0, ∀ t0 ∈ Vt0, ∀ y ∈ Metric.ball (0 : P9Pt) rFlow,
      ∀ s ∈ Metric.ball (0 : ℂ) rFlow,
        (Φ ((q, t0), ((0, y, 0), s))).1 = s := by
    intro q hq t0 ht0 y hy s hs
    have hBall : ∀ z ∈ Metric.ball (0 : ℂ) rFlow,
        (((0 : ℂ), y, (0 : ℂ)), z) ∈ Metric.ball ((0 : ℂ × P9Pt × ℂ), (0 : ℂ)) rFlow := by
      intro z hz
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Prod.norm_def, Prod.norm_def]
      simp only [norm_zero, max_eq_right (norm_nonneg _), max_eq_left (norm_nonneg _)]
      exact max_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
        (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    let g : ℂ → ℂ := fun z => (Φ ((q, t0), ((0, y, 0), z))).1 - z
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      have h0 := (hΦProps (q, t0) ⟨hq, ht0⟩).1 ((0 : ℂ), y, (0 : ℂ)) (hZeroBall y hy)
      rw [h0]; simp
    have hgd : ∀ z ∈ Metric.ball (0 : ℂ) rFlow, HasDerivAt g 0 z := by
      intro z hz
      have hode := ((hΦProps (q, t0) ⟨hq, ht0⟩).2 (((0 : ℂ), y, (0 : ℂ)), z) (hBall z hz)).2.2
      have hfst : HasDerivAt (fun u => (Φ ((q, t0), ((0, y, 0), u))).1) 1 z :=
        (ContinuousLinearMap.fst ℂ ℂ (P9Pt × ℂ)).hasFDerivAt.comp_hasDerivAt z hode
      exact (hfst.sub (hasDerivAt_id z)).congr_deriv (sub_self 1)
    have hconst : g s = g 0 :=
      (convex_ball (0 : ℂ) rFlow).is_const_of_fderivWithin_eq_zero
        (fun z hz => (hgd z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => by
          rw [(hgd z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (Metric.isOpen_ball.uniqueDiffWithinAt hz)]
          ext; simp)
        hs (Metric.mem_ball_self hrFlow_pos)
    exact sub_eq_zero.mp (hconst.trans hg0)
  let stepFwd : ℝ → Q → P9Pt → P9Pt := fun t0 q y =>
    (Φ ((q, (t0 : ℂ)), ((0, y, 0), (hStep : ℂ)))).2.1
  let stepLog : ℝ → Q → P9Pt → ℂ := fun t0 q y =>
    (Φ ((q, (t0 : ℂ)), ((0, y, 0), (hStep : ℂ)))).2.2
  let stepBwd : ℝ → Q → P9Pt → P9Pt := fun t0 q y =>
    (Φ ((q, ((t0 + hStep : ℝ) : ℂ)), ((0, y, 0), (-(hStep : ℂ))))).2.1
  let G_fwd : (Q × ℂ) × (ℂ × P9Pt) → (ℂ × P9Pt) := fun p =>
    (1, moserX (p.1.1, p.1.2 + p.2.1, p.2.2))
  let G_bwd : (Q × ℂ) × (ℂ × P9Pt) → (ℂ × P9Pt) := fun p =>
    (-1, -moserX (p.1.1, p.1.2 + p.2.1, p.2.2))
  have hG_an_bnd :
      AnalyticOnNhd ℂ G_fwd (U' ×ˢ Metric.ball (0 : ℂ × P9Pt) δ) ∧
      (∀ p ∈ U' ×ˢ Metric.ball (0 : ℂ × P9Pt) δ, ‖G_fwd p‖ ≤ M_bnd) ∧
      AnalyticOnNhd ℂ G_bwd (U' ×ˢ Metric.ball (0 : ℂ × P9Pt) δ) ∧
      (∀ p ∈ U' ×ˢ Metric.ball (0 : ℂ × P9Pt) δ, ‖G_bwd p‖ ≤ M_bnd) := by
    have hLift : ∀ p ∈ U' ×ˢ Metric.ball (0 : ℂ × P9Pt) δ,
        (p.1, (p.2.1, p.2.2, (0 : ℂ))) ∈ U' ×ˢ Metric.ball (0 : ℂ × P9Pt × ℂ) δ := by
      intro p hp
      refine ⟨hp.1, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def, norm_zero,
        max_eq_left (norm_nonneg _)]
      simpa [Metric.mem_ball, dist_zero_right, Prod.norm_def] using hp.2
    have hGfwd_an : AnalyticOnNhd ℂ G_fwd (U' ×ˢ Metric.ball (0 : ℂ × P9Pt) δ) := by
      intro p hp
      have h1 : AnalyticAt ℂ
          (fun z : (Q × ℂ) × (ℂ × P9Pt) => (z.1, (z.2.1, z.2.2, (0 : ℂ)))) p :=
        analyticAt_fst.prod
          ((analyticAt_fst.comp analyticAt_snd).prod
            ((analyticAt_snd.comp analyticAt_snd).prod analyticAt_const))
      have h2 : AnalyticAt ℂ (fun z : (Q × ℂ) × (ℂ × P9Pt) => F_ode (z.1, (z.2.1, z.2.2, (0 : ℂ)))) p :=
        h4b1_an_comp h1 (hF_an _ (hLift p hp))
      have h3 : AnalyticAt ℂ (fun z : (Q × ℂ) × (ℂ × P9Pt) => (F_ode (z.1, (z.2.1, z.2.2, (0 : ℂ)))).2) p :=
        h4b1_an_comp h2 analyticAt_snd
      have h4 : AnalyticAt ℂ (fun z : (Q × ℂ) × (ℂ × P9Pt) => (F_ode (z.1, (z.2.1, z.2.2, (0 : ℂ)))).2.1) p :=
        h4b1_an_comp h3 analyticAt_fst
      exact analyticAt_const.prod h4
    have hGfwd_bnd : ∀ p ∈ U' ×ˢ Metric.ball (0 : ℂ × P9Pt) δ, ‖G_fwd p‖ ≤ M_bnd := by
      intro p hp
      have hfb := hF_bnd _ (hLift p hp)
      dsimp only [G_fwd, F_ode] at hfb ⊢
      rw [Prod.norm_def]
      rw [Prod.norm_def, Prod.norm_def] at hfb
      exact max_le (le_trans (le_max_left _ _) hfb)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hfb))
    refine ⟨hGfwd_an, hGfwd_bnd, fun p hp => (hGfwd_an p hp).neg, fun p hp => ?_⟩
    have : G_bwd p = -G_fwd p := rfl
    rw [this, norm_neg]
    exact hGfwd_bnd p hp
  refine ⟨rFlow, N, stepFwd, stepBwd, stepLog, hrFlow_pos, hrFlow_le_δ, hN_pos, ?_⟩
  intro t0 ht0_0 ht0_1
  have ht0_mem : (t0 : ℂ) ∈ Vt0 :=
    ⟨t0, ⟨ht0_0, le_trans (le_add_of_nonneg_right hhStep_pos.le) ht0_1⟩, by simp [hδ_pos]⟩
  have ht1_mem : ((t0 + hStep : ℝ) : ℂ) ∈ Vt0 :=
    ⟨t0 + hStep, ⟨add_nonneg ht0_0 hhStep_pos.le, ht0_1⟩, by simp [hδ_pos]⟩
  have hPairMem (y : P9Pt) (hy : y ∈ Metric.ball (0 : P9Pt) (rFlow / 2))
      (s : ℂ) (hs : ‖s‖ < rFlow / 2) :
      (((0 : ℂ), y, (0 : ℂ)), s) ∈ Metric.ball ((0 : ℂ × P9Pt × ℂ), (0 : ℂ)) rFlow := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Prod.norm_def, Prod.norm_def]
    simp only [norm_zero, max_eq_right (norm_nonneg _), max_eq_left (norm_nonneg _)]
    have hy' : ‖y‖ < rFlow / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    exact max_lt (hy'.trans hrFlow_half_lt) (hs.trans hrFlow_half_lt)
  have hhNorm : ‖(hStep : ℂ)‖ < rFlow / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hhStep_pos.le]; exact hhStep_lt_half
  have hnhNorm : ‖(-(hStep : ℂ))‖ < rFlow / 2 := by simpa using hhNorm
  have hFwdAn : AnalyticOnNhd ℂ (fun p : Q × P9Pt => stepFwd t0 p.1 p.2)
      (W0 ×ˢ Metric.ball (0 : P9Pt) (rFlow / 2)) := by
    intro p hp
    have hArg : AnalyticAt ℂ
        (fun z : Q × P9Pt => ((z.1, (t0 : ℂ)), (((0 : ℂ), z.2, (0 : ℂ)), (hStep : ℂ)))) p :=
      (analyticAt_fst.prod analyticAt_const).prod
        ((analyticAt_const.prod (analyticAt_snd.prod analyticAt_const)).prod analyticAt_const)
    have hΦc := h4b1_an_comp hArg
      (hΦAn _ ⟨⟨hp.1, ht0_mem⟩, hPairMem p.2 hp.2 _ hhNorm⟩)
    exact h4b1_an_comp hΦc (analyticAt_fst.comp analyticAt_snd)
  have hLogAn : AnalyticOnNhd ℂ (fun p : Q × P9Pt => stepLog t0 p.1 p.2)
      (W0 ×ˢ Metric.ball (0 : P9Pt) (rFlow / 2)) := by
    intro p hp
    have hArg : AnalyticAt ℂ
        (fun z : Q × P9Pt => ((z.1, (t0 : ℂ)), (((0 : ℂ), z.2, (0 : ℂ)), (hStep : ℂ)))) p :=
      (analyticAt_fst.prod analyticAt_const).prod
        ((analyticAt_const.prod (analyticAt_snd.prod analyticAt_const)).prod analyticAt_const)
    have hΦc := h4b1_an_comp hArg
      (hΦAn _ ⟨⟨hp.1, ht0_mem⟩, hPairMem p.2 hp.2 _ hhNorm⟩)
    exact h4b1_an_comp hΦc (analyticAt_snd.comp analyticAt_snd)
  have hBwdAn : AnalyticOnNhd ℂ (fun p : Q × P9Pt => stepBwd t0 p.1 p.2)
      (W0 ×ˢ Metric.ball (0 : P9Pt) (rFlow / 2)) := by
    intro p hp
    have hArg : AnalyticAt ℂ
        (fun z : Q × P9Pt =>
          ((z.1, ((t0 + hStep : ℝ) : ℂ)), (((0 : ℂ), z.2, (0 : ℂ)), (-(hStep : ℂ))))) p :=
      (analyticAt_fst.prod analyticAt_const).prod
        ((analyticAt_const.prod (analyticAt_snd.prod analyticAt_const)).prod analyticAt_const)
    have hΦc := h4b1_an_comp hArg
      (hΦAn _ ⟨⟨hp.1, ht1_mem⟩, hPairMem p.2 hp.2 _ hnhNorm⟩)
    exact h4b1_an_comp hΦc (analyticAt_fst.comp analyticAt_snd)
  have hOfRealD : ∀ u : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) u := fun u =>
    (Complex.ofRealCLM.hasFDerivAt (x := u)).hasDerivAt.congr_deriv (by simp)
  let r_st : ℝ := rFlow / 4
  have hr_st_pos : 0 < r_st := by positivity
  have hr_st_lt : r_st < rFlow / 2 := by dsimp only [r_st]; linarith only [hrFlow_pos]
  have hr_st_le_34 : r_st ≤ 3 * δ / 4 := by dsimp only [r_st]; linarith only [hrFlow_le_δ, hδ_pos]
  have hBwdOde : ∀ (q : Q), q ∈ W0 → ∀ (w : P9Pt), w ∈ Metric.ball (0 : P9Pt) (rFlow / 2) →
      let γ : ℝ → ℂ × P9Pt := fun u =>
        let r := Φ ((q, ((t0 + hStep : ℝ) : ℂ)), ((0, w, 0), -(u : ℂ)))
        (r.1, r.2.1)
      ∀ u ∈ Set.Icc (0 : ℝ) hStep,
        HasDerivWithinAt γ (G_bwd ((q, ((t0 + hStep : ℝ) : ℂ)), γ u)) (Set.Icc (0 : ℝ) hStep) u ∧
        ‖γ u‖ ≤ 3 * δ / 4 := by
    intro q hq w hw γ u hu
    have huN : ‖-(u : ℂ)‖ < rFlow / 2 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hu.1]
      exact lt_of_le_of_lt hu.2 hhStep_lt_half
    have hp := (hΦProps (q, ((t0 + hStep : ℝ) : ℂ)) ⟨hq, ht1_mem⟩).2
      (((0 : ℂ), w, (0 : ℂ)), -(u : ℂ)) (hPairMem w hw _ huN)
    refine ⟨?_, ?_⟩
    · have hComp := (hp.2.2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u (hOfRealD u).neg
      have hP1 := (ContinuousLinearMap.fst ℂ ℂ (P9Pt × ℂ)).restrictScalars ℝ
        |>.hasFDerivAt.comp_hasDerivAt u hComp
      have hP2 := ((ContinuousLinearMap.fst ℂ P9Pt ℂ).comp
        (ContinuousLinearMap.snd ℂ ℂ (P9Pt × ℂ))).restrictScalars ℝ
        |>.hasFDerivAt.comp_hasDerivAt u hComp
      exact (h4b1_hasDerivAt_prodMk hP1 hP2).hasDerivWithinAt.congr_deriv (by simp [G_bwd, F_ode, γ])
    · have hStay := hp.1
      rw [Prod.norm_def] at hStay ⊢; rw [Prod.norm_def] at hStay
      exact max_le (le_trans (le_max_left _ _) hStay)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hStay))
  refine ⟨r_st, hr_st_pos, hr_st_lt, hFwdAn, hLogAn, hBwdAn, ?_, ?_, ?_, ?_⟩
  · intro q hq y hy hfw_in
    have hy2 : y ∈ Metric.ball (0 : P9Pt) (rFlow / 2) := Metric.ball_subset_ball hr_st_lt.le hy
    have hyF : y ∈ Metric.ball (0 : P9Pt) rFlow := Metric.ball_subset_ball hrFlow_half_lt.le hy2
    let w : P9Pt := stepFwd t0 q y
    have hwF : w ∈ Metric.ball (0 : P9Pt) rFlow := Metric.ball_subset_ball hrFlow_half_lt.le hfw_in
    let η1 : ℝ → ℂ × P9Pt := fun u =>
      let r := Φ ((q, ((t0 + hStep : ℝ) : ℂ)), ((0, w, 0), -(u : ℂ)))
      (r.1, r.2.1)
    let η2 : ℝ → ℂ × P9Pt := fun u =>
      (-(u : ℂ), (Φ ((q, (t0 : ℂ)), ((0, y, 0), ((hStep - u : ℝ) : ℂ)))).2.1)
    have hη0 : η1 0 = η2 0 := by
      dsimp only [η1, η2, w, stepFwd]
      simp only [Complex.ofReal_zero, neg_zero, sub_zero]
      rw [(hΦProps (q, ((t0 + hStep : ℝ) : ℂ)) ⟨hq, ht1_mem⟩).1 _ (hZeroBall w hwF)]
    have hη2_ode : ∀ u ∈ Set.Icc (0 : ℝ) hStep,
        HasDerivWithinAt η2 (G_bwd ((q, ((t0 + hStep : ℝ) : ℂ)), η2 u)) (Set.Icc (0 : ℝ) hStep) u ∧
        ‖η2 u‖ ≤ 3 * δ / 4 := by
      intro u hu
      have hhuN : ‖((hStep - u : ℝ) : ℂ)‖ < rFlow / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
        exact lt_of_le_of_lt (sub_le_self hStep hu.1) hhStep_lt_half
      have hp := (hΦProps (q, (t0 : ℂ)) ⟨hq, ht0_mem⟩).2
        (((0 : ℂ), y, (0 : ℂ)), ((hStep - u : ℝ) : ℂ)) (hPairMem y hy2 _ hhuN)
      have hfstEq : (Φ ((q, (t0 : ℂ)), ((0, y, 0), ((hStep - u : ℝ) : ℂ)))).1 =
          ((hStep - u : ℝ) : ℂ) :=
        hΦ_fst_eq q hq (t0 : ℂ) ht0_mem y hyF _
          (by rw [Metric.mem_ball, dist_zero_right]; exact hhuN.trans hrFlow_half_lt)
      refine ⟨?_, ?_⟩
      · have hLin : HasDerivAt (fun s : ℝ => ((hStep - s : ℝ) : ℂ)) (-1 : ℂ) u := by
          have hsub : HasDerivAt (fun s : ℝ => hStep - s) (-1 : ℝ) u :=
            ((hasDerivAt_const u hStep).sub (hasDerivAt_id u)).congr_deriv (zero_sub 1)
          exact ((Complex.ofRealCLM.hasFDerivAt (x := hStep - u)).comp_hasDerivAt u hsub).congr_deriv
            (by simp)
        have hComp := (hp.2.2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hLin
        have hP2 := ((ContinuousLinearMap.fst ℂ P9Pt ℂ).comp
          (ContinuousLinearMap.snd ℂ ℂ (P9Pt × ℂ))).restrictScalars ℝ
          |>.hasFDerivAt.comp_hasDerivAt u hComp
        refine (h4b1_hasDerivAt_prodMk (hOfRealD u).neg hP2).hasDerivWithinAt.congr_deriv ?_
        dsimp only [G_bwd, F_ode, η2]
        simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_comp,
          Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.toSpanSingleton_apply, neg_one_smul, Prod.snd_neg, Prod.fst_neg]
        have htEq : (t0 : ℂ) + (Φ ((q, (t0 : ℂ)), ((0, y, 0), ((hStep - u : ℝ) : ℂ)))).1 =
            ((t0 + hStep : ℝ) : ℂ) + -(u : ℂ) := by
          rw [hfstEq]; push_cast; ring
        rw [htEq]
      · have hStay := hp.1
        rw [Prod.norm_def] at hStay ⊢; rw [Prod.norm_def] at hStay
        refine max_le ?_ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hStay))
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hu.1]
        exact hu.2.trans hhStep_le_34
    have hEq := hFlowUniq (Q × ℂ) (ℂ × P9Pt) U' G_bwd δ M_bnd (3 * δ / 4) hStep
      h34_lt hG_an_bnd.2.2.1 hG_an_bnd.2.2.2 (q, ((t0 + hStep : ℝ) : ℂ))
      ⟨hq, ht1_mem⟩ η1 η2 hη0 (hBwdOde q hq w hfw_in) hη2_ode hStep ⟨hhStep_pos.le, le_rfl⟩
    have h2 := congrArg Prod.snd hEq
    dsimp only [η1, η2, w] at h2
    have h0y := (hΦProps (q, (t0 : ℂ)) ⟨hq, ht0_mem⟩).1 _ (hZeroBall y hyF)
    simpa [stepBwd, sub_self, h0y] using h2
  · intro q hq z hz hbw_in
    have hz2 : z ∈ Metric.ball (0 : P9Pt) (rFlow / 2) := Metric.ball_subset_ball hr_st_lt.le hz
    have hzF : z ∈ Metric.ball (0 : P9Pt) rFlow := Metric.ball_subset_ball hrFlow_half_lt.le hz2
    let w : P9Pt := stepBwd t0 q z
    have hwF : w ∈ Metric.ball (0 : P9Pt) rFlow := Metric.ball_subset_ball hrFlow_half_lt.le hbw_in
    let ζ1 : ℝ → ℂ × P9Pt := fun u =>
      let r := Φ ((q, (t0 : ℂ)), ((0, w, 0), (u : ℂ)))
      (r.1, r.2.1)
    let ζ2 : ℝ → ℂ × P9Pt := fun u =>
      ((u : ℂ), (Φ ((q, ((t0 + hStep : ℝ) : ℂ)), ((0, z, 0), -((hStep - u : ℝ) : ℂ)))).2.1)
    have hζ0 : ζ1 0 = ζ2 0 := by
      dsimp only [ζ1, ζ2, w, stepBwd]
      simp only [Complex.ofReal_zero, sub_zero]
      rw [(hΦProps (q, (t0 : ℂ)) ⟨hq, ht0_mem⟩).1 _ (hZeroBall w hwF)]
    have hζ1_ode : ∀ u ∈ Set.Icc (0 : ℝ) hStep,
        HasDerivWithinAt ζ1 (G_fwd ((q, (t0 : ℂ)), ζ1 u)) (Set.Icc (0 : ℝ) hStep) u ∧
        ‖ζ1 u‖ ≤ 3 * δ / 4 := by
      intro u hu
      have huN : ‖(u : ℂ)‖ < rFlow / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hu.1]
        exact lt_of_le_of_lt hu.2 hhStep_lt_half
      have hp := (hΦProps (q, (t0 : ℂ)) ⟨hq, ht0_mem⟩).2
        (((0 : ℂ), w, (0 : ℂ)), (u : ℂ)) (hPairMem w hbw_in _ huN)
      refine ⟨?_, ?_⟩
      · have hComp := (hp.2.2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u (hOfRealD u)
        have hP1 := (ContinuousLinearMap.fst ℂ ℂ (P9Pt × ℂ)).restrictScalars ℝ
          |>.hasFDerivAt.comp_hasDerivAt u hComp
        have hP2 := ((ContinuousLinearMap.fst ℂ P9Pt ℂ).comp
          (ContinuousLinearMap.snd ℂ ℂ (P9Pt × ℂ))).restrictScalars ℝ
          |>.hasFDerivAt.comp_hasDerivAt u hComp
        exact (h4b1_hasDerivAt_prodMk hP1 hP2).hasDerivWithinAt.congr_deriv (by simp [G_fwd, F_ode, ζ1])
      · have hStay := hp.1
        rw [Prod.norm_def] at hStay ⊢; rw [Prod.norm_def] at hStay
        exact max_le (le_trans (le_max_left _ _) hStay)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hStay))
    have hζ2_ode : ∀ u ∈ Set.Icc (0 : ℝ) hStep,
        HasDerivWithinAt ζ2 (G_fwd ((q, (t0 : ℂ)), ζ2 u)) (Set.Icc (0 : ℝ) hStep) u ∧
        ‖ζ2 u‖ ≤ 3 * δ / 4 := by
      intro u hu
      have hhuN : ‖-((hStep - u : ℝ) : ℂ)‖ < rFlow / 2 := by
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
        exact lt_of_le_of_lt (sub_le_self hStep hu.1) hhStep_lt_half
      have hp := (hΦProps (q, ((t0 + hStep : ℝ) : ℂ)) ⟨hq, ht1_mem⟩).2
        (((0 : ℂ), z, (0 : ℂ)), -((hStep - u : ℝ) : ℂ)) (hPairMem z hz2 _ hhuN)
      have hfstEq : (Φ ((q, ((t0 + hStep : ℝ) : ℂ)), ((0, z, 0), -((hStep - u : ℝ) : ℂ)))).1 =
          -((hStep - u : ℝ) : ℂ) :=
        hΦ_fst_eq q hq ((t0 + hStep : ℝ) : ℂ) ht1_mem z hzF _
          (by rw [Metric.mem_ball, dist_zero_right]; exact hhuN.trans hrFlow_half_lt)
      refine ⟨?_, ?_⟩
      · have hLin : HasDerivAt (fun s : ℝ => -((hStep - s : ℝ) : ℂ)) (1 : ℂ) u := by
          have hsub : HasDerivAt (fun s : ℝ => hStep - s) (-1 : ℝ) u :=
            ((hasDerivAt_const u hStep).sub (hasDerivAt_id u)).congr_deriv (zero_sub 1)
          exact (((Complex.ofRealCLM.hasFDerivAt (x := hStep - u)).comp_hasDerivAt u hsub).neg).congr_deriv
            (by simp)
        have hComp := (hp.2.2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hLin
        have hP2 := ((ContinuousLinearMap.fst ℂ P9Pt ℂ).comp
          (ContinuousLinearMap.snd ℂ ℂ (P9Pt × ℂ))).restrictScalars ℝ
          |>.hasFDerivAt.comp_hasDerivAt u hComp
        refine (h4b1_hasDerivAt_prodMk (hOfRealD u) hP2).hasDerivWithinAt.congr_deriv ?_
        dsimp only [G_fwd, F_ode, ζ2]
        simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_comp,
          Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.toSpanSingleton_apply, one_smul]
        have htEq : ((t0 + hStep : ℝ) : ℂ) +
            (Φ ((q, ((t0 + hStep : ℝ) : ℂ)), ((0, z, 0), -((hStep - u : ℝ) : ℂ)))).1 =
            (t0 : ℂ) + (u : ℂ) := by
          rw [hfstEq]; push_cast; ring
        rw [htEq]
      · have hStay := hp.1
        rw [Prod.norm_def] at hStay ⊢; rw [Prod.norm_def] at hStay
        refine max_le ?_ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hStay))
        rw [Complex.norm_real, Real.norm_of_nonneg hu.1]
        exact hu.2.trans hhStep_le_34
    have hEq := hFlowUniq (Q × ℂ) (ℂ × P9Pt) U' G_fwd δ M_bnd (3 * δ / 4) hStep
      h34_lt hG_an_bnd.1 hG_an_bnd.2.1 (q, (t0 : ℂ))
      ⟨hq, ht0_mem⟩ ζ1 ζ2 hζ0 hζ1_ode hζ2_ode hStep ⟨hhStep_pos.le, le_rfl⟩
    have h2 := congrArg Prod.snd hEq
    dsimp only [ζ1, ζ2, w] at h2
    have h0z := (hΦProps (q, ((t0 + hStep : ℝ) : ℂ)) ⟨hq, ht1_mem⟩).1 _ (hZeroBall z hzF)
    rw [sub_self, Complex.ofReal_zero, neg_zero, h0z] at h2
    exact h2
  · intro q hq y hy hαeq
    have hy2 : y ∈ Metric.ball (0 : P9Pt) (rFlow / 2) := Metric.ball_subset_ball hr_st_lt.le hy
    have hyF : y ∈ Metric.ball (0 : P9Pt) rFlow := Metric.ball_subset_ball hrFlow_half_lt.le hy2
    have hyD : y ∈ Metric.ball (0 : P9Pt) δ := Metric.ball_subset_ball hrFlow_le_δ hyF
    have hXH0 : ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) hStep →
        moserX (q, (t0 : ℂ) + (u : ℂ), y) = 0 ∧ moserH (q, (t0 : ℂ) + (u : ℂ), y) = 0 := fun u hu => by
      have hts : ∃ s ∈ Set.Icc (0 : ℝ) 1, ‖((t0 : ℂ) + (u : ℂ)) - (s : ℂ)‖ < 2 * δ :=
        ⟨t0, ⟨ht0_0, le_trans (le_add_of_nonneg_right hhStep_pos.le) ht0_1⟩, by
          rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hu.1]
          exact lt_of_le_of_lt hu.2 hhStep_lt_2δ⟩
      exact (hBox q _ y hq hts hyD).2.2.2.2.2.2 hαeq
    have hXH0_bwd : ∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) hStep →
        moserX (q, ((t0 + hStep : ℝ) : ℂ) + -(u : ℂ), y) = 0 := fun u hu => by
      have hts : ∃ s ∈ Set.Icc (0 : ℝ) 1, ‖(((t0 + hStep : ℝ) : ℂ) + -(u : ℂ)) - (s : ℂ)‖ < 2 * δ :=
        ⟨t0 + hStep, ⟨add_nonneg ht0_0 hhStep_pos.le, ht0_1⟩, by
          rw [add_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg hu.1]
          exact lt_of_le_of_lt hu.2 hhStep_lt_2δ⟩
      exact ((hBox q _ y hq hts hyD).2.2.2.2.2.2 hαeq).1
    let γ1 : ℝ → ℂ × P9Pt × ℂ := fun u => Φ ((q, (t0 : ℂ)), ((0, y, 0), (u : ℂ)))
    let γ2 : ℝ → ℂ × P9Pt × ℂ := fun u => ((u : ℂ), y, 0)
    have hγ0 : γ1 0 = γ2 0 := by
      dsimp only [γ1, γ2]
      simpa using (hΦProps (q, (t0 : ℂ)) ⟨hq, ht0_mem⟩).1 _ (hZeroBall y hyF)
    have hγ1_ode : ∀ u ∈ Set.Icc (0 : ℝ) hStep,
        HasDerivWithinAt γ1 (F_ode ((q, (t0 : ℂ)), γ1 u)) (Set.Icc (0 : ℝ) hStep) u ∧
        ‖γ1 u‖ ≤ 3 * δ / 4 := by
      intro u hu
      have huN : ‖(u : ℂ)‖ < rFlow / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hu.1]
        exact lt_of_le_of_lt hu.2 hhStep_lt_half
      have hp := (hΦProps (q, (t0 : ℂ)) ⟨hq, ht0_mem⟩).2
        (((0 : ℂ), y, (0 : ℂ)), (u : ℂ)) (hPairMem y hy2 _ huN)
      have hComp := (hp.2.2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u (hOfRealD u)
      exact ⟨hComp.hasDerivWithinAt.congr_deriv (by simp [γ1]), hp.1⟩
    have hγ2_ode : ∀ u ∈ Set.Icc (0 : ℝ) hStep,
        HasDerivWithinAt γ2 (F_ode ((q, (t0 : ℂ)), γ2 u)) (Set.Icc (0 : ℝ) hStep) u ∧
        ‖γ2 u‖ ≤ 3 * δ / 4 := by
      intro u hu
      refine ⟨?_, ?_⟩
      · have hd := (h4b1_hasDerivAt_prodMk (hOfRealD u)
          (h4b1_hasDerivAt_prodMk (hasDerivAt_const u y) (hasDerivAt_const u (0 : ℂ)))).hasDerivWithinAt
            (s := Set.Icc (0 : ℝ) hStep)
        exact hd.congr_deriv (by
          have h0 := hXH0 u hu
          simp [F_ode, γ2, h0.1, h0.2])
      · rw [Prod.norm_def, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Complex.norm_real,
          Real.norm_of_nonneg hu.1]
        have hyN : ‖y‖ < r_st := by simpa [Metric.mem_ball, dist_zero_right] using hy
        exact max_le (hu.2.trans hhStep_le_34) (hyN.le.trans hr_st_le_34)
    have hFwdEq := hFlowUniq (Q × ℂ) (ℂ × P9Pt × ℂ) U' F_ode δ M_bnd (3 * δ / 4) hStep
      h34_lt hF_an hF_bnd (q, (t0 : ℂ)) ⟨hq, ht0_mem⟩ γ1 γ2 hγ0 hγ1_ode hγ2_ode
      hStep ⟨hhStep_pos.le, le_rfl⟩
    let β1 : ℝ → ℂ × P9Pt := fun u =>
      let r := Φ ((q, ((t0 + hStep : ℝ) : ℂ)), ((0, y, 0), -(u : ℂ)))
      (r.1, r.2.1)
    let β2 : ℝ → ℂ × P9Pt := fun u => (-(u : ℂ), y)
    have hβ0 : β1 0 = β2 0 := by
      dsimp only [β1, β2]
      have h0 := (hΦProps (q, ((t0 + hStep : ℝ) : ℂ)) ⟨hq, ht1_mem⟩).1 _ (hZeroBall y hyF)
      simp only [Complex.ofReal_zero, neg_zero]
      rw [h0]
    have hβ2_ode : ∀ u ∈ Set.Icc (0 : ℝ) hStep,
        HasDerivWithinAt β2 (G_bwd ((q, ((t0 + hStep : ℝ) : ℂ)), β2 u)) (Set.Icc (0 : ℝ) hStep) u ∧
        ‖β2 u‖ ≤ 3 * δ / 4 := by
      intro u hu
      refine ⟨?_, ?_⟩
      · exact (h4b1_hasDerivAt_prodMk (hOfRealD u).neg (hasDerivAt_const u y)).hasDerivWithinAt.congr_deriv (by
          have h0 := hXH0_bwd u hu
          push_cast at h0
          simp [G_bwd, β2, h0])
      · rw [Prod.norm_def, norm_neg, Complex.norm_real, Real.norm_of_nonneg hu.1]
        have hyN : ‖y‖ < r_st := by simpa [Metric.mem_ball, dist_zero_right] using hy
        exact max_le (hu.2.trans hhStep_le_34) (hyN.le.trans hr_st_le_34)
    have hBwdEq := hFlowUniq (Q × ℂ) (ℂ × P9Pt) U' G_bwd δ M_bnd (3 * δ / 4) hStep
      h34_lt hG_an_bnd.2.2.1 hG_an_bnd.2.2.2 (q, ((t0 + hStep : ℝ) : ℂ))
      ⟨hq, ht1_mem⟩ β1 β2 hβ0 (hBwdOde q hq y hy2) hβ2_ode hStep ⟨hhStep_pos.le, le_rfl⟩
    exact ⟨congrArg (fun r => r.2.1) hFwdEq, congrArg (fun r => r.2.2) hFwdEq, congrArg Prod.snd hBwdEq⟩
  · intro q hq y hy v
    have hy2 : y ∈ Metric.ball (0 : P9Pt) (rFlow / 2) := Metric.ball_subset_ball hr_st_lt.le hy
    exact h4b1_moser_step_pullback U q0 R0 δ rFlow hStep t0 α1 moserX moserH Φ
      hδ_pos hδ_lt hδ_sub hrFlow_pos hrFlow_le_δ hhStep_pos hhStep_lt ht0_0 ht0_1 hα1An
      (fun q' t' y' hq' ht' hy' =>
        let hb := hBox q' t' y' hq' ht' hy'
        ⟨hb.1, hb.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩)
      hΦAn
      (fun q' hq' y' hy' => (hΦProps (q', (t0 : ℂ)) ⟨hq', ht0_mem⟩).1 _ (hZeroBall y' hy'))
      (fun q' hq' y' hy' s hs => by
        have hsN : ‖s‖ < rFlow / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hs
        have hP := (hΦProps (q', (t0 : ℂ)) ⟨hq', ht0_mem⟩).2 (((0 : ℂ), y', (0 : ℂ)), s)
          (hPairMem y' hy' s hsN)
        have hfst := hΦ_fst_eq q' hq' (t0 : ℂ) ht0_mem y'
          (Metric.ball_subset_ball hrFlow_half_lt.le hy') s
          (Metric.ball_subset_ball hrFlow_half_lt.le hs)
        exact ⟨hP.1, hfst, hP.2.2.congr_deriv (by simp [F_ode, hfst])⟩)
      q hq y hy2 v

/-- Parametric contact Moser homotopy: given a jointly analytic family `α1(q, y)` matching
`p81ContactForm` to first order at `y = 0` for all `q ∈ U`, builds a jointly analytic
family of local biholomorphisms `ψ(q, ·)` with inverse `ψInv(q, ·)` and nowhere-zero `lam(q, ·)`
obeying `(ψ q)^* α1(q, ·) = lam q • p81ContactForm`, AND fixing pointwise every `w` where
`α1(q, w) = p81ContactFormCLM w`. -/
private lemma h4b1_param_contact_moser
    (hCpxFlow : T_6_1_uniform_complex_flow_v1)
    (hFlowUniq : T_4_1_flow_uniqueness)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    (U : Set Q) (q0 : Q) (R0 : ℝ)
    (α1 : Q × P9Pt → (P9Pt →L[ℂ] ℂ))
    (hOU : IsOpen U) (hq0 : q0 ∈ U) (hR0 : 0 < R0)
    (hα1An : AnalyticOnNhd ℂ α1 (U ×ˢ Metric.ball (0 : P9Pt) R0))
    (hα1_0 : ∀ q ∈ U, α1 (q, 0) = p81ContactFormCLM 0)
    (hα1_d0 : ∀ q ∈ U, ∀ v w : P9Pt,
      formDeriv (fun y => α1 (q, y)) 0 v w = p81Omega0 v w) :
    ∃ (W : Set Q) (r_src r_tgt : ℝ) (ψ ψInv : Q → P9Pt → P9Pt) (lam : Q → P9Pt → ℂ),
      IsOpen W ∧ q0 ∈ W ∧ W ⊆ U ∧
      0 < r_src ∧ 0 < r_tgt ∧ r_src < R0 ∧ r_tgt < R0 ∧
      AnalyticOnNhd ℂ (fun p : Q × P9Pt => ψ p.1 p.2) (W ×ˢ Metric.ball (0 : P9Pt) r_tgt) ∧
      AnalyticOnNhd ℂ (fun p : Q × P9Pt => ψInv p.1 p.2) (W ×ˢ Metric.ball (0 : P9Pt) r_src) ∧
      AnalyticOnNhd ℂ (fun p : Q × P9Pt => lam p.1 p.2) (W ×ˢ Metric.ball (0 : P9Pt) r_tgt) ∧
      (∀ q ∈ W, ψ q 0 = 0 ∧ ψInv q 0 = 0) ∧
      (∀ q ∈ W, ∀ w ∈ Metric.ball (0 : P9Pt) r_tgt, ψ q w ∈ Metric.ball (0 : P9Pt) R0) ∧
      (∀ q ∈ W, ∀ y ∈ Metric.ball (0 : P9Pt) r_src, ψInv q y ∈ Metric.ball (0 : P9Pt) r_tgt) ∧
      (∀ q ∈ W, ∀ y ∈ Metric.ball (0 : P9Pt) r_src, ψ q (ψInv q y) = y) ∧
      (∀ q ∈ W, ∀ w ∈ Metric.ball (0 : P9Pt) r_tgt,
        ψ q w ∈ Metric.ball (0 : P9Pt) r_src → ψInv q (ψ q w) = w) ∧
      (∀ q ∈ W, ∀ w ∈ Metric.ball (0 : P9Pt) r_tgt,
        lam q w ≠ 0 ∧
        ∀ v : P9Pt, α1 (q, ψ q w) (fderiv ℂ (ψ q) w v) = lam q w * p81ContactForm w v) ∧
      (∀ q ∈ W, ∀ w ∈ Metric.ball (0 : P9Pt) r_tgt,
        α1 (q, w) = p81ContactFormCLM w → ψ q w = w ∧ lam q w = 1) := by
  let αt := h4b1MoserAlphaT α1
  obtain ⟨δ, B, moserX, moserH, hδ_pos, hδ_lt, hB_nn, hδ_sub, hBox⟩ :=
    h4b1_moser_vf_and_box U q0 R0 α1 hOU hq0 hR0 hα1An hα1_0 hα1_d0
  obtain ⟨rFlow, N, stepFwd, stepBwd, stepLog, hrFlow_pos, hrFlow_le, hN_pos, hStep_props⟩ :=
    h4b1_moser_steps hCpxFlow hFlowUniq U q0 R0 δ B α1 moserX moserH
      hδ_pos hδ_lt hB_nn hδ_sub hα1An hBox
  let W0 : Set Q := Metric.ball q0 δ
  have hOW0 : IsOpen W0 := Metric.isOpen_ball
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let hStep : ℝ := 1 / (N : ℝ)
  have hhStep_pos : 0 < hStep := by positivity
  -- Inductive composition of k ≤ N steps from t = 0 to t = k * hStep
  have hInd : ∀ k : ℕ, k ≤ N →
      ∃ (Wk : Set Q) (rs rt : ℝ) (ψk ψInvk : Q → P9Pt → P9Pt) (lamk : Q → P9Pt → ℂ),
        IsOpen Wk ∧ q0 ∈ Wk ∧ Wk ⊆ W0 ∧
        0 < rs ∧ 0 < rt ∧ rs < rFlow / 2 ∧ rt < rFlow / 2 ∧
        AnalyticOnNhd ℂ (fun p : Q × P9Pt => ψk p.1 p.2) (Wk ×ˢ Metric.ball (0 : P9Pt) rt) ∧
        AnalyticOnNhd ℂ (fun p : Q × P9Pt => ψInvk p.1 p.2) (Wk ×ˢ Metric.ball (0 : P9Pt) rs) ∧
        AnalyticOnNhd ℂ (fun p : Q × P9Pt => lamk p.1 p.2) (Wk ×ˢ Metric.ball (0 : P9Pt) rt) ∧
        (∀ q ∈ Wk, ψk q 0 = 0 ∧ ψInvk q 0 = 0) ∧
        (∀ q ∈ Wk, ∀ w ∈ Metric.ball (0 : P9Pt) rt, ψk q w ∈ Metric.ball (0 : P9Pt) (rFlow / 2)) ∧
        (∀ q ∈ Wk, ∀ y ∈ Metric.ball (0 : P9Pt) rs, ψInvk q y ∈ Metric.ball (0 : P9Pt) rt) ∧
        (∀ q ∈ Wk, ∀ y ∈ Metric.ball (0 : P9Pt) rs, ψk q (ψInvk q y) = y) ∧
        (∀ q ∈ Wk, ∀ w ∈ Metric.ball (0 : P9Pt) rt,
          ψk q w ∈ Metric.ball (0 : P9Pt) rs → ψInvk q (ψk q w) = w) ∧
        (∀ q ∈ Wk, ∀ w ∈ Metric.ball (0 : P9Pt) rt,
          lamk q w ≠ 0 ∧
          ∀ v : P9Pt, αt (q, (((k : ℝ) * hStep : ℝ) : ℂ), ψk q w) (fderiv ℂ (ψk q) w v) =
            lamk q w * p81ContactForm w v) ∧
        (∀ q ∈ Wk, ∀ w ∈ Metric.ball (0 : P9Pt) rt,
          α1 (q, w) = p81ContactFormCLM w → ψk q w = w ∧ lamk q w = 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨W0, rFlow / 4, rFlow / 4, fun _ y => y, fun _ y => y, fun _ _ => 1,
        hOW0, Metric.mem_ball_self hδ_pos, Subset.rfl,
        by positivity, by positivity, by linarith only [hrFlow_pos], by linarith only [hrFlow_pos],
        fun _ _ => analyticAt_snd, fun _ _ => analyticAt_snd, fun _ _ => analyticAt_const,
        fun _ _ => ⟨rfl, rfl⟩,
        fun _ _ _ hw => Metric.ball_subset_ball (by linarith only [hrFlow_pos]) hw,
        fun _ _ _ hy => hy, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
        fun _ _ w _ => ⟨one_ne_zero, fun v => by simp [αt, h4b1MoserAlphaT]⟩,
        fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
    | succ k ih =>
      intro hkN
      obtain ⟨Wk, rs, rt, ψk, ψInvk, lamk, hOWk, hq0k, hWkW0, hrs, hrt, hrs_lt, hrt_lt,
        hψkAn, hψInvkAn, hlamkAn, hψk0, hψkMap, hψInvkMap, hInv1, hInv2, hPull, hFix⟩ :=
        ih (Nat.le_of_succ_le hkN)
      let tk : ℝ := (k : ℝ) * hStep
      have htk0 : 0 ≤ tk := mul_nonneg (Nat.cast_nonneg k) hhStep_pos.le
      have htk1 : tk + hStep ≤ 1 := by
        have hle : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN
        have heq : tk + hStep = ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
          dsimp only [tk, hStep]; push_cast; ring
        rw [heq, div_le_one hN_real_pos]
        exact hle
      obtain ⟨r_st, hr_st_pos, hr_st_lt, hFwdAn, hLogAn, hBwdAn,
        hStBwdFwd, hStFwdBwd, hStFix, hStPull⟩ := hStep_props tk htk0 htk1
      have h0Fix : ∀ q ∈ W0, stepFwd tk q 0 = 0 ∧ stepLog tk q 0 = 0 ∧ stepBwd tk q 0 = 0 :=
        fun q hq => hStFix q hq 0 (Metric.mem_ball_self hr_st_pos) (hα1_0 q (hδ_sub hq))
      have hψk_cont : ContinuousAt (fun p : Q × P9Pt => ψk p.1 p.2) (q0, 0) :=
        (hψkAn (q0, 0) ⟨hq0k, Metric.mem_ball_self hrt⟩).continuousAt
      have hFwd_cont : ContinuousAt (fun p : Q × P9Pt => stepFwd tk p.1 p.2) (q0, 0) :=
        (hFwdAn (q0, 0) ⟨hWkW0 hq0k, Metric.mem_ball_self (by positivity)⟩).continuousAt
      have hBwd_cont : ContinuousAt (fun p : Q × P9Pt => stepBwd tk p.1 p.2) (q0, 0) :=
        (hBwdAn (q0, 0) ⟨hWkW0 hq0k, Metric.mem_ball_self (by positivity)⟩).continuousAt
      have hψInvk_cont : ContinuousAt (fun p : Q × P9Pt => ψInvk p.1 p.2) (q0, 0) :=
        (hψInvkAn (q0, 0) ⟨hq0k, Metric.mem_ball_self hrs⟩).continuousAt
      have hOpenA : {p : Q × P9Pt | p.1 ∈ Wk ∧ p.2 ∈ Metric.ball (0 : P9Pt) rt ∧
          ψk p.1 p.2 ∈ Metric.ball (0 : P9Pt) r_st ∧
          stepFwd tk p.1 (ψk p.1 p.2) ∈ Metric.ball (0 : P9Pt) (rFlow / 2)} ∈ 𝓝 (q0, (0 : P9Pt)) := by
        have h1 : {p : Q × P9Pt | p.1 ∈ Wk} ∈ 𝓝 (q0, (0 : P9Pt)) :=
          continuous_fst.continuousAt.preimage_mem_nhds (hOWk.mem_nhds hq0k)
        have h2 : {p : Q × P9Pt | p.2 ∈ Metric.ball (0 : P9Pt) rt} ∈ 𝓝 (q0, (0 : P9Pt)) :=
          continuous_snd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrt))
        have h3 : {p : Q × P9Pt | ψk p.1 p.2 ∈ Metric.ball (0 : P9Pt) r_st} ∈ 𝓝 (q0, (0 : P9Pt)) :=
          hψk_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
            (by rw [(hψk0 q0 hq0k).1]; exact Metric.mem_ball_self hr_st_pos))
        have hComp_cont : ContinuousAt (fun p : Q × P9Pt => stepFwd tk p.1 (ψk p.1 p.2)) (q0, 0) := by
          have hpair : ContinuousAt (fun p : Q × P9Pt => (p.1, ψk p.1 p.2)) (q0, 0) :=
            continuous_fst.continuousAt.prodMk hψk_cont
          have h0 : (q0, ψk q0 0) = (q0, 0) := by rw [(hψk0 q0 hq0k).1]
          exact h4b1_cont_comp hpair (by rw [h0]; exact hFwd_cont)
        have h4 : {p : Q × P9Pt | stepFwd tk p.1 (ψk p.1 p.2) ∈ Metric.ball (0 : P9Pt) (rFlow / 2)} ∈
            𝓝 (q0, (0 : P9Pt)) :=
          hComp_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
            (by rw [(hψk0 q0 hq0k).1, (h0Fix q0 (hWkW0 hq0k)).1]
                exact Metric.mem_ball_self (by positivity)))
        exact Filter.inter_mem h1 (Filter.inter_mem h2 (Filter.inter_mem h3 h4))
      obtain ⟨rA, hrA_pos, hrA_sub⟩ := Metric.mem_nhds_iff.mp hOpenA
      let rt' : ℝ := min rA (min rt (rFlow / 4))
      have hrt'_pos : 0 < rt' := lt_min hrA_pos (lt_min hrt (by positivity))
      have hOpenB : {p : Q × P9Pt | p.1 ∈ Metric.ball q0 rA ∧ p.1 ∈ Wk ∧
          p.2 ∈ Metric.ball (0 : P9Pt) r_st ∧
          stepBwd tk p.1 p.2 ∈ Metric.ball (0 : P9Pt) rs ∧
          stepBwd tk p.1 p.2 ∈ Metric.ball (0 : P9Pt) (rFlow / 2) ∧
          ψInvk p.1 (stepBwd tk p.1 p.2) ∈ Metric.ball (0 : P9Pt) rt'} ∈ 𝓝 (q0, (0 : P9Pt)) := by
        have h1 : {p : Q × P9Pt | p.1 ∈ Metric.ball q0 rA} ∈ 𝓝 (q0, (0 : P9Pt)) :=
          continuous_fst.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrA_pos))
        have h2 : {p : Q × P9Pt | p.1 ∈ Wk} ∈ 𝓝 (q0, (0 : P9Pt)) :=
          continuous_fst.continuousAt.preimage_mem_nhds (hOWk.mem_nhds hq0k)
        have h3 : {p : Q × P9Pt | p.2 ∈ Metric.ball (0 : P9Pt) r_st} ∈ 𝓝 (q0, (0 : P9Pt)) :=
          continuous_snd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_st_pos))
        have h4 : {p : Q × P9Pt | stepBwd tk p.1 p.2 ∈ Metric.ball (0 : P9Pt) rs} ∈ 𝓝 (q0, (0 : P9Pt)) :=
          hBwd_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
            (by rw [(h0Fix q0 (hWkW0 hq0k)).2.2]; exact Metric.mem_ball_self hrs))
        have h5 : {p : Q × P9Pt | stepBwd tk p.1 p.2 ∈ Metric.ball (0 : P9Pt) (rFlow / 2)} ∈ 𝓝 (q0, (0 : P9Pt)) :=
          hBwd_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
            (by rw [(h0Fix q0 (hWkW0 hq0k)).2.2]; exact Metric.mem_ball_self (by positivity)))
        have hCompB_cont : ContinuousAt (fun p : Q × P9Pt => ψInvk p.1 (stepBwd tk p.1 p.2)) (q0, 0) := by
          have hpair : ContinuousAt (fun p : Q × P9Pt => (p.1, stepBwd tk p.1 p.2)) (q0, 0) :=
            continuous_fst.continuousAt.prodMk hBwd_cont
          have h0 : (q0, stepBwd tk q0 0) = (q0, 0) := by rw [(h0Fix q0 (hWkW0 hq0k)).2.2]
          exact h4b1_cont_comp hpair (by rw [h0]; exact hψInvk_cont)
        have h6 : {p : Q × P9Pt | ψInvk p.1 (stepBwd tk p.1 p.2) ∈ Metric.ball (0 : P9Pt) rt'} ∈ 𝓝 (q0, (0 : P9Pt)) :=
          hCompB_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
            (by rw [(h0Fix q0 (hWkW0 hq0k)).2.2, (hψk0 q0 hq0k).2]; exact Metric.mem_ball_self hrt'_pos))
        exact Filter.inter_mem h1 (Filter.inter_mem h2 (Filter.inter_mem h3
          (Filter.inter_mem h4 (Filter.inter_mem h5 h6))))
      obtain ⟨rB, hrB_pos, hrB_sub⟩ := Metric.mem_nhds_iff.mp hOpenB
      let Wk1 : Set Q := Metric.ball q0 rB ∩ Wk
      let rs' : ℝ := min rB (min r_st (rFlow / 4))
      have hrs'_pos : 0 < rs' := lt_min hrB_pos (lt_min hr_st_pos (by positivity))
      have hMemA : ∀ q ∈ Wk1, ∀ w ∈ Metric.ball (0 : P9Pt) rt',
          (q, w) ∈ Metric.ball (q0, (0 : P9Pt)) rA := by
        intro q hq w hw
        have hqB : (q, (0 : P9Pt)) ∈ Metric.ball (q0, (0 : P9Pt)) rB := by
          rw [Metric.mem_ball, Prod.dist_eq, dist_self]
          exact max_lt hq.1 hrB_pos
        have hqA : q ∈ Metric.ball q0 rA := (hrB_sub hqB).1
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt hqA (Metric.ball_subset_ball (min_le_left _ _) hw)
      have hMemB : ∀ q ∈ Wk1, ∀ y ∈ Metric.ball (0 : P9Pt) rs',
          (q, y) ∈ Metric.ball (q0, (0 : P9Pt)) rB := by
        intro q hq y hy
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt hq.1 (Metric.ball_subset_ball (min_le_left _ _) hy)
      let ψk1 : Q → P9Pt → P9Pt := fun q w => stepFwd tk q (ψk q w)
      let ψInvk1 : Q → P9Pt → P9Pt := fun q y => ψInvk q (stepBwd tk q y)
      let lamk1 : Q → P9Pt → ℂ := fun q w => Complex.exp (stepLog tk q (ψk q w)) * lamk q w
      refine ⟨Wk1, rs', rt', ψk1, ψInvk1, lamk1,
        Metric.isOpen_ball.inter hOWk, ⟨Metric.mem_ball_self hrB_pos, hq0k⟩,
        fun _ hq => hWkW0 hq.2, hrs'_pos, hrt'_pos,
        (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith only [hrFlow_pos])),
        (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith only [hrFlow_pos])),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        have hA := hrA_sub (hMemA p.1 hp.1 p.2 hp.2)
        have h1 : AnalyticAt ℂ (fun z : Q × P9Pt => (z.1, ψk z.1 z.2)) p :=
          analyticAt_fst.prod (hψkAn p ⟨hp.1.2, hA.2.1⟩)
        exact h4b1_an_comp h1
          (hFwdAn (p.1, ψk p.1 p.2)
            ⟨hWkW0 hp.1.2, Metric.ball_subset_ball hr_st_lt.le hA.2.2.1⟩)
      · intro p hp
        have hB := hrB_sub (hMemB p.1 hp.1 p.2 hp.2)
        have h1 : AnalyticAt ℂ (fun z : Q × P9Pt => (z.1, stepBwd tk z.1 z.2)) p :=
          analyticAt_fst.prod (hBwdAn p ⟨hWkW0 hp.1.2, Metric.ball_subset_ball hr_st_lt.le hB.2.2.1⟩)
        exact h4b1_an_comp h1 (hψInvkAn (p.1, stepBwd tk p.1 p.2) ⟨hp.1.2, hB.2.2.2.1⟩)
      · intro p hp
        have hA := hrA_sub (hMemA p.1 hp.1 p.2 hp.2)
        have h1 : AnalyticAt ℂ (fun z : Q × P9Pt => (z.1, ψk z.1 z.2)) p :=
          analyticAt_fst.prod (hψkAn p ⟨hp.1.2, hA.2.1⟩)
        have hLog := h4b1_an_comp h1
          (hLogAn (p.1, ψk p.1 p.2)
            ⟨hWkW0 hp.1.2, Metric.ball_subset_ball hr_st_lt.le hA.2.2.1⟩)
        exact hLog.cexp.mul (hlamkAn p ⟨hp.1.2, hA.2.1⟩)
      · intro q hq
        exact ⟨by dsimp [ψk1]; rw [(hψk0 q hq.2).1, (h0Fix q (hWkW0 hq.2)).1],
          by dsimp [ψInvk1]; rw [(h0Fix q (hWkW0 hq.2)).2.2, (hψk0 q hq.2).2]⟩
      · intro q hq w hw
        exact (hrA_sub (hMemA q hq w hw)).2.2.2
      · intro q hq y hy
        exact (hrB_sub (hMemB q hq y hy)).2.2.2.2.2
      · intro q hq y hy
        have hB := hrB_sub (hMemB q hq y hy)
        dsimp only [ψk1, ψInvk1]
        rw [hInv1 q hq.2 (stepBwd tk q y) hB.2.2.2.1]
        exact hStFwdBwd q (hWkW0 hq.2) y hB.2.2.1 hB.2.2.2.2.1
      · intro q hq w hw hfw
        have hA := hrA_sub (hMemA q hq w hw)
        have hB := hrB_sub (hMemB q hq (ψk1 q w) hfw)
        dsimp only [ψInvk1, ψk1]
        have h1 : stepBwd tk q (stepFwd tk q (ψk q w)) = ψk q w :=
          hStBwdFwd q (hWkW0 hq.2) (ψk q w) hA.2.2.1 hA.2.2.2
        rw [h1]
        have hInRs : ψk q w ∈ Metric.ball (0 : P9Pt) rs := by
          rw [← h1]; exact hB.2.2.2.1
        exact hInv2 q hq.2 w hA.2.1 hInRs
      · intro q hq w hw
        have hA := hrA_sub (hMemA q hq w hw)
        have hP := hPull q hq.2 w hA.2.1
        refine ⟨mul_ne_zero (Complex.exp_ne_zero _) hP.1, fun v => ?_⟩
        have hψk_diff : DifferentiableAt ℂ (ψk q) w :=
          (hψkAn (q, w) ⟨hq.2, hA.2.1⟩).differentiableAt.comp w
            ((differentiableAt_const q).prodMk differentiableAt_id)
        have hFwd_diff : DifferentiableAt ℂ (stepFwd tk q) (ψk q w) :=
          (hFwdAn (q, ψk q w)
            ⟨hWkW0 hq.2, Metric.ball_subset_ball hr_st_lt.le hA.2.2.1⟩).differentiableAt.comp
            (ψk q w) ((differentiableAt_const q).prodMk differentiableAt_id)
        have hChain : fderiv ℂ (ψk1 q) w =
            (fderiv ℂ (stepFwd tk q) (ψk q w)).comp (fderiv ℂ (ψk q) w) :=
          (hFwd_diff.hasFDerivAt.comp w hψk_diff.hasFDerivAt).fderiv
        have htEq : (((↑(k + 1) : ℝ) * hStep : ℝ) : ℂ) = ((tk + hStep : ℝ) : ℂ) := by
          dsimp only [tk]; push_cast; ring
        rw [htEq, hChain]
        dsimp only [ψk1, lamk1, ContinuousLinearMap.comp_apply]
        rw [hStPull q (hWkW0 hq.2) (ψk q w) hA.2.2.1 (fderiv ℂ (ψk q) w v), hP.2 v]
        ring
      · intro q hq w hw hαeq
        have hA := hrA_sub (hMemA q hq w hw)
        have hFk := hFix q hq.2 w hA.2.1 hαeq
        have hFst := hStFix q (hWkW0 hq.2) w (by rw [← hFk.1]; exact hA.2.2.1) hαeq
        refine ⟨by dsimp [ψk1]; rw [hFk.1, hFst.1], ?_⟩
        dsimp only [lamk1]
        rw [hFk.1, hFk.2, hFst.2.1, Complex.exp_zero, one_mul]
  obtain ⟨WN, rs, rt, ψN, ψInvN, lamN, hOWN, hq0N, hWNW0, hrs, hrt, hrs_lt, hrt_lt,
    hψNAn, hψInvNAn, hlamNAn, hψN0, hψNMap, hψInvNMap, hInv1, hInv2, hPull, hFix⟩ :=
    hInd N le_rfl
  have hNh : (((N : ℝ) * hStep : ℝ) : ℂ) = 1 := by
    dsimp only [hStep]
    rw [mul_one_div_cancel hN_real_pos.ne', Complex.ofReal_one]
  refine ⟨WN, rs, rt, ψN, ψInvN, lamN, hOWN, hq0N, fun _ hq => hδ_sub (hWNW0 hq),
    hrs, hrt, by linarith only [hrs_lt, hrFlow_pos, hrFlow_le, hδ_lt],
    by linarith only [hrt_lt, hrFlow_pos, hrFlow_le, hδ_lt],
    hψNAn, hψInvNAn, hlamNAn, hψN0,
    fun q hq w hw => Metric.ball_subset_ball (by linarith only [hrFlow_pos, hrFlow_le, hδ_lt]) (hψNMap q hq w hw),
    hψInvNMap, hInv1, hInv2, ?_, hFix⟩
  intro q hq w hw
  have hP := hPull q hq w hw
  refine ⟨hP.1, fun v => ?_⟩
  have hv := hP.2 v
  rw [hNh] at hv
  simpa [αt, h4b1MoserAlphaT] using hv

/-! ### Section 1C: Part (1) — Local Holomorphic Contact Darboux Theorem -/

private lemma h4b1_part1_darboux
    (hCpxFlow : T_6_1_uniform_complex_flow_v1)
    (hFlowUniq : T_4_1_flow_uniqueness)
    (U : Set P9Pt) (y0 : P9Pt) (α : P9Pt → (P9Pt →L[ℂ] ℂ))
    (hOU : IsOpen U) (hy0 : y0 ∈ U)
    (hαAn : AnalyticOnNhd ℂ α U)
    (hα0 : α y0 ≠ 0)
    (hNondeg : ∀ v : P9Pt, α y0 v = 0 → (∀ w : P9Pt, α y0 w = 0 → formDeriv α y0 v w = 0) → v = 0) :
    ∃ (r_src r_tgt : ℝ) (ψ ψInv : P9Pt → P9Pt) (lam : P9Pt → ℂ),
      0 < r_src ∧ 0 < r_tgt ∧
      Metric.ball y0 r_src ⊆ U ∧
      AnalyticOnNhd ℂ ψ (Metric.ball (0 : P9Pt) r_tgt) ∧
      AnalyticOnNhd ℂ ψInv (Metric.ball y0 r_src) ∧
      AnalyticOnNhd ℂ lam (Metric.ball (0 : P9Pt) r_tgt) ∧
      ψ 0 = y0 ∧ ψInv y0 = 0 ∧
      Set.MapsTo ψ (Metric.ball (0 : P9Pt) r_tgt) U ∧
      Set.MapsTo ψInv (Metric.ball y0 r_src) (Metric.ball (0 : P9Pt) r_tgt) ∧
      (∀ y ∈ Metric.ball y0 r_src, ψ (ψInv y) = y) ∧
      (∀ w ∈ Metric.ball (0 : P9Pt) r_tgt, ψ w ∈ Metric.ball y0 r_src → ψInv (ψ w) = w) ∧
      (∀ w ∈ Metric.ball (0 : P9Pt) r_tgt, lam w ≠ 0 ∧
        ∀ v : P9Pt, α (ψ w) (fderiv ℂ ψ w v) = lam w * p81ContactForm w v) := by
  obtain ⟨A, hA_α, hA_ω⟩ := h4b1_linear_darboux (α y0) (formDeriv α y0) hα0
    (formDeriv_alternating α y0)
    (formDeriv_linear_left α y0).1 (formDeriv_linear_left α y0).2
    (formDeriv_linear_right α y0).1 (formDeriv_linear_right α y0).2 hNondeg
  let linMap : P9Pt → P9Pt := fun w => y0 + A w
  let linInv : P9Pt → P9Pt := fun y => A.symm (y - y0)
  have hLinAn : ∀ w : P9Pt, AnalyticAt ℂ linMap w := fun w =>
    analyticAt_const.add (A.toContinuousLinearMap.analyticAt w)
  have hLinInvAn : ∀ y : P9Pt, AnalyticAt ℂ linInv y := fun y =>
    (A.symm.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hLinFd : ∀ w : P9Pt, fderiv ℂ linMap w = A.toContinuousLinearMap := fun w => by
    have h : HasFDerivAt linMap A.toContinuousLinearMap w := by
      have h1 := (hasFDerivAt_const y0 w).add A.toContinuousLinearMap.hasFDerivAt
      rwa [zero_add] at h1
    exact h.fderiv
  have hOpenPre : IsOpen (linMap ⁻¹' U) := hOU.preimage (continuous_const.add A.continuous)
  have h0Pre : (0 : P9Pt) ∈ linMap ⁻¹' U := by simpa [linMap] using hy0
  obtain ⟨R0, hR0_pos, hR0_sub⟩ := Metric.isOpen_iff.mp hOpenPre 0 h0Pre
  let β : P9Pt → (P9Pt →L[ℂ] ℂ) := pullForm α linMap
  have hβAn : AnalyticOnNhd ℂ β (Metric.ball (0 : P9Pt) R0) := fun w hw =>
    pullForm_analyticAt (hLinAn w) (hαAn (linMap w) (hR0_sub hw))
  have hβ0 : β 0 = p81ContactFormCLM 0 := by
    ext v
    simp [β, pullForm, linMap, hLinFd, hA_α, p81ContactForm]
  have hβd0 : ∀ v w : P9Pt, formDeriv β 0 v w = p81Omega0 v w := by
    intro v w
    have hlin0 : linMap 0 = y0 := by simp [linMap]
    have hα0' : AnalyticAt ℂ α (linMap 0) := by rw [hlin0]; exact hαAn y0 hy0
    rw [formDeriv_pullForm (hLinAn 0) hα0' v w, hLinFd 0]
    simpa [linMap] using hA_ω v w
  obtain ⟨W, r_s, r_t, ψM, ψInvM, lamM, _, h0W, _, hrs, hrt, _, _,
    hψMAn, hψInvMAn, hlamMAn, hψM0, hψMMap, hψInvMMap, hMInv1, hMInv2, hMPull, _⟩ :=
    h4b1_param_contact_moser hCpxFlow hFlowUniq (Q := ℂ) Set.univ (0 : ℂ) R0
      (fun p => β p.2) isOpen_univ trivial hR0_pos
      (fun p hp => AnalyticAt.comp (g := β) (hβAn p.2 hp.2) analyticAt_snd)
      (fun _ _ => hβ0) (fun _ _ => hβd0)
  have hLinInv_cont : ContinuousAt linInv y0 := (hLinInvAn y0).continuousAt
  have hOpenSrc : {y : P9Pt | y ∈ U ∧ linInv y ∈ Metric.ball (0 : P9Pt) r_s} ∈ 𝓝 y0 :=
    Filter.inter_mem (hOU.mem_nhds hy0)
      (hLinInv_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by
        have h0 : linInv y0 = 0 := by simp [linInv]
        rw [h0]; exact Metric.mem_ball_self hrs)))
  obtain ⟨r_src, hr_src_pos, hr_src_sub⟩ := Metric.mem_nhds_iff.mp hOpenSrc
  let ψ : P9Pt → P9Pt := fun w => linMap (ψM 0 w)
  let ψInv : P9Pt → P9Pt := fun y => ψInvM 0 (linInv y)
  let lam : P9Pt → ℂ := fun w => lamM 0 w
  refine ⟨r_src, r_t, ψ, ψInv, lam, hr_src_pos, hrt,
    fun y hy => (hr_src_sub hy).1,
    fun w hw => by
      have hPair : AnalyticAt ℂ (fun w' : P9Pt => ((0 : ℂ), w')) w :=
        analyticAt_const.prod analyticAt_id
      have h1 := h4b1_an_comp hPair (hψMAn (0, w) ⟨h0W, hw⟩)
      exact h4b1_an_comp h1 (hLinAn (ψM 0 w)),
    fun y hy => by
      have hPair : AnalyticAt ℂ (fun y' : P9Pt => ((0 : ℂ), linInv y')) y :=
        analyticAt_const.prod (hLinInvAn y)
      have h1 := h4b1_an_comp hPair (hψInvMAn (0, linInv y) ⟨h0W, (hr_src_sub hy).2⟩)
      exact h1,
    fun w hw => by
      have hPair : AnalyticAt ℂ (fun w' : P9Pt => ((0 : ℂ), w')) w :=
        analyticAt_const.prod analyticAt_id
      have h1 := h4b1_an_comp hPair (hlamMAn (0, w) ⟨h0W, hw⟩)
      exact h1,
    by simp [ψ, linMap, (hψM0 0 h0W).1],
    by simp [ψInv, linInv, (hψM0 0 h0W).2],
    fun w hw => hR0_sub (hψMMap 0 h0W w hw),
    fun y hy => hψInvMMap 0 h0W (linInv y) (hr_src_sub hy).2,
    ?_, ?_, ?_⟩
  · intro y hy
    dsimp only [ψ, ψInv]
    rw [hMInv1 0 h0W (linInv y) (hr_src_sub hy).2]
    simp [linMap, linInv]
  · intro w hw hψin
    dsimp only [ψInv]
    have h1 : linInv (ψ w) = ψM 0 w := by simp [ψ, linMap, linInv]
    rw [h1]
    exact hMInv2 0 h0W w hw (by rw [← h1]; exact (hr_src_sub hψin).2)
  · intro w hw
    have hP := hMPull 0 h0W w hw
    refine ⟨hP.1, fun v => ?_⟩
    have hψM_diff : DifferentiableAt ℂ (ψM 0) w :=
      (hψMAn (0, w) ⟨h0W, hw⟩).differentiableAt.comp w
        ((differentiableAt_const (0 : ℂ)).prodMk differentiableAt_id)
    have hChain : fderiv ℂ ψ w =
        (fderiv ℂ linMap (ψM 0 w)).comp (fderiv ℂ (ψM 0) w) :=
      ((hLinAn (ψM 0 w)).differentiableAt.hasFDerivAt.comp w hψM_diff.hasFDerivAt).fderiv
    rw [hChain]
    simpa [ψ, lam, β, pullForm] using hP.2 v

/-! ### Section 2: Part (2) — Sky-Adapted Local Darboux Straightening Chart -/

private lemma h4b1_osgood_pi (hOsgood : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} {U : Set E} {f : E → (Fin n → ℂ)}
    (hOU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  intro x hx
  refine h4b1_analyticAt_pi_fin fun i => ?_
  have hfi : DifferentiableOn ℂ (fun y => f y i) U := fun y hy =>
    (finProj i).differentiableAt.comp_differentiableWithinAt y (hf y hy)
  exact hOsgood E U (fun y => f y i) hOU hfi x hx

private lemma h4b1_atlas_same_symm {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) : AtlasSame O φ q p := by
  refine ⟨?_, ?_⟩
  · rw [← hpq.2]; exact hAtlas.2.2.2.2.1 p.1 q.1 hpq.1
  · rw [← hpq.2]; exact hAtlas.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1

private lemma h4b1_atlas_same_trans {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have hcoc := hAtlas.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  exact ⟨hcoc.1, by rw [← hcoc.2, hpq.2, hqr.2]⟩

private lemma h4b1_atlas_same_refl {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)}
    (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨by rw [(hAtlas.2.2.1 p.1).1]; exact hp, (hAtlas.2.2.1 p.1).2 p.2 hp⟩

private lemma h4b1_atlas_inChart_trans {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨hi, rfl⟩
  have h2 : AtlasSame O φ (i, atlasCoord φ p i) p := h4b1_atlas_same_symm hAtlas h1
  have h3 : AtlasSame O φ p (j, atlasCoord φ p j) := ⟨hj, rfl⟩
  exact h4b1_atlas_same_trans hAtlas h2 h3

private lemma h4b1_atlas_same_inChart {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {i : ι}
    (hpq : AtlasSame O φ p q) (hi : AtlasInChart O q i) :
    AtlasInChart O p i ∧ atlasCoord φ p i = atlasCoord φ q i :=
  h4b1_atlas_same_trans hAtlas hpq (r := (i, atlasCoord φ q i)) ⟨hi, rfl⟩

private lemma h4b1_atlas_same_of_inChart {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {i : ι}
    (hp : AtlasInChart O p i) (hq : AtlasInChart O q i)
    (heq : atlasCoord φ p i = atlasCoord φ q i) :
    AtlasSame O φ p q :=
  h4b1_atlas_same_trans hAtlas (q := (i, atlasCoord φ q i)) ⟨hp, heq⟩
    (h4b1_atlas_same_symm hAtlas (q := (i, atlasCoord φ q i)) ⟨hq, rfl⟩)

/-- Joint openness and joint analyticity of sky chart coordinates `atlasCoord φ (Q x a b z) i`. -/
private lemma h4b1_sky_coord_open_analytic
    (hOsgood : T_holo_osgood)
    {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt} {W : Set MPt}
    (hAtlas : IsHoloAtlas 5 U O φ) (hOW : IsOpen W)
    (hHol : ∀ a b, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2))
    (a b : Bool) (i : ι) :
    IsOpen {p : MPt × (ℂ × ℂ) | p.1 ∈ W ∧ AtlasInChart O (Q p.1 a b p.2) i} ∧
    AnalyticOnNhd ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p.1 a b p.2) i)
      {p : MPt × (ℂ × ℂ) | p.1 ∈ W ∧ AtlasInChart O (Q p.1 a b p.2) i} := by
  let D : Set (MPt × (ℂ × ℂ)) := {p | p.1 ∈ W ∧ AtlasInChart O (Q p.1 a b p.2) i}
  have hLoc : ∀ p ∈ D, (D ∈ 𝓝 p) ∧
      DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) i) p := by
    intro p hp
    obtain ⟨j, hj_ev, hj_diff⟩ := hHol a b p ⟨hp.1, trivial⟩
    have hj_p : AtlasInChart O (Q p.1 a b p.2) j := hj_ev.self_of_nhds
    have hji := h4b1_atlas_inChart_trans hAtlas hj_p hp.2
    have hOji_open : IsOpen (O j i) := (hAtlas.2.1 j i).1
    have hPreOji : {y : MPt × (ℂ × ℂ) | atlasCoord φ (Q y.1 a b y.2) j ∈ O j i} ∈ 𝓝 p :=
      hj_diff.continuousAt.preimage_mem_nhds (hOji_open.mem_nhds hji.1)
    have hPreW : {y : MPt × (ℂ × ℂ) | y.1 ∈ W} ∈ 𝓝 p :=
      continuous_fst.continuousAt.preimage_mem_nhds (hOW.mem_nhds hp.1)
    have hNhd := Filter.inter_mem hPreW (Filter.inter_mem hj_ev hPreOji)
    have hD_nhds : D ∈ 𝓝 p := by
      filter_upwards [hNhd] with y hy
      refine ⟨hy.1, ?_⟩
      exact (hAtlas.2.2.2.2.2.2.1 (Q y.1 a b y.2).1 j i (Q y.1 a b y.2).2 hy.2.1 hy.2.2).1
    have hEqEv : (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) i) =ᶠ[𝓝 p]
        fun y => φ j i (atlasCoord φ (Q y.1 a b y.2) j) := by
      filter_upwards [hNhd] with y hy
      exact ((hAtlas.2.2.2.2.2.2.1 (Q y.1 a b y.2).1 j i (Q y.1 a b y.2).2 hy.2.1 hy.2.2).2).symm
    have hφ_diff : DifferentiableAt ℂ (φ j i) (atlasCoord φ (Q p.1 a b p.2) j) :=
      (hAtlas.2.2.2.1 j i).differentiableAt (hOji_open.mem_nhds hji.1)
    exact ⟨hD_nhds, (hφ_diff.comp p hj_diff).congr_of_eventuallyEq hEqEv⟩
  have hOD : IsOpen D := isOpen_iff_mem_nhds.mpr fun p hp => (hLoc p hp).1
  refine ⟨hOD, h4b1_osgood_pi hOsgood hOD fun p hp => (hLoc p hp).2.differentiableWithinAt⟩

/-- `p9ToH2Pt` and `h2ToP9Pt` as a continuous linear equivalence (and isometry). -/
private def h4b1_p9ToH2CLM : P9Pt →L[ℂ] H2ContactPt :=
  (p9Proj 0).prod
    ((((p9Proj 1).smulRight (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
       (p9Proj 4).smulRight (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ))).prod
     ((p9Proj 2).smulRight (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
      (p9Proj 3).smulRight (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ)))

private def h4b1_h2ToP9CLM : H2ContactPt →L[ℂ] P9Pt :=
  (ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).smulRight (Pi.single 0 (1 : ℂ) : P9Pt) +
  ((finProj (m := 2) 0).comp
    ((ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).comp
      (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))))).smulRight
        (Pi.single 1 (1 : ℂ) : P9Pt) +
  ((finProj (m := 2) 0).comp
    ((ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).comp
      (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))))).smulRight
        (Pi.single 2 (1 : ℂ) : P9Pt) +
  ((finProj (m := 2) 1).comp
    ((ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).comp
      (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))))).smulRight
        (Pi.single 3 (1 : ℂ) : P9Pt) +
  ((finProj (m := 2) 1).comp
    ((ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).comp
      (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))))).smulRight
        (Pi.single 4 (1 : ℂ) : P9Pt)

private lemma h4b1_p9ToH2CLM_apply (x : P9Pt) : h4b1_p9ToH2CLM x = p9ToH2Pt x := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext i; fin_cases i <;> simp [h4b1_p9ToH2CLM, p9ToH2Pt]
  · ext i; fin_cases i <;> simp [h4b1_p9ToH2CLM, p9ToH2Pt]

private lemma h4b1_h2ToP9CLM_apply (y : H2ContactPt) : h4b1_h2ToP9CLM y = h2ToP9Pt y := by
  ext i; fin_cases i <;> simp [h4b1_h2ToP9CLM, h2ToP9Pt]

private lemma h4b1_h2ToP9_p9ToH2 (x : P9Pt) : h2ToP9Pt (p9ToH2Pt x) = x := by
  ext i; fin_cases i <;> simp [h2ToP9Pt, p9ToH2Pt]

private lemma h4b1_p9ToH2_h2ToP9 (y : H2ContactPt) : p9ToH2Pt (h2ToP9Pt y) = y := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext i; fin_cases i <;> simp [h2ToP9Pt, p9ToH2Pt]
  · ext i; fin_cases i <;> simp [h2ToP9Pt, p9ToH2Pt]

private lemma h4b1_norm_h2ToP9 (y : H2ContactPt) : ‖h2ToP9Pt y‖ = ‖y‖ := by
  have h1 : ‖h2ToP9Pt y‖ ≤ ‖y‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
    intro i
    fin_cases i
    · exact norm_fst_le y
    · exact (norm_le_pi_norm y.2.1 0).trans ((norm_fst_le y.2).trans (norm_snd_le y))
    · exact (norm_le_pi_norm y.2.2 0).trans ((norm_snd_le y.2).trans (norm_snd_le y))
    · exact (norm_le_pi_norm y.2.2 1).trans ((norm_snd_le y.2).trans (norm_snd_le y))
    · exact (norm_le_pi_norm y.2.1 1).trans ((norm_fst_le y.2).trans (norm_snd_le y))
  have h2 : ‖y‖ ≤ ‖h2ToP9Pt y‖ := by
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ ?_)
    · simpa [h2ToP9Pt] using norm_le_pi_norm (h2ToP9Pt y) 0
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i; fin_cases i
      · simpa [h2ToP9Pt] using norm_le_pi_norm (h2ToP9Pt y) 1
      · simpa [h2ToP9Pt] using norm_le_pi_norm (h2ToP9Pt y) 4
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i; fin_cases i
      · simpa [h2ToP9Pt] using norm_le_pi_norm (h2ToP9Pt y) 2
      · simpa [h2ToP9Pt] using norm_le_pi_norm (h2ToP9Pt y) 3
  exact le_antisymm h1 h2

private lemma h4b1_h2ToP9Pt_zero : h2ToP9Pt 0 = (0 : P9Pt) := by
  ext m; fin_cases m <;> rfl

private lemma h4b1_h2Alpha_eq_p81 (x v : H2ContactPt) :
    h2Alpha x v = p81ContactForm (h2ToP9Pt x) (h2ToP9Pt v) := by
  simp [h2Alpha, p81ContactForm, h2ToP9Pt]

/-- General properties of the homogeneous symplectization lift `f1ContactSymplect Φ c`. -/
private lemma h4b1_f1ContactSymplect_props
    {Ω : Set P9Pt} {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ} {D : Set F1PhasePt}
    (hΦAn : AnalyticOnNhd ℂ Φ Ω) (hcAn : AnalyticOnNhd ℂ c Ω)
    (hContact : ∀ y ∈ Ω, c y ≠ 0 ∧ ∀ u : P9Pt, p81ContactForm (Φ y) (fderiv ℂ Φ y u) = c y * p81ContactForm y u)
    (hDsub : ∀ q ∈ D, q ∈ f1ConicSector ∧ f1PhaseToContact q ∈ Ω) :
    let φ := f1ContactSymplect Φ c
    AnalyticOnNhd ℂ φ D ∧
    (∀ q ∈ D, φ q ∈ f1ConicSector ∧ f1PhaseToContact (φ q) = Φ (f1PhaseToContact q)) ∧
    (∀ q ∈ D, ∀ s : ℂ, s ≠ 0 → φ (q.1, s • q.2) = ((φ q).1, s • (φ q).2)) ∧
    (∀ q ∈ D, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (φ q).2 a * (fderiv ℂ φ q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a) := by
  intro φ
  have hP2C_an : ∀ q : F1PhasePt, q.2 0 ≠ 0 → AnalyticAt ℂ f1PhaseToContact q := by
    intro q hq0
    have hq1_i (i : Fin 3) : AnalyticAt ℂ (fun pt : F1PhasePt => pt.1 i) q :=
      ((finProj i).analyticAt q.1).comp analyticAt_fst
    have hq2_i (i : Fin 3) : AnalyticAt ℂ (fun pt : F1PhasePt => pt.2 i) q :=
      ((finProj i).analyticAt q.2).comp analyticAt_snd
    refine h4b1_analyticAt_pi_fin fun i => ?_
    fin_cases i
    · exact hq1_i 0
    · exact hq1_i 1
    · exact (hq2_i 1).div (hq2_i 0) hq0
    · exact (hq2_i 2).div (hq2_i 0) hq0
    · exact hq1_i 2
  have hφ_an : AnalyticOnNhd ℂ φ D := by
    intro q hq
    obtain ⟨hq0, hqΩ⟩ := hDsub q hq
    have hp2c := hP2C_an q hq0
    have hΦq : AnalyticAt ℂ (fun pt => Φ (f1PhaseToContact pt)) q :=
      AnalyticAt.comp (g := Φ) (hΦAn _ hqΩ) hp2c
    have hcq : AnalyticAt ℂ (fun pt => c (f1PhaseToContact pt)) q :=
      AnalyticAt.comp (g := c) (hcAn _ hqΩ) hp2c
    have htq : AnalyticAt ℂ (fun pt : F1PhasePt => (c (f1PhaseToContact pt))⁻¹ * pt.2 0) q :=
      (hcq.inv (hContact _ hqΩ).1).mul (((finProj (m := 3) 0).analyticAt q.2).comp analyticAt_snd)
    have hΦi (i : Fin 5) : AnalyticAt ℂ (fun pt => Φ (f1PhaseToContact pt) i) q :=
      AnalyticAt.comp (g := p9Proj i) ((p9Proj i).analyticAt _) hΦq
    refine (h4b1_analyticAt_pi_fin fun i => ?_).prod (h4b1_analyticAt_pi_fin fun i => ?_)
    · fin_cases i
      · exact hΦi 0
      · exact hΦi 1
      · exact hΦi 4
    · fin_cases i
      · exact htq
      · exact htq.mul (hΦi 2)
      · exact htq.mul (hΦi 3)
  refine ⟨hφ_an, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hq0, hqΩ⟩ := hDsub q hq
    have hcne : c (f1PhaseToContact q) ≠ 0 := (hContact _ hqΩ).1
    have htne : (c (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hcne) hq0
    refine ⟨by simpa [φ, f1ContactSymplect, f1ContactToPhase, f1ConicSector] using htne, ?_⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · change (((c (f1PhaseToContact q))⁻¹ * q.2 0) * Φ (f1PhaseToContact q) 2) /
          ((c (f1PhaseToContact q))⁻¹ * q.2 0) = Φ (f1PhaseToContact q) 2
      exact mul_div_cancel_left₀ _ htne
    · change (((c (f1PhaseToContact q))⁻¹ * q.2 0) * Φ (f1PhaseToContact q) 3) /
          ((c (f1PhaseToContact q))⁻¹ * q.2 0) = Φ (f1PhaseToContact q) 3
      exact mul_div_cancel_left₀ _ htne
    · rfl
  · intro q hq s hs
    obtain ⟨hq0, _⟩ := hDsub q hq
    have hp2c_sc : f1PhaseToContact (q.1, s • q.2) = f1PhaseToContact q := by
      ext i; fin_cases i <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hs]
    refine Prod.ext ?_ ?_
    · simp [φ, f1ContactSymplect, f1ContactToPhase, hp2c_sc]
    · ext i; fin_cases i <;> simp [φ, f1ContactSymplect, f1ContactToPhase, hp2c_sc] <;> ring
  · intro q hq v
    obtain ⟨hq0, hqΩ⟩ := hDsub q hq
    let y := f1PhaseToContact q
    let t := q.2 0
    have hp2c_diff : DifferentiableAt ℂ f1PhaseToContact q := (hP2C_an q hq0).differentiableAt
    have hΦ_diff : DifferentiableAt ℂ Φ y := (hΦAn y hqΩ).differentiableAt
    let π_base : P9Pt →L[ℂ] F1Coord :=
      (p9Proj 0).smulRight (Pi.single 0 (1 : ℂ) : F1Coord) +
      (p9Proj 1).smulRight (Pi.single 1 (1 : ℂ) : F1Coord) +
      (p9Proj 4).smulRight (Pi.single 2 (1 : ℂ) : F1Coord)
    have hfstEq : (fun pt : F1PhasePt => (φ pt).1) = fun pt => π_base (Φ (f1PhaseToContact pt)) := by
      funext pt; ext i; fin_cases i <;>
        simp [φ, f1ContactSymplect, f1ContactToPhase, π_base]
    have hfd_fst : (fderiv ℂ φ q v).1 =
        π_base (fderiv ℂ Φ y (fderiv ℂ f1PhaseToContact q v)) := by
      have h1 : HasFDerivAt (fun pt => (φ pt).1)
          ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp (fderiv ℂ φ q)) q :=
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord).hasFDerivAt.comp q (hφ_an q hq).differentiableAt.hasFDerivAt
      have h2 : HasFDerivAt (fun pt => π_base (Φ (f1PhaseToContact pt)))
          (π_base.comp ((fderiv ℂ Φ y).comp (fderiv ℂ f1PhaseToContact q))) q :=
        π_base.hasFDerivAt.comp q (hΦ_diff.hasFDerivAt.comp q hp2c_diff.hasFDerivAt)
      rw [hfstEq] at h1
      have hEq := congrArg (fun L : F1PhasePt →L[ℂ] F1Coord => L v) (h1.unique h2)
      simpa using hEq
    have hP2C_fd :
        fderiv ℂ f1PhaseToContact q v 0 = v.1 0 ∧
        fderiv ℂ f1PhaseToContact q v 1 = v.1 1 ∧
        fderiv ℂ f1PhaseToContact q v 4 = v.1 2 := by
      have hproj (i : Fin 5) (j : Fin 3)
          (hEq : (fun pt : F1PhasePt => f1PhaseToContact pt i) = fun pt => pt.1 j) :
          fderiv ℂ f1PhaseToContact q v i = v.1 j := by
        have h1 : HasFDerivAt (fun pt => f1PhaseToContact pt i)
            ((p9Proj i).comp (fderiv ℂ f1PhaseToContact q)) q :=
          (p9Proj i).hasFDerivAt.comp q hp2c_diff.hasFDerivAt
        have h2 : HasFDerivAt (fun pt : F1PhasePt => pt.1 j)
            ((finProj j).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
          ((finProj j).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
        rw [hEq] at h1
        simpa using congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (h1.unique h2)
      exact ⟨hproj 0 0 rfl, hproj 1 1 rfl, hproj 4 2 rfl⟩
    let w' := fderiv ℂ Φ y (fderiv ℂ f1PhaseToContact q v)
    have hw' : ∑ a : Fin 3, (φ q).2 a * (fderiv ℂ φ q v).1 a =
        ((c y)⁻¹ * t) * p81ContactForm (Φ y) w' := by
      rw [hfd_fst, Fin.sum_univ_three]
      simp [φ, f1ContactSymplect, f1ContactToPhase, π_base, p81ContactForm, y, t, w']
      ring
    rw [hw', (hContact y hqΩ).2 (fderiv ℂ f1PhaseToContact q v)]
    have hcne : c y ≠ 0 := (hContact y hqΩ).1
    have htne : t ≠ 0 := hq0
    have hcancel : (c y)⁻¹ * t * (c y * p81ContactForm y (fderiv ℂ f1PhaseToContact q v)) =
        t * p81ContactForm y (fderiv ℂ f1PhaseToContact q v) :=
      h4b1_c_cancel1 hcne
    rw [hcancel, Fin.sum_univ_three]
    have hy2 : y 2 = q.2 1 * (q.2 0)⁻¹ := by simp [y, f1PhaseToContact, div_eq_mul_inv]
    have hy3 : y 3 = q.2 2 * (q.2 0)⁻¹ := by simp [y, f1PhaseToContact, div_eq_mul_inv]
    dsimp only [p81ContactForm, t] at htne ⊢
    rw [hy2, hy3, hP2C_fd.1, hP2C_fd.2.1, hP2C_fd.2.2]
    exact h4b1_c_contact_symp htne

/-- Parametric holomorphic local inverse theorem on `MPt × P9Pt`: if `Ψ0(x, y)` is jointly
analytic near `(x0, 0)` and `D_y Ψ0(x0, 0)` is invertible, then `Ψ0(x, ·)` admits a jointly
analytic parametric local inverse `Ψ0Inv(x, w)` near `(x0, Ψ0(x0, 0))`. -/
private lemma h4b1_param_local_inverse
    (hOsgood : T_holo_osgood)
    {W : Set MPt} {x0 : MPt} {R : ℝ} {Ψ0 : MPt × P9Pt → P9Pt}
    (hOW : IsOpen W) (hx0 : x0 ∈ W) (hR : 0 < R)
    (hΨ0An : AnalyticOnNhd ℂ Ψ0 (W ×ˢ Metric.ball (0 : P9Pt) R))
    (L_y : P9Pt ≃L[ℂ] P9Pt)
    (hLy : fderiv ℂ (fun y => Ψ0 (x0, y)) 0 = L_y.toContinuousLinearMap) :
    ∃ (W' : Set MPt) (r' : ℝ) (Ψ0Inv : MPt → P9Pt → P9Pt),
      IsOpen W' ∧ x0 ∈ W' ∧ W' ⊆ W ∧ 0 < r' ∧
      AnalyticOnNhd ℂ (fun p : MPt × P9Pt => Ψ0Inv p.1 p.2)
        (W' ×ˢ Metric.ball (Ψ0 (x0, 0)) r') ∧
      (∀ᶠ p : MPt × P9Pt in 𝓝 (x0, (0 : P9Pt)), Ψ0Inv p.1 (Ψ0 p) = p.2) ∧
      (∀ᶠ p : MPt × P9Pt in 𝓝 (x0, Ψ0 (x0, 0)), Ψ0 (p.1, Ψ0Inv p.1 p.2) = p.2) := by
  let G : MPt × P9Pt → MPt × P9Pt := fun p => (p.1, Ψ0 p)
  have hGAn : AnalyticOnNhd ℂ G (W ×ˢ Metric.ball (0 : P9Pt) R) := fun p hp =>
    analyticAt_fst.prod (hΨ0An p hp)
  let A_op : MPt × P9Pt → (MPt →L[ℂ] P9Pt) := fun p =>
    (fderiv ℂ Ψ0 p).comp (ContinuousLinearMap.inl ℂ MPt P9Pt)
  let B_op : MPt × P9Pt → (P9Pt →L[ℂ] P9Pt) := fun p =>
    (fderiv ℂ Ψ0 p).comp (ContinuousLinearMap.inr ℂ MPt P9Pt)
  have hG_fd : ∀ p ∈ W ×ˢ Metric.ball (0 : P9Pt) R,
      HasStrictFDerivAt G
        ((ContinuousLinearMap.fst ℂ MPt P9Pt).prod
          ((A_op p).comp (ContinuousLinearMap.fst ℂ MPt P9Pt) +
            (B_op p).comp (ContinuousLinearMap.snd ℂ MPt P9Pt))) p := by
    intro p hp
    have h1 := (hGAn p hp).hasStrictFDerivAt
    have hfd_eq : fderiv ℂ G p =
        (ContinuousLinearMap.fst ℂ MPt P9Pt).prod
          ((A_op p).comp (ContinuousLinearMap.fst ℂ MPt P9Pt) +
            (B_op p).comp (ContinuousLinearMap.snd ℂ MPt P9Pt)) := by
      have hG_d : HasFDerivAt G ((ContinuousLinearMap.fst ℂ MPt P9Pt).prod (fderiv ℂ Ψ0 p)) p :=
        (ContinuousLinearMap.fst ℂ MPt P9Pt).hasFDerivAt.prodMk (hΨ0An p hp).differentiableAt.hasFDerivAt
      rw [hG_d.fderiv]
      apply ContinuousLinearMap.ext
      rintro ⟨dx, dy⟩
      refine Prod.ext (by simp) ?_
      simp [A_op, B_op, ← map_add]
    rwa [hfd_eq] at h1
  let Bmat : MPt × P9Pt → Matrix (Fin 5) (Fin 5) ℂ := fun p i j =>
    B_op p (Pi.single j 1) i
  have hBmat_mulVec : ∀ p v, (Bmat p).mulVec v = B_op p v := by
    intro p v
    have hv : v = ∑ j : Fin 5, v j • Pi.single j (1 : ℂ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    ext i
    simp [Bmat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hBmat_at0 : ∀ v, (Bmat (x0, 0)).mulVec v = L_y v := by
    intro v
    rw [hBmat_mulVec]
    have hcomp : HasFDerivAt (fun y => Ψ0 (x0, y)) (B_op (x0, 0)) 0 :=
      (hΨ0An (x0, 0) ⟨hx0, Metric.mem_ball_self hR⟩).differentiableAt.hasFDerivAt.comp 0
        ((hasFDerivAt_const x0 (0 : P9Pt)).prodMk (hasFDerivAt_id (0 : P9Pt)))
    have hEq := hcomp.fderiv.symm.trans hLy
    exact congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v) hEq
  have hBdet0 : (Bmat (x0, 0)).det ≠ 0 := by
    let LinvMat : Matrix (Fin 5) (Fin 5) ℂ := fun i j => L_y.symm (Pi.single j 1) i
    have hmul : LinvMat * Bmat (x0, 0) = 1 := by
      ext i j
      have hv : ∀ v : P9Pt, LinvMat.mulVec v = L_y.symm v := by
        intro v
        have hvd : v = ∑ k : Fin 5, v k • Pi.single k (1 : ℂ) := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hvd, map_sum]
        ext m; simp [LinvMat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      have h1 := congrFun (by
        rw [← Matrix.mulVec_mulVec, hBmat_at0, hv]; simp :
        (LinvMat * Bmat (x0, 0)).mulVec (Pi.single j (1 : ℂ)) = Pi.single j (1 : ℂ)) i
      simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using h1
    intro hdet
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hdet, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  let mkLG : ∀ p : MPt × P9Pt, (Bmat p).det ≠ 0 → (MPt × P9Pt) ≃L[ℂ] (MPt × P9Pt) := fun p hdet =>
    let BinvMat : Matrix (Fin 5) (Fin 5) ℂ := (Bmat p).det⁻¹ • (Bmat p).adjugate
    let Binv_lin : P9Pt →ₗ[ℂ] P9Pt := Matrix.mulVecLin BinvMat
    let Binv : P9Pt →L[ℂ] P9Pt := Binv_lin.toContinuousLinearMap
    have hBBinv : ∀ w, B_op p (Binv w) = w := fun w => by
      rw [← hBmat_mulVec]
      change (Bmat p).mulVec (BinvMat.mulVec w) = w
      rw [Matrix.mulVec_mulVec]
      dsimp only [BinvMat]
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul,
        Matrix.one_mulVec]
    have hBinvB : ∀ v, Binv (B_op p v) = v := fun v => by
      rw [← hBmat_mulVec]
      change BinvMat.mulVec ((Bmat p).mulVec v) = v
      rw [Matrix.mulVec_mulVec]
      dsimp only [BinvMat]
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul,
        Matrix.one_mulVec]
    let fwd : (MPt × P9Pt) →L[ℂ] (MPt × P9Pt) :=
      (ContinuousLinearMap.fst ℂ MPt P9Pt).prod
        ((A_op p).comp (ContinuousLinearMap.fst ℂ MPt P9Pt) +
          (B_op p).comp (ContinuousLinearMap.snd ℂ MPt P9Pt))
    let bwd : (MPt × P9Pt) →L[ℂ] (MPt × P9Pt) :=
      (ContinuousLinearMap.fst ℂ MPt P9Pt).prod
        (Binv.comp ((ContinuousLinearMap.snd ℂ MPt P9Pt) -
          (A_op p).comp (ContinuousLinearMap.fst ℂ MPt P9Pt)))
    ContinuousLinearEquiv.equivOfInverse fwd bwd
      (fun ⟨dx, dy⟩ => by simp [fwd, bwd, hBinvB])
      (fun ⟨dx, dw⟩ => by simp [fwd, bwd, hBBinv])
  have hBdet_cont : ContinuousOn (fun p => (Bmat p).det) (W ×ˢ Metric.ball (0 : P9Pt) R) := by
    have hAn : AnalyticOnNhd ℂ (fun p => (Bmat p).det) (W ×ˢ Metric.ball (0 : P9Pt) R) := by
      intro p hp
      refine h4b1_analyticAt_det Bmat p fun i j => ?_
      have hfd := hΨ0An.fderiv p hp
      have h1 : AnalyticAt ℂ (fun z => fderiv ℂ Ψ0 z ((0 : MPt), Pi.single j (1 : ℂ))) p :=
        h4b1_an_clm_eval hfd ((0 : MPt), Pi.single j (1 : ℂ))
      exact h4b1_an_comp h1 ((p9Proj i).analyticAt _)
    exact hAn.continuousOn
  let U_det : Set (MPt × P9Pt) := {p ∈ W ×ˢ Metric.ball (0 : P9Pt) R | (Bmat p).det ≠ 0}
  have hOU_det : IsOpen U_det :=
    hBdet_cont.isOpen_inter_preimage (hOW.prod Metric.isOpen_ball) isOpen_ne
  have h0_Udet : (x0, (0 : P9Pt)) ∈ U_det := ⟨⟨hx0, Metric.mem_ball_self hR⟩, hBdet0⟩
  let LG0 := mkLG (x0, 0) hBdet0
  have hG0 : HasStrictFDerivAt G (LG0 : (MPt × P9Pt) →L[ℂ] (MPt × P9Pt)) (x0, 0) :=
    hG_fd (x0, 0) ⟨hx0, Metric.mem_ball_self hR⟩
  let e := hG0.toOpenPartialHomeomorph G
  have he_src : (x0, (0 : P9Pt)) ∈ e.source := hG0.mem_toOpenPartialHomeomorph_source
  have he_tgt : G (x0, (0 : P9Pt)) ∈ e.target := e.map_source he_src
  have he_coe : (e : MPt × P9Pt → MPt × P9Pt) = G := hG0.toOpenPartialHomeomorph_coe
  let O_tgt : Set (MPt × P9Pt) := e.target ∩ e.symm ⁻¹' U_det
  have hOO_tgt : IsOpen O_tgt :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hOU_det
  have h0_Otgt : (x0, Ψ0 (x0, 0)) ∈ O_tgt := by
    refine ⟨he_tgt, ?_⟩
    show e.symm (G (x0, (0 : P9Pt))) ∈ U_det
    rw [← he_coe, e.left_inv he_src]
    exact h0_Udet
  have hSymm_diff : DifferentiableOn ℂ (fun z => (e.symm z).2) O_tgt := by
    intro z hz
    let u := e.symm z
    have hu_src : u ∈ e.source := e.map_target hz.1
    have hu_det : u ∈ U_det := hz.2
    have hGu : G u = z := by
      have h := e.right_inv hz.1
      rwa [he_coe] at h
    let LGu := mkLG u hu_det.2
    have hG_u : HasStrictFDerivAt G (LGu : (MPt × P9Pt) →L[ℂ] (MPt × P9Pt)) u :=
      hG_fd u hu_det.1
    let gu := hG_u.localInverse G LGu u
    have hgu_diff : DifferentiableAt ℂ gu z := by
      rw [← hGu]
      exact hG_u.to_localInverse.differentiableAt
    have hEqEv : e.symm =ᶠ[𝓝 z] gu := by
      have hRight : ∀ᶠ w in 𝓝 z, G (gu w) = w := by
        rw [← hGu]; exact hG_u.eventually_right_inverse
      have hgu_cont : ContinuousAt gu z := hgu_diff.continuousAt
      have hgu_src : ∀ᶠ w in 𝓝 z, gu w ∈ e.source := by
        refine hgu_cont.preimage_mem_nhds (e.open_source.mem_nhds ?_)
        rw [← hGu]
        dsimp only [gu]
        rw [hG_u.localInverse_apply_image]
        exact hu_src
      filter_upwards [hRight, hgu_src] with w hwR hwS
      have h1 := e.left_inv hwS
      rw [he_coe, hwR] at h1
      exact h1
    exact ((ContinuousLinearMap.snd ℂ MPt P9Pt).differentiableAt.comp z
      (hgu_diff.congr_of_eventuallyEq hEqEv)).differentiableWithinAt
  have hSymm_an : AnalyticOnNhd ℂ (fun z => (e.symm z).2) O_tgt :=
    h4b1_osgood_pi hOsgood hOO_tgt hSymm_diff
  have hW_prod : (W ×ˢ (Set.univ : Set P9Pt)) ∈ 𝓝 (x0, Ψ0 (x0, 0)) :=
    (hOW.prod isOpen_univ).mem_nhds ⟨hx0, trivial⟩
  have hProdMem : (O_tgt ∩ (W ×ˢ (Set.univ : Set P9Pt))) ∈ 𝓝 (x0, Ψ0 (x0, 0)) :=
    Filter.inter_mem (hOO_tgt.mem_nhds h0_Otgt) hW_prod
  obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.mem_nhds_iff.mp hProdMem
  let W' : Set MPt := Metric.ball x0 r' ∩ W
  let Ψ0Inv : MPt → P9Pt → P9Pt := fun x w => (e.symm (x, w)).2
  have hSubOtgt : W' ×ˢ Metric.ball (Ψ0 (x0, 0)) r' ⊆ O_tgt := by
    intro p hp
    have hmem : p ∈ Metric.ball (x0, Ψ0 (x0, 0)) r' := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hp.1.1 hp.2
    exact (hr'_sub hmem).1
  refine ⟨W', r', Ψ0Inv, Metric.isOpen_ball.inter hOW, ⟨Metric.mem_ball_self hr'_pos, hx0⟩,
    fun _ hx => hx.2, hr'_pos, fun p hp => hSymm_an p (hSubOtgt hp), ?_, ?_⟩
  · filter_upwards [e.open_source.mem_nhds he_src] with p hp
    have h := e.left_inv hp
    rw [he_coe] at h
    exact congrArg Prod.snd h
  · filter_upwards [e.open_target.mem_nhds he_tgt] with p hp
    have h := e.right_inv hp
    rw [he_coe] at h
    dsimp only [G] at h
    have h1 := congrArg Prod.fst h
    dsimp only at h1
    have h2 := congrArg Prod.snd h
    dsimp only at h2
    dsimp only [Ψ0Inv]
    have hEq : (p.1, (e.symm p).2) = e.symm p := Prod.ext h1.symm rfl
    rw [hEq]
    exact h2

/-- Embedding of the 2D Legendrian sky base `q = (q_0, q_1)` into `P9Pt` as `![0, q_0, 0, 0, q_1]`. -/
private def h4b1EmbedQ (q : H3ModQ) : P9Pt := ![0, q 0, 0, 0, q 1]

private lemma h4b1EmbedQ_zero : (0 : P9Pt) = h4b1EmbedQ 0 := by
  ext m; fin_cases m <;> rfl

/-- Helper 2A: construct the moving Legendrian complementary frame and initial straightening
map `Ψ0(x, y)` sending `h4b1EmbedQ q ↦ Qi(x, q)` with Darboux pullback matching `p81ContactForm`
to 1st order at `y = 0` and identically along `h4b1EmbedQ q`. -/
private lemma h4b1_part2_initial_straightening
    {W0 : Set MPt} {x0 : MPt} {δ0 : ℝ} {U_chart : Set P9Pt} {Qi : MPt × H3ModQ → P9Pt}
    (hOW0 : IsOpen W0) (hx0W0 : x0 ∈ W0) (hδ0_pos : 0 < δ0) (hOU_chart : IsOpen U_chart)
    (hQi_inU : ∀ x ∈ W0, ∀ q ∈ Metric.ball (0 : H3ModQ) δ0, Qi (x, q) ∈ U_chart)
    (hQiAn : AnalyticOnNhd ℂ Qi (W0 ×ˢ Metric.ball (0 : H3ModQ) δ0))
    (hE_leg : ∀ x ∈ W0, ∀ q ∈ Metric.ball (0 : H3ModQ) δ0, ∀ k : Fin 2,
      p81ContactForm (Qi (x, q)) (fderiv ℂ Qi (x, q) (0, Pi.single k 1)) = 0)
    (hE_iso : ∀ x ∈ W0, ∀ q ∈ Metric.ball (0 : H3ModQ) δ0,
      p81Omega0 (fderiv ℂ Qi (x, q) (0, Pi.single 0 1)) (fderiv ℂ Qi (x, q) (0, Pi.single 1 1)) = 0)
    (hE_indep : ∀ c0 c1 : ℂ,
      c0 • fderiv ℂ Qi (x0, 0) (0, Pi.single 0 1) +
        c1 • fderiv ℂ Qi (x0, 0) (0, Pi.single 1 1) = 0 → c0 = 0 ∧ c1 = 0) :
    ∃ (W2 : Set MPt) (R2 : ℝ) (Ψ0 : MPt × P9Pt → P9Pt)
      (β1 : MPt × P9Pt → (P9Pt →L[ℂ] ℂ)) (L_y : P9Pt ≃L[ℂ] P9Pt),
      IsOpen W2 ∧ x0 ∈ W2 ∧ W2 ⊆ W0 ∧ 0 < R2 ∧
      AnalyticOnNhd ℂ Ψ0 (W2 ×ˢ Metric.ball (0 : P9Pt) R2) ∧
      (∀ p ∈ W2 ×ˢ Metric.ball (0 : P9Pt) R2, Ψ0 p ∈ U_chart) ∧
      (∀ x q, Ψ0 (x, h4b1EmbedQ q) = Qi (x, q)) ∧
      AnalyticOnNhd ℂ β1 (W2 ×ˢ Metric.ball (0 : P9Pt) R2) ∧
      (∀ x ∈ W2, ∀ y ∈ Metric.ball (0 : P9Pt) R2,
        β1 (x, y) = pullForm p81ContactFormCLM (fun y' => Ψ0 (x, y')) y) ∧
      (∀ x ∈ W2, ∀ q : H3ModQ, h4b1EmbedQ q ∈ Metric.ball (0 : P9Pt) R2 →
        β1 (x, h4b1EmbedQ q) = p81ContactFormCLM (h4b1EmbedQ q)) ∧
      (∀ x ∈ W2, ∀ v w : P9Pt, formDeriv (fun y => β1 (x, y)) 0 v w = p81Omega0 v w) ∧
      fderiv ℂ (fun y => Ψ0 (x0, y)) 0 = L_y.toContinuousLinearMap := by
  let E_vec : Fin 2 → MPt × H3ModQ → P9Pt := fun k p =>
    fderiv ℂ Qi p (0, Pi.single k (1 : ℂ))
  have hE_an : ∀ k : Fin 2, AnalyticOnNhd ℂ (E_vec k) (W0 ×ˢ Metric.ball (0 : H3ModQ) δ0) := by
    intro k p hp
    exact h4b1_an_clm_eval (hQiAn.fderiv p hp) ((0 : MPt), Pi.single k (1 : ℂ))
  have hE_eq_fderiv : ∀ x ∈ W0, ∀ q ∈ Metric.ball (0 : H3ModQ) δ0, ∀ k : Fin 2,
      E_vec k (x, q) = fderiv ℂ (fun q' => Qi (x, q')) q (Pi.single k 1) := by
    intro x hx q hq k
    have hcomp : HasFDerivAt (fun q' => Qi (x, q'))
        ((fderiv ℂ Qi (x, q)).comp (ContinuousLinearMap.inr ℂ MPt H3ModQ)) q :=
      (hQiAn (x, q) ⟨hx, hq⟩).differentiableAt.hasFDerivAt.comp q
        ((hasFDerivAt_const x q).prodMk (hasFDerivAt_id q))
    rw [hcomp.fderiv]; rfl
  -- Build constant isotropic complementary pair g0, g1 at (x0, 0)
  have hg_ex : ∃ g : Fin 2 → P9Pt,
      (∀ k l : Fin 2, p81Omega0 (g k) (E_vec l (x0, 0)) = if k = l then 1 else 0) ∧
      (∀ k l : Fin 2, p81Omega0 (g k) (g l) = 0) := by
    let e0 := E_vec 0 (x0, 0)
    let e1 := E_vec 1 (x0, 0)
    have hω_sub_l : ∀ u v w, p81Omega0 (u - v) w = p81Omega0 u w - p81Omega0 v w := fun u v w => by
      unfold p81Omega0; simp; ring
    have hω_smul_l : ∀ c v w, p81Omega0 (c • v) w = c * p81Omega0 v w := fun c v w => by
      unfold p81Omega0; simp; ring
    have hω_sub_r : ∀ u v w, p81Omega0 u (v - w) = p81Omega0 u v - p81Omega0 u w := fun u v w => by
      unfold p81Omega0; simp; ring
    have hω_smul_r : ∀ c u v, p81Omega0 u (c • v) = c * p81Omega0 u v := fun c u v => by
      unfold p81Omega0; simp; ring
    have hω_nondeg_e : ∀ c0 c1 : ℂ, (∀ v : P9Pt, c0 * p81Omega0 v e0 + c1 * p81Omega0 v e1 = 0) →
        c0 = 0 ∧ c1 = 0 := by
      intro c0 c1 hall
      let w := c0 • e0 + c1 • e1
      have hwω : ∀ v : P9Pt, p81Omega0 v w = 0 := fun v => by
        have h := hall v
        unfold p81Omega0 at h ⊢
        simp [w]; linear_combination h
      have hw1 : w 1 = 0 := by simpa [p81Omega0, Pi.single_apply] using hwω (Pi.single 2 1)
      have hw2 : w 2 = 0 := by
        have h := hwω (Pi.single 1 1)
        simp [p81Omega0] at h; exact h
      have hw3 : w 3 = 0 := by
        have h := hwω (Pi.single 4 1)
        simp [p81Omega0] at h; exact h
      have hw4 : w 4 = 0 := by simpa [p81Omega0, Pi.single_apply] using hwω (Pi.single 3 1)
      have hw0 : w 0 = 0 := by
        have hleg0 := hE_leg x0 hx0W0 0 (Metric.mem_ball_self hδ0_pos) 0
        have hleg1 := hE_leg x0 hx0W0 0 (Metric.mem_ball_self hδ0_pos) 1
        have hlegw : p81ContactForm (Qi (x0, 0)) w = 0 := by
          unfold p81ContactForm at hleg0 hleg1 ⊢
          simp [w, e0, e1, E_vec]; linear_combination c0 * hleg0 + c1 * hleg1
        unfold p81ContactForm at hlegw
        rw [hw1, hw4] at hlegw; simpa using hlegw
      have hw_zero : w = 0 := by ext m; fin_cases m <;> assumption
      exact hE_indep c0 c1 hw_zero
    have hv0_ex : ∃ v0 : P9Pt, p81Omega0 v0 e0 ≠ 0 := by
      by_contra h; push Not at h
      exact one_ne_zero (hω_nondeg_e 1 0 fun v => by simp [h v]).1
    obtain ⟨v0, hv0⟩ := hv0_ex
    obtain ⟨a, ha_def⟩ : ∃ a : P9Pt, a = (p81Omega0 v0 e0)⁻¹ • v0 := ⟨_, rfl⟩
    have ha0 : p81Omega0 a e0 = 1 := by rw [ha_def, hω_smul_l, inv_mul_cancel₀ hv0]
    let r := p81Omega0 a e1
    have hv1_ex : ∃ v1 : P9Pt, p81Omega0 v1 e1 - r * p81Omega0 v1 e0 ≠ 0 := by
      by_contra h; push Not at h
      exact one_ne_zero (hω_nondeg_e (-r) 1 fun v => by linear_combination h v).2
    obtain ⟨v1, hv1⟩ := hv1_ex
    obtain ⟨b, hb_def⟩ : ∃ b : P9Pt,
        b = (p81Omega0 v1 e1 - r * p81Omega0 v1 e0)⁻¹ • (v1 - p81Omega0 v1 e0 • a) := ⟨_, rfl⟩
    have hb0 : p81Omega0 b e0 = 0 := by
      rw [hb_def, hω_smul_l, hω_sub_l, hω_smul_l, ha0]; ring
    have hb1 : p81Omega0 b e1 = 1 := by
      rw [hb_def, hω_smul_l, hω_sub_l, hω_smul_l]
      have : p81Omega0 v1 e1 - p81Omega0 v1 e0 * p81Omega0 a e1 =
          p81Omega0 v1 e1 - r * p81Omega0 v1 e0 := by dsimp only [r]; ring
      rw [this, inv_mul_cancel₀ hv1]
    obtain ⟨u0, hu0_def⟩ : ∃ u0 : P9Pt, u0 = a - r • b := ⟨_, rfl⟩
    have hu00 : p81Omega0 u0 e0 = 1 := by
      rw [hu0_def, hω_sub_l, hω_smul_l, ha0, hb0]; ring
    have hu01 : p81Omega0 u0 e1 = 0 := by
      rw [hu0_def, hω_sub_l, hω_smul_l, hb1]; dsimp only [r]; ring
    obtain ⟨g1, hg1_def⟩ : ∃ g1 : P9Pt, g1 = b - p81Omega0 u0 b • e0 := ⟨_, rfl⟩
    have he00 : p81Omega0 e0 e0 = 0 := p81Omega0_self e0
    have he01 : p81Omega0 e0 e1 = 0 := hE_iso x0 hx0W0 0 (Metric.mem_ball_self hδ0_pos)
    have hg01 : p81Omega0 u0 g1 = 0 := by
      rw [hg1_def, hω_sub_r, hω_smul_r, hu00]; ring
    refine ⟨![u0, g1], ?_, ?_⟩
    · intro k l; fin_cases k <;> fin_cases l
      · change p81Omega0 u0 e0 = 1; exact hu00
      · change p81Omega0 u0 e1 = 0; exact hu01
      · change p81Omega0 g1 e0 = 0
        rw [hg1_def, hω_sub_l, hω_smul_l, hb0, he00]; ring
      · change p81Omega0 g1 e1 = 1
        rw [hg1_def, hω_sub_l, hω_smul_l, hb1, he01]; ring
    · intro k l; fin_cases k <;> fin_cases l
      · exact p81Omega0_self u0
      · exact hg01
      · change p81Omega0 g1 u0 = 0
        rw [p81Omega0_alt, hg01, neg_zero]
      · exact p81Omega0_self g1
  obtain ⟨g_const, hg_pair, hg_iso⟩ := hg_ex
  let Pmat : MPt × H3ModQ → Matrix (Fin 2) (Fin 2) ℂ := fun p k l =>
    p81Omega0 (g_const k) (E_vec l p)
  have hPmat_an : ∀ k l : Fin 2, AnalyticOnNhd ℂ (fun p => Pmat p k l)
      (W0 ×ˢ Metric.ball (0 : H3ModQ) δ0) := by
    intro k l p hp
    have hE_coord (m : Fin 5) : AnalyticAt ℂ (fun z => E_vec l z m) p :=
      AnalyticAt.comp (g := p9Proj m) ((p9Proj m).analyticAt _) (hE_an l p hp)
    dsimp only [Pmat, p81Omega0]
    exact (((analyticAt_const.mul (hE_coord 1)).sub ((hE_coord 2).mul analyticAt_const)).add
      ((analyticAt_const.mul (hE_coord 4)).sub ((hE_coord 3).mul analyticAt_const)))
  have hPdet0 : (Pmat (x0, 0)).det = 1 := by
    have h1 : Pmat (x0, 0) = 1 := by
      ext k l; simpa [Pmat, Matrix.one_apply] using hg_pair k l
    rw [h1, Matrix.det_one]
  have hPdet_open : {p : MPt × H3ModQ | p.1 ∈ W0 ∧ p.2 ∈ Metric.ball (0 : H3ModQ) δ0 ∧
      (Pmat p).det ≠ 0} ∈ 𝓝 (x0, (0 : H3ModQ)) := by
    have hAnDet : AnalyticAt ℂ (fun p => (Pmat p).det) (x0, 0) :=
      h4b1_analyticAt_det Pmat (x0, 0) fun k l => hPmat_an k l (x0, 0) ⟨hx0W0, Metric.mem_ball_self hδ0_pos⟩
    exact Filter.inter_mem
      (continuous_fst.continuousAt.preimage_mem_nhds (hOW0.mem_nhds hx0W0))
      (Filter.inter_mem
        (continuous_snd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ0_pos)))
        (hAnDet.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [hPdet0]; exact one_ne_zero))))
  obtain ⟨δ1, hδ1_pos, hδ1_sub⟩ := Metric.mem_nhds_iff.mp hPdet_open
  let W1 : Set MPt := Metric.ball x0 δ1 ∩ W0
  have hOW1 : IsOpen W1 := Metric.isOpen_ball.inter hOW0
  have hx0W1 : x0 ∈ W1 := ⟨Metric.mem_ball_self hδ1_pos, hx0W0⟩
  have hW1_sub : ∀ p ∈ W1 ×ˢ Metric.ball (0 : H3ModQ) δ1,
      p.1 ∈ W0 ∧ p.2 ∈ Metric.ball (0 : H3ModQ) δ0 ∧ (Pmat p).det ≠ 0 := by
    intro p hp
    have hmem : p ∈ Metric.ball (x0, (0 : H3ModQ)) δ1 := by
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp.1.1 hp.2
    exact hδ1_sub hmem
  let F_raw : Fin 2 → MPt × H3ModQ → P9Pt := fun k p =>
    ∑ m : Fin 2, ((Pmat p).det⁻¹ * (Pmat p).adjugate k m) • g_const m
  let F_vec : Fin 2 → MPt × H3ModQ → P9Pt := fun k p =>
    ![-(Qi p 2 * F_raw k p 1 + Qi p 3 * F_raw k p 4),
      F_raw k p 1, F_raw k p 2, F_raw k p 3, F_raw k p 4]
  have hF_an : ∀ k : Fin 2, AnalyticOnNhd ℂ (F_vec k) (W1 ×ˢ Metric.ball (0 : H3ModQ) δ1) := by
    intro k p hp
    have hsub := hW1_sub p hp
    have hMatAt : ∀ a b, AnalyticAt ℂ (fun z => Pmat z a b) p := fun a b =>
      hPmat_an a b p ⟨hsub.1, hsub.2.1⟩
    have hDetAn := h4b1_analyticAt_det Pmat p hMatAt
    have hFraw_coord (j : Fin 5) : AnalyticAt ℂ (fun z => F_raw k z j) p := by
      have heq : (fun z => F_raw k z j) =
          fun z => ∑ m : Fin 2, ((Pmat z).det⁻¹ * (Pmat z).adjugate k m) * g_const m j := by
        funext z; simp [F_raw]
      rw [heq]
      exact h4b1_analyticAt_sum Finset.univ _ p fun m _ =>
        ((hDetAn.inv hsub.2.2).mul (h4b1_analyticAt_adjugate Pmat p hMatAt k m)).mul analyticAt_const
    have hQi_coord (j : Fin 5) : AnalyticAt ℂ (fun z => Qi z j) p :=
      AnalyticAt.comp (g := p9Proj j) ((p9Proj j).analyticAt _) (hQiAn p ⟨hsub.1, hsub.2.1⟩)
    refine h4b1_analyticAt_pi_fin fun j => ?_
    fin_cases j
    · exact (((hQi_coord 2).mul (hFraw_coord 1)).add ((hQi_coord 3).mul (hFraw_coord 4))).neg
    · exact hFraw_coord 1
    · exact hFraw_coord 2
    · exact hFraw_coord 3
    · exact hFraw_coord 4
  have hF_leg : ∀ k p, p81ContactForm (Qi p) (F_vec k p) = 0 := fun k p => by
    simp [p81ContactForm, F_vec]
  have hF_omega_E : ∀ p ∈ W1 ×ˢ Metric.ball (0 : H3ModQ) δ1, ∀ k l : Fin 2,
      p81Omega0 (F_vec k p) (E_vec l p) = if k = l then 1 else 0 := by
    intro p hp k l
    have hdet := (hW1_sub p hp).2.2
    have h0 : p81Omega0 (F_vec k p) (E_vec l p) = p81Omega0 (F_raw k p) (E_vec l p) := by
      simp [p81Omega0, F_vec]
    rw [h0]
    have hsum : p81Omega0 (F_raw k p) (E_vec l p) =
        ∑ m : Fin 2, ((Pmat p).det⁻¹ * (Pmat p).adjugate k m) * Pmat p m l := by
      dsimp only [F_raw, Pmat, p81Omega0]
      simp [Fin.sum_univ_two]; ring
    rw [hsum]
    have hmul : ((Pmat p).det⁻¹ • (Pmat p).adjugate) * Pmat p = 1 := by
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    have hkl := congrFun (congrFun hmul k) l
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] using hkl
  have hF_iso : ∀ p, ∀ k l : Fin 2, p81Omega0 (F_vec k p) (F_vec l p) = 0 := by
    intro p k l
    have h0 : p81Omega0 (F_vec k p) (F_vec l p) = p81Omega0 (F_raw k p) (F_raw l p) := by
      simp [p81Omega0, F_vec]
    rw [h0]
    dsimp only [F_raw]
    have h1 := hg_iso 0 1
    have h2 := hg_iso 1 0
    unfold p81Omega0 at h1 h2 ⊢
    simp [Fin.sum_univ_two]
    linear_combination
      ((Pmat p).det⁻¹ * (Pmat p).adjugate k 0) * ((Pmat p).det⁻¹ * (Pmat p).adjugate l 1) * h1 +
      ((Pmat p).det⁻¹ * (Pmat p).adjugate k 1) * ((Pmat p).det⁻¹ * (Pmat p).adjugate l 0) * h2
  let projQ : P9Pt →L[ℂ] H3ModQ :=
    (p9Proj 1).smulRight (Pi.single 0 (1 : ℂ) : H3ModQ) +
    (p9Proj 4).smulRight (Pi.single 1 (1 : ℂ) : H3ModQ)
  have hprojQ_apply : ∀ y : P9Pt, projQ y = ![y 1, y 4] := fun y => by
    ext m; fin_cases m <;> simp [projQ]
  have hprojQ_norm : ∀ y : P9Pt, ‖projQ y‖ ≤ ‖y‖ := fun y => by
    rw [hprojQ_apply, pi_norm_le_iff_of_nonneg (norm_nonneg y)]
    intro m; fin_cases m
    · simpa using norm_le_pi_norm y 1
    · simpa using norm_le_pi_norm y 4
  let Ψ0 : MPt × P9Pt → P9Pt := fun p =>
    let q := projQ p.2
    Qi (p.1, q) + p.2 0 • (Pi.single 0 (1 : ℂ) : P9Pt) +
      p.2 2 • F_vec 0 (p.1, q) + p.2 3 • F_vec 1 (p.1, q)
  have hΨ0An : AnalyticOnNhd ℂ Ψ0 (W1 ×ˢ Metric.ball (0 : P9Pt) δ1) := by
    intro p hp
    have hq_ball : projQ p.2 ∈ Metric.ball (0 : H3ModQ) δ1 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (hprojQ_norm p.2).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hp.2)
    have hsub := hW1_sub (p.1, projQ p.2) ⟨hp.1, hq_ball⟩
    have hArg : AnalyticAt ℂ (fun z : MPt × P9Pt => (z.1, projQ z.2)) p :=
      analyticAt_fst.prod ((projQ.analyticAt p.2).comp analyticAt_snd)
    have hyc (j : Fin 5) : AnalyticAt ℂ (fun z : MPt × P9Pt => z.2 j) p :=
      ((p9Proj j).analyticAt p.2).comp analyticAt_snd
    have hQcomp : AnalyticAt ℂ (fun z : MPt × P9Pt => Qi (z.1, projQ z.2)) p :=
      AnalyticAt.comp (g := Qi) (hQiAn _ ⟨hsub.1, hsub.2.1⟩) hArg
    have hF0comp : AnalyticAt ℂ (fun z : MPt × P9Pt => F_vec 0 (z.1, projQ z.2)) p :=
      AnalyticAt.comp (g := F_vec 0) (hF_an 0 _ ⟨hp.1, hq_ball⟩) hArg
    have hF1comp : AnalyticAt ℂ (fun z : MPt × P9Pt => F_vec 1 (z.1, projQ z.2)) p :=
      AnalyticAt.comp (g := F_vec 1) (hF_an 1 _ ⟨hp.1, hq_ball⟩) hArg
    exact ((hQcomp.add ((hyc 0).smul analyticAt_const)).add ((hyc 2).smul hF0comp)).add
      ((hyc 3).smul hF1comp)
  have hΨ0_inU_nhd : {p : MPt × P9Pt | p.1 ∈ W1 ∧ p.2 ∈ Metric.ball (0 : P9Pt) δ1 ∧ Ψ0 p ∈ U_chart} ∈
      𝓝 (x0, (0 : P9Pt)) := by
    have h0U : Ψ0 (x0, 0) ∈ U_chart := by
      have h0q : projQ 0 = 0 := map_zero projQ
      simpa [Ψ0, h0q] using hQi_inU x0 hx0W0 0 (Metric.mem_ball_self hδ0_pos)
    exact Filter.inter_mem
      (continuous_fst.continuousAt.preimage_mem_nhds (hOW1.mem_nhds hx0W1))
      (Filter.inter_mem
        (continuous_snd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ1_pos)))
        ((hΨ0An (x0, 0) ⟨hx0W1, Metric.mem_ball_self hδ1_pos⟩).continuousAt.preimage_mem_nhds
          (hOU_chart.mem_nhds h0U)))
  obtain ⟨R2, hR2_pos, hR2_sub⟩ := Metric.mem_nhds_iff.mp hΨ0_inU_nhd
  let W2 : Set MPt := Metric.ball x0 R2 ∩ W1
  have hOW2 : IsOpen W2 := Metric.isOpen_ball.inter hOW1
  have hx0W2 : x0 ∈ W2 := ⟨Metric.mem_ball_self hR2_pos, hx0W1⟩
  have hW2_prop : ∀ p ∈ W2 ×ˢ Metric.ball (0 : P9Pt) R2,
      p.1 ∈ W1 ∧ p.2 ∈ Metric.ball (0 : P9Pt) δ1 ∧ Ψ0 p ∈ U_chart := by
    intro p hp
    have hmem : p ∈ Metric.ball (x0, (0 : P9Pt)) R2 := by
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp.1.1 hp.2
    exact hR2_sub hmem
  have hembedQ_proj : ∀ q : H3ModQ, projQ (h4b1EmbedQ q) = q := fun q => by
    rw [hprojQ_apply]; ext m; fin_cases m <;> simp [h4b1EmbedQ]
  have hΨ0_embedQ : ∀ x q, Ψ0 (x, h4b1EmbedQ q) = Qi (x, q) := fun x q => by
    dsimp only [Ψ0]; rw [hembedQ_proj]; simp [h4b1EmbedQ]
  have hΨ0_fd_embedQ : ∀ x ∈ W2, ∀ q : H3ModQ, h4b1EmbedQ q ∈ Metric.ball (0 : P9Pt) R2 →
      ∀ v : P9Pt, fderiv ℂ (fun y => Ψ0 (x, y)) (h4b1EmbedQ q) v =
        v 0 • Pi.single 0 (1 : ℂ) + v 1 • E_vec 0 (x, q) + v 2 • F_vec 0 (x, q) +
          v 3 • F_vec 1 (x, q) + v 4 • E_vec 1 (x, q) := by
    intro x hx q hqR2 v
    have hsub := hW2_prop (x, h4b1EmbedQ q) ⟨hx, hqR2⟩
    have hq_d1 : q ∈ Metric.ball (0 : H3ModQ) δ1 := by
      rw [← hembedQ_proj q, Metric.mem_ball, dist_zero_right]
      exact (hprojQ_norm (h4b1EmbedQ q)).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hsub.2.1)
    have hsub1 := hW1_sub (x, q) ⟨hsub.1, hq_d1⟩
    let Lq : P9Pt →L[ℂ] P9Pt := (fderiv ℂ (fun q' => Qi (x, q')) q).comp projQ
    have h1 : HasFDerivAt (fun y => Qi (x, projQ y)) Lq (h4b1EmbedQ q) := by
      have hQd : DifferentiableAt ℂ (fun q' => Qi (x, q')) q :=
        (hQiAn (x, q) ⟨hsub1.1, hsub1.2.1⟩).differentiableAt.comp q
          ((differentiableAt_const x).prodMk differentiableAt_id)
      have hQd' : HasFDerivAt (fun q' => Qi (x, q')) (fderiv ℂ (fun q' => Qi (x, q')) q) (projQ (h4b1EmbedQ q)) := by
        rw [hembedQ_proj]; exact hQd.hasFDerivAt
      exact hQd'.comp (h4b1EmbedQ q) projQ.hasFDerivAt
    have h2 : HasFDerivAt (fun y : P9Pt => y 0 • (Pi.single 0 (1 : ℂ) : P9Pt))
        ((p9Proj 0).smulRight (Pi.single 0 (1 : ℂ) : P9Pt)) (h4b1EmbedQ q) :=
      ((p9Proj 0).smulRight (Pi.single 0 (1 : ℂ) : P9Pt)).hasFDerivAt
    have h3 : HasFDerivAt (fun y : P9Pt => y 2 • F_vec 0 (x, projQ y))
        ((p9Proj 2).smulRight (F_vec 0 (x, q))) (h4b1EmbedQ q) := by
      have hF_at : DifferentiableAt ℂ (F_vec 0) (x, projQ (h4b1EmbedQ q)) := by
        rw [hembedQ_proj]; exact (hF_an 0 (x, q) ⟨hsub.1, hq_d1⟩).differentiableAt
      have hFd : DifferentiableAt ℂ (fun y => F_vec 0 (x, projQ y)) (h4b1EmbedQ q) :=
        h4b1_diff_comp ((differentiableAt_const x).prodMk projQ.differentiableAt) hF_at
      have hsm := ((p9Proj 2).hasFDerivAt (x := h4b1EmbedQ q)).smul hFd.hasFDerivAt
      have heq0 : h4b1EmbedQ q 2 = 0 := rfl
      refine hsm.congr_fderiv ?_
      ext u; simp [heq0, hembedQ_proj]
    have h4 : HasFDerivAt (fun y : P9Pt => y 3 • F_vec 1 (x, projQ y))
        ((p9Proj 3).smulRight (F_vec 1 (x, q))) (h4b1EmbedQ q) := by
      have hF_at : DifferentiableAt ℂ (F_vec 1) (x, projQ (h4b1EmbedQ q)) := by
        rw [hembedQ_proj]; exact (hF_an 1 (x, q) ⟨hsub.1, hq_d1⟩).differentiableAt
      have hFd : DifferentiableAt ℂ (fun y => F_vec 1 (x, projQ y)) (h4b1EmbedQ q) :=
        h4b1_diff_comp ((differentiableAt_const x).prodMk projQ.differentiableAt) hF_at
      have hsm := ((p9Proj 3).hasFDerivAt (x := h4b1EmbedQ q)).smul hFd.hasFDerivAt
      have heq0 : h4b1EmbedQ q 3 = 0 := rfl
      refine hsm.congr_fderiv ?_
      ext u; simp [heq0, hembedQ_proj]
    have htot := ((h1.add h2).add h3).add h4
    have hEqΨ0 : (fun y => Ψ0 (x, y)) =
        (((fun y => Qi (x, projQ y)) + fun y : P9Pt => y 0 • (Pi.single 0 (1 : ℂ) : P9Pt)) +
          fun y : P9Pt => y 2 • F_vec 0 (x, projQ y)) +
          fun y : P9Pt => y 3 • F_vec 1 (x, projQ y) := rfl
    rw [hEqΨ0, htot.fderiv]
    have hLqv : Lq v = v 1 • E_vec 0 (x, q) + v 4 • E_vec 1 (x, q) := by
      have hdecomp : projQ v = v 1 • Pi.single 0 (1 : ℂ) + v 4 • Pi.single 1 (1 : ℂ) := by
        rw [hprojQ_apply]; ext m; fin_cases m <;> simp
      dsimp only [Lq, ContinuousLinearMap.comp_apply]
      rw [hdecomp, map_add, map_smul, map_smul,
        ← hE_eq_fderiv x hsub1.1 q hsub1.2.1 0, ← hE_eq_fderiv x hsub1.1 q hsub1.2.1 1]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      finProj_apply, hLqv]
    abel
  let β1 : MPt × P9Pt → (P9Pt →L[ℂ] ℂ) := fun p =>
    (p81ContactFormCLM (Ψ0 p)).comp ((fderiv ℂ Ψ0 p).comp (ContinuousLinearMap.inr ℂ MPt P9Pt))
  have hβ1_eq : ∀ x ∈ W2, ∀ y ∈ Metric.ball (0 : P9Pt) R2,
      β1 (x, y) = pullForm p81ContactFormCLM (fun y' => Ψ0 (x, y')) y := by
    intro x hx y hy
    have hsub := hW2_prop (x, y) ⟨hx, hy⟩
    have hcomp : HasFDerivAt (fun y' => Ψ0 (x, y'))
        ((fderiv ℂ Ψ0 (x, y)).comp (ContinuousLinearMap.inr ℂ MPt P9Pt)) y :=
      (hΨ0An (x, y) ⟨hsub.1, hsub.2.1⟩).differentiableAt.hasFDerivAt.comp y
        ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
    dsimp only [β1, pullForm]
    rw [hcomp.fderiv]
  have hβ1An : AnalyticOnNhd ℂ β1 (W2 ×ˢ Metric.ball (0 : P9Pt) R2) := by
    intro p hp
    have hsub := hW2_prop p hp
    have h1 : AnalyticAt ℂ (fun z => p81ContactFormCLM (Ψ0 z)) p :=
      h4b1_an_comp (hΨ0An p ⟨hsub.1, hsub.2.1⟩) (p81ContactFormCLM_analyticOnNhd (Ψ0 p) trivial)
    have hfd := hΨ0An.fderiv p ⟨hsub.1, hsub.2.1⟩
    have hEq : β1 = fun z =>
        ∑ k : Fin 5, (∑ j : Fin 5,
          p81ContactFormCLM (Ψ0 z) (Pi.single j 1) *
            fderiv ℂ Ψ0 z ((0 : MPt), Pi.single k 1) j) • p9Proj k := by
      funext z; ext v
      have hv : v = ∑ k : Fin 5, v k • (Pi.single k (1 : ℂ) : P9Pt) := by
        ext m; simp [Finset.sum_apply, Pi.single_apply]
      have hw : ∀ w : P9Pt, w = ∑ j : Fin 5, w j • (Pi.single j (1 : ℂ) : P9Pt) := fun w => by
        ext m; simp [Finset.sum_apply, Pi.single_apply]
      calc β1 z v
          = p81ContactFormCLM (Ψ0 z) (fderiv ℂ Ψ0 z (0, ∑ k : Fin 5, v k • (Pi.single k (1 : ℂ) : P9Pt))) := by
              conv_lhs => rw [hv]
              rfl
        _ = ∑ k : Fin 5, v k * p81ContactFormCLM (Ψ0 z) (fderiv ℂ Ψ0 z ((0 : MPt), Pi.single k 1)) := by
              have h0 : ((0 : MPt), ∑ k : Fin 5, v k • (Pi.single k (1 : ℂ) : P9Pt)) =
                  ∑ k : Fin 5, v k • ((0 : MPt), (Pi.single k (1 : ℂ) : P9Pt)) :=
                Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
              rw [h0, map_sum, map_sum]
              exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, smul_eq_mul]
        _ = ∑ k : Fin 5, (∑ j : Fin 5, p81ContactFormCLM (Ψ0 z) (Pi.single j 1) *
              fderiv ℂ Ψ0 z ((0 : MPt), Pi.single k 1) j) * v k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              conv_lhs => rw [hw (fderiv ℂ Ψ0 z ((0 : MPt), Pi.single k 1))]
              simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ k : Fin 5, (∑ j : Fin 5, p81ContactFormCLM (Ψ0 z) (Pi.single j 1) *
              fderiv ℂ Ψ0 z ((0 : MPt), Pi.single k 1) j) • p9Proj k) v := by simp
    rw [hEq]
    refine h4b1_analyticAt_sum Finset.univ _ p fun k _ => ?_
    have hInner : AnalyticAt ℂ (fun z => ∑ j : Fin 5,
        p81ContactFormCLM (Ψ0 z) (Pi.single j 1) *
          fderiv ℂ Ψ0 z ((0 : MPt), Pi.single k 1) j) p :=
      h4b1_analyticAt_sum Finset.univ _ p fun j _ =>
        (h4b1_an_clm_eval h1 (Pi.single j (1 : ℂ) : P9Pt)).mul
          (h4b1_an_comp (h4b1_an_clm_eval hfd ((0 : MPt), Pi.single k (1 : ℂ))) ((p9Proj j).analyticAt _))
    exact hInner.smul analyticAt_const
  have hβ1_embedQ : ∀ x ∈ W2, ∀ q : H3ModQ, h4b1EmbedQ q ∈ Metric.ball (0 : P9Pt) R2 →
      β1 (x, h4b1EmbedQ q) = p81ContactFormCLM (h4b1EmbedQ q) := by
    intro x hx q hqR2
    have hsub := hW2_prop (x, h4b1EmbedQ q) ⟨hx, hqR2⟩
    have hq_d1 : q ∈ Metric.ball (0 : H3ModQ) δ1 := by
      rw [← hembedQ_proj q, Metric.mem_ball, dist_zero_right]
      exact (hprojQ_norm (h4b1EmbedQ q)).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hsub.2.1)
    have hsub1 := hW1_sub (x, q) ⟨hsub.1, hq_d1⟩
    rw [hβ1_eq x hx (h4b1EmbedQ q) hqR2]
    ext v
    rw [pullForm_apply, hΨ0_embedQ, hΨ0_fd_embedQ x hx q hqR2 v, p81ContactFormCLM_apply]
    have hlegE0 := hE_leg x hsub1.1 q hsub1.2.1 0
    have hlegE1 := hE_leg x hsub1.1 q hsub1.2.1 1
    have hlegF0 := hF_leg 0 (x, q)
    have hlegF1 := hF_leg 1 (x, q)
    have hle0 : p81ContactForm (Qi (x, q)) (Pi.single 0 (1 : ℂ)) = 1 := by
      simp [p81ContactForm]
    have hlin : ∀ u₁ u₂, p81ContactForm (Qi (x, q)) (u₁ + u₂) =
        p81ContactForm (Qi (x, q)) u₁ + p81ContactForm (Qi (x, q)) u₂ := fun u₁ u₂ => by
      simp [← p81ContactFormCLM_apply]
    have hsm : ∀ c u, p81ContactForm (Qi (x, q)) (c • u) = c * p81ContactForm (Qi (x, q)) u := fun c u => by
      simp [← p81ContactFormCLM_apply]
    repeat rw [hlin]
    repeat rw [hsm]
    dsimp only [E_vec]
    rw [hle0, hlegE0, hlegE1, hlegF0, hlegF1]
    simp [p81ContactForm, h4b1EmbedQ]
  have hβ1_d0 : ∀ x ∈ W2, ∀ v w : P9Pt,
      formDeriv (fun y => β1 (x, y)) 0 v w = p81Omega0 v w := by
    intro x hx v w
    have h0R2 : (0 : P9Pt) ∈ Metric.ball (0 : P9Pt) R2 := Metric.mem_ball_self hR2_pos
    have hEqEv : (fun y => β1 (x, y)) =ᶠ[𝓝 (0 : P9Pt)]
        pullForm p81ContactFormCLM (fun y => Ψ0 (x, y)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0R2] with y hy
      exact hβ1_eq x hx y hy
    have hfdEq : formDeriv (fun y => β1 (x, y)) 0 v w =
        formDeriv (pullForm p81ContactFormCLM (fun y => Ψ0 (x, y))) 0 v w := by
      unfold formDeriv; rw [hEqEv.fderiv_eq]
    rw [hfdEq]
    have hsub := hW2_prop (x, 0) ⟨hx, h0R2⟩
    have hΨx_an : AnalyticAt ℂ (fun y => Ψ0 (x, y)) 0 :=
      h4b1_an_comp (analyticAt_const.prod analyticAt_id) (hΨ0An (x, 0) ⟨hsub.1, hsub.2.1⟩)
    rw [formDeriv_pullForm hΨx_an (p81ContactFormCLM_analyticOnNhd _ trivial) v w,
      formDeriv_p81ContactFormCLM]
    rw [h4b1EmbedQ_zero, hΨ0_fd_embedQ x hx 0 (by rw [← h4b1EmbedQ_zero]; exact h0R2) v,
      hΨ0_fd_embedQ x hx 0 (by rw [← h4b1EmbedQ_zero]; exact h0R2) w]
    have hsub1 := hW1_sub (x, 0) ⟨hsub.1, Metric.mem_ball_self hδ1_pos⟩
    have hFE00 := hF_omega_E (x, 0) ⟨hsub.1, Metric.mem_ball_self hδ1_pos⟩ 0 0
    have hFE01 := hF_omega_E (x, 0) ⟨hsub.1, Metric.mem_ball_self hδ1_pos⟩ 0 1
    have hFE10 := hF_omega_E (x, 0) ⟨hsub.1, Metric.mem_ball_self hδ1_pos⟩ 1 0
    have hFE11 := hF_omega_E (x, 0) ⟨hsub.1, Metric.mem_ball_self hδ1_pos⟩ 1 1
    have hEE01 := hE_iso x hsub1.1 0 hsub1.2.1
    have hFF01 := hF_iso (x, 0) 0 1
    simp only [↓reduceIte, zero_ne_one, one_ne_zero] at hFE00 hFE01 hFE10 hFE11
    unfold p81Omega0 at hFE00 hFE01 hFE10 hFE11 hEE01 hFF01 ⊢
    dsimp only [E_vec] at hFE00 hFE01 hFE10 hFE11 ⊢
    simp
    linear_combination
      (v 2 * w 1 - w 2 * v 1) * hFE00 + (v 2 * w 4 - w 2 * v 4) * hFE01 +
      (v 3 * w 1 - w 3 * v 1) * hFE10 + (v 3 * w 4 - w 3 * v 4) * hFE11 +
      (v 1 * w 4 - w 1 * v 4) * hEE01 + (v 2 * w 3 - w 2 * v 3) * hFF01
  have hLy_ex : ∃ L_y : P9Pt ≃L[ℂ] P9Pt,
      fderiv ℂ (fun y => Ψ0 (x0, y)) 0 = L_y.toContinuousLinearMap := by
    have h0R2 : h4b1EmbedQ 0 ∈ Metric.ball (0 : P9Pt) R2 := by
      rw [← h4b1EmbedQ_zero]; exact Metric.mem_ball_self hR2_pos
    let fwd_lin : P9Pt →ₗ[ℂ] P9Pt :=
      { toFun := fun v => v 0 • Pi.single 0 (1 : ℂ) + v 1 • E_vec 0 (x0, 0) +
          v 2 • F_vec 0 (x0, 0) + v 3 • F_vec 1 (x0, 0) + v 4 • E_vec 1 (x0, 0)
        map_add' := fun u v => by ext m; simp [add_smul]; ring
        map_smul' := fun c v => by ext m; simp [mul_smul]; ring }
    let bwd_lin : P9Pt →ₗ[ℂ] P9Pt :=
      { toFun := fun u => ![p81ContactForm (Qi (x0, 0)) u, p81Omega0 (F_vec 0 (x0, 0)) u,
          p81Omega0 u (E_vec 0 (x0, 0)), p81Omega0 u (E_vec 1 (x0, 0)), p81Omega0 (F_vec 1 (x0, 0)) u]
        map_add' := fun u v => by
          ext m; fin_cases m <;>
            simp only [Pi.add_apply, p81ContactForm_add, p81Omega0_add_l, p81Omega0_add_r] <;> rfl
        map_smul' := fun c u => by
          ext m; fin_cases m <;>
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              p81ContactForm_smul, p81Omega0_smul_l, p81Omega0_smul_r] <;> rfl }
    have hLeft : ∀ v : P9Pt, bwd_lin (fwd_lin v) = v := by
      intro v
      have hFE00 := hF_omega_E (x0, 0) ⟨hx0W1, Metric.mem_ball_self hδ1_pos⟩ 0 0
      have hFE01 := hF_omega_E (x0, 0) ⟨hx0W1, Metric.mem_ball_self hδ1_pos⟩ 0 1
      have hFE10 := hF_omega_E (x0, 0) ⟨hx0W1, Metric.mem_ball_self hδ1_pos⟩ 1 0
      have hFE11 := hF_omega_E (x0, 0) ⟨hx0W1, Metric.mem_ball_self hδ1_pos⟩ 1 1
      have hEE01 : p81Omega0 (E_vec 0 (x0, 0)) (E_vec 1 (x0, 0)) = 0 :=
        hE_iso x0 hx0W0 0 (Metric.mem_ball_self hδ0_pos)
      have hFF01 := hF_iso (x0, 0) 0 1
      have hlegE0 : p81ContactForm (Qi (x0, 0)) (E_vec 0 (x0, 0)) = 0 :=
        hE_leg x0 hx0W0 0 (Metric.mem_ball_self hδ0_pos) 0
      have hlegE1 : p81ContactForm (Qi (x0, 0)) (E_vec 1 (x0, 0)) = 0 :=
        hE_leg x0 hx0W0 0 (Metric.mem_ball_self hδ0_pos) 1
      have hlegF0 := hF_leg 0 (x0, 0)
      have hlegF1 := hF_leg 1 (x0, 0)
      have hle0 : p81ContactForm (Qi (x0, 0)) (Pi.single 0 (1 : ℂ)) = 1 := by simp [p81ContactForm]
      simp only [↓reduceIte, zero_ne_one, one_ne_zero] at hFE00 hFE01 hFE10 hFE11
      ext m; fin_cases m
      · change p81ContactForm (Qi (x0, 0)) (v 0 • Pi.single 0 (1 : ℂ) + v 1 • E_vec 0 (x0, 0) +
          v 2 • F_vec 0 (x0, 0) + v 3 • F_vec 1 (x0, 0) + v 4 • E_vec 1 (x0, 0)) = v 0
        repeat rw [p81ContactForm_add]
        repeat rw [p81ContactForm_smul]
        rw [hle0, hlegE0, hlegE1, hlegF0, hlegF1]
        simp only [mul_one, mul_zero, add_zero]
      · change p81Omega0 (F_vec 0 (x0, 0)) (v 0 • Pi.single 0 (1 : ℂ) + v 1 • E_vec 0 (x0, 0) +
          v 2 • F_vec 0 (x0, 0) + v 3 • F_vec 1 (x0, 0) + v 4 • E_vec 1 (x0, 0)) = v 1
        repeat rw [p81Omega0_add_r]
        repeat rw [p81Omega0_smul_r]
        rw [p81Omega0_e0_r, hFE00, p81Omega0_self, hFF01, hFE01]
        simp only [mul_one, mul_zero, add_zero, zero_add]
      · change p81Omega0 (v 0 • Pi.single 0 (1 : ℂ) + v 1 • E_vec 0 (x0, 0) +
          v 2 • F_vec 0 (x0, 0) + v 3 • F_vec 1 (x0, 0) + v 4 • E_vec 1 (x0, 0)) (E_vec 0 (x0, 0)) = v 2
        repeat rw [p81Omega0_add_l]
        repeat rw [p81Omega0_smul_l]
        rw [p81Omega0_e0_l, p81Omega0_self, hFE00, hFE10, p81Omega0_alt (E_vec 1 (x0, 0)), hEE01, neg_zero]
        simp only [mul_one, mul_zero, add_zero, zero_add]
      · change p81Omega0 (v 0 • Pi.single 0 (1 : ℂ) + v 1 • E_vec 0 (x0, 0) +
          v 2 • F_vec 0 (x0, 0) + v 3 • F_vec 1 (x0, 0) + v 4 • E_vec 1 (x0, 0)) (E_vec 1 (x0, 0)) = v 3
        repeat rw [p81Omega0_add_l]
        repeat rw [p81Omega0_smul_l]
        rw [p81Omega0_e0_l, hEE01, hFE01, hFE11, p81Omega0_self]
        simp only [mul_one, mul_zero, add_zero, zero_add]
      · change p81Omega0 (F_vec 1 (x0, 0)) (v 0 • Pi.single 0 (1 : ℂ) + v 1 • E_vec 0 (x0, 0) +
          v 2 • F_vec 0 (x0, 0) + v 3 • F_vec 1 (x0, 0) + v 4 • E_vec 1 (x0, 0)) = v 4
        repeat rw [p81Omega0_add_r]
        repeat rw [p81Omega0_smul_r]
        rw [p81Omega0_e0_r, hFE10, p81Omega0_alt (F_vec 1 (x0, 0)), hFF01, neg_zero, p81Omega0_self, hFE11]
        simp only [mul_one, mul_zero, add_zero, zero_add]
    have hRight : ∀ u : P9Pt, fwd_lin (bwd_lin u) = u := by
      have hInj : Function.Injective fwd_lin := fun x y hxy => by
        have := congrArg bwd_lin hxy; rwa [hLeft, hLeft] at this
      have hSurj : Function.Surjective fwd_lin := LinearMap.injective_iff_surjective.mp hInj
      intro u
      obtain ⟨v, rfl⟩ := hSurj u
      rw [hLeft]
    let L_y : P9Pt ≃L[ℂ] P9Pt :=
      (LinearEquiv.ofLinearMap fwd_lin bwd_lin (LinearMap.ext hRight) (LinearMap.ext hLeft)).toContinuousLinearEquiv
    refine ⟨L_y, ?_⟩
    ext v
    rw [h4b1EmbedQ_zero, hΨ0_fd_embedQ x0 hx0W2 0 h0R2 v]
    rfl
  obtain ⟨L_y, hLy⟩ := hLy_ex
  exact ⟨W2, R2, Ψ0, β1, L_y, hOW2, hx0W2, fun _ hx => hx.2.2, hR2_pos,
    fun p hp => hΨ0An p ⟨(hW2_prop p hp).1, (hW2_prop p hp).2.1⟩,
    fun p hp => (hW2_prop p hp).2.2, hΨ0_embedQ, hβ1An, hβ1_eq, hβ1_embedQ, hβ1_d0, hLy⟩

private lemma h4b1_part2_sky_straightening
    (hCpxFlow : T_6_1_uniform_complex_flow_v1)
    (hFlowUniq : T_4_1_flow_uniqueness)
    (hOsgood : T_holo_osgood)
    (Lam : ℂ) (ι : Type) (C : CalibratedAffineTuple ι)
    (hC : IsCalibratedAffineObject Lam C) (hDarb : h4IsDarbouxCalibratedAffine C) :
    ∃ W_sky : Set MPt, W_sky ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky ∧
      ∀ (x0 : MPt), x0 ∈ W_sky →
      ∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι),
        AtlasInChart C.O (C.Q x0 ab1 ab2 z0) i →
        ∃ (W_x : Set MPt) (V : Set H3ModQ) (rZ rTheta r_c : ℝ)
          (Phi_st PhiInv_st : MPt → H2ContactPt → H2ContactPt)
          (c_st : MPt → H2ContactPt → ℂ),
          IsOpen W_x ∧ x0 ∈ W_x ∧ W_x ⊆ W_sky ∧
          IsOpen V ∧ IsPreconnected V ∧ (![z0.1, z0.2] : H3ModQ) ∈ V ∧
          0 < rZ ∧ 0 < rTheta ∧ 0 < r_c ∧
          AnalyticOnNhd ℂ (fun p : MPt × H2ContactPt => Phi_st p.1 p.2)
            (W_x ×ˢ Metric.ball (0 : H2ContactPt) r_c) ∧
          AnalyticOnNhd ℂ (fun p : MPt × H2ContactPt => PhiInv_st p.1 p.2)
            (W_x ×ˢ Metric.ball (Phi_st x0 0) r_c) ∧
          AnalyticOnNhd ℂ (fun p : MPt × H2ContactPt => c_st p.1 p.2)
            (W_x ×ˢ Metric.ball (0 : H2ContactPt) r_c) ∧
          c_st x0 0 ≠ 0 ∧
          Phi_st x0 0 = p9ToH2Pt (atlasCoord C.phi (C.Q x0 ab1 ab2 z0) i) ∧
          (∀ x ∈ W_x, ∀ y ∈ Metric.ball (0 : H2ContactPt) r_c, ∀ v : H2ContactPt,
            h2Alpha (Phi_st x y) (fderiv ℂ (Phi_st x) y v) = c_st x y * h2Alpha y v) ∧
          (∀ᶠ p : MPt × H2ContactPt in 𝓝 (x0, (0 : H2ContactPt)),
            PhiInv_st p.1 (Phi_st p.1 p.2) = p.2) ∧
          (∀ᶠ p : MPt × H2ContactPt in 𝓝 (x0, Phi_st x0 0),
            Phi_st p.1 (PhiInv_st p.1 p.2) = p.2) ∧
          let a_z0_neg : H2ContactPt := (0, ![-z0.1, -z0.2], ![0, 0])
          let φ_st : MPt → F1PhasePt → F1PhasePt := fun x =>
            f1ContactSymplect
              (fun y => h2ToP9Pt (Phi_st x (h2ContactTrans a_z0_neg (p9ToH2Pt y))))
              (fun y => c_st x (h2ContactTrans a_z0_neg (p9ToH2Pt y)))
          (∀ q ∈ h3Tube V rZ rTheta, h2ContactTransPhase a_z0_neg q ∈ h2ConicTube 0 r_c) ∧
          (∀ x ∈ W_x, ∀ q ∈ V, AtlasInChart C.O (C.Q x ab1 ab2 (q 0, q 1)) i) ∧
          (∀ x ∈ W_x, AnalyticOnNhd ℂ (φ_st x) (h3Tube V rZ rTheta)) ∧
          (∀ x ∈ W_x, ∀ q ∈ h3Tube V rZ rTheta,
            φ_st x q ∈ f1ConicSector ∧ f1PhaseToContact (φ_st x q) ∈ C.U i) ∧
          (∀ x ∈ W_x, ∀ q ∈ h3Tube V rZ rTheta, ∀ c : ℂ, c ≠ 0 →
            φ_st x (q.1, c • q.2) = ((φ_st x q).1, c • (φ_st x q).2)) ∧
          (∀ x ∈ W_x, ∀ q ∈ h3Tube V rZ rTheta, ∀ v : F1PhasePt,
            ∑ a : Fin 3, (φ_st x q).2 a * (fderiv ℂ (φ_st x) q v).1 a =
              ∑ a : Fin 3, q.2 a * v.1 a) ∧
          (∀ x ∈ W_x, ∀ q ∈ h3Tube V rZ rTheta ∩ h3Lambda0Set,
            let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
            ∃ t' : ℂ, t' ≠ 0 ∧
              φ_st x q = f1ContactToPhase (atlasCoord C.phi (C.Q x ab1 ab2 q2) i) t') := by
  have hAtlas := hC.1.1
  obtain ⟨W_hol, hW_hol_nhds, hQ_hol⟩ := hC.1.2.2.1
  have hSky_ev := hC.1.2.2.2
  obtain ⟨W_sky, hW_sky_sub, hOW_sky, h0W_sky⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem hW_hol_nhds hSky_ev)
  refine ⟨W_sky, hOW_sky.mem_nhds h0W_sky, hOW_sky, ?_⟩
  intro x0 hx0 ab1 ab2 z0 i hi0
  have hHol_sky : ∀ a b, IsAtlasHolOn C.O C.phi (W_sky ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => C.Q y.1 a b y.2) := fun a b y hy =>
    hQ_hol a b y ⟨(hW_sky_sub hy.1).1, hy.2⟩
  obtain ⟨hOD_sky, hAn_sky⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas hOW_sky hHol_sky ab1 ab2 i
  let shiftQ : MPt × H3ModQ → MPt × (ℂ × ℂ) := fun p => (p.1, (z0.1 + p.2 0, z0.2 + p.2 1))
  have hShiftAn : ∀ p : MPt × H3ModQ, AnalyticAt ℂ shiftQ p := fun p =>
    analyticAt_fst.prod
      ((analyticAt_const.add (((finProj (m := 2) 0).analyticAt p.2).comp analyticAt_snd)).prod
       (analyticAt_const.add (((finProj (m := 2) 1).analyticAt p.2).comp analyticAt_snd)))
  have hPreOpen : IsOpen (shiftQ ⁻¹' {p | p.1 ∈ W_sky ∧ AtlasInChart C.O (C.Q p.1 ab1 ab2 p.2) i}) :=
    hOD_sky.preimage (continuous_iff_continuousAt.mpr fun p => (hShiftAn p).continuousAt)
  have h0InPre : (x0, (0 : H3ModQ)) ∈
      shiftQ ⁻¹' {p | p.1 ∈ W_sky ∧ AtlasInChart C.O (C.Q p.1 ab1 ab2 p.2) i} := by
    simpa [shiftQ] using ⟨hx0, hi0⟩
  obtain ⟨δ0, hδ0_pos, hδ0_sub⟩ := Metric.isOpen_iff.mp hPreOpen (x0, 0) h0InPre
  let W0 : Set MPt := Metric.ball x0 δ0 ∩ W_sky
  have hOW0 : IsOpen W0 := Metric.isOpen_ball.inter hOW_sky
  have hx0W0 : x0 ∈ W0 := ⟨Metric.mem_ball_self hδ0_pos, hx0⟩
  have hW0_in : ∀ x ∈ W0, ∀ q ∈ Metric.ball (0 : H3ModQ) δ0,
      AtlasInChart C.O (C.Q x ab1 ab2 (z0.1 + q 0, z0.2 + q 1)) i := by
    intro x hx q hq
    have hmem : (x, q) ∈ Metric.ball (x0, (0 : H3ModQ)) δ0 := by
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hx.1 hq
    exact (hδ0_sub hmem).2
  let Qi : MPt × H3ModQ → P9Pt := fun p =>
    atlasCoord C.phi (C.Q p.1 ab1 ab2 (z0.1 + p.2 0, z0.2 + p.2 1)) i
  have hQi_inU : ∀ x ∈ W0, ∀ q ∈ Metric.ball (0 : H3ModQ) δ0, Qi (x, q) ∈ C.U i := by
    intro x hx q hq
    have hin := hW0_in x hx q hq
    exact (hAtlas.2.1 i (C.Q x ab1 ab2 (z0.1 + q 0, z0.2 + q 1)).1).2
      (hAtlas.2.2.2.2.1 _ i hin)
  have hQiAn : AnalyticOnNhd ℂ Qi (W0 ×ˢ Metric.ball (0 : H3ModQ) δ0) := by
    intro p hp
    have hmem : p ∈ Metric.ball (x0, (0 : H3ModQ)) δ0 := by
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp.1.1 hp.2
    exact h4b1_an_comp (hShiftAn p) (hAn_sky (shiftQ p) (hδ0_sub hmem))
  have hE_eq_fderiv : ∀ x ∈ W0, ∀ q ∈ Metric.ball (0 : H3ModQ) δ0, ∀ k : Fin 2,
      fderiv ℂ Qi (x, q) (0, Pi.single k 1) = fderiv ℂ (fun q' => Qi (x, q')) q (Pi.single k 1) := by
    intro x hx q hq k
    have hcomp : HasFDerivAt (fun q' => Qi (x, q'))
        ((fderiv ℂ Qi (x, q)).comp (ContinuousLinearMap.inr ℂ MPt H3ModQ)) q :=
      (hQiAn (x, q) ⟨hx, hq⟩).differentiableAt.hasFDerivAt.comp q
        ((hasFDerivAt_const x q).prodMk (hasFDerivAt_id q))
    rw [hcomp.fderiv]; rfl
  have hfd_shift : ∀ x ∈ W0, ∀ q ∈ Metric.ball (0 : H3ModQ) δ0, ∀ k : Fin 2,
      fderiv ℂ (fun q' => Qi (x, q')) q (Pi.single k 1) =
        fderiv ℂ (fun z' => atlasCoord C.phi (C.Q x ab1 ab2 z') i) (z0.1 + q 0, z0.2 + q 1)
          (if k = 0 then (1, 0) else (0, 1)) := by
    intro x hx q hq k
    let g : H3ModQ → ℂ × ℂ := fun q' => (z0.1 + q' 0, z0.2 + q' 1)
    let Lg : H3ModQ →L[ℂ] ℂ × ℂ := (finProj (m := 2) 0).prod (finProj (m := 2) 1)
    have hg : HasFDerivAt g Lg q := by
      have h0 : HasFDerivAt (fun q' : H3ModQ => z0.1 + q' 0) (finProj (m := 2) 0) q := by
        have h := (hasFDerivAt_const z0.1 q).add (finProj (m := 2) 0).hasFDerivAt
        rwa [zero_add] at h
      have h1 : HasFDerivAt (fun q' : H3ModQ => z0.2 + q' 1) (finProj (m := 2) 1) q := by
        have h := (hasFDerivAt_const z0.2 q).add (finProj (m := 2) 1).hasFDerivAt
        rwa [zero_add] at h
      exact h0.prodMk h1
    have hQd : DifferentiableAt ℂ (fun z' => atlasCoord C.phi (C.Q x ab1 ab2 z') i) (g q) :=
      (hAn_sky (x, g q) ⟨hx.2, hW0_in x hx q hq⟩).differentiableAt.comp (g q)
        ((differentiableAt_const x).prodMk differentiableAt_id)
    have hcomp : HasFDerivAt (fun q' => Qi (x, q'))
        ((fderiv ℂ (fun z' => atlasCoord C.phi (C.Q x ab1 ab2 z') i) (g q)).comp Lg) q :=
      hQd.hasFDerivAt.comp q hg
    rw [hcomp.fderiv]
    fin_cases k <;> simp [Lg, g]
  have hE_leg : ∀ x ∈ W0, ∀ q ∈ Metric.ball (0 : H3ModQ) δ0, ∀ k : Fin 2,
      p81ContactForm (Qi (x, q)) (fderiv ℂ Qi (x, q) (0, Pi.single k 1)) = 0 := by
    intro x hx q hq k
    have hSky := (hW_sky_sub hx.2).2
    have hLeg := hSky.2.2.1 ab1 ab2 (z0.1 + q 0, z0.2 + q 1) i (hW0_in x hx q hq)
      (if k = 0 then (1, 0) else (0, 1))
    have hDarb_eq := hDarb i (Qi (x, q)) (hQi_inU x hx q hq)
    rw [hE_eq_fderiv x hx q hq k, hfd_shift x hx q hq k, ← hDarb_eq]
    exact hLeg
  have hE_iso : ∀ x ∈ W0, ∀ q ∈ Metric.ball (0 : H3ModQ) δ0,
      p81Omega0 (fderiv ℂ Qi (x, q) (0, Pi.single 0 1)) (fderiv ℂ Qi (x, q) (0, Pi.single 1 1)) = 0 := by
    intro x hx q hq
    let Qx : H3ModQ → P9Pt := fun q' => Qi (x, q')
    have hQxAn : AnalyticAt ℂ Qx q :=
      h4b1_an_comp (analyticAt_const.prod analyticAt_id) (hQiAn (x, q) ⟨hx, hq⟩)
    have hDeriv0 (k l : Fin 2) :
        fderiv ℂ p81ContactFormCLM (Qx q) (fderiv ℂ Qx q (Pi.single l 1))
            (fderiv ℂ Qx q (Pi.single k 1)) +
          p81ContactFormCLM (Qx q) (fderiv ℂ (fderiv ℂ Qx) q (Pi.single l 1) (Pi.single k 1)) = 0 := by
      have hZeroEv : (fun q' => p81ContactFormCLM (Qx q') (fderiv ℂ Qx q' (Pi.single k 1))) =ᶠ[𝓝 q]
          fun _ => (0 : ℂ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hq] with q' hq'
        rw [p81ContactFormCLM_apply, ← hE_eq_fderiv x hx q' hq' k]
        exact hE_leg x hx q' hq' k
      have h1 : HasFDerivAt (fun q' => p81ContactFormCLM (Qx q'))
          ((fderiv ℂ p81ContactFormCLM (Qx q)).comp (fderiv ℂ Qx q)) q :=
        (p81ContactFormCLM_hasFDerivAt (Qx q)).differentiableAt.hasFDerivAt.comp q
          hQxAn.differentiableAt.hasFDerivAt
      have h2 : HasFDerivAt (fun q' => fderiv ℂ Qx q' (Pi.single k (1 : ℂ)))
          ((ContinuousLinearMap.apply ℂ P9Pt (Pi.single k (1 : ℂ) : H3ModQ)).comp (fderiv ℂ (fderiv ℂ Qx) q)) q :=
        (ContinuousLinearMap.apply ℂ P9Pt (Pi.single k (1 : ℂ) : H3ModQ)).hasFDerivAt.comp q
          hQxAn.fderiv.differentiableAt.hasFDerivAt
      have hEq := (h1.clm_apply h2).unique
        ((hasFDerivAt_const (0 : ℂ) q).congr_of_eventuallyEq hZeroEv)
      simpa [add_comm] using congrArg (fun L : H3ModQ →L[ℂ] ℂ => L (Pi.single l 1)) hEq
    have hSymm := (hQxAn.contDiffAt (n := ⊤)).isSymmSndFDerivAt le_top
      (Pi.single 0 (1 : ℂ)) (Pi.single 1 (1 : ℂ))
    have hd01 := hDeriv0 0 1
    have hd10 := hDeriv0 1 0
    rw [hE_eq_fderiv x hx q hq 0, hE_eq_fderiv x hx q hq 1, ← formDeriv_p81ContactFormCLM (Qx q)]
    unfold formDeriv
    rw [hSymm] at hd10
    linear_combination hd10 - hd01
  have hE_indep : ∀ c0 c1 : ℂ,
      c0 • fderiv ℂ Qi (x0, 0) (0, Pi.single 0 1) +
        c1 • fderiv ℂ Qi (x0, 0) (0, Pi.single 1 1) = 0 → c0 = 0 ∧ c1 = 0 := by
    intro c0 c1 hlin
    have hSky0 := (hW_sky_sub hx0).2
    have hInj := hSky0.2.1.2 ab1 ab2 z0 i hi0
    have h0 : (z0.1 + (0 : H3ModQ) 0, z0.2 + (0 : H3ModQ) 1) = z0 := by simp
    have hsh0 := hfd_shift x0 hx0W0 0 (Metric.mem_ball_self hδ0_pos) 0
    have hsh1 := hfd_shift x0 hx0W0 0 (Metric.mem_ball_self hδ0_pos) 1
    rw [h0] at hsh0 hsh1
    rw [hE_eq_fderiv x0 hx0W0 0 (Metric.mem_ball_self hδ0_pos) 0,
      hE_eq_fderiv x0 hx0W0 0 (Metric.mem_ball_self hδ0_pos) 1, hsh0, hsh1] at hlin
    simp only [↓reduceIte, one_ne_zero, ← map_smul, ← map_add] at hlin
    have hzero := hInj (hlin.trans (map_zero _).symm)
    simp at hzero
    exact hzero
  obtain ⟨W2, R2, Ψ0, β1, L_y, hOW2, hx0W2, hW2W0, hR2_pos, hΨ0An, hΨ0_inU,
    hΨ0_embedQ, hβ1An, hβ1_eq, hβ1_embedQ, hβ1_d0, hLy⟩ :=
    h4b1_part2_initial_straightening hOW0 hx0W0 hδ0_pos (hAtlas.1 i)
      hQi_inU hQiAn hE_leg hE_iso hE_indep
  obtain ⟨W_inv, r_inv, Ψ0Inv, hOW_inv, hx0W_inv, _, hr_inv_pos,
    hΨ0InvAn, hΨ0Inv_left, hΨ0Inv_right⟩ :=
    h4b1_param_local_inverse hOsgood hOW2 hx0W2 hR2_pos hΨ0An L_y hLy
  obtain ⟨W_M, r_s, r_t, ψM, ψInvM, lamM, hOW_M, hx0W_M, hW_M_sub, hrs, hrt, _, _,
    hψMAn, hψInvMAn, hlamMAn, hψM0, hψMMap, _, hMInv1, hMInv2, hMPull, hMFix⟩ :=
    h4b1_param_contact_moser hCpxFlow hFlowUniq W2 x0 R2 β1 hOW2 hx0W2 hR2_pos hβ1An
      (fun x hx => by
        rw [h4b1EmbedQ_zero]
        exact hβ1_embedQ x hx 0 (by rw [← h4b1EmbedQ_zero]; exact Metric.mem_ball_self hR2_pos))
      hβ1_d0
  let Ψ : MPt → P9Pt → P9Pt := fun x y => Ψ0 (x, ψM x y)
  let ΨInv : MPt → P9Pt → P9Pt := fun x w => ψInvM x (Ψ0Inv x w)
  let Phi_st : MPt → H2ContactPt → H2ContactPt := fun x y => p9ToH2Pt (Ψ x (h2ToP9Pt y))
  let PhiInv_st : MPt → H2ContactPt → H2ContactPt := fun x w => p9ToH2Pt (ΨInv x (h2ToP9Pt w))
  let c_st : MPt → H2ContactPt → ℂ := fun x y => lamM x (h2ToP9Pt y)
  have hH2_zero : h2ToP9Pt 0 = (0 : P9Pt) := h4b1_h2ToP9Pt_zero
  have hΨ_x0_0 : Ψ x0 0 = Qi (x0, 0) := by
    dsimp only [Ψ]; rw [(hψM0 x0 hx0W_M).1, h4b1EmbedQ_zero, hΨ0_embedQ]
  have hΨ0_x0_0 : Ψ0 (x0, 0) = Qi (x0, 0) := by
    rw [h4b1EmbedQ_zero, hΨ0_embedQ]
  have hInvNhd : {p : MPt × P9Pt | p.1 ∈ W_M ∧ p.1 ∈ W_inv ∧
      p.2 ∈ Metric.ball (Ψ0 (x0, 0)) r_inv ∧ Ψ0Inv p.1 p.2 ∈ Metric.ball (0 : P9Pt) r_s} ∈
      𝓝 (x0, Ψ0 (x0, 0)) := by
    have hΨ0Inv0 : Ψ0Inv x0 (Ψ0 (x0, 0)) = 0 := hΨ0Inv_left.self_of_nhds
    exact Filter.inter_mem
      (continuous_fst.continuousAt.preimage_mem_nhds (hOW_M.mem_nhds hx0W_M))
      (Filter.inter_mem
        (continuous_fst.continuousAt.preimage_mem_nhds (hOW_inv.mem_nhds hx0W_inv))
        (Filter.inter_mem
          (continuous_snd.continuousAt.preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_inv_pos)))
          ((hΨ0InvAn (x0, Ψ0 (x0, 0)) ⟨hx0W_inv, Metric.mem_ball_self hr_inv_pos⟩).continuousAt.preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds (by rw [hΨ0Inv0]; exact Metric.mem_ball_self hrs)))))
  obtain ⟨r_inv2, hr_inv2_pos, hr_inv2_sub⟩ := Metric.mem_nhds_iff.mp hInvNhd
  let W_x : Set MPt := Metric.ball x0 r_inv2 ∩ (W_M ∩ W_inv)
  have hOW_x : IsOpen W_x := Metric.isOpen_ball.inter (hOW_M.inter hOW_inv)
  have hx0W_x : x0 ∈ W_x := ⟨Metric.mem_ball_self hr_inv2_pos, hx0W_M, hx0W_inv⟩
  have hW_x_W0 : W_x ⊆ W0 := fun x hx => hW2W0 (hW_M_sub hx.2.1)
  have hW_x_sky : W_x ⊆ W_sky := fun x hx => (hW_x_W0 hx).2
  let r_c : ℝ := min (min r_t r_inv2) (min R2 δ0)
  have hr_c_pos : 0 < r_c := lt_min (lt_min hrt hr_inv2_pos) (lt_min hR2_pos hδ0_pos)
  let rV : ℝ := r_c / 2
  have hrV_pos : 0 < rV := by positivity
  let V : Set H3ModQ := Metric.ball (![z0.1, z0.2] : H3ModQ) rV
  let rZ : ℝ := r_c / 2
  let rTheta : ℝ := r_c / 2
  have h2ToP9_an : ∀ y : H2ContactPt, AnalyticAt ℂ h2ToP9Pt y := fun y => by
    have : h2ToP9Pt = h4b1_h2ToP9CLM := funext fun z => (h4b1_h2ToP9CLM_apply z).symm
    rw [this]; exact h4b1_h2ToP9CLM.analyticAt y
  have hp9ToH2_an : ∀ y : P9Pt, AnalyticAt ℂ p9ToH2Pt y := fun y => by
    have : p9ToH2Pt = h4b1_p9ToH2CLM := funext fun z => (h4b1_p9ToH2CLM_apply z).symm
    rw [this]; exact h4b1_p9ToH2CLM.analyticAt y
  have hPhi_st_an : AnalyticOnNhd ℂ (fun p : MPt × H2ContactPt => Phi_st p.1 p.2)
      (W_x ×ˢ Metric.ball (0 : H2ContactPt) r_c) := by
    intro p hp
    have hP9 : h2ToP9Pt p.2 ∈ Metric.ball (0 : P9Pt) r_t := by
      rw [Metric.mem_ball, dist_zero_right, h4b1_norm_h2ToP9]
      exact (by simpa [Metric.mem_ball, dist_zero_right] using hp.2 : ‖p.2‖ < r_c).trans_le
        ((min_le_left _ _).trans (min_le_left _ _))
    have hψM_at : AnalyticAt ℂ (fun z : MPt × H2ContactPt => ψM z.1 (h2ToP9Pt z.2)) p :=
      h4b1_an_comp (analyticAt_fst.prod (h4b1_an_comp analyticAt_snd (h2ToP9_an p.2)))
        (hψMAn (p.1, h2ToP9Pt p.2) ⟨hp.1.2.1, hP9⟩)
    have hΨ_at : AnalyticAt ℂ (fun z : MPt × H2ContactPt => Ψ z.1 (h2ToP9Pt z.2)) p :=
      h4b1_an_comp (analyticAt_fst.prod hψM_at)
        (hΨ0An (p.1, ψM p.1 (h2ToP9Pt p.2)) ⟨hW_M_sub hp.1.2.1, hψMMap p.1 hp.1.2.1 (h2ToP9Pt p.2) hP9⟩)
    exact h4b1_an_comp hΨ_at (hp9ToH2_an _)
  have hPhiInv_st_an : AnalyticOnNhd ℂ (fun p : MPt × H2ContactPt => PhiInv_st p.1 p.2)
      (W_x ×ˢ Metric.ball (Phi_st x0 0) r_c) := by
    intro p hp
    have hPhi0 : h2ToP9Pt (Phi_st x0 0) = Ψ0 (x0, 0) := by
      dsimp only [Phi_st]; rw [h4b1_h2ToP9_p9ToH2, hH2_zero, hΨ_x0_0, hΨ0_x0_0]
    have hDist : dist (h2ToP9Pt p.2) (Ψ0 (x0, 0)) < r_inv2 := by
      rw [← hPhi0, dist_eq_norm, ← h4b1_h2ToP9CLM_apply p.2, ← h4b1_h2ToP9CLM_apply (Phi_st x0 0),
        ← map_sub h4b1_h2ToP9CLM, h4b1_h2ToP9CLM_apply, h4b1_norm_h2ToP9, ← dist_eq_norm]
      exact (hp.2 : dist p.2 (Phi_st x0 0) < r_c).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hMem2 : (p.1, h2ToP9Pt p.2) ∈ Metric.ball (x0, Ψ0 (x0, 0)) r_inv2 := by
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp.1.1 hDist
    have hsub2 := hr_inv2_sub hMem2
    have hΨ0Inv_at : AnalyticAt ℂ (fun z : MPt × H2ContactPt => Ψ0Inv z.1 (h2ToP9Pt z.2)) p :=
      h4b1_an_comp (analyticAt_fst.prod (h4b1_an_comp analyticAt_snd (h2ToP9_an p.2)))
        (hΨ0InvAn (p.1, h2ToP9Pt p.2) ⟨hsub2.2.1, hsub2.2.2.1⟩)
    have hΨInv_at : AnalyticAt ℂ (fun z : MPt × H2ContactPt => ΨInv z.1 (h2ToP9Pt z.2)) p :=
      h4b1_an_comp (analyticAt_fst.prod hΨ0Inv_at)
        (hψInvMAn (p.1, Ψ0Inv p.1 (h2ToP9Pt p.2)) ⟨hsub2.1, hsub2.2.2.2⟩)
    exact h4b1_an_comp hΨInv_at (hp9ToH2_an _)
  have hc_st_an : AnalyticOnNhd ℂ (fun p : MPt × H2ContactPt => c_st p.1 p.2)
      (W_x ×ˢ Metric.ball (0 : H2ContactPt) r_c) := by
    intro p hp
    have hP9 : h2ToP9Pt p.2 ∈ Metric.ball (0 : P9Pt) r_t := by
      rw [Metric.mem_ball, dist_zero_right, h4b1_norm_h2ToP9]
      exact (by simpa [Metric.mem_ball, dist_zero_right] using hp.2 : ‖p.2‖ < r_c).trans_le
        ((min_le_left _ _).trans (min_le_left _ _))
    exact h4b1_an_comp (analyticAt_fst.prod (h4b1_an_comp analyticAt_snd (h2ToP9_an p.2)))
      (hlamMAn (p.1, h2ToP9Pt p.2) ⟨hp.1.2.1, hP9⟩)
  have hΨ_pull : ∀ x ∈ W_x, ∀ w ∈ Metric.ball (0 : P9Pt) r_c,
      lamM x w ≠ 0 ∧ Ψ x w ∈ C.U i ∧
      ∀ v : P9Pt, p81ContactForm (Ψ x w) (fderiv ℂ (Ψ x) w v) = lamM x w * p81ContactForm w v := by
    intro x hx w hw
    have hw_rt : w ∈ Metric.ball (0 : P9Pt) r_t :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw
    have hP := hMPull x hx.2.1 w hw_rt
    have hψM_R2 := hψMMap x hx.2.1 w hw_rt
    refine ⟨hP.1, hΨ0_inU (x, ψM x w) ⟨hW_M_sub hx.2.1, hψM_R2⟩, fun v => ?_⟩
    have hψM_diff : DifferentiableAt ℂ (ψM x) w :=
      (hψMAn (x, w) ⟨hx.2.1, hw_rt⟩).differentiableAt.comp w
        ((differentiableAt_const x).prodMk differentiableAt_id)
    have hΨ0_diff : DifferentiableAt ℂ (fun y => Ψ0 (x, y)) (ψM x w) :=
      (hΨ0An (x, ψM x w) ⟨hW_M_sub hx.2.1, hψM_R2⟩).differentiableAt.comp (ψM x w)
        ((differentiableAt_const x).prodMk differentiableAt_id)
    have hChain : fderiv ℂ (Ψ x) w =
        (fderiv ℂ (fun y => Ψ0 (x, y)) (ψM x w)).comp (fderiv ℂ (ψM x) w) :=
      (hΨ0_diff.hasFDerivAt.comp w hψM_diff.hasFDerivAt).fderiv
    rw [hChain]
    have hβ := hP.2 v
    rw [hβ1_eq x (hW_M_sub hx.2.1) (ψM x w) hψM_R2] at hβ
    simpa [Ψ, pullForm] using hβ
  have hPhi_st_pull : ∀ x ∈ W_x, ∀ y ∈ Metric.ball (0 : H2ContactPt) r_c, ∀ v : H2ContactPt,
      h2Alpha (Phi_st x y) (fderiv ℂ (Phi_st x) y v) = c_st x y * h2Alpha y v := by
    intro x hx y hy v
    have hw : h2ToP9Pt y ∈ Metric.ball (0 : P9Pt) r_c := by
      rw [Metric.mem_ball, dist_zero_right, h4b1_norm_h2ToP9]
      simpa [Metric.mem_ball, dist_zero_right] using hy
    have hΨ_diff : DifferentiableAt ℂ (Ψ x) (h2ToP9Pt y) := by
      have hw_rt : h2ToP9Pt y ∈ Metric.ball (0 : P9Pt) r_t :=
        Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw
      have hψM_R2 := hψMMap x hx.2.1 (h2ToP9Pt y) hw_rt
      have hψM_d : DifferentiableAt ℂ (ψM x) (h2ToP9Pt y) :=
        (hψMAn (x, h2ToP9Pt y) ⟨hx.2.1, hw_rt⟩).differentiableAt.comp (h2ToP9Pt y)
          ((differentiableAt_const x).prodMk differentiableAt_id)
      have hΨ0_d : DifferentiableAt ℂ (fun w => Ψ0 (x, w)) (ψM x (h2ToP9Pt y)) :=
        (hΨ0An (x, ψM x (h2ToP9Pt y)) ⟨hW_M_sub hx.2.1, hψM_R2⟩).differentiableAt.comp
          (ψM x (h2ToP9Pt y)) ((differentiableAt_const x).prodMk differentiableAt_id)
      exact hΨ0_d.comp (h2ToP9Pt y) hψM_d
    have hChain : fderiv ℂ (Phi_st x) y =
        h4b1_p9ToH2CLM.comp ((fderiv ℂ (Ψ x) (h2ToP9Pt y)).comp h4b1_h2ToP9CLM) := by
      have hEq : Phi_st x = fun z => h4b1_p9ToH2CLM (Ψ x (h4b1_h2ToP9CLM z)) := by
        funext z; simp [Phi_st, h4b1_p9ToH2CLM_apply, h4b1_h2ToP9CLM_apply]
      rw [hEq]
      have hΨ_diff' : HasFDerivAt (Ψ x) (fderiv ℂ (Ψ x) (h2ToP9Pt y)) (h4b1_h2ToP9CLM y) := by
        rw [h4b1_h2ToP9CLM_apply]; exact hΨ_diff.hasFDerivAt
      exact (h4b1_p9ToH2CLM.hasFDerivAt.comp y
        (hΨ_diff'.comp y h4b1_h2ToP9CLM.hasFDerivAt)).fderiv
    rw [h4b1_h2Alpha_eq_p81, h4b1_h2Alpha_eq_p81, hChain]
    simp only [Phi_st, ContinuousLinearMap.comp_apply, h4b1_p9ToH2CLM_apply, h4b1_h2ToP9CLM_apply,
      h4b1_h2ToP9_p9ToH2]
    exact (hΨ_pull x hx (h2ToP9Pt y) hw).2.2 (h2ToP9Pt v)
  have h2ToP9_cont : Continuous h2ToP9Pt := by
    have : h2ToP9Pt = h4b1_h2ToP9CLM := funext fun z => (h4b1_h2ToP9CLM_apply z).symm
    rw [this]; exact h4b1_h2ToP9CLM.continuous
  have hPhi_left_inv : ∀ᶠ p : MPt × H2ContactPt in 𝓝 (x0, (0 : H2ContactPt)),
      PhiInv_st p.1 (Phi_st p.1 p.2) = p.2 := by
    have h2_cont : ContinuousAt (fun p : MPt × H2ContactPt => h2ToP9Pt p.2) (x0, 0) :=
      h2ToP9_cont.continuousAt.comp continuous_snd.continuousAt
    have hψM_c : ContinuousAt (fun p : MPt × H2ContactPt => ψM p.1 (h2ToP9Pt p.2)) (x0, 0) := by
      have h0 : (x0, h2ToP9Pt 0) = (x0, (0 : P9Pt)) := by rw [hH2_zero]
      exact h4b1_cont_comp (continuous_fst.continuousAt.prodMk h2_cont)
        (by rw [h0]; exact (hψMAn (x0, 0) ⟨hx0W_M, Metric.mem_ball_self hrt⟩).continuousAt)
    have hMap : ContinuousAt (fun p : MPt × H2ContactPt => (p.1, ψM p.1 (h2ToP9Pt p.2))) (x0, 0) :=
      continuous_fst.continuousAt.prodMk hψM_c
    have hMap0 : (x0, ψM x0 (h2ToP9Pt 0)) = (x0, (0 : P9Pt)) := by
      rw [hH2_zero, (hψM0 x0 hx0W_M).1]
    have hEv1 : ∀ᶠ p : MPt × H2ContactPt in 𝓝 (x0, 0), Ψ0Inv p.1 (Ψ p.1 (h2ToP9Pt p.2)) = ψM p.1 (h2ToP9Pt p.2) :=
      (hMap.tendsto.mono_right (by rw [hMap0])).eventually hΨ0Inv_left
    have hEv2 : ∀ᶠ p : MPt × H2ContactPt in 𝓝 (x0, 0),
        p.1 ∈ W_M ∧ h2ToP9Pt p.2 ∈ Metric.ball (0 : P9Pt) r_t ∧
        ψM p.1 (h2ToP9Pt p.2) ∈ Metric.ball (0 : P9Pt) r_s := by
      have h1 := (continuous_fst.continuousAt (x := (x0, (0 : H2ContactPt)))).preimage_mem_nhds
        (hOW_M.mem_nhds hx0W_M)
      have h2 := h2_cont.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by rw [hH2_zero]; exact Metric.mem_ball_self hrt))
      have h3 := hψM_c.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by
          change ψM x0 (h2ToP9Pt 0) ∈ Metric.ball (0 : P9Pt) r_s
          rw [hH2_zero, (hψM0 x0 hx0W_M).1]; exact Metric.mem_ball_self hrs))
      exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
    filter_upwards [hEv1, hEv2] with p hp1 hp2
    dsimp only [PhiInv_st, Phi_st, ΨInv]
    rw [h4b1_h2ToP9_p9ToH2, hp1, hMInv2 p.1 hp2.1 (h2ToP9Pt p.2) hp2.2.1 hp2.2.2, h4b1_p9ToH2_h2ToP9]
  have hPhi_right_inv : ∀ᶠ p : MPt × H2ContactPt in 𝓝 (x0, Phi_st x0 0),
      Phi_st p.1 (PhiInv_st p.1 p.2) = p.2 := by
    have hPhi0 : h2ToP9Pt (Phi_st x0 0) = Ψ0 (x0, 0) := by
      dsimp only [Phi_st]; rw [h4b1_h2ToP9_p9ToH2, hH2_zero, hΨ_x0_0, hΨ0_x0_0]
    have hMap : ContinuousAt (fun p : MPt × H2ContactPt => (p.1, h2ToP9Pt p.2)) (x0, Phi_st x0 0) :=
      continuous_fst.continuousAt.prodMk (h2ToP9_cont.continuousAt.comp continuous_snd.continuousAt)
    have hEv1 : ∀ᶠ p : MPt × H2ContactPt in 𝓝 (x0, Phi_st x0 0),
        Ψ0 (p.1, Ψ0Inv p.1 (h2ToP9Pt p.2)) = h2ToP9Pt p.2 :=
      (hMap.tendsto.mono_right (by rw [hPhi0])).eventually hΨ0Inv_right
    have hEv2 : ∀ᶠ p : MPt × H2ContactPt in 𝓝 (x0, Phi_st x0 0),
        p.1 ∈ W_M ∧ Ψ0Inv p.1 (h2ToP9Pt p.2) ∈ Metric.ball (0 : P9Pt) r_s := by
      filter_upwards [(hMap.tendsto.mono_right (by rw [hPhi0])).eventually hInvNhd] with p hp
      exact ⟨hp.1, hp.2.2.2⟩
    filter_upwards [hEv1, hEv2] with p hp1 hp2
    dsimp only [Phi_st, PhiInv_st, Ψ, ΨInv]
    rw [h4b1_h2ToP9_p9ToH2, hMInv1 p.1 hp2.1 (Ψ0Inv p.1 (h2ToP9Pt p.2)) hp2.2, hp1, h4b1_p9ToH2_h2ToP9]
  let a_z0_neg : H2ContactPt := (0, ![-z0.1, -z0.2], ![0, 0])
  let Φ_sh : MPt → P9Pt → P9Pt := fun x y =>
    h2ToP9Pt (Phi_st x (h2ContactTrans a_z0_neg (p9ToH2Pt y)))
  let c_sh : MPt → P9Pt → ℂ := fun x y =>
    c_st x (h2ContactTrans a_z0_neg (p9ToH2Pt y))
  have hTrans_eq : ∀ q : F1PhasePt,
      h2ContactTrans a_z0_neg (p9ToH2Pt (f1PhaseToContact q)) =
        p9ToH2Pt (f1PhaseToContact (h2ContactTransPhase a_z0_neg q)) := fun q => by
    refine Prod.ext (by simp [h2ContactTrans, a_z0_neg, p9ToH2Pt, f1PhaseToContact, h2ContactTransPhase, h2ContactTransBase])
      (Prod.ext ?_ ?_)
    · ext m; fin_cases m <;>
        simp [h2ContactTrans, a_z0_neg, p9ToH2Pt, f1PhaseToContact, h2ContactTransPhase, h2ContactTransBase]
    · ext m; fin_cases m <;>
        simp [h2ContactTrans, a_z0_neg, p9ToH2Pt, f1PhaseToContact, h2ContactTransPhase, h2ContactTransBase]
  have hTube_in : ∀ q ∈ h3Tube V rZ rTheta,
      h2ContactTransPhase a_z0_neg q ∈ h2ConicTube 0 r_c := by
    intro q hq
    refine ⟨by simpa [h2ContactTransPhase, f1ConicSector] using hq.1, ?_⟩
    rw [sub_zero, ← hTrans_eq q, Prod.norm_def, Prod.norm_def]
    have hqV : dist (h3BaseQ q) (![z0.1, z0.2] : H3ModQ) < rV := hq.2.1
    have hq1 : ‖q.1 1 - z0.1‖ < rV := by
      have h := (norm_le_pi_norm (h3BaseQ q - ![z0.1, z0.2]) 0).trans_lt (by simpa [dist_eq_norm] using hqV)
      simpa [h3BaseQ] using h
    have hq2 : ‖q.1 2 - z0.2‖ < rV := by
      have h := (norm_le_pi_norm (h3BaseQ q - ![z0.1, z0.2]) 1).trans_lt (by simpa [dist_eq_norm] using hqV)
      simpa [h3BaseQ] using h
    refine max_lt ?_ (max_lt ?_ ?_)
    · simpa [h2ContactTrans, a_z0_neg, p9ToH2Pt, f1PhaseToContact] using hq.2.2.1.trans (half_lt_self hr_c_pos)
    · rw [pi_norm_lt_iff hr_c_pos]; intro m; fin_cases m
      · simpa [h2ContactTrans, a_z0_neg, p9ToH2Pt, f1PhaseToContact, sub_eq_add_neg] using hq1.trans (half_lt_self hr_c_pos)
      · simpa [h2ContactTrans, a_z0_neg, p9ToH2Pt, f1PhaseToContact, sub_eq_add_neg] using hq2.trans (half_lt_self hr_c_pos)
    · rw [pi_norm_lt_iff hr_c_pos]; intro m; fin_cases m
      · simpa [h2ContactTrans, a_z0_neg, p9ToH2Pt, f1PhaseToContact] using hq.2.2.2.1.trans (half_lt_self hr_c_pos)
      · simpa [h2ContactTrans, a_z0_neg, p9ToH2Pt, f1PhaseToContact] using hq.2.2.2.2.trans (half_lt_self hr_c_pos)
  let Ω_sh : Set P9Pt := {y | h2ContactTrans a_z0_neg (p9ToH2Pt y) ∈ Metric.ball (0 : H2ContactPt) r_c}
  have hShiftP9_eq : ∀ y : P9Pt, h2ContactTrans a_z0_neg (p9ToH2Pt y) =
      h4b1_p9ToH2CLM y + (0, ![-z0.1, -z0.2], ![0, 0]) := fun y => by
    rw [h4b1_p9ToH2CLM_apply]
    refine Prod.ext (by simp [h2ContactTrans, a_z0_neg]) (Prod.ext ?_ ?_)
    · ext m; fin_cases m <;> simp [h2ContactTrans, a_z0_neg]
    · ext m; fin_cases m <;> simp [h2ContactTrans, a_z0_neg]
  have hSymp : ∀ x ∈ W_x,
      AnalyticOnNhd ℂ (f1ContactSymplect (Φ_sh x) (c_sh x)) (h3Tube V rZ rTheta) ∧
      (∀ q ∈ h3Tube V rZ rTheta,
        f1ContactSymplect (Φ_sh x) (c_sh x) q ∈ f1ConicSector ∧
        f1PhaseToContact (f1ContactSymplect (Φ_sh x) (c_sh x) q) ∈ C.U i) ∧
      (∀ q ∈ h3Tube V rZ rTheta, ∀ c : ℂ, c ≠ 0 →
        f1ContactSymplect (Φ_sh x) (c_sh x) (q.1, c • q.2) =
          ((f1ContactSymplect (Φ_sh x) (c_sh x) q).1, c • (f1ContactSymplect (Φ_sh x) (c_sh x) q).2)) ∧
      (∀ q ∈ h3Tube V rZ rTheta, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (f1ContactSymplect (Φ_sh x) (c_sh x) q).2 a *
            (fderiv ℂ (f1ContactSymplect (Φ_sh x) (c_sh x)) q v).1 a =
          ∑ a : Fin 3, q.2 a * v.1 a) := by
    intro x hx
    have hShiftAnP9 : ∀ y : P9Pt, AnalyticAt ℂ (fun y' => h2ContactTrans a_z0_neg (p9ToH2Pt y')) y := fun y => by
      have heq : (fun y' => h2ContactTrans a_z0_neg (p9ToH2Pt y')) =
          fun y' => h4b1_p9ToH2CLM y' + (0, ![-z0.1, -z0.2], ![0, 0]) := funext hShiftP9_eq
      rw [heq]; exact (h4b1_p9ToH2CLM.analyticAt y).add analyticAt_const
    have hShiftFd : ∀ y : P9Pt,
        fderiv ℂ (fun y' => h2ContactTrans a_z0_neg (p9ToH2Pt y')) y = h4b1_p9ToH2CLM := fun y => by
      have heq : (fun y' => h2ContactTrans a_z0_neg (p9ToH2Pt y')) =
          fun y' => h4b1_p9ToH2CLM y' + (0, ![-z0.1, -z0.2], ![0, 0]) := funext hShiftP9_eq
      rw [heq]
      have h := h4b1_p9ToH2CLM.hasFDerivAt.add (hasFDerivAt_const ((0 : ℂ), ![-z0.1, -z0.2], ![0, 0]) y)
      rw [add_zero] at h
      exact h.fderiv
    have hΦsh_an : AnalyticOnNhd ℂ (Φ_sh x) Ω_sh := fun y hy => by
      have hPair : AnalyticAt ℂ (fun z : H2ContactPt => (x, z)) (h2ContactTrans a_z0_neg (p9ToH2Pt y)) :=
        analyticAt_const.prod analyticAt_id
      have h1 := h4b1_an_comp hPair (hPhi_st_an (x, h2ContactTrans a_z0_neg (p9ToH2Pt y)) ⟨hx, hy⟩)
      have h2 := h4b1_an_comp (hShiftAnP9 y) h1
      exact h4b1_an_comp h2 (h2ToP9_an _)
    have hcsh_an : AnalyticOnNhd ℂ (c_sh x) Ω_sh := fun y hy => by
      have hPair : AnalyticAt ℂ (fun z : H2ContactPt => (x, z)) (h2ContactTrans a_z0_neg (p9ToH2Pt y)) :=
        analyticAt_const.prod analyticAt_id
      have h1 := h4b1_an_comp hPair (hc_st_an (x, h2ContactTrans a_z0_neg (p9ToH2Pt y)) ⟨hx, hy⟩)
      exact h4b1_an_comp (hShiftAnP9 y) h1
    have hContact_sh : ∀ y ∈ Ω_sh, c_sh x y ≠ 0 ∧
        ∀ u : P9Pt, p81ContactForm (Φ_sh x y) (fderiv ℂ (Φ_sh x) y u) = c_sh x y * p81ContactForm y u := by
      intro y hy
      let y' := h2ContactTrans a_z0_neg (p9ToH2Pt y)
      have hw : h2ToP9Pt y' ∈ Metric.ball (0 : P9Pt) r_c := by
        rw [Metric.mem_ball, dist_zero_right, h4b1_norm_h2ToP9]
        simpa [Ω_sh, y', Metric.mem_ball, dist_zero_right] using hy
      refine ⟨(hΨ_pull x hx (h2ToP9Pt y') hw).1, fun u => ?_⟩
      have hΦx_diff : DifferentiableAt ℂ (Phi_st x) y' :=
        (hPhi_st_an (x, y') ⟨hx, hy⟩).differentiableAt.comp y'
          ((differentiableAt_const x).prodMk differentiableAt_id)
      have hChain : fderiv ℂ (Φ_sh x) y =
          h4b1_h2ToP9CLM.comp ((fderiv ℂ (Phi_st x) y').comp h4b1_p9ToH2CLM) := by
        have hEq : Φ_sh x = fun z => h4b1_h2ToP9CLM (Phi_st x (h2ContactTrans a_z0_neg (p9ToH2Pt z))) := by
          funext z; simp [Φ_sh, h4b1_h2ToP9CLM_apply]
        rw [hEq]
        have hSh_d : HasFDerivAt (fun z => h2ContactTrans a_z0_neg (p9ToH2Pt z)) h4b1_p9ToH2CLM y := by
          rw [← hShiftFd y]; exact (hShiftAnP9 y).differentiableAt.hasFDerivAt
        exact (h4b1_h2ToP9CLM.hasFDerivAt.comp y (hΦx_diff.hasFDerivAt.comp y hSh_d)).fderiv
      rw [hChain]
      simp only [Φ_sh, ContinuousLinearMap.comp_apply, h4b1_h2ToP9CLM_apply, h4b1_p9ToH2CLM_apply]
      rw [← h4b1_h2Alpha_eq_p81, hPhi_st_pull x hx y' hy (p9ToH2Pt u)]
      have hα_eq : h2Alpha y' (p9ToH2Pt u) = p81ContactForm y u := by
        simp [y', h2Alpha, h2ContactTrans, a_z0_neg, p9ToH2Pt, p81ContactForm]
      rw [hα_eq]
    have hDsub : ∀ q ∈ h3Tube V rZ rTheta, q ∈ f1ConicSector ∧ f1PhaseToContact q ∈ Ω_sh := by
      intro q hq
      have ht := hTube_in q hq
      refine ⟨hq.1, ?_⟩
      change h2ContactTrans a_z0_neg (p9ToH2Pt (f1PhaseToContact q)) ∈ Metric.ball (0 : H2ContactPt) r_c
      rw [hTrans_eq q, Metric.mem_ball, dist_eq_norm]
      exact ht.2
    have hp := h4b1_f1ContactSymplect_props hΦsh_an hcsh_an hContact_sh hDsub
    refine ⟨hp.1, fun q hq => ?_, hp.2.2.1, hp.2.2.2⟩
    have hq2 := hp.2.1 q hq
    refine ⟨hq2.1, ?_⟩
    rw [hq2.2]
    have hy' : h2ContactTrans a_z0_neg (p9ToH2Pt (f1PhaseToContact q)) ∈ Metric.ball (0 : H2ContactPt) r_c :=
      (hDsub q hq).2
    have hw : h2ToP9Pt (h2ContactTrans a_z0_neg (p9ToH2Pt (f1PhaseToContact q))) ∈ Metric.ball (0 : P9Pt) r_c := by
      rw [Metric.mem_ball, dist_zero_right, h4b1_norm_h2ToP9]
      simpa [Metric.mem_ball, dist_zero_right] using hy'
    simpa [Φ_sh, Phi_st, h4b1_h2ToP9_p9ToH2] using (hΨ_pull x hx _ hw).2.1
  refine ⟨W_x, V, rZ, rTheta, r_c, Phi_st, PhiInv_st, c_st,
    hOW_x, hx0W_x, hW_x_sky, Metric.isOpen_ball, (convex_ball _ _).isPreconnected,
    Metric.mem_ball_self hrV_pos, by positivity, by positivity, hr_c_pos,
    hPhi_st_an, hPhiInv_st_an, hc_st_an,
    by dsimp only [c_st]; rw [hH2_zero]; exact (hΨ_pull x0 hx0W_x 0 (Metric.mem_ball_self hr_c_pos)).1,
    by dsimp only [Phi_st]; rw [hH2_zero, hΨ_x0_0]; simp [Qi],
    hPhi_st_pull, hPhi_left_inv, hPhi_right_inv,
    hTube_in, ?_, fun x hx => (hSymp x hx).1, fun x hx => (hSymp x hx).2.1,
    fun x hx => (hSymp x hx).2.2.1, fun x hx => (hSymp x hx).2.2.2, ?_⟩
  · intro x hx q hq
    have hq_shift : ![q 0 - z0.1, q 1 - z0.2] ∈ Metric.ball (0 : H3ModQ) δ0 := by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : dist q (![z0.1, z0.2] : H3ModQ) < rV := hq
      have heq : (![q 0 - z0.1, q 1 - z0.2] : H3ModQ) = q - ![z0.1, z0.2] := by
        ext m; fin_cases m <;> simp
      rw [heq, ← dist_eq_norm]
      have hrc_δ0 : r_c ≤ δ0 := (min_le_right _ _).trans (min_le_right _ _)
      exact h1.trans_le ((half_le_self hr_c_pos.le).trans hrc_δ0)
    have h := hW0_in x (hW_x_W0 hx) ![q 0 - z0.1, q 1 - z0.2] hq_shift
    simpa [add_sub_cancel] using h
  · intro x hx q ⟨hqT, hqL⟩
    have hqV : dist (h3BaseQ q) (![z0.1, z0.2] : H3ModQ) < rV := hqT.2.1
    let u : H3ModQ := ![q.1 1 - z0.1, q.1 2 - z0.2]
    have hu_norm : ‖u‖ < r_c := by
      have heq : u = h3BaseQ q - ![z0.1, z0.2] := by ext m; fin_cases m <;> simp [u, h3BaseQ]
      rw [heq, ← dist_eq_norm]
      exact hqV.trans (half_lt_self hr_c_pos)
    have hembed_rc : h4b1EmbedQ u ∈ Metric.ball (0 : P9Pt) r_c := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_c_pos]
      intro m; fin_cases m
      · simpa [h4b1EmbedQ] using hr_c_pos
      · simpa [h4b1EmbedQ] using (norm_le_pi_norm u 0).trans_lt hu_norm
      · simpa [h4b1EmbedQ] using hr_c_pos
      · simpa [h4b1EmbedQ] using hr_c_pos
      · simpa [h4b1EmbedQ] using (norm_le_pi_norm u 1).trans_lt hu_norm
    have hembed_R2 : h4b1EmbedQ u ∈ Metric.ball (0 : P9Pt) R2 :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hembed_rc
    have hembed_rt : h4b1EmbedQ u ∈ Metric.ball (0 : P9Pt) r_t :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hembed_rc
    have hArgEq : h2ToP9Pt (h2ContactTrans a_z0_neg (p9ToH2Pt (f1PhaseToContact q))) = h4b1EmbedQ u := by
      ext m; fin_cases m <;>
        simp [h2ToP9Pt, h2ContactTrans, a_z0_neg, p9ToH2Pt, f1PhaseToContact, h4b1EmbedQ, u,
          hqL.1, hqL.2.1, hqL.2.2.1, sub_eq_add_neg]
    have hFixU := hMFix x hx.2.1 (h4b1EmbedQ u) hembed_rt (hβ1_embedQ x (hW_M_sub hx.2.1) u hembed_R2)
    refine ⟨(c_sh x (f1PhaseToContact q))⁻¹ * q.2 0, ?_, ?_⟩
    · have hlam1 : c_sh x (f1PhaseToContact q) = 1 := by
        dsimp only [c_sh, c_st]; rw [hArgEq]; exact hFixU.2
      rw [hlam1, inv_one, one_mul]; exact hqL.2.2.2
    · dsimp only [f1ContactSymplect, Φ_sh, Phi_st, Ψ, c_sh, a_z0_neg]
      rw [h4b1_h2ToP9_p9ToH2, hArgEq, hFixU.1, hΨ0_embedQ]
      simp [Qi, u, h3BaseQ]

/-! ### Section 3A: Compact Model `S² × S² ≅ ℙ¹ × ℙ¹` and Sky Cover Tube Lemma -/

private lemma h4b1_p1_norm_le_one (a : Bool) (z : ℂ) :
    ∃ (a' : Bool) (z' : ℂ), P1Same a z a' z' ∧ ‖z'‖ ≤ 1 := by
  by_cases h : ‖z‖ ≤ 1
  · exact ⟨a, z, Or.inl ⟨rfl, rfl⟩, h⟩
  · push Not at h
    have hz : z ≠ 0 := by intro hz0; subst hz0; simp at h; linarith
    refine ⟨!a, z⁻¹, Or.inr ⟨by cases a <;> decide, hz, rfl⟩, ?_⟩
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ h.le

private lemma h4b1_p1p1_norm_le_one (a b : Bool) (z : ℂ × ℂ) :
    ∃ (a' b' : Bool) (z' : ℂ × ℂ), P1P1Same a b z a' b' z' ∧ ‖z'.1‖ ≤ 1 ∧ ‖z'.2‖ ≤ 1 := by
  obtain ⟨a', z1', h1, hn1⟩ := h4b1_p1_norm_le_one a z.1
  obtain ⟨b', z2', h2, hn2⟩ := h4b1_p1_norm_le_one b z.2
  exact ⟨a', b', (z1', z2'), ⟨h1, h2⟩, hn1, hn2⟩

/-- Unit 2-sphere `S² ⊂ ℝ × ℂ`. -/
private def h4b1S2 : Set (ℝ × ℂ) := {p | p.1 ^ 2 + ‖p.2‖ ^ 2 = 1}

/-- Compact metric space `S² × S² ≅ ℙ¹ × ℙ¹`. -/
private abbrev H4b1SkyModel := {p : (ℝ × ℂ) × (ℝ × ℂ) // p.1 ∈ h4b1S2 ∧ p.2 ∈ h4b1S2}

private def p1ToS2 (b : Bool) (z : ℂ) : ℝ × ℂ :=
  if b then
    ((‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2), ((2 / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * star z)
  else
    ((1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2), ((2 / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * z)

private lemma h4b1_r_s2_mem1 {r : ℝ} :
    ((1 - r ^ 2) / (1 + r ^ 2)) ^ 2 + (2 / (1 + r ^ 2) * r) ^ 2 = 1 := by
  have h : 1 + r ^ 2 ≠ 0 := by positivity
  field_simp [h]; ring

private lemma h4b1_r_s2_mem2 {r : ℝ} :
    ((r ^ 2 - 1) / (1 + r ^ 2)) ^ 2 + (2 / (1 + r ^ 2) * r) ^ 2 = 1 := by
  have h : 1 + r ^ 2 ≠ 0 := by positivity
  field_simp [h]; ring

private lemma h4b1_r_one_add_frac {u : ℝ} (h : 1 + u ≠ 0) :
    1 + (1 - u) / (1 + u) = 2 / (1 + u) := by
  field_simp [h]; ring

private lemma h4b1_r_one_sub_frac {u : ℝ} (h : 1 + u ≠ 0) :
    1 - (u - 1) / (1 + u) = 2 / (1 + u) := by
  field_simp [h]; ring

private lemma h4b1_r_inv_frac1 {u : ℝ} (hu : u ≠ 0) :
    (1 - u) / (1 + u) = (u⁻¹ - 1) / (1 + u⁻¹) := by
  rw [← mul_div_mul_right (u⁻¹ - 1) (1 + u⁻¹) hu, sub_mul, add_mul, inv_mul_cancel₀ hu,
    one_mul, add_comm]

private lemma h4b1_r_inv_frac2 {u : ℝ} (hu : u ≠ 0) :
    (u - 1) / (1 + u) = (1 - u⁻¹) / (1 + u⁻¹) := by
  rw [← mul_div_mul_right (1 - u⁻¹) (1 + u⁻¹) hu, sub_mul, add_mul, inv_mul_cancel₀ hu,
    one_mul, add_comm]

private lemma h4b1_r_inv_coeff {u : ℝ} (hu : u ≠ 0) :
    2 / (1 + u⁻¹) / u = 2 / (1 + u) := by
  rw [div_div, add_mul, one_mul, inv_mul_cancel₀ hu, add_comm]

private lemma h4b1_r_surj_norm {a b : ℝ} (hb : b ≠ 0) : a * b / b ^ 2 = a / b := by
  field_simp [hb]

private lemma h4b1_r_surj_one_add_sub {t : ℝ} (h : 1 - t ≠ 0) :
    1 + (1 + t) / (1 - t) = 2 / (1 - t) := by
  field_simp [h]; ring

private lemma h4b1_r_surj_x1 {t : ℝ} (h : 1 + t ≠ 0) :
    (1 - (1 - t) / (1 + t)) / (1 + (1 - t) / (1 + t)) = t := by
  field_simp [h]; ring

private lemma h4b1_r_surj_x2 {t : ℝ} (h : 1 - t ≠ 0) :
    ((1 + t) / (1 - t) - 1) / (1 + (1 + t) / (1 - t)) = t := by
  field_simp [h]; ring

private lemma h4b1_r_two_div_two_div {d : ℝ} : (2 : ℝ) / (2 / d) = d := by
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ d two_ne_zero]

private lemma p1ToS2_mem (b : Bool) (z : ℂ) : p1ToS2 b z ∈ h4b1S2 := by
  change (p1ToS2 b z).1 ^ 2 + ‖(p1ToS2 b z).2‖ ^ 2 = 1
  cases b <;> dsimp only [p1ToS2]
  · simp only [Bool.false_eq_true, ↓reduceIte, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 / (1 + ‖z‖ ^ 2))]
    exact h4b1_r_s2_mem1
  · simp only [↓reduceIte, norm_mul, Complex.norm_real, norm_star,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 / (1 + ‖z‖ ^ 2))]
    exact h4b1_r_s2_mem2

private lemma p1ToS2_eq_iff (a a' : Bool) (z z' : ℂ) :
    p1ToS2 a z = p1ToS2 a' z' ↔ P1Same a z a' z' := by
  have hfalse_rec : ∀ w : ℂ, (1 : ℝ) + (p1ToS2 false w).1 = 2 / (1 + ‖w‖ ^ 2) ∧
      (p1ToS2 false w).2 / ((1 + (p1ToS2 false w).1 : ℝ) : ℂ) = w := fun w => by
    have hd : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
    have h1 : 1 + (p1ToS2 false w).1 = 2 / (1 + ‖w‖ ^ 2) := by
      dsimp only [p1ToS2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact h4b1_r_one_add_frac hd.ne'
    refine ⟨h1, ?_⟩
    rw [h1]
    have hne : ((2 / (1 + ‖w‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    dsimp only [p1ToS2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact mul_div_cancel_left₀ w hne
  have htrue_rec : ∀ w : ℂ, (1 : ℝ) - (p1ToS2 true w).1 = 2 / (1 + ‖w‖ ^ 2) ∧
      star ((p1ToS2 true w).2) / ((1 - (p1ToS2 true w).1 : ℝ) : ℂ) = w := fun w => by
    have hd : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
    have h1 : 1 - (p1ToS2 true w).1 = 2 / (1 + ‖w‖ ^ 2) := by
      dsimp only [p1ToS2]; simp only [↓reduceIte]; exact h4b1_r_one_sub_frac hd.ne'
    refine ⟨h1, ?_⟩
    rw [h1]
    have hne : ((2 / (1 + ‖w‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    dsimp only [p1ToS2]
    simp only [↓reduceIte, star_mul', star_star]
    simp only [Complex.star_def, Complex.conj_ofReal]
    exact mul_div_cancel_left₀ w hne
  constructor
  · intro heq
    cases a <;> cases a'
    · left; refine ⟨rfl, ?_⟩
      rw [← (hfalse_rec z).2, ← (hfalse_rec z').2, heq]
    · right
      have h1 : (1 : ℝ) + (p1ToS2 false z).1 > 0 := by
        rw [(hfalse_rec z).1]; positivity
      have h2 : (1 : ℝ) - (p1ToS2 false z).1 > 0 := by
        rw [heq, (htrue_rec z').1]; positivity
      have hmul : z * z' = 1 := by
        rw [← (hfalse_rec z).2, ← (htrue_rec z').2, ← heq]
        set p := p1ToS2 false z
        have hp : p.1 ^ 2 + ‖p.2‖ ^ 2 = 1 := p1ToS2_mem false z
        have hws : p.2 * star p.2 = ((‖p.2‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [div_mul_div_comm, hws, ← Complex.ofReal_mul]
        have hsq : ‖p.2‖ ^ 2 = (1 + p.1) * (1 - p.1) := by linear_combination hp
        rw [hsq, div_self (Complex.ofReal_ne_zero.mpr (mul_ne_zero h1.ne' h2.ne'))]
      have hz : z ≠ 0 := fun hz0 => by rw [hz0, zero_mul] at hmul; exact zero_ne_one hmul
      exact ⟨by decide, hz, eq_inv_of_mul_eq_one_right hmul⟩
    · right
      have h1 : (1 : ℝ) + (p1ToS2 true z).1 > 0 := by
        rw [heq, (hfalse_rec z').1]; positivity
      have h2 : (1 : ℝ) - (p1ToS2 true z).1 > 0 := by
        rw [(htrue_rec z).1]; positivity
      have hmul : z * z' = 1 := by
        rw [← (htrue_rec z).2, ← (hfalse_rec z').2, ← heq]
        set p := p1ToS2 true z
        have hp : p.1 ^ 2 + ‖p.2‖ ^ 2 = 1 := p1ToS2_mem true z
        have hws : star p.2 * p.2 = ((‖p.2‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [div_mul_div_comm, hws, ← Complex.ofReal_mul]
        have hsq : ‖p.2‖ ^ 2 = (1 - p.1) * (1 + p.1) := by linear_combination hp
        rw [hsq, div_self (Complex.ofReal_ne_zero.mpr (mul_ne_zero h2.ne' h1.ne'))]
      have hz : z ≠ 0 := fun hz0 => by rw [hz0, zero_mul] at hmul; exact zero_ne_one hmul
      exact ⟨by decide, hz, eq_inv_of_mul_eq_one_right hmul⟩
    · left; refine ⟨rfl, ?_⟩
      rw [← (htrue_rec z).2, ← (htrue_rec z').2, heq]
  · rintro (⟨rfl, rfl⟩ | ⟨hne, hz, rfl⟩)
    · rfl
    · have hzn : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
      have hzn2 : (0 : ℝ) < ‖z‖ ^ 2 := by positivity
      have hstar_inv : star (z⁻¹) = z / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        have hmul : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hneC : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzn2.ne'
        rw [eq_div_iff hneC, ← hmul, mul_comm z (star z), ← mul_assoc, star_inv₀,
          inv_mul_cancel₀ (star_ne_zero.mpr hz), one_mul]
      have h1 : (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) = (‖z⁻¹‖ ^ 2 - 1) / (1 + ‖z⁻¹‖ ^ 2) := by
        rw [norm_inv, inv_pow]; exact h4b1_r_inv_frac1 hzn2.ne'
      have h2 : ((2 / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * z =
          ((2 / (1 + ‖z⁻¹‖ ^ 2) : ℝ) : ℂ) * star (z⁻¹) := by
        rw [hstar_inv, norm_inv, inv_pow]
        have hcoeff := h4b1_r_inv_coeff hzn2.ne'
        rw [← hcoeff, Complex.ofReal_div]
        ring
      cases a <;> cases a'
      · exact (hne rfl).elim
      · exact Prod.ext h1 h2
      · have h1' : (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) = (1 - ‖z⁻¹‖ ^ 2) / (1 + ‖z⁻¹‖ ^ 2) := by
          rw [norm_inv, inv_pow]; exact h4b1_r_inv_frac2 hzn2.ne'
        have h2' : ((2 / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * star z =
            ((2 / (1 + ‖z⁻¹‖ ^ 2) : ℝ) : ℂ) * z⁻¹ := by
          have hinv : z⁻¹ = star z / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
            have hmul : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            have hneC : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzn2.ne'
            rw [eq_div_iff hneC, ← hmul, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
          rw [norm_inv, inv_pow, hinv]
          have hcoeff := h4b1_r_inv_coeff hzn2.ne'
          rw [← hcoeff, Complex.ofReal_div]
          ring
        exact Prod.ext h1' h2'
      · exact (hne rfl).elim

private def p1p1ToModel (a b : Bool) (z : ℂ × ℂ) : H4b1SkyModel :=
  ⟨(p1ToS2 a z.1, p1ToS2 b z.2), ⟨p1ToS2_mem a z.1, p1ToS2_mem b z.2⟩⟩

private lemma p1p1ToModel_eq_iff (a b a' b' : Bool) (z z' : ℂ × ℂ) :
    p1p1ToModel a b z = p1p1ToModel a' b' z' ↔ P1P1Same a b z a' b' z' := by
  simp only [p1p1ToModel, Subtype.mk.injEq, Prod.mk.injEq, p1ToS2_eq_iff, P1P1Same]

private lemma p1ToS2_surj (p : ℝ × ℂ) (hp : p ∈ h4b1S2) :
    (p.1 > -1 → p1ToS2 false (p.2 / ((1 + p.1 : ℝ) : ℂ)) = p) ∧
    (p.1 < 1 → p1ToS2 true (star p.2 / ((1 - p.1 : ℝ) : ℂ)) = p) := by
  have hsq : p.1 ^ 2 + ‖p.2‖ ^ 2 = 1 := hp
  constructor
  · intro ht
    have hpos : 0 < 1 + p.1 := by linarith only [ht]
    have hn : ‖p.2 / ((1 + p.1 : ℝ) : ℂ)‖ ^ 2 = (1 - p.1) / (1 + p.1) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_pow]
      have h1 : ‖p.2‖ ^ 2 = (1 - p.1) * (1 + p.1) := by linear_combination hsq
      rw [h1]; exact h4b1_r_surj_norm hpos.ne'
    have h1p : 1 + ‖p.2 / ((1 + p.1 : ℝ) : ℂ)‖ ^ 2 = 2 / (1 + p.1) := by
      rw [hn]; exact h4b1_r_one_add_frac hpos.ne'
    refine Prod.ext ?_ ?_
    · simp only [p1ToS2, Bool.false_eq_true, ↓reduceIte, hn]
      exact h4b1_r_surj_x1 hpos.ne'
    · simp only [p1ToS2, Bool.false_eq_true, ↓reduceIte, h1p]
      rw [h4b1_r_two_div_two_div, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
  · intro ht
    have hpos : 0 < 1 - p.1 := by linarith only [ht]
    have hn : ‖star p.2 / ((1 - p.1 : ℝ) : ℂ)‖ ^ 2 = (1 + p.1) / (1 - p.1) := by
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_pow]
      have h1 : ‖p.2‖ ^ 2 = (1 + p.1) * (1 - p.1) := by linear_combination hsq
      rw [h1]; exact h4b1_r_surj_norm hpos.ne'
    have h1p : 1 + ‖star p.2 / ((1 - p.1 : ℝ) : ℂ)‖ ^ 2 = 2 / (1 - p.1) := by
      rw [hn]; exact h4b1_r_surj_one_add_sub hpos.ne'
    refine Prod.ext ?_ ?_
    · simp only [p1ToS2, ↓reduceIte, hn]
      exact h4b1_r_surj_x2 hpos.ne'
    · dsimp only [p1ToS2]
      simp only [↓reduceIte]
      rw [h1p, star_div₀, star_star, Complex.star_def, Complex.conj_ofReal,
        h4b1_r_two_div_two_div, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]

private lemma p1p1ToModel_surj (m : H4b1SkyModel) :
    ∃ (a b : Bool) (z : ℂ × ℂ), p1p1ToModel a b z = m := by
  rcases le_or_gt (0 : ℝ) m.1.1.1 with h1 | h1 <;>
  rcases le_or_gt (0 : ℝ) m.1.2.1 with h2 | h2
  · exact ⟨false, false, (m.1.1.2 / ((1 + m.1.1.1 : ℝ) : ℂ), m.1.2.2 / ((1 + m.1.2.1 : ℝ) : ℂ)),
      Subtype.ext (Prod.ext ((p1ToS2_surj _ m.2.1).1 (by linarith)) ((p1ToS2_surj _ m.2.2).1 (by linarith)))⟩
  · exact ⟨false, true, (m.1.1.2 / ((1 + m.1.1.1 : ℝ) : ℂ), star m.1.2.2 / ((1 - m.1.2.1 : ℝ) : ℂ)),
      Subtype.ext (Prod.ext ((p1ToS2_surj _ m.2.1).1 (by linarith)) ((p1ToS2_surj _ m.2.2).2 (by linarith)))⟩
  · exact ⟨true, false, (star m.1.1.2 / ((1 - m.1.1.1 : ℝ) : ℂ), m.1.2.2 / ((1 + m.1.2.1 : ℝ) : ℂ)),
      Subtype.ext (Prod.ext ((p1ToS2_surj _ m.2.1).2 (by linarith)) ((p1ToS2_surj _ m.2.2).1 (by linarith)))⟩
  · exact ⟨true, true, (star m.1.1.2 / ((1 - m.1.1.1 : ℝ) : ℂ), star m.1.2.2 / ((1 - m.1.2.1 : ℝ) : ℂ)),
      Subtype.ext (Prod.ext ((p1ToS2_surj _ m.2.1).2 (by linarith)) ((p1ToS2_surj _ m.2.2).2 (by linarith)))⟩

/-- Local continuous section of `p1p1ToModel` near any `m : H4b1SkyModel`. -/
private lemma p1p1ToModel_local_section (m : H4b1SkyModel) :
    ∃ (a b : Bool) (U : Set H4b1SkyModel) (sec : H4b1SkyModel → ℂ × ℂ),
      IsOpen U ∧ m ∈ U ∧ ContinuousOn sec U ∧ ∀ m' ∈ U, p1p1ToModel a b (sec m') = m' := by
  have h1 : ∃ (a : Bool) (U1 : Set (ℝ × ℂ)) (s1 : ℝ × ℂ → ℂ),
      IsOpen U1 ∧ m.1.1 ∈ U1 ∧ ContinuousOn s1 U1 ∧
      ∀ p ∈ U1, p ∈ h4b1S2 → p1ToS2 a (s1 p) = p := by
    by_cases h : -1 < m.1.1.1
    · refine ⟨false, {p : ℝ × ℂ | -1 < p.1}, fun p => p.2 / ((1 + p.1 : ℝ) : ℂ),
        isOpen_lt continuous_const continuous_fst, h, ?_, fun p hp hS => (p1ToS2_surj p hS).1 hp⟩
      exact continuousOn_snd.div
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)).continuousOn
        fun p hp => Complex.ofReal_ne_zero.mpr (by linarith [show -1 < p.1 from hp])
    · refine ⟨true, {p : ℝ × ℂ | p.1 < 1}, fun p => star p.2 / ((1 - p.1 : ℝ) : ℂ),
        isOpen_lt continuous_fst continuous_const, show m.1.1.1 < 1 by linarith [not_lt.mp h], ?_,
        fun p hp hS => (p1ToS2_surj p hS).2 hp⟩
      exact (continuous_star.comp continuous_snd).continuousOn.div
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn
        fun p hp => Complex.ofReal_ne_zero.mpr (by linarith [show p.1 < 1 from hp])
  have h2 : ∃ (b : Bool) (U2 : Set (ℝ × ℂ)) (s2 : ℝ × ℂ → ℂ),
      IsOpen U2 ∧ m.1.2 ∈ U2 ∧ ContinuousOn s2 U2 ∧
      ∀ p ∈ U2, p ∈ h4b1S2 → p1ToS2 b (s2 p) = p := by
    by_cases h : -1 < m.1.2.1
    · refine ⟨false, {p : ℝ × ℂ | -1 < p.1}, fun p => p.2 / ((1 + p.1 : ℝ) : ℂ),
        isOpen_lt continuous_const continuous_fst, h, ?_, fun p hp hS => (p1ToS2_surj p hS).1 hp⟩
      exact continuousOn_snd.div
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)).continuousOn
        fun p hp => Complex.ofReal_ne_zero.mpr (by linarith [show -1 < p.1 from hp])
    · refine ⟨true, {p : ℝ × ℂ | p.1 < 1}, fun p => star p.2 / ((1 - p.1 : ℝ) : ℂ),
        isOpen_lt continuous_fst continuous_const, show m.1.2.1 < 1 by linarith [not_lt.mp h], ?_,
        fun p hp hS => (p1ToS2_surj p hS).2 hp⟩
      exact (continuous_star.comp continuous_snd).continuousOn.div
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn
        fun p hp => Complex.ofReal_ne_zero.mpr (by linarith [show p.1 < 1 from hp])
  obtain ⟨a, U1, s1, hOU1, hm1, hs1, hsec1⟩ := h1
  obtain ⟨b, U2, s2, hOU2, hm2, hs2, hsec2⟩ := h2
  let U : Set H4b1SkyModel := {m' | m'.1.1 ∈ U1 ∧ m'.1.2 ∈ U2}
  let sec : H4b1SkyModel → ℂ × ℂ := fun m' => (s1 m'.1.1, s2 m'.1.2)
  refine ⟨a, b, U, sec,
    (hOU1.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (hOU2.preimage (continuous_snd.comp continuous_subtype_val)),
    ⟨hm1, hm2⟩, ?_, fun m' hm' => Subtype.ext (Prod.ext (hsec1 _ hm'.1 m'.2.1) (hsec2 _ hm'.2 m'.2.2))⟩
  exact (hs1.comp (continuous_fst.comp continuous_subtype_val).continuousOn fun _ hm' => hm'.1).prodMk
    (hs2.comp (continuous_snd.comp continuous_subtype_val).continuousOn fun _ hm' => hm'.2)

private lemma h4b1SkyModel_compact : IsCompact (Set.univ : Set H4b1SkyModel) := by
  have hS2_closed : IsClosed h4b1S2 :=
    isClosed_eq ((continuous_fst.pow 2).add (continuous_norm.comp continuous_snd |>.pow 2)) continuous_const
  have hS2_sub : h4b1S2 ⊆ Metric.closedBall (0 : ℝ × ℂ) 1 := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hsq : p.1 ^ 2 + ‖p.2‖ ^ 2 = 1 := hp
    have h1 : |p.1| ≤ 1 := by nlinarith [sq_abs p.1, sq_nonneg ‖p.2‖]
    have h2 : ‖p.2‖ ≤ 1 := by nlinarith [sq_nonneg p.1, norm_nonneg p.2]
    exact max_le (by simpa [Real.norm_eq_abs] using h1) h2
  have hS2_comp : IsCompact h4b1S2 :=
    (isCompact_closedBall (0 : ℝ × ℂ) 1).of_isClosed_subset hS2_closed hS2_sub
  have hProd : IsCompact (h4b1S2 ×ˢ h4b1S2) := hS2_comp.prod hS2_comp
  exact (isCompact_iff_compactSpace.mp hProd).isCompact_univ

/-- Sky Cover Tube Lemma: if open chart subsets `V a ⊆ C.U (p a)` cover the central sky `C.Q 0`,
they continue to cover `C.Q x` for all `x` in an open neighborhood `W_cov` of `0 : MPt`. -/
private lemma h4b1_sky_cover_tube
    (hOsgood : T_holo_osgood)
    {ι κ : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {α : ι → P9Pt → (P9Pt →L[ℂ] ℂ)} {c : ι → ι → P9Pt → ℂ}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt}
    (hInc : IsSkyIncidence U O φ α c Q)
    (p : κ → ι) (V : κ → Set P9Pt)
    (hOV : ∀ a : κ, IsOpen (V a))
    (hCov0 : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ∃ a : κ, AtlasInChart O (Q 0 ab1 ab2 z) (p a) ∧ atlasCoord φ (Q 0 ab1 ab2 z) (p a) ∈ V a) :
    ∃ W_cov : Set MPt, IsOpen W_cov ∧ (0 : MPt) ∈ W_cov ∧
      (∀ x ∈ W_cov, IsSkyAt O φ α c Q x) ∧
      (∀ a b, IsAtlasHolOn O φ (W_cov ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2)) ∧
      ∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∃ a : κ, AtlasInChart O (Q x ab1 ab2 z) (p a) ∧ atlasCoord φ (Q x ab1 ab2 z) (p a) ∈ V a := by
  have hAtlas := hInc.1
  obtain ⟨W_hol, hW_hol_nhds, hQ_hol⟩ := hInc.2.2.1
  obtain ⟨W_sky, hW_sky_sub, hOW_sky, h0W_sky⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem hW_hol_nhds hInc.2.2.2)
  have hHol_sky : ∀ a b, IsAtlasHolOn O φ (W_sky ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2) := fun a b y hy =>
    hQ_hol a b y ⟨(hW_sky_sub hy.1).1, hy.2⟩
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hChartTube : ∀ ab1 ab2 : Bool,
      ∃ W_ab : Set MPt, IsOpen W_ab ∧ (0 : MPt) ∈ W_ab ∧ W_ab ⊆ W_sky ∧
        ∀ x ∈ W_ab, ∀ z ∈ K,
          ∃ a : κ, AtlasInChart O (Q x ab1 ab2 z) (p a) ∧ atlasCoord φ (Q x ab1 ab2 z) (p a) ∈ V a := by
    intro ab1 ab2
    let D_a : κ → Set (MPt × (ℂ × ℂ)) := fun a =>
      {q | (q.1 ∈ W_sky ∧ AtlasInChart O (Q q.1 ab1 ab2 q.2) (p a)) ∧
        atlasCoord φ (Q q.1 ab1 ab2 q.2) (p a) ∈ V a}
    have hOD_a : ∀ a : κ, IsOpen (D_a a) := fun a => by
      obtain ⟨hO1, hAn1⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas hOW_sky hHol_sky ab1 ab2 (p a)
      exact hAn1.continuousOn.isOpen_inter_preimage hO1 (hOV a)
    let D_all : Set (MPt × (ℂ × ℂ)) := ⋃ a : κ, D_a a
    have hOD_all : IsOpen D_all := isOpen_iUnion hOD_a
    have hSub : ({(0 : MPt)} ×ˢ K) ⊆ D_all := by
      rintro ⟨x, z⟩ ⟨hx0, _⟩
      rw [Set.mem_singleton_iff] at hx0; subst hx0
      obtain ⟨a, haIn, haV⟩ := hCov0 ab1 ab2 z
      exact Set.mem_iUnion.mpr ⟨a, ⟨⟨h0W_sky, haIn⟩, haV⟩⟩
    obtain ⟨W1, V1, hOW1, _, h0W1, hKV1, hProdSub⟩ :=
      generalized_tube_lemma isCompact_singleton hK_comp hOD_all hSub
    refine ⟨W1 ∩ W_sky, hOW1.inter hOW_sky, ⟨h0W1 (Set.mem_singleton _), h0W_sky⟩,
      fun _ h => h.2, fun x hx z hz => ?_⟩
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hProdSub (show (x, z) ∈ W1 ×ˢ V1 from ⟨hx.1, hKV1 hz⟩))
    exact ⟨a, ha.1.2, ha.2⟩
  choose W_ab hOW_ab h0W_ab hSub_ab hProp_ab using hChartTube
  let W_cov : Set MPt :=
    W_ab false false ∩ W_ab true false ∩ W_ab false true ∩ W_ab true true
  have hOW_cov : IsOpen W_cov :=
    (((hOW_ab false false).inter (hOW_ab true false)).inter (hOW_ab false true)).inter (hOW_ab true true)
  have h0W_cov : (0 : MPt) ∈ W_cov :=
    ⟨⟨⟨h0W_ab false false, h0W_ab true false⟩, h0W_ab false true⟩, h0W_ab true true⟩
  have hW_cov_sky : W_cov ⊆ W_sky := fun _ hx => hSub_ab false false hx.1.1.1
  refine ⟨W_cov, hOW_cov, h0W_cov, fun x hx => (hW_sky_sub (hW_cov_sky hx)).2,
    fun a b y hy => hHol_sky a b y ⟨hW_cov_sky hy.1, hy.2⟩, ?_⟩
  intro x hx ab1 ab2 z
  obtain ⟨ab1', ab2', z', hSameP1, hn1, hn2⟩ := h4b1_p1p1_norm_le_one ab1 ab2 z
  have hz'K : z' ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hn1,
    by simpa [Metric.mem_closedBall, dist_zero_right] using hn2⟩
  have hxab' : x ∈ W_ab ab1' ab2' := by
    cases ab1' <;> cases ab2'
    · exact hx.1.1.1
    · exact hx.1.2
    · exact hx.1.1.2
    · exact hx.2
  obtain ⟨a, haIn, haV⟩ := hProp_ab ab1' ab2' x hxab' z' hz'K
  have hSky := (hW_sky_sub (hW_cov_sky hx)).2
  have hSameQ : AtlasSame O φ (Q x ab1 ab2 z) (Q x ab1' ab2' z') :=
    hSky.1 ab1 ab2 z ab1' ab2' z' hSameP1
  have hTrans := h4b1_atlas_same_inChart hAtlas hSameQ haIn
  exact ⟨a, hTrans.1, by rw [hTrans.2]; exact haV⟩

/-- Open affine patch domain in `H4b1SkyModel = S² × S²` for `τ : P1P1Chart`. -/
private def h4b1AffDom (τ : P1P1Chart) : Set H4b1SkyModel :=
  {m | (if τ.1 then m.1.1.1 < 1 else -1 < m.1.1.1) ∧
       (if τ.2 then m.1.2.1 < 1 else -1 < m.1.2.1)}

/-- Continuous stereographic chart coordinate `H4b1SkyModel → ℂ × ℂ` on `h4b1AffDom τ`. -/
private def h4b1AffCoord (τ : P1P1Chart) (m : H4b1SkyModel) : ℂ × ℂ :=
  ((if τ.1 then star m.1.1.2 / ((1 - m.1.1.1 : ℝ) : ℂ)
    else m.1.1.2 / ((1 + m.1.1.1 : ℝ) : ℂ)),
   (if τ.2 then star m.1.2.2 / ((1 - m.1.2.1 : ℝ) : ℂ)
    else m.1.2.2 / ((1 + m.1.2.1 : ℝ) : ℂ)))

private lemma h4b1AffDom_isOpen (τ : P1P1Chart) : IsOpen (h4b1AffDom τ) := by
  rcases τ with ⟨t1, t2⟩
  have h1 : IsOpen {m : H4b1SkyModel | if t1 then m.1.1.1 < 1 else -1 < m.1.1.1} := by
    cases t1
    · exact isOpen_lt continuous_const (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
    · exact isOpen_lt (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)) continuous_const
  have h2 : IsOpen {m : H4b1SkyModel | if t2 then m.1.2.1 < 1 else -1 < m.1.2.1} := by
    cases t2
    · exact isOpen_lt continuous_const (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    · exact isOpen_lt (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)) continuous_const
  exact h1.inter h2

private lemma h4b1AffCoord_continuousOn (τ : P1P1Chart) :
    ContinuousOn (h4b1AffCoord τ) (h4b1AffDom τ) := by
  rcases τ with ⟨t1, t2⟩
  have hc1 : ContinuousOn (fun m : H4b1SkyModel => (h4b1AffCoord (t1, t2) m).1) (h4b1AffDom (t1, t2)) := by
    cases t1
    · simp only [h4b1AffCoord, Bool.false_eq_true, ↓reduceIte]
      exact (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).continuousOn.div
        (Complex.continuous_ofReal.comp (continuous_const.add
          (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))).continuousOn
        fun m hm => Complex.ofReal_ne_zero.mpr (by linarith [show -1 < m.1.1.1 from hm.1])
    · simp only [h4b1AffCoord, ↓reduceIte]
      exact (continuous_star.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).continuousOn.div
        (Complex.continuous_ofReal.comp (continuous_const.sub
          (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))).continuousOn
        fun m hm => Complex.ofReal_ne_zero.mpr (by linarith [show m.1.1.1 < 1 from hm.1])
  have hc2 : ContinuousOn (fun m : H4b1SkyModel => (h4b1AffCoord (t1, t2) m).2) (h4b1AffDom (t1, t2)) := by
    cases t2
    · simp only [h4b1AffCoord, Bool.false_eq_true, ↓reduceIte]
      exact (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.div
        (Complex.continuous_ofReal.comp (continuous_const.add
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))).continuousOn
        fun m hm => Complex.ofReal_ne_zero.mpr (by linarith [show -1 < m.1.2.1 from hm.2])
    · simp only [h4b1AffCoord, ↓reduceIte]
      exact (continuous_star.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).continuousOn.div
        (Complex.continuous_ofReal.comp (continuous_const.sub
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))).continuousOn
        fun m hm => Complex.ofReal_ne_zero.mpr (by linarith [show m.1.2.1 < 1 from hm.2])
  exact hc1.prodMk hc2

private lemma h4b1AffCoord_inv (τ : P1P1Chart) (m : H4b1SkyModel) (hm : m ∈ h4b1AffDom τ) :
    p1p1ToModel τ.1 τ.2 (h4b1AffCoord τ m) = m := by
  rcases τ with ⟨t1, t2⟩
  refine Subtype.ext (Prod.ext ?_ ?_)
  · cases t1
    · exact (p1ToS2_surj _ m.2.1).1 hm.1
    · exact (p1ToS2_surj _ m.2.1).2 hm.1
  · cases t2
    · exact (p1ToS2_surj _ m.2.2).1 hm.2
    · exact (p1ToS2_surj _ m.2.2).2 hm.2

private lemma h4b1AffDom_iff (ab1 ab2 : Bool) (z : ℂ × ℂ) (τ : P1P1Chart) :
    p1p1ToModel ab1 ab2 z ∈ h4b1AffDom τ ↔ (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) := by
  have hFac : ∀ (a t : Bool) (w : ℂ),
      (if t then (p1ToS2 a w).1 < 1 else -1 < (p1ToS2 a w).1) ↔ (a ≠ t → w ≠ 0) := by
    intro a t w
    have hd : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
    cases a <;> cases t <;> dsimp only [p1ToS2] <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · constructor
      · intro _ h; exact (h rfl).elim
      · intro _; rw [lt_div_iff₀ hd]; nlinarith
    · constructor
      · intro hlt _ hw; subst hw; norm_num at hlt
      · intro hne; have hw := hne (by decide)
        have hpos : 0 < ‖w‖ ^ 2 := by positivity
        rw [div_lt_iff₀ hd]; nlinarith
    · constructor
      · intro hlt _ hw; subst hw; norm_num at hlt
      · intro hne; have hw := hne (by decide)
        have hpos : 0 < ‖w‖ ^ 2 := by positivity
        rw [lt_div_iff₀ hd]; nlinarith
    · constructor
      · intro _ h; exact (h rfl).elim
      · intro _; rw [div_lt_iff₀ hd]; nlinarith
  exact and_congr (hFac ab1 τ.1 z.1) (hFac ab2 τ.2 z.2)

private lemma h4b1AffCoord_p1p1 (ab1 ab2 : Bool) (z : ℂ × ℂ) (τ : P1P1Chart)
    (hm : p1p1ToModel ab1 ab2 z ∈ h4b1AffDom τ) :
    h4b1AffCoord τ (p1p1ToModel ab1 ab2 z) = p1p1Coord (ab1, ab2) τ z := by
  have hEq := h4b1AffCoord_inv τ (p1p1ToModel ab1 ab2 z) hm
  have hP1 : P1P1Same τ.1 τ.2 (h4b1AffCoord τ (p1p1ToModel ab1 ab2 z)) ab1 ab2 z :=
    (p1p1ToModel_eq_iff _ _ _ _ _ _).mp hEq
  refine Prod.ext ?_ ?_
  · rcases hP1.1 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · simp [p1p1Coord, p1FactorCoord, h1, h2]
    · simp [p1p1Coord, p1FactorCoord, Ne.symm h1, h3]
  · rcases hP1.2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · simp [p1p1Coord, p1FactorCoord, h1, h2]
    · simp [p1p1Coord, p1FactorCoord, Ne.symm h1, h3]

/-! ### Section 3B: Shared Calibrated-Affine Pullback & Refinement Builder -/

private lemma h4b1_iteratedDeriv_const_mul (c : ℂ) (f : ℂ → ℂ) :
    ∀ n : ℕ, iteratedDeriv n (fun u => c * f u) = fun u => c * iteratedDeriv n f u
  | 0 => rfl
  | n + 1 => by
    funext u
    rw [iteratedDeriv_succ, h4b1_iteratedDeriv_const_mul c f n, iteratedDeriv_succ,
      deriv_const_mul_field]

private def H4b1PBProps (Lam : ℂ) {ι : Type} {n : ℕ}
    (C : CalibratedAffineTuple ι) (p : Fin n → ι)
    (U' V' : Fin n → Set P9Pt) (ψ ψInv : Fin n → P9Pt → P9Pt) (lam : Fin n → P9Pt → ℂ) : Prop :=
  IsCalibratedAffineObject Lam C ∧
  (∀ a, IsOpen (U' a)) ∧ (∀ a, IsOpen (V' a)) ∧ (∀ a, V' a ⊆ C.U (p a)) ∧
  (∀ a, AnalyticOnNhd ℂ (ψ a) (U' a)) ∧
  (∀ a, AnalyticOnNhd ℂ (ψInv a) (V' a)) ∧
  (∀ a, AnalyticOnNhd ℂ (lam a) (U' a)) ∧
  (∀ a, Set.MapsTo (ψ a) (U' a) (V' a)) ∧
  (∀ a, Set.MapsTo (ψInv a) (V' a) (U' a)) ∧
  (∀ a, ∀ w ∈ U' a, ψInv a (ψ a w) = w) ∧
  (∀ a, ∀ y ∈ V' a, ψ a (ψInv a y) = y) ∧
  (∀ a, ∀ w ∈ U' a, lam a w ≠ 0 ∧
    ∀ v : P9Pt, C.alpha (p a) (ψ a w) (fderiv ℂ (ψ a) w v) = lam a w * p81ContactForm w v) ∧
  (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
    ∃ a : Fin n, AtlasInChart C.O (C.Q 0 ab1 ab2 z) (p a) ∧
      atlasCoord C.phi (C.Q 0 ab1 ab2 z) (p a) ∈ V' a)

private def H4b1PBCovProps {ι : Type} {n : ℕ}
    (C : CalibratedAffineTuple ι) (p : Fin n → ι) (V' : Fin n → Set P9Pt)
    (W_cov : Set MPt) : Prop :=
  IsOpen W_cov ∧ (0 : MPt) ∈ W_cov ∧
  (∀ x ∈ W_cov, IsSkyAt C.O C.phi C.alpha C.c C.Q x) ∧
  (∀ a b, IsAtlasHolOn C.O C.phi (W_cov ×ˢ Set.univ)
    (fun y : MPt × (ℂ × ℂ) => C.Q y.1 a b y.2)) ∧
  (∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
    ∃ a : Fin n, AtlasInChart C.O (C.Q x ab1 ab2 z) (p a) ∧
      atlasCoord C.phi (C.Q x ab1 ab2 z) (p a) ∈ V' a)

private abbrev h4b1PB_O' {ι : Type} {n : ℕ} (C : CalibratedAffineTuple ι) (p : Fin n → ι)
    (U' V' : Fin n → Set P9Pt) (ψ : Fin n → P9Pt → P9Pt) : Fin n → Fin n → Set P9Pt :=
  fun a b => {w ∈ U' a | ψ a w ∈ C.O (p a) (p b) ∧ C.phi (p a) (p b) (ψ a w) ∈ V' b}

private abbrev h4b1PB_phi' {ι : Type} {n : ℕ} (C : CalibratedAffineTuple ι) (p : Fin n → ι)
    (ψ ψInv : Fin n → P9Pt → P9Pt) : Fin n → Fin n → P9Pt → P9Pt :=
  fun a b w => ψInv b (C.phi (p a) (p b) (ψ a w))

private abbrev h4b1PB_alpha' {n : ℕ} : Fin n → P9Pt → (P9Pt →L[ℂ] ℂ) :=
  fun _ w => p81ContactFormCLM w

private abbrev h4b1PB_c' {ι : Type} {n : ℕ} (C : CalibratedAffineTuple ι) (p : Fin n → ι)
    (ψ ψInv : Fin n → P9Pt → P9Pt) (lam : Fin n → P9Pt → ℂ) : Fin n → Fin n → P9Pt → ℂ :=
  fun a b w => (lam b (h4b1PB_phi' C p ψ ψInv a b w))⁻¹ * (C.c (p a) (p b) (ψ a w) * lam a w)

private abbrev h4b1PB_a' {ι : Type} {n : ℕ} (C : CalibratedAffineTuple ι) (p : Fin n → ι)
    (ψ ψInv : Fin n → P9Pt → P9Pt) (lam : Fin n → P9Pt → ℂ) : Fin n → Fin n → P9Pt → ℂ :=
  fun a b w => lam b (h4b1PB_phi' C p ψ ψInv a b w) * C.a (p a) (p b) (ψ a w)

private def h4b1PB_Q' {ι : Type} {n : ℕ} (C : CalibratedAffineTuple ι) (hn : 0 < n)
    (p : Fin n → ι) (V' : Fin n → Set P9Pt) (ψInv : Fin n → P9Pt → P9Pt) :
    MPt → Bool → Bool → ℂ × ℂ → Fin n × P9Pt :=
  fun x ab1 ab2 z =>
    if h : ∃ a : Fin n, AtlasInChart C.O (C.Q x ab1 ab2 z) (p a) ∧
        atlasCoord C.phi (C.Q x ab1 ab2 z) (p a) ∈ V' a then
      (h.choose, ψInv h.choose (atlasCoord C.phi (C.Q x ab1 ab2 z) (p h.choose)))
    else (⟨0, hn⟩, 0)

private abbrev h4b1PB_tau' {ι : Type} {n : ℕ} (C : CalibratedAffineTuple ι) (hn : 0 < n)
    (p : Fin n → ι) (V' : Fin n → Set P9Pt) (ψ ψInv : Fin n → P9Pt → P9Pt) (lam : Fin n → P9Pt → ℂ) :
    MPt → Bool → Bool → ℂ × ℂ → Fin n → ℂ :=
  fun x ab1 ab2 z a =>
    lam a (atlasCoord (h4b1PB_phi' C p ψ ψInv) (h4b1PB_Q' C hn p V' ψInv x ab1 ab2 z) a) *
      C.tau x ab1 ab2 z (p a)

private abbrev h4b1PB_C' {ι : Type} {n : ℕ} (C : CalibratedAffineTuple ι) (hn : 0 < n)
    (p : Fin n → ι) (U' V' : Fin n → Set P9Pt) (ψ ψInv : Fin n → P9Pt → P9Pt) (lam : Fin n → P9Pt → ℂ) :
    CalibratedAffineTuple (Fin n) :=
  { U := U'
    O := h4b1PB_O' C p U' V' ψ
    phi := h4b1PB_phi' C p ψ ψInv
    alpha := h4b1PB_alpha'
    c := h4b1PB_c' C p ψ ψInv lam
    Q := h4b1PB_Q' C hn p V' ψInv
    a := h4b1PB_a' C p ψ ψInv lam
    tau := h4b1PB_tau' C hn p V' ψ ψInv lam
    e0 := C.e0
    beta0 := C.beta0 }

private abbrev h4b1PB_Vsrc_to {ι : Type} {n : ℕ} (C : CalibratedAffineTuple ι) (p : Fin n → ι)
    (V' : Fin n → Set P9Pt) : ι → Set P9Pt :=
  fun i => {y ∈ C.U i | ∃ a : Fin n, y ∈ C.O i (p a) ∧ C.phi i (p a) y ∈ V' a}

private def h4b1PB_f_to {ι : Type} {n : ℕ} (C : CalibratedAffineTuple ι) (hn : 0 < n)
    (p : Fin n → ι) (V' : Fin n → Set P9Pt) (ψInv : Fin n → P9Pt → P9Pt) :
    ι × P9Pt → Fin n × P9Pt :=
  fun q =>
    if h : ∃ a : Fin n, q.2 ∈ C.O q.1 (p a) ∧ C.phi q.1 (p a) q.2 ∈ V' a then
      (h.choose, ψInv h.choose (C.phi q.1 (p h.choose) q.2))
    else (⟨0, hn⟩, 0)

private abbrev h4b1PB_f_from {ι : Type} {n : ℕ} (p : Fin n → ι) (ψ : Fin n → P9Pt → P9Pt) :
    Fin n × P9Pt → ι × P9Pt :=
  fun q => (p q.1, ψ q.1 q.2)

private abbrev h4b1PB_h_to {ι : Type} {n : ℕ} (C : CalibratedAffineTuple ι) (hn : 0 < n)
    (p : Fin n → ι) (U' V' : Fin n → Set P9Pt) (ψ ψInv : Fin n → P9Pt → P9Pt) (lam : Fin n → P9Pt → ℂ) :
    CalibratedAffineHom ι (Fin n) :=
  { base := id
    Vsrc := h4b1PB_Vsrc_to C p V'
    Vtgt := U'
    f := h4b1PB_f_to C hn p V' ψInv
    fInv := h4b1PB_f_from p ψ
    unit := fun i a y => (lam a (ψInv a (C.phi i (p a) y)))⁻¹ * C.c i (p a) y
    shift := fun i a y => lam a (ψInv a (C.phi i (p a) y)) * C.a i (p a) y }

private abbrev h4b1PB_h_from {ι : Type} {n : ℕ} (C : CalibratedAffineTuple ι) (hn : 0 < n)
    (p : Fin n → ι) (U' V' : Fin n → Set P9Pt) (ψ ψInv : Fin n → P9Pt → P9Pt) (lam : Fin n → P9Pt → ℂ) :
    CalibratedAffineHom (Fin n) ι :=
  { base := id
    Vsrc := U'
    Vtgt := h4b1PB_Vsrc_to C p V'
    f := h4b1PB_f_from p ψ
    fInv := h4b1PB_f_to C hn p V' ψInv
    unit := fun a i w => C.c (p a) i (ψ a w) * lam a w
    shift := fun a i w => C.a (p a) i (ψ a w) }

private lemma h4b1PB_c_ne {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam) :
    ∀ i j, ∀ y ∈ C.O i j, C.c i j y ≠ 0 := by
  intro i j y hy
  have hAtlas := hPB.1.1.1
  have hLineC := hPB.1.1.2.1.1
  have h1 := hLineC.2.2 i j i y hy (hAtlas.2.2.2.2.1 i j hy)
  rw [hLineC.2.1 i y ((hAtlas.2.1 i j).2 hy)] at h1
  exact right_ne_zero_of_mul_eq_one h1

private lemma h4b1PB_atlas
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam) :
    IsHoloAtlas 5 U' (h4b1PB_O' C p U' V' ψ) (h4b1PB_phi' C p ψ ψInv) := by
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  let O' := h4b1PB_O' C p U' V' ψ
  let phi' := h4b1PB_phi' C p ψ ψInv
  refine ⟨hOU', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    have hψ_cont : ContinuousOn (ψ a) (U' a) := (hψAn a).continuousOn
    have h1 : IsOpen {w ∈ U' a | ψ a w ∈ C.O (p a) (p b)} :=
      hψ_cont.isOpen_inter_preimage (hOU' a) (hAtlas.2.1 (p a) (p b)).1
    have hcomp_cont : ContinuousOn (fun w => C.phi (p a) (p b) (ψ a w))
        {w ∈ U' a | ψ a w ∈ C.O (p a) (p b)} :=
      (hAtlas.2.2.2.1 (p a) (p b)).continuousOn.comp (hψ_cont.mono fun _ hw => hw.1)
        fun _ hw => hw.2
    have h2 := hcomp_cont.isOpen_inter_preimage h1 (hOV' b)
    have hEq : O' a b = {w ∈ U' a | ψ a w ∈ C.O (p a) (p b)} ∩
        (fun w => C.phi (p a) (p b) (ψ a w)) ⁻¹' V' b :=
      Set.ext fun w => ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    exact ⟨by change IsOpen (O' a b); rw [hEq]; exact h2, fun _ hw => hw.1⟩
  · intro a
    refine ⟨?_, ?_⟩
    · ext w; constructor
      · intro hw; exact hw.1
      · intro hw
        have hV := hψMap a hw
        have hU := hVsub a hV
        refine ⟨hw, by rw [(hAtlas.2.2.1 (p a)).1]; exact hU, ?_⟩
        rw [(hAtlas.2.2.1 (p a)).2 _ hU]; exact hV
    · intro w hw
      have hV := hψMap a hw
      dsimp only [phi', h4b1PB_phi']
      rw [(hAtlas.2.2.1 (p a)).2 _ (hVsub a hV), hLeftInv a w hw]
  · intro a b w hw
    have h1 := (hψAn a w hw.1).differentiableAt
    have h2 := (hAtlas.2.2.2.1 (p a) (p b)).differentiableAt ((hAtlas.2.1 (p a) (p b)).1.mem_nhds hw.2.1)
    have h3 := (hψInvAn b _ hw.2.2).differentiableAt
    exact (h3.comp w (h2.comp w h1)).differentiableWithinAt
  · intro a b w hw
    have hInv := hRightInv b _ hw.2.2
    refine ⟨hψInvMap b hw.2.2, ?_, ?_⟩
    · rw [hInv]; exact hAtlas.2.2.2.2.1 (p a) (p b) hw.2.1
    · rw [hInv, hAtlas.2.2.2.2.2.1 (p a) (p b) _ hw.2.1]; exact hψMap a hw.1
  · intro a b w hw
    dsimp only [phi', h4b1PB_phi']
    rw [hRightInv b _ hw.2.2, hAtlas.2.2.2.2.2.1 (p a) (p b) _ hw.2.1, hLeftInv a w hw.1]
  · intro a b d w hab hbd
    have hbd1 : phi' a b w ∈ U' b ∧ ψ b (phi' a b w) ∈ C.O (p b) (p d) ∧
        C.phi (p b) (p d) (ψ b (phi' a b w)) ∈ V' d := hbd
    dsimp only [phi', h4b1PB_phi'] at hbd1 ⊢
    rw [hRightInv b _ hab.2.2] at hbd1
    have hcoc := hAtlas.2.2.2.2.2.2.1 (p a) (p b) (p d) (ψ a w) hab.2.1 hbd1.2.1
    refine ⟨⟨hab.1, hcoc.1, by rw [← hcoc.2]; exact hbd1.2.2⟩,
      by rw [hRightInv b _ hab.2.2, hcoc.2]⟩
  · intro a b w hwU w' hw'U ⟨s, hsO, hs1, hs2⟩
    have hψa_tend : Filter.Tendsto (fun m => ψ a (s m)) Filter.atTop (𝓝 (ψ a w)) :=
      ((hψAn a w hwU).continuousAt.tendsto).comp hs1
    have hψb_tend : Filter.Tendsto (fun m => C.phi (p a) (p b) (ψ a (s m))) Filter.atTop (𝓝 (ψ b w')) := by
      have hEq : (fun m => C.phi (p a) (p b) (ψ a (s m))) = fun m => ψ b (phi' a b (s m)) := by
        funext m; exact (hRightInv b _ (hsO m).2.2).symm
      rw [hEq]
      exact ((hψAn b w' hw'U).continuousAt.tendsto).comp hs2
    have hHaus := hAtlas.2.2.2.2.2.2.2 (p a) (p b) (ψ a w) (hVsub a (hψMap a hwU))
      (ψ b w') (hVsub b (hψMap b hw'U)) ⟨fun m => ψ a (s m), fun m => (hsO m).2.1, hψa_tend, hψb_tend⟩
    refine ⟨⟨hwU, hHaus.1, by rw [hHaus.2]; exact hψMap b hw'U⟩, ?_⟩
    dsimp only [phi', h4b1PB_phi']
    rw [hHaus.2, hLeftInv b w' hw'U]

private lemma h4b1PB_contact
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam) :
    IsHoloContact U' (h4b1PB_O' C p U' V' ψ) (h4b1PB_phi' C p ψ ψInv) (@h4b1PB_alpha' n) (h4b1PB_c' C p ψ ψInv lam) := by
  have hAtlas' := h4b1PB_atlas hPB
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  have hContC := hC.1.2.1
  have hLineC := hContC.1
  let O' := h4b1PB_O' C p U' V' ψ
  let phi' := h4b1PB_phi' C p ψ ψInv
  let alpha' := @h4b1PB_alpha' n
  let c' := h4b1PB_c' C p ψ ψInv lam
  have hLine' : IsHoloLineBundle U' O' phi' c' := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b w hw
      have hphi_diff := (hAtlas'.2.2.2.1 a b).differentiableAt ((hAtlas'.2.1 a b).1.mem_nhds hw)
      have hlam_b := (hlamAn b (phi' a b w) (hψInvMap b hw.2.2)).differentiableAt
      have hlam_b_ne := (hContact b (phi' a b w) (hψInvMap b hw.2.2)).1
      have hc_diff := (hLineC.1 (p a) (p b)).differentiableAt ((hAtlas.2.1 (p a) (p b)).1.mem_nhds hw.2.1)
      have hψa_diff := (hψAn a w hw.1).differentiableAt
      have hlam_a := (hlamAn a w hw.1).differentiableAt
      exact (((hlam_b.comp w hphi_diff).inv hlam_b_ne).mul
        ((hc_diff.comp w hψa_diff).mul hlam_a)).differentiableWithinAt
    · intro a w hw
      dsimp only [c', h4b1PB_c']
      rw [(hAtlas'.2.2.1 a).2 w hw, hLineC.2.1 (p a) (ψ a w) (hVsub a (hψMap a hw)), one_mul,
        inv_mul_cancel₀ (hContact a w hw).1]
    · intro a b d w hab hbd
      have hlam_b_ne := (hContact b (phi' a b w) (hψInvMap b hab.2.2)).1
      have hψb_eq : ψ b (phi' a b w) = C.phi (p a) (p b) (ψ a w) := hRightInv b _ hab.2.2
      have hcoc_phi := (hAtlas'.2.2.2.2.2.2.1 a b d w hab hbd).2
      have hcoc_c := hLineC.2.2 (p a) (p b) (p d) (ψ a w) hab.2.1 (by rw [← hψb_eq]; exact hbd.2.1)
      dsimp only [c', h4b1PB_c']
      rw [hcoc_phi, hψb_eq]
      calc (lam d (phi' a d w))⁻¹ * (C.c (p b) (p d) (C.phi (p a) (p b) (ψ a w)) * lam b (phi' a b w)) *
            ((lam b (phi' a b w))⁻¹ * (C.c (p a) (p b) (ψ a w) * lam a w))
          = (lam d (phi' a d w))⁻¹ * ((C.c (p b) (p d) (C.phi (p a) (p b) (ψ a w)) * C.c (p a) (p b) (ψ a w)) *
              (lam b (phi' a b w) * (lam b (phi' a b w))⁻¹) * lam a w) := by ring
        _ = (lam d (phi' a d w))⁻¹ * (C.c (p a) (p d) (ψ a w) * lam a w) := by
            rw [hcoc_c, mul_inv_cancel₀ hlam_b_ne, mul_one]
  refine ⟨hLine', fun _ _ _ => (p81ContactFormCLM_hasFDerivAt _).differentiableAt.differentiableWithinAt,
    fun _ w _ hzero => by
      have := congrArg (fun L : P9Pt →L[ℂ] ℂ => L (Pi.single 0 1)) hzero
      simp [p81ContactForm] at this,
    fun _ w _ v hv hω => by
      ext m; fin_cases m
      · have h1 := hω (Pi.single 2 1) (by simp [p81ContactForm])
        have h4 := hω (Pi.single 3 1) (by simp [p81ContactForm])
        rw [formDeriv_p81ContactFormCLM] at h1 h4
        simp [p81Omega0] at h1 h4
        simp [p81ContactForm, h1, h4] at hv; exact hv
      · have h := hω (Pi.single 2 1) (by simp [p81ContactForm])
        rw [formDeriv_p81ContactFormCLM] at h; simp [p81Omega0] at h; exact h
      · have h := hω (Pi.single 1 1 - w 2 • Pi.single 0 1) (by simp [p81ContactForm])
        rw [formDeriv_p81ContactFormCLM] at h; simp [p81Omega0] at h; exact h
      · have h := hω (Pi.single 4 1 - w 3 • Pi.single 0 1) (by simp [p81ContactForm])
        rw [formDeriv_p81ContactFormCLM] at h; simp [p81Omega0] at h; exact h
      · have h := hω (Pi.single 3 1) (by simp [p81ContactForm])
        rw [formDeriv_p81ContactFormCLM] at h; simp [p81Omega0] at h; exact h,
    ?_⟩
  intro a b w hw v
  have hψb_eq : (fun z => ψ b (phi' a b z)) =ᶠ[𝓝 w] fun z => C.phi (p a) (p b) (ψ a z) := by
    filter_upwards [(hAtlas'.2.1 a b).1.mem_nhds hw] with z hz
    exact hRightInv b _ hz.2.2
  have hphi_diff := (hAtlas'.2.2.2.1 a b).differentiableAt ((hAtlas'.2.1 a b).1.mem_nhds hw)
  have hψb_diff := (hψAn b (phi' a b w) (hψInvMap b hw.2.2)).differentiableAt
  have hφC_diff := (hAtlas.2.2.2.1 (p a) (p b)).differentiableAt ((hAtlas.2.1 (p a) (p b)).1.mem_nhds hw.2.1)
  have hψa_diff := (hψAn a w hw.1).differentiableAt
  have hFdEq : fderiv ℂ (ψ b) (phi' a b w) (fderiv ℂ (phi' a b) w v) =
      fderiv ℂ (C.phi (p a) (p b)) (ψ a w) (fderiv ℂ (ψ a) w v) := by
    have h1 := (hψb_diff.hasFDerivAt.comp w hphi_diff.hasFDerivAt).congr_of_eventuallyEq hψb_eq.symm
    have h2 := hφC_diff.hasFDerivAt.comp w hψa_diff.hasFDerivAt
    simpa using congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v) (h1.unique h2)
  have hlam_b_ne := (hContact b (phi' a b w) (hψInvMap b hw.2.2)).1
  have h1 := (hContact b (phi' a b w) (hψInvMap b hw.2.2)).2 (fderiv ℂ (phi' a b) w v)
  rw [hRightInv b _ hw.2.2, hFdEq, hContC.2.2.2.2 (p a) (p b) (ψ a w) hw.2.1,
    (hContact a w hw.1).2 v] at h1
  dsimp only [alpha', c', h4b1PB_c']
  rw [p81ContactFormCLM_apply, p81ContactFormCLM_apply]
  have hmul := congrArg (fun z => (lam b (phi' a b w))⁻¹ * z) h1.symm
  simpa [← mul_assoc, inv_mul_cancel₀ hlam_b_ne] using hmul

private lemma h4b1PB_Q_char
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam)
    {W_cov : Set MPt} (hCov : H4b1PBCovProps C p V' W_cov) :
    ∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      (∃ a : Fin n, AtlasInChart (h4b1PB_O' C p U' V' ψ) ((h4b1PB_Q' C hn p V' ψInv) x ab1 ab2 z) a) ∧
      (∀ a : Fin n, AtlasInChart (h4b1PB_O' C p U' V' ψ) ((h4b1PB_Q' C hn p V' ψInv) x ab1 ab2 z) a ↔
        (AtlasInChart C.O (C.Q x ab1 ab2 z) (p a) ∧ atlasCoord C.phi (C.Q x ab1 ab2 z) (p a) ∈ V' a)) ∧
      (∀ a : Fin n, AtlasInChart (h4b1PB_O' C p U' V' ψ) ((h4b1PB_Q' C hn p V' ψInv) x ab1 ab2 z) a →
        atlasCoord (h4b1PB_phi' C p ψ ψInv) ((h4b1PB_Q' C hn p V' ψInv) x ab1 ab2 z) a = ψInv a (atlasCoord C.phi (C.Q x ab1 ab2 z) (p a)) ∧
        (h4b1PB_tau' C hn p V' ψ ψInv lam) x ab1 ab2 z a = lam a (atlasCoord (h4b1PB_phi' C p ψ ψInv) ((h4b1PB_Q' C hn p V' ψInv) x ab1 ab2 z) a) * C.tau x ab1 ab2 z (p a)) := by
  rcases hCov with ⟨hOW_cov, h0W_cov, hSky_cov, hHol_cov, hCov_x⟩
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  let O' := h4b1PB_O' C p U' V' ψ
  let phi' := h4b1PB_phi' C p ψ ψInv
  let Q' := h4b1PB_Q' C hn p V' ψInv
  intro x hx ab1 ab2 z
  have hex := hCov_x x hx ab1 ab2 z
  let a0 := hex.choose
  have ha0_in : AtlasInChart C.O (C.Q x ab1 ab2 z) (p a0) := hex.choose_spec.1
  have ha0_V : atlasCoord C.phi (C.Q x ab1 ab2 z) (p a0) ∈ V' a0 := hex.choose_spec.2
  have hQ'_eq : Q' x ab1 ab2 z = (a0, ψInv a0 (atlasCoord C.phi (C.Q x ab1 ab2 z) (p a0))) := by
    dsimp only [Q', h4b1PB_Q']; simp only [hex, ↓reduceDIte]; rfl
  have hψa0 : ψ a0 (Q' x ab1 ab2 z).2 = atlasCoord C.phi (C.Q x ab1 ab2 z) (p a0) := by
    rw [hQ'_eq]; exact hRightInv a0 _ ha0_V
  have hU0 : (Q' x ab1 ab2 z).2 ∈ U' a0 := by
    rw [hQ'_eq]; exact hψInvMap a0 ha0_V
  have hIff : ∀ a : Fin n, AtlasInChart O' (Q' x ab1 ab2 z) a ↔
      (AtlasInChart C.O (C.Q x ab1 ab2 z) (p a) ∧ atlasCoord C.phi (C.Q x ab1 ab2 z) (p a) ∈ V' a) := by
    intro a
    constructor
    · intro ha
      rw [hQ'_eq] at ha
      have ha' : ψInv a0 (atlasCoord C.phi (C.Q x ab1 ab2 z) (p a0)) ∈ U' a0 ∧
          ψ a0 (ψInv a0 (atlasCoord C.phi (C.Q x ab1 ab2 z) (p a0))) ∈ C.O (p a0) (p a) ∧
          C.phi (p a0) (p a) (ψ a0 (ψInv a0 (atlasCoord C.phi (C.Q x ab1 ab2 z) (p a0)))) ∈ V' a := ha
      rw [hRightInv a0 _ ha0_V] at ha'
      have hcoc := hAtlas.2.2.2.2.2.2.1 (C.Q x ab1 ab2 z).1 (p a0) (p a) (C.Q x ab1 ab2 z).2 ha0_in ha'.2.1
      exact ⟨hcoc.1, by simpa [atlasCoord, hcoc.2] using ha'.2.2⟩
    · rintro ⟨haIn, haV⟩
      have htr := h4b1_atlas_inChart_trans hAtlas ha0_in haIn
      rw [hQ'_eq]
      exact ⟨hψInvMap a0 ha0_V, by rw [hRightInv a0 _ ha0_V]; exact htr.1,
        by rw [hRightInv a0 _ ha0_V, htr.2]; exact haV⟩
  refine ⟨⟨a0, (hIff a0).mpr ⟨ha0_in, ha0_V⟩⟩, hIff, fun a ha => ?_⟩
  have haC := (hIff a).mp ha
  have htr := h4b1_atlas_inChart_trans hAtlas ha0_in haC.1
  refine ⟨?_, rfl⟩
  change atlasCoord phi' (Q' x ab1 ab2 z) a = _
  dsimp only [atlasCoord, phi', h4b1PB_phi']
  rw [hQ'_eq, hRightInv a0 _ ha0_V, htr.2]; rfl

private lemma h4b1PB_Q_hol (hOsgood : T_holo_osgood)
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam)
    {W_cov : Set MPt} (hCov : H4b1PBCovProps C p V' W_cov) :
    ∀ ab1 ab2, IsAtlasHolOn (h4b1PB_O' C p U' V' ψ) (h4b1PB_phi' C p ψ ψInv) (W_cov ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => (h4b1PB_Q' C hn p V' ψInv) y.1 ab1 ab2 y.2) := by
  have hQ'_char := h4b1PB_Q_char hn hPB hCov
  rcases hCov with ⟨hOW_cov, h0W_cov, hSky_cov, hHol_cov, hCov_x⟩
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  let O' := h4b1PB_O' C p U' V' ψ
  let phi' := h4b1PB_phi' C p ψ ψInv
  let Q' := h4b1PB_Q' C hn p V' ψInv
  intro ab1 ab2 y hy
  obtain ⟨⟨a, haIn⟩, hIff, hCoord⟩ := hQ'_char y.1 hy.1 ab1 ab2 y.2
  obtain ⟨hOD_a, hAn_a⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas hOW_cov hHol_cov ab1 ab2 (p a)
  have hPreV : IsOpen {q : MPt × (ℂ × ℂ) | (q.1 ∈ W_cov ∧ AtlasInChart C.O (C.Q q.1 ab1 ab2 q.2) (p a)) ∧
      atlasCoord C.phi (C.Q q.1 ab1 ab2 q.2) (p a) ∈ V' a} :=
    hAn_a.continuousOn.isOpen_inter_preimage hOD_a (hOV' a)
  have hyMem := (hIff a).mp haIn
  have hNhd := hPreV.mem_nhds ⟨⟨hy.1, hyMem.1⟩, hyMem.2⟩
  refine ⟨a, ?_, ?_⟩
  · filter_upwards [hNhd] with q hq
    exact ((hQ'_char q.1 hq.1.1 ab1 ab2 q.2).2.1 a).mpr ⟨hq.1.2, hq.2⟩
  · have hEqEv : (fun q : MPt × (ℂ × ℂ) => atlasCoord phi' (Q' q.1 ab1 ab2 q.2) a) =ᶠ[𝓝 y]
        fun q => ψInv a (atlasCoord C.phi (C.Q q.1 ab1 ab2 q.2) (p a)) := by
      filter_upwards [hNhd] with q hq
      exact ((hQ'_char q.1 hq.1.1 ab1 ab2 q.2).2.2 a
        (((hQ'_char q.1 hq.1.1 ab1 ab2 q.2).2.1 a).mpr ⟨hq.1.2, hq.2⟩)).1
    exact ((hψInvAn a _ hyMem.2).differentiableAt.comp y
      (hAn_a y ⟨hy.1, hyMem.1⟩).differentiableAt).congr_of_eventuallyEq hEqEv

private lemma h4b1PB_skyKod_rel (hOsgood : T_holo_osgood)
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam)
    {W_cov : Set MPt} (hCov : H4b1PBCovProps C p V' W_cov) :
    ∀ x ∈ W_cov, ∀ (v : MPt) (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : Fin n),
      AtlasInChart (h4b1PB_O' C p U' V' ψ) ((h4b1PB_Q' C hn p V' ψInv) x ab1 ab2 z) a →
      skyKod (h4b1PB_phi' C p ψ ψInv) (@h4b1PB_alpha' n) (h4b1PB_Q' C hn p V' ψInv) x v ab1 ab2 z a =
        (lam a (atlasCoord (h4b1PB_phi' C p ψ ψInv) ((h4b1PB_Q' C hn p V' ψInv) x ab1 ab2 z) a))⁻¹ *
          skyKod C.phi C.alpha C.Q x v ab1 ab2 z (p a) := by
  have hAtlas' := h4b1PB_atlas hPB
  have hQ'_char := h4b1PB_Q_char hn hPB hCov
  have hQ'_hol := h4b1PB_Q_hol hOsgood hn hPB hCov
  rcases hCov with ⟨hOW_cov, h0W_cov, hSky_cov, hHol_cov, hCov_x⟩
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  set Q' := h4b1PB_Q' C hn p V' ψInv
  set alpha' := @h4b1PB_alpha' n
  set phi' := h4b1PB_phi' C p ψ ψInv
  set O' := h4b1PB_O' C p U' V' ψ
  intro x hx v ab1 ab2 z a ha
  have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
  have hCoord := ((hQ'_char x hx ab1 ab2 z).2.2 a ha).1
  obtain ⟨hOD_a, hAn_a⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas' hOW_cov hQ'_hol ab1 ab2 a
  have hPreX : {x' : MPt | x' ∈ W_cov ∧ AtlasInChart O' (Q' x' ab1 ab2 z) a} ∈ 𝓝 x :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hOD_a.mem_nhds ⟨hx, ha⟩)
  have hEqEv : (fun x' => atlasCoord C.phi (C.Q x' ab1 ab2 z) (p a)) =ᶠ[𝓝 x]
      fun x' => ψ a (atlasCoord phi' (Q' x' ab1 ab2 z) a) := by
    filter_upwards [hPreX] with x' hx'
    have hc' := ((hQ'_char x' hx'.1 ab1 ab2 z).2.2 a hx'.2).1
    have hV' := (((hQ'_char x' hx'.1 ab1 ab2 z).2.1 a).mp hx'.2).2
    rw [hc', hRightInv a _ hV']
  have hQ'x_diff : DifferentiableAt ℂ (fun x' => atlasCoord phi' (Q' x' ab1 ab2 z) a) x := by
    have hPair : DifferentiableAt ℂ (fun x' : MPt => (x', z)) x :=
      (differentiableAt_id (𝕜 := ℂ)).prodMk (differentiableAt_const z)
    have hRes := h4b1_diff_comp hPair (hAn_a (x, z) ⟨hx, ha⟩).differentiableAt
    exact hRes
  have hwU : atlasCoord phi' (Q' x ab1 ab2 z) a ∈ U' a := by
    rw [hCoord]; exact hψInvMap a haC.2
  have hψ_diff := (hψAn a _ hwU).differentiableAt
  have hFdEq : fderiv ℂ (fun x' => atlasCoord C.phi (C.Q x' ab1 ab2 z) (p a)) x v =
      fderiv ℂ (ψ a) (atlasCoord phi' (Q' x ab1 ab2 z) a)
        (fderiv ℂ (fun x' => atlasCoord phi' (Q' x' ab1 ab2 z) a) x v) := by
    have h1 := (hψ_diff.hasFDerivAt.comp x hQ'x_diff.hasFDerivAt).congr_of_eventuallyEq hEqEv
    simpa using congrArg (fun L : MPt →L[ℂ] P9Pt => L v) h1.fderiv
  have hψ_eq : ψ a (atlasCoord phi' (Q' x ab1 ab2 z) a) = atlasCoord C.phi (C.Q x ab1 ab2 z) (p a) := by
    rw [hCoord, hRightInv a _ haC.2]
  have hCon := hContact a (atlasCoord phi' (Q' x ab1 ab2 z) a) hwU
  unfold skyKod
  dsimp only [alpha', h4b1PB_alpha']
  rw [hFdEq, ← hψ_eq, hCon.2]
  simp only [p81ContactFormCLM_apply]
  rw [← mul_assoc, inv_mul_cancel₀ hCon.1, one_mul]

private lemma h4b1PB_skyAt_same
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam)
    {W_cov : Set MPt} (hCov : H4b1PBCovProps C p V' W_cov)
    {x : MPt} (hx : x ∈ W_cov) :
    ∀ (a1 b1 a2 b2 : Bool) (z1 z2 : ℂ × ℂ),
      AtlasSame (h4b1PB_O' C p U' V' ψ) (h4b1PB_phi' C p ψ ψInv) ((h4b1PB_Q' C hn p V' ψInv) x a1 b1 z1) ((h4b1PB_Q' C hn p V' ψInv) x a2 b2 z2) ↔
      AtlasSame C.O C.phi (C.Q x a1 b1 z1) (C.Q x a2 b2 z2) := by
  have hAtlas' := h4b1PB_atlas hPB
  have hQ'_char := h4b1PB_Q_char hn hPB hCov
  rcases hCov with ⟨hOW_cov, h0W_cov, hSky_cov, hHol_cov, hCov_x⟩
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  let O' := h4b1PB_O' C p U' V' ψ
  let phi' := h4b1PB_phi' C p ψ ψInv
  let Q' := h4b1PB_Q' C hn p V' ψInv
  intro a1 b1 a2 b2 z1 z2
  have h1 := hQ'_char x hx a1 b1 z1
  have h2 := hQ'_char x hx a2 b2 z2
  obtain ⟨j1, hj1⟩ := h1.1
  obtain ⟨j2, hj2⟩ := h2.1
  have hj1C := (h1.2.1 j1).mp hj1
  have hj2C := (h2.2.1 j2).mp hj2
  constructor
  · intro hS
    have htr := h4b1_atlas_same_inChart hAtlas' hS hj2
    have hIn2 : AtlasInChart O' (Q' x a1 b1 z1) j2 := htr.1
    have hEq2 : atlasCoord phi' (Q' x a1 b1 z1) j2 = atlasCoord phi' (Q' x a2 b2 z2) j2 := htr.2
    have hIn2C := (h1.2.1 j2).mp hIn2
    have hCeq : atlasCoord C.phi (C.Q x a1 b1 z1) (p j2) = atlasCoord C.phi (C.Q x a2 b2 z2) (p j2) := by
      have hA := (h1.2.2 j2 hIn2).1
      have hB := (h2.2.2 j2 hj2).1
      rw [← hRightInv j2 _ hIn2C.2, ← hRightInv j2 _ hj2C.2, ← hA, ← hB, hEq2]
    exact h4b1_atlas_same_of_inChart hAtlas hIn2C.1 hj2C.1 hCeq
  · intro hSC
    have htr := h4b1_atlas_same_inChart hAtlas hSC hj2C.1
    have hIn2C : AtlasInChart C.O (C.Q x a1 b1 z1) (p j2) := htr.1
    have hEq2C : atlasCoord C.phi (C.Q x a1 b1 z1) (p j2) = atlasCoord C.phi (C.Q x a2 b2 z2) (p j2) := htr.2
    have hIn2' : AtlasInChart O' (Q' x a1 b1 z1) j2 :=
      (h1.2.1 j2).mpr ⟨hIn2C, by rw [hEq2C]; exact hj2C.2⟩
    have hEq2' : atlasCoord phi' (Q' x a1 b1 z1) j2 = atlasCoord phi' (Q' x a2 b2 z2) j2 := by
      rw [(h1.2.2 j2 hIn2').1, (h2.2.2 j2 hj2).1, hEq2C]
    exact h4b1_atlas_same_of_inChart hAtlas' hIn2' hj2 hEq2'

private lemma h4b1PB_skyAt_sec (hOsgood : T_holo_osgood)
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam)
    {W_cov : Set MPt} (hCov : H4b1PBCovProps C p V' W_cov)
    {x : MPt} (hx : x ∈ W_cov) :
    ∃ s', IsSkyLineSection (h4b1PB_O' C p U' V' ψ) (h4b1PB_phi' C p ψ ψInv) (h4b1PB_c' C p ψ ψInv lam) ((h4b1PB_Q' C hn p V' ψInv) x) (-1) (-1) s' ∧
      SkyNowhereZero (h4b1PB_O' C p U' V' ψ) ((h4b1PB_Q' C hn p V' ψInv) x) s' := by
  have hAtlas' := h4b1PB_atlas hPB
  have hQ'_char := h4b1PB_Q_char hn hPB hCov
  have hQ'_hol := h4b1PB_Q_hol hOsgood hn hPB hCov
  have hSameRel := h4b1PB_skyAt_same hn hPB hCov hx
  rcases hCov with ⟨hOW_cov, h0W_cov, hSky_cov, hHol_cov, hCov_x⟩
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  have hSkyC := hSky_cov x hx
  let O' := h4b1PB_O' C p U' V' ψ
  let phi' := h4b1PB_phi' C p ψ ψInv
  let c' := h4b1PB_c' C p ψ ψInv lam
  let Q' := h4b1PB_Q' C hn p V' ψInv
  obtain ⟨s, hsSec, hsNZ⟩ := hSkyC.2.2.2.1
  let s' : Bool → Bool → ℂ × ℂ → Fin n → ℂ := fun ab1 ab2 z a =>
    (lam a (atlasCoord phi' (Q' x ab1 ab2 z) a))⁻¹ * s ab1 ab2 z (p a)
  refine ⟨s', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ab1 ab2 a z hz
    obtain ⟨hOD_a, hAn_a⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas' hOW_cov hQ'_hol ab1 ab2 a
    have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp hz
    have hCoord := ((hQ'_char x hx ab1 ab2 z).2.2 a hz).1
    have hwU : atlasCoord phi' (Q' x ab1 ab2 z) a ∈ U' a := by rw [hCoord]; exact hψInvMap a haC.2
    have hQ'z_diff : DifferentiableAt ℂ (fun z' => atlasCoord phi' (Q' x ab1 ab2 z') a) z :=
      (hAn_a (x, z) ⟨hx, hz⟩).differentiableAt.comp z ((differentiableAt_const x).prodMk differentiableAt_id)
    have hlam_c : DifferentiableAt ℂ (fun z' => lam a (atlasCoord phi' (Q' x ab1 ab2 z') a)) z :=
      (hlamAn a _ hwU).differentiableAt.comp z hQ'z_diff
    have hlam_diff := hlam_c.inv (hContact a _ hwU).1
    obtain ⟨hODC, _⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas hOW_cov hHol_cov ab1 ab2 (p a)
    have hOpenC : IsOpen {z' : ℂ × ℂ | AtlasInChart C.O (C.Q x ab1 ab2 z') (p a)} := by
      have heq : {z' : ℂ × ℂ | AtlasInChart C.O (C.Q x ab1 ab2 z') (p a)} =
          (fun z' => (x, z')) ⁻¹' {q | q.1 ∈ W_cov ∧ AtlasInChart C.O (C.Q q.1 ab1 ab2 q.2) (p a)} := by
        ext z'; simp [hx]
      rw [heq]; exact hODC.preimage (continuous_const.prodMk continuous_id)
    have hs_diff := (hsSec.1 ab1 ab2 (p a)).differentiableAt (hOpenC.mem_nhds haC.1)
    exact (hlam_diff.mul hs_diff).differentiableWithinAt
  · intro ab1 ab2 z a b ha hb
    have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
    have hCa := ((hQ'_char x hx ab1 ab2 z).2.2 a ha).1
    have hCb := ((hQ'_char x hx ab1 ab2 z).2.2 b hb).1
    have htr := h4b1_atlas_inChart_trans hAtlas' ha hb
    have hwU : atlasCoord phi' (Q' x ab1 ab2 z) a ∈ U' a := by rw [hCa]; exact hψInvMap a haC.2
    have hψa_eq : ψ a (atlasCoord phi' (Q' x ab1 ab2 z) a) = atlasCoord C.phi (C.Q x ab1 ab2 z) (p a) := by
      rw [hCa, hRightInv a _ haC.2]
    have hlam_ne := (hContact a _ hwU).1
    dsimp only [s', c', h4b1PB_c']
    rw [htr.2, hψa_eq, hsSec.2.1 ab1 ab2 z (p a) (p b) haC.1 (((hQ'_char x hx ab1 ab2 z).2.1 b).mp hb).1]
    dsimp only [phi', Q'] at hlam_ne ⊢
    exact h4b1_c_pb_sec hlam_ne
  · intro b z a hz1 hfa hta
    have hSame : AtlasSame O' phi' (Q' x false b z) (Q' x true b (z.1⁻¹, z.2)) :=
      (hSameRel false b true b z (z.1⁻¹, z.2)).mpr (hSkyC.1 false b z true b (z.1⁻¹, z.2)
        ⟨Or.inr ⟨by decide, hz1, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩)
    have hCoordEq : atlasCoord phi' (Q' x false b z) a = atlasCoord phi' (Q' x true b (z.1⁻¹, z.2)) a :=
      (h4b1_atlas_same_inChart hAtlas' hSame hta).2
    dsimp only [s']
    rw [hCoordEq, hsSec.2.2.1 b z (p a) hz1
      (((hQ'_char x hx false b z).2.1 a).mp hfa).1
      (((hQ'_char x hx true b (z.1⁻¹, z.2)).2.1 a).mp hta).1]
    ring
  · intro a1 z a hz2 hfa hta
    have hSame : AtlasSame O' phi' (Q' x a1 false z) (Q' x a1 true (z.1, z.2⁻¹)) :=
      (hSameRel a1 false a1 true z (z.1, z.2⁻¹)).mpr (hSkyC.1 a1 false z a1 true (z.1, z.2⁻¹)
        ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hz2, rfl⟩⟩)
    have hCoordEq : atlasCoord phi' (Q' x a1 false z) a = atlasCoord phi' (Q' x a1 true (z.1, z.2⁻¹)) a :=
      (h4b1_atlas_same_inChart hAtlas' hSame hta).2
    dsimp only [s']
    rw [hCoordEq, hsSec.2.2.2 a1 z (p a) hz2
      (((hQ'_char x hx a1 false z).2.1 a).mp hfa).1
      (((hQ'_char x hx a1 true (z.1, z.2⁻¹)).2.1 a).mp hta).1]
    ring
  · intro ab1 ab2 z a ha
    have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
    have hwU : atlasCoord phi' (Q' x ab1 ab2 z) a ∈ U' a := by
      rw [((hQ'_char x hx ab1 ab2 z).2.2 a ha).1]; exact hψInvMap a haC.2
    exact mul_ne_zero (inv_ne_zero (hContact a _ hwU).1) (hsNZ ab1 ab2 z (p a) haC.1)

private lemma h4b1PB_skyAt_surj (hOsgood : T_holo_osgood)
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam)
    {W_cov : Set MPt} (hCov : H4b1PBCovProps C p V' W_cov)
    {x : MPt} (hx : x ∈ W_cov) :
    ∀ s', IsSkyLineSection (h4b1PB_O' C p U' V' ψ) (h4b1PB_phi' C p ψ ψInv) (h4b1PB_c' C p ψ ψInv lam) ((h4b1PB_Q' C hn p V' ψInv) x) 0 0 s' →
      ∃ v : MPt, ∀ ab1 ab2 z a, AtlasInChart (h4b1PB_O' C p U' V' ψ) ((h4b1PB_Q' C hn p V' ψInv) x ab1 ab2 z) a →
        s' ab1 ab2 z a = skyKod (h4b1PB_phi' C p ψ ψInv) (@h4b1PB_alpha' n) (h4b1PB_Q' C hn p V' ψInv) x v ab1 ab2 z a := by
  have hAtlas' := h4b1PB_atlas hPB
  have hQ'_char := h4b1PB_Q_char hn hPB hCov
  have hQ'_hol := h4b1PB_Q_hol hOsgood hn hPB hCov
  have hSkyKod_rel := h4b1PB_skyKod_rel hOsgood hn hPB hCov
  have hSameRel := h4b1PB_skyAt_same hn hPB hCov hx
  rcases hCov with ⟨hOW_cov, h0W_cov, hSky_cov, hHol_cov, hCov_x⟩
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  have hLineC := hC.1.2.1.1
  have hSkyC := hSky_cov x hx
  let O' := h4b1PB_O' C p U' V' ψ
  let phi' := h4b1PB_phi' C p ψ ψInv
  let alpha' := @h4b1PB_alpha' n
  let c' := h4b1PB_c' C p ψ ψInv lam
  let Q' := h4b1PB_Q' C hn p V' ψInv
  intro s' hs'
  let sC : Bool → Bool → ℂ × ℂ → ι → ℂ := fun ab1 ab2 z i =>
    let a := (hQ'_char x hx ab1 ab2 z).1.choose
    C.c (p a) i (atlasCoord C.phi (C.Q x ab1 ab2 z) (p a)) *
      (lam a (atlasCoord phi' (Q' x ab1 ab2 z) a) * s' ab1 ab2 z a)
  have hsC_indep : ∀ ab1 ab2 z i a, AtlasInChart C.O (C.Q x ab1 ab2 z) i →
      AtlasInChart O' (Q' x ab1 ab2 z) a →
      sC ab1 ab2 z i = C.c (p a) i (atlasCoord C.phi (C.Q x ab1 ab2 z) (p a)) *
        (lam a (atlasCoord phi' (Q' x ab1 ab2 z) a) * s' ab1 ab2 z a) := by
    intro ab1 ab2 z i a hi ha
    set a0 := (hQ'_char x hx ab1 ab2 z).1.choose
    have ha0 : AtlasInChart O' (Q' x ab1 ab2 z) a0 := (hQ'_char x hx ab1 ab2 z).1.choose_spec
    have ha0C := ((hQ'_char x hx ab1 ab2 z).2.1 a0).mp ha0
    have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
    have htr' := h4b1_atlas_inChart_trans hAtlas' ha0 ha
    have htrC := h4b1_atlas_inChart_trans hAtlas ha0C.1 haC.1
    have htrCi := h4b1_atlas_inChart_trans hAtlas haC.1 hi
    have hψ0 : ψ a0 (atlasCoord phi' (Q' x ab1 ab2 z) a0) = atlasCoord C.phi (C.Q x ab1 ab2 z) (p a0) := by
      rw [((hQ'_char x hx ab1 ab2 z).2.2 a0 ha0).1, hRightInv a0 _ ha0C.2]
    have hcoc := hLineC.2.2 (p a0) (p a) i (atlasCoord C.phi (C.Q x ab1 ab2 z) (p a0)) htrC.1
      (by rw [htrC.2]; exact htrCi.1)
    have hlam_a_ne : lam a (atlasCoord phi' (Q' x ab1 ab2 z) a) ≠ 0 :=
      (hContact a _ (by rw [((hQ'_char x hx ab1 ab2 z).2.2 a ha).1]; exact hψInvMap a haC.2)).1
    change C.c (p a0) i (atlasCoord C.phi (C.Q x ab1 ab2 z) (p a0)) *
        (lam a0 (atlasCoord phi' (Q' x ab1 ab2 z) a0) * s' ab1 ab2 z a0) = _
    rw [hs'.2.1 ab1 ab2 z a0 a ha0 ha]
    dsimp only [c', h4b1PB_c']
    rw [htr'.2, hψ0, ← hcoc, htrC.2]
    dsimp only [phi', Q'] at hlam_a_ne ⊢
    exact h4b1_c_pb_surj hlam_a_ne
  have hsC_sec : IsSkyLineSection C.O C.phi C.c (C.Q x) 0 0 sC := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ab1 ab2 i z hz
      obtain ⟨a, ha⟩ := (hQ'_char x hx ab1 ab2 z).1
      have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
      obtain ⟨hOD', hAn'⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas' hOW_cov hQ'_hol ab1 ab2 a
      obtain ⟨hODC, hAnC⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas hOW_cov hHol_cov ab1 ab2 (p a)
      obtain ⟨hODCi, _⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas hOW_cov hHol_cov ab1 ab2 i
      have hOpenA : IsOpen {z' : ℂ × ℂ | AtlasInChart O' (Q' x ab1 ab2 z') a} := by
        have heq : {z' : ℂ × ℂ | AtlasInChart O' (Q' x ab1 ab2 z') a} =
            (fun z' => (x, z')) ⁻¹' {q | q.1 ∈ W_cov ∧ AtlasInChart O' (Q' q.1 ab1 ab2 q.2) a} := by
          ext z'; simp [hx]
        rw [heq]; exact hOD'.preimage (continuous_const.prodMk continuous_id)
      have hOpenI : IsOpen {z' : ℂ × ℂ | AtlasInChart C.O (C.Q x ab1 ab2 z') i} := by
        have heq : {z' : ℂ × ℂ | AtlasInChart C.O (C.Q x ab1 ab2 z') i} =
            (fun z' => (x, z')) ⁻¹' {q | q.1 ∈ W_cov ∧ AtlasInChart C.O (C.Q q.1 ab1 ab2 q.2) i} := by
          ext z'; simp [hx]
        rw [heq]; exact hODCi.preimage (continuous_const.prodMk continuous_id)
      have hEqEv : (fun z' => sC ab1 ab2 z' i) =ᶠ[𝓝 z]
          fun z' => C.c (p a) i (atlasCoord C.phi (C.Q x ab1 ab2 z') (p a)) *
            (lam a (atlasCoord phi' (Q' x ab1 ab2 z') a) * s' ab1 ab2 z' a) := by
        filter_upwards [(hOpenI.inter hOpenA).mem_nhds ⟨hz, ha⟩] with z' hz'
        exact hsC_indep ab1 ab2 z' i a hz'.1 hz'.2
      have htr := h4b1_atlas_inChart_trans hAtlas haC.1 hz
      have hc_diff := ((hLineC.1 (p a) i).differentiableAt ((hAtlas.2.1 (p a) i).1.mem_nhds htr.1)).comp z
        ((hAnC (x, z) ⟨hx, haC.1⟩).differentiableAt.comp z ((differentiableAt_const x).prodMk differentiableAt_id))
      have hwU : atlasCoord phi' (Q' x ab1 ab2 z) a ∈ U' a := by
        rw [((hQ'_char x hx ab1 ab2 z).2.2 a ha).1]; exact hψInvMap a haC.2
      have hlam_diff := (hlamAn a _ hwU).differentiableAt.comp z
        ((hAn' (x, z) ⟨hx, ha⟩).differentiableAt.comp z ((differentiableAt_const x).prodMk differentiableAt_id))
      have hs'_diff := (hs'.1 ab1 ab2 a).differentiableAt (hOpenA.mem_nhds ha)
      exact ((hc_diff.mul (hlam_diff.mul hs'_diff)).congr_of_eventuallyEq hEqEv).differentiableWithinAt
    · intro ab1 ab2 z i j hi hj
      obtain ⟨a, ha⟩ := (hQ'_char x hx ab1 ab2 z).1
      have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
      rw [hsC_indep ab1 ab2 z j a hj ha, hsC_indep ab1 ab2 z i a hi ha]
      have htr1 := h4b1_atlas_inChart_trans hAtlas haC.1 hi
      have htr2 := h4b1_atlas_inChart_trans hAtlas hi hj
      have hcoc := hLineC.2.2 (p a) i j (atlasCoord C.phi (C.Q x ab1 ab2 z) (p a)) htr1.1
        (by rw [htr1.2]; exact htr2.1)
      rw [← hcoc, htr1.2]; ring
    · intro b z i hz1 hfi hti
      obtain ⟨a, hfa⟩ := (hQ'_char x hx false b z).1
      have hSame' : AtlasSame O' phi' (Q' x false b z) (Q' x true b (z.1⁻¹, z.2)) :=
        (hSameRel false b true b z (z.1⁻¹, z.2)).mpr (hSkyC.1 false b z true b (z.1⁻¹, z.2)
          ⟨Or.inr ⟨by decide, hz1, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩)
      have hta : AtlasInChart O' (Q' x true b (z.1⁻¹, z.2)) a :=
        (h4b1_atlas_same_inChart hAtlas' (h4b1_atlas_same_symm hAtlas' hSame') hfa).1
      have hCoordEq' := (h4b1_atlas_same_inChart hAtlas' hSame' hta).2
      have hSameC := hSkyC.1 false b z true b (z.1⁻¹, z.2)
        ⟨Or.inr ⟨by decide, hz1, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      have hCoordEqC := (h4b1_atlas_same_inChart hAtlas hSameC
        (((hQ'_char x hx true b (z.1⁻¹, z.2)).2.1 a).mp hta).1).2
      rw [hsC_indep false b z i a hfi hfa, hsC_indep true b (z.1⁻¹, z.2) i a hti hta,
        hCoordEqC, hCoordEq', hs'.2.2.1 b z a hz1 hfa hta]
      dsimp only [phi', Q']; simp only [zpow_zero, one_mul]
    · intro a1 z i hz2 hfi hti
      obtain ⟨a, hfa⟩ := (hQ'_char x hx a1 false z).1
      have hSame' : AtlasSame O' phi' (Q' x a1 false z) (Q' x a1 true (z.1, z.2⁻¹)) :=
        (hSameRel a1 false a1 true z (z.1, z.2⁻¹)).mpr (hSkyC.1 a1 false z a1 true (z.1, z.2⁻¹)
          ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hz2, rfl⟩⟩)
      have hta : AtlasInChart O' (Q' x a1 true (z.1, z.2⁻¹)) a :=
        (h4b1_atlas_same_inChart hAtlas' (h4b1_atlas_same_symm hAtlas' hSame') hfa).1
      have hCoordEq' := (h4b1_atlas_same_inChart hAtlas' hSame' hta).2
      have hSameC := hSkyC.1 a1 false z a1 true (z.1, z.2⁻¹)
        ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hz2, rfl⟩⟩
      have hCoordEqC := (h4b1_atlas_same_inChart hAtlas hSameC
        (((hQ'_char x hx a1 true (z.1, z.2⁻¹)).2.1 a).mp hta).1).2
      rw [hsC_indep a1 false z i a hfi hfa, hsC_indep a1 true (z.1, z.2⁻¹) i a hti hta,
        hCoordEqC, hCoordEq', hs'.2.2.2 a1 z a hz2 hfa hta]
      dsimp only [phi', Q']; simp only [zpow_zero, one_mul]
  obtain ⟨v, hv⟩ := hSkyC.2.2.2.2.2.1 sC hsC_sec
  refine ⟨v, fun ab1 ab2 z a ha => ?_⟩
  have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
  have hwU : atlasCoord phi' (Q' x ab1 ab2 z) a ∈ U' a := by
    rw [((hQ'_char x hx ab1 ab2 z).2.2 a ha).1]; exact hψInvMap a haC.2
  have hlam_ne := (hContact a _ hwU).1
  have h1 := hv ab1 ab2 z (p a) haC.1
  rw [hsC_indep ab1 ab2 z (p a) a haC.1 ha,
    hLineC.2.1 (p a) _ (hVsub a haC.2), one_mul] at h1
  dsimp only [phi', Q'] at h1 hlam_ne
  rw [hSkyKod_rel x hx v ab1 ab2 z a ha, ← h1, ← mul_assoc, inv_mul_cancel₀ hlam_ne, one_mul]

private lemma h4b1PB_z_fderiv_chain (hOsgood : T_holo_osgood)
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n) (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam)
    {W_cov : Set MPt} (hCov : H4b1PBCovProps C p V' W_cov)
    {x : MPt} (hx : x ∈ W_cov) (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : Fin n)
    (ha : AtlasInChart (h4b1PB_O' C p U' V' ψ) (h4b1PB_Q' C hn p V' ψInv x ab1 ab2 z) a) :
    fderiv ℂ (fun z' => atlasCoord C.phi (C.Q x ab1 ab2 z') (p a)) z =
      (fderiv ℂ (ψ a) (atlasCoord (h4b1PB_phi' C p ψ ψInv) (h4b1PB_Q' C hn p V' ψInv x ab1 ab2 z) a)).comp
        (fderiv ℂ (fun z' => atlasCoord (h4b1PB_phi' C p ψ ψInv) (h4b1PB_Q' C hn p V' ψInv x ab1 ab2 z') a) z) := by
  have hAtlas' := h4b1PB_atlas hPB
  have hQ'_char := h4b1PB_Q_char hn hPB hCov
  have hQ'_hol := h4b1PB_Q_hol hOsgood hn hPB hCov
  obtain ⟨hOD_a, hAn_a⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas' hCov.1 hQ'_hol ab1 ab2 a
  have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
  have hCoord := ((hQ'_char x hx ab1 ab2 z).2.2 a ha).1
  have hPreZ : {z' : ℂ × ℂ | x ∈ W_cov ∧ AtlasInChart (h4b1PB_O' C p U' V' ψ) (h4b1PB_Q' C hn p V' ψInv x ab1 ab2 z') a} ∈ 𝓝 z :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hOD_a.mem_nhds ⟨hx, ha⟩)
  have hEqEv : (fun z' => atlasCoord C.phi (C.Q x ab1 ab2 z') (p a)) =ᶠ[𝓝 z]
      fun z' => ψ a (atlasCoord (h4b1PB_phi' C p ψ ψInv) (h4b1PB_Q' C hn p V' ψInv x ab1 ab2 z') a) := by
    filter_upwards [hPreZ] with z' hz'
    rw [((hQ'_char x hx ab1 ab2 z').2.2 a hz'.2).1,
      hPB.2.2.2.2.2.2.2.2.2.2.1 a _ (((hQ'_char x hx ab1 ab2 z').2.1 a).mp hz'.2).2]
  have hQ'z_diff : DifferentiableAt ℂ (fun z' => atlasCoord (h4b1PB_phi' C p ψ ψInv) (h4b1PB_Q' C hn p V' ψInv x ab1 ab2 z') a) z :=
    (hAn_a (x, z) ⟨hx, ha⟩).differentiableAt.comp z ((differentiableAt_const x).prodMk differentiableAt_id)
  have hwU : atlasCoord (h4b1PB_phi' C p ψ ψInv) (h4b1PB_Q' C hn p V' ψInv x ab1 ab2 z) a ∈ U' a := by
    rw [hCoord]; exact hPB.2.2.2.2.2.2.2.2.1 a haC.2
  have hψ_diff := (hPB.2.2.2.2.1 a _ hwU).differentiableAt
  exact ((hψ_diff.hasFDerivAt.comp z hQ'z_diff.hasFDerivAt).congr_of_eventuallyEq hEqEv).fderiv

private lemma h4b1PB_skyAt_ev (hOsgood : T_holo_osgood) (hKodSec : T_4_3_kodaira_line_section)
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam)
    {W_cov : Set MPt} (hCov : H4b1PBCovProps C p V' W_cov) :
    ∀ᶠ x in 𝓝 (0 : MPt), IsSkyAt (h4b1PB_O' C p U' V' ψ) (h4b1PB_phi' C p ψ ψInv) (@h4b1PB_alpha' n) (h4b1PB_c' C p ψ ψInv lam) (h4b1PB_Q' C hn p V' ψInv) x := by
  have hAtlas' := h4b1PB_atlas hPB
  have hQ'_char := h4b1PB_Q_char hn hPB hCov
  have hQ'_hol := h4b1PB_Q_hol hOsgood hn hPB hCov
  have hSkyKod_rel := h4b1PB_skyKod_rel hOsgood hn hPB hCov
  have hSame_all : ∀ x ∈ W_cov, ∀ a1 b1 a2 b2 z1 z2,
      AtlasSame (h4b1PB_O' C p U' V' ψ) (h4b1PB_phi' C p ψ ψInv) ((h4b1PB_Q' C hn p V' ψInv) x a1 b1 z1) ((h4b1PB_Q' C hn p V' ψInv) x a2 b2 z2) ↔
      AtlasSame C.O C.phi (C.Q x a1 b1 z1) (C.Q x a2 b2 z2) :=
    fun _ hx => h4b1PB_skyAt_same hn hPB hCov hx
  have hSec_all : ∀ x ∈ W_cov,
      ∃ s', IsSkyLineSection (h4b1PB_O' C p U' V' ψ) (h4b1PB_phi' C p ψ ψInv) (h4b1PB_c' C p ψ ψInv lam) ((h4b1PB_Q' C hn p V' ψInv) x) (-1) (-1) s' ∧
        SkyNowhereZero (h4b1PB_O' C p U' V' ψ) ((h4b1PB_Q' C hn p V' ψInv) x) s' :=
    fun _ hx => h4b1PB_skyAt_sec hOsgood hn hPB hCov hx
  have hSurj_all : ∀ x ∈ W_cov, ∀ s', IsSkyLineSection (h4b1PB_O' C p U' V' ψ) (h4b1PB_phi' C p ψ ψInv) (h4b1PB_c' C p ψ ψInv lam) ((h4b1PB_Q' C hn p V' ψInv) x) 0 0 s' →
      ∃ v : MPt, ∀ ab1 ab2 z a, AtlasInChart (h4b1PB_O' C p U' V' ψ) ((h4b1PB_Q' C hn p V' ψInv) x ab1 ab2 z) a →
        s' ab1 ab2 z a = skyKod (h4b1PB_phi' C p ψ ψInv) (@h4b1PB_alpha' n) (h4b1PB_Q' C hn p V' ψInv) x v ab1 ab2 z a :=
    fun _ hx => h4b1PB_skyAt_surj hOsgood hn hPB hCov hx
  have hPB_orig := hPB
  have hCov_orig := hCov
  rcases hCov with ⟨hOW_cov, h0W_cov, hSky_cov, hHol_cov, hCov_x⟩
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  let O' := h4b1PB_O' C p U' V' ψ
  let phi' := h4b1PB_phi' C p ψ ψInv
  let alpha' := @h4b1PB_alpha' n
  let c' := h4b1PB_c' C p ψ ψInv lam
  let Q' := h4b1PB_Q' C hn p V' ψInv
  have hKodSecC := hKodSec ι C.U C.O C.phi C.alpha C.c C.Q hC.1
  filter_upwards [hOW_cov.mem_nhds h0W_cov, hKodSecC] with x hx hKodX
  have hSkyC := hSky_cov x hx
  have hSameRel := hSame_all x hx
  refine ⟨fun a1 b1 z1 a2 b2 z2 hP1 => (hSameRel a1 b1 a2 b2 z1 z2).mpr (hSkyC.1 a1 b1 z1 a2 b2 z2 hP1),
    ⟨fun a1 b1 z1 a2 b2 z2 hS => hSkyC.2.1.1 a1 b1 z1 a2 b2 z2 ((hSameRel a1 b1 a2 b2 z1 z2).mp hS), ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- Immersion (injective z-derivative)
    intro ab1 ab2 z a ha
    have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
    have hChain := h4b1PB_z_fderiv_chain hOsgood hn hPB_orig hCov_orig hx ab1 ab2 z a ha
    have hInj := hSkyC.2.1.2 ab1 ab2 z (p a) haC.1
    rw [hChain] at hInj
    exact Function.Injective.of_comp hInj
  · -- Legendrian
    intro ab1 ab2 z a ha w
    have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
    have hCoord := ((hQ'_char x hx ab1 ab2 z).2.2 a ha).1
    have hwU : atlasCoord phi' (Q' x ab1 ab2 z) a ∈ U' a := by rw [hCoord]; exact hψInvMap a haC.2
    have hChain := h4b1PB_z_fderiv_chain hOsgood hn hPB_orig hCov_orig hx ab1 ab2 z a ha
    have hLegC := hSkyC.2.2.1 ab1 ab2 z (p a) haC.1 w
    rw [hChain, ContinuousLinearMap.comp_apply,
      show atlasCoord C.phi (C.Q x ab1 ab2 z) (p a) = ψ a (atlasCoord phi' (Q' x ab1 ab2 z) a) by
        rw [hCoord, hRightInv a _ haC.2],
      (hContact a _ hwU).2] at hLegC
    have := (mul_eq_zero.mp hLegC).resolve_left (hContact a _ hwU).1
    simpa [alpha'] using this
  · exact hSec_all x hx
  · -- skyKod injectivity
    intro v hv
    refine hSkyC.2.2.2.2.1 v fun ab1 ab2 z j hj => ?_
    obtain ⟨a, ha⟩ := (hQ'_char x hx ab1 ab2 z).1
    have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
    have hwU : atlasCoord phi' (Q' x ab1 ab2 z) a ∈ U' a := by
      rw [((hQ'_char x hx ab1 ab2 z).2.2 a ha).1]; exact hψInvMap a haC.2
    have hv0 := hv ab1 ab2 z a ha
    rw [hSkyKod_rel x hx v ab1 ab2 z a ha] at hv0
    have hpa0 : skyKod C.phi C.alpha C.Q x v ab1 ab2 z (p a) = 0 :=
      (mul_eq_zero.mp hv0).resolve_left (inv_ne_zero (hContact a _ hwU).1)
    have hK := (hKodX v).2.1 ab1 ab2 z (p a) j haC.1 hj
    dsimp only at hK
    rw [hK, hpa0, mul_zero]
  · exact hSurj_all x hx
  · -- Submersion (surjective joint derivative)
    intro ab1 ab2 z a ha
    obtain ⟨hOD_a, hAn_a⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas hOW_cov hHol_cov ab1 ab2 (p a)
    obtain ⟨hOD', _⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas' hOW_cov hQ'_hol ab1 ab2 a
    have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
    have hCoord := ((hQ'_char x hx ab1 ab2 z).2.2 a ha).1
    have hwU : atlasCoord phi' (Q' x ab1 ab2 z) a ∈ U' a := by rw [hCoord]; exact hψInvMap a haC.2
    have hEqEv : (fun y : MPt × (ℂ × ℂ) => atlasCoord phi' (Q' y.1 ab1 ab2 y.2) a) =ᶠ[𝓝 (x, z)]
        fun y => ψInv a (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) (p a)) := by
      filter_upwards [hOD'.mem_nhds ⟨hx, ha⟩] with y hy
      exact ((hQ'_char y.1 hy.1 ab1 ab2 y.2).2.2 a hy.2).1
    have hChain : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord phi' (Q' y.1 ab1 ab2 y.2) a) (x, z) =
        (fderiv ℂ (ψInv a) (atlasCoord C.phi (C.Q x ab1 ab2 z) (p a))).comp
          (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) (p a)) (x, z)) :=
      (((hψInvAn a _ haC.2).differentiableAt.hasFDerivAt.comp (x, z)
        (hAn_a (x, z) ⟨hx, haC.1⟩).differentiableAt.hasFDerivAt).congr_of_eventuallyEq hEqEv).fderiv
    have hψInv_surj : Function.Surjective (fderiv ℂ (ψInv a) (atlasCoord C.phi (C.Q x ab1 ab2 z) (p a))) := by
      intro v
      refine ⟨fderiv ℂ (ψ a) (atlasCoord phi' (Q' x ab1 ab2 z) a) v, ?_⟩
      have hIdEv : (fun w => ψInv a (ψ a w)) =ᶠ[𝓝 (atlasCoord phi' (Q' x ab1 ab2 z) a)] id := by
        filter_upwards [(hOU' a).mem_nhds hwU] with w hw; exact hLeftInv a w hw
      have hψ_at : HasFDerivAt (ψ a) (fderiv ℂ (ψ a) (atlasCoord phi' (Q' x ab1 ab2 z) a))
          (atlasCoord phi' (Q' x ab1 ab2 z) a) :=
        (hψAn a _ hwU).differentiableAt.hasFDerivAt
      have hψInv_at : HasFDerivAt (ψInv a)
          (fderiv ℂ (ψInv a) (atlasCoord C.phi (C.Q x ab1 ab2 z) (p a)))
          (ψ a (atlasCoord phi' (Q' x ab1 ab2 z) a)) := by
        rw [hCoord, hRightInv a _ haC.2]
        exact (hψInvAn a _ haC.2).differentiableAt.hasFDerivAt
      have hComp := (hψInv_at.comp (atlasCoord phi' (Q' x ab1 ab2 z) a) hψ_at).congr_of_eventuallyEq hIdEv.symm
      have hEq := hComp.unique (hasFDerivAt_id _)
      simpa using congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v) hEq
    rw [hChain]
    exact hψInv_surj.comp (hSkyC.2.2.2.2.2.2 ab1 ab2 z (p a) haC.1)

private lemma h4b1PB_torsor
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam) :
    IsCalibratedAffineTorsor U' (h4b1PB_O' C p U' V' ψ) (h4b1PB_phi' C p ψ ψInv) (h4b1PB_c' C p ψ ψInv lam) (h4b1PB_a' C p ψ ψInv lam) := by
  have hAtlas' := h4b1PB_atlas hPB
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  have hTorsC := hC.2.2.2.1
  let O' := h4b1PB_O' C p U' V' ψ
  let phi' := h4b1PB_phi' C p ψ ψInv
  let c' := h4b1PB_c' C p ψ ψInv lam
  let a' := h4b1PB_a' C p ψ ψInv lam
  refine ⟨?_, ?_, ?_⟩
  · intro a b w hw
    have hphi_diff := (hAtlas'.2.2.2.1 a b).differentiableAt ((hAtlas'.2.1 a b).1.mem_nhds hw)
    have hlam_b := (hlamAn b (phi' a b w) (hψInvMap b hw.2.2)).differentiableAt
    have ha_diff := (hTorsC.1 (p a) (p b)).differentiableAt ((hAtlas.2.1 (p a) (p b)).1.mem_nhds hw.2.1)
    have hψa_diff := (hψAn a w hw.1).differentiableAt
    exact ((hlam_b.comp w hphi_diff).mul (ha_diff.comp w hψa_diff)).differentiableWithinAt
  · intro a w hw
    dsimp only [a', h4b1PB_a']
    rw [hTorsC.2.1 (p a) (ψ a w) (hVsub a (hψMap a hw)), mul_zero]
  · intro a b d w hab hbd
    have hψb_eq : ψ b (phi' a b w) = C.phi (p a) (p b) (ψ a w) := hRightInv b _ hab.2.2
    have hcoc_phi := (hAtlas'.2.2.2.2.2.2.1 a b d w hab hbd).2
    have hbd_V : C.phi (p a) (p d) (ψ a w) ∈ V' d := (hAtlas'.2.2.2.2.2.2.1 a b d w hab hbd).1.2.2
    have hcoc_a := hTorsC.2.2 (p a) (p b) (p d) (ψ a w) hab.2.1 (by rw [← hψb_eq]; exact hbd.2.1)
    have hlam_b_ne := (hContact b (phi' a b w) (hψInvMap b hab.2.2)).1
    have hlam_d_ne := (hContact d (phi' a d w) (hψInvMap d hbd_V)).1
    dsimp only [a', h4b1PB_a', c', h4b1PB_c']
    rw [hcoc_phi, hψb_eq, hcoc_a]
    dsimp only [phi'] at hlam_b_ne hlam_d_ne ⊢
    exact h4b1_c_pb_torsor hlam_b_ne hlam_d_ne

private lemma h4b1PB_tau_fderiv_ker (hOsgood : T_holo_osgood)
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n) (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam)
    {W_cov : Set MPt} (hCov : H4b1PBCovProps C p V' W_cov)
    {x : MPt} (hx : x ∈ W_cov) (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : Fin n)
    (ha : AtlasInChart (h4b1PB_O' C p U' V' ψ) (h4b1PB_Q' C hn p V' ψInv x ab1 ab2 z) a)
    (hTauD : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 (p a)) (x, z))
    (v : MPt) (w : ℂ × ℂ)
    (hker : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord (h4b1PB_phi' C p ψ ψInv) (h4b1PB_Q' C hn p V' ψInv y.1 ab1 ab2 y.2) a) (x, z) (v, w) = 0) :
    fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) (p a)) (x, z) (v, w) = 0 ∧
    fderiv ℂ (fun y : MPt × (ℂ × ℂ) => h4b1PB_tau' C hn p V' ψ ψInv lam y.1 ab1 ab2 y.2 a) (x, z) (v, w) =
      lam a (atlasCoord (h4b1PB_phi' C p ψ ψInv) (h4b1PB_Q' C hn p V' ψInv x ab1 ab2 z) a) *
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 (p a)) (x, z) (v, w) := by
  have hAtlas' := h4b1PB_atlas hPB
  have hQ'_char := h4b1PB_Q_char hn hPB hCov
  have hQ'_hol := h4b1PB_Q_hol hOsgood hn hPB hCov
  obtain ⟨hOD', hAn'⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas' hCov.1 hQ'_hol ab1 ab2 a
  have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
  have hCa := ((hQ'_char x hx ab1 ab2 z).2.2 a ha).1
  have hwU : atlasCoord (h4b1PB_phi' C p ψ ψInv) (h4b1PB_Q' C hn p V' ψInv x ab1 ab2 z) a ∈ U' a := by
    rw [hCa]; exact hPB.2.2.2.2.2.2.2.2.1 a haC.2
  have hEqEv : (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) (p a)) =ᶠ[𝓝 (x, z)]
      fun y => ψ a (atlasCoord (h4b1PB_phi' C p ψ ψInv) (h4b1PB_Q' C hn p V' ψInv y.1 ab1 ab2 y.2) a) := by
    filter_upwards [hOD'.mem_nhds ⟨hx, ha⟩] with y hy
    rw [((hQ'_char y.1 hy.1 ab1 ab2 y.2).2.2 a hy.2).1,
      hPB.2.2.2.2.2.2.2.2.2.2.1 a _ (((hQ'_char y.1 hy.1 ab1 ab2 y.2).2.1 a).mp hy.2).2]
  have hkerC : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) (p a)) (x, z) (v, w) = 0 := by
    have h1 := ((hPB.2.2.2.2.1 a _ hwU).differentiableAt.hasFDerivAt.comp (x, z)
      (hAn' (x, z) ⟨hx, ha⟩).differentiableAt.hasFDerivAt).congr_of_eventuallyEq hEqEv
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, hker, map_zero]
  refine ⟨hkerC, ?_⟩
  have h1 := ((hPB.2.2.2.2.2.2.1 a _ hwU).differentiableAt.hasFDerivAt.comp (x, z)
    (hAn' (x, z) ⟨hx, ha⟩).differentiableAt.hasFDerivAt).mul hTauD.hasFDerivAt
  change fderiv ℂ ((lam a ∘ fun q : MPt × (ℂ × ℂ) => atlasCoord (h4b1PB_phi' C p ψ ψInv) (h4b1PB_Q' C hn p V' ψInv q.1 ab1 ab2 q.2) a) *
      fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 (p a)) (x, z) (v, w) = _
  rw [h1.fderiv]
  simp [hker]

private lemma h4b1PB_lift (hOsgood : T_holo_osgood)
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam)
    {W_cov : Set MPt} (hCov : H4b1PBCovProps C p V' W_cov) :
    IsCalibratedAffineSkyLift (h4b1PB_O' C p U' V' ψ) (h4b1PB_phi' C p ψ ψInv) (h4b1PB_c' C p ψ ψInv lam) (h4b1PB_Q' C hn p V' ψInv) (h4b1PB_a' C p ψ ψInv lam) (h4b1PB_tau' C hn p V' ψ ψInv lam) := by
  have hAtlas' := h4b1PB_atlas hPB
  have hc_ne := h4b1PB_c_ne hPB
  have hQ'_char := h4b1PB_Q_char hn hPB hCov
  have hQ'_hol := h4b1PB_Q_hol hOsgood hn hPB hCov
  have hPB_orig := hPB
  have hCov_orig := hCov
  rcases hCov with ⟨hOW_cov, h0W_cov, hSky_cov, hHol_cov, hCov_x⟩
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  have hLiftC := hC.2.2.2.2.1
  let O' := h4b1PB_O' C p U' V' ψ
  let phi' := h4b1PB_phi' C p ψ ψInv
  let c' := h4b1PB_c' C p ψ ψInv lam
  let a' := h4b1PB_a' C p ψ ψInv lam
  let Q' := h4b1PB_Q' C hn p V' ψInv
  let tau' := h4b1PB_tau' C hn p V' ψ ψInv lam
  filter_upwards [hOW_cov.mem_nhds h0W_cov, hLiftC] with x hx hLC
  have hSkyC := hSky_cov x hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ab1 ab2 z a ha
    obtain ⟨hOD', hAn'⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas' hOW_cov hQ'_hol ab1 ab2 a
    have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
    have hwU : atlasCoord phi' (Q' x ab1 ab2 z) a ∈ U' a := by
      rw [((hQ'_char x hx ab1 ab2 z).2.2 a ha).1]; exact hψInvMap a haC.2
    exact ((hlamAn a _ hwU).differentiableAt.comp (x, z) (hAn' (x, z) ⟨hx, ha⟩).differentiableAt).mul
      (hLC.1 ab1 ab2 z (p a) haC.1)
  · intro b z a hz1 hfa hta
    have hSameC := hSkyC.1 false b z true b (z.1⁻¹, z.2)
      ⟨Or.inr ⟨by decide, hz1, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    have hfaC := ((hQ'_char x hx false b z).2.1 a).mp hfa
    have htaC := ((hQ'_char x hx true b (z.1⁻¹, z.2)).2.1 a).mp hta
    have hCoordEqC := (h4b1_atlas_same_inChart hAtlas hSameC htaC.1).2
    dsimp only [tau', h4b1PB_tau']
    rw [((hQ'_char x hx false b z).2.2 a hfa).1, ((hQ'_char x hx true b (z.1⁻¹, z.2)).2.2 a hta).1,
      hCoordEqC, hLC.2.1 b z (p a) hz1 hfaC.1 htaC.1]
  · intro ab1 z a hz2 hfa hta
    have hSameC := hSkyC.1 ab1 false z ab1 true (z.1, z.2⁻¹)
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hz2, rfl⟩⟩
    have hfaC := ((hQ'_char x hx ab1 false z).2.1 a).mp hfa
    have htaC := ((hQ'_char x hx ab1 true (z.1, z.2⁻¹)).2.1 a).mp hta
    have hCoordEqC := (h4b1_atlas_same_inChart hAtlas hSameC htaC.1).2
    dsimp only [tau', h4b1PB_tau']
    rw [((hQ'_char x hx ab1 false z).2.2 a hfa).1, ((hQ'_char x hx ab1 true (z.1, z.2⁻¹)).2.2 a hta).1,
      hCoordEqC, hLC.2.2.1 ab1 z (p a) hz2 hfaC.1 htaC.1]
  · intro ab1 ab2 z a b ha hb
    have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
    have hbC := ((hQ'_char x hx ab1 ab2 z).2.1 b).mp hb
    have hCa := ((hQ'_char x hx ab1 ab2 z).2.2 a ha).1
    have htr' := h4b1_atlas_inChart_trans hAtlas' ha hb
    have hwU : atlasCoord phi' (Q' x ab1 ab2 z) a ∈ U' a := by rw [hCa]; exact hψInvMap a haC.2
    have hwbU : atlasCoord phi' (Q' x ab1 ab2 z) b ∈ U' b := by
      rw [((hQ'_char x hx ab1 ab2 z).2.2 b hb).1]; exact hψInvMap b hbC.2
    have hψa : ψ a (atlasCoord phi' (Q' x ab1 ab2 z) a) = atlasCoord C.phi (C.Q x ab1 ab2 z) (p a) := by
      rw [hCa, hRightInv a _ haC.2]
    dsimp only [tau', h4b1PB_tau', c', h4b1PB_c', a', h4b1PB_a']
    rw [htr'.2, hψa, hLC.2.2.2.1 ab1 ab2 z (p a) (p b) haC.1 hbC.1]
    have h1 := (hContact a _ hwU).1
    have h2 := (hContact b _ hwbU).1
    have htrC := h4b1_atlas_inChart_trans hAtlas haC.1 hbC.1
    have hc0 := hc_ne (p a) (p b) _ htrC.1
    dsimp only [phi', Q'] at h1 h2 ⊢
    exact h4b1_c_pb_lift h1 h2 hc0
  · intro ab1 ab2 z a ha v w hker hne
    have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
    have hwU : atlasCoord phi' (Q' x ab1 ab2 z) a ∈ U' a := by
      rw [((hQ'_char x hx ab1 ab2 z).2.2 a ha).1]; exact hψInvMap a haC.2
    have hTK := h4b1PB_tau_fderiv_ker hOsgood hn hPB_orig hCov_orig hx ab1 ab2 z a ha
      (hLC.1 ab1 ab2 z (p a) haC.1) v w hker
    rw [hTK.2]
    exact mul_ne_zero (hContact a _ hwU).1 (hLC.2.2.2.2 ab1 ab2 z (p a) haC.1 v w hTK.1 hne)

private lemma h4b1PB_vertPair (hOsgood : T_holo_osgood)
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam)
    {W_cov : Set MPt} (hCov : H4b1PBCovProps C p V' W_cov) :
    ∀ x ∈ W_cov,
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i →
        DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z)) →
      ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : Fin n), AtlasInChart (h4b1PB_O' C p U' V' ψ) ((h4b1PB_Q' C hn p V' ψInv) x ab1 ab2 z) a →
      ∀ (v : MPt) (w : ℂ × ℂ),
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord (h4b1PB_phi' C p ψ ψInv) ((h4b1PB_Q' C hn p V' ψInv) y.1 ab1 ab2 y.2) a) (x, z) (v, w) = 0 →
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) (p a)) (x, z) (v, w) = 0 ∧
        ∀ u : MPt, affineVerticalPairing (h4b1PB_C' C hn p U' V' ψ ψInv lam) x ab1 ab2 z a v w u =
          affineVerticalPairing C x ab1 ab2 z (p a) v w u := by
  have hQ'_char := h4b1PB_Q_char hn hPB hCov
  have hSkyKod_rel := h4b1PB_skyKod_rel hOsgood hn hPB hCov
  intro x hx hTauD ab1 ab2 z a ha v w hker
  have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
  have hwU : atlasCoord (h4b1PB_phi' C p ψ ψInv) (h4b1PB_Q' C hn p V' ψInv x ab1 ab2 z) a ∈ U' a := by
    rw [((hQ'_char x hx ab1 ab2 z).2.2 a ha).1]; exact hPB.2.2.2.2.2.2.2.2.1 a haC.2
  have hTK := h4b1PB_tau_fderiv_ker hOsgood hn hPB hCov hx ab1 ab2 z a ha
    (hTauD ab1 ab2 z (p a) haC.1) v w hker
  refine ⟨hTK.1, fun u => ?_⟩
  unfold affineVerticalPairing
  change fderiv ℂ (fun y : MPt × (ℂ × ℂ) => h4b1PB_tau' C hn p V' ψ ψInv lam y.1 ab1 ab2 y.2 a) (x, z) (v, w) *
    skyKod (h4b1PB_phi' C p ψ ψInv) (@h4b1PB_alpha' n) (h4b1PB_Q' C hn p V' ψInv) x u ab1 ab2 z a = _
  rw [hTK.2, hSkyKod_rel x hx u ab1 ab2 z a ha]
  exact h4b1_c_mul_inv_pair (hPB.2.2.2.2.2.2.2.2.2.2.2.1 a _ hwU).1

private lemma h4b1PB_projExt (hOsgood : T_holo_osgood)
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam)
    {W_cov : Set MPt} (hCov : H4b1PBCovProps C p V' W_cov) :
    IsCalibratedAffineProjectiveExt (h4b1PB_C' C hn p U' V' ψ ψInv lam) := by
  have hQ'_char := h4b1PB_Q_char hn hPB hCov
  have hPB_orig := hPB
  have hCov_orig := hCov
  rcases hCov with ⟨hOW_cov, h0W_cov, hSky_cov, hHol_cov, hCov_x⟩
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  have hContC := hC.1.2.1
  let phi' := h4b1PB_phi' C p ψ ψInv
  let alpha' := @h4b1PB_alpha' n
  let Q' := h4b1PB_Q' C hn p V' ψInv
  let C' := h4b1PB_C' C hn p U' V' ψ ψInv lam
  obtain ⟨W_pe, hW_pe_nhds, hPE⟩ := hC.2.2.2.2.2.2.2.2.2.1
  refine ⟨W_pe ∩ W_cov, Filter.inter_mem hW_pe_nhds (hOW_cov.mem_nhds h0W_cov), ?_⟩
  intro a zc ab1 ab2 gamma z e f D Sgr hTSG
  dsimp only
  intro u0 hu0D hgu0
  have hgu0_pe : gamma u0 ∈ W_pe := hgu0.1
  have hgu0_cov : gamma u0 ∈ W_cov := hgu0.2
  have hOD : IsOpen D := hTSG.2.2.1
  have hgam_cont : ContinuousOn gamma D := hTSG.2.2.2.1.continuousOn
  let D' : Set ℂ := {u ∈ D | gamma u ∈ W_cov}
  have hOD' : IsOpen D' := hgam_cont.isOpen_inter_preimage hOD hOW_cov
  have hu0D' : u0 ∈ D' := ⟨hu0D, hgu0_cov⟩
  have hzc_U : zc ∈ U' a := by
    have hu0_in := (hTSG.2.2.2.2.2.2 u0 hu0D).1
    have hu0_eq := (hTSG.2.2.2.2.2.2 u0 hu0D).2.1
    have haC := ((hQ'_char (gamma u0) hgu0_cov ab1 ab2 (z u0)).2.1 a).mp hu0_in
    rw [← hu0_eq, ((hQ'_char (gamma u0) hgu0_cov ab1 ab2 (z u0)).2.2 a hu0_in).1]
    exact hψInvMap a haC.2
  let e' : Fin 2 → P9Pt := fun k => fderiv ℂ (ψ a) zc (e k)
  let f' : Fin 2 → P9Pt := fun k => fderiv ℂ (ψ a) zc (f k)
  have hFormDeriv_conformal : ∀ u v : P9Pt, p81ContactForm zc u = 0 → p81ContactForm zc v = 0 →
      formDeriv (C.alpha (p a)) (ψ a zc) (fderiv ℂ (ψ a) zc u) (fderiv ℂ (ψ a) zc v) =
        lam a zc * formDeriv p81ContactFormCLM zc u v := by
    intro u v hu hv
    have hα_an : AnalyticAt ℂ (C.alpha (p a)) (ψ a zc) := by
      have hDiff : DifferentiableOn ℂ (C.alpha (p a)) (C.U (p a)) := hContC.2.1 (p a)
      have hCoordAn (m : Fin 5) : AnalyticAt ℂ (fun y => C.alpha (p a) y (Pi.single m 1)) (ψ a zc) :=
        hOsgood P9Pt (C.U (p a)) (fun y => C.alpha (p a) y (Pi.single m 1)) (hAtlas.1 (p a))
          (fun y hy => by
            have hApp := (ContinuousLinearMap.apply ℂ ℂ (Pi.single m (1 : ℂ) : P9Pt)).differentiableAt (x := C.alpha (p a) y)
            exact hApp.comp_differentiableWithinAt y (hDiff y hy))
          (ψ a zc) (hVsub a (hψMap a hzc_U))
      have hEq : C.alpha (p a) = fun y => ∑ m : Fin 5,
          (C.alpha (p a) y (Pi.single m 1)) • p9Proj m := by
        funext y; ext w
        have hw : w = ∑ m : Fin 5, w m • (Pi.single m (1 : ℂ) : P9Pt) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hw, map_sum]
        simp [sum_apply, mul_comm]
      rw [hEq]
      exact h4b1_analyticAt_sum Finset.univ _ (ψ a zc) fun m _ =>
        (hCoordAn m).smul analyticAt_const
    rw [← formDeriv_pullForm (hψAn a zc hzc_U) hα_an u v]
    have hEqEv : pullForm (C.alpha (p a)) (ψ a) =ᶠ[𝓝 zc] fun y => lam a y • p81ContactFormCLM y := by
      filter_upwards [(hOU' a).mem_nhds hzc_U] with y hy
      ext w; exact (hContact a y hy).2 w
    unfold formDeriv
    rw [hEqEv.fderiv_eq]
    have hd := (hlamAn a zc hzc_U).differentiableAt.hasFDerivAt.smul (p81ContactFormCLM_hasFDerivAt zc)
    change ((fderiv ℂ (lam a • p81ContactFormCLM) zc) u) v - ((fderiv ℂ (lam a • p81ContactFormCLM) zc) v) u = _
    rw [hd.fderiv, (p81ContactFormCLM_hasFDerivAt zc).fderiv]
    simp [p81ContactFormCLM_apply, hu, hv]; ring
  have he_ker : ∀ k, p81ContactForm zc (e k) = 0 := fun k => by
    simpa [C', h4b1PB_C', alpha', p81ContactFormCLM_apply] using (hTSG.1 k).1
  have hf_ker : ∀ k, p81ContactForm zc (f k) = 0 := fun k => by
    simpa [C', h4b1PB_C', alpha', p81ContactFormCLM_apply] using (hTSG.1 k).2
  have hTSG_C : IsTangentSkyGraph C.O C.phi C.alpha C.Q (p a) (ψ a zc) ab1 ab2 gamma z e' f' D' Sgr := by
    refine ⟨fun k => ?_, ?_, hOD', hTSG.2.2.2.1.mono fun _ h => h.1,
      hTSG.2.2.2.2.1.mono fun _ h => h.1, hTSG.2.2.2.2.2.1.mono fun _ h => h.1, ?_⟩
    · exact ⟨by dsimp only [e']; rw [(hContact a zc hzc_U).2, he_ker k, mul_zero],
        by dsimp only [f']; rw [(hContact a zc hzc_U).2, hf_ker k, mul_zero]⟩
    · obtain ⟨μ, hμ, hSymp⟩ := hTSG.2.1
      refine ⟨lam a zc * μ, mul_ne_zero (hContact a zc hzc_U).1 hμ, fun k l => ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hFormDeriv_conformal _ _ (he_ker k) (he_ker l), (hSymp k l).1, mul_zero]
      · rw [hFormDeriv_conformal _ _ (hf_ker k) (hf_ker l), (hSymp k l).2.1, mul_zero]
      · rw [hFormDeriv_conformal _ _ (he_ker k) (hf_ker l), (hSymp k l).2.2]
        split_ifs <;> ring
    · intro u hu
      have huD := hTSG.2.2.2.2.2.2 u hu.1
      have haC := ((hQ'_char (gamma u) hu.2 ab1 ab2 (z u)).2.1 a).mp huD.1
      have hCa := ((hQ'_char (gamma u) hu.2 ab1 ab2 (z u)).2.2 a huD.1).1
      have hψ_eq : atlasCoord C.phi (C.Q (gamma u) ab1 ab2 (z u)) (p a) = ψ a zc := by
        rw [← hRightInv a _ haC.2, ← hCa, huD.2.1]
      have hChain : fderiv ℂ (fun z' => atlasCoord C.phi (C.Q (gamma u) ab1 ab2 z') (p a)) (z u) =
          (fderiv ℂ (ψ a) zc).comp (fderiv ℂ (fun z' => atlasCoord phi' (Q' (gamma u) ab1 ab2 z') a) (z u)) := by
        have h := h4b1PB_z_fderiv_chain hOsgood hn hPB_orig hCov_orig hu.2 ab1 ab2 (z u) a huD.1
        rwa [huD.2.1] at h
      refine ⟨haC.1, hψ_eq, huD.2.2.1, huD.2.2.2.1, ?_, ?_⟩
      · intro k
        obtain ⟨t, ht⟩ := huD.2.2.2.2.1 k
        refine ⟨t, ?_⟩
        rw [hChain, ContinuousLinearMap.comp_apply, ht, map_add, map_sum]
        simp [e', f']
      · intro t
        obtain ⟨cvec, hcvec⟩ := huD.2.2.2.2.2 t
        refine ⟨cvec, ?_⟩
        rw [hChain, ContinuousLinearMap.comp_apply, hcvec, map_sum]
        simp [e', f', map_add]
  have hPE_res := hPE (p a) (ψ a zc) ab1 ab2 gamma z e' f' D' Sgr hTSG_C u0 hu0D' hgu0_pe
  have hTauEv : (fun u => C'.tau (gamma u) ab1 ab2 (z u) a) =ᶠ[𝓝 u0]
      fun u => lam a zc * C.tau (gamma u) ab1 ab2 (z u) (p a) := by
    filter_upwards [hOD'.mem_nhds hu0D'] with u hu
    have huD := hTSG.2.2.2.2.2.2 u hu.1
    change lam a (atlasCoord phi' (Q' (gamma u) ab1 ab2 (z u)) a) * C.tau (gamma u) ab1 ab2 (z u) (p a) = _
    rw [huD.2.1]
  have hlam_ne := (hContact a zc hzc_U).1
  have hDerivEq : ∀ k : ℕ, iteratedDeriv k (fun u => C'.tau (gamma u) ab1 ab2 (z u) a) u0 =
      lam a zc * iteratedDeriv k (fun u => C.tau (gamma u) ab1 ab2 (z u) (p a)) u0 := fun k => by
    rw [hTauEv.iteratedDeriv_eq, h4b1_iteratedDeriv_const_mul]
  refine ⟨(analyticAt_const.mul hPE_res.1).congr hTauEv.symm, ?_, ?_, ?_⟩
  · have h1 := hDerivEq 1
    rw [iteratedDeriv_one, iteratedDeriv_one] at h1
    rw [h1]; exact mul_ne_zero hlam_ne hPE_res.2.1
  · unfold scalarSchwarzian
    have h1 := hDerivEq 1; have h2 := hDerivEq 2; have h3 := hDerivEq 3
    rw [iteratedDeriv_one, iteratedDeriv_one] at h1
    rw [h1, h2, h3]
    have hne1 : deriv (fun u => C.tau (gamma u) ab1 ab2 (z u) (p a)) u0 ≠ 0 := hPE_res.2.1
    rw [mul_div_mul_left _ _ hlam_ne, mul_div_mul_left _ _ hlam_ne]
    exact hPE_res.2.2.1
  · intro y1 y2 hy1 hy2 hy10 hWronsk
    have hExt := hPE_res.2.2.2 y1 y2
      ⟨hOD', hy1.2.1.mono fun _ h => h.1, fun u hu => hy1.2.2 u hu.1⟩
      ⟨hOD', hy2.2.1.mono fun _ h => h.1, fun u hu => hy2.2.2 u hu.1⟩ hy10 hWronsk
    obtain ⟨tau0, v0, d0, hv0, hExtEv⟩ := hExt
    refine ⟨lam a zc * tau0, lam a zc * v0, d0, mul_ne_zero hlam_ne hv0, ?_⟩
    filter_upwards [hExtEv, hTauEv] with u huE huT
    refine ⟨huE.1, ?_⟩
    change C'.tau (gamma u) ab1 ab2 (z u) a = _
    rw [huT, huE.2]
    unfold p57ProjectiveJet; ring

private lemma h4b1PB_isObj (hOsgood : T_holo_osgood) (hKodSec : T_4_3_kodaira_line_section)
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam)
    {W_cov : Set MPt} (hCov : H4b1PBCovProps C p V' W_cov) :
    IsCalibratedAffineObject Lam (h4b1PB_C' C hn p U' V' ψ ψInv lam) := by
  have hAtlas' := h4b1PB_atlas hPB
  have hCont' := h4b1PB_contact hPB
  have hc_ne := h4b1PB_c_ne hPB
  have hQ'_char := h4b1PB_Q_char hn hPB hCov
  have hQ'_hol := h4b1PB_Q_hol hOsgood hn hPB hCov
  have hSkyKod_rel := h4b1PB_skyKod_rel hOsgood hn hPB hCov
  have hSkyAt'_ev := h4b1PB_skyAt_ev hOsgood hKodSec hn hPB hCov
  have hTors' := h4b1PB_torsor hPB
  have hLift' := h4b1PB_lift hOsgood hn hPB hCov
  have hVertPair := h4b1PB_vertPair hOsgood hn hPB hCov
  have hProjExt' := h4b1PB_projExt hOsgood hn hPB hCov
  rcases hCov with ⟨hOW_cov, h0W_cov, hSky_cov, hHol_cov, hCov_x⟩
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  have hLineC := hC.1.2.1.1
  have hTorsC := hC.2.2.2.1
  have hLiftC := hC.2.2.2.2.1
  have hKodSecC := hKodSec ι C.U C.O C.phi C.alpha C.c C.Q hC.1
  let O' := h4b1PB_O' C p U' V' ψ
  let phi' := h4b1PB_phi' C p ψ ψInv
  let alpha' := @h4b1PB_alpha' n
  let c' := h4b1PB_c' C p ψ ψInv lam
  let Q' := h4b1PB_Q' C hn p V' ψInv
  let C' := h4b1PB_C' C hn p U' V' ψ ψInv lam
  have hInc' : IsSkyIncidence U' O' phi' alpha' c' Q' :=
    ⟨hAtlas', hCont', ⟨W_cov, hOW_cov.mem_nhds h0W_cov, hQ'_hol⟩, hSkyAt'_ev⟩
  have hRayLin1 : ∀ (c0 : ℂ) (lam0 pi0 : Fin 2 → ℂ) (v : MPt),
      c0 * rayKodModel lam0 pi0 v = rayKodModel (c0 • lam0) pi0 v := fun c0 lam0 pi0 v => by
    unfold rayKodModel; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => by ring
  have hRayLin2 : ∀ (c0 : ℂ) (lam0 pi0 : Fin 2 → ℂ) (v : MPt),
      c0 * rayKodModel lam0 pi0 v = rayKodModel lam0 (c0 • pi0) v := fun c0 lam0 pi0 v => by
    unfold rayKodModel; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => by ring
  refine ⟨hInc', ?_, ?_, hTors', hLift', hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.1, ?_, hProjExt', ?_⟩
  · intro b z2
    obtain ⟨pi, hpi, hR⟩ := hC.2.1 b z2
    refine ⟨pi, hpi, fun ab1 z1 a ha => ?_⟩
    have haC := ((hQ'_char 0 h0W_cov ab1 b (z1, z2)).2.1 a).mp ha
    obtain ⟨lam0, hlam0⟩ := hR ab1 z1 (p a) haC.1
    refine ⟨(lam a (atlasCoord phi' (Q' 0 ab1 b (z1, z2)) a))⁻¹ • lam0, fun v => ?_⟩
    rw [hSkyKod_rel 0 h0W_cov v ab1 b (z1, z2) a ha, hlam0 v, hRayLin1]
  · intro ab1 z1
    obtain ⟨lam0, hlam0, hR⟩ := hC.2.2.1 ab1 z1
    refine ⟨lam0, hlam0, fun b z2 a ha => ?_⟩
    have haC := ((hQ'_char 0 h0W_cov ab1 b (z1, z2)).2.1 a).mp ha
    obtain ⟨pi, hpi⟩ := hR b z2 (p a) haC.1
    refine ⟨(lam a (atlasCoord phi' (Q' 0 ab1 b (z1, z2)) a))⁻¹ • pi, fun v => ?_⟩
    rw [hSkyKod_rel 0 h0W_cov v ab1 b (z1, z2) a ha, hpi v, hRayLin2]
  · intro ab1 ab2 z a ha v w hker u
    have hLift0 := hLiftC.self_of_nhds
    have hVP := hVertPair 0 h0W_cov hLift0.1 ab1 ab2 z a ha v w hker
    rw [hVP.2 u]
    exact hC.2.2.2.2.2.2.2.2.1 ab1 ab2 z (p a) (((hQ'_char 0 h0W_cov ab1 ab2 z).2.1 a).mp ha).1 v w hVP.1 u
  · -- Metric recovery: CalibratedAffineRecovers C' g → CalibratedAffineRecovers C g
    intro g hg
    refine hC.2.2.2.2.2.2.2.2.2.2 g ⟨hg.1, ?_⟩
    filter_upwards [hg.2, hOW_cov.mem_nhds h0W_cov, hLiftC, hLiftC.eventually_nhds, hKodSecC] with x hgx hx hLC hLC_nhds hKodX
    refine ⟨hgx.1, hgx.2.1, fun ab1 ab2 z i hi v w hker u => ?_⟩
    obtain ⟨a, ha⟩ := (hQ'_char x hx ab1 ab2 z).1
    have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
    have htr := h4b1_atlas_inChart_trans hAtlas haC.1 hi
    -- Transport kernel condition from i to p a, then to a
    obtain ⟨hODpa, hAnpa⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas hOW_cov hHol_cov ab1 ab2 (p a)
    obtain ⟨hODi, hAni⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas hOW_cov hHol_cov ab1 ab2 i
    obtain ⟨hODa', hAna'⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas' hOW_cov hQ'_hol ab1 ab2 a
    have hNhd := (hODpa.inter hODi).mem_nhds (x := (x, z)) ⟨⟨hx, haC.1⟩, ⟨hx, hi⟩⟩
    have hEq_pa : (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) (p a)) =ᶠ[𝓝 (x, z)]
        fun y => C.phi i (p a) (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) := by
      filter_upwards [hNhd] with y hy
      exact (h4b1_atlas_inChart_trans hAtlas hy.2.2 hy.1.2).2.symm
    have htr_rev := h4b1_atlas_inChart_trans hAtlas hi haC.1
    have hker_pa : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) (p a)) (x, z) (v, w) = 0 := by
      have h1 := (((hAtlas.2.2.2.1 i (p a)).differentiableAt ((hAtlas.2.1 i (p a)).1.mem_nhds htr_rev.1)).hasFDerivAt.comp
        (x, z) (hAni (x, z) ⟨hx, hi⟩).differentiableAt.hasFDerivAt).congr_of_eventuallyEq hEq_pa
      rw [h1.fderiv, ContinuousLinearMap.comp_apply, hker, map_zero]
    have hEq_a' : (fun y : MPt × (ℂ × ℂ) => atlasCoord phi' (Q' y.1 ab1 ab2 y.2) a) =ᶠ[𝓝 (x, z)]
        fun y => ψInv a (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) (p a)) := by
      filter_upwards [hODa'.mem_nhds ⟨hx, ha⟩] with y hy
      exact ((hQ'_char y.1 hy.1 ab1 ab2 y.2).2.2 a hy.2).1
    have hker_a' : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord phi' (Q' y.1 ab1 ab2 y.2) a) (x, z) (v, w) = 0 := by
      have h1 := ((hψInvAn a _ haC.2).differentiableAt.hasFDerivAt.comp (x, z)
        (hAnpa (x, z) ⟨hx, haC.1⟩).differentiableAt.hasFDerivAt).congr_of_eventuallyEq hEq_a'
      rw [h1.fderiv, ContinuousLinearMap.comp_apply, hker_pa, map_zero]
    -- Show affineVerticalPairing C ... i = affineVerticalPairing C ... (p a)
    have hTauEq : (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) =ᶠ[𝓝 (x, z)]
        fun y => (C.c (p a) i (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) (p a)))⁻¹ *
          C.tau y.1 ab1 ab2 y.2 (p a) + C.a (p a) i (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) (p a)) := by
      have hOpenL := hLC_nhds.mono fun x' hx' => hx'.2.2.2.1
      filter_upwards [hNhd, continuous_fst.continuousAt.preimage_mem_nhds hOpenL] with y hy hyL
      exact hyL ab1 ab2 y.2 (p a) i hy.1.2 hy.2.2
    have hc0 := hc_ne (p a) i _ htr.1
    have hD_c := (((hLineC.1 (p a) i).differentiableAt ((hAtlas.2.1 (p a) i).1.mem_nhds htr.1)).inv hc0).hasFDerivAt.comp
      (x, z) (hAnpa (x, z) ⟨hx, haC.1⟩).differentiableAt.hasFDerivAt
    have hD_a := ((hTorsC.1 (p a) i).differentiableAt ((hAtlas.2.1 (p a) i).1.mem_nhds htr.1)).hasFDerivAt.comp
      (x, z) (hAnpa (x, z) ⟨hx, haC.1⟩).differentiableAt.hasFDerivAt
    have hD_taui := ((hD_c.mul (hLC.1 ab1 ab2 z (p a) haC.1).hasFDerivAt).add hD_a).congr_of_eventuallyEq hTauEq
    have hTauFd : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) (v, w) =
        (C.c (p a) i (atlasCoord C.phi (C.Q x ab1 ab2 z) (p a)))⁻¹ *
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 (p a)) (x, z) (v, w) := by
      rw [hD_taui.fderiv]
      simp [hker_pa]
    have hVP_eq : affineVerticalPairing C x ab1 ab2 z i v w u =
        affineVerticalPairing C x ab1 ab2 z (p a) v w u := by
      unfold affineVerticalPairing
      have hK := (hKodX u).2.1 ab1 ab2 z (p a) i haC.1 hi
      dsimp only at hK
      rw [hTauFd, hK]
      exact h4b1_c_cancel1 hc0
    rw [hVP_eq, ← (hVertPair x hx hLC.1 ab1 ab2 z a ha v w hker_a').2 u]
    exact hgx.2.2 ab1 ab2 z a ha v w hker_a' u

private lemma h4b1PB_OVsrc_to
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam) :
    ∀ i, IsOpen ((h4b1PB_Vsrc_to C p V') i) := by
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  let Vsrc_to := h4b1PB_Vsrc_to C p V'
  intro i
  have heq : Vsrc_to i = ⋃ a : Fin n, {y ∈ C.O i (p a) | C.phi i (p a) y ∈ V' a} := by
    ext y; constructor
    · rintro ⟨_, a, ha1, ha2⟩; exact Set.mem_iUnion.mpr ⟨a, ha1, ha2⟩
    · intro hy; obtain ⟨a, ha1, ha2⟩ := Set.mem_iUnion.mp hy
      exact ⟨(hAtlas.2.1 i (p a)).2 ha1, a, ha1, ha2⟩
  change IsOpen (Vsrc_to i)
  rw [heq]
  exact isOpen_iUnion fun a =>
    (hAtlas.2.2.2.1 i (p a)).continuousOn.isOpen_inter_preimage (hAtlas.2.1 i (p a)).1 (hOV' a)

private lemma h4b1PB_f_to_inChart
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam) :
    ∀ (i : ι) (y : P9Pt) (a : Fin n), y ∈ (h4b1PB_Vsrc_to C p V') i →
      (AtlasInChart (h4b1PB_O' C p U' V' ψ) ((h4b1PB_f_to C hn p V' ψInv) (i, y)) a ↔ (y ∈ C.O i (p a) ∧ C.phi i (p a) y ∈ V' a)) ∧
      (AtlasInChart (h4b1PB_O' C p U' V' ψ) ((h4b1PB_f_to C hn p V' ψInv) (i, y)) a → atlasCoord (h4b1PB_phi' C p ψ ψInv) ((h4b1PB_f_to C hn p V' ψInv) (i, y)) a = ψInv a (C.phi i (p a) y)) := by
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  let O' := h4b1PB_O' C p U' V' ψ
  let phi' := h4b1PB_phi' C p ψ ψInv
  let f_to := h4b1PB_f_to C hn p V' ψInv
  intro i y a hy
  have hex := hy.2
  let a0 := hex.choose
  have ha0 := hex.choose_spec
  have hfto_eq : f_to (i, y) = (a0, ψInv a0 (C.phi i (p a0) y)) := by
    dsimp only [f_to, h4b1PB_f_to]; simp only [hex, ↓reduceDIte]; rfl
  have hIff : AtlasInChart O' (f_to (i, y)) a ↔ (y ∈ C.O i (p a) ∧ C.phi i (p a) y ∈ V' a) := by
    rw [hfto_eq]
    constructor
    · intro h
      have h' : ψInv a0 (C.phi i (p a0) y) ∈ U' a0 ∧
          ψ a0 (ψInv a0 (C.phi i (p a0) y)) ∈ C.O (p a0) (p a) ∧
          C.phi (p a0) (p a) (ψ a0 (ψInv a0 (C.phi i (p a0) y))) ∈ V' a := h
      rw [hRightInv a0 _ ha0.2] at h'
      have hcoc := hAtlas.2.2.2.2.2.2.1 i (p a0) (p a) y ha0.1 h'.2.1
      exact ⟨hcoc.1, by rw [← hcoc.2]; exact h'.2.2⟩
    · rintro ⟨h1, h2⟩
      have htr := h4b1_atlas_inChart_trans hAtlas (p := (i, y)) (i := p a0) (j := p a) ha0.1 h1
      dsimp only [atlasCoord, a0] at htr
      exact ⟨hψInvMap a0 ha0.2, by rw [hRightInv a0 _ ha0.2]; exact htr.1,
        by dsimp only [a0]; rw [hRightInv a0 _ ha0.2, htr.2]; exact h2⟩
  refine ⟨hIff, fun ha => ?_⟩
  have haC := hIff.mp ha
  have htr := h4b1_atlas_inChart_trans hAtlas (p := (i, y)) (i := p a0) (j := p a) ha0.1 haC.1
  dsimp only [atlasCoord, a0] at htr
  change atlasCoord phi' (f_to (i, y)) a = _
  dsimp only [atlasCoord, phi', h4b1PB_phi']
  rw [hfto_eq]
  dsimp only [a0]
  rw [hRightInv _ _ ha0.2, htr.2]

private lemma h4b1PB_mapsTo_iff
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam) :
    ∀ (q1 : ι × P9Pt) (q2 : Fin n × P9Pt),
      AtlasMapsTo C.O C.phi (h4b1PB_O' C p U' V' ψ) (h4b1PB_phi' C p ψ ψInv) (h4b1PB_Vsrc_to C p V') (h4b1PB_f_to C hn p V' ψInv) q1 q2 ↔
      AtlasMapsTo (h4b1PB_O' C p U' V' ψ) (h4b1PB_phi' C p ψ ψInv) C.O C.phi U' (h4b1PB_f_from p ψ) q2 q1 := by
  have hAtlas' := h4b1PB_atlas hPB
  have hf_to_inChart := h4b1PB_f_to_inChart hn hPB
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  let O' := h4b1PB_O' C p U' V' ψ
  let phi' := h4b1PB_phi' C p ψ ψInv
  let Vsrc_to := h4b1PB_Vsrc_to C p V'
  let f_to := h4b1PB_f_to C hn p V' ψInv
  let f_from := h4b1PB_f_from p ψ
  intro q1 q2
  constructor
  · rintro ⟨r1, h1r, hrV, hfr2⟩
    have hq2U : q2.2 ∈ U' q2.1 :=
      (hAtlas'.2.1 q2.1 (f_to r1).1).2 (hfr2.2 ▸ hAtlas'.2.2.2.2.1 _ _ hfr2.1)
    refine ⟨q2, h4b1_atlas_same_refl hAtlas' hq2U, hq2U, ?_⟩
    have hIn := hfr2.1
    have hEq := (hf_to_inChart r1.1 r1.2 q2.1 hrV).2 hIn
    have hC := (hf_to_inChart r1.1 r1.2 q2.1 hrV).1.mp hIn
    have hψ : ψ q2.1 q2.2 = C.phi r1.1 (p q2.1) r1.2 := by
      rw [← hfr2.2]
      exact (show ψ q2.1 (atlasCoord (h4b1PB_phi' C p ψ ψInv) (h4b1PB_f_to C hn p V' ψInv r1) q2.1) = _ by
        rw [hEq, hRightInv q2.1 _ hC.2])
    have hSame1 : AtlasSame C.O C.phi (f_from q2) r1 :=
      ⟨by dsimp [f_from, h4b1PB_f_from]; rw [hψ]; exact hAtlas.2.2.2.2.1 _ _ hC.1,
       by dsimp [f_from, h4b1PB_f_from]; rw [hψ]; exact hAtlas.2.2.2.2.2.1 _ _ _ hC.1⟩
    exact h4b1_atlas_same_trans hAtlas hSame1 (h4b1_atlas_same_symm hAtlas h1r)
  · rintro ⟨r2, h2r, hrU, hfr1⟩
    have hrV : ψ r2.1 r2.2 ∈ Vsrc_to (p r2.1) := by
      have hV := hψMap r2.1 hrU
      refine ⟨hVsub r2.1 hV, r2.1, by rw [(hAtlas.2.2.1 (p r2.1)).1]; exact hVsub r2.1 hV, ?_⟩
      rw [(hAtlas.2.2.1 (p r2.1)).2 _ (hVsub r2.1 hV)]; exact hV
    refine ⟨f_from r2, h4b1_atlas_same_symm hAtlas hfr1, hrV, ?_⟩
    have hIn : AtlasInChart O' (f_to (f_from r2)) r2.1 :=
      (hf_to_inChart (p r2.1) (ψ r2.1 r2.2) r2.1 hrV).1.mpr
        ⟨by rw [(hAtlas.2.2.1 (p r2.1)).1]; exact hVsub r2.1 (hψMap r2.1 hrU),
         by rw [(hAtlas.2.2.1 (p r2.1)).2 _ (hVsub r2.1 (hψMap r2.1 hrU))]; exact hψMap r2.1 hrU⟩
    have hEq : atlasCoord phi' (f_to (f_from r2)) r2.1 = r2.2 := by
      rw [(hf_to_inChart (p r2.1) (ψ r2.1 r2.2) r2.1 hrV).2 hIn,
        (hAtlas.2.2.1 (p r2.1)).2 _ (hVsub r2.1 (hψMap r2.1 hrU)), hLeftInv r2.1 r2.2 hrU]
    exact h4b1_atlas_same_trans hAtlas' ⟨hIn, hEq⟩ (h4b1_atlas_same_symm hAtlas' h2r)

private lemma h4b1PB_mapOn_to
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam) :
    IsAtlasMapOn C.O C.phi (h4b1PB_O' C p U' V' ψ) (h4b1PB_phi' C p ψ ψInv) (h4b1PB_Vsrc_to C p V') (h4b1PB_f_to C hn p V' ψInv) := by
  have hAtlas' := h4b1PB_atlas hPB
  have hf_to_inChart := h4b1PB_f_to_inChart hn hPB
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  let O' := h4b1PB_O' C p U' V' ψ
  let phi' := h4b1PB_phi' C p ψ ψInv
  let Vsrc_to := h4b1PB_Vsrc_to C p V'
  let f_to := h4b1PB_f_to C hn p V' ψInv
  refine ⟨?_, ?_⟩
  · intro q1 q2 hq1 hq2 hSame
    obtain ⟨a, ha1, ha2⟩ := hq2.2
    have h1a : q1.2 ∈ C.O q1.1 (p a) ∧ C.phi q1.1 (p a) q1.2 = C.phi q2.1 (p a) q2.2 :=
      h4b1_atlas_same_inChart hAtlas hSame ha1
    have hIn1 : AtlasInChart O' (f_to q1) a :=
      (hf_to_inChart q1.1 q1.2 a hq1).1.mpr ⟨h1a.1, by rw [h1a.2]; exact ha2⟩
    have hIn2 : AtlasInChart O' (f_to q2) a :=
      (hf_to_inChart q2.1 q2.2 a hq2).1.mpr ⟨ha1, ha2⟩
    have hEq1 := (hf_to_inChart q1.1 q1.2 a hq1).2 hIn1
    have hEq2 := (hf_to_inChart q2.1 q2.2 a hq2).2 hIn2
    exact h4b1_atlas_same_of_inChart hAtlas' hIn1 hIn2 (by rw [hEq1, h1a.2, ← hEq2])
  · intro q hq
    obtain ⟨a, ha1, ha2⟩ := hq.2
    have hOpenA : IsOpen {y ∈ C.O q.1 (p a) | C.phi q.1 (p a) y ∈ V' a} :=
      (hAtlas.2.2.2.1 q.1 (p a)).continuousOn.isOpen_inter_preimage (hAtlas.2.1 q.1 (p a)).1 (hOV' a)
    refine ⟨a, ?_, ?_⟩
    · filter_upwards [hOpenA.mem_nhds ⟨ha1, ha2⟩] with y hy
      exact (hf_to_inChart q.1 y a ⟨(hAtlas.2.1 q.1 (p a)).2 hy.1, a, hy.1, hy.2⟩).1.mpr hy
    · have hEqEv : (fun y => atlasCoord phi' (f_to (q.1, y)) a) =ᶠ[𝓝 q.2]
          fun y => ψInv a (C.phi q.1 (p a) y) := by
        filter_upwards [hOpenA.mem_nhds ⟨ha1, ha2⟩] with y hy
        have hyV : y ∈ Vsrc_to q.1 := ⟨(hAtlas.2.1 q.1 (p a)).2 hy.1, a, hy.1, hy.2⟩
        exact (hf_to_inChart q.1 y a hyV).2 ((hf_to_inChart q.1 y a hyV).1.mpr hy)
      exact ((hψInvAn a _ ha2).differentiableAt.comp q.2
        ((hAtlas.2.2.2.1 q.1 (p a)).differentiableAt ((hAtlas.2.1 q.1 (p a)).1.mem_nhds ha1))).congr_of_eventuallyEq hEqEv

private lemma h4b1PB_mapOn_from
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam) :
    IsAtlasMapOn (h4b1PB_O' C p U' V' ψ) (h4b1PB_phi' C p ψ ψInv) C.O C.phi U' (h4b1PB_f_from p ψ) := by
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  let f_from := h4b1PB_f_from p ψ
  refine ⟨?_, ?_⟩
  · intro q1 q2 hq1 hq2 hSame
    have hO : ψ q1.1 q1.2 ∈ C.O (p q1.1) (p q2.1) := hSame.1.2.1
    have hEq : C.phi (p q1.1) (p q2.1) (ψ q1.1 q1.2) = ψ q2.1 q2.2 := by
      rw [← hSame.2]; exact (hRightInv q2.1 _ hSame.1.2.2).symm
    exact ⟨hO, hEq⟩
  · intro q hq
    refine ⟨p q.1, ?_, ?_⟩
    · filter_upwards [(hOU' q.1).mem_nhds hq] with w hw
      dsimp only [AtlasInChart, f_from, h4b1PB_f_from]
      rw [(hAtlas.2.2.1 (p q.1)).1]; exact hVsub q.1 (hψMap q.1 hw)
    · have hEqEv : (fun w => atlasCoord C.phi (f_from (q.1, w)) (p q.1)) =ᶠ[𝓝 q.2] ψ q.1 := by
        filter_upwards [(hOU' q.1).mem_nhds hq] with w hw
        exact (hAtlas.2.2.1 (p q.1)).2 _ (hVsub q.1 (hψMap q.1 hw))
      exact (hψAn q.1 q.2 hq).differentiableAt.congr_of_eventuallyEq hEqEv

private lemma h4b1PB_nbhd_C
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam) :
    IsAtlasNbhd C.U C.O C.phi (h4b1PB_Vsrc_to C p V') {q | ∃ ab1 ab2 z, q = C.Q 0 ab1 ab2 z} := by
  have hOVsrc_to := h4b1PB_OVsrc_to hPB
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  refine ⟨fun i => ⟨hOVsrc_to i, fun _ hy => hy.1⟩, ?_⟩
  rintro _ ⟨ab1, ab2, z, rfl⟩
  obtain ⟨a, haIn, haV⟩ := hCov0 ab1 ab2 z
  refine ⟨(p a, atlasCoord C.phi (C.Q 0 ab1 ab2 z) (p a)), ⟨haIn, rfl⟩,
    hVsub a haV, a, by rw [(hAtlas.2.2.1 (p a)).1]; exact hVsub a haV,
    by rw [(hAtlas.2.2.1 (p a)).2 _ (hVsub a haV)]; exact haV⟩

private lemma h4b1PB_nbhd_C'
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam)
    {W_cov : Set MPt} (hCov : H4b1PBCovProps C p V' W_cov) :
    IsAtlasNbhd U' (h4b1PB_O' C p U' V' ψ) (h4b1PB_phi' C p ψ ψInv) U' {q | ∃ ab1 ab2 z, q = (h4b1PB_Q' C hn p V' ψInv) 0 ab1 ab2 z} := by
  have hQ'_char := h4b1PB_Q_char hn hPB hCov
  rcases hCov with ⟨hOW_cov, h0W_cov, hSky_cov, hHol_cov, hCov_x⟩
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  let phi' := h4b1PB_phi' C p ψ ψInv
  let Q' := h4b1PB_Q' C hn p V' ψInv
  refine ⟨fun a => ⟨hOU' a, Subset.rfl⟩, ?_⟩
  rintro _ ⟨ab1, ab2, z, rfl⟩
  obtain ⟨a, ha⟩ := (hQ'_char 0 h0W_cov ab1 ab2 z).1
  have haC := ((hQ'_char 0 h0W_cov ab1 ab2 z).2.1 a).mp ha
  refine ⟨(a, atlasCoord phi' (Q' 0 ab1 ab2 z) a), ⟨ha, rfl⟩, ?_⟩
  rw [((hQ'_char 0 h0W_cov ab1 ab2 z).2.2 a ha).1]; exact hψInvMap a haC.2

private lemma h4b1PB_comp_to
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam)
    {W_cov : Set MPt} (hCov : H4b1PBCovProps C p V' W_cov) :
    IsCalibratedAffineComparison C (h4b1PB_C' C hn p U' V' ψ ψInv lam) (h4b1PB_h_to C hn p U' V' ψ ψInv lam) := by
  have hAtlas' := h4b1PB_atlas hPB
  have hc_ne := h4b1PB_c_ne hPB
  have hQ'_char := h4b1PB_Q_char hn hPB hCov
  have hf_to_inChart := h4b1PB_f_to_inChart hn hPB
  have hMapsTo_iff := h4b1PB_mapsTo_iff hn hPB
  have hMapOn_to := h4b1PB_mapOn_to hn hPB
  have hMapOn_from := h4b1PB_mapOn_from hPB
  have hNbhd_C := h4b1PB_nbhd_C hPB
  have hNbhd_C' := h4b1PB_nbhd_C' hn hPB hCov
  rcases hCov with ⟨hOW_cov, h0W_cov, hSky_cov, hHol_cov, hCov_x⟩
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  have hContC := hC.1.2.1
  have hLineC := hContC.1
  have hTorsC := hC.2.2.2.1
  have hLiftC := hC.2.2.2.2.1
  let O' := h4b1PB_O' C p U' V' ψ
  let phi' := h4b1PB_phi' C p ψ ψInv
  let alpha' := @h4b1PB_alpha' n
  let c' := h4b1PB_c' C p ψ ψInv lam
  let a' := h4b1PB_a' C p ψ ψInv lam
  let Q' := h4b1PB_Q' C hn p V' ψInv
  let tau' := h4b1PB_tau' C hn p V' ψ ψInv lam
  let C' := h4b1PB_C' C hn p U' V' ψ ψInv lam
  let Vsrc_to := h4b1PB_Vsrc_to C p V'
  let f_to := h4b1PB_f_to C hn p V' ψInv
  let h_to := h4b1PB_h_to C hn p U' V' ψ ψInv lam
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hNbhd_C, hNbhd_C', hMapOn_to, hMapOn_from,
    fun p1 p2 h => (hMapsTo_iff p1 p2).mp h, fun p1 p2 h => (hMapsTo_iff p1 p2).mpr h,
    ?_, ?_, ?_, ?_⟩
  · intro i a
    have hOpen : IsOpen {y | y ∈ Vsrc_to i ∧ AtlasInChart O' (f_to (i, y)) a} := by
      have heq : {y | y ∈ Vsrc_to i ∧ AtlasInChart O' (f_to (i, y)) a} =
          {y ∈ C.O i (p a) | C.phi i (p a) y ∈ V' a} := by
        ext y; constructor
        · rintro ⟨hyV, hyIn⟩; exact (hf_to_inChart i y a hyV).1.mp hyIn
        · rintro ⟨h1, h2⟩
          have hyV : y ∈ Vsrc_to i := ⟨(hAtlas.2.1 i (p a)).2 h1, a, h1, h2⟩
          exact ⟨hyV, (hf_to_inChart i y a hyV).1.mpr ⟨h1, h2⟩⟩
      rw [heq]
      exact (hAtlas.2.2.2.1 i (p a)).continuousOn.isOpen_inter_preimage (hAtlas.2.1 i (p a)).1 (hOV' a)
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have hC_in := (hf_to_inChart i y a hy.1).1.mp hy.2
      have hφ_d := (hAtlas.2.2.2.1 i (p a)).differentiableAt ((hAtlas.2.1 i (p a)).1.mem_nhds hC_in.1)
      have hψInv_d := (hψInvAn a _ hC_in.2).differentiableAt
      have hlam_d := (hlamAn a _ (hψInvMap a hC_in.2)).differentiableAt
      have hlam_ne := (hContact a _ (hψInvMap a hC_in.2)).1
      have hc_d := (hLineC.1 i (p a)).differentiableAt ((hAtlas.2.1 i (p a)).1.mem_nhds hC_in.1)
      have hcomp := h4b1_diff_comp (h4b1_diff_comp hφ_d hψInv_d) hlam_d
      exact ((hcomp.inv hlam_ne).mul hc_d).differentiableWithinAt
    · have hC_in := (hf_to_inChart i y a hy.1).1.mp hy.2
      have hφ_d := (hAtlas.2.2.2.1 i (p a)).differentiableAt ((hAtlas.2.1 i (p a)).1.mem_nhds hC_in.1)
      have hψInv_d := (hψInvAn a _ hC_in.2).differentiableAt
      have hlam_d := (hlamAn a _ (hψInvMap a hC_in.2)).differentiableAt
      have ha_d := (hTorsC.1 i (p a)).differentiableAt ((hAtlas.2.1 i (p a)).1.mem_nhds hC_in.1)
      have hcomp := h4b1_diff_comp (h4b1_diff_comp hφ_d hψInv_d) hlam_d
      exact (hcomp.mul ha_d).differentiableWithinAt
  · intro i y a hy ha
    have hC_in := (hf_to_inChart i y a hy).1.mp ha
    have hCoord := (hf_to_inChart i y a hy).2 ha
    have hwU := hψInvMap a hC_in.2
    have hlam_ne := (hContact a _ hwU).1
    have hc0 := hc_ne i (p a) y hC_in.1
    refine ⟨mul_ne_zero (inv_ne_zero hlam_ne) hc0, fun w => ?_⟩
    have hOpenA : IsOpen {y' ∈ C.O i (p a) | C.phi i (p a) y' ∈ V' a} :=
      (hAtlas.2.2.2.1 i (p a)).continuousOn.isOpen_inter_preimage (hAtlas.2.1 i (p a)).1 (hOV' a)
    have hEqEv : (fun y' => ψ a (atlasCoord phi' (f_to (i, y')) a)) =ᶠ[𝓝 y] C.phi i (p a) := by
      filter_upwards [hOpenA.mem_nhds hC_in] with y' hy'
      have hy'V : y' ∈ Vsrc_to i := ⟨(hAtlas.2.1 i (p a)).2 hy'.1, a, hy'.1, hy'.2⟩
      rw [(hf_to_inChart i y' a hy'V).2 ((hf_to_inChart i y' a hy'V).1.mpr hy'), hRightInv a _ hy'.2]
    have hfto_d : DifferentiableAt ℂ (fun y' => atlasCoord phi' (f_to (i, y')) a) y := by
      have hEq2 : (fun y' => atlasCoord phi' (f_to (i, y')) a) =ᶠ[𝓝 y] fun y' => ψInv a (C.phi i (p a) y') := by
        filter_upwards [hOpenA.mem_nhds hC_in] with y' hy'
        have hy'V : y' ∈ Vsrc_to i := ⟨(hAtlas.2.1 i (p a)).2 hy'.1, a, hy'.1, hy'.2⟩
        exact (hf_to_inChart i y' a hy'V).2 ((hf_to_inChart i y' a hy'V).1.mpr hy')
      exact ((hψInvAn a _ hC_in.2).differentiableAt.comp y
        ((hAtlas.2.2.2.1 i (p a)).differentiableAt ((hAtlas.2.1 i (p a)).1.mem_nhds hC_in.1))).congr_of_eventuallyEq hEq2
    have hwU' : atlasCoord phi' (f_to (i, y)) a ∈ U' a := by rw [hCoord]; exact hwU
    have hChain : fderiv ℂ (ψ a) (atlasCoord phi' (f_to (i, y)) a)
          (fderiv ℂ (fun y' => atlasCoord phi' (f_to (i, y')) a) y w) =
        fderiv ℂ (C.phi i (p a)) y w := by
      have h1 := ((hψAn a _ hwU').differentiableAt.hasFDerivAt.comp y
        hfto_d.hasFDerivAt).congr_of_eventuallyEq hEqEv.symm
      have h2 := ((hAtlas.2.2.2.1 i (p a)).differentiableAt ((hAtlas.2.1 i (p a)).1.mem_nhds hC_in.1)).hasFDerivAt
      simpa using congrArg (fun L : P9Pt →L[ℂ] P9Pt => L w) (h1.unique h2)
    have h1 := (hContact a (atlasCoord phi' (f_to (i, y)) a) hwU').2
      (fderiv ℂ (fun y' => atlasCoord phi' (f_to (i, y')) a) y w)
    rw [hChain, show ψ a (atlasCoord phi' (f_to (i, y)) a) = C.phi i (p a) y by
      rw [hCoord, hRightInv a _ hC_in.2], hContC.2.2.2.2 i (p a) y hC_in.1 w] at h1
    dsimp only [C', h4b1PB_C', alpha', h_to, h4b1PB_h_to]
    rw [p81ContactFormCLM_apply]
    change p81ContactForm (atlasCoord phi' (f_to (i, y)) a) (fderiv ℂ (fun y' => atlasCoord phi' (f_to (i, y')) a) y w) = _
    have hmul := congrArg (fun z => (lam a (ψInv a (C.phi i (p a) y)))⁻¹ * z) h1.symm
    rw [hCoord] at hmul ⊢
    simpa [← mul_assoc, inv_mul_cancel₀ hlam_ne] using hmul
  · intro i i2 a a2 y y2 hy hy2 hSame ha ha2
    have haC := (hf_to_inChart i y a hy).1.mp ha
    have ha2C := (hf_to_inChart i2 y2 a2 hy2).1.mp ha2
    have hCa := (hf_to_inChart i y a hy).2 ha
    have hCa2 := (hf_to_inChart i2 y2 a2 hy2).2 ha2
    have hSame2 : C.phi i i2 y = y2 := hSame.2
    have hcoc1 := hAtlas.2.2.2.2.2.2.1 i i2 (p a2) y hSame.1 (by rw [hSame2]; exact ha2C.1)
    have htr_aa2 := h4b1_atlas_inChart_trans hAtlas (p := (i, y)) (i := p a) (j := p a2) haC.1 hcoc1.1
    dsimp only [atlasCoord] at htr_aa2
    have hphi'_eq : h4b1PB_phi' C p ψ ψInv a a2 (atlasCoord (h4b1PB_phi' C p ψ ψInv) (h4b1PB_f_to C hn p V' ψInv (i, y)) a) =
        ψInv a2 (C.phi i2 (p a2) y2) := by
      dsimp only [h4b1PB_phi']
      rw [hCa, hRightInv a _ haC.2, htr_aa2.2, ← hcoc1.2, hSame2]
    have hlam_a_ne := (hContact a _ (hψInvMap a haC.2)).1
    have hlam_a2_ne := (hContact a2 _ (hψInvMap a2 ha2C.2)).1
    have hcoc_c1 := hLineC.2.2 i i2 (p a2) y hSame.1 (by rw [hSame2]; exact ha2C.1)
    have hcoc_c2 := hLineC.2.2 i (p a) (p a2) y haC.1 htr_aa2.1
    have hcoc_a1 := hTorsC.2.2 i i2 (p a2) y hSame.1 (by rw [hSame2]; exact ha2C.1)
    have hcoc_a2 := hTorsC.2.2 i (p a) (p a2) y haC.1 htr_aa2.1
    have hc0 := hc_ne i2 (p a2) y2 ha2C.1
    have hc1 := hc_ne (p a) (p a2) (C.phi i (p a) y) htr_aa2.1
    refine ⟨?_, ?_⟩
    · dsimp only [C', h4b1PB_C', c', h4b1PB_c', h_to, h4b1PB_h_to]
      rw [hphi'_eq, hCa, hRightInv a _ haC.2, ← hSame2]
      rw [mul_assoc, hcoc_c1, ← hcoc_c2]
      exact h4b1_c_pb_sec hlam_a_ne
    · dsimp only [C', h4b1PB_C', a', h4b1PB_a', c', h4b1PB_c', h_to, h4b1PB_h_to]
      rw [hphi'_eq, hCa, hRightInv a _ haC.2]
      have h1 : C.a i (p a2) y = C.a i2 (p a2) y2 + (C.c i2 (p a2) y2)⁻¹ * C.a i i2 y := by
        rw [← hSame2]; exact hcoc_a1
      have h2 : C.a i (p a2) y = C.a (p a) (p a2) (C.phi i (p a) y) +
          (C.c (p a) (p a2) (C.phi i (p a) y))⁻¹ * C.a i (p a) y := hcoc_a2
      have heqA : C.a i2 (p a2) y2 + (C.c i2 (p a2) y2)⁻¹ * C.a i i2 y =
          C.a (p a) (p a2) (C.phi i (p a) y) +
            (C.c (p a) (p a2) (C.phi i (p a) y))⁻¹ * C.a i (p a) y := h1.symm.trans h2
      exact h4b1_c_pb_comp_to_shift hlam_a_ne hlam_a2_ne hc0 hc1 heqA
  · filter_upwards [hOW_cov.mem_nhds h0W_cov, hLiftC] with x hx hLC
    refine ⟨fun a z1 => (a, z1), fun b z2 => (b, z2), fun ab1 ab2 z => ?_⟩
    obtain ⟨a0, ha0⟩ := (hQ'_char x hx ab1 ab2 z).1
    have ha0C := ((hQ'_char x hx ab1 ab2 z).2.1 a0).mp ha0
    refine ⟨?_, ?_⟩
    · refine ⟨(p a0, atlasCoord C.phi (C.Q x ab1 ab2 z) (p a0)), ⟨ha0C.1, rfl⟩,
        ⟨hVsub a0 ha0C.2, a0, by rw [(hAtlas.2.2.1 (p a0)).1]; exact hVsub a0 ha0C.2,
         by rw [(hAtlas.2.2.1 (p a0)).2 _ (hVsub a0 ha0C.2)]; exact ha0C.2⟩, ?_⟩
      have hyV : atlasCoord C.phi (C.Q x ab1 ab2 z) (p a0) ∈ Vsrc_to (p a0) :=
        ⟨hVsub a0 ha0C.2, a0, by rw [(hAtlas.2.2.1 (p a0)).1]; exact hVsub a0 ha0C.2,
         by rw [(hAtlas.2.2.1 (p a0)).2 _ (hVsub a0 ha0C.2)]; exact ha0C.2⟩
      have hIn : AtlasInChart O' (f_to (p a0, atlasCoord C.phi (C.Q x ab1 ab2 z) (p a0))) a0 :=
        (hf_to_inChart (p a0) _ a0 hyV).1.mpr
          ⟨by rw [(hAtlas.2.2.1 (p a0)).1]; exact hVsub a0 ha0C.2,
           by rw [(hAtlas.2.2.1 (p a0)).2 _ (hVsub a0 ha0C.2)]; exact ha0C.2⟩
      have hEq : atlasCoord phi' (f_to (p a0, atlasCoord C.phi (C.Q x ab1 ab2 z) (p a0))) a0 =
          atlasCoord phi' (Q' x ab1 ab2 z) a0 := by
        rw [(hf_to_inChart (p a0) _ a0 hyV).2 hIn,
          (hAtlas.2.2.1 (p a0)).2 _ (hVsub a0 ha0C.2),
          ((hQ'_char x hx ab1 ab2 z).2.2 a0 ha0).1]
      exact h4b1_atlas_same_of_inChart hAtlas' hIn ha0 hEq
    · intro i a hi
      dsimp only
      simp only [Prod.mk.eta]
      intro hyV haIn haQ'
      have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp haQ'
      have htr := h4b1_atlas_inChart_trans hAtlas hi haC.1
      have hCoord := ((hQ'_char x hx ab1 ab2 z).2.2 a haQ').1
      have hwU : atlasCoord phi' (Q' x ab1 ab2 z) a ∈ U' a := by rw [hCoord]; exact hψInvMap a haC.2
      have hlam_ne := (hContact a _ hwU).1
      have hc0 := hc_ne i (p a) _ htr.1
      dsimp only [C', h4b1PB_C', tau', h4b1PB_tau', h_to, h4b1PB_h_to, id]
      rw [htr.2, ← hCoord, hLC.2.2.2.1 ab1 ab2 z i (p a) hi haC.1]
      dsimp only [phi', Q'] at hlam_ne ⊢
      exact h4b1_c_pb_comp_to_tau hlam_ne hc0

private lemma h4b1PB_comp_from
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam)
    {W_cov : Set MPt} (hCov : H4b1PBCovProps C p V' W_cov) :
    IsCalibratedAffineComparison (h4b1PB_C' C hn p U' V' ψ ψInv lam) C (h4b1PB_h_from C hn p U' V' ψ ψInv lam) := by
  have hc_ne := h4b1PB_c_ne hPB
  have hQ'_char := h4b1PB_Q_char hn hPB hCov
  have hMapsTo_iff := h4b1PB_mapsTo_iff hn hPB
  have hMapOn_to := h4b1PB_mapOn_to hn hPB
  have hMapOn_from := h4b1PB_mapOn_from hPB
  have hNbhd_C := h4b1PB_nbhd_C hPB
  have hNbhd_C' := h4b1PB_nbhd_C' hn hPB hCov
  rcases hCov with ⟨hOW_cov, h0W_cov, hSky_cov, hHol_cov, hCov_x⟩
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  have hContC := hC.1.2.1
  have hLineC := hContC.1
  have hTorsC := hC.2.2.2.1
  have hLiftC := hC.2.2.2.2.1
  let phi' := h4b1PB_phi' C p ψ ψInv
  let alpha' := @h4b1PB_alpha' n
  let c' := h4b1PB_c' C p ψ ψInv lam
  let a' := h4b1PB_a' C p ψ ψInv lam
  let Q' := h4b1PB_Q' C hn p V' ψInv
  let tau' := h4b1PB_tau' C hn p V' ψ ψInv lam
  let C' := h4b1PB_C' C hn p U' V' ψ ψInv lam
  let f_from := h4b1PB_f_from p ψ
  let h_from := h4b1PB_h_from C hn p U' V' ψ ψInv lam
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hNbhd_C', hNbhd_C, hMapOn_from, hMapOn_to,
    fun p1 p2 h => (hMapsTo_iff p2 p1).mpr h, fun p1 p2 h => (hMapsTo_iff p2 p1).mp h,
    ?_, ?_, ?_, ?_⟩
  · intro a i
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · have hψ_d := (hψAn a w hw.1).differentiableAt
      have hc_d := (hLineC.1 (p a) i).differentiableAt ((hAtlas.2.1 (p a) i).1.mem_nhds hw.2)
      have hlam_d := (hlamAn a w hw.1).differentiableAt
      exact ((hc_d.comp w hψ_d).mul hlam_d).differentiableWithinAt
    · have hψ_d := (hψAn a w hw.1).differentiableAt
      have ha_d := (hTorsC.1 (p a) i).differentiableAt ((hAtlas.2.1 (p a) i).1.mem_nhds hw.2)
      exact (ha_d.comp w hψ_d).differentiableWithinAt
  · intro a w i hw hi
    have hlam_ne := (hContact a w hw).1
    have hc0 := hc_ne (p a) i (ψ a w) hi
    refine ⟨mul_ne_zero hc0 hlam_ne, fun v => ?_⟩
    have hChain : fderiv ℂ (fun w' => C.phi (p a) i (ψ a w')) w v =
        fderiv ℂ (C.phi (p a) i) (ψ a w) (fderiv ℂ (ψ a) w v) := by
      have h1 := ((hAtlas.2.2.2.1 (p a) i).differentiableAt ((hAtlas.2.1 (p a) i).1.mem_nhds hi)).hasFDerivAt.comp w
        (hψAn a w hw).differentiableAt.hasFDerivAt
      change fderiv ℂ (C.phi (p a) i ∘ ψ a) w v = _
      simpa using congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v) h1.fderiv
    dsimp only [h_from, h4b1PB_h_from, f_from, h4b1PB_f_from, atlasCoord, C', h4b1PB_C', alpha']
    rw [hChain, hContC.2.2.2.2 (p a) i (ψ a w) hi, (hContact a w hw).2 v, p81ContactFormCLM_apply]
    ring
  · intro a a2 i i2 w w2 hw hw2 hSame hi hi2
    have hSame2 : h4b1PB_phi' C p ψ ψInv a a2 w = w2 := hSame.2
    have hψ2 : ψ a2 w2 = C.phi (p a) (p a2) (ψ a w) := by
      rw [← hSame2]; exact hRightInv a2 _ hSame.1.2.2
    have hcoc1 := hAtlas.2.2.2.2.2.2.1 (p a) (p a2) i2 (ψ a w) hSame.1.2.1 (by rw [← hψ2]; exact hi2)
    have htr := h4b1_atlas_inChart_trans hAtlas hi hcoc1.1
    have hcoc_c1 := hLineC.2.2 (p a) (p a2) i2 (ψ a w) hSame.1.2.1 (by rw [← hψ2]; exact hi2)
    have hcoc_c2 := hLineC.2.2 (p a) i i2 (ψ a w) hi htr.1
    have hcoc_a1 := hTorsC.2.2 (p a) (p a2) i2 (ψ a w) hSame.1.2.1 (by rw [← hψ2]; exact hi2)
    have hcoc_a2 := hTorsC.2.2 (p a) i i2 (ψ a w) hi htr.1
    have hlam2_ne := (hContact a2 w2 hw2).1
    have hc1 := hc_ne (p a2) i2 (ψ a2 w2) hi2
    have hc2 := hc_ne i i2 (C.phi (p a) i (ψ a w)) htr.1
    refine ⟨?_, ?_⟩
    · dsimp only [C', h4b1PB_C', c', h4b1PB_c', h_from, h4b1PB_h_from, f_from, h4b1PB_f_from, atlasCoord]
      rw [hSame2]
      calc C.c (p a2) i2 (ψ a2 w2) * lam a2 w2 *
            ((lam a2 w2)⁻¹ * (C.c (p a) (p a2) (ψ a w) * lam a w))
          = (C.c (p a2) i2 (C.phi (p a) (p a2) (ψ a w)) * C.c (p a) (p a2) (ψ a w)) *
              (lam a2 w2 * (lam a2 w2)⁻¹) * lam a w := by rw [hψ2]; ring
        _ = C.c i i2 (C.phi (p a) i (ψ a w)) * (C.c (p a) i (ψ a w) * lam a w) := by
            rw [hcoc_c1, ← hcoc_c2, mul_inv_cancel₀ hlam2_ne, mul_one]; ring
    · dsimp only [C', h4b1PB_C', a', h4b1PB_a', h_from, h4b1PB_h_from, f_from, h4b1PB_f_from, atlasCoord]
      rw [hSame2]
      have h1 : C.a (p a) i2 (ψ a w) = C.a (p a2) i2 (ψ a2 w2) +
          (C.c (p a2) i2 (ψ a2 w2))⁻¹ * C.a (p a) (p a2) (ψ a w) := by
        rw [hψ2]; exact hcoc_a1
      have hEq : C.a (p a2) i2 (ψ a2 w2) + (C.c (p a2) i2 (ψ a2 w2))⁻¹ * C.a (p a) (p a2) (ψ a w) =
          C.a i i2 (C.phi (p a) i (ψ a w)) + (C.c i i2 (C.phi (p a) i (ψ a w)))⁻¹ * C.a (p a) i (ψ a w) :=
        h1.symm.trans hcoc_a2
      exact h4b1_c_pb_comp_from_shift hlam2_ne hc1 hc2 hEq
  · filter_upwards [hOW_cov.mem_nhds h0W_cov, hLiftC] with x hx hLC
    refine ⟨fun a z1 => (a, z1), fun b z2 => (b, z2), fun ab1 ab2 z => ?_⟩
    obtain ⟨a0, ha0⟩ := (hQ'_char x hx ab1 ab2 z).1
    have ha0C := ((hQ'_char x hx ab1 ab2 z).2.1 a0).mp ha0
    have hCa0 := ((hQ'_char x hx ab1 ab2 z).2.2 a0 ha0).1
    refine ⟨?_, ?_⟩
    · refine ⟨(a0, atlasCoord phi' (Q' x ab1 ab2 z) a0), ⟨ha0, rfl⟩,
        by rw [hCa0]; exact hψInvMap a0 ha0C.2, ?_⟩
      dsimp only [f_from, h4b1PB_f_from]
      rw [hCa0, hRightInv a0 _ ha0C.2]
      exact h4b1_atlas_same_symm hAtlas ⟨ha0C.1, rfl⟩
    · intro a i ha
      dsimp only
      simp only [Prod.mk.eta]
      intro hwU hi_f hiQ
      have haC := ((hQ'_char x hx ab1 ab2 z).2.1 a).mp ha
      have hCa := ((hQ'_char x hx ab1 ab2 z).2.2 a ha).1
      have hψa : ψ a (atlasCoord phi' (Q' x ab1 ab2 z) a) = atlasCoord C.phi (C.Q x ab1 ab2 z) (p a) := by
        rw [hCa, hRightInv a _ haC.2]
      have hlam_ne := (hContact a _ hwU).1
      have hIn_i : atlasCoord C.phi (C.Q x ab1 ab2 z) (p a) ∈ C.O (p a) i := by rw [← hψa]; exact hi_f
      have hc0 := hc_ne (p a) i _ hIn_i
      dsimp only [C', h4b1PB_C', tau', h4b1PB_tau', h_from, h4b1PB_h_from, id]
      rw [hψa, hLC.2.2.2.1 ab1 ab2 z (p a) i haC.1 hiQ]
      exact h4b1_c_pb_comp_from_tau hlam_ne hc0

private lemma h4b1PB_germ_CC
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam) :
    CalibratedAffineComparisonGermEq C C
      (h4CompAffHom (h4b1PB_C' C hn p U' V' ψ ψInv lam) (h4b1PB_h_to C hn p U' V' ψ ψInv lam) (h4b1PB_h_from C hn p U' V' ψ ψInv lam)) (idCalibratedAffineHom C) := by
  have hc_ne := h4b1PB_c_ne hPB
  have hf_to_inChart := h4b1PB_f_to_inChart hn hPB
  have hNbhd_C := h4b1PB_nbhd_C hPB
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  have hLineC := hC.1.2.1.1
  have hTorsC := hC.2.2.2.1
  let O' := h4b1PB_O' C p U' V' ψ
  let phi' := h4b1PB_phi' C p ψ ψInv
  let C' := h4b1PB_C' C hn p U' V' ψ ψInv lam
  let Vsrc_to := h4b1PB_Vsrc_to C p V'
  let f_to := h4b1PB_f_to C hn p V' ψInv
  let f_from := h4b1PB_f_from p ψ
  let h_to := h4b1PB_h_to C hn p U' V' ψ ψInv lam
  let h_from := h4b1PB_h_from C hn p U' V' ψ ψInv lam
  refine ⟨Filter.EventuallyEq.rfl, Vsrc_to, hNbhd_C, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨q0, hqq0, hq0V⟩ := hq
    have hq0U : q0.2 ∈ C.U q0.1 := hq0V.1
    refine ⟨⟨q0, hqq0, hq0V, ?_⟩, ⟨q0, hqq0, hq0U⟩⟩
    obtain ⟨a, ha1, ha2⟩ := hq0V.2
    have hIn := (hf_to_inChart q0.1 q0.2 a hq0V).1.mpr ⟨ha1, ha2⟩
    exact ⟨a, hIn, by rw [(hf_to_inChart q0.1 q0.2 a hq0V).2 hIn]; exact hψInvMap a ha2⟩
  · intro q1 q2 hq1
    have hComp_f : ∀ r : ι × P9Pt, r.2 ∈ Vsrc_to r.1 →
        AtlasSame C.O C.phi ((h4CompAffHom C' h_to h_from).f r) r := by
      intro r hrV
      obtain ⟨a, ha1, ha2⟩ := hrV.2
      have hex : ∃ j : Fin n, AtlasInChart O' (f_to r) j ∧ atlasCoord phi' (f_to r) j ∈ U' j :=
        ⟨a, (hf_to_inChart r.1 r.2 a hrV).1.mpr ⟨ha1, ha2⟩,
         by rw [(hf_to_inChart r.1 r.2 a hrV).2 ((hf_to_inChart r.1 r.2 a hrV).1.mpr ⟨ha1, ha2⟩)]; exact hψInvMap a ha2⟩
      dsimp only [O', phi', f_to] at hex
      dsimp only [h4CompAffHom, h_to, h4b1PB_h_to, h_from, h4b1PB_h_from, C', h4b1PB_C']
      simp only [hex, ↓reduceDIte]
      set j := hex.choose
      have hj := hex.choose_spec
      have hjC := (hf_to_inChart r.1 r.2 j hrV).1.mp hj.1
      dsimp only [f_from, h4b1PB_f_from]
      rw [(hf_to_inChart r.1 r.2 j hrV).2 hj.1, hRightInv j _ hjC.2]
      exact ⟨hAtlas.2.2.2.2.1 _ _ hjC.1, hAtlas.2.2.2.2.2.1 _ _ _ hjC.1⟩
    constructor
    · rintro ⟨r, h1r, hrV, hfr2⟩
      exact ⟨r, h1r, hrV.1.1, h4b1_atlas_same_trans hAtlas (h4b1_atlas_same_symm hAtlas (hComp_f r hrV.1)) hfr2⟩
    · rintro ⟨r, h1r, _, hr2⟩
      obtain ⟨q0, h10, h0V⟩ := hq1
      obtain ⟨a, ha1, ha2⟩ := h0V.2
      have h0in : q0.2 ∈ (h4CompAffHom C' h_to h_from).Vsrc q0.1 :=
        ⟨h0V, a, (hf_to_inChart q0.1 q0.2 a h0V).1.mpr ⟨ha1, ha2⟩,
         by rw [(hf_to_inChart q0.1 q0.2 a h0V).2 ((hf_to_inChart q0.1 q0.2 a h0V).1.mpr ⟨ha1, ha2⟩)]; exact hψInvMap a ha2⟩
      exact ⟨q0, h10, h0in, h4b1_atlas_same_trans hAtlas (hComp_f q0 h0V)
        (h4b1_atlas_same_trans hAtlas (h4b1_atlas_same_symm hAtlas h10) (h4b1_atlas_same_trans hAtlas h1r hr2))⟩
  · intro i i2 j y y2 hy1 _ _ hSame hIn1 _
    have hex : ∃ a : Fin n, AtlasInChart O' (f_to (i, y)) a ∧ atlasCoord phi' (f_to (i, y)) a ∈ U' a :=
      hy1.2
    dsimp only [O', phi', f_to] at hex
    dsimp only [h4CompAffHom, idCalibratedAffineHom, h_to, h4b1PB_h_to, h_from, h4b1PB_h_from, C', h4b1PB_C'] at hIn1 ⊢
    simp only [hex, ↓reduceDIte] at hIn1 ⊢
    set a := hex.choose
    have ha := hex.choose_spec
    have haC := (hf_to_inChart i y a hy1.1).1.mp ha.1
    have hCa := (hf_to_inChart i y a hy1.1).2 ha.1
    have hψa : ψ a (atlasCoord (h4b1PB_phi' C p ψ ψInv) (h4b1PB_f_to C hn p V' ψInv (i, y)) a) = C.phi i (p a) y := by
      rw [hCa, hRightInv a _ haC.2]
    have hIn_aj : C.phi i (p a) y ∈ C.O (p a) j := by
      dsimp only [AtlasInChart, f_from, h4b1PB_f_from] at hIn1; rwa [← hψa]
    have hSame2 : C.phi i i2 y = y2 := hSame.2
    have hcoc_ij := hAtlas.2.2.2.2.2.2.1 i (p a) j y haC.1 hIn_aj
    have hSameSymm := h4b1_atlas_same_symm hAtlas hSame
    have htr_i2j := hAtlas.2.2.2.2.2.2.1 i2 i j y2 hSameSymm.1 (by rw [hSameSymm.2]; exact hcoc_ij.1)
    have hcoc_c1 := hLineC.2.2 i i2 j y hSame.1 (by rw [hSame2]; exact htr_i2j.1)
    have hcoc_c2 := hLineC.2.2 i (p a) j y haC.1 hIn_aj
    have hcoc_a1 := hTorsC.2.2 i i2 j y hSame.1 (by rw [hSame2]; exact htr_i2j.1)
    have hcoc_a2 := hTorsC.2.2 i (p a) j y haC.1 hIn_aj
    have hlam_ne := (hContact a _ (hψInvMap a haC.2)).1
    have hc0 := hc_ne (p a) j (C.phi i (p a) y) hIn_aj
    have hc2 := hc_ne i2 j y2 htr_i2j.1
    refine ⟨?_, ?_⟩
    · rw [hψa, hCa, ← hSame2, hcoc_c1, ← hcoc_c2]
      exact h4b1_c_germ_cc_unit hlam_ne
    · rw [hψa, hCa]
      have h1 : C.a i j y = C.a i2 j y2 + (C.c i2 j y2)⁻¹ * C.a i i2 y := by
        rw [← hSame2]; exact hcoc_a1
      have hEq := h1.symm.trans hcoc_a2
      exact h4b1_c_germ_cc_shift hlam_ne hc0 hc2 hEq

private lemma h4b1PB_germ_C'C'
    {Lam : ℂ} {ι : Type} {n : ℕ} {C : CalibratedAffineTuple ι} {p : Fin n → ι}
    {U' V' : Fin n → Set P9Pt} {ψ ψInv : Fin n → P9Pt → P9Pt} {lam : Fin n → P9Pt → ℂ}
    (hn : 0 < n)
    (hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam)
    {W_cov : Set MPt} (hCov : H4b1PBCovProps C p V' W_cov) :
    CalibratedAffineComparisonGermEq (h4b1PB_C' C hn p U' V' ψ ψInv lam) (h4b1PB_C' C hn p U' V' ψ ψInv lam)
      (h4CompAffHom C (h4b1PB_h_from C hn p U' V' ψ ψInv lam) (h4b1PB_h_to C hn p U' V' ψ ψInv lam)) (idCalibratedAffineHom (h4b1PB_C' C hn p U' V' ψ ψInv lam)) := by
  have hAtlas' := h4b1PB_atlas hPB
  have hc_ne := h4b1PB_c_ne hPB
  have hf_to_inChart := h4b1PB_f_to_inChart hn hPB
  have hNbhd_C' := h4b1PB_nbhd_C' hn hPB hCov
  rcases hCov with ⟨hOW_cov, h0W_cov, hSky_cov, hHol_cov, hCov_x⟩
  rcases hPB with ⟨hC, hOU', hOV', hVsub,
    hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  have hAtlas := hC.1.1
  have hLineC := hC.1.2.1.1
  have hTorsC := hC.2.2.2.1
  let O' := h4b1PB_O' C p U' V' ψ
  let phi' := h4b1PB_phi' C p ψ ψInv
  let c' := h4b1PB_c' C p ψ ψInv lam
  let a' := h4b1PB_a' C p ψ ψInv lam
  let C' := h4b1PB_C' C hn p U' V' ψ ψInv lam
  let Vsrc_to := h4b1PB_Vsrc_to C p V'
  let f_to := h4b1PB_f_to C hn p V' ψInv
  let f_from := h4b1PB_f_from p ψ
  let h_to := h4b1PB_h_to C hn p U' V' ψ ψInv lam
  let h_from := h4b1PB_h_from C hn p U' V' ψ ψInv lam
  refine ⟨Filter.EventuallyEq.rfl, U', hNbhd_C', ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨q0, hqq0, hq0U⟩ := hq
    have hV0 := hψMap q0.1 hq0U
    have hInC : AtlasInChart C.O (f_from q0) (p q0.1) := by
      dsimp [AtlasInChart, f_from, h4b1PB_f_from]; rw [(hAtlas.2.2.1 (p q0.1)).1]; exact hVsub q0.1 hV0
    have hInV : atlasCoord C.phi (f_from q0) (p q0.1) ∈ Vsrc_to (p q0.1) := by
      dsimp [atlasCoord, f_from, h4b1PB_f_from]
      rw [(hAtlas.2.2.1 (p q0.1)).2 _ (hVsub q0.1 hV0)]
      exact ⟨hVsub q0.1 hV0, q0.1, by rw [(hAtlas.2.2.1 (p q0.1)).1]; exact hVsub q0.1 hV0,
        by rw [(hAtlas.2.2.1 (p q0.1)).2 _ (hVsub q0.1 hV0)]; exact hV0⟩
    exact ⟨⟨q0, hqq0, hq0U, p q0.1, hInC, hInV⟩, ⟨q0, hqq0, hq0U⟩⟩
  · intro q1 q2 hq1
    have hComp_f : ∀ r : Fin n × P9Pt, r.2 ∈ U' r.1 →
        AtlasSame O' phi' ((h4CompAffHom C h_from h_to).f r) r := by
      intro r hrU
      have hV0 := hψMap r.1 hrU
      have hex : ∃ j : ι, AtlasInChart C.O (f_from r) j ∧ atlasCoord C.phi (f_from r) j ∈ Vsrc_to j :=
        ⟨p r.1, by dsimp [AtlasInChart, f_from, h4b1PB_f_from]; rw [(hAtlas.2.2.1 (p r.1)).1]; exact hVsub r.1 hV0,
         by dsimp [atlasCoord, f_from, h4b1PB_f_from]; rw [(hAtlas.2.2.1 (p r.1)).2 _ (hVsub r.1 hV0)]
            exact ⟨hVsub r.1 hV0, r.1, by rw [(hAtlas.2.2.1 (p r.1)).1]; exact hVsub r.1 hV0,
              by rw [(hAtlas.2.2.1 (p r.1)).2 _ (hVsub r.1 hV0)]; exact hV0⟩⟩
      dsimp only [f_from, Vsrc_to] at hex
      dsimp only [h4CompAffHom, h_from, h4b1PB_h_from, h_to, h4b1PB_h_to]
      simp only [hex, ↓reduceDIte]
      set j := hex.choose
      have hj : AtlasInChart C.O (p r.1, ψ r.1 r.2) j ∧
          C.phi (p r.1) j (ψ r.1 r.2) ∈ h4b1PB_Vsrc_to C p V' j := hex.choose_spec
      have hj_rev : C.phi (p r.1) j (ψ r.1 r.2) ∈ C.O j (p r.1) :=
        hAtlas.2.2.2.2.1 (p r.1) j hj.1
      have hEq_rev : C.phi j (p r.1) (C.phi (p r.1) j (ψ r.1 r.2)) = ψ r.1 r.2 :=
        hAtlas.2.2.2.2.2.1 (p r.1) j (ψ r.1 r.2) hj.1
      have hIn : AtlasInChart O' (f_to (j, C.phi (p r.1) j (ψ r.1 r.2))) r.1 :=
        (hf_to_inChart j _ r.1 hj.2).1.mpr ⟨hj_rev, by rw [hEq_rev]; exact hV0⟩
      have hCoord : atlasCoord phi' (f_to (j, C.phi (p r.1) j (ψ r.1 r.2))) r.1 = r.2 := by
        change atlasCoord (h4b1PB_phi' C p ψ ψInv)
          (h4b1PB_f_to C hn p V' ψInv (j, C.phi (p r.1) j (ψ r.1 r.2))) r.1 = r.2
        rw [(hf_to_inChart j _ r.1 hj.2).2 hIn, hEq_rev, hLeftInv r.1 r.2 hrU]
      exact ⟨hIn, hCoord⟩
    constructor
    · rintro ⟨r, h1r, hrV, hfr2⟩
      exact ⟨r, h1r, hrV.1, h4b1_atlas_same_trans hAtlas' (h4b1_atlas_same_symm hAtlas' (hComp_f r hrV.1)) hfr2⟩
    · rintro ⟨r, h1r, _, hr2⟩
      obtain ⟨q0, h10, h0U⟩ := hq1
      have hV0 := hψMap q0.1 h0U
      have h0in : q0.2 ∈ (h4CompAffHom C h_from h_to).Vsrc q0.1 :=
        ⟨h0U, p q0.1, by dsimp [AtlasInChart, f_from, h4b1PB_f_from]; rw [(hAtlas.2.2.1 (p q0.1)).1]; exact hVsub q0.1 hV0,
         by dsimp [atlasCoord, f_from, h4b1PB_f_from]; rw [(hAtlas.2.2.1 (p q0.1)).2 _ (hVsub q0.1 hV0)]
            exact ⟨hVsub q0.1 hV0, q0.1, by rw [(hAtlas.2.2.1 (p q0.1)).1]; exact hVsub q0.1 hV0,
              by rw [(hAtlas.2.2.1 (p q0.1)).2 _ (hVsub q0.1 hV0)]; exact hV0⟩⟩
      exact ⟨q0, h10, h0in, h4b1_atlas_same_trans hAtlas' (hComp_f q0 h0U)
        (h4b1_atlas_same_trans hAtlas' (h4b1_atlas_same_symm hAtlas' h10) (h4b1_atlas_same_trans hAtlas' h1r hr2))⟩
  · intro a a2 b w w2 hw1 hw2 _ hSame hIn1 hIn2
    have hex : ∃ j : ι, AtlasInChart C.O (f_from (a, w)) j ∧ atlasCoord C.phi (f_from (a, w)) j ∈ Vsrc_to j :=
      hw1.2
    dsimp only [f_from, Vsrc_to] at hex
    dsimp only [h4CompAffHom, idCalibratedAffineHom, h_from, h4b1PB_h_from, h_to, h4b1PB_h_to] at hIn1 ⊢
    simp only [hex, ↓reduceDIte] at hIn1 ⊢
    set j := hex.choose
    have hj := hex.choose_spec
    have hbC := (hf_to_inChart j (C.phi (p a) j (ψ a w)) b hj.2).1.mp hIn1
    have hcoc_ab := hAtlas.2.2.2.2.2.2.1 (p a) j (p b) (ψ a w) hj.1 hbC.1
    have hSame2 : h4b1PB_phi' C p ψ ψInv a a2 w = w2 := hSame.2
    have hψ2 : ψ a2 w2 = C.phi (p a) (p a2) (ψ a w) := by
      rw [← hSame2]; exact hRightInv a2 _ hSame.1.2.2
    have hcoc_phi_b : h4b1PB_phi' C p ψ ψInv a b w = h4b1PB_phi' C p ψ ψInv a2 b w2 := by
      have h1 := hAtlas'.2.2.2.2.2.2.1 a a2 b w hSame.1 (by rw [hSame2]; exact hIn2)
      rw [← h1.2, hSame2]
    have hIn_a2b : ψ a2 w2 ∈ C.O (p a2) (p b) := by
      have h1 : w2 ∈ O' a2 b := hIn2
      exact h1.2.1
    have hcoc_c1 := hLineC.2.2 (p a) j (p b) (ψ a w) hj.1 hbC.1
    have hcoc_c2 := hLineC.2.2 (p a) (p a2) (p b) (ψ a w) hSame.1.2.1 (by rwa [← hψ2])
    have hcoc_a1 := hTorsC.2.2 (p a) j (p b) (ψ a w) hj.1 hbC.1
    have hcoc_a2 := hTorsC.2.2 (p a) (p a2) (p b) (ψ a w) hSame.1.2.1 (by rwa [← hψ2])
    have hlam2_ne := (hContact a2 w2 hw2).1
    have hlam_b_ne := (hContact b (phi' a b w) (hψInvMap b (by rw [← hcoc_ab.2]; exact hbC.2))).1
    dsimp only [phi', h4b1PB_phi'] at hlam_b_ne
    have hc1 := hc_ne j (p b) (C.phi (p a) j (ψ a w)) hbC.1
    have hc2 := hc_ne (p a2) (p b) (ψ a2 w2) hIn_a2b
    refine ⟨?_, ?_⟩
    · dsimp only [C', h4b1PB_C', c', h4b1PB_c', atlasCoord, h4b1PB_f_from]
      rw [hSame2, hcoc_ab.2, ← hcoc_phi_b]
      dsimp only [h4b1PB_phi']
      have hEqC : C.c j (p b) (C.phi (p a) j (ψ a w)) * C.c (p a) j (ψ a w) =
          C.c (p a2) (p b) (C.phi (p a) (p a2) (ψ a w)) * C.c (p a) (p a2) (ψ a w) :=
        hcoc_c1.trans hcoc_c2.symm
      calc (lam b (ψInv b (C.phi (p a) (p b) (ψ a w))))⁻¹ * (C.c (p a2) (p b) (ψ a2 w2) * lam a2 w2) *
              ((lam a2 w2)⁻¹ * (C.c (p a) (p a2) (ψ a w) * lam a w))
          = (lam b (ψInv b (C.phi (p a) (p b) (ψ a w))))⁻¹ *
              (C.c (p a2) (p b) (ψ a2 w2) * C.c (p a) (p a2) (ψ a w)) * lam a w :=
              h4b1_c_germ_cc'_unit hlam2_ne
        _ = (lam b (ψInv b (C.phi (p a) (p b) (ψ a w))))⁻¹ *
              (C.c j (p b) (C.phi (p a) j (ψ a w)) * C.c (p a) j (ψ a w)) * lam a w := by
              rw [hψ2, ← hEqC]
        _ = (lam b (ψInv b (C.phi (p a) (p b) (ψ a w))))⁻¹ *
              C.c j (p b) (C.phi (p a) j (ψ a w)) * (C.c (p a) j (ψ a w) * lam a w) := by ring
    · dsimp only [C', h4b1PB_C', a', h4b1PB_a', c', h4b1PB_c', atlasCoord, h4b1PB_f_from]
      rw [hSame2, hcoc_ab.2, ← hcoc_phi_b]
      dsimp only [h4b1PB_phi']
      have hEqA : C.a j (p b) (C.phi (p a) j (ψ a w)) +
            (C.c j (p b) (C.phi (p a) j (ψ a w)))⁻¹ * C.a (p a) j (ψ a w) =
          C.a (p a2) (p b) (ψ a2 w2) + (C.c (p a2) (p b) (ψ a2 w2))⁻¹ * C.a (p a) (p a2) (ψ a w) := by
        rw [hψ2]; exact hcoc_a1.symm.trans hcoc_a2
      calc ((lam b (ψInv b (C.phi (p a) (p b) (ψ a w))))⁻¹ * (C.c (p a2) (p b) (ψ a2 w2) * lam a2 w2))⁻¹ *
              (lam a2 w2 * C.a (p a) (p a2) (ψ a w)) +
            lam b (ψInv b (C.phi (p a) (p b) (ψ a w))) * C.a (p a2) (p b) (ψ a2 w2)
          = lam b (ψInv b (C.phi (p a) (p b) (ψ a w))) *
              (C.a (p a2) (p b) (ψ a2 w2) + (C.c (p a2) (p b) (ψ a2 w2))⁻¹ * C.a (p a) (p a2) (ψ a w)) :=
              h4b1_c_germ_cc'_shift1 hlam2_ne hlam_b_ne hc2
        _ = lam b (ψInv b (C.phi (p a) (p b) (ψ a w))) *
              (C.a j (p b) (C.phi (p a) j (ψ a w)) + (C.c j (p b) (C.phi (p a) j (ψ a w)))⁻¹ * C.a (p a) j (ψ a w)) := by
              rw [← hEqA]
        _ = ((lam b (ψInv b (C.phi (p a) (p b) (ψ a w))))⁻¹ * C.c j (p b) (C.phi (p a) j (ψ a w)))⁻¹ *
              C.a (p a) j (ψ a w) +
            lam b (ψInv b (C.phi (p a) (p b) (ψ a w))) * C.a j (p b) (C.phi (p a) j (ψ a w)) :=
              h4b1_c_germ_cc'_shift2 hlam_b_ne hc1

/-- General finite Darboux chart pullback/refinement builder: given a calibrated affine object `C`
and finitely many local Darboux biholomorphisms `ψ a : U' a ↔ V' a ⊆ C.U (p a)` with nowhere-zero
conformal factors `lam a` covering `C.Q 0`, constructs an equivalent Darboux `CalibratedAffineTuple (Fin n)`
with mutually inverse `IsCalibratedAffineComparison`s over `id` whose `h4CompAffHom` composites are
germ-equivalent to `idCalibratedAffineHom`. Used by BOTH Part (3a) and Part (3b)! -/
private lemma h4b1_pullback_calibrated_affine
    (hOsgood : T_holo_osgood)
    (hKodSec : T_4_3_kodaira_line_section)
    {Lam : ℂ} {ι : Type} (C : CalibratedAffineTuple ι) (hC : IsCalibratedAffineObject Lam C)
    (n : ℕ) (hn : 0 < n) (p : Fin n → ι)
    (U' V' : Fin n → Set P9Pt)
    (ψ ψInv : Fin n → P9Pt → P9Pt) (lam : Fin n → P9Pt → ℂ)
    (hOU' : ∀ a, IsOpen (U' a)) (hOV' : ∀ a, IsOpen (V' a)) (hVsub : ∀ a, V' a ⊆ C.U (p a))
    (hψAn : ∀ a, AnalyticOnNhd ℂ (ψ a) (U' a))
    (hψInvAn : ∀ a, AnalyticOnNhd ℂ (ψInv a) (V' a))
    (hlamAn : ∀ a, AnalyticOnNhd ℂ (lam a) (U' a))
    (hψMap : ∀ a, Set.MapsTo (ψ a) (U' a) (V' a))
    (hψInvMap : ∀ a, Set.MapsTo (ψInv a) (V' a) (U' a))
    (hLeftInv : ∀ a, ∀ w ∈ U' a, ψInv a (ψ a w) = w)
    (hRightInv : ∀ a, ∀ y ∈ V' a, ψ a (ψInv a y) = y)
    (hContact : ∀ a, ∀ w ∈ U' a, lam a w ≠ 0 ∧
      ∀ v : P9Pt, C.alpha (p a) (ψ a w) (fderiv ℂ (ψ a) w v) = lam a w * p81ContactForm w v)
    (hCov0 : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ∃ a : Fin n, AtlasInChart C.O (C.Q 0 ab1 ab2 z) (p a) ∧
        atlasCoord C.phi (C.Q 0 ab1 ab2 z) (p a) ∈ V' a) :
    ∃ (C' : CalibratedAffineTuple (Fin n))
      (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
      (W_cov : Set MPt),
      C'.U = U' ∧
      C'.O = (fun a b => {w ∈ U' a | ψ a w ∈ C.O (p a) (p b) ∧ C.phi (p a) (p b) (ψ a w) ∈ V' b}) ∧
      C'.phi = (fun a b w => ψInv b (C.phi (p a) (p b) (ψ a w))) ∧
      C'.alpha = (fun _ w => p81ContactFormCLM w) ∧
      C'.c = (fun a b w => (lam b (ψInv b (C.phi (p a) (p b) (ψ a w))))⁻¹ * (C.c (p a) (p b) (ψ a w) * lam a w)) ∧
      C'.a = (fun a b w => lam b (ψInv b (C.phi (p a) (p b) (ψ a w))) * C.a (p a) (p b) (ψ a w)) ∧
      C'.e0 = C.e0 ∧ C'.beta0 = C.beta0 ∧
      IsOpen W_cov ∧ (0 : MPt) ∈ W_cov ∧
      (∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        (∃ a : Fin n, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a) ∧
        (∀ a : Fin n, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a ↔
          (AtlasInChart C.O (C.Q x ab1 ab2 z) (p a) ∧ atlasCoord C.phi (C.Q x ab1 ab2 z) (p a) ∈ V' a)) ∧
        (∀ a : Fin n, AtlasInChart C'.O (C'.Q x ab1 ab2 z) a →
          atlasCoord C'.phi (C'.Q x ab1 ab2 z) a = ψInv a (atlasCoord C.phi (C.Q x ab1 ab2 z) (p a)) ∧
          C'.tau x ab1 ab2 z a = lam a (atlasCoord C'.phi (C'.Q x ab1 ab2 z) a) * C.tau x ab1 ab2 z (p a))) ∧
      IsCalibratedAffineObject Lam C' ∧
      h4IsDarbouxCalibratedAffine C' ∧
      h_to.base = id ∧ h_from.base = id ∧
      IsCalibratedAffineComparison C C' h_to ∧
      IsCalibratedAffineComparison C' C h_from ∧
      CalibratedAffineComparisonGermEq C C
        (h4CompAffHom C' h_to h_from) (idCalibratedAffineHom C) ∧
      CalibratedAffineComparisonGermEq C' C'
        (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C') := by
  have hPB : H4b1PBProps Lam C p U' V' ψ ψInv lam :=
    ⟨hC, hOU', hOV', hVsub, hψAn, hψInvAn, hlamAn, hψMap, hψInvMap, hLeftInv, hRightInv, hContact, hCov0⟩
  obtain ⟨W_cov, hOW_cov, h0W_cov, hSky_cov, hHol_cov, hCov_x⟩ :=
    h4b1_sky_cover_tube hOsgood hC.1 p V' hOV' hCov0
  have hCov : H4b1PBCovProps C p V' W_cov := ⟨hOW_cov, h0W_cov, hSky_cov, hHol_cov, hCov_x⟩
  exact ⟨h4b1PB_C' C hn p U' V' ψ ψInv lam,
    h4b1PB_h_to C hn p U' V' ψ ψInv lam,
    h4b1PB_h_from C hn p U' V' ψ ψInv lam,
    W_cov, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hOW_cov, h0W_cov, h4b1PB_Q_char hn hPB hCov, h4b1PB_isObj hOsgood hKodSec hn hPB hCov,
    fun _ _ _ _ => rfl, rfl, rfl,
    h4b1PB_comp_to hn hPB hCov, h4b1PB_comp_from hn hPB hCov,
    h4b1PB_germ_CC hn hPB, h4b1PB_germ_C'C' hn hPB hCov⟩

/-! ### Section 3C: Part (3a) — Initial Finite Darboux Cover & Jointly Holomorphic `skyFrame` -/

/-- Explicit bijection `Fin 4 ≃ P1P1Chart`. -/
private def h4b1ChartEquiv : Fin 4 ≃ P1P1Chart where
  toFun := fun k => match k with
    | ⟨0, _⟩ => (false, false)
    | ⟨1, _⟩ => (true, false)
    | ⟨2, _⟩ => (false, true)
    | ⟨3, _⟩ => (true, true)
  invFun := fun σ => match σ with
    | (false, false) => ⟨0, by decide⟩
    | (true, false) => ⟨1, by decide⟩
    | (false, true) => ⟨2, by decide⟩
    | (true, true) => ⟨3, by decide⟩
  left_inv := fun k => by fin_cases k <;> rfl
  right_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl

private lemma h4b1_corner_poly_self (t1 t2 : Bool) (z : ℂ × ℂ) (d : Bool × Bool → ℂ) :
    (match t1, t2 with
     | false, false => ((if (false, false) = (t1, t2) then (1 : ℂ) else 0) / d (false, false)) +
         ((if (true, false) = (t1, t2) then 1 else 0) / d (true, false)) * z.1 +
         ((if (false, true) = (t1, t2) then 1 else 0) / d (false, true)) * z.2 +
         ((if (true, true) = (t1, t2) then 1 else 0) / d (true, true)) * (z.1 * z.2)
     | true, false => ((if (true, false) = (t1, t2) then (1 : ℂ) else 0) / d (true, false)) +
         ((if (false, false) = (t1, t2) then 1 else 0) / d (false, false)) * z.1 +
         ((if (true, true) = (t1, t2) then 1 else 0) / d (true, true)) * z.2 +
         ((if (false, true) = (t1, t2) then 1 else 0) / d (false, true)) * (z.1 * z.2)
     | false, true => ((if (false, true) = (t1, t2) then (1 : ℂ) else 0) / d (false, true)) +
         ((if (true, true) = (t1, t2) then 1 else 0) / d (true, true)) * z.1 +
         ((if (false, false) = (t1, t2) then 1 else 0) / d (false, false)) * z.2 +
         ((if (true, false) = (t1, t2) then 1 else 0) / d (true, false)) * (z.1 * z.2)
     | true, true => ((if (true, true) = (t1, t2) then (1 : ℂ) else 0) / d (true, true)) +
         ((if (false, true) = (t1, t2) then 1 else 0) / d (false, true)) * z.1 +
         ((if (true, false) = (t1, t2) then 1 else 0) / d (true, false)) * z.2 +
         ((if (false, false) = (t1, t2) then 1 else 0) / d (false, false)) * (z.1 * z.2)) =
    (d (t1, t2))⁻¹ := by
  cases t1 <;> cases t2 <;> simp [one_div]

private lemma h4b1_corner_poly_11 (t1 t2 : Bool) (d : Bool × Bool → ℂ) :
    ((if (false, false) = (t1, t2) then (1 : ℂ) else 0) / d (false, false)) +
    ((if (true, false) = (t1, t2) then 1 else 0) / d (true, false)) * 1 +
    ((if (false, true) = (t1, t2) then 1 else 0) / d (false, true)) * 1 +
    ((if (true, true) = (t1, t2) then 1 else 0) / d (true, true)) * (1 * 1) =
    (d (t1, t2))⁻¹ := by
  cases t1 <;> cases t2 <;> simp [one_div]

private lemma h4b1_part3a_build_skyFrame
    (hOsgood : T_holo_osgood)
    (hKodSec : T_4_3_kodaira_line_section)
    (hO11 : T_p1p1_section_O11)
    {Lam : ℂ} {n : ℕ} (C_Darb : CalibratedAffineTuple (Fin n))
    (hC_Darb : IsCalibratedAffineObject Lam C_Darb)
    (hAlpha_eq : C_Darb.alpha = fun _ w => p81ContactFormCLM w)
    (W_cov : Set MPt) (hOW_cov : IsOpen W_cov) (h0W_cov : (0 : MPt) ∈ W_cov)
    (hCovD : ∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ∃ a : Fin n, AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a)
    (modPatch : Fin n → P1P1Chart)
    (hPatchCov : ∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ∃ a : Fin n, modPatch a = (ab1, ab2) ∧ AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a) :
    ∃ (skyFrame : MPt → Fin n → ℂ × ℂ → ℂ) (W_sky : Set MPt),
      W_sky ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky ∧
      (∀ x ∈ W_sky, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∃ a : Fin n, modPatch a = (ab1, ab2) ∧ AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a) ∧
      (∀ a : Fin n,
        let σ := modPatch a
        let D_a : Set (MPt × (ℂ × ℂ)) :=
          {p | p.1 ∈ W_sky ∧ AtlasInChart C_Darb.O (C_Darb.Q p.1 σ.1 σ.2 p.2) a}
        IsOpen D_a ∧
        AnalyticOnNhd ℂ (fun p : MPt × (ℂ × ℂ) => skyFrame p.1 a p.2) D_a ∧
        ∀ p ∈ D_a, skyFrame p.1 a p.2 ≠ 0) ∧
      (∀ (x : MPt) (a b : Fin n) (q : ℂ × ℂ),
        x ∈ W_sky →
        let σ := modPatch a
        let τ := modPatch b
        (σ.1 ≠ τ.1 → q.1 ≠ 0) → (σ.2 ≠ τ.2 → q.2 ≠ 0) →
        AtlasInChart C_Darb.O (C_Darb.Q x σ.1 σ.2 q) a →
        AtlasInChart C_Darb.O (C_Darb.Q x σ.1 σ.2 q) b →
        C_Darb.c a b (atlasCoord C_Darb.phi (C_Darb.Q x σ.1 σ.2 q) a) * skyFrame x a q =
          h4P1RootTrans σ τ q * skyFrame x b (p1p1Coord σ τ q)) := by
  have hAtlasD := hC_Darb.1.1
  have hLineD := hC_Darb.1.2.1.1
  obtain ⟨W_holD, hW_holD_nhds, hQ_holD⟩ := hC_Darb.1.2.2.1
  have hKodD := hKodSec (Fin n) C_Darb.U C_Darb.O C_Darb.phi C_Darb.alpha C_Darb.c C_Darb.Q hC_Darb.1
  obtain ⟨W_d0, hW_d0_sub, hOW_d0, h0W_d0⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hOW_cov.mem_nhds h0W_cov)
      (Filter.inter_mem hW_holD_nhds (Filter.inter_mem hC_Darb.1.2.2.2 hKodD)))
  have hHolD : ∀ a b, IsAtlasHolOn C_Darb.O C_Darb.phi (W_d0 ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => C_Darb.Q y.1 a b y.2) := fun a b y hy =>
    hQ_holD a b y ⟨(hW_d0_sub hy.1).2.1, hy.2⟩
  -- Pick 4 corner charts a_σ covering Q 0 σ.1 σ.2 (0, 0) and a_11 covering Q 0 false false (1, 1)
  have hCor0 : ∀ σ : P1P1Chart, ∃ a : Fin n, AtlasInChart C_Darb.O (C_Darb.Q 0 σ.1 σ.2 (0, 0)) a :=
    fun σ => hCovD 0 h0W_cov σ.1 σ.2 (0, 0)
  choose a_cor ha_cor0 using hCor0
  obtain ⟨a_11, ha_11_0⟩ := hCovD 0 h0W_cov false false (1, 1)
  -- Open neighborhood W_d1 ⊆ W_d0 of 0 where all 4 corners stay in a_cor σ and (1,1) stays in a_11
  have hOpenCor : ∀ σ : P1P1Chart,
      IsOpen {x : MPt | x ∈ W_d0 ∧ AtlasInChart C_Darb.O (C_Darb.Q x σ.1 σ.2 (0, 0)) (a_cor σ)} := fun σ => by
    obtain ⟨hOD, _⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlasD hOW_d0 hHolD σ.1 σ.2 (a_cor σ)
    exact hOD.preimage (continuous_id.prodMk continuous_const)
  have hOpen11 : IsOpen {x : MPt | x ∈ W_d0 ∧ AtlasInChart C_Darb.O (C_Darb.Q x false false (1, 1)) a_11} := by
    obtain ⟨hOD, _⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlasD hOW_d0 hHolD false false a_11
    exact hOD.preimage (continuous_id.prodMk continuous_const)
  let W_d1 : Set MPt :=
    {x | x ∈ W_d0 ∧ AtlasInChart C_Darb.O (C_Darb.Q x false false (1, 1)) a_11} ∩
    ⋂ σ : P1P1Chart, {x | x ∈ W_d0 ∧ AtlasInChart C_Darb.O (C_Darb.Q x σ.1 σ.2 (0, 0)) (a_cor σ)}
  have hOW_d1 : IsOpen W_d1 := hOpen11.inter (isOpen_iInter_of_finite hOpenCor)
  have h0W_d1 : (0 : MPt) ∈ W_d1 := ⟨⟨h0W_d0, ha_11_0⟩, Set.mem_iInter.mpr fun σ => ⟨h0W_d0, ha_cor0 σ⟩⟩
  -- Joint analyticity of skyKod on C_Darb for any fixed v : MPt
  have hSkyKod_an : ∀ (ab1 ab2 : Bool) (a : Fin n) (v : MPt),
      AnalyticOnNhd ℂ (fun p : MPt × (ℂ × ℂ) =>
          skyKod C_Darb.phi C_Darb.alpha C_Darb.Q p.1 v ab1 ab2 p.2 a)
        {p : MPt × (ℂ × ℂ) | p.1 ∈ W_d0 ∧ AtlasInChart C_Darb.O (C_Darb.Q p.1 ab1 ab2 p.2) a} := by
    intro ab1 ab2 a v
    obtain ⟨hOD, hAn⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlasD hOW_d0 hHolD ab1 ab2 a
    intro p hp
    have hfd_eq : ∀ q ∈ {q : MPt × (ℂ × ℂ) | q.1 ∈ W_d0 ∧ AtlasInChart C_Darb.O (C_Darb.Q q.1 ab1 ab2 q.2) a},
        skyKod C_Darb.phi C_Darb.alpha C_Darb.Q q.1 v ab1 ab2 q.2 a =
          p81ContactFormCLM (atlasCoord C_Darb.phi (C_Darb.Q q.1 ab1 ab2 q.2) a)
            (fderiv ℂ (fun r : MPt × (ℂ × ℂ) => atlasCoord C_Darb.phi (C_Darb.Q r.1 ab1 ab2 r.2) a) q (v, 0)) := by
      intro q hq
      have hLine : HasFDerivAt (fun x' : MPt => (x', q.2))
          ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] (ℂ × ℂ))) q.1 :=
        (hasFDerivAt_id (𝕜 := ℂ) q.1).prodMk (hasFDerivAt_const q.2 q.1)
      have hcomp := (hAn q hq).differentiableAt.hasFDerivAt.comp q.1 hLine
      unfold skyKod
      have hfd : fderiv ℂ (fun x' => atlasCoord C_Darb.phi (C_Darb.Q x' ab1 ab2 q.2) a) q.1 =
          (fderiv ℂ (fun r : MPt × (ℂ × ℂ) => atlasCoord C_Darb.phi (C_Darb.Q r.1 ab1 ab2 r.2) a) q).comp
            ((ContinuousLinearMap.id ℂ MPt).prod 0) := hcomp.fderiv
      rw [hfd, hAlpha_eq]
      rfl
    have hAnRHS : AnalyticAt ℂ (fun q : MPt × (ℂ × ℂ) =>
        p81ContactFormCLM (atlasCoord C_Darb.phi (C_Darb.Q q.1 ab1 ab2 q.2) a)
          (fderiv ℂ (fun r : MPt × (ℂ × ℂ) => atlasCoord C_Darb.phi (C_Darb.Q r.1 ab1 ab2 r.2) a) q (v, 0))) p := by
      have h1 (m : Fin 5) : AnalyticAt ℂ (fun q : MPt × (ℂ × ℂ) =>
          atlasCoord C_Darb.phi (C_Darb.Q q.1 ab1 ab2 q.2) a m) p :=
        h4b1_an_comp (hAn p hp) ((p9Proj m).analyticAt _)
      have h2 (m : Fin 5) : AnalyticAt ℂ (fun q : MPt × (ℂ × ℂ) =>
          fderiv ℂ (fun r : MPt × (ℂ × ℂ) => atlasCoord C_Darb.phi (C_Darb.Q r.1 ab1 ab2 r.2) a) q (v, 0) m) p :=
        h4b1_an_comp (h4b1_an_clm_eval (hAn.fderiv p hp) (v, (0 : ℂ × ℂ))) ((p9Proj m).analyticAt _)
      have heq : (fun q : MPt × (ℂ × ℂ) =>
          p81ContactFormCLM (atlasCoord C_Darb.phi (C_Darb.Q q.1 ab1 ab2 q.2) a)
            (fderiv ℂ (fun r : MPt × (ℂ × ℂ) => atlasCoord C_Darb.phi (C_Darb.Q r.1 ab1 ab2 r.2) a) q (v, 0))) =
          fun q =>
            fderiv ℂ (fun r : MPt × (ℂ × ℂ) => atlasCoord C_Darb.phi (C_Darb.Q r.1 ab1 ab2 r.2) a) q (v, 0) 0 +
            atlasCoord C_Darb.phi (C_Darb.Q q.1 ab1 ab2 q.2) a 2 *
              fderiv ℂ (fun r : MPt × (ℂ × ℂ) => atlasCoord C_Darb.phi (C_Darb.Q r.1 ab1 ab2 r.2) a) q (v, 0) 1 +
            atlasCoord C_Darb.phi (C_Darb.Q q.1 ab1 ab2 q.2) a 3 *
              fderiv ℂ (fun r : MPt × (ℂ × ℂ) => atlasCoord C_Darb.phi (C_Darb.Q r.1 ab1 ab2 r.2) a) q (v, 0) 4 := by
        funext q; simp [p81ContactFormCLM_apply, p81ContactForm]
      rw [heq]
      exact ((h2 0).add ((h1 2).mul (h2 1))).add ((h1 3).mul (h2 4))
    refine hAnRHS.congr ?_
    filter_upwards [hOD.mem_nhds hp] with q hq
    exact (hfd_eq q hq).symm
  -- O(1, 1) bilinear factorization lemma for skyKod on C_Darb at any x ∈ W_d1
  have hFactorO11 : ∀ x ∈ W_d1, ∀ (s0 : Bool → Bool → ℂ × ℂ → Fin n → ℂ),
      IsSkyLineSection C_Darb.O C_Darb.phi C_Darb.c (C_Darb.Q x) (-1) (-1) s0 →
      SkyNowhereZero C_Darb.O (C_Darb.Q x) s0 →
      ∀ v : MPt,
        let α := skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v false false (0, 0) (a_cor (false, false)) /
          s0 false false (0, 0) (a_cor (false, false))
        let β := skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v true false (0, 0) (a_cor (true, false)) /
          s0 true false (0, 0) (a_cor (true, false))
        let γ := skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v false true (0, 0) (a_cor (false, true)) /
          s0 false true (0, 0) (a_cor (false, true))
        let δ := skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v true true (0, 0) (a_cor (true, true)) /
          s0 true true (0, 0) (a_cor (true, true))
        ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : Fin n), AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a →
          skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v ab1 ab2 z a =
            (match ab1, ab2 with
             | false, false => α + β * z.1 + γ * z.2 + δ * (z.1 * z.2)
             | true,  false => β + α * z.1 + δ * z.2 + γ * (z.1 * z.2)
             | false, true  => γ + δ * z.1 + α * z.2 + β * (z.1 * z.2)
             | true,  true  => δ + γ * z.1 + β * z.2 + α * (z.1 * z.2)) * s0 ab1 ab2 z a := by
    intro x hx s0 hs0 hs0NZ v
    have hxd0 : x ∈ W_d0 := hx.1.1
    have hxcov : x ∈ W_cov := (hW_d0_sub hxd0).1
    have hSkyX := (hW_d0_sub hxd0).2.2.1
    have hKodX := (hW_d0_sub hxd0).2.2.2 v
    dsimp only [IsSkyLineSection] at hKodX
    have hcD_ne : ∀ a b, ∀ w ∈ C_Darb.O a b, C_Darb.c a b w ≠ 0 := fun a b w hw => by
      have h1 := hLineD.2.2 a b a w hw (hAtlasD.2.2.2.2.1 a b hw)
      rw [hLineD.2.1 a w ((hAtlasD.2.1 a b).2 hw)] at h1
      exact right_ne_zero_of_mul_eq_one h1
    let fv : Bool → Bool → ℂ × ℂ → ℂ := fun ab1 ab2 z =>
      let a := (hCovD x hxcov ab1 ab2 z).choose
      skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v ab1 ab2 z a / s0 ab1 ab2 z a
    have hfv_eq : ∀ ab1 ab2 z a, AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a →
        fv ab1 ab2 z = skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v ab1 ab2 z a / s0 ab1 ab2 z a := by
      intro ab1 ab2 z a ha
      set a0 := (hCovD x hxcov ab1 ab2 z).choose
      have ha0 := (hCovD x hxcov ab1 ab2 z).choose_spec
      have htr := h4b1_atlas_inChart_trans hAtlasD ha0 ha
      have hcn := hcD_ne a0 a _ htr.1
      have hs0a := hs0NZ ab1 ab2 z a ha
      have hs0a0 := hs0NZ ab1 ab2 z a0 ha0
      dsimp only [fv]
      rw [hKodX.2.1 ab1 ab2 z a0 a ha0 ha, hs0.2.1 ab1 ab2 z a0 a ha0 ha, mul_div_mul_left _ _ hcn]
    have hfv_diff : ∀ ab1 ab2 : Bool, Differentiable ℂ (fv ab1 ab2) := by
      intro ab1 ab2 z
      obtain ⟨a, ha⟩ := hCovD x hxcov ab1 ab2 z
      obtain ⟨hOD, _⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlasD hOW_d0 hHolD ab1 ab2 a
      have hOpenZ : IsOpen {z' : ℂ × ℂ | AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z') a} := by
        have heq : {z' : ℂ × ℂ | AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z') a} =
            (fun z' => (x, z')) ⁻¹' {q | q.1 ∈ W_d0 ∧ AtlasInChart C_Darb.O (C_Darb.Q q.1 ab1 ab2 q.2) a} := by
          ext z'; simp [hxd0]
        rw [heq]; exact hOD.preimage (continuous_const.prodMk continuous_id)
      have hEqEv : fv ab1 ab2 =ᶠ[𝓝 z] fun z' =>
          skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v ab1 ab2 z' a / s0 ab1 ab2 z' a := by
        filter_upwards [hOpenZ.mem_nhds ha] with z' hz'
        exact hfv_eq ab1 ab2 z' a hz'
      have h1 : DifferentiableAt ℂ (fun z' : ℂ × ℂ => skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v ab1 ab2 z' a) z :=
        (hKodX.1 ab1 ab2 a).differentiableAt (hOpenZ.mem_nhds ha)
      have h2 : DifferentiableAt ℂ (fun z' : ℂ × ℂ => s0 ab1 ab2 z' a) z :=
        (hs0.1 ab1 ab2 a).differentiableAt (hOpenZ.mem_nhds ha)
      have h2inv : DifferentiableAt ℂ (fun z' : ℂ × ℂ => (s0 ab1 ab2 z' a)⁻¹) z :=
        h2.inv (hs0NZ ab1 ab2 z a ha)
      have hEqEv' : fv ab1 ab2 =ᶠ[𝓝 z] fun z' =>
          skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v ab1 ab2 z' a * (s0 ab1 ab2 z' a)⁻¹ :=
        hEqEv.mono fun z' hz' => by rw [hz']; dsimp only; exact div_eq_mul_inv _ _
      exact (h1.mul h2inv).congr_of_eventuallyEq hEqEv'
    have hfv_tr1 : ∀ (b : Bool) (z : ℂ × ℂ), z.1 ≠ 0 → fv false b z = z.1 * fv true b (z.1⁻¹, z.2) := by
      intro b z hz1
      obtain ⟨a, ha⟩ := hCovD x hxcov false b z
      have hSame := hSkyX.1 false b z true b (z.1⁻¹, z.2)
        ⟨Or.inr ⟨by decide, hz1, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      have ha' : AtlasInChart C_Darb.O (C_Darb.Q x true b (z.1⁻¹, z.2)) a :=
        (h4b1_atlas_same_inChart hAtlasD (h4b1_atlas_same_symm hAtlasD hSame) ha).1
      rw [hfv_eq false b z a ha, hfv_eq true b (z.1⁻¹, z.2) a ha',
        hKodX.2.2.1 b z a hz1 ha ha', hs0.2.2.1 b z a hz1 ha ha']
      simp only [zpow_zero, one_mul, zpow_neg_one]
      have hsnz := hs0NZ true b (z.1⁻¹, z.2) a ha'
      exact h4b1_c_div_inv_mul hz1 hsnz
    have hfv_tr2 : ∀ (a1 : Bool) (z : ℂ × ℂ), z.2 ≠ 0 → fv a1 false z = z.2 * fv a1 true (z.1, z.2⁻¹) := by
      intro a1 z hz2
      obtain ⟨a, ha⟩ := hCovD x hxcov a1 false z
      have hSame := hSkyX.1 a1 false z a1 true (z.1, z.2⁻¹)
        ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hz2, rfl⟩⟩
      have ha' : AtlasInChart C_Darb.O (C_Darb.Q x a1 true (z.1, z.2⁻¹)) a :=
        (h4b1_atlas_same_inChart hAtlasD (h4b1_atlas_same_symm hAtlasD hSame) ha).1
      rw [hfv_eq a1 false z a ha, hfv_eq a1 true (z.1, z.2⁻¹) a ha',
        hKodX.2.2.2 a1 z a hz2 ha ha', hs0.2.2.2 a1 z a hz2 ha ha']
      simp only [zpow_zero, one_mul, zpow_neg_one]
      have hsnz := hs0NZ a1 true (z.1, z.2⁻¹) a ha'
      exact h4b1_c_div_inv_mul hz2 hsnz
    obtain ⟨α0, β0, γ0, δ0, hPoly⟩ := hO11 fv hfv_diff hfv_tr1 hfv_tr2
    have hCor := Set.mem_iInter.mp hx.2
    have hα_eq : α0 = skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v false false (0, 0) (a_cor (false, false)) /
        s0 false false (0, 0) (a_cor (false, false)) := by
      have h0 := (hPoly (0, 0)).1
      rw [hfv_eq false false (0, 0) (a_cor (false, false)) (hCor (false, false)).2] at h0
      simpa using h0.symm
    have hβ_eq : β0 = skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v true false (0, 0) (a_cor (true, false)) /
        s0 true false (0, 0) (a_cor (true, false)) := by
      have h0 := (hPoly (0, 0)).2.1
      rw [hfv_eq true false (0, 0) (a_cor (true, false)) (hCor (true, false)).2] at h0
      simpa using h0.symm
    have hγ_eq : γ0 = skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v false true (0, 0) (a_cor (false, true)) /
        s0 false true (0, 0) (a_cor (false, true)) := by
      have h0 := (hPoly (0, 0)).2.2.1
      rw [hfv_eq false true (0, 0) (a_cor (false, true)) (hCor (false, true)).2] at h0
      simpa using h0.symm
    have hδ_eq : δ0 = skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x v true true (0, 0) (a_cor (true, true)) /
        s0 true true (0, 0) (a_cor (true, true)) := by
      have h0 := (hPoly (0, 0)).2.2.2
      rw [hfv_eq true true (0, 0) (a_cor (true, true)) (hCor (true, true)).2] at h0
      simpa using h0.symm
    dsimp only
    intro ab1 ab2 z a ha
    have hdiv := hfv_eq ab1 ab2 z a ha
    have hsnz := hs0NZ ab1 ab2 z a ha
    rw [← div_eq_iff hsnz, ← hdiv]
    cases ab1 <;> cases ab2
    · rw [← hα_eq, ← hβ_eq, ← hγ_eq, ← hδ_eq]; exact (hPoly z).1
    · rw [← hα_eq, ← hβ_eq, ← hγ_eq, ← hδ_eq]; exact (hPoly z).2.2.1
    · rw [← hα_eq, ← hβ_eq, ← hγ_eq, ← hδ_eq]; exact (hPoly z).2.1
    · rw [← hα_eq, ← hβ_eq, ← hγ_eq, ← hδ_eq]; exact (hPoly z).2.2.2
  -- 4-corner Kodaira evaluation matrix M(x)
  let chartToIdx : P1P1Chart → FixedTangent.Index := fun σ =>
    (if σ.1 then 1 else 0, if σ.2 then 1 else 0)
  let basisMPt : P1P1Chart → MPt := fun τ => Pi.single (chartToIdx τ) (1 : ℂ)
  let Mmat : MPt → Matrix P1P1Chart P1P1Chart ℂ := fun x σ τ =>
    skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x (basisMPt τ) σ.1 σ.2 (0, 0) (a_cor σ)
  have hMmat_an : ∀ σ τ : P1P1Chart, AnalyticOnNhd ℂ (fun x => Mmat x σ τ) W_d1 := by
    intro σ τ x hx
    have hPair : AnalyticAt ℂ (fun y : MPt => (y, ((0, 0) : ℂ × ℂ))) x :=
      analyticAt_id.prod analyticAt_const
    exact h4b1_an_comp hPair (hSkyKod_an σ.1 σ.2 (a_cor σ) (basisMPt τ) (x, (0, 0))
      (Set.mem_iInter.mp hx.2 σ))
  -- Mmat 0 is invertible!
  have hMdet0 : (Mmat 0).det ≠ 0 := by
    intro hdet
    obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let v : MPt := ∑ τ : P1P1Chart, c τ • basisMPt τ
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hc_ne
      ext τ
      have h := congrFun hv0 (chartToIdx τ)
      have hsum : (∑ μ : P1P1Chart, c μ • basisMPt μ) (chartToIdx τ) = c τ := by
        rw [Finset.sum_apply]
        rw [Finset.sum_eq_single τ]
        · simp [basisMPt]
        · intro μ _ hμ
          have hne : chartToIdx τ ≠ chartToIdx μ := by
            have hbit : ∀ b1 b2 : Bool, (if b1 then (1 : Fin 2) else 0) = (if b2 then 1 else 0) → b1 = b2 := by
              decide
            intro heq
            exact hμ (Prod.ext (hbit _ _ (congrArg Prod.fst heq)) (hbit _ _ (congrArg Prod.snd heq))).symm
          simp [basisMPt, hne]
        · intro hmem; exact (hmem (Finset.mem_univ τ)).elim
      dsimp only [v] at h
      rw [hsum] at h
      exact h
    have hv_cor : ∀ σ : P1P1Chart,
        skyKod C_Darb.phi C_Darb.alpha C_Darb.Q 0 v σ.1 σ.2 (0, 0) (a_cor σ) = 0 := by
      intro σ
      have hlin : skyKod C_Darb.phi C_Darb.alpha C_Darb.Q 0 v σ.1 σ.2 (0, 0) (a_cor σ) =
          ∑ τ : P1P1Chart, c τ * Mmat 0 σ τ := by
        dsimp only [v, Mmat]
        unfold skyKod
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun τ _ => by rw [map_smul, map_smul, smul_eq_mul]
      rw [hlin]
      have hrow := congrFun hMc σ
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hrow
    have hSkyD0 := (hW_d0_sub h0W_d0).2.2.1
    obtain ⟨s0, hs0, hs0NZ⟩ := hSkyD0.2.2.2.1
    have hfac := hFactorO11 0 h0W_d1 s0 hs0 hs0NZ v
    have hv_all : ∀ ab1 ab2 z a, AtlasInChart C_Darb.O (C_Darb.Q 0 ab1 ab2 z) a →
        skyKod C_Darb.phi C_Darb.alpha C_Darb.Q 0 v ab1 ab2 z a = 0 := by
      intro ab1 ab2 z a ha
      rw [hfac ab1 ab2 z a ha, hv_cor (false, false), hv_cor (true, false),
        hv_cor (false, true), hv_cor (true, true)]
      cases ab1 <;> cases ab2 <;> simp
    exact hv_ne (hSkyD0.2.2.2.2.1 v hv_all)
  -- Shrink W_d1 to open W_sky around 0 where (Mmat x).det ≠ 0
  have hMdet_an : AnalyticOnNhd ℂ (fun x => (Mmat x).det) W_d1 := fun x hx =>
    h4b1_analyticAt_det Mmat x fun σ τ => hMmat_an σ τ x hx
  let W_sky : Set MPt := {x ∈ W_d1 | (Mmat x).det ≠ 0}
  have hOW_sky : IsOpen W_sky := hMdet_an.continuousOn.isOpen_inter_preimage hOW_d1 isOpen_ne
  have h0W_sky : (0 : MPt) ∈ W_sky := ⟨h0W_d1, hMdet0⟩
  -- Holomorphic corner-dual vectors v_τ(x) = ∑ μ, (M(x)⁻¹)_{μ, τ} • basisMPt μ
  let v_cor : P1P1Chart → MPt → MPt := fun τ x =>
    ∑ μ : P1P1Chart, ((Mmat x).det⁻¹ * (Mmat x).adjugate μ τ) • basisMPt μ
  have hv_cor_val : ∀ x ∈ W_sky, ∀ σ τ : P1P1Chart,
      skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x (v_cor τ x) σ.1 σ.2 (0, 0) (a_cor σ) =
        if σ = τ then 1 else 0 := by
    intro x hx σ τ
    have hlin : skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x (v_cor τ x) σ.1 σ.2 (0, 0) (a_cor σ) =
        ∑ μ : P1P1Chart, Mmat x σ μ * ((Mmat x).det⁻¹ * (Mmat x).adjugate μ τ) := by
      dsimp only [v_cor, Mmat]
      unfold skyKod
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun μ _ => by rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    rw [hlin]
    have hmul : Mmat x * ((Mmat x).det⁻¹ • (Mmat x).adjugate) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hx.2, one_smul]
    have hst := congrFun (congrFun hmul σ) τ
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] using hst
  -- Evaluating K_{v_τ(x)} at (false, false, (1, 1), a_11) gives nonzero holomorphic normalization
  let k11 : P1P1Chart → MPt → ℂ := fun τ x =>
    skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x (v_cor τ x) false false (1, 1) a_11
  have hk11_an : ∀ τ : P1P1Chart, AnalyticOnNhd ℂ (k11 τ) W_sky := by
    intro τ x hx
    have hEq : k11 τ = fun y => ∑ μ : P1P1Chart,
        ((Mmat y).det⁻¹ * (Mmat y).adjugate μ τ) *
          skyKod C_Darb.phi C_Darb.alpha C_Darb.Q y (basisMPt μ) false false (1, 1) a_11 := by
      funext y; dsimp only [k11, v_cor]; unfold skyKod; rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun μ _ => by rw [map_smul, map_smul, smul_eq_mul]
    rw [hEq]
    refine h4b1_analyticAt_sum Finset.univ _ x fun μ _ => ?_
    have hMatAt : ∀ r c, AnalyticAt ℂ (fun y => Mmat y r c) x := fun r c => hMmat_an r c x hx.1
    have hPair : AnalyticAt ℂ (fun y : MPt => (y, ((1, 1) : ℂ × ℂ))) x :=
      analyticAt_id.prod analyticAt_const
    exact (((h4b1_analyticAt_det Mmat x hMatAt).inv hx.2).mul
      (h4b1_analyticAt_adjugate Mmat x hMatAt μ τ)).mul
      (h4b1_an_comp hPair (hSkyKod_an false false a_11 (basisMPt μ) (x, (1, 1)) hx.1.1))
  -- Global rescaled section s(x, ab1, ab2, z, a) and exact proportionality to s0
  let r_cor : P1P1Chart → MPt → ℂ := fun τ x => k11 (false, false) x / k11 τ x
  let s_glob : MPt → Bool → Bool → ℂ × ℂ → Fin n → ℂ := fun x ab1 ab2 z a =>
    r_cor (ab1, ab2) x * skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x (v_cor (ab1, ab2) x) ab1 ab2 z a
  have hs_prop : ∀ x ∈ W_sky, ∃ (s0 : Bool → Bool → ℂ × ℂ → Fin n → ℂ) (c00 : ℂ),
      IsSkyLineSection C_Darb.O C_Darb.phi C_Darb.c (C_Darb.Q x) (-1) (-1) s0 ∧
      SkyNowhereZero C_Darb.O (C_Darb.Q x) s0 ∧ c00 ≠ 0 ∧
      (∀ τ : P1P1Chart, k11 τ x ≠ 0) ∧
      ∀ ab1 ab2 z a, AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a →
        s_glob x ab1 ab2 z a = c00 * s0 ab1 ab2 z a := by
    intro x hx
    have hSkyX := (hW_d0_sub hx.1.1.1).2.2.1
    obtain ⟨s0, hs0, hs0NZ⟩ := hSkyX.2.2.2.1
    have hCorX := Set.mem_iInter.mp hx.1.2
    let c_τ : P1P1Chart → ℂ := fun τ => (s0 τ.1 τ.2 (0, 0) (a_cor τ))⁻¹
    have hc_τ_ne : ∀ τ, c_τ τ ≠ 0 := fun τ =>
      inv_ne_zero (hs0NZ τ.1 τ.2 (0, 0) (a_cor τ) (hCorX τ).2)
    have hv_self : ∀ (τ : P1P1Chart) (z : ℂ × ℂ) (a : Fin n),
        AtlasInChart C_Darb.O (C_Darb.Q x τ.1 τ.2 z) a →
        skyKod C_Darb.phi C_Darb.alpha C_Darb.Q x (v_cor τ x) τ.1 τ.2 z a = c_τ τ * s0 τ.1 τ.2 z a := by
      intro τ z a ha
      have hfac := hFactorO11 x hx.1 s0 hs0 hs0NZ (v_cor τ x) τ.1 τ.2 z a ha
      rw [hv_cor_val x hx (false, false) τ, hv_cor_val x hx (true, false) τ,
        hv_cor_val x hx (false, true) τ, hv_cor_val x hx (true, true) τ] at hfac
      rcases τ with ⟨t1, t2⟩
      dsimp only at hfac
      rw [h4b1_corner_poly_self t1 t2 z (fun σ => s0 σ.1 σ.2 (0, 0) (a_cor σ))] at hfac
      exact hfac
    have hk11_val : ∀ τ : P1P1Chart, k11 τ x = c_τ τ * s0 false false (1, 1) a_11 := by
      intro τ
      have hfac := hFactorO11 x hx.1 s0 hs0 hs0NZ (v_cor τ x) false false (1, 1) a_11 hx.1.1.2
      rw [hv_cor_val x hx (false, false) τ, hv_cor_val x hx (true, false) τ,
        hv_cor_val x hx (false, true) τ, hv_cor_val x hx (true, true) τ] at hfac
      rcases τ with ⟨t1, t2⟩
      dsimp only at hfac
      rw [h4b1_corner_poly_11 t1 t2 (fun σ => s0 σ.1 σ.2 (0, 0) (a_cor σ))] at hfac
      exact hfac
    have hs11_ne : s0 false false (1, 1) a_11 ≠ 0 := hs0NZ false false (1, 1) a_11 hx.1.1.2
    have hk11_ne : ∀ τ, k11 τ x ≠ 0 := fun τ => by
      rw [hk11_val τ]; exact mul_ne_zero (hc_τ_ne τ) hs11_ne
    refine ⟨s0, c_τ (false, false), hs0, hs0NZ, hc_τ_ne (false, false), hk11_ne, fun ab1 ab2 z a ha => ?_⟩
    dsimp only [s_glob, r_cor]
    rw [hv_self (ab1, ab2) z a ha, hk11_val (false, false), hk11_val (ab1, ab2)]
    exact h4b1_c_ratio_cancel (hc_τ_ne (ab1, ab2)) hs11_ne
  -- Define skyFrame x a q := h4P1Phase σ.1 * h4P1Phase σ.2 * s_glob x σ.1 σ.2 q a
  let skyFrame : MPt → Fin n → ℂ × ℂ → ℂ := fun x a q =>
    h4P1Phase (modPatch a).1 * h4P1Phase (modPatch a).2 *
      s_glob x (modPatch a).1 (modPatch a).2 q a
  have hPhase_ne : ∀ b : Bool, h4P1Phase b ≠ 0 := fun b => by
    cases b <;> simp [h4P1Phase, Complex.I_ne_zero]
  refine ⟨skyFrame, W_sky,
    hOW_sky.mem_nhds h0W_sky, hOW_sky,
    fun x hx ab1 ab2 z => hPatchCov x (hW_d0_sub hx.1.1.1).1 ab1 ab2 z,
    ?_, ?_⟩
  · -- Openness, joint analyticity, and nowhere-vanishing of skyFrame on D_a
    intro a
    dsimp only
    let σ := modPatch a
    let D_a : Set (MPt × (ℂ × ℂ)) :=
      {p | p.1 ∈ W_sky ∧ AtlasInChart C_Darb.O (C_Darb.Q p.1 σ.1 σ.2 p.2) a}
    obtain ⟨hOD0, _⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlasD hOW_d0 hHolD σ.1 σ.2 a
    have hOD_a : IsOpen D_a := by
      have heq : D_a = {p | p.1 ∈ W_d0 ∧ AtlasInChart C_Darb.O (C_Darb.Q p.1 σ.1 σ.2 p.2) a} ∩
          (fun p : MPt × (ℂ × ℂ) => p.1) ⁻¹' W_sky := by
        ext p; constructor
        · intro hp; exact ⟨⟨hp.1.1.1.1, hp.2⟩, hp.1⟩
        · rintro ⟨⟨_, hp2⟩, hp1⟩; exact ⟨hp1, hp2⟩
      rw [heq]; exact hOD0.inter (hOW_sky.preimage continuous_fst)
    refine ⟨hOD_a, ?_, ?_⟩
    · intro p hp
      obtain ⟨_, _, _, _, _, hk11_ne, _⟩ := hs_prop p.1 hp.1
      have hr_an : AnalyticAt ℂ (fun q : MPt × (ℂ × ℂ) => r_cor σ q.1) p :=
        h4b1_an_comp analyticAt_fst
          ((hk11_an (false, false) p.1 hp.1).div (hk11_an σ p.1 hp.1) (hk11_ne σ))
      have hKodV_eq : (fun q : MPt × (ℂ × ℂ) =>
          skyKod C_Darb.phi C_Darb.alpha C_Darb.Q q.1 (v_cor σ q.1) σ.1 σ.2 q.2 a) =
          fun q => ∑ μ : P1P1Chart, ((Mmat q.1).det⁻¹ * (Mmat q.1).adjugate μ σ) *
            skyKod C_Darb.phi C_Darb.alpha C_Darb.Q q.1 (basisMPt μ) σ.1 σ.2 q.2 a := by
        funext q; dsimp only [v_cor]; unfold skyKod; rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun μ _ => by rw [map_smul, map_smul, smul_eq_mul]
      have hKodV_an : AnalyticAt ℂ (fun q : MPt × (ℂ × ℂ) =>
          skyKod C_Darb.phi C_Darb.alpha C_Darb.Q q.1 (v_cor σ q.1) σ.1 σ.2 q.2 a) p := by
        rw [hKodV_eq]
        refine h4b1_analyticAt_sum Finset.univ _ p fun μ _ => ?_
        have hMatAt : ∀ r c, AnalyticAt ℂ (fun y => Mmat y r c) p.1 := fun r c =>
          hMmat_an r c p.1 hp.1.1
        have hCoeff : AnalyticAt ℂ (fun q : MPt × (ℂ × ℂ) =>
            (Mmat q.1).det⁻¹ * (Mmat q.1).adjugate μ σ) p :=
          h4b1_an_comp analyticAt_fst
            (((h4b1_analyticAt_det Mmat p.1 hMatAt).inv hp.1.2).mul
              (h4b1_analyticAt_adjugate Mmat p.1 hMatAt μ σ))
        exact hCoeff.mul (hSkyKod_an σ.1 σ.2 a (basisMPt μ) p ⟨hp.1.1.1.1, hp.2⟩)
      exact (analyticAt_const.mul (hr_an.mul hKodV_an))
    · intro p hp
      obtain ⟨s0, c00, _, hs0NZ, hc00, _, hsEq⟩ := hs_prop p.1 hp.1
      dsimp only [skyFrame]
      rw [hsEq σ.1 σ.2 p.2 a hp.2]
      exact mul_ne_zero (mul_ne_zero (hPhase_ne σ.1) (hPhase_ne σ.2))
        (mul_ne_zero hc00 (hs0NZ σ.1 σ.2 p.2 a hp.2))
  · -- Exact h4P1RootTrans transition law for skyFrame!
    intro x a b q hx
    dsimp only
    intro hq1 hq2 ha hb
    let σ := modPatch a
    let τ := modPatch b
    obtain ⟨s0, c00, hs0, _, _, _, hsEq⟩ := hs_prop x hx
    have hSkyX := (hW_d0_sub hx.1.1.1).2.2.1
    have hP1Same : P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
      refine ⟨?_, ?_⟩
      · by_cases h1 : σ.1 = τ.1
        · left; exact ⟨h1, by simp [p1p1Coord, p1FactorCoord, h1]⟩
        · right; exact ⟨h1, hq1 h1, by simp [p1p1Coord, p1FactorCoord, h1]⟩
      · by_cases h2 : σ.2 = τ.2
        · left; exact ⟨h2, by simp [p1p1Coord, p1FactorCoord, h2]⟩
        · right; exact ⟨h2, hq2 h2, by simp [p1p1Coord, p1FactorCoord, h2]⟩
    have hSameQ := hSkyX.1 σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) hP1Same
    have hb_τ : AtlasInChart C_Darb.O (C_Darb.Q x τ.1 τ.2 (p1p1Coord σ τ q)) b :=
      (h4b1_atlas_same_inChart hAtlasD (h4b1_atlas_same_symm hAtlasD hSameQ) hb).1
    -- Express s0 σ.1 σ.2 q b in terms of s0 τ.1 τ.2 (p1p1Coord σ τ q) b
    have hs0_p1 : ∀ (a1 a2 b1 : Bool) (w : ℂ × ℂ), (a1 ≠ a2 → w.1 ≠ 0) →
        AtlasInChart C_Darb.O (C_Darb.Q x a1 b1 w) b →
        AtlasInChart C_Darb.O (C_Darb.Q x a2 b1 (p1FactorCoord a1 a2 w.1, w.2)) b →
        s0 a1 b1 w b = (if a1 = a2 then 1 else w.1⁻¹) * s0 a2 b1 (p1FactorCoord a1 a2 w.1, w.2) b := by
      intro a1 a2 b1 w hw1 h1 h2
      cases a1 <;> cases a2
      · simp [p1FactorCoord]
      · have hw : w.1 ≠ 0 := hw1 (by decide)
        simpa [p1FactorCoord, zpow_neg_one] using hs0.2.2.1 b1 w b hw h1 h2
      · have hw : w.1 ≠ 0 := hw1 (by decide)
        have hinv := hs0.2.2.1 b1 (w.1⁻¹, w.2) b (inv_ne_zero hw) h2 (by simpa [inv_inv] using h1)
        simp only [zpow_neg_one, inv_inv, p1FactorCoord, Bool.true_eq_false, ↓reduceIte] at hinv ⊢
        rw [hinv, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]
      · simp [p1FactorCoord]
    have hs0_p2 : ∀ (a2 b1 b2 : Bool) (w : ℂ × ℂ), (b1 ≠ b2 → w.2 ≠ 0) →
        AtlasInChart C_Darb.O (C_Darb.Q x a2 b1 w) b →
        AtlasInChart C_Darb.O (C_Darb.Q x a2 b2 (w.1, p1FactorCoord b1 b2 w.2)) b →
        s0 a2 b1 w b = (if b1 = b2 then 1 else w.2⁻¹) * s0 a2 b2 (w.1, p1FactorCoord b1 b2 w.2) b := by
      intro a2 b1 b2 w hw2 h1 h2
      cases b1 <;> cases b2
      · simp [p1FactorCoord]
      · have hw : w.2 ≠ 0 := hw2 (by decide)
        simpa [p1FactorCoord, zpow_neg_one] using hs0.2.2.2 a2 w b hw h1 h2
      · have hw : w.2 ≠ 0 := hw2 (by decide)
        have hinv := hs0.2.2.2 a2 (w.1, w.2⁻¹) b (inv_ne_zero hw) h2 (by simpa [inv_inv] using h1)
        simp only [zpow_neg_one, inv_inv, p1FactorCoord, Bool.true_eq_false, ↓reduceIte] at hinv ⊢
        rw [hinv, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]
      · simp [p1FactorCoord]
    have hSameMid : AtlasSame C_Darb.O C_Darb.phi (C_Darb.Q x σ.1 σ.2 q)
        (C_Darb.Q x τ.1 σ.2 (p1FactorCoord σ.1 τ.1 q.1, q.2)) :=
      hSkyX.1 σ.1 σ.2 q τ.1 σ.2 (p1FactorCoord σ.1 τ.1 q.1, q.2) ⟨hP1Same.1, Or.inl ⟨rfl, rfl⟩⟩
    have hb_mid : AtlasInChart C_Darb.O (C_Darb.Q x τ.1 σ.2 (p1FactorCoord σ.1 τ.1 q.1, q.2)) b :=
      (h4b1_atlas_same_inChart hAtlasD (h4b1_atlas_same_symm hAtlasD hSameMid) hb).1
    have hs0_chain : C_Darb.c a b (atlasCoord C_Darb.phi (C_Darb.Q x σ.1 σ.2 q) a) * s0 σ.1 σ.2 q a =
        (if σ.1 = τ.1 then 1 else q.1⁻¹) * (if σ.2 = τ.2 then 1 else q.2⁻¹) *
          s0 τ.1 τ.2 (p1p1Coord σ τ q) b := by
      rw [← hs0.2.1 σ.1 σ.2 q a b ha hb, hs0_p1 σ.1 τ.1 σ.2 q hq1 hb hb_mid,
        hs0_p2 τ.1 σ.2 τ.2 (p1FactorCoord σ.1 τ.1 q.1, q.2) hq2 hb_mid hb_τ]
      dsimp only [p1p1Coord]; ring
    dsimp only [skyFrame, h4P1RootTrans]
    rw [hsEq σ.1 σ.2 q a ha, hsEq τ.1 τ.2 (p1p1Coord σ τ q) b hb_τ]
    have hEq1 : C_Darb.c a b (atlasCoord C_Darb.phi (C_Darb.Q x σ.1 σ.2 q) a) *
          (h4P1Phase σ.1 * h4P1Phase σ.2 * (c00 * s0 σ.1 σ.2 q a)) =
        h4P1Phase σ.1 * h4P1Phase σ.2 * c00 *
          (C_Darb.c a b (atlasCoord C_Darb.phi (C_Darb.Q x σ.1 σ.2 q) a) * s0 σ.1 σ.2 q a) := by ring
    rw [hEq1, hs0_chain]
    have hPh1 : (if σ.1 = τ.1 then (1 : ℂ) else h4P1Phase σ.1 / h4P1Phase τ.1 * q.1⁻¹) * h4P1Phase τ.1 =
        h4P1Phase σ.1 * (if σ.1 = τ.1 then 1 else q.1⁻¹) := by
      by_cases h1 : σ.1 = τ.1
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        exact h4b1_c_div_mul_cancel (hPhase_ne τ.1)
    have hPh2 : (if σ.2 = τ.2 then (1 : ℂ) else h4P1Phase σ.2 / h4P1Phase τ.2 * q.2⁻¹) * h4P1Phase τ.2 =
        h4P1Phase σ.2 * (if σ.2 = τ.2 then 1 else q.2⁻¹) := by
      by_cases h2 : σ.2 = τ.2
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        exact h4b1_c_div_mul_cancel (hPhase_ne τ.2)
    calc h4P1Phase σ.1 * h4P1Phase σ.2 * c00 *
            ((if σ.1 = τ.1 then 1 else q.1⁻¹) * (if σ.2 = τ.2 then 1 else q.2⁻¹) *
              s0 τ.1 τ.2 (p1p1Coord σ τ q) b)
        = (h4P1Phase σ.1 * (if σ.1 = τ.1 then 1 else q.1⁻¹)) *
            (h4P1Phase σ.2 * (if σ.2 = τ.2 then 1 else q.2⁻¹)) *
            (c00 * s0 τ.1 τ.2 (p1p1Coord σ τ q) b) := by ring
      _ = ((if σ.1 = τ.1 then 1 else h4P1Phase σ.1 / h4P1Phase τ.1 * q.1⁻¹) * h4P1Phase τ.1) *
            ((if σ.2 = τ.2 then 1 else h4P1Phase σ.2 / h4P1Phase τ.2 * q.2⁻¹) * h4P1Phase τ.2) *
            (c00 * s0 τ.1 τ.2 (p1p1Coord σ τ q) b) := by rw [← hPh1, ← hPh2]
      _ = (if σ.1 = τ.1 then 1 else h4P1Phase σ.1 / h4P1Phase τ.1 * q.1⁻¹) *
            (if σ.2 = τ.2 then 1 else h4P1Phase σ.2 / h4P1Phase τ.2 * q.2⁻¹) *
            (h4P1Phase τ.1 * h4P1Phase τ.2 * (c00 * s0 τ.1 τ.2 (p1p1Coord σ τ q) b)) := by ring

private lemma h4b1_part3a_initial_darboux_and_skyFrame
    (hCpxFlow : T_6_1_uniform_complex_flow_v1)
    (hFlowUniq : T_4_1_flow_uniqueness)
    (hOsgood : T_holo_osgood)
    (hKodSec : T_4_3_kodaira_line_section)
    (hO11 : T_p1p1_section_O11)
    (Lam : ℂ) (ι : Type) (C : CalibratedAffineTuple ι)
    (hC : IsCalibratedAffineObject Lam C) :
    ∃ (n : ℕ) (C_Darb : CalibratedAffineTuple (Fin n))
      (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
      (modPatch : Fin n → P1P1Chart) (skyFrame : MPt → Fin n → ℂ × ℂ → ℂ)
      (W_sky : Set MPt),
      IsCalibratedAffineObject Lam C_Darb ∧
      h4IsDarbouxCalibratedAffine C_Darb ∧
      C_Darb.e0 = C.e0 ∧ C_Darb.beta0 = C.beta0 ∧
      h_to.base = id ∧ h_from.base = id ∧
      IsCalibratedAffineComparison C C_Darb h_to ∧
      IsCalibratedAffineComparison C_Darb C h_from ∧
      CalibratedAffineComparisonGermEq C C
        (h4CompAffHom C_Darb h_to h_from) (idCalibratedAffineHom C) ∧
      CalibratedAffineComparisonGermEq C_Darb C_Darb
        (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C_Darb) ∧
      W_sky ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky ∧
      (∀ x ∈ W_sky, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∃ a : Fin n, modPatch a = (ab1, ab2) ∧ AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a) ∧
      (∀ a : Fin n,
        let σ := modPatch a
        let D_a : Set (MPt × (ℂ × ℂ)) :=
          {p | p.1 ∈ W_sky ∧ AtlasInChart C_Darb.O (C_Darb.Q p.1 σ.1 σ.2 p.2) a}
        IsOpen D_a ∧
        AnalyticOnNhd ℂ (fun p : MPt × (ℂ × ℂ) => skyFrame p.1 a p.2) D_a ∧
        ∀ p ∈ D_a, skyFrame p.1 a p.2 ≠ 0) ∧
      (∀ (x : MPt) (a b : Fin n) (q : ℂ × ℂ),
        x ∈ W_sky →
        let σ := modPatch a
        let τ := modPatch b
        (σ.1 ≠ τ.1 → q.1 ≠ 0) → (σ.2 ≠ τ.2 → q.2 ≠ 0) →
        AtlasInChart C_Darb.O (C_Darb.Q x σ.1 σ.2 q) a →
        AtlasInChart C_Darb.O (C_Darb.Q x σ.1 σ.2 q) b →
        C_Darb.c a b (atlasCoord C_Darb.phi (C_Darb.Q x σ.1 σ.2 q) a) * skyFrame x a q =
          h4P1RootTrans σ τ q * skyFrame x b (p1p1Coord σ τ q)) := by
  have hAtlas := hC.1.1
  have hContC := hC.1.2.1
  obtain ⟨W_hol, hW_hol_nhds, hQ_hol⟩ := hC.1.2.2.1
  obtain ⟨W_0, hW_0_sub, hOW_0, h0W_0⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem hW_hol_nhds hC.1.2.2.2)
  have hSky0 : IsSkyAt C.O C.phi C.alpha C.c C.Q 0 := (hW_0_sub h0W_0).2
  have hHol0 : ∀ a b, IsAtlasHolOn C.O C.phi (W_0 ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => C.Q y.1 a b y.2) := fun a b y hy =>
    hQ_hol a b y ⟨(hW_0_sub hy.1).1, hy.2⟩
  -- Step 1: Build a local Darboux chart around each point m : H4b1SkyModel of Q_0
  let Q0_pt : H4b1SkyModel → ι × P9Pt := fun m =>
    let ex := p1p1ToModel_surj m
    C.Q 0 ex.choose ex.choose_spec.choose ex.choose_spec.choose_spec.choose
  have hQ0_same : ∀ (m : H4b1SkyModel) (a b : Bool) (z : ℂ × ℂ),
      p1p1ToModel a b z = m → AtlasSame C.O C.phi (Q0_pt m) (C.Q 0 a b z) := by
    intro m a b z hz
    let ex := p1p1ToModel_surj m
    have hP1 : P1P1Same ex.choose ex.choose_spec.choose ex.choose_spec.choose_spec.choose a b z :=
      (p1p1ToModel_eq_iff _ _ _ _ _ _).mp (ex.choose_spec.choose_spec.choose_spec.trans hz.symm)
    exact hSky0.1 _ _ _ _ _ _ hP1
  have hLocDarb : ∀ m : H4b1SkyModel,
      ∃ (i : ι) (U_m V_m : Set P9Pt) (ψ_m ψInv_m : P9Pt → P9Pt) (lam_m : P9Pt → ℂ),
        IsOpen U_m ∧ IsOpen V_m ∧ V_m ⊆ C.U i ∧
        AnalyticOnNhd ℂ ψ_m U_m ∧ AnalyticOnNhd ℂ ψInv_m V_m ∧ AnalyticOnNhd ℂ lam_m U_m ∧
        Set.MapsTo ψ_m U_m V_m ∧ Set.MapsTo ψInv_m V_m U_m ∧
        (∀ w ∈ U_m, ψInv_m (ψ_m w) = w) ∧ (∀ y ∈ V_m, ψ_m (ψInv_m y) = y) ∧
        (∀ w ∈ U_m, lam_m w ≠ 0 ∧ ∀ v, C.alpha i (ψ_m w) (fderiv ℂ ψ_m w v) = lam_m w * p81ContactForm w v) ∧
        AtlasInChart C.O (Q0_pt m) i ∧ atlasCoord C.phi (Q0_pt m) i ∈ V_m := by
    intro m
    let i := (Q0_pt m).1
    let y0 := (Q0_pt m).2
    have hSelf : AtlasSame C.O C.phi (Q0_pt m) (Q0_pt m) := by
      let ex := p1p1ToModel_surj m
      exact hQ0_same m ex.choose ex.choose_spec.choose ex.choose_spec.choose_spec.choose
        ex.choose_spec.choose_spec.choose_spec
    have hy0U : y0 ∈ C.U i := (hAtlas.2.1 i i).2 hSelf.1
    have hαAn : AnalyticOnNhd ℂ (C.alpha i) (C.U i) := by
      intro y hy
      have hCoordAn (k : Fin 5) : AnalyticAt ℂ (fun x => C.alpha i x (Pi.single k 1)) y :=
        hOsgood P9Pt (C.U i) (fun x => C.alpha i x (Pi.single k 1)) (hAtlas.1 i)
          (fun x hx => by
            have hApp := (ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ) : P9Pt)).differentiableAt (x := C.alpha i x)
            exact hApp.comp_differentiableWithinAt x (hContC.2.1 i x hx)) y hy
      have hEq : C.alpha i = fun x => ∑ k : Fin 5,
          (C.alpha i x (Pi.single k 1)) • p9Proj k := by
        funext x; ext w
        have hw : w = ∑ k : Fin 5, w k • (Pi.single k (1 : ℂ) : P9Pt) := by
          ext r; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hw, map_sum]
        simp [sum_apply, mul_comm]
      rw [hEq]
      exact h4b1_analyticAt_sum Finset.univ _ y fun k _ =>
        (hCoordAn k).smul analyticAt_const
    obtain ⟨r_src, r_tgt, ψ, ψInv, lam, hr_src, hr_tgt, hSubU, hψAn, hψInvAn, hlamAn,
      hψ0, hψInv0, _, hψInvMap, hInv1, hInv2, hPull⟩ :=
      h4b1_part1_darboux hCpxFlow hFlowUniq (C.U i) y0 (C.alpha i) (hAtlas.1 i) hy0U hαAn
        (hContC.2.2.1 i y0 hy0U) (hContC.2.2.2.1 i y0 hy0U)
    have hPreSrc : {w ∈ Metric.ball (0 : P9Pt) r_tgt | ψ w ∈ Metric.ball y0 r_src} ∈ 𝓝 (0 : P9Pt) :=
      Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_tgt))
        ((hψAn 0 (Metric.mem_ball_self hr_tgt)).continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (by rw [hψ0]; exact Metric.mem_ball_self hr_src)))
    obtain ⟨r_a, hr_a_pos, hr_a_sub⟩ := Metric.mem_nhds_iff.mp hPreSrc
    let U_m : Set P9Pt := Metric.ball (0 : P9Pt) r_a
    let V_m : Set P9Pt := {y ∈ Metric.ball y0 r_src | ψInv y ∈ U_m}
    have hOV_m : IsOpen V_m :=
      hψInvAn.continuousOn.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
    refine ⟨i, U_m, V_m, ψ, ψInv, lam, Metric.isOpen_ball, hOV_m,
      fun y hy => hSubU hy.1,
      fun w hw => hψAn w (hr_a_sub hw).1,
      fun y hy => hψInvAn y hy.1,
      fun w hw => hlamAn w (hr_a_sub hw).1,
      fun w hw => ⟨(hr_a_sub hw).2, by rw [hInv2 w (hr_a_sub hw).1 (hr_a_sub hw).2]; exact hw⟩,
      fun y hy => hy.2,
      fun w hw => hInv2 w (hr_a_sub hw).1 (hr_a_sub hw).2,
      fun y hy => hInv1 y hy.1,
      fun w hw => hPull w (hr_a_sub hw).1,
      hSelf.1, ?_⟩
    have hy0_eq : atlasCoord C.phi (Q0_pt m) i = y0 := hSelf.2
    rw [hy0_eq]
    exact ⟨Metric.mem_ball_self hr_src, by rw [hψInv0]; exact Metric.mem_ball_self hr_a_pos⟩
  choose i_m U_m V_m ψ_m ψInv_m lam_m hOU_m hOV_m hVsub_m hψAn_m hψInvAn_m hlamAn_m
    hψMap_m hψInvMap_m hLeft_m hRight_m hCon_m hIn_m hCoordV_m using hLocDarb
  -- Open cover of compact H4b1SkyModel by G_m
  let G_m : H4b1SkyModel → Set H4b1SkyModel := fun m =>
    {m' | AtlasInChart C.O (Q0_pt m') (i_m m) ∧ atlasCoord C.phi (Q0_pt m') (i_m m) ∈ V_m m}
  have hOG_m : ∀ m : H4b1SkyModel, IsOpen (G_m m) := by
    intro m
    rw [isOpen_iff_mem_nhds]
    intro m' hm'
    obtain ⟨a, b, U_sec, sec, hOU_sec, hm'U, hsec_cont, hsec_inv⟩ := p1p1ToModel_local_section m'
    obtain ⟨hOD, hAn⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas hOW_0 hHol0 a b (i_m m)
    have hSameM' : ∀ q ∈ U_sec, AtlasSame C.O C.phi (Q0_pt q) (C.Q 0 a b (sec q)) := fun q hq =>
      hQ0_same q a b (sec q) (hsec_inv q hq)
    have hOpenSub : IsOpen {z : ℂ × ℂ | AtlasInChart C.O (C.Q 0 a b z) (i_m m) ∧
        atlasCoord C.phi (C.Q 0 a b z) (i_m m) ∈ V_m m} := by
      have h1 : IsOpen {z : ℂ × ℂ | AtlasInChart C.O (C.Q 0 a b z) (i_m m)} := by
        have heq : {z : ℂ × ℂ | AtlasInChart C.O (C.Q 0 a b z) (i_m m)} =
            (fun z => ((0 : MPt), z)) ⁻¹' {q | q.1 ∈ W_0 ∧ AtlasInChart C.O (C.Q q.1 a b q.2) (i_m m)} := by
          ext z; simp [h0W_0]
        rw [heq]; exact hOD.preimage (continuous_const.prodMk continuous_id)
      have hc : ContinuousOn (fun z => atlasCoord C.phi (C.Q 0 a b z) (i_m m))
          {z | AtlasInChart C.O (C.Q 0 a b z) (i_m m)} :=
        hAn.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz => ⟨h0W_0, hz⟩
      exact hc.isOpen_inter_preimage h1 (hOV_m m)
    have hm'_sec : sec m' ∈ {z : ℂ × ℂ | AtlasInChart C.O (C.Q 0 a b z) (i_m m) ∧
        atlasCoord C.phi (C.Q 0 a b z) (i_m m) ∈ V_m m} := by
      have htr := h4b1_atlas_same_inChart hAtlas (h4b1_atlas_same_symm hAtlas (hSameM' m' hm'U)) hm'.1
      exact ⟨htr.1, by rw [htr.2]; exact hm'.2⟩
    have hPre := hsec_cont.isOpen_inter_preimage hOU_sec hOpenSub
    refine Filter.mem_of_superset (hPre.mem_nhds ⟨hm'U, hm'_sec⟩) ?_
    intro q ⟨hqU, hqS⟩
    have htr := h4b1_atlas_same_inChart hAtlas (hSameM' q hqU) hqS.1
    exact ⟨htr.1, by rw [htr.2]; exact hqS.2⟩
  obtain ⟨S, hSCov⟩ := h4b1SkyModel_compact.elim_finite_subcover G_m hOG_m
    (fun m _ => Set.mem_iUnion.mpr ⟨m, hIn_m m, hCoordV_m m⟩)
  have hSne : S.Nonempty := by
    have h0 := hSCov (Set.mem_univ (p1p1ToModel false false (0, 0)))
    rcases Set.mem_iUnion₂.mp h0 with ⟨m, hmS, _⟩
    exact ⟨m, hmS⟩
  let m_cnt : ℕ := S.card
  have hm_cnt_pos : 0 < m_cnt := Finset.card_pos.mpr hSne
  let eS : Fin m_cnt ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  -- Replicate 4 times for the 4 P1P1Chart patches
  let n : ℕ := 4 * m_cnt
  have hn_pos : 0 < n := Nat.mul_pos (by decide) hm_cnt_pos
  let eFin : Fin n ≃ P1P1Chart × Fin m_cnt :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr h4b1ChartEquiv (Equiv.refl (Fin m_cnt)))
  let modPatch : Fin n → P1P1Chart := fun a => (eFin a).1
  let anchorS : Fin n → H4b1SkyModel := fun a => (eS (eFin a).2).1
  have hCov0_n : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ∃ a : Fin n, AtlasInChart C.O (C.Q 0 ab1 ab2 z) (i_m (anchorS a)) ∧
        atlasCoord C.phi (C.Q 0 ab1 ab2 z) (i_m (anchorS a)) ∈ V_m (anchorS a) := by
    intro ab1 ab2 z
    have hm := hSCov (Set.mem_univ (p1p1ToModel ab1 ab2 z))
    rcases Set.mem_iUnion₂.mp hm with ⟨m0, hm0S, hm0G⟩
    let k : Fin m_cnt := eS.symm ⟨m0, hm0S⟩
    let a : Fin n := eFin.symm ((ab1, ab2), k)
    have ha_anc : anchorS a = m0 := by simp [anchorS, a, k]
    have hSame := hQ0_same (p1p1ToModel ab1 ab2 z) ab1 ab2 z rfl
    have htr := h4b1_atlas_same_inChart hAtlas (h4b1_atlas_same_symm hAtlas hSame) hm0G.1
    refine ⟨a, ?_, ?_⟩
    · rw [ha_anc]; exact htr.1
    · rw [ha_anc, htr.2]; exact hm0G.2
  -- Step 2: Apply shared calibrated-affine pullback builder!
  obtain ⟨C_Darb, h_to, h_from, W_cov, hU_eq, _, _, hAlpha_eq, _, _, hMark, hSquare,
    hOW_cov, h0W_cov, hQ'_char, hC_Darb, hDarb_norm, hto_base, hfrom_base,
    hComp_to, hComp_from, hGerm_CC, hGerm_DD⟩ :=
    h4b1_pullback_calibrated_affine hOsgood hKodSec C hC n hn_pos
      (fun a => i_m (anchorS a)) (fun a => U_m (anchorS a)) (fun a => V_m (anchorS a))
      (fun a => ψ_m (anchorS a)) (fun a => ψInv_m (anchorS a)) (fun a => lam_m (anchorS a))
      (fun a => hOU_m _) (fun a => hOV_m _) (fun a => hVsub_m _)
      (fun a => hψAn_m _) (fun a => hψInvAn_m _) (fun a => hlamAn_m _)
      (fun a => hψMap_m _) (fun a => hψInvMap_m _)
      (fun a => hLeft_m _) (fun a => hRight_m _) (fun a => hCon_m _) hCov0_n
  -- Matching-patch coverage holds on ALL of W_cov thanks to 4× replication!
  have hPatchCov : ∀ x ∈ W_cov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ∃ a : Fin n, modPatch a = (ab1, ab2) ∧ AtlasInChart C_Darb.O (C_Darb.Q x ab1 ab2 z) a := by
    intro x hx ab1 ab2 z
    obtain ⟨b, hb⟩ := (hQ'_char x hx ab1 ab2 z).1
    have hbC := ((hQ'_char x hx ab1 ab2 z).2.1 b).mp hb
    let a : Fin n := eFin.symm ((ab1, ab2), (eFin b).2)
    have hanc : anchorS a = anchorS b := by simp [anchorS, a]
    have hmod : modPatch a = (ab1, ab2) := by simp [modPatch, a]
    refine ⟨a, hmod, ((hQ'_char x hx ab1 ab2 z).2.1 a).mpr ?_⟩
    rw [hanc]; exact hbC
  obtain ⟨skyFrame, W_sky, hW_sky_nhds, hOW_sky, hCov_sky, hFrame_an, hFrame_tr⟩ :=
    h4b1_part3a_build_skyFrame hOsgood hKodSec hO11 C_Darb hC_Darb hAlpha_eq
      W_cov hOW_cov h0W_cov (fun x hx ab1 ab2 z => (hQ'_char x hx ab1 ab2 z).1) modPatch hPatchCov
  exact ⟨n, C_Darb, h_to, h_from, modPatch, skyFrame, W_sky,
    hC_Darb, hDarb_norm, hMark, hSquare, hto_base, hfrom_base, hComp_to, hComp_from, hGerm_CC, hGerm_DD,
    hW_sky_nhds, hOW_sky, hCov_sky, hFrame_an, hFrame_tr⟩

/-! ### Section 3D: Part (3b) — Arbitrary Constructive Finite Closed-Star Darboux Refinement -/

private lemma h4b1_part3b_closed_star_refinement
    (hH4a : T_h_4a_closed_star_and_contracts_v1)
    (hOsgood : T_holo_osgood)
    (hKodSec : T_4_3_kodaira_line_section)
    (Lam : ℂ) (n0 : ℕ) (C0 : CalibratedAffineTuple (Fin n0))
    (modPatch0 : Fin n0 → P1P1Chart) (W_sky0 : Set MPt)
    (ρ_req : Fin n0 → P9Pt → ℝ)
    (hC0 : IsCalibratedAffineObject Lam C0) (hDarb0 : h4IsDarbouxCalibratedAffine C0)
    (hW0_nhds : W_sky0 ∈ 𝓝 (0 : MPt)) (_hOW0 : IsOpen W_sky0)
    (hCov0_all : ∀ x ∈ W_sky0, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ∃ i : Fin n0,
        let τ := modPatch0 i
        (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
        AtlasInChart C0.O (C0.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) i)
    (hρ_pos : ∀ (i : Fin n0) (ab1 ab2 : Bool) (z : ℂ × ℂ),
      AtlasInChart C0.O (C0.Q 0 ab1 ab2 z) i →
      0 < ρ_req i (atlasCoord C0.phi (C0.Q 0 ab1 ab2 z) i)) :
    ∃ (n1 : ℕ) (C1 : CalibratedAffineTuple (Fin n1))
      (ref : Fin n1 → Fin n0) (center : Fin n1 → P9Pt) (rad : Fin n1 → ℝ)
      (h_to : CalibratedAffineHom (Fin n0) (Fin n1))
      (h_from : CalibratedAffineHom (Fin n1) (Fin n0))
      (W_sky1 : Set MPt),
      IsCalibratedAffineObject Lam C1 ∧
      h4IsDarbouxCalibratedAffine C1 ∧
      h4IsCalibratedAffineFiniteRefinement C0 C1 ref ∧
      (∀ a : Fin n1, 0 < rad a ∧ C1.U a = Metric.ball (center a) (rad a) ∧
        Metric.closedBall (center a) (rad a) ⊆ C0.U (ref a)) ∧
      (∀ a : Fin n1,
        ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
          ∀ b : Fin n1, (C1.O a b).Nonempty →
            AtlasInChart C0.O (C0.Q 0 ab1 ab2 z) (ref b) ∧
            Metric.closedBall (center b) (rad b) ⊆
              Metric.ball (atlasCoord C0.phi (C0.Q 0 ab1 ab2 z) (ref b))
                (ρ_req (ref b) (atlasCoord C0.phi (C0.Q 0 ab1 ab2 z) (ref b)))) ∧
      h_to.base = id ∧ h_from.base = id ∧
      IsCalibratedAffineComparison C0 C1 h_to ∧
      IsCalibratedAffineComparison C1 C0 h_from ∧
      CalibratedAffineComparisonGermEq C0 C0
        (h4CompAffHom C1 h_to h_from) (idCalibratedAffineHom C0) ∧
      CalibratedAffineComparisonGermEq C1 C1
        (h4CompAffHom C0 h_from h_to) (idCalibratedAffineHom C1) ∧
      W_sky1 ∈ 𝓝 (0 : MPt) ∧ IsOpen W_sky1 ∧ W_sky1 ⊆ W_sky0 ∧
      (∀ x ∈ W_sky1, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∃ a : Fin n1,
          let τ := modPatch0 (ref a)
          (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
          AtlasInChart C1.O (C1.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) a) := by
  have hAtlas0 := hC0.1.1
  obtain ⟨W_hol, hW_hol_nhds, hQ_hol⟩ := hC0.1.2.2.1
  obtain ⟨W_base, hW_base_sub, hOW_base, h0W_base⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem hW0_nhds (Filter.inter_mem hW_hol_nhds hC0.1.2.2.2))
  have h0W0 : (0 : MPt) ∈ W_sky0 := (hW_base_sub h0W_base).1
  have hSky0 : IsSkyAt C0.O C0.phi C0.alpha C0.c C0.Q 0 := (hW_base_sub h0W_base).2.2
  have hHol0 : ∀ a b, IsAtlasHolOn C0.O C0.phi (W_base ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => C0.Q y.1 a b y.2) := fun a b y hy =>
    hQ_hol a b y ⟨(hW_base_sub hy.1).2.1, hy.2⟩
  -- Step 1: Model Q_0 on H4b1SkyModel = S² × S² and open affine patch domains affDom τ
  let Q0_pt : H4b1SkyModel → Fin n0 × P9Pt := fun m =>
    let ex := p1p1ToModel_surj m
    C0.Q 0 ex.choose ex.choose_spec.choose ex.choose_spec.choose_spec.choose
  have hQ0_same : ∀ (m : H4b1SkyModel) (a b : Bool) (z : ℂ × ℂ),
      p1p1ToModel a b z = m → AtlasSame C0.O C0.phi (Q0_pt m) (C0.Q 0 a b z) := by
    intro m a b z hz
    let ex := p1p1ToModel_surj m
    have hP1 : P1P1Same ex.choose ex.choose_spec.choose ex.choose_spec.choose_spec.choose a b z :=
      (p1p1ToModel_eq_iff _ _ _ _ _ _).mp (ex.choose_spec.choose_spec.choose_spec.trans hz.symm)
    exact hSky0.1 _ _ _ _ _ _ hP1
  let inCh0 : Fin n0 → Set H4b1SkyModel := fun i => {m | AtlasInChart C0.O (Q0_pt m) i}
  let coord0 : Fin n0 → H4b1SkyModel → P9Pt := fun i m => atlasCoord C0.phi (Q0_pt m) i
  have hinCh0_open_cont : ∀ i : Fin n0, IsOpen (inCh0 i) ∧ ContinuousOn (coord0 i) (inCh0 i) := by
    intro i
    have hLoc : ∀ m ∈ inCh0 i, (inCh0 i ∈ 𝓝 m) ∧ ContinuousAt (coord0 i) m := by
      intro m hm
      obtain ⟨a, b, U_sec, sec, hOU_sec, hmU, hsec_cont, hsec_inv⟩ := p1p1ToModel_local_section m
      obtain ⟨hOD, hAn⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas0 hOW_base hHol0 a b i
      have hSameM : ∀ q ∈ U_sec, AtlasSame C0.O C0.phi (Q0_pt q) (C0.Q 0 a b (sec q)) := fun q hq =>
        hQ0_same q a b (sec q) (hsec_inv q hq)
      have hOpenZ : IsOpen {z : ℂ × ℂ | AtlasInChart C0.O (C0.Q 0 a b z) i} := by
        have heq : {z : ℂ × ℂ | AtlasInChart C0.O (C0.Q 0 a b z) i} =
            (fun z => ((0 : MPt), z)) ⁻¹' {q | q.1 ∈ W_base ∧ AtlasInChart C0.O (C0.Q q.1 a b q.2) i} := by
          ext z; simp [h0W_base]
        rw [heq]; exact hOD.preimage (continuous_const.prodMk continuous_id)
      have hm_sec : AtlasInChart C0.O (C0.Q 0 a b (sec m)) i :=
        (h4b1_atlas_same_inChart hAtlas0 (h4b1_atlas_same_symm hAtlas0 (hSameM m hmU)) hm).1
      have hPre := hsec_cont.isOpen_inter_preimage hOU_sec hOpenZ
      have hMemNhd : inCh0 i ∈ 𝓝 m := Filter.mem_of_superset (hPre.mem_nhds ⟨hmU, hm_sec⟩) fun q ⟨hqU, hqS⟩ =>
        (h4b1_atlas_same_inChart hAtlas0 (hSameM q hqU) hqS).1
      have hEqEv : coord0 i =ᶠ[𝓝 m] fun q => atlasCoord C0.phi (C0.Q 0 a b (sec q)) i := by
        filter_upwards [hPre.mem_nhds ⟨hmU, hm_sec⟩] with q ⟨hqU, hqS⟩
        exact (h4b1_atlas_same_inChart hAtlas0 (hSameM q hqU) hqS).2
      have hCont : ContinuousAt (fun q => atlasCoord C0.phi (C0.Q 0 a b (sec q)) i) m :=
        h4b1_cont_comp (continuousAt_const.prodMk (hsec_cont.continuousAt (hOU_sec.mem_nhds hmU)))
          (hAn (0, sec m) ⟨h0W_base, hm_sec⟩).continuousAt
      exact ⟨hMemNhd, hCont.congr hEqEv.symm⟩
    exact ⟨isOpen_iff_mem_nhds.mpr fun m hm => (hLoc m hm).1,
      fun m hm => (hLoc m hm).2.continuousWithinAt⟩
  have hρ_pos_m : ∀ (i : Fin n0) (m : H4b1SkyModel), m ∈ inCh0 i → 0 < ρ_req i (coord0 i m) := by
    intro i m hm
    let ex := p1p1ToModel_surj m
    exact hρ_pos i ex.choose ex.choose_spec.choose ex.choose_spec.choose_spec.choose hm
  -- Open affine patch domain affDom τ and continuous chart coordinate affCoord τ
  let affDom := h4b1AffDom
  let affCoord := h4b1AffCoord
  have hOaffDom := h4b1AffDom_isOpen
  have haffCoord_cont := h4b1AffCoord_continuousOn
  have haffCoord_inv := h4b1AffCoord_inv
  have haffDom_iff := h4b1AffDom_iff
  have haffCoord_p1p1 := h4b1AffCoord_p1p1
  -- Step 2: Open cover U_valid i = inCh0 i ∩ affDom (modPatch0 i) and closed shrinking K_chart
  let U_valid : Fin n0 → Set H4b1SkyModel := fun i => inCh0 i ∩ affDom (modPatch0 i)
  have hOU_valid : ∀ i : Fin n0, IsOpen (U_valid i) := fun i =>
    (hinCh0_open_cont i).1.inter (hOaffDom (modPatch0 i))
  have hU_valid_cov : ∀ m : H4b1SkyModel, ∃ i : Fin n0, m ∈ U_valid i := by
    intro m
    let ex := p1p1ToModel_surj m
    let ab1 := ex.choose
    let ab2 := ex.choose_spec.choose
    let z := ex.choose_spec.choose_spec.choose
    have hmEq : p1p1ToModel ab1 ab2 z = m := ex.choose_spec.choose_spec.choose_spec
    obtain ⟨i, h1, h2, hiIn⟩ := hCov0_all 0 h0W0 ab1 ab2 z
    have hP1 : P1P1Same ab1 ab2 z (modPatch0 i).1 (modPatch0 i).2 (p1p1Coord (ab1, ab2) (modPatch0 i) z) := by
      refine ⟨?_, ?_⟩
      · by_cases h : ab1 = (modPatch0 i).1
        · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
        · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
      · by_cases h : ab2 = (modPatch0 i).2
        · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
        · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    have hSame := h4b1_atlas_same_trans hAtlas0 (hQ0_same m ab1 ab2 z hmEq) (hSky0.1 _ _ _ _ _ _ hP1)
    refine ⟨i, (h4b1_atlas_same_inChart hAtlas0 hSame hiIn).1, ?_⟩
    rw [← hmEq]
    exact (haffDom_iff ab1 ab2 z (modPatch0 i)).mpr ⟨h1, h2⟩
  -- Closed shrinking K_chart : Fin n0 → Set H4b1SkyModel
  have hShrink : ∀ m : H4b1SkyModel, ∃ (i : Fin n0) (r : ℝ),
      0 < r ∧ Metric.closedBall m r ⊆ U_valid i := by
    intro m
    obtain ⟨i, hi⟩ := hU_valid_cov m
    obtain ⟨ε, hε, hεSub⟩ := Metric.isOpen_iff.mp (hOU_valid i) m hi
    exact ⟨i, ε / 2, by positivity, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεSub⟩
  choose i_sh r_sh hr_sh_pos hr_sh_sub using hShrink
  obtain ⟨S_sh, hS_sh_cov⟩ := h4b1SkyModel_compact.elim_finite_subcover
    (fun m => Metric.ball m (r_sh m)) (fun _ => Metric.isOpen_ball)
    (fun m _ => Set.mem_iUnion.mpr ⟨m, Metric.mem_ball_self (hr_sh_pos m)⟩)
  let K_chart : Fin n0 → Set H4b1SkyModel := fun i =>
    ⋃ m ∈ S_sh.filter (fun m => i_sh m = i), Metric.closedBall m (r_sh m)
  have hK_closed : ∀ i : Fin n0, IsClosed (K_chart i) := fun i =>
    (S_sh.filter (fun m => i_sh m = i)).finite_toSet.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall
  have hK_sub_valid : ∀ i : Fin n0, K_chart i ⊆ U_valid i := by
    intro i m hm
    rcases Set.mem_iUnion₂.mp hm with ⟨m0, hm0, hball⟩
    have hiEq : i_sh m0 = i := (Finset.mem_filter.mp hm0).2
    rw [← hiEq]; exact hr_sh_sub m0 hball
  have hK_cov : Set.univ ⊆ ⋃ i : Fin n0, K_chart i := by
    intro m _
    rcases Set.mem_iUnion₂.mp (hS_sh_cov (Set.mem_univ m)) with ⟨m0, hm0, hball⟩
    exact Set.mem_iUnion.mpr ⟨i_sh m0, Set.mem_iUnion₂.mpr
      ⟨m0, Finset.mem_filter.mpr ⟨hm0, rfl⟩, Metric.ball_subset_closedBall hball⟩⟩
  -- Step 3: Define r_safe(m) and V_parent(m), then apply T_h_4a Part (2b)!
  have hm_has_K : ∀ m : H4b1SkyModel, (Finset.univ.filter fun i : Fin n0 => m ∈ K_chart i).Nonempty := by
    intro m
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hK_cov (Set.mem_univ m))
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let r_safe : H4b1SkyModel → ℝ := fun m =>
    ((Finset.univ.filter fun i : Fin n0 => m ∈ K_chart i).image
      (fun i => ρ_req i (coord0 i m) / 2)).min' ((hm_has_K m).image _)
  have hr_safe_pos : ∀ m : H4b1SkyModel, 0 < r_safe m := by
    intro m
    let S_m : Finset (Fin n0) := Finset.univ.filter fun i : Fin n0 => m ∈ K_chart i
    obtain ⟨i, hiF, hEq⟩ := Finset.mem_image.mp
      (Finset.min'_mem (S_m.image fun i => ρ_req i (coord0 i m) / 2) ((hm_has_K m).image _))
    dsimp only [r_safe]
    rw [← hEq]
    have hiK : m ∈ K_chart i := (Finset.mem_filter.mp hiF).2
    exact half_pos (hρ_pos_m i m (hK_sub_valid i hiK).1)
  have hr_safe_le : ∀ (m : H4b1SkyModel) (i : Fin n0), m ∈ K_chart i →
      r_safe m ≤ ρ_req i (coord0 i m) / 2 := fun m i hi =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
  let V_parent : H4b1SkyModel → Set H4b1SkyModel := fun m =>
    ⋂ i : {i : Fin n0 // m ∈ K_chart i},
      {q ∈ inCh0 i.1 | dist (coord0 i.1 q) (coord0 i.1 m) < r_safe m / 2}
  have hV_parent_prop : ∀ m ∈ (Set.univ : Set H4b1SkyModel), m ∈ V_parent m ∧ IsOpen (V_parent m) := by
    intro m _
    refine ⟨Set.mem_iInter.mpr fun ⟨i, hi⟩ => ⟨(hK_sub_valid i hi).1, by simp [hr_safe_pos m]⟩,
      isOpen_iInter_of_finite fun ⟨i, _⟩ => ?_⟩
    exact ((hinCh0_open_cont i).2).isOpen_inter_preimage (hinCh0_open_cont i).1
      (Metric.isOpen_ball (x := coord0 i m) (ε := r_safe m / 2))
  -- Apply T_h_4a Part (2b)!
  obtain ⟨lam_cs, d_cs, N_cs, W_cs, idx_cs, _, _, _, _, _, _, _, hCSRef, _, _, _, _⟩ :=
    hH4a.2.1.2.1 H4b1SkyModel (Fin n0) Set.univ Set.univ K_chart V_parent
      h4b1SkyModel_compact h4b1SkyModel_compact (by rw [interior_univ]) hK_closed hK_cov hV_parent_prop
  have hN_cs_pos : 0 < N_cs := by
    by_contra h0
    have hEq0 : N_cs = 0 := Nat.eq_zero_of_not_pos h0
    have hcov := hCSRef.2.1 (Set.mem_univ (p1p1ToModel false false (0, 0)))
    rcases Set.mem_iUnion.mp hcov with ⟨k, _⟩
    exact (hEq0 ▸ k).elim0
  let V_nbhd : H4b1SkyModel → Set H4b1SkyModel := fun y =>
    V_parent y \ ⋃ (j : {j : Fin n0 // y ∉ K_chart j}), K_chart j.1
  have hy_cs_ex : ∀ k : Fin N_cs, ∃ y : H4b1SkyModel, h4ClosedStar W_cs k ⊆ V_nbhd y := fun k => by
    obtain ⟨y, _, hySub⟩ := hCSRef.2.2.2.2 k
    exact ⟨y, hySub⟩
  choose y_cs hy_cs_sub using hy_cs_ex
  have hFinN_ne : (Finset.univ : Finset (Fin N_cs)).Nonempty :=
    ⟨⟨0, hN_cs_pos⟩, Finset.mem_univ _⟩
  let r_star : ℝ := (Finset.univ.image fun k : Fin N_cs => r_safe (y_cs k) / 2).min' (hFinN_ne.image _)
  have hr_star_pos : 0 < r_star := by
    obtain ⟨k, _, hEq⟩ := Finset.mem_image.mp
      (Finset.min'_mem (Finset.univ.image fun k : Fin N_cs => r_safe (y_cs k) / 2) (hFinN_ne.image _))
    dsimp only [r_star]
    rw [← hEq]; exact half_pos (hr_safe_pos (y_cs k))
  have hr_star_le : ∀ k : Fin N_cs, r_star ≤ r_safe (y_cs k) / 2 := fun k =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  -- Step 4: Positive buffer δ_0 > 0 so dist p q < δ_0 ∧ p ∈ W_cs k → q ∈ h4ClosedStar W_cs k
  have hBuf_k : ∀ k : Fin N_cs, ∃ δk : ℝ, 0 < δk ∧
      ∀ p ∈ closure (W_cs k), ∀ q : H4b1SkyModel, dist p q < δk → q ∈ h4ClosedStar W_cs k := by
    intro k
    let C_k : Set H4b1SkyModel :=
      ⋃ k' : {k' : Fin N_cs // ¬(closure (W_cs k) ∩ closure (W_cs k')).Nonempty}, closure (W_cs k'.1)
    have hC_closed : IsClosed C_k := isClosed_iUnion_of_finite fun _ => isClosed_closure
    have hDisj : ∀ p ∈ closure (W_cs k), p ∈ C_kᶜ := by
      intro p hp hpC
      rcases Set.mem_iUnion.mp hpC with ⟨⟨k', hne⟩, hpk'⟩
      exact hne ⟨p, hp, hpk'⟩
    have hLocB : ∀ p ∈ closure (W_cs k), ∃ ε > 0, Metric.ball p (2 * ε) ⊆ C_kᶜ := by
      intro p hp
      obtain ⟨r, hr, hrSub⟩ := Metric.isOpen_iff.mp hC_closed.isOpen_compl p (hDisj p hp)
      exact ⟨r / 2, by positivity, by rw [show 2 * (r / 2) = r by ring]; exact hrSub⟩
    by_cases hEmpty : (closure (W_cs k)).Nonempty
    · choose ε_p hε_pos hε_sub using fun p : {p // p ∈ closure (W_cs k)} => hLocB p.1 p.2
      have hCompK : IsCompact (closure (W_cs k)) :=
        h4b1SkyModel_compact.of_isClosed_subset isClosed_closure (Set.subset_univ _)
      obtain ⟨F, hFCov⟩ := hCompK.elim_finite_subcover
        (fun p : {p // p ∈ closure (W_cs k)} => Metric.ball p.1 (ε_p p))
        (fun _ => Metric.isOpen_ball)
        (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hε_pos ⟨p, hp⟩)⟩)
      have hFne : F.Nonempty := by
        obtain ⟨p0, hp0⟩ := hEmpty
        rcases Set.mem_iUnion₂.mp (hFCov hp0) with ⟨p, hpF, _⟩
        exact ⟨p, hpF⟩
      let δk : ℝ := (F.image ε_p).min' (hFne.image _)
      have hδk_pos : 0 < δk := by
        have hmem : δk ∈ F.image ε_p := Finset.min'_mem _ _
        rcases Finset.mem_image.mp hmem with ⟨p, _, hEq⟩
        rw [← hEq]; exact hε_pos p
      refine ⟨δk, hδk_pos, fun p hp q hpq => ?_⟩
      rcases Set.mem_iUnion₂.mp (hFCov hp) with ⟨p1, hp1F, hp1B⟩
      have hδle : δk ≤ ε_p p1 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp1F)
      have hqB : q ∈ Metric.ball p1.1 (2 * ε_p p1) := by
        rw [Metric.mem_ball]
        calc dist q p1.1 ≤ dist q p + dist p p1.1 := dist_triangle _ _ _
          _ = dist p q + dist p p1.1 := by rw [dist_comm q p]
          _ < δk + ε_p p1 := add_lt_add hpq hp1B
          _ ≤ 2 * ε_p p1 := by linarith only [hδle]
      have hqNotC : q ∉ C_k := hε_sub p1 hqB
      obtain ⟨k', hqk'⟩ := Set.mem_iUnion.mp (hCSRef.2.1 (Set.mem_univ q))
      have hMeet : (closure (W_cs k) ∩ closure (W_cs k')).Nonempty := by
        by_contra hno
        exact hqNotC (Set.mem_iUnion.mpr ⟨⟨k', hno⟩, subset_closure hqk'⟩)
      exact Set.mem_iUnion.mpr ⟨k', by simp only [hMeet, ↓reduceIte]; exact subset_closure hqk'⟩
    · refine ⟨1, zero_lt_one, fun p hp _ _ => (hEmpty ⟨p, hp⟩).elim⟩
  choose δ_k hδ_k_pos hδ_k_prop using hBuf_k
  let δ_0 : ℝ := (Finset.univ.image δ_k).min' (hFinN_ne.image _)
  have hδ0_pos : 0 < δ_0 := by
    have hmem : δ_0 ∈ Finset.univ.image δ_k := Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨k, _, hEq⟩
    rw [← hEq]; exact hδ_k_pos k
  have hδ0_le : ∀ k : Fin N_cs, δ_0 ≤ δ_k k := fun k =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  -- Step 5: 5D Hausdorff separation η_0 > 0 on K_chart i × K_chart j for dist p q ≥ δ_0
  have hSep_ij : ∀ i j : Fin n0, ∃ η > 0,
      ∀ (p q : H4b1SkyModel), p ∈ K_chart i → q ∈ K_chart j → δ_0 ≤ dist p q →
        ¬∃ w ∈ Metric.ball (coord0 i p) η, w ∈ C0.O i j ∧ C0.phi i j w ∈ Metric.ball (coord0 j q) η := by
    intro i j
    by_contra h
    push Not at h
    have hSeq : ∀ m : ℕ, ∃ (p q : H4b1SkyModel) (w : P9Pt),
        p ∈ K_chart i ∧ q ∈ K_chart j ∧ δ_0 ≤ dist p q ∧
        w ∈ Metric.ball (coord0 i p) (1 / ((m : ℝ) + 1)) ∧
        w ∈ C0.O i j ∧ C0.phi i j w ∈ Metric.ball (coord0 j q) (1 / ((m : ℝ) + 1)) := fun m => by
      obtain ⟨p, q, hp, hq, hdist, w, hw1, hw2, hw3⟩ := h (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨p, q, w, hp, hq, hdist, hw1, hw2, hw3⟩
    choose pm qm wm hpm hqm hdm hwm1 hwm2 hwm3 using hSeq
    have hCompProd : IsCompact (K_chart i ×ˢ K_chart j) :=
      (h4b1SkyModel_compact.of_isClosed_subset (hK_closed i) (Set.subset_univ _)).prod
        (h4b1SkyModel_compact.of_isClosed_subset (hK_closed j) (Set.subset_univ _))
    obtain ⟨⟨p, q⟩, ⟨hpK, hqK⟩, φ, hφ_mono, hTend⟩ :=
      hCompProd.tendsto_subseq (x := fun m => (pm m, qm m)) fun m => ⟨hpm m, hqm m⟩
    have hpTend : Filter.Tendsto (fun m => pm (φ m)) Filter.atTop (𝓝 p) :=
      continuous_fst.continuousAt.tendsto.comp hTend
    have hqTend : Filter.Tendsto (fun m => qm (φ m)) Filter.atTop (𝓝 q) :=
      continuous_snd.continuousAt.tendsto.comp hTend
    have hpq_dist : δ_0 ≤ dist p q :=
      ge_of_tendsto (Filter.Tendsto.dist hpTend hqTend) (Filter.Eventually.of_forall fun m => hdm (φ m))
    have hp_ne_q : p ≠ q := fun heq => by rw [heq, dist_self] at hpq_dist; exact not_le_of_gt hδ0_pos hpq_dist
    have h1n_tend : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((φ m : ℝ) + 1)) Filter.atTop (𝓝 0) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h0.comp hφ_mono.tendsto_atTop
    have hci_tend : Filter.Tendsto (fun m => coord0 i (pm (φ m))) Filter.atTop (𝓝 (coord0 i p)) :=
      ((hinCh0_open_cont i).2.continuousAt ((hinCh0_open_cont i).1.mem_nhds (hK_sub_valid i hpK).1)).tendsto.comp hpTend
    have hcj_tend : Filter.Tendsto (fun m => coord0 j (qm (φ m))) Filter.atTop (𝓝 (coord0 j q)) :=
      ((hinCh0_open_cont j).2.continuousAt ((hinCh0_open_cont j).1.mem_nhds (hK_sub_valid j hqK).1)).tendsto.comp hqTend
    have hw_tend : Filter.Tendsto (fun m => wm (φ m)) Filter.atTop (𝓝 (coord0 i p)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) (by simpa using h1n_tend.add (tendsto_iff_dist_tendsto_zero.mp hci_tend))
      have h1 := hwm1 (φ m)
      rw [Metric.mem_ball, one_div] at h1
      exact (dist_triangle (wm (φ m)) (coord0 i (pm (φ m))) (coord0 i p)).trans
        (add_le_add h1.le le_rfl)
    have hφw_tend : Filter.Tendsto (fun m => C0.phi i j (wm (φ m))) Filter.atTop (𝓝 (coord0 j q)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) (by simpa using h1n_tend.add (tendsto_iff_dist_tendsto_zero.mp hcj_tend))
      have h3 := hwm3 (φ m)
      rw [Metric.mem_ball, one_div] at h3
      exact (dist_triangle (C0.phi i j (wm (φ m))) (coord0 j (qm (φ m))) (coord0 j q)).trans
        (add_le_add h3.le le_rfl)
    have hciU : coord0 i p ∈ C0.U i :=
      (hAtlas0.2.1 i (Q0_pt p).1).2 (hAtlas0.2.2.2.2.1 _ i (hK_sub_valid i hpK).1)
    have hcjU : coord0 j q ∈ C0.U j :=
      (hAtlas0.2.1 j (Q0_pt q).1).2 (hAtlas0.2.2.2.2.1 _ j (hK_sub_valid j hqK).1)
    have hHaus := hAtlas0.2.2.2.2.2.2.2 i j (coord0 i p) hciU (coord0 j q) hcjU
      ⟨fun m => wm (φ m), fun m => hwm2 (φ m), hw_tend, hφw_tend⟩
    have h1PQ : AtlasSame C0.O C0.phi (Q0_pt p) (i, coord0 i p) := ⟨(hK_sub_valid i hpK).1, rfl⟩
    have h2PQ : AtlasSame C0.O C0.phi (i, coord0 i p) (j, coord0 j q) := ⟨hHaus.1, hHaus.2⟩
    have h3PQ : AtlasSame C0.O C0.phi (j, coord0 j q) (Q0_pt q) :=
      h4b1_atlas_same_symm hAtlas0 ⟨(hK_sub_valid j hqK).1, rfl⟩
    have hSamePQ : AtlasSame C0.O C0.phi (Q0_pt p) (Q0_pt q) :=
      h4b1_atlas_same_trans hAtlas0 h1PQ (h4b1_atlas_same_trans hAtlas0 h2PQ h3PQ)
    have hP1 := hSky0.2.1.1 _ _ _ _ _ _ hSamePQ
    have hpEq : p = q := by
      let exP := p1p1ToModel_surj p
      let exQ := p1p1ToModel_surj q
      rw [← exP.choose_spec.choose_spec.choose_spec, ← exQ.choose_spec.choose_spec.choose_spec]
      exact (p1p1ToModel_eq_iff _ _ _ _ _ _).mpr hP1
    exact hp_ne_q hpEq
  choose η_ij hη_ij_pos hη_ij_prop using hSep_ij
  have hn0_pos : 0 < n0 := by
    by_contra h0
    have hEq0 : n0 = 0 := Nat.eq_zero_of_not_pos h0
    obtain ⟨i, _⟩ := hU_valid_cov (p1p1ToModel false false (0, 0))
    exact (hEq0 ▸ i).elim0
  have hFinN0_ne : (Finset.univ : Finset (Fin n0)).Nonempty := ⟨⟨0, hn0_pos⟩, Finset.mem_univ _⟩
  have hFinN0_prod_ne : (Finset.univ : Finset (Fin n0 × Fin n0)).Nonempty :=
    ⟨(⟨0, hn0_pos⟩, ⟨0, hn0_pos⟩), Finset.mem_univ _⟩
  let η_0 : ℝ := ((Finset.univ : Finset (Fin n0 × Fin n0)).image fun p => η_ij p.1 p.2).min'
    (hFinN0_prod_ne.image _)
  have hη0_pos : 0 < η_0 := by
    obtain ⟨ij, _, hEq⟩ := Finset.mem_image.mp
      (Finset.min'_mem ((Finset.univ : Finset (Fin n0 × Fin n0)).image fun p => η_ij p.1 p.2)
        (hFinN0_prod_ne.image _))
    dsimp only [η_0]
    rw [← hEq]; exact hη_ij_pos ij.1 ij.2
  have hη0_le : ∀ i j : Fin n0, η_0 ≤ η_ij i j := fun i j =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
  -- Step 6: Uniform r_inU > 0 so closedBall (coord0 i p) r_inU ⊆ C0.U i for all p ∈ K_chart i
  have hrU_i_ex : ∀ i : Fin n0, ∃ ri > 0, ∀ p ∈ K_chart i, Metric.closedBall (coord0 i p) ri ⊆ C0.U i := by
    intro i
    by_cases hEmpty : (K_chart i).Nonempty
    · have hCompK : IsCompact (K_chart i) :=
        h4b1SkyModel_compact.of_isClosed_subset (hK_closed i) (Set.subset_univ _)
      have hImgComp : IsCompact (coord0 i '' K_chart i) :=
        hCompK.image_of_continuousOn ((hinCh0_open_cont i).2.mono fun _ hp => (hK_sub_valid i hp).1)
      have hImgSub : coord0 i '' K_chart i ⊆ C0.U i := by
        rintro _ ⟨p, hp, rfl⟩
        exact (hAtlas0.2.1 i (Q0_pt p).1).2 (hAtlas0.2.2.2.2.1 _ i (hK_sub_valid i hp).1)
      have hLocU : ∀ y ∈ coord0 i '' K_chart i, ∃ ε > 0, Metric.closedBall y (2 * ε) ⊆ C0.U i := by
        intro y hy
        obtain ⟨r, hr, hrSub⟩ := Metric.isOpen_iff.mp (hAtlas0.1 i) y (hImgSub hy)
        exact ⟨r / 3, by positivity, (Metric.closedBall_subset_ball (by linarith only [hr])).trans hrSub⟩
      choose ε_y hε_pos hε_sub using fun y : {y // y ∈ coord0 i '' K_chart i} => hLocU y.1 y.2
      obtain ⟨F, hFCov⟩ := hImgComp.elim_finite_subcover
        (fun y : {y // y ∈ coord0 i '' K_chart i} => Metric.ball y.1 (ε_y y))
        (fun _ => Metric.isOpen_ball)
        (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hε_pos ⟨y, hy⟩)⟩)
      have hFne : F.Nonempty := by
        obtain ⟨p0, hp0⟩ := hEmpty
        rcases Set.mem_iUnion₂.mp (hFCov ⟨p0, hp0, rfl⟩) with ⟨y, hyF, _⟩
        exact ⟨y, hyF⟩
      let ri : ℝ := (F.image ε_y).min' (hFne.image _)
      have hri_pos : 0 < ri := by
        have hmem : ri ∈ F.image ε_y := Finset.min'_mem _ _
        rcases Finset.mem_image.mp hmem with ⟨y, _, hEq⟩
        rw [← hEq]; exact hε_pos y
      refine ⟨ri, hri_pos, fun p hp w hw => ?_⟩
      rcases Set.mem_iUnion₂.mp (hFCov ⟨p, hp, rfl⟩) with ⟨y1, hy1F, hy1B⟩
      have hrile : ri ≤ ε_y y1 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hy1F)
      refine hε_sub y1 ?_
      rw [Metric.mem_closedBall]
      calc dist w y1.1 ≤ dist w (coord0 i p) + dist (coord0 i p) y1.1 := dist_triangle _ _ _
        _ ≤ ri + ε_y y1 := add_le_add hw hy1B.le
        _ ≤ 2 * ε_y y1 := by linarith only [hrile]
    · refine ⟨1, zero_lt_one, fun p hp => (hEmpty ⟨p, hp⟩).elim⟩
  choose rU_i hrU_i_pos hrU_i_prop using hrU_i_ex
  let r_inU : ℝ := (Finset.univ.image rU_i).min' (hFinN0_ne.image _)
  have hr_inU_pos : 0 < r_inU := by
    have hmem : r_inU ∈ Finset.univ.image rU_i := Finset.min'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨i, _, hEq⟩
    rw [← hEq]; exact hrU_i_pos i
  have hr_inU_le : ∀ i : Fin n0, r_inU ≤ rU_i i := fun i =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  -- Step 7: Global ball radius r_glob and finite ball cover of H4b1SkyModel
  let r_glob : ℝ := min (min r_star η_0) r_inU
  have hr_glob_pos : 0 < r_glob := lt_min (lt_min hr_star_pos hη0_pos) hr_inU_pos
  have hr_glob_star : r_glob ≤ r_star := (min_le_left _ _).trans (min_le_left _ _)
  have hr_glob_eta : r_glob ≤ η_0 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_glob_inU : r_glob ≤ r_inU := min_le_right _ _
  have hAnchor_i : ∀ m : H4b1SkyModel, ∃ i : Fin n0, m ∈ K_chart i := fun m =>
    Set.mem_iUnion.mp (hK_cov (Set.mem_univ m))
  choose i_anc hi_anc using hAnchor_i
  let O_anc : H4b1SkyModel → Set H4b1SkyModel := fun m =>
    {q ∈ inCh0 (i_anc m) | coord0 (i_anc m) q ∈ Metric.ball (coord0 (i_anc m) m) r_glob} ∩
      affDom (modPatch0 (i_anc m))
  have hOO_anc : ∀ m : H4b1SkyModel, IsOpen (O_anc m) := fun m =>
    (((hinCh0_open_cont (i_anc m)).2).isOpen_inter_preimage (hinCh0_open_cont (i_anc m)).1
      Metric.isOpen_ball).inter (hOaffDom (modPatch0 (i_anc m)))
  have hm_in_Oanc : ∀ m : H4b1SkyModel, m ∈ O_anc m := fun m =>
    ⟨⟨(hK_sub_valid _ (hi_anc m)).1, Metric.mem_ball_self hr_glob_pos⟩,
     (hK_sub_valid _ (hi_anc m)).2⟩
  obtain ⟨S_cov, hS_cov⟩ := h4b1SkyModel_compact.elim_finite_subcover O_anc hOO_anc
    (fun m _ => Set.mem_iUnion.mpr ⟨m, hm_in_Oanc m⟩)
  have hS_cov_ne : S_cov.Nonempty := by
    rcases Set.mem_iUnion₂.mp (hS_cov (Set.mem_univ (p1p1ToModel false false (0, 0)))) with ⟨m, hmS, _⟩
    exact ⟨m, hmS⟩
  let n1 : ℕ := S_cov.card
  have hn1_pos : 0 < n1 := Finset.card_pos.mpr hS_cov_ne
  let e1 : Fin n1 ≃ S_cov := (Fintype.equivFinOfCardEq (Fintype.card_coe S_cov)).symm
  let anchor : Fin n1 → H4b1SkyModel := fun a => (e1 a).1
  let ref : Fin n1 → Fin n0 := fun a => i_anc (anchor a)
  let center : Fin n1 → P9Pt := fun a => coord0 (ref a) (anchor a)
  let rad : Fin n1 → ℝ := fun _ => r_glob
  -- Step 8: Apply shared calibrated-affine pullback builder with ψ = id, ψInv = id, lam = 1!
  have hBallSubU : ∀ a : Fin n1, Metric.closedBall (center a) (rad a) ⊆ C0.U (ref a) := fun a =>
    (Metric.closedBall_subset_closedBall (hr_glob_inU.trans (hr_inU_le (ref a)))).trans
      (hrU_i_prop (ref a) (anchor a) (hi_anc (anchor a)))
  have hCov0_n1 : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ∃ a : Fin n1, AtlasInChart C0.O (C0.Q 0 ab1 ab2 z) (ref a) ∧
        atlasCoord C0.phi (C0.Q 0 ab1 ab2 z) (ref a) ∈ Metric.ball (center a) (rad a) := by
    intro ab1 ab2 z
    let m := p1p1ToModel ab1 ab2 z
    rcases Set.mem_iUnion₂.mp (hS_cov (Set.mem_univ m)) with ⟨m0, hm0S, hm0O⟩
    let a : Fin n1 := e1.symm ⟨m0, hm0S⟩
    have ha_anc : anchor a = m0 := by simp [anchor, a]
    have hSame := hQ0_same m ab1 ab2 z rfl
    have htr := h4b1_atlas_same_inChart hAtlas0 (h4b1_atlas_same_symm hAtlas0 hSame) hm0O.1.1
    refine ⟨a, ?_, ?_⟩
    · dsimp only [ref]; rw [ha_anc]; exact htr.1
    · dsimp only [center, rad, ref]; rw [ha_anc, htr.2]; exact hm0O.1.2
  obtain ⟨C1, h_to, h_from, W_cov, hU1_eq, hO1_eq, hphi1_eq, halpha1_eq, hc1_eq, ha1_eq,
    he01_eq, hbeta01_eq, hOW_cov, h0W_cov, hQ1_char, hC1, hDarb1, hto_base, hfrom_base,
    hComp_to, hComp_from, hGerm_00, hGerm_11⟩ :=
    h4b1_pullback_calibrated_affine hOsgood hKodSec C0 hC0 n1 hn1_pos ref
      (fun a => Metric.ball (center a) (rad a)) (fun a => Metric.ball (center a) (rad a))
      (fun _ y => y) (fun _ y => y) (fun _ _ => 1)
      (fun _ => Metric.isOpen_ball) (fun _ => Metric.isOpen_ball)
      (fun a => Metric.ball_subset_closedBall.trans (hBallSubU a))
      (fun _ _ _ => analyticAt_id) (fun _ _ _ => analyticAt_id) (fun _ _ _ => analyticAt_const)
      (fun _ _ hw => hw) (fun _ _ hy => hy)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun a w hw => ⟨one_ne_zero, fun v => by
        rw [fderiv_fun_id, ContinuousLinearMap.id_apply, one_mul]
        exact hDarb0 (ref a) w (Metric.ball_subset_closedBall.trans (hBallSubU a) hw) v⟩)
      hCov0_n1
  -- Step 9: Verify h4IsCalibratedAffineFiniteRefinement C0 C1 ref
  have hRef : h4IsCalibratedAffineFiniteRefinement C0 C1 ref := by
    refine ⟨fun a => by rw [hU1_eq]; exact Metric.ball_subset_closedBall.trans (hBallSubU a),
      fun a b w hw => by rw [hO1_eq] at hw; exact hw.2.1,
      fun a b w _ => ⟨by rw [hphi1_eq], by rw [hc1_eq]; simp, by rw [ha1_eq]; simp⟩,
      fun a y hy => by
        rw [halpha1_eq]
        ext v
        exact (hDarb0 (ref a) y (Metric.ball_subset_closedBall.trans (hBallSubU a) (by rwa [hU1_eq] at hy)) v).symm,
      ?_, he01_eq, hbeta01_eq⟩
    filter_upwards [hOW_cov.mem_nhds h0W_cov] with x hx ab1 ab2 z
    have hq := hQ1_char x hx ab1 ab2 z
    refine ⟨?_, ?_⟩
    · obtain ⟨a, ha⟩ := hq.1
      have ha0 := (hq.2.1 a).mp ha
      have hC := (hq.2.2 a ha).1
      exact ⟨a, ha, by rw [hC]; exact h4b1_atlas_same_symm hAtlas0 ⟨ha0.1, rfl⟩⟩
    · intro a ha
      have ha0 := (hq.2.1 a).mp ha
      have hC := hq.2.2 a ha
      exact ⟨by rw [hC.1]; exact h4b1_atlas_same_symm hAtlas0 ⟨ha0.1, rfl⟩, by simpa using hC.2⟩
  -- Step 10: Verify the closed-star ρ_req containment!
  have hClosedStar_prop : ∀ a : Fin n1,
      ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∀ b : Fin n1, (C1.O a b).Nonempty →
          AtlasInChart C0.O (C0.Q 0 ab1 ab2 z) (ref b) ∧
          Metric.closedBall (center b) (rad b) ⊆
            Metric.ball (atlasCoord C0.phi (C0.Q 0 ab1 ab2 z) (ref b))
              (ρ_req (ref b) (atlasCoord C0.phi (C0.Q 0 ab1 ab2 z) (ref b))) := by
    intro a
    obtain ⟨k, hanc_k⟩ := Set.mem_iUnion.mp (hCSRef.2.1 (Set.mem_univ (anchor a)))
    let y0 := y_cs k
    let ex := p1p1ToModel_surj y0
    let ab1 := ex.choose
    let ab2 := ex.choose_spec.choose
    let z := ex.choose_spec.choose_spec.choose
    have hy0_eq : p1p1ToModel ab1 ab2 z = y0 := ex.choose_spec.choose_spec.choose_spec
    have hSameY0 := hQ0_same y0 ab1 ab2 z hy0_eq
    refine ⟨ab1, ab2, z, fun b ⟨w, hw⟩ => ?_⟩
    rw [hO1_eq] at hw
    -- By 5D Hausdorff separation, dist (anchor a) (anchor b) < δ_0 ≤ δ_k
    have hdist_lt : dist (anchor a) (anchor b) < δ_0 := by
      by_contra hge
      push Not at hge
      have hηle := hr_glob_eta.trans (hη0_le (ref a) (ref b))
      exact hη_ij_prop (ref a) (ref b) (anchor a) (anchor b) (hi_anc (anchor a)) (hi_anc (anchor b))
        hge ⟨w, Metric.ball_subset_ball hηle hw.1, hw.2.1, Metric.ball_subset_ball hηle hw.2.2⟩
    have hb_star : anchor b ∈ h4ClosedStar W_cs k :=
      hδ_k_prop k (anchor a) (subset_closure hanc_k) (anchor b) (hdist_lt.trans_le (hδ0_le k))
    have hb_nbhd : anchor b ∈ V_nbhd y0 := hy_cs_sub k hb_star
    have hy0_Kb : y0 ∈ K_chart (ref b) := by
      by_contra hnot
      exact hb_nbhd.2 (Set.mem_iUnion.mpr ⟨⟨ref b, hnot⟩, hi_anc (anchor b)⟩)
    have hb_par := Set.mem_iInter.mp hb_nbhd.1 ⟨ref b, hy0_Kb⟩
    have hy0_in_b : AtlasInChart C0.O (Q0_pt y0) (ref b) := (hK_sub_valid (ref b) hy0_Kb).1
    have htr_y0 := h4b1_atlas_same_inChart hAtlas0 (h4b1_atlas_same_symm hAtlas0 hSameY0) hy0_in_b
    have hcoord_eq : atlasCoord C0.phi (C0.Q 0 ab1 ab2 z) (ref b) = coord0 (ref b) y0 := htr_y0.2
    refine ⟨htr_y0.1, fun u hu => ?_⟩
    rw [hcoord_eq, Metric.mem_ball]
    have h1 : dist u (center b) ≤ r_glob := hu
    have h2 : dist (center b) (coord0 (ref b) y0) < r_safe y0 / 2 := hb_par.2
    have h3 : r_glob ≤ r_safe y0 / 2 := hr_glob_star.trans (hr_star_le k)
    have h4 : r_safe y0 ≤ ρ_req (ref b) (coord0 (ref b) y0) / 2 := hr_safe_le y0 (ref b) hy0_Kb
    have hpos : 0 < ρ_req (ref b) (coord0 (ref b) y0) := hρ_pos_m (ref b) y0 hy0_in_b
    calc dist u (coord0 (ref b) y0) ≤ dist u (center b) + dist (center b) (coord0 (ref b) y0) :=
          dist_triangle _ _ _
      _ < r_glob + r_safe y0 / 2 := add_lt_add_of_le_of_lt h1 h2
      _ ≤ r_safe y0 := by linarith only [h3]
      _ < ρ_req (ref b) (coord0 (ref b) y0) := by linarith only [h4, hpos]
  -- Step 11: Tube lemma on {0} × H4b1SkyModel for W_sky1 preserving Option-A sky cover!
  have hAtlas1 := hC1.1.1
  obtain ⟨W_hol1, hW_hol1_nhds, hQ_hol1⟩ := hC1.1.2.2.1
  obtain ⟨W_int, hW_int_sub, hOW_int, h0W_int⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hOW_cov.mem_nhds h0W_cov) (Filter.inter_mem hW0_nhds hW_hol1_nhds))
  have hHol1 : ∀ a b, IsAtlasHolOn C1.O C1.phi (W_int ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => C1.Q y.1 a b y.2) := fun a b y hy =>
    hQ_hol1 a b y ⟨(hW_int_sub hy.1).2.2, hy.2⟩
  let D_a : Fin n1 → Set (MPt × H4b1SkyModel) := fun a =>
    let τ := modPatch0 (ref a)
    {p | (p.1 ∈ W_int ∧ p.2 ∈ affDom τ) ∧
      AtlasInChart C1.O (C1.Q p.1 τ.1 τ.2 (affCoord τ p.2)) a}
  have hOD_a : ∀ a : Fin n1, IsOpen (D_a a) := by
    intro a
    let τ := modPatch0 (ref a)
    obtain ⟨hOD, _⟩ := h4b1_sky_coord_open_analytic hOsgood hAtlas1 hOW_int hHol1 τ.1 τ.2 a
    have hMapCont : ContinuousOn (fun p : MPt × H4b1SkyModel => (p.1, affCoord τ p.2))
        (W_int ×ˢ affDom τ) :=
      continuousOn_fst.prodMk ((haffCoord_cont τ).comp continuousOn_snd fun _ hp => hp.2)
    have hPre := hMapCont.isOpen_inter_preimage (hOW_int.prod (hOaffDom τ)) hOD
    have heq : D_a a = (W_int ×ˢ affDom τ) ∩ (fun p : MPt × H4b1SkyModel => (p.1, affCoord τ p.2)) ⁻¹'
        {q | q.1 ∈ W_int ∧ AtlasInChart C1.O (C1.Q q.1 τ.1 τ.2 q.2) a} := by
      ext p; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h1, h3⟩
      · rintro ⟨⟨h1, h2⟩, _, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    rw [heq]; exact hPre
  have hTubeSub : ({(0 : MPt)} ×ˢ (Set.univ : Set H4b1SkyModel)) ⊆ ⋃ a : Fin n1, D_a a := by
    rintro ⟨x, m⟩ ⟨hx0, _⟩
    rw [Set.mem_singleton_iff] at hx0; subst hx0
    rcases Set.mem_iUnion₂.mp (hS_cov (Set.mem_univ m)) with ⟨m0, hm0S, hm0O⟩
    let a : Fin n1 := e1.symm ⟨m0, hm0S⟩
    have ha_anc : anchor a = m0 := by simp [anchor, a]
    let τ := modPatch0 (ref a)
    have hmAff : m ∈ affDom τ := by
      dsimp only [τ, ref]; rw [ha_anc]; exact hm0O.2
    have hSame := hQ0_same m τ.1 τ.2 (affCoord τ m) (haffCoord_inv τ m hmAff)
    have hm_in_ref : AtlasInChart C0.O (Q0_pt m) (ref a) := by
      dsimp only [ref]; rw [ha_anc]; exact hm0O.1.1
    have htr := h4b1_atlas_same_inChart hAtlas0 (h4b1_atlas_same_symm hAtlas0 hSame) hm_in_ref
    refine Set.mem_iUnion.mpr ⟨a, ⟨h0W_int, hmAff⟩, ?_⟩
    exact ((hQ1_char 0 h0W_cov τ.1 τ.2 (affCoord τ m)).2.1 a).mpr
      ⟨htr.1, by rw [htr.2]; dsimp only [center, rad, ref]; rw [ha_anc]; exact hm0O.1.2⟩
  obtain ⟨W_1, V_1, hOW_1, _, h0W_1, hUnivSub, hProdSub⟩ :=
    generalized_tube_lemma isCompact_singleton h4b1SkyModel_compact (isOpen_iUnion hOD_a) hTubeSub
  let W_sky1 : Set MPt := W_1 ∩ W_int
  have hOW_sky1 : IsOpen W_sky1 := hOW_1.inter hOW_int
  have h0W_sky1 : (0 : MPt) ∈ W_sky1 := ⟨h0W_1 (Set.mem_singleton _), h0W_int⟩
  refine ⟨n1, C1, ref, center, rad, h_to, h_from, W_sky1,
    hC1, hDarb1, hRef, fun a => ⟨hr_glob_pos, by rw [hU1_eq], hBallSubU a⟩,
    hClosedStar_prop, hto_base, hfrom_base, hComp_to, hComp_from, hGerm_00, hGerm_11,
    hOW_sky1.mem_nhds h0W_sky1, hOW_sky1, fun _ hx => (hW_int_sub hx.2).2.1, ?_⟩
  intro x hx ab1 ab2 z
  let m := p1p1ToModel ab1 ab2 z
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hProdSub (show (x, m) ∈ W_1 ×ˢ V_1 from ⟨hx.1, hUnivSub (Set.mem_univ m)⟩))
  let τ := modPatch0 (ref a)
  have hmAff : m ∈ affDom τ := ha.1.2
  have hCond := (haffDom_iff ab1 ab2 z τ).mp hmAff
  have hCoordEq := haffCoord_p1p1 ab1 ab2 z τ hmAff
  refine ⟨a, hCond.1, hCond.2, ?_⟩
  dsimp only [D_a, m, affCoord] at ha
  dsimp only [τ, affCoord] at hCoordEq
  rw [← hCoordEq]
  exact ha.2

/-- Proof of Appendix H.4 Block B1 (`T_h_4b1_darboux_refinement_v2`). -/
theorem S_h_4b1_darboux_refinement_v2_v1
    (hH4a : T_h_4a_closed_star_and_contracts_v1)
    (hCpxFlow : T_6_1_uniform_complex_flow_v1)
    (hFlowUniq : T_4_1_flow_uniqueness)
    (hOsgood : T_holo_osgood)
    (hKodSec : T_4_3_kodaira_line_section)
    (hO11 : T_p1p1_section_O11) :
    T_h_4b1_darboux_refinement_v2 :=
  ⟨fun U y0 α hOU hy0 hαAn hα0 hNondeg =>
      h4b1_part1_darboux hCpxFlow hFlowUniq U y0 α hOU hy0 hαAn hα0 hNondeg,
   fun Lam ι C hC hDarb =>
      h4b1_part2_sky_straightening hCpxFlow hFlowUniq hOsgood Lam ι C hC hDarb,
   fun Lam ι C hC =>
      h4b1_part3a_initial_darboux_and_skyFrame hCpxFlow hFlowUniq hOsgood hKodSec hO11 Lam ι C hC,
   fun Lam n0 C0 modPatch0 W_sky0 ρ_req hC0 hDarb0 hW0 hOW0 hCov0 hρ =>
      h4b1_part3b_closed_star_refinement hH4a hOsgood hKodSec Lam n0 C0 modPatch0 W_sky0 ρ_req
        hC0 hDarb0 hW0 hOW0 hCov0 hρ⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
