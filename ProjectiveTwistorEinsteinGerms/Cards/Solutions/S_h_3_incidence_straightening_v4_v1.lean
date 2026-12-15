module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_incidence_straightening_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_uniform_complex_flow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_flow_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood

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

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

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

private def finProj {m : ℕ} (i : Fin m) : (Fin m → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i

@[simp]
private lemma finProj_apply {m : ℕ} (i : Fin m) (v : Fin m → ℂ) :
    finProj i v = v i := rfl

private abbrev p9Proj (i : Fin 5) : P9Pt →L[ℂ] ℂ := finProj i

private def p81ContactFormCLM (x : P9Pt) : P9Pt →L[ℂ] ℂ :=
  p9Proj 0 + x 2 • p9Proj 1 + x 3 • p9Proj 4

@[simp]
private lemma p81ContactFormCLM_apply (x v : P9Pt) :
    p81ContactFormCLM x v = p81ContactForm x v := by
  simp [p81ContactFormCLM, p81ContactForm]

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

private def h4b1MoserAlphaT {Q : Type} (α1 : Q × P9Pt → (P9Pt →L[ℂ] ℂ))
    (p : Q × ℂ × P9Pt) : P9Pt →L[ℂ] ℂ :=
  (1 - p.2.1) • p81ContactFormCLM p.2.2 + p.2.1 • α1 (p.1, p.2.2)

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

private def h4b1EmbedQ (q : H3ModQ) : P9Pt := ![0, q 0, 0, 0, q 1]

private lemma h4b1EmbedQ_zero : (0 : P9Pt) = h4b1EmbedQ 0 := by
  ext m; fin_cases m <;> rfl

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
    (ι : Type) (C : CalibratedAffineTuple ι)
    (hC : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q) (hDarb : h4IsDarbouxCalibratedAffine C) :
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
  have hAtlas := hC.1
  obtain ⟨W_hol, hW_hol_nhds, hQ_hol⟩ := hC.2.2.1
  have hSky_ev := hC.2.2.2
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

theorem S_h_3_incidence_straightening_v4_v1 (h1 : T_6_1_uniform_complex_flow_v1) (h2 : T_4_1_flow_uniqueness) (h3 : T_holo_osgood) :
    T_h_3_incidence_straightening_v4 := h4b1_part2_sky_straightening h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards

end
