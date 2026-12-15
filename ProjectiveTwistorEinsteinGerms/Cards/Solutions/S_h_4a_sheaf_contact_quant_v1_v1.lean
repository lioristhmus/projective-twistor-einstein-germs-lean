module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_sheaf_contact_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_analytic_transport_and_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_2_contact_factor_v1
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticRadialLift
import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Appendix H.4 Block A2: Sheaf-Local Contact Quantization Engine and Normalized Unitary
Gluing (`S_h_4a_sheaf_contact_quant_v1_v1`)

Proves `T_h_4a_sheaf_contact_quant_v1` in Stage 1 from `T_f_1`, `T_f_4`, `T_f_6`, `T_f_8`, and
`T_h_2_contact_factor_v1`:

1. **Part (1)**: Factors any holomorphic Darboux contact family `(Phi, PhiInv, c)` via
   `T_h_2_contact_factor_v1`, builds the contact tube flow and reverse flow via `T_f_6` Clause (3),
   constructs genuine sheaf-local quantizations `(k μ, kInv μ)` on ALL conic open sub-pairs
   `(V_src, V_tgt)` simultaneously via stalkwise linear extension + `T_f_4` Clause (6a) + `T_f_6`
   Clause (4), upgrades the global two-sided inverse (`T_f_4` Clause 6e) to arbitrary conic open
   sub-pairs via multivariate Hadamard decomposition and vanishing-order filtration, and tightens
   the contact translation radii so `r_src ≤ r0` and `r_tgt ≤ r0`.
2. **Part (2)**: Directly applies `T_f_8` Clause (7) (Gevrey-1 analytic-sheaf companion) to
   `ψ μ := φ2 μ ∘ φ1Inv μ`, establishing existence, joint holomorphy, uniform Gevrey-1 bounds,
   sheaf-local conjugation on all conic open sub-pairs, and uniqueness of the normalized unitary
   intertwiner `P`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### 1. Basic Analytic, Conic, Contact-Symplectization, and Symbol Helpers -/

private lemma h4s_analyticAt_prod {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {a : E} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (fun x => (f x, g x)) a :=
  hf.prod hg

private lemma h4s_ana_snd_fst {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    (p : A × B × C) : AnalyticAt ℂ (fun z : A × B × C => z.2.1) p :=
  analyticAt_fst.comp analyticAt_snd

private lemma h4s_ana_snd_snd {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup C] [NormedSpace ℂ C]
    (p : A × B × C) : AnalyticAt ℂ (fun z : A × B × C => z.2.2) p :=
  analyticAt_snd.comp analyticAt_snd

private lemma h4s_analyticAt_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {ι : Type*} (s : Finset ι)
    (f : ι → E → F) (a : E) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) a) :
    AnalyticAt ℂ (fun x => ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const (𝕜 := ℂ) (v := (0 : F)) (x := a))
  | insert i s hi ih =>
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x :=
      funext fun x => Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma h4s_analyticAt_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 : E → ℂ} {a : E} (h0 : AnalyticAt ℂ f0 a) (h1 : AnalyticAt ℂ f1 a) :
    AnalyticAt ℂ (fun x => (![f0 x, f1 x] : Fin 2 → ℂ)) a := by
  have heq : (fun x => (![f0 x, f1 x] : Fin 2 → ℂ)) =
      fun x => f0 x • Pi.single (0 : Fin 2) (1 : ℂ) + f1 x • Pi.single (1 : Fin 2) (1 : ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]; exact (h0.smul analyticAt_const).add (h1.smul analyticAt_const)

private lemma h4s_analyticAt_pi2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → Fin 2 → ℂ} {a : E} (h0 : AnalyticAt ℂ (fun x => f x 0) a)
    (h1 : AnalyticAt ℂ (fun x => f x 1) a) : AnalyticAt ℂ f a := by
  have heq : f = fun x => (![f x 0, f x 1] : Fin 2 → ℂ) := by
    funext x i; fin_cases i <;> rfl
  rw [heq]; exact h4s_analyticAt_fin2 h0 h1

private lemma h4s_analyticAt_fin3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 f2 : E → ℂ} {a : E} (h0 : AnalyticAt ℂ f0 a) (h1 : AnalyticAt ℂ f1 a)
    (h2 : AnalyticAt ℂ f2 a) :
    AnalyticAt ℂ (fun x => (![f0 x, f1 x, f2 x] : Fin 3 → ℂ)) a := by
  have heq : (fun x => (![f0 x, f1 x, f2 x] : Fin 3 → ℂ)) =
      fun x => (f0 x • Pi.single (0 : Fin 3) (1 : ℂ) + f1 x • Pi.single (1 : Fin 3) (1 : ℂ)) +
        f2 x • Pi.single (2 : Fin 3) (1 : ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]; exact ((h0.smul analyticAt_const).add (h1.smul analyticAt_const)).add (h2.smul analyticAt_const)

private lemma h4s_analyticAt_fin5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 f2 f3 f4 : E → ℂ} {a : E}
    (h0 : AnalyticAt ℂ f0 a) (h1 : AnalyticAt ℂ f1 a) (h2 : AnalyticAt ℂ f2 a)
    (h3 : AnalyticAt ℂ f3 a) (h4 : AnalyticAt ℂ f4 a) :
    AnalyticAt ℂ (fun x => (![f0 x, f1 x, f2 x, f3 x, f4 x] : Fin 5 → ℂ)) a := by
  have heq : (fun x => (![f0 x, f1 x, f2 x, f3 x, f4 x] : Fin 5 → ℂ)) =
      fun x => (((f0 x • Pi.single (0 : Fin 5) (1 : ℂ) + f1 x • Pi.single (1 : Fin 5) (1 : ℂ)) +
        f2 x • Pi.single (2 : Fin 5) (1 : ℂ)) + f3 x • Pi.single (3 : Fin 5) (1 : ℂ)) +
        f4 x • Pi.single (4 : Fin 5) (1 : ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]
  exact ((((h0.smul analyticAt_const).add (h1.smul analyticAt_const)).add
    (h2.smul analyticAt_const)).add (h3.smul analyticAt_const)).add (h4.smul analyticAt_const)

private lemma h4s_contactPt_coords_ana {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → H2ContactPt} {a : E} (hf : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (fun x => (f x).1) a ∧
    AnalyticAt ℂ (fun x => (f x).2.1 0) a ∧
    AnalyticAt ℂ (fun x => (f x).2.1 1) a ∧
    AnalyticAt ℂ (fun x => (f x).2.2 0) a ∧
    AnalyticAt ℂ (fun x => (f x).2.2 1) a :=
  ⟨((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).analyticAt (f a)).comp hf,
   ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp
       (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
     (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt (f a)).comp hf,
   ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp
       (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
     (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt (f a)).comp hf,
   ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp
       (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
     (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt (f a)).comp hf,
   ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp
       (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
     (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt (f a)).comp hf⟩

private lemma h4s_mat_det_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → Matrix (Fin 4) (Fin 4) ℂ} {a : E}
    (hF : ∀ i j : Fin 4, AnalyticAt ℂ (fun x => F x i j) a) :
    AnalyticAt ℂ (fun x => (F x).det) a := by
  have heq : (fun x => (F x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 4, F x (σ i) i := by
    funext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine h4s_analyticAt_sum _ _ _ fun σ _ => analyticAt_const.mul ?_
  have hprod : (fun x => ∏ i : Fin 4, F x (σ i) i) =
      fun x => ((F x (σ 0) 0 * F x (σ 1) 1) * F x (σ 2) 2) * F x (σ 3) 3 := by
    funext x; simp [Fin.prod_univ_four, mul_assoc]
  rw [hprod]; exact (((hF _ 0).mul (hF _ 1)).mul (hF _ 2)).mul (hF _ 3)

private lemma h4s_mat_inv_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → Matrix (Fin 4) (Fin 4) ℂ} {a : E}
    (hF : ∀ i j : Fin 4, AnalyticAt ℂ (fun x => F x i j) a) (hdet : (F a).det ≠ 0) :
    ∀ i j : Fin 4, AnalyticAt ℂ (fun x => (F x)⁻¹ i j) a := by
  intro i j
  have heq : (fun x => (F x)⁻¹ i j) =
      fun x => ((F x).det)⁻¹ * ((F x).updateRow j (Pi.single (M := fun _ : Fin 4 => ℂ) i (1 : ℂ))).det := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]
  rw [heq]
  refine ((h4s_mat_det_analytic hF).inv hdet).mul (h4s_mat_det_analytic fun r c => ?_)
  by_cases hr : r = j
  · subst hr
    have : (fun x => (F x).updateRow r (Pi.single (M := fun _ : Fin 4 => ℂ) i (1 : ℂ)) r c) =
        fun _ => Pi.single (M := fun _ : Fin 4 => ℂ) i (1 : ℂ) c := by
      funext x; simp
    rw [this]; exact analyticAt_const
  · have : (fun x => (F x).updateRow j (Pi.single (M := fun _ : Fin 4 => ℂ) i (1 : ℂ)) r c) =
        fun x => F x r c := by
      funext x; simp [Matrix.updateRow_ne hr]
    rw [this]; exact hF r c

private lemma h4s_mat4_ana {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L : E → Matrix (Fin 4) (Fin 4) ℂ} {p : E} (hL : ∀ i j : Fin 4, AnalyticAt ℂ (fun z => L z i j) p) :
    AnalyticAt ℂ (fun z => fun i j : Fin 4 => L z i j) p := by
  have heq : (fun z => fun r s : Fin 4 => L z r s) =
      fun z => ∑ i : Fin 4, ∑ j : Fin 4, L z i j • (fun r s : Fin 4 => if r = i ∧ s = j then (1 : ℂ) else 0) := by
    funext z r s; fin_cases r <;> fin_cases s <;> simp [Fin.sum_univ_four]
  have hsum4 : ∀ (f : Fin 4 → E → (Fin 4 → Fin 4 → ℂ)), (∀ k, AnalyticAt ℂ (f k) p) →
      AnalyticAt ℂ (fun z => ∑ k : Fin 4, f k z) p := fun f hf => by
    rw [show (fun z => ∑ k : Fin 4, f k z) = fun z => ((f 0 z + f 1 z) + f 2 z) + f 3 z from
      funext fun z => by simp [Fin.sum_univ_four]]
    exact (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)
  rw [heq]; exact hsum4 _ fun i => hsum4 _ fun j => (hL i j).smul analyticAt_const

private lemma h4s_hasFDerivAt_mk_right {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (x : E) (y : F) :
    HasFDerivAt (fun w : F => (x, w)) (ContinuousLinearMap.inr ℂ E F) y :=
  (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)

private lemma h4s_fderiv_mk_right {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E × F → G} {x : E} {y : F} (hf : DifferentiableAt ℂ f (x, y)) (v : F) :
    fderiv ℂ (fun w => f (x, w)) y v = fderiv ℂ f (x, y) (0, v) := by
  have h := (hf.hasFDerivAt.comp y (h4s_hasFDerivAt_mk_right x y)).fderiv
  exact congrArg (fun L : F →L[ℂ] G => L v) h

private lemma h4s_hasDerivAt_mk_left_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {f : ℂ × F → G} {t : ℂ} {y : F}
    (hf : DifferentiableAt ℂ f (t, y)) :
    HasDerivAt (fun τ : ℂ => f (τ, y)) (fderiv ℂ f (t, y) (1, 0)) t := by
  have h1 : HasDerivAt (fun τ : ℂ => (τ, y)) ((1 : ℂ), (0 : F)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  exact hf.hasFDerivAt.comp_hasDerivAt t h1

private lemma h4s_hasDerivAt_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E} {g : ℂ → F} {t : ℂ} {f' : E} {g' : F}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun τ => (f τ, g τ)) (f', g') t :=
  hf.prodMk hg

private lemma h4s_hasDerivAt_fin3 {f : ℂ → Fin 3 → ℂ} {d : Fin 3 → ℂ} {t : ℂ}
    (h : ∀ i : Fin 3, HasDerivAt (fun τ => f τ i) (d i) t) :
    HasDerivAt f d t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  refine (hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt).congr_fderiv ?_
  ext c; simp

private lemma h4s_fderiv_F1PhasePt_expand {f : F1PhasePt → ℂ} {q v : F1PhasePt} :
    fderiv ℂ f q v = ∑ i : Fin 3, (v.1 i * f1DY i f q + v.2 i * f1DP i f q) := by
  have hv : v = ∑ i : Fin 3, (v.1 i • (Pi.single i 1, (0 : F1Coord)) +
      v.2 i • ((0 : F1Coord), Pi.single i 1)) := by
    apply Prod.ext
    · funext j; simp [Fin.sum_univ_three]; fin_cases j <;> simp
    · funext j; simp [Fin.sum_univ_three]; fin_cases j <;> simp
  conv_lhs => rw [hv]
  simp only [map_sum, map_add, map_smul, smul_eq_mul, f1DY, f1DP]

private lemma h4s_toSymp_fromSymp (u : Fin 4 → ℂ) : h2ToSymp (h2FromSymp u) = u := by
  funext i; fin_cases i <;> rfl

private lemma h4s_fromSymp_toSymp (w : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    h2FromSymp (h2ToSymp w) = w := by
  apply Prod.ext <;> (funext i; fin_cases i <;> rfl)

private lemma h4s_weightDil_ana (s : ℂ) (x : H2ContactPt) :
    AnalyticAt ℂ (fun p : ℂ × H2ContactPt => h2WeightDil p.1 p.2) (s, x) := by
  obtain ⟨hz, hq0, hq1, hp0, hp1⟩ := h4s_contactPt_coords_ana (analyticAt_snd (𝕜 := ℂ) (p := (s, x)))
  have hs : AnalyticAt ℂ (fun p : ℂ × H2ContactPt => p.1) (s, x) := analyticAt_fst
  exact h4s_analyticAt_prod ((hs.pow 2).mul hz)
    (h4s_analyticAt_prod (h4s_analyticAt_pi2 (hs.mul hq0) (hs.mul hq1))
      (h4s_analyticAt_pi2 (hs.mul hp0) (hs.mul hp1)))

private lemma h4s_weightDil_lin (s : ℂ) :
    ∃ D : H2ContactPt →L[ℂ] H2ContactPt, ∀ x : H2ContactPt, D x = h2WeightDil s x := by
  refine ⟨({ toFun := h2WeightDil s
             map_add' := fun x y => Prod.ext (by simp [h2WeightDil]; ring)
               (Prod.ext (funext fun _ => by simp [h2WeightDil]; ring)
                 (funext fun _ => by simp [h2WeightDil]; ring))
             map_smul' := fun c x => Prod.ext (by simp [h2WeightDil]; ring)
               (Prod.ext (funext fun _ => by simp [h2WeightDil]; ring)
                 (funext fun _ => by simp [h2WeightDil]; ring)) } :
    H2ContactPt →ₗ[ℂ] H2ContactPt).toContinuousLinearMap, fun _ => rfl⟩

private lemma h4s_weightDil_norm_le (s : ℂ) (x : H2ContactPt) :
    ‖h2WeightDil s x‖ ≤ max (‖s‖ ^ 2) ‖s‖ * ‖x‖ := by
  have hm : 0 ≤ max (‖s‖ ^ 2) ‖s‖ := le_trans (norm_nonneg s) (le_max_right _ _)
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le ?_ (max_le ?_ ?_)
  · change ‖s ^ 2 * x.1‖ ≤ _
    rw [norm_mul, norm_pow]
    exact mul_le_mul (le_max_left _ _) (norm_fst_le x) (norm_nonneg _) hm
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg hm (norm_nonneg x))]; intro i
    change ‖s * x.2.1 i‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (le_max_right _ _)
      ((norm_le_pi_norm x.2.1 i).trans ((norm_fst_le x.2).trans (norm_snd_le x))) (norm_nonneg _) hm
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg hm (norm_nonneg x))]; intro i
    change ‖s * x.2.2 i‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (le_max_right _ _)
      ((norm_le_pi_norm x.2.2 i).trans ((norm_snd_le x.2).trans (norm_snd_le x))) (norm_nonneg _) hm

private lemma h4s_weightedLeading_ana_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {lam : E → ℂ} {L : E → Matrix (Fin 4) (Fin 4) ℂ} {g : E → H2ContactPt} {a : E}
    (hlam : AnalyticAt ℂ lam a) (hL : ∀ i j : Fin 4, AnalyticAt ℂ (fun x => L x i j) a)
    (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (fun x => h2WeightedLeading (lam x) (L x) (g x)) a := by
  obtain ⟨hz, hq0, hq1, hp0, hp1⟩ := h4s_contactPt_coords_ana hg
  have hu : ∀ j : Fin 4, AnalyticAt ℂ (fun x => h2ToSymp (g x).2 j) a := fun j => by
    fin_cases j; exacts [hq0, hq1, hp0, hp1]
  have hmul : ∀ i : Fin 4, AnalyticAt ℂ (fun x => (L x).mulVec (h2ToSymp (g x).2) i) a := fun i => by
    rw [show (fun x => (L x).mulVec (h2ToSymp (g x).2) i) =
        fun x => ∑ j : Fin 4, L x i j * h2ToSymp (g x).2 j from
      funext fun x => by simp [Matrix.mulVec, dotProduct]]
    exact h4s_analyticAt_sum _ _ _ fun j _ => (hL i j).mul (hu j)
  have hQ : AnalyticAt ℂ (fun x => h2LeadingQuad (lam x) (L x) (h2ToSymp (g x).2)) a :=
    (analyticAt_const (v := (1 / 2 : ℂ))).mul ((hlam.mul (((hu 2).mul (hu 0)).add ((hu 3).mul (hu 1)))).sub
      (((hmul 2).mul (hmul 0)).add ((hmul 3).mul (hmul 1))))
  exact h4s_analyticAt_prod ((hlam.mul hz).add hQ)
    (h4s_analyticAt_prod (h4s_analyticAt_fin2 (hmul 0) (hmul 1)) (h4s_analyticAt_fin2 (hmul 2) (hmul 3)))

private lemma h4s_contactTrans_ana_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {b f : E → H2ContactPt} {a : E} (hb : AnalyticAt ℂ b a) (hf : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (fun x => h2ContactTrans (b x) (f x)) a := by
  obtain ⟨b1, bq0, bq1, bp0, bp1⟩ := h4s_contactPt_coords_ana hb
  obtain ⟨f1, fq0, fq1, fp0, fp1⟩ := h4s_contactPt_coords_ana hf
  exact h4s_analyticAt_prod ((f1.add b1).sub ((bp0.mul fq0).add (bp1.mul fq1)))
    (h4s_analyticAt_prod (h4s_analyticAt_pi2 (fq0.add bq0) (fq1.add bq1))
      (h4s_analyticAt_pi2 (fp0.add bp0) (fp1.add bp1)))

private lemma h4s_contactTransPhase_ana_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {b : E → H2ContactPt} {q : E → F1PhasePt} {a : E}
    (hb : AnalyticAt ℂ b a) (hq : AnalyticAt ℂ q a) :
    AnalyticAt ℂ (fun x => h2ContactTransPhase (b x) (q x)) a := by
  obtain ⟨b1, bq0, bq1, bp0, bp1⟩ := h4s_contactPt_coords_ana hb
  have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun x => (q x).1 i) a := fun i =>
    (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt _).comp hq
  have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun x => (q x).2 i) a := fun i =>
    (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _).comp hq
  exact h4s_analyticAt_prod
    (h4s_analyticAt_fin3 (((hy 0).add b1).sub ((bp0.mul (hy 1)).add (bp1.mul (hy 2))))
      ((hy 1).add bq0) ((hy 2).add bq1))
    (h4s_analyticAt_fin3 (hp 0) ((hp 1).add (bp0.mul (hp 0))) ((hp 2).add (bp1.mul (hp 0))))

private lemma h4s_p9ToH2Pt_h2ToP9Pt (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> (funext i; fin_cases i <;> rfl)

private lemma h4s_h2ToP9Pt_p9ToH2Pt (x : P9Pt) : h2ToP9Pt (p9ToH2Pt x) = x := by
  funext i; fin_cases i <;> rfl

private lemma h4s_phaseToContact_contactToPhase (x : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4s_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  have h0 : q.2 0 ≠ 0 := hq
  apply Prod.ext
  · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact]
  · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ h0]

private lemma h4s_phaseToContact_scale (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private lemma h4s_pi_ana {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    AnalyticAt ℂ (fun w : F1PhasePt => p9ToH2Pt (f1PhaseToContact w)) q := by
  have h0 : q.2 0 ≠ 0 := hq
  have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.1 i) q := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.2 i) q := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  exact h4s_analyticAt_prod (hy 0)
    (h4s_analyticAt_prod (h4s_analyticAt_fin2 (hy 1) (hy 2))
      (h4s_analyticAt_fin2 ((hp 1).div (hp 0) h0) ((hp 2).div (hp 0) h0)))

private lemma h4s_conicTube_basics (a0 : H2ContactPt) (r : ℝ) :
    IsOpen (h2ConicTube a0 r) ∧ f1IsConic (h2ConicTube a0 r) ∧ h2ConicTube a0 r ⊆ f1ConicSector := by
  have hOsec : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  refine ⟨?_, ?_, fun q hq => hq.1⟩
  · rw [Metric.isOpen_iff]; intro q hq
    have hcont : ContinuousAt (fun w : F1PhasePt => ‖p9ToH2Pt (f1PhaseToContact w) - a0‖) q :=
      ((h4s_pi_ana hq.1).continuousAt.sub continuousAt_const).norm
    exact Metric.mem_nhds_iff.mp (Filter.inter_mem (hOsec.mem_nhds hq.1)
      (hcont.preimage_mem_nhds ((isOpen_gt' r).mem_nhds hq.2)))
  · intro q hq c hc
    exact ⟨mul_ne_zero hc hq.1, by
      show ‖p9ToH2Pt (f1PhaseToContact (q.1, c • q.2)) - a0‖ < r
      rw [h4s_phaseToContact_scale q hc]; exact hq.2⟩

private lemma h4s_contactSymplect_pi (φ : H2ContactPt → H2ContactPt) (c : H2ContactPt → ℂ)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc : c (p9ToH2Pt (f1PhaseToContact q)) ≠ 0) :
    let Φq := f1ContactSymplect (fun y => h2ToP9Pt (φ (p9ToH2Pt y))) (fun y => c (p9ToH2Pt y)) q
    Φq ∈ f1ConicSector ∧
    p9ToH2Pt (f1PhaseToContact Φq) = φ (p9ToH2Pt (f1PhaseToContact q)) ∧
    Φq.2 0 = (c (p9ToH2Pt (f1PhaseToContact q)))⁻¹ * q.2 0 := by
  dsimp only
  have ht : (c (p9ToH2Pt (f1PhaseToContact q)))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hq
  exact ⟨ht, by simp only [f1ContactSymplect, h4s_phaseToContact_contactToPhase _ ht, h4s_p9ToH2Pt_h2ToP9Pt],
    by simp [f1ContactSymplect, f1ContactToPhase]⟩

private lemma h4s_contactSymplect_comp
    (φ1 φ2 : H2ContactPt → H2ContactPt) (c1 c2 : H2ContactPt → ℂ)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc2 : c2 (p9ToH2Pt (f1PhaseToContact q)) ≠ 0) :
    f1ContactSymplect (fun y => h2ToP9Pt (φ1 (p9ToH2Pt y))) (fun y => c1 (p9ToH2Pt y))
      (f1ContactSymplect (fun y => h2ToP9Pt (φ2 (p9ToH2Pt y))) (fun y => c2 (p9ToH2Pt y)) q) =
    f1ContactSymplect (fun y => h2ToP9Pt (φ1 (φ2 (p9ToH2Pt y))))
      (fun y => c1 (φ2 (p9ToH2Pt y)) * c2 (p9ToH2Pt y)) q := by
  have hpi := h4s_contactSymplect_pi φ2 c2 hq hc2
  simp only [f1ContactSymplect] at hpi ⊢
  rw [hpi.2.1, hpi.2.2]; congr 1; rw [mul_inv_rev]; ring

private lemma h4s_contactTransPhase_eq_symplect (a : H2ContactPt) {q : F1PhasePt}
    (hq : q ∈ f1ConicSector) :
    h2ContactTransPhase a q =
      f1ContactSymplect (fun y => h2ToP9Pt (h2ContactTrans a (p9ToH2Pt y))) (fun _ => 1) q := by
  have h0 : q.2 0 ≠ 0 := hq
  apply Prod.ext
  · funext i; fin_cases i <;>
      simp [h2ContactTransPhase, h2ContactTransBase, f1ContactSymplect, f1ContactToPhase,
        h2ToP9Pt, h2ContactTrans, p9ToH2Pt, f1PhaseToContact]
  · funext i; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp [h2ContactTransPhase, f1ContactSymplect, f1ContactToPhase]
    · simp [h2ContactTransPhase, f1ContactSymplect, f1ContactToPhase, h2ToP9Pt,
        h2ContactTrans, p9ToH2Pt, f1PhaseToContact]
      rw [mul_add, mul_div_cancel₀ _ h0, mul_comm (q.2 0)]
    · simp [h2ContactTransPhase, f1ContactSymplect, f1ContactToPhase, h2ToP9Pt,
        h2ContactTrans, p9ToH2Pt, f1PhaseToContact]
      rw [mul_add, mul_div_cancel₀ _ h0, mul_comm (q.2 0)]

private lemma h4s_contactTransPhase_pi (b : H2ContactPt) {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    h2ContactTransPhase b q ∈ f1ConicSector ∧
    p9ToH2Pt (f1PhaseToContact (h2ContactTransPhase b q)) = h2ContactTrans b (p9ToH2Pt (f1PhaseToContact q)) := by
  have hpm := h4s_contactSymplect_pi (h2ContactTrans b) (fun _ => 1) hq one_ne_zero
  rw [h4s_contactTransPhase_eq_symplect b hq]
  exact ⟨hpm.1, hpm.2.1⟩

private lemma h4s_f1ZIsAnalytic_one {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne :=
  ⟨fun d hd _ _ => by simp [f1ZOne, f1OfDrop, not_le.mpr hd], hOU, hCU,
   fun r => by
     by_cases hr : r = 0
     · subst hr
       have heq : f1Piece (f1ToDrop 0 f1ZOne) 0 = fun _ => (1 : ℂ) :=
         funext fun _ => by simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
       refine ⟨by rw [heq]; exact analyticOnNhd_const,
         fun q _ c _ => by simp [heq]⟩
     · have heq : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => (0 : ℂ) :=
         funext fun _ => by simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
       refine ⟨by rw [heq]; exact analyticOnNhd_const,
         fun q _ c _ => by simp [heq]⟩
   , fun _ _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => by
       by_cases hr : r = 0
       · subst hr; simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
       · simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]⟩⟩

private lemma h4s_f1ZIsAnalytic_zero {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) (m : ℤ) :
    f1ZIsAnalytic m U f1ZZero :=
  ⟨fun _ _ _ _ => rfl, hOU, hCU,
   fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩,
   fun _ _ _ => ⟨0, 1, le_refl _, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩

private lemma h4s_f1ZIsAnalytic_add {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZAdd P Q) := by
  refine ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq], hP.2.1, hP.2.2.1,
    fun r => ⟨(hP.2.2.2.1 r).1.add (hQ.2.2.2.1 r).1, fun q hq c hc => by
      have h1 := (hP.2.2.2.1 r).2 q hq c hc
      have h2 := (hQ.2.2.2.1 r).2 q hq c hc
      simp only [f1Piece, f1ToDrop, f1ZAdd] at h1 h2 ⊢; rw [h1, h2]; ring⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hP.2.2.2.2 K hK hKU
  obtain ⟨M2, A2, hM2, hA2, hG2⟩ := hQ.2.2.2.2 K hK hKU
  refine ⟨M1 + M2, max A1 A2, by linarith, lt_max_of_lt_left hA1, fun r q hq => ?_⟩
  have h1 := (hG1 r q hq).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA1.le (le_max_left A1 A2) r) hM1) (by positivity))
  have h2 := (hG2 r q hq).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA2.le (le_max_right A1 A2) r) hM2) (by positivity))
  calc ‖f1ToDrop m (f1ZAdd P Q) r q.1 q.2‖
      ≤ ‖f1ToDrop m P r q.1 q.2‖ + ‖f1ToDrop m Q r q.1 q.2‖ := norm_add_le _ _
    _ ≤ (M1 + M2) * max A1 A2 ^ r * (r.factorial : ℝ) := by linarith

private lemma h4s_f1ZIsAnalytic_smul {m : ℤ} {U : Set F1PhasePt} (c : ℂ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m U (f1ZSmul c P) := by
  refine ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq], hP.2.1, hP.2.2.1,
    fun r => ⟨analyticOnNhd_const.mul (hP.2.2.2.1 r).1, fun q hq lam hlam => by
      have h1 := (hP.2.2.2.1 r).2 q hq lam hlam
      simp only [f1Piece, f1ToDrop, f1ZSmul] at h1 ⊢; rw [h1]; ring⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
  refine ⟨‖c‖ * M, A, by positivity, hA, fun r q hq => ?_⟩
  change ‖c * f1ToDrop m P r q.1 q.2‖ ≤ _
  rw [norm_mul]
  calc ‖c‖ * ‖f1ToDrop m P r q.1 q.2‖ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hG r q hq) (norm_nonneg c)
    _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring

private lemma h4s_f1ZIsAnalytic_sub {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZSub P Q) := by
  have heq : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  rw [heq]; exact h4s_f1ZIsAnalytic_add hP (h4s_f1ZIsAnalytic_smul (-1) hQ)

private lemma h4s_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hOV : IsOpen V) (hCV : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hOV, hCV,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hsub)⟩

private lemma h4s_f1ZIsAnalytic_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hEq : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q :=
  ⟨fun d hd q hq => (hEq d q hq).symm.trans (hP.1 d hd q hq), hP.2.1, hP.2.2.1,
   fun r => ⟨fun q hq => ((hP.2.2.2.1 r).1 q hq).congr
       (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hP.2.1.mem_nhds hq, fun w hw => hEq (m - r) w hw⟩),
     fun q hq c hc => by
       have h1 := (hP.2.2.2.1 r).2 q hq c hc
       simp only [f1Piece, f1ToDrop] at h1 ⊢
       rw [← hEq (m - r) (q.1, c • q.2) (hP.2.2.1 q hq c hc), ← hEq (m - r) q hq]; exact h1⟩,
   fun K hK hKU => by
     obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
     exact ⟨M, A, hM, hA, fun r q hq => by
       simpa only [f1ToDrop, ← hEq (m - r) q (hKU hq)] using hG r q hq⟩⟩

private lemma h4s_f1ZIsAnalytic_shift_up {m m' : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hle : m ≤ m') (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m' U P := by
  set s : ℕ := (m' - m).toNat
  have hs : m' - (s : ℤ) = m := by omega
  refine ⟨fun d hd q hq => hP.1 d (lt_of_le_of_lt hle hd) q hq, hP.2.1, hP.2.2.1,
    fun r => ?_, fun K hK hKU => ?_⟩
  · by_cases hrs : r < s
    · have hgt : m < m' - (r : ℤ) := by omega
      have h0 : ∀ q ∈ U, P (m' - (r : ℤ)) q.1 q.2 = 0 := fun q hq => hP.1 _ hgt q hq
      exact ⟨fun q hq => (analyticAt_const (𝕜 := ℂ) (v := (0 : ℂ)) (x := q)).congr
          (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hP.2.1.mem_nhds hq, fun w hw => (h0 w hw).symm⟩),
        fun q hq c hc => by simp only [f1Piece, f1ToDrop, h0 _ (hP.2.2.1 q hq c hc), h0 q hq, mul_zero]⟩
    · have hsub : m' - (r : ℤ) = m - ((r - s : ℕ) : ℤ) := by omega
      have hpiece : f1Piece (f1ToDrop m' P) r = f1Piece (f1ToDrop m P) (r - s) := by
        funext q; simp only [f1Piece, f1ToDrop, hsub]
      rw [hpiece, hsub]; exact hP.2.2.2.1 (r - s)
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨M, max A 1, hM, lt_max_of_lt_right zero_lt_one, fun r q hq => ?_⟩
    by_cases hrs : r < s
    · have hgt : m < m' - (r : ℤ) := by omega
      simp only [f1ToDrop, hP.1 _ hgt q (hKU hq), norm_zero]; positivity
    · have hsub : m' - (r : ℤ) = m - ((r - s : ℕ) : ℤ) := by omega
      have hle_rs : r - s ≤ r := Nat.sub_le r s
      have h1 : ‖f1ToDrop m' P r q.1 q.2‖ ≤ M * A ^ (r - s) * ((r - s).factorial : ℝ) := by
        simpa only [f1ToDrop, hsub] using hG (r - s) q hq
      have h2 : A ^ (r - s) ≤ max A 1 ^ r :=
        (pow_le_pow_left₀ hA.le (le_max_left A 1) (r - s)).trans
          (pow_le_pow_right₀ (le_max_right A 1) hle_rs)
      have h3 : ((r - s).factorial : ℝ) ≤ (r.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hle_rs
      calc ‖f1ToDrop m' P r q.1 q.2‖
          ≤ M * A ^ (r - s) * ((r - s).factorial : ℝ) := h1
        _ ≤ M * max A 1 ^ r * (r.factorial : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 hM) h3 (by positivity) (by positivity)

private lemma h4s_f1ZIsAnalytic_drop_down {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (h0 : ∀ q ∈ U, P m q.1 q.2 = 0) :
    f1ZIsAnalytic (m - 1) U P := by
  refine ⟨fun d hd q hq => by
      by_cases hdm : d = m
      · rw [hdm]; exact h0 q hq
      · exact hP.1 d (by omega) q hq,
    hP.2.1, hP.2.2.1,
    fun r => by
      have heq : (m - 1) - (r : ℤ) = m - ((r + 1 : ℕ) : ℤ) := by omega
      have hpiece : f1Piece (f1ToDrop (m - 1) P) r = f1Piece (f1ToDrop m P) (r + 1) := by
        funext q; simp only [f1Piece, f1ToDrop, heq]
      rw [hpiece, heq]; exact hP.2.2.2.1 (r + 1),
    fun K hK hKU => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
  refine ⟨2 * M * A, 2 * A, by positivity, by positivity, fun r q hq => ?_⟩
  have heq : (m - 1) - (r : ℤ) = m - ((r + 1 : ℕ) : ℤ) := by omega
  have h1 : ‖f1ToDrop (m - 1) P r q.1 q.2‖ ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := by
    simpa only [f1ToDrop, heq] using hG (r + 1) q hq
  have hr2 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
    exact_mod_cast Nat.lt_two_pow_self.le
  have hfac : ((r + 1).factorial : ℝ) ≤ (2 : ℝ) ^ (r + 1) * (r.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hr2 (by positivity)
  calc ‖f1ToDrop (m - 1) P r q.1 q.2‖
      ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := h1
    _ ≤ M * A ^ (r + 1) * ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = 2 * M * A * (2 * A) ^ r * (r.factorial : ℝ) := by rw [mul_pow, pow_succ, pow_succ]; ring

private lemma h4s_f1ZIsAnalytic_ofDropQ0 {m : ℤ} {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hOU : IsOpen U) (hCU : f1IsConic U) (hf_ana : AnalyticOnNhd ℂ f U) (hf_hom : f1IsHomog m U f) :
    f1ZIsAnalytic m U (f1OfDrop m (f1DropQ0 f)) := by
  refine ⟨fun d hd _ _ => by simp [f1OfDrop, not_le.mpr hd], hOU, hCU,
    fun r => by
      have hle : m - (r : ℤ) ≤ m := by omega
      have hn : (m - (m - (r : ℤ))).toNat = r := by omega
      by_cases hr : r = 0
      · subst hr
        have heq : f1Piece (f1ToDrop m (f1OfDrop m (f1DropQ0 f))) 0 = f :=
          funext fun q => by simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
        refine ⟨by rw [heq]; exact hf_ana, fun q hq c hc => by
          simpa only [heq, Nat.cast_zero, sub_zero] using hf_hom q hq c hc⟩
      · have heq : f1Piece (f1ToDrop m (f1OfDrop m (f1DropQ0 f))) r = fun _ => 0 :=
          funext fun _ => by simp [f1Piece, f1ToDrop, f1OfDrop, hle, f1DropQ0, hr]
        exact ⟨by rw [heq]; exact analyticOnNhd_const,
          fun q _ c _ => by simp [heq]⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf_ana.continuousOn.mono hKU)
  refine ⟨max C 0, 1, le_max_right C 0, zero_lt_one, fun r q hq => ?_⟩
  have hle : m - (r : ℤ) ≤ m := by omega
  have hn : (m - (m - (r : ℤ))).toNat = r := by omega
  by_cases hr : r = 0
  · subst hr
    simpa only [f1ToDrop, Nat.cast_zero, sub_zero, f1OfDrop, le_refl, ↓reduceIte, sub_self,
      Int.toNat_zero, f1DropQ0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one] using
      (hC q hq).trans (le_max_left C 0)
  · simp only [f1ToDrop, f1OfDrop, hle, ↓reduceIte, hn, f1DropQ0, hr, norm_zero]; positivity

private lemma h4s_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m n : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  have h1a := h4s_f1ZIsAnalytic_one hP.2.1 hP.2.2.1
  have hdp := (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop 0 f1ZOne)
    ⟨hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2⟩ ⟨hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2⟩
    ⟨h1a.2.1, h1a.2.2.1, h1a.2.2.2.1, h1a.2.2.2.2⟩).2.2.2
  have htd : f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) := by
    funext r y p; simp [f1ToDrop, f1ZProd, f1OfDrop]
  exact ⟨fun d hd _ _ => by simp [f1ZProd, f1OfDrop, not_le.mpr hd], hP.2.1, hP.2.2.1,
    fun r => by rw [htd]; exact hdp.2.2.1 r,
    by rw [htd]; exact hdp.2.2.2⟩

private lemma h4s_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  have h1a := h4s_f1ZIsAnalytic_one hP.2.1 hP.2.2.1
  have hda := (hF1.2.2.1 U m 0 (f1ToDrop m P) (f1ToDrop 0 f1ZOne)
    ⟨hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2⟩
    ⟨h1a.2.1, h1a.2.2.1, h1a.2.2.2.1, h1a.2.2.2.2⟩).1
  have htd : f1ToDrop m (f1ZAdjoint m P) = f1DropAdjoint (f1ToDrop m P) := by
    funext r y p; simp [f1ToDrop, f1ZAdjoint, f1OfDrop]
  exact ⟨fun d hd _ _ => by simp [f1ZAdjoint, f1OfDrop, not_le.mpr hd], hP.2.1, hP.2.2.1,
    fun r => by rw [htd]; exact hda.2.2.1 r,
    by rw [htd]; exact hda.2.2.2⟩

private lemma h4s_f1ZProd_congr {m n : ℤ} {U : Set F1PhasePt} {P1 P2 Q1 Q2 : F1ZSym}
    (hOU : IsOpen U) (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  have hIterY : ∀ (α : Fin 3 → ℕ) (f g : F1PhasePt → ℂ),
      (∀ w ∈ U, f w = g w) → ∀ q ∈ U, f1IterY α f q = f1IterY α g q := by
    have hstep : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ),
        (∀ w ∈ U, f w = g w) → ∀ q ∈ U, (f1DY i)^[k] f q = (f1DY i)^[k] g q := fun i k => by
      induction k with
      | zero => intro f g hfg q hq; exact hfg q hq
      | succ k ih =>
        intro f g hfg q hq
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hev : (f1DY i)^[k] f =ᶠ[𝓝 q] (f1DY i)^[k] g :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, fun w hw => ih f g hfg w hw⟩
        exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (Pi.single i 1, 0)) (hev.fderiv_eq (𝕜 := ℂ))
    intro α f g hfg q hq
    exact hstep 2 (α 2) _ _ (fun w hw => hstep 1 (α 1) _ _ (fun z hz => hstep 0 (α 0) f g hfg z hz) w hw) q hq
  have hIterP : ∀ (α : Fin 3 → ℕ) (f g : F1PhasePt → ℂ),
      (∀ w ∈ U, f w = g w) → ∀ q ∈ U, f1IterP α f q = f1IterP α g q := by
    have hstep : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ),
        (∀ w ∈ U, f w = g w) → ∀ q ∈ U, (f1DP i)^[k] f q = (f1DP i)^[k] g q := fun i k => by
      induction k with
      | zero => intro f g hfg q hq; exact hfg q hq
      | succ k ih =>
        intro f g hfg q hq
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hev : (f1DP i)^[k] f =ᶠ[𝓝 q] (f1DP i)^[k] g :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, fun w hw => ih f g hfg w hw⟩
        exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (0, Pi.single i 1)) (hev.fderiv_eq (𝕜 := ℂ))
    intro α f g hfg q hq
    exact hstep 2 (α 2) _ _ (fun w hw => hstep 1 (α 1) _ _ (fun z hz => hstep 0 (α 0) f g hfg z hz) w hw) q hq
  intro d q hq
  simp only [f1ZProd, f1OfDrop]; split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    congr 1; congr 1
    · exact hIterP _ _ _ (fun w hw => hP (m - k1) w hw) q hq
    · exact hIterY _ _ _ (fun w hw => hQ (n - k2) w hw) q hq
  · rfl

private lemma h4s_f1ZAdjoint_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hOU : IsOpen U) (hCU : f1IsConic U) (hPQ : f1ZEqOn U P Q) :
    f1ZEqOn U (f1ZAdjoint m P) (f1ZAdjoint m Q) := by
  have hIterY : ∀ (α : Fin 3 → ℕ) (f g : F1PhasePt → ℂ),
      (∀ w ∈ U, f w = g w) → ∀ q ∈ U, f1IterY α f q = f1IterY α g q := by
    have hstep : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ),
        (∀ w ∈ U, f w = g w) → ∀ q ∈ U, (f1DY i)^[k] f q = (f1DY i)^[k] g q := fun i k => by
      induction k with
      | zero => intro f g hfg q hq; exact hfg q hq
      | succ k ih =>
        intro f g hfg q hq
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hev : (f1DY i)^[k] f =ᶠ[𝓝 q] (f1DY i)^[k] g :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, fun w hw => ih f g hfg w hw⟩
        exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (Pi.single i 1, 0)) (hev.fderiv_eq (𝕜 := ℂ))
    intro α f g hfg q hq
    exact hstep 2 (α 2) _ _ (fun w hw => hstep 1 (α 1) _ _ (fun z hz => hstep 0 (α 0) f g hfg z hz) w hw) q hq
  have hIterP : ∀ (α : Fin 3 → ℕ) (f g : F1PhasePt → ℂ),
      (∀ w ∈ U, f w = g w) → ∀ q ∈ U, f1IterP α f q = f1IterP α g q := by
    have hstep : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ),
        (∀ w ∈ U, f w = g w) → ∀ q ∈ U, (f1DP i)^[k] f q = (f1DP i)^[k] g q := fun i k => by
      induction k with
      | zero => intro f g hfg q hq; exact hfg q hq
      | succ k ih =>
        intro f g hfg q hq
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hev : (f1DP i)^[k] f =ᶠ[𝓝 q] (f1DP i)^[k] g :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, fun w hw => ih f g hfg w hw⟩
        exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (0, Pi.single i 1)) (hev.fderiv_eq (𝕜 := ℂ))
    intro α f g hfg q hq
    exact hstep 2 (α 2) _ _ (fun w hw => hstep 1 (α 1) _ _ (fun z hz => hstep 0 (α 0) f g hfg z hz) w hw) q hq
  intro d q hq
  simp only [f1ZAdjoint, f1OfDrop]; split_ifs with hd
  · simp only [f1DropAdjoint, f1MultiSum]
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    congr 1
    exact hIterP _ _ _ (fun w hw => hIterY _ _ _ (fun z hz => by
      have hzn : (z.1, -z.2) ∈ U := by simpa using hCU z hz (-1) (by norm_num)
      exact hPQ (m - r') (z.1, -z.2) hzn) w hw) q hq
  · rfl

private lemma h4s_family_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : h2FamilyIsAnalytic m Ω U F) (hEq : ∀ μ ∈ Ω, f1ZEqOn U (F μ) (G μ)) :
    h2FamilyIsAnalytic m Ω U G :=
  ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun μ hμ d hd q hq => (hEq μ hμ d q hq).symm.trans (hF.1.2.2.2.1 μ hμ d hd q hq),
    fun r => ⟨fun p hp => ((hF.1.2.2.2.2 r).1 p hp).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω ×ˢ U, (hF.1.1.prod hF.1.2.1).mem_nhds hp,
          fun z hz => hEq z.1 hz.1 (m - r) z.2 hz.2⟩),
      fun μ hμ q hq c hc => by
        simp only [f1ZPiece]
        rw [← hEq μ hμ (m - r) (q.1, c • q.2) (hF.1.2.2.1 q hq c hc), ← hEq μ hμ (m - r) q hq]
        exact (hF.1.2.2.2.2 r).2 μ hμ q hq c hc⟩⟩,
   fun S K hS hSsub hK hKsub => by
     obtain ⟨M, A, hM, hA, hG⟩ := hF.2 S K hS hSsub hK hKsub
     exact ⟨M, A, hM, hA, fun μ hμ => ⟨(hG μ hμ).1, (hG μ hμ).2.1, fun r q hq => by
       simpa only [f1ToDrop, ← hEq μ (hSsub hμ) (m - r) q (hKsub hq)] using (hG μ hμ).2.2 r q hq⟩⟩⟩

private lemma h4s_family_pointwise {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : h2FamilyIsAnalytic m Ω U P) {μ : E} (hμ : μ ∈ Ω) : f1ZIsAnalytic m U (P μ) :=
  ⟨hP.1.2.2.2.1 μ hμ, hP.1.2.1, hP.1.2.2.1,
   fun r => ⟨fun q hq => AnalyticAt.comp (f := fun w : F1PhasePt => (μ, w))
       ((hP.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩) (h4s_analyticAt_prod analyticAt_const analyticAt_id),
     (hP.1.2.2.2.2 r).2 μ hμ⟩,
   fun K hK hKU => by
     obtain ⟨M, A, hM, hA, hG⟩ := hP.2 {μ} K isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hK hKU
     exact ⟨M, A, hM, hA, (hG μ rfl).2.2⟩⟩

private lemma h4s_family_mono_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω1 : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hO1 : IsOpen Ω1) (hsub : Ω1 ⊆ Ω) (hP : h2FamilyIsAnalytic m Ω U P) :
    h2FamilyIsAnalytic m Ω1 U P :=
  ⟨⟨hO1, hP.1.2.1, hP.1.2.2.1, fun μ hμ => hP.1.2.2.2.1 μ (hsub hμ),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono fun _ hp => ⟨hsub hp.1, hp.2⟩,
      fun μ hμ => (hP.1.2.2.2.2 r).2 μ (hsub hμ)⟩⟩,
   fun S K hS hSsub hK hKsub => hP.2 S K hS (hSsub.trans hsub) hK hKsub⟩

private lemma h4s_family_of_local {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {V : Set F1PhasePt} {Q : E → F1ZSym}
    (hOΩ : IsOpen Ω) (hOV : IsOpen V) (hCV : f1IsConic V)
    (hloc : ∀ μ0 ∈ Ω, ∀ q0 ∈ V,
      ∃ (Ω1 : Set E) (V1 : Set F1PhasePt),
        IsOpen Ω1 ∧ μ0 ∈ Ω1 ∧ Ω1 ⊆ Ω ∧
        IsOpen V1 ∧ f1IsConic V1 ∧ q0 ∈ V1 ∧ V1 ⊆ V ∧
        h2FamilyIsAnalytic m Ω1 V1 Q) :
    h2FamilyIsAnalytic m Ω V Q := by
  refine ⟨⟨hOΩ, hOV, hCV,
    fun μ hμ d hd q hq => by
      obtain ⟨Ω1, V1, _, hμ1, _, _, _, hq1, _, hF⟩ := hloc μ hμ q hq
      exact hF.1.2.2.2.1 μ hμ1 d hd q hq1,
    fun r => ⟨fun p hp => by
        obtain ⟨Ω1, V1, _, hμ1, _, _, _, hq1, _, hF⟩ := hloc p.1 hp.1 p.2 hp.2
        exact (hF.1.2.2.2.2 r).1 p ⟨hμ1, hq1⟩,
      fun μ hμ q hq c hc => by
        obtain ⟨Ω1, V1, _, hμ1, _, _, _, hq1, _, hF⟩ := hloc μ hμ q hq
        exact (hF.1.2.2.2.2 r).2 μ hμ1 q hq1 c hc⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  have hcov : ∀ x ∈ S ×ˢ K,
      ∃ (U : Set (E × F1PhasePt)) (M A : ℝ),
        IsOpen U ∧ x ∈ U ∧ 0 ≤ M ∧ 0 ≤ A ∧
        ∀ p ∈ (S ×ˢ K) ∩ U, ∀ r : ℕ, ‖f1ToDrop m (Q p.1) r p.2.1 p.2.2‖ ≤ M * A ^ r * (r.factorial : ℝ) := by
    rintro ⟨μ0, q0⟩ ⟨hμ0, hq0⟩
    obtain ⟨Ω1, V1, hO1, hμ1, _, hOV1, _, hq1, _, hF⟩ := hloc μ0 (hSsub hμ0) q0 (hKsub hq0)
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.isOpen_iff.mp hO1 μ0 hμ1
    obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.isOpen_iff.mp hOV1 q0 hq1
    let δ : ℝ := min (δ1 / 2) (δ2 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ1_pos) (half_pos hδ2_pos)
    have hcb1 : Metric.closedBall μ0 δ ⊆ Ω1 :=
      (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ1_pos))).trans hδ1
    have hcb2 : Metric.closedBall q0 δ ⊆ V1 :=
      (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ2_pos))).trans hδ2
    obtain ⟨M, A, hM, hA, hG⟩ := hF.2 (S ∩ Metric.closedBall μ0 δ) (K ∩ Metric.closedBall q0 δ)
      (hS.inter_right Metric.isClosed_closedBall) (Set.inter_subset_right.trans hcb1)
      (hK.inter_right Metric.isClosed_closedBall) (Set.inter_subset_right.trans hcb2)
    refine ⟨Metric.ball μ0 δ ×ˢ Metric.ball q0 δ, M, A,
      Metric.isOpen_ball.prod Metric.isOpen_ball, ⟨Metric.mem_ball_self hδ_pos, Metric.mem_ball_self hδ_pos⟩,
      hM, hA.le, fun p hp r => (hG p.1 ⟨hp.1.1, Metric.ball_subset_closedBall hp.2.1⟩).2.2 r p.2
        ⟨hp.1.2, Metric.ball_subset_closedBall hp.2.2⟩⟩
  classical
  let Uf : E × F1PhasePt → Set (E × F1PhasePt) := fun x =>
    if h : x ∈ S ×ˢ K then Classical.choose (hcov x h) else ∅
  let Mf : E × F1PhasePt → ℝ := fun x =>
    if h : x ∈ S ×ˢ K then Classical.choose (Classical.choose_spec (hcov x h)) else 0
  let Af : E × F1PhasePt → ℝ := fun x =>
    if h : x ∈ S ×ˢ K then Classical.choose (Classical.choose_spec (Classical.choose_spec (hcov x h))) else 0
  have hspec : ∀ x (hx : x ∈ S ×ˢ K),
      IsOpen (Uf x) ∧ x ∈ Uf x ∧ 0 ≤ Mf x ∧ 0 ≤ Af x ∧
      ∀ p ∈ (S ×ˢ K) ∩ Uf x, ∀ r : ℕ, ‖f1ToDrop m (Q p.1) r p.2.1 p.2.2‖ ≤ Mf x * (Af x) ^ r * (r.factorial : ℝ) := by
    intro x hx; simp only [Uf, Mf, Af, hx, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcov x hx)))
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := (hS.prod hK).elim_finite_subcover_image
    (fun x hx => (hspec x hx).1)
    (fun x hx => Set.mem_biUnion hx (hspec x hx).2.1)
  let tf : Finset (E × F1PhasePt) := ht_fin.toFinset
  have htf_sub : ∀ x ∈ tf, x ∈ S ×ˢ K := fun x hx => ht_sub (ht_fin.mem_toFinset.mp hx)
  let M : ℝ := ∑ x ∈ tf, Mf x
  let A : ℝ := 1 + ∑ x ∈ tf, Af x
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun x hx => (hspec x (htf_sub x hx)).2.2.1
  have hA_pos : 0 < A := by
    have hsum : 0 ≤ ∑ x ∈ tf, Af x := Finset.sum_nonneg fun x hx => (hspec x (htf_sub x hx)).2.2.2.1
    dsimp only [A]; linarith
  refine ⟨M, A, hM_nn, hA_pos, fun μ hμ => ⟨hM_nn, hA_pos, fun r q hq => ?_⟩⟩
  have hmem := ht_cov (show (μ, q) ∈ S ×ˢ K from ⟨hμ, hq⟩)
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨x, hxt, hpx⟩ := hmem
  have hxtf : x ∈ tf := ht_fin.mem_toFinset.mpr hxt
  have hsx := hspec x (ht_sub hxt)
  have h1 := hsx.2.2.2.2 (μ, q) ⟨⟨hμ, hq⟩, hpx⟩ r
  have hM_le : Mf x ≤ M := Finset.single_le_sum (fun y hy => (hspec y (htf_sub y hy)).2.2.1) hxtf
  have hA_le : Af x ≤ A := by
    have hle := Finset.single_le_sum (fun y hy => (hspec y (htf_sub y hy)).2.2.2.1) hxtf
    dsimp only [A]; linarith
  have hpow : (Af x) ^ r ≤ A ^ r := pow_le_pow_left₀ hsx.2.2.2.1 hA_le r
  have hmul : Mf x * (Af x) ^ r ≤ M * A ^ r := mul_le_mul hM_le hpow (pow_nonneg hsx.2.2.2.1 r) hM_nn
  exact h1.trans (mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _))

private def h4sSegIntCLM (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    C(AnalyticRadialLift.Segment, F) →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun h => ∫ t in (0 : ℝ)..1, h (Set.projIcc (0 : ℝ) 1 zero_le_one t)
      map_add' := fun h1 h2 => by
        have hc1 : Continuous (fun t : ℝ => h1 (Set.projIcc (0 : ℝ) 1 zero_le_one t)) :=
          h1.continuous.comp continuous_projIcc
        have hc2 : Continuous (fun t : ℝ => h2 (Set.projIcc (0 : ℝ) 1 zero_le_one t)) :=
          h2.continuous.comp continuous_projIcc
        exact intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)
      map_smul' := fun c h =>
        intervalIntegral.integral_smul c (fun t : ℝ => h (Set.projIcc (0 : ℝ) 1 zero_le_one t)) }
    1
    (fun h => by
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖h (Set.projIcc (0 : ℝ) 1 zero_le_one t)‖ ≤ ‖h‖ :=
        fun t _ => ContinuousMap.norm_coe_le_norm h _
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd)

private lemma h4s_analytic_div_s_gen {X F : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Srad : ℝ} {W : Set X} (hS : 0 < Srad) (hOW : IsOpen W)
    {f : ℂ × X → F} (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) Srad ×ˢ W))
    (hf0 : ∀ x ∈ W, f (0, x) = 0) :
    let Om : Set (ℂ × X) := Metric.ball (0 : ℂ) Srad ×ˢ W
    ∃ g : ℂ × X → F,
      AnalyticOnNhd ℂ g Om ∧
      (∀ p ∈ Om, f p = p.1 • g p) ∧
      (∀ x ∈ W, g (0, x) = fderiv ℂ f (0, x) (1, 0)) := by
  dsimp only
  set Om : Set (ℂ × X) := Metric.ball (0 : ℂ) Srad ×ˢ W
  set g : ℂ × X → F := fun p => ∫ t in (0 : ℝ)..1, fderiv ℂ f (((t : ℝ) : ℂ) * p.1, p.2) (1, 0)
  have hmem_seg : ∀ (p : ℂ × X), p ∈ Om → ∀ t ∈ Set.Icc (0 : ℝ) 1, (((t : ℝ) : ℂ) * p.1, p.2) ∈ Om := by
    intro p hp t ht
    refine ⟨?_, hp.2⟩
    simp only [Om, Set.mem_prod, Metric.mem_ball, dist_zero_right] at hp ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg p.1) ht.2).trans_lt hp.1
  have hD1_ana : AnalyticOnNhd ℂ (fun p : ℂ × X => fderiv ℂ f p (1, 0)) Om := by
    intro p hp; obtain ⟨ser, ρ, hser⟩ := hf p hp
    exact ((ContinuousLinearMap.apply ℂ F ((1 : ℂ), (0 : X))).comp_hasFPowerSeriesOnBall hser.fderiv).analyticAt
  have hmul : ∀ p ∈ Om, f p = p.1 • g p := by
    intro p hp
    have hcont : ContinuousOn (fun t : ℝ => fderiv ℂ f (((t : ℝ) : ℂ) * p.1, p.2) (1, 0)) (Set.Icc (0 : ℝ) 1) :=
      hD1_ana.continuousOn.comp ((Complex.continuous_ofReal.mul continuous_const).prodMk continuous_const).continuousOn
        fun t ht => hmem_seg p hp t ht
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => f (((u : ℝ) : ℂ) * p.1, p.2))
          (p.1 • fderiv ℂ f (((t : ℝ) : ℂ) * p.1, p.2) (1, 0)) t := by
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using ht
      have hfd := (hf _ (hmem_seg p hp t ht')).differentiableAt.hasFDerivAt
      have hline : HasDerivAt (fun u : ℝ => (((u : ℝ) : ℂ) * p.1, p.2)) (p.1, 0) t :=
        (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const p.1).congr_deriv (one_mul p.1)).prodMk (hasDerivAt_const t p.2)
      refine ((hfd.restrictScalars ℝ).comp_hasDerivAt t hline).congr_deriv ?_
      change fderiv ℂ f (((t : ℝ) : ℂ) * p.1, p.2) (p.1, 0) = _
      rw [show (p.1, (0 : X)) = p.1 • ((1 : ℂ), (0 : X)) from Prod.ext (by simp) (by simp), map_smul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hcont.intervalIntegrable_of_Icc zero_le_one).smul p.1)
    rw [intervalIntegral.integral_smul] at hftc
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hf0 p.2 hp.2, sub_zero] at hftc
    exact hftc.symm
  have hg0 : ∀ x ∈ W, g (0, x) = fderiv ℂ f (0, x) (1, 0) := fun x _ => by
    simp only [g, mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
  refine ⟨g, ?_, hmul, hg0⟩
  intro p hp
  by_cases hs : p.1 ≠ 0
  · have hEq : g =ᶠ[𝓝 p] fun q : ℂ × X => q.1⁻¹ • f q := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Om ∩ {q | q.1 ≠ 0}, ((Metric.isOpen_ball.prod hOW).inter (isOpen_ne.preimage continuous_fst)).mem_nhds ⟨hp, hs⟩,
        fun q hq => by dsimp only; rw [hmul q hq.1, inv_smul_smul₀ hq.2]⟩
    exact ((analyticAt_fst.inv hs).smul (hf p hp)).congr hEq.symm
  · have hp_eq : p = (0, p.2) := Prod.ext (not_ne_iff.mp hs) rfl
    rw [hp_eq]
    let swapL : X × ℂ →L[ℂ] ℂ × X := (ContinuousLinearMap.snd ℂ X ℂ).prod (ContinuousLinearMap.fst ℂ X ℂ)
    let swapR : ℂ × X →L[ℂ] X × ℂ := (ContinuousLinearMap.snd ℂ ℂ X).prod (ContinuousLinearMap.fst ℂ ℂ X)
    let A : X × ℂ → F := fun y => fderiv ℂ f (y.2, y.1) (1, 0)
    have hA_ana : AnalyticAt ℂ A (p.2, 0) :=
      AnalyticAt.comp (g := fun q : ℂ × X => fderiv ℂ f q (1, 0)) (f := swapL)
        (hD1_ana (0, p.2) ⟨by simp [hS], hp.2⟩) (swapL.analyticAt (p.2, 0))
    obtain ⟨radial, hrad_ana, hrad_eq⟩ := AnalyticRadialLift.exists_radial_lift A p.2 hA_ana
    have hcomp_ana : AnalyticAt ℂ (fun q : ℂ × X => h4sSegIntCLM F (radial (swapR q))) (0, p.2) :=
      ((h4sSegIntCLM F).analyticAt _).comp (AnalyticAt.comp (g := radial) (f := swapR) hrad_ana (swapR.analyticAt (0, p.2)))
    have hEq : g =ᶠ[𝓝 ((0 : ℂ), p.2)] fun q : ℂ × X => h4sSegIntCLM F (radial (swapR q)) := by
      filter_upwards [(swapR.continuous.continuousAt (x := ((0 : ℂ), p.2))).eventually hrad_eq] with q hq
      change ∫ t in (0 : ℝ)..1, fderiv ℂ f (((t : ℝ) : ℂ) * q.1, q.2) (1, 0) =
        ∫ t in (0 : ℝ)..1, radial (swapR q) (Set.projIcc (0 : ℝ) 1 zero_le_one t)
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using ht
      rw [hq (Set.projIcc (0 : ℝ) 1 zero_le_one t)]; simp [A, swapR, Set.projIcc_of_mem zero_le_one ht']
    exact hcomp_ana.congr hEq.symm

/-- Stalkwise linear extension producing a single `φ : F1ZSym → F1ZSym` compatible with every
conic open sub-pair `(V_src, V_tgt)` simultaneously. -/
private lemma h4s_stalk_linear_ext
    {D_src D_tgt : Set F1PhasePt} {Φ : F1PhasePt → F1PhasePt} {Qt : ℤ → F1ZSym → F1ZSym}
    (hwd : ∀ q ∈ D_tgt, ∀ (m1 m2 : ℤ) (V1 V2 W : Set F1PhasePt) (P1 P2 : F1ZSym),
      IsOpen V1 → f1IsConic V1 → V1 ⊆ D_src → Φ q ∈ V1 →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ D_src → Φ q ∈ V2 →
      IsOpen W → Φ q ∈ W → W ⊆ V1 ∩ V2 →
      f1ZIsAnalytic m1 V1 P1 → f1ZIsAnalytic m2 V2 P2 → f1ZEqOn W P1 P2 →
      ∀ d : ℤ, Qt m1 P1 d q.1 q.2 = Qt m2 P2 d q.1 q.2)
    (hlin : ∀ q ∈ D_tgt, ∀ (m : ℤ) (V : Set F1PhasePt) (c : ℂ) (P1 P2 : F1ZSym),
      IsOpen V → f1IsConic V → V ⊆ D_src → Φ q ∈ V →
      f1ZIsAnalytic m V P1 → f1ZIsAnalytic m V P2 →
      (∀ d : ℤ, Qt m (f1ZAdd P1 P2) d q.1 q.2 = Qt m P1 d q.1 q.2 + Qt m P2 d q.1 q.2) ∧
      (∀ d : ℤ, Qt m (f1ZSmul c P1) d q.1 q.2 = c * Qt m P1 d q.1 q.2)) :
    ∃ φ : F1ZSym → F1ZSym,
      (∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ D_src →
        V_tgt ⊆ D_tgt → Set.MapsTo Φ V_tgt V_src →
        (∀ P Q, f1ZEqOn V_src P Q → f1ZEqOn V_tgt (φ P) (φ Q)) ∧
        (∀ P Q, f1ZEqOn V_tgt (φ (f1ZAdd P Q)) (f1ZAdd (φ P) (φ Q))) ∧
        (∀ c P, f1ZEqOn V_tgt (φ (f1ZSmul c P)) (f1ZSmul c (φ P))) ∧
        (∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (φ P) (Qt m P))) := by
  classical
  have hpt : ∀ (q : F1PhasePt), q ∈ D_tgt → ∃ T : F1ZSym →ₗ[ℂ] (ℤ → ℂ),
      (∀ (W : Set F1PhasePt) (P Q : F1ZSym), IsOpen W → Φ q ∈ W → f1ZEqOn W P Q → T P = T Q) ∧
      (∀ (m : ℤ) (V : Set F1PhasePt) (P : F1ZSym),
        IsOpen V → f1IsConic V → V ⊆ D_src → Φ q ∈ V → f1ZIsAnalytic m V P →
        ∀ d : ℤ, T P d = Qt m P d q.1 q.2) := by
    intro q hq
    by_cases hexV : ∃ V : Set F1PhasePt, IsOpen V ∧ f1IsConic V ∧ V ⊆ D_src ∧ Φ q ∈ V
    · obtain ⟨V0, hOV0, hCV0, hV0D, hqV0⟩ := hexV
      let N : Submodule ℂ F1ZSym :=
        { carrier := {P : F1ZSym | ∃ W : Set F1PhasePt, IsOpen W ∧ Φ q ∈ W ∧ f1ZEqOn W P f1ZZero}
          zero_mem' := ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ => rfl⟩
          add_mem' := by
            rintro P1 P2 ⟨W1, hO1, hq1, h1⟩ ⟨W2, hO2, hq2, h2⟩
            exact ⟨W1 ∩ W2, hO1.inter hO2, ⟨hq1, hq2⟩, fun d z hz => by
              change P1 d z.1 z.2 + P2 d z.1 z.2 = 0
              rw [h1 d z hz.1, h2 d z hz.2]; simp [f1ZZero]⟩
          smul_mem' := by
            rintro c P ⟨W, hOW, hqW, hP⟩
            exact ⟨W, hOW, hqW, fun d z hz => by
              change c * P d z.1 z.2 = 0; rw [hP d z hz]; simp [f1ZZero]⟩ }
      let π : F1ZSym →ₗ[ℂ] (F1ZSym ⧸ N) := N.mkQ
      let S : Submodule ℂ (F1ZSym ⧸ N) :=
        { carrier := {x | ∃ (m : ℤ) (V : Set F1PhasePt) (P : F1ZSym),
            IsOpen V ∧ f1IsConic V ∧ V ⊆ D_src ∧ Φ q ∈ V ∧ f1ZIsAnalytic m V P ∧ π P = x}
          zero_mem' := ⟨0, V0, f1ZZero, hOV0, hCV0, hV0D, hqV0, h4s_f1ZIsAnalytic_zero hOV0 hCV0 0,
            map_zero π⟩
          add_mem' := by
            rintro x1 x2 ⟨m1, V1, P1, hO1, hC1, hS1, hq1, hP1, rfl⟩
              ⟨m2, V2, P2, hO2, hC2, hS2, hq2, hP2, rfl⟩
            let V := V1 ∩ V2
            have hOV : IsOpen V := hO1.inter hO2
            have hCV : f1IsConic V := fun z hz c hc => ⟨hC1 z hz.1 c hc, hC2 z hz.2 c hc⟩
            let M := max m1 m2
            have hP1' := h4s_f1ZIsAnalytic_shift_up (le_max_left m1 m2)
              (h4s_f1ZIsAnalytic_mono hOV hCV Set.inter_subset_left hP1)
            have hP2' := h4s_f1ZIsAnalytic_shift_up (le_max_right m1 m2)
              (h4s_f1ZIsAnalytic_mono hOV hCV Set.inter_subset_right hP2)
            exact ⟨M, V, f1ZAdd P1 P2, hOV, hCV, Set.inter_subset_left.trans hS1, ⟨hq1, hq2⟩,
              h4s_f1ZIsAnalytic_add hP1' hP2', map_add π P1 P2⟩
          smul_mem' := by
            rintro c x ⟨m, V, P, hOV, hCV, hSV, hqV, hP, rfl⟩
            exact ⟨m, V, f1ZSmul c P, hOV, hCV, hSV, hqV, h4s_f1ZIsAnalytic_smul c hP,
              map_smul π c P⟩ }
      have hwdS : ∀ (x : S) (m : ℤ) (V : Set F1PhasePt) (P : F1ZSym),
          IsOpen V → f1IsConic V → V ⊆ D_src → Φ q ∈ V → f1ZIsAnalytic m V P → π P = x.1 →
          ∀ d : ℤ, Qt (Classical.choose x.2) (Classical.choose (Classical.choose_spec (Classical.choose_spec x.2)))
            d q.1 q.2 = Qt m P d q.1 q.2 := by
        intro x m V P hOV hCV hSV hqV hP hπ d
        set m0 := Classical.choose x.2
        set V0' := Classical.choose (Classical.choose_spec x.2)
        set P0 := Classical.choose (Classical.choose_spec (Classical.choose_spec x.2))
        obtain ⟨hO0', hC0', hS0', hq0', hP0, hπ0⟩ :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec x.2))
        have hsub0 : P0 - P ∈ N := (Submodule.Quotient.eq N).mp (hπ0.trans hπ.symm)
        obtain ⟨W0, hOW0, hqW0, hW0z⟩ := hsub0
        let W := W0 ∩ (V0' ∩ V)
        exact hwd q hq m0 m V0' V W P0 P hO0' hC0' hS0' hq0' hOV hCV hSV hqV
          (hOW0.inter (hO0'.inter hOV)) ⟨hqW0, hq0', hqV⟩ Set.inter_subset_right hP0 hP
          (fun k z hz => sub_eq_zero.mp (hW0z k z hz.1)) d
      let T0 : S →ₗ[ℂ] (ℤ → ℂ) :=
        { toFun := fun x d =>
            Qt (Classical.choose x.2)
              (Classical.choose (Classical.choose_spec (Classical.choose_spec x.2))) d q.1 q.2
          map_add' := fun x1 x2 => by
            obtain ⟨m1, V1, P1, hO1, hC1, hS1, hq1, hP1, hπ1⟩ := x1.2
            obtain ⟨m2, V2, P2, hO2, hC2, hS2, hq2, hP2, hπ2⟩ := x2.2
            let V := V1 ∩ V2
            have hOV : IsOpen V := hO1.inter hO2
            have hCV : f1IsConic V := fun z hz c hc => ⟨hC1 z hz.1 c hc, hC2 z hz.2 c hc⟩
            have hSV : V ⊆ D_src := Set.inter_subset_left.trans hS1
            have hqV : Φ q ∈ V := ⟨hq1, hq2⟩
            let M := max m1 m2
            have hP1' := h4s_f1ZIsAnalytic_shift_up (le_max_left m1 m2)
              (h4s_f1ZIsAnalytic_mono hOV hCV Set.inter_subset_left hP1)
            have hP2' := h4s_f1ZIsAnalytic_shift_up (le_max_right m1 m2)
              (h4s_f1ZIsAnalytic_mono hOV hCV Set.inter_subset_right hP2)
            funext d
            have hπsum : π (f1ZAdd P1 P2) = (x1 + x2).1 := by
              change π (P1 + P2) = x1.1 + x2.1; rw [map_add, hπ1, hπ2]
            rw [hwdS (x1 + x2) M V (f1ZAdd P1 P2) hOV hCV hSV hqV
              (h4s_f1ZIsAnalytic_add hP1' hP2') hπsum d,
              (hlin q hq M V 1 P1 P2 hOV hCV hSV hqV hP1' hP2').1 d]
            change Qt M P1 d q.1 q.2 + Qt M P2 d q.1 q.2 =
              Qt _ _ d q.1 q.2 + Qt _ _ d q.1 q.2
            rw [hwdS x1 M V P1 hOV hCV hSV hqV hP1' hπ1 d,
              hwdS x2 M V P2 hOV hCV hSV hqV hP2' hπ2 d]
          map_smul' := fun c x => by
            obtain ⟨m, V, P, hOV, hCV, hSV, hqV, hP, hπ⟩ := x.2
            funext d
            have hπsm : π (f1ZSmul c P) = (c • x).1 := by
              change π (c • P) = c • x.1; rw [map_smul, hπ]
            rw [hwdS (c • x) m V (f1ZSmul c P) hOV hCV hSV hqV (h4s_f1ZIsAnalytic_smul c hP) hπsm d,
              (hlin q hq m V c P P hOV hCV hSV hqV hP hP).2 d]
            change c * Qt m P d q.1 q.2 = c * Qt _ _ d q.1 q.2
            rw [hwdS x m V P hOV hCV hSV hqV hP hπ d] }
      obtain ⟨Rcomp, hRcomp⟩ := Submodule.exists_isCompl S
      let T : F1ZSym →ₗ[ℂ] (ℤ → ℂ) := (T0.comp (Submodule.projectionOnto S Rcomp hRcomp)).comp π
      refine ⟨T, fun W P Q hOW hqW hPQ => ?_, fun m V P hOV hCV hSV hqV hP d => ?_⟩
      · have hπeq : π P = π Q := (Submodule.Quotient.eq N).mpr
          ⟨W, hOW, hqW, fun d z hz => by
            change P d z.1 z.2 - Q d z.1 z.2 = 0
            exact sub_eq_zero.mpr (hPQ d z hz)⟩
        simp only [T, LinearMap.comp_apply, hπeq]
      · have hmem : π P ∈ S := ⟨m, V, P, hOV, hCV, hSV, hqV, hP, rfl⟩
        simp only [T, LinearMap.comp_apply,
          Submodule.projectionOnto_apply_left hRcomp ⟨π P, hmem⟩]
        exact hwdS ⟨π P, hmem⟩ m V P hOV hCV hSV hqV hP rfl d
    · refine ⟨0, fun _ _ _ _ _ _ => rfl, fun m V P hOV hCV hSV hqV _ _ =>
        (hexV ⟨V, hOV, hCV, hSV, hqV⟩).elim⟩
  choose T hTloc hTeq using fun q : D_tgt => hpt q.1 q.2
  let φ : F1ZSym → F1ZSym := fun P d y p =>
    if h : (y, p) ∈ D_tgt then T ⟨(y, p), h⟩ P d else 0
  refine ⟨φ, fun V_src V_tgt hOs hCs hSs hSt hMaps => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro P Q hPQ d q hq
    simp only [φ, hSt hq, ↓reduceDIte]
    exact congrFun (hTloc ⟨q, hSt hq⟩ V_src P Q hOs (hMaps hq) hPQ) d
  · intro P Q d q hq
    simp only [φ, hSt hq, ↓reduceDIte, f1ZAdd]
    change T ⟨q, hSt hq⟩ (P + Q) d = T ⟨q, hSt hq⟩ P d + T ⟨q, hSt hq⟩ Q d
    rw [map_add]; rfl
  · intro c P d q hq
    simp only [φ, hSt hq, ↓reduceDIte, f1ZSmul]
    change T ⟨q, hSt hq⟩ (c • P) d = c * T ⟨q, hSt hq⟩ P d
    rw [map_smul]; rfl
  · intro m P hP d q hq
    simp only [φ, hSt hq, ↓reduceDIte]
    exact hTeq ⟨q, hSt hq⟩ m V_src P hOs hCs hSs (hMaps hq) hP d

/-! ### 2. Black-Box Sheaf-Local Two-Sided Inverse Upgrade via Hadamard & Vanishing Filtration -/

private def h4sVanishAt (q0 : F1PhasePt) (M : ℕ) (m : ℤ) (A : F1ZSym) : Prop :=
  ∀ (k : ℕ) (w : List F1PhasePt),
    w.length + 2 * k < M →
    DirectionalDerivatives.iterDirectional w (f1Piece (f1ToDrop m A) k) q0 = 0

private lemma h4s_iterDirectional_add (w : List F1PhasePt) {f g : F1PhasePt → ℂ} {q0 : F1PhasePt}
    (hf : AnalyticAt ℂ f q0) (hg : AnalyticAt ℂ g q0) :
    DirectionalDerivatives.iterDirectional w (fun q => f q + g q) q0 =
      DirectionalDerivatives.iterDirectional w f q0 +
      DirectionalDerivatives.iterDirectional w g q0 := by
  induction w generalizing f g with
  | nil => rfl
  | cons v w ih =>
    have hfg : AnalyticAt ℂ (fun q => f q + g q) q0 := hf.add hg
    change DirectionalDerivatives.directional v (DirectionalDerivatives.iterDirectional w (fun q => f q + g q)) q0 =
      DirectionalDerivatives.directional v (DirectionalDerivatives.iterDirectional w f) q0 +
      DirectionalDerivatives.directional v (DirectionalDerivatives.iterDirectional w g) q0
    rw [DirectionalDerivatives.directional_iterDirectional w v hfg,
      DirectionalDerivatives.directional_iterDirectional w v hf,
      DirectionalDerivatives.directional_iterDirectional w v hg]
    have hev : DirectionalDerivatives.directional v (fun q => f q + g q) =ᶠ[𝓝 q0]
        fun q => DirectionalDerivatives.directional v f q + DirectionalDerivatives.directional v g q := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with q hfq hgq
      change fderiv ℂ (f + g) q v = fderiv ℂ f q v + fderiv ℂ g q v
      rw [fderiv_add hfq.differentiableAt hgq.differentiableAt, add_apply]
    rw [(DirectionalDerivatives.iterDirectional_congr w hev).self_of_nhds]
    exact ih (DirectionalDerivatives.analyticAt_directional hf v)
      (DirectionalDerivatives.analyticAt_directional hg v)

private lemma h4s_iterDirectional_const_mul (w : List F1PhasePt) (c : ℂ) {f : F1PhasePt → ℂ}
    {q0 : F1PhasePt} (hf : AnalyticAt ℂ f q0) :
    DirectionalDerivatives.iterDirectional w (fun q => c * f q) q0 =
      c * DirectionalDerivatives.iterDirectional w f q0 := by
  induction w generalizing f with
  | nil => rfl
  | cons v w ih =>
    have hcf : AnalyticAt ℂ (fun q => c * f q) q0 := analyticAt_const.mul hf
    change DirectionalDerivatives.directional v (DirectionalDerivatives.iterDirectional w (fun q => c * f q)) q0 =
      c * DirectionalDerivatives.directional v (DirectionalDerivatives.iterDirectional w f) q0
    rw [DirectionalDerivatives.directional_iterDirectional w v hcf,
      DirectionalDerivatives.directional_iterDirectional w v hf]
    have hev : DirectionalDerivatives.directional v (fun q => c * f q) =ᶠ[𝓝 q0]
        fun q => c * DirectionalDerivatives.directional v f q := by
      filter_upwards [hf.eventually_analyticAt] with q hfq
      change fderiv ℂ (fun z => c * f z) q v = c * fderiv ℂ f q v
      rw [show (fun z => c * f z) = c • f from rfl, fderiv_const_smul hfq.differentiableAt,
        smul_apply, smul_eq_mul]
    rw [(DirectionalDerivatives.iterDirectional_congr w hev).self_of_nhds]
    exact ih (DirectionalDerivatives.analyticAt_directional hf v)

private lemma h4s_iterDirectional_sum {ι : Type*} (s : Finset ι) (w : List F1PhasePt)
    (f : ι → F1PhasePt → ℂ) {q0 : F1PhasePt} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) q0) :
    DirectionalDerivatives.iterDirectional w (fun q => ∑ i ∈ s, f i q) q0 =
      ∑ i ∈ s, DirectionalDerivatives.iterDirectional w (f i) q0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : DirectionalDerivatives.iterDirectional w (fun _ => (0 : ℂ)) q0 = 0 := by
      clear hf
      induction w generalizing q0 with
      | nil => rfl
      | cons v w ih =>
        have hev : DirectionalDerivatives.iterDirectional w (fun _ => (0 : ℂ)) =ᶠ[𝓝 q0] fun _ => 0 :=
          Filter.Eventually.of_forall fun z => ih (q0 := z)
        change fderiv ℂ (DirectionalDerivatives.iterDirectional w (fun _ => 0)) q0 v = 0
        rw [hev.fderiv_eq]; simp
    simpa using h0
  | insert i s hi ih =>
    have heq : (fun q => ∑ j ∈ insert i s, f j q) = fun q => f i q + ∑ j ∈ s, f j q :=
      funext fun q => Finset.sum_insert hi
    rw [heq, Finset.sum_insert hi,
      h4s_iterDirectional_add w (hf i (Finset.mem_insert_self i s))
        (h4s_analyticAt_sum s f q0 fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma h4s_iterDirectional_mul_zero (w : List F1PhasePt) {f g : F1PhasePt → ℂ} {q0 : F1PhasePt}
    (hf : AnalyticAt ℂ f q0) (hg : AnalyticAt ℂ g q0)
    (hvan : ∀ w1 w2 : List F1PhasePt, w1.length + w2.length ≤ w.length →
      DirectionalDerivatives.iterDirectional w1 f q0 = 0 ∨
      DirectionalDerivatives.iterDirectional w2 g q0 = 0) :
    DirectionalDerivatives.iterDirectional w (fun q => f q * g q) q0 = 0 := by
  induction w generalizing f g with
  | nil =>
    rcases hvan [] [] (le_refl 0) with h | h
    · change f q0 = 0 at h; change f q0 * g q0 = 0; rw [h, zero_mul]
    · change g q0 = 0 at h; change f q0 * g q0 = 0; rw [h, mul_zero]
  | cons v w ih =>
    have hfg : AnalyticAt ℂ (fun q => f q * g q) q0 := hf.mul hg
    change DirectionalDerivatives.directional v (DirectionalDerivatives.iterDirectional w (fun q => f q * g q)) q0 = 0
    rw [DirectionalDerivatives.directional_iterDirectional w v hfg]
    have hev : DirectionalDerivatives.directional v (fun q => f q * g q) =ᶠ[𝓝 q0]
        fun q => DirectionalDerivatives.directional v f q * g q +
          f q * DirectionalDerivatives.directional v g q := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with q hfq hgq
      change fderiv ℂ (f * g) q v =
        fderiv ℂ f q v * g q + f q * fderiv ℂ g q v
      rw [fderiv_mul hfq.differentiableAt hgq.differentiableAt, add_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [(DirectionalDerivatives.iterDirectional_congr w hev).self_of_nhds]
    have hfv := DirectionalDerivatives.analyticAt_directional hf v
    have hgv := DirectionalDerivatives.analyticAt_directional hg v
    have h1a : AnalyticAt ℂ (fun q => DirectionalDerivatives.directional v f q * g q) q0 := hfv.mul hg
    have h2a : AnalyticAt ℂ (fun q => f q * DirectionalDerivatives.directional v g q) q0 := hf.mul hgv
    rw [h4s_iterDirectional_add w h1a h2a]
    have h1 : DirectionalDerivatives.iterDirectional w
        (fun q => DirectionalDerivatives.directional v f q * g q) q0 = 0 := by
      refine ih hfv hg fun w1 w2 hlen => ?_
      have hlen' : (v :: w1).length + w2.length ≤ (v :: w).length := by simp; omega
      rcases hvan (v :: w1) w2 hlen' with h | h
      · left; rw [← DirectionalDerivatives.directional_iterDirectional w1 v hf]; exact h
      · exact Or.inr h
    have h2 : DirectionalDerivatives.iterDirectional w
        (fun q => f q * DirectionalDerivatives.directional v g q) q0 = 0 := by
      refine ih hf hgv fun w1 w2 hlen => ?_
      have hlen' : w1.length + (v :: w2).length ≤ (v :: w).length := by simp; omega
      rcases hvan w1 (v :: w2) hlen' with h | h
      · exact Or.inl h
      · right; rw [← DirectionalDerivatives.directional_iterDirectional w2 v hg]; exact h
    rw [h1, h2, add_zero]

private lemma h4s_iterDirectional_append (w1 w2 : List F1PhasePt) (f : F1PhasePt → ℂ) :
    DirectionalDerivatives.iterDirectional (w1 ++ w2) f =
      DirectionalDerivatives.iterDirectional w1 (DirectionalDerivatives.iterDirectional w2 f) := by
  induction w1 with
  | nil => rfl
  | cons v w1 ih =>
    funext q; change DirectionalDerivatives.directional v
      (DirectionalDerivatives.iterDirectional (w1 ++ w2) f) q = _
    rw [ih]; rfl

private lemma h4s_f1IterY_as_list (α : Fin 3 → ℕ) :
    ∃ l : List F1PhasePt, l.length = α 0 + α 1 + α 2 ∧
      ∀ f : F1PhasePt → ℂ, f1IterY α f = DirectionalDerivatives.iterDirectional l f := by
  have hrep : ∀ (v : F1PhasePt) (n : ℕ) (f : F1PhasePt → ℂ),
      (DirectionalDerivatives.directional v)^[n] f =
        DirectionalDerivatives.iterDirectional (List.replicate n v) f := fun v n => by
    induction n with
    | zero => intro f; rfl
    | succ n ih =>
      intro f; rw [Function.iterate_succ_apply', ih]; rfl
  refine ⟨List.replicate (α 2) (Pi.single 2 1, 0) ++
      List.replicate (α 1) (Pi.single 1 1, 0) ++
      List.replicate (α 0) (Pi.single 0 1, 0), by simp; omega, fun f => ?_⟩
  rw [h4s_iterDirectional_append, h4s_iterDirectional_append]
  simp only [f1IterY, ← hrep]
  rfl

private lemma h4s_f1IterP_as_list (α : Fin 3 → ℕ) :
    ∃ l : List F1PhasePt, l.length = α 0 + α 1 + α 2 ∧
      ∀ f : F1PhasePt → ℂ, f1IterP α f = DirectionalDerivatives.iterDirectional l f := by
  have hrep : ∀ (v : F1PhasePt) (n : ℕ) (f : F1PhasePt → ℂ),
      (DirectionalDerivatives.directional v)^[n] f =
        DirectionalDerivatives.iterDirectional (List.replicate n v) f := fun v n => by
    induction n with
    | zero => intro f; rfl
    | succ n ih =>
      intro f; rw [Function.iterate_succ_apply', ih]; rfl
  refine ⟨List.replicate (α 2) (0, Pi.single 2 1) ++
      List.replicate (α 1) (0, Pi.single 1 1) ++
      List.replicate (α 0) (0, Pi.single 0 1), by simp; omega, fun f => ?_⟩
  rw [h4s_iterDirectional_append, h4s_iterDirectional_append]
  simp only [f1IterP, ← hrep]
  rfl

private lemma h4s_vanish_prod {q0 : F1PhasePt} {M1 M2 : ℕ} {m n : ℤ} {W : Set F1PhasePt}
    {A B : F1ZSym} (hq0 : q0 ∈ W)
    (hA : f1ZIsAnalytic m W A) (hB : f1ZIsAnalytic n W B)
    (hVA : h4sVanishAt q0 M1 m A) (hVB : h4sVanishAt q0 M2 n B) :
    h4sVanishAt q0 (M1 + M2) (m + n) (f1ZProd m n A B) := by
  intro k w hlen
  have hpiece : f1Piece (f1ToDrop (m + n) (f1ZProd m n A B)) k =
      fun q => ∑ k1 ∈ Finset.range (k + 1), ∑ k2 ∈ Finset.range (k + 1 - k1),
        ∑ a0 ∈ Finset.range ((k - k1 - k2) + 1), ∑ a1 ∈ Finset.range ((k - k1 - k2) + 1 - a0),
          ((f1MultiFact ![a0, a1, (k - k1 - k2) - a0 - a1] : ℂ))⁻¹ *
            (f1IterP ![a0, a1, (k - k1 - k2) - a0 - a1] (f1Piece (f1ToDrop m A) k1) q *
             f1IterY ![a0, a1, (k - k1 - k2) - a0 - a1] (f1Piece (f1ToDrop n B) k2) q) := by
    funext q
    have hle : m + n - (k : ℤ) ≤ m + n := by omega
    have hn : (m + n - (m + n - (k : ℤ))).toNat = k := by omega
    simp only [f1Piece, f1ToDrop, f1ZProd, f1OfDrop, hle, ↓reduceIte, hn, f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => by ring
  rw [hpiece]
  have hterm_ana : ∀ k1 k2 a0 a1 : ℕ,
      AnalyticAt ℂ (fun q => ((f1MultiFact ![a0, a1, (k - k1 - k2) - a0 - a1] : ℂ))⁻¹ *
        (f1IterP ![a0, a1, (k - k1 - k2) - a0 - a1] (f1Piece (f1ToDrop m A) k1) q *
         f1IterY ![a0, a1, (k - k1 - k2) - a0 - a1] (f1Piece (f1ToDrop n B) k2) q)) q0 := by
    intro k1 k2 a0 a1
    obtain ⟨lP, _, hlP⟩ := h4s_f1IterP_as_list ![a0, a1, (k - k1 - k2) - a0 - a1]
    obtain ⟨lY, _, hlY⟩ := h4s_f1IterY_as_list ![a0, a1, (k - k1 - k2) - a0 - a1]
    rw [hlP, hlY]
    exact analyticAt_const.mul
      ((DirectionalDerivatives.analyticAt_iterDirectional lP ((hA.2.2.2.1 k1).1 q0 hq0)).mul
        (DirectionalDerivatives.analyticAt_iterDirectional lY ((hB.2.2.2.1 k2).1 q0 hq0)))
  rw [h4s_iterDirectional_sum _ w _ fun k1 _ =>
    h4s_analyticAt_sum _ _ q0 fun k2 _ =>
    h4s_analyticAt_sum _ _ q0 fun a0 _ =>
    h4s_analyticAt_sum _ _ q0 fun a1 _ => hterm_ana k1 k2 a0 a1]
  refine Finset.sum_eq_zero fun k1 hk1 => ?_
  rw [h4s_iterDirectional_sum _ w _ fun k2 _ =>
    h4s_analyticAt_sum _ _ q0 fun a0 _ =>
    h4s_analyticAt_sum _ _ q0 fun a1 _ => hterm_ana k1 k2 a0 a1]
  refine Finset.sum_eq_zero fun k2 hk2 => ?_
  rw [h4s_iterDirectional_sum _ w _ fun a0 _ =>
    h4s_analyticAt_sum _ _ q0 fun a1 _ => hterm_ana k1 k2 a0 a1]
  refine Finset.sum_eq_zero fun a0 ha0 => ?_
  rw [h4s_iterDirectional_sum _ w _ fun a1 _ => hterm_ana k1 k2 a0 a1]
  refine Finset.sum_eq_zero fun a1 ha1 => ?_
  set γ : Fin 3 → ℕ := ![a0, a1, (k - k1 - k2) - a0 - a1]
  have hk1' : k1 ≤ k := by have := Finset.mem_range.mp hk1; omega
  have hk2' : k2 ≤ k - k1 := by have := Finset.mem_range.mp hk2; omega
  have ha0' : a0 ≤ k - k1 - k2 := by have := Finset.mem_range.mp ha0; omega
  have ha1' : a1 ≤ (k - k1 - k2) - a0 := by have := Finset.mem_range.mp ha1; omega
  have hγsum : γ 0 + γ 1 + γ 2 = k - k1 - k2 := by
    change a0 + a1 + ((k - k1 - k2) - a0 - a1) = k - k1 - k2; omega
  obtain ⟨lP, hlP_len, hlP⟩ := h4s_f1IterP_as_list γ
  obtain ⟨lY, hlY_len, hlY⟩ := h4s_f1IterY_as_list γ
  have hPA : AnalyticAt ℂ (f1IterP γ (f1Piece (f1ToDrop m A) k1)) q0 := by
    rw [hlP]; exact DirectionalDerivatives.analyticAt_iterDirectional lP ((hA.2.2.2.1 k1).1 q0 hq0)
  have hYB : AnalyticAt ℂ (f1IterY γ (f1Piece (f1ToDrop n B) k2)) q0 := by
    rw [hlY]; exact DirectionalDerivatives.analyticAt_iterDirectional lY ((hB.2.2.2.1 k2).1 q0 hq0)
  have hPAYB : AnalyticAt ℂ (fun q => f1IterP γ (f1Piece (f1ToDrop m A) k1) q *
      f1IterY γ (f1Piece (f1ToDrop n B) k2) q) q0 := hPA.mul hYB
  rw [h4s_iterDirectional_const_mul w _ hPAYB]
  suffices h0 : DirectionalDerivatives.iterDirectional w
      (fun q => f1IterP γ (f1Piece (f1ToDrop m A) k1) q *
        f1IterY γ (f1Piece (f1ToDrop n B) k2) q) q0 = 0 by
    rw [h0, mul_zero]
  refine h4s_iterDirectional_mul_zero w hPA hYB fun w1 w2 hw12 => ?_
  have hsum_lt : (w1.length + lP.length + 2 * k1) + (w2.length + lY.length + 2 * k2) < M1 + M2 := by
    omega
  by_cases hlt1 : w1.length + lP.length + 2 * k1 < M1
  · left
    rw [hlP, ← h4s_iterDirectional_append]
    exact hVA k1 (w1 ++ lP) (by simpa [List.length_append] using hlt1)
  · right
    rw [hlY, ← h4s_iterDirectional_append]
    exact hVB k2 (w2 ++ lY) (by simpa [List.length_append] using (by omega : w2.length + lY.length + 2 * k2 < M2))

private def h4sPhaseToFive (q : F1PhasePt) : Fin 5 → ℂ :=
  ![q.1 0, q.1 1, q.1 2, q.2 1 / q.2 0, q.2 2 / q.2 0]

private def h4sCoordVanSym (c0 : Fin 5 → ℂ) (j : Fin 5) : F1ZSym :=
  f1OfDrop 0 (f1DropQ0 fun q => h4sPhaseToFive q j - c0 j)

private def h4sXProd (c0 : Fin 5 → ℂ) (m : ℤ) : ∀ {M : ℕ}, (Fin M → Fin 5) → F1ZSym → F1ZSym
  | 0, _, G => G
  | _ + 1, I, G => f1ZProd 0 m (h4sCoordVanSym c0 (I 0)) (h4sXProd c0 m (fun a => I a.succ) G)

private lemma h4s_hadamard_1 {c0 : Fin 5 → ℂ} {δ : ℝ} (hδ : 0 < δ) {h : (Fin 5 → ℂ) → ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball c0 δ)) :
    ∃ g : Fin 5 → (Fin 5 → ℂ) → ℂ,
      (∀ j : Fin 5, AnalyticOnNhd ℂ (g j) (Metric.ball c0 δ)) ∧
      ∀ x ∈ Metric.ball c0 δ, h x = h c0 + ∑ j : Fin 5, (x j - c0 j) * g j x := by
  let blend : ℕ → (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun k x i => if (i : ℕ) < k then x i else c0 i
  have hblend_ball : ∀ k (x : Fin 5 → ℂ), x ∈ Metric.ball c0 δ → blend k x ∈ Metric.ball c0 δ := by
    intro k x hx
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ] at hx ⊢
    intro i; change ‖(if (i : ℕ) < k then x i else c0 i) - c0 i‖ < δ; split_ifs
    · exact hx i
    · simpa [sub_self] using hδ
  have hblend_ana : ∀ k, AnalyticOnNhd ℂ (blend k) Set.univ := fun k => by
    let L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) :=
      ({ toFun := fun x i => if (i : ℕ) < k then x i else 0
         map_add' := fun x y => by funext i; change (if (i : ℕ) < k then x i + y i else 0) = (if (i : ℕ) < k then x i else 0) + (if (i : ℕ) < k then y i else 0); split_ifs <;> simp
         map_smul' := fun c x => by funext i; change (if (i : ℕ) < k then c * x i else 0) = c * (if (i : ℕ) < k then x i else 0); split_ifs <;> simp } :
        (Fin 5 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ)).toContinuousLinearMap
    let b : Fin 5 → ℂ := fun i => if (i : ℕ) < k then 0 else c0 i
    have heq : blend k = fun x => L x + b := by
      funext x i; change (if (i : ℕ) < k then x i else c0 i) = (if (i : ℕ) < k then x i else 0) + (if (i : ℕ) < k then 0 else c0 i); split_ifs <;> simp
    rw [heq]; exact fun x _ => (L.analyticAt x).add analyticAt_const
  have hstep : ∀ k : Fin 5, ∃ gk : (Fin 5 → ℂ) → ℂ,
      AnalyticOnNhd ℂ gk (Metric.ball c0 δ) ∧
      ∀ x ∈ Metric.ball c0 δ, h (blend ((k : ℕ) + 1) x) - h (blend k x) = (x k - c0 k) * gk x := by
    intro k
    let upd : ℂ × (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun p => Function.update (blend k p.2) k (c0 k + p.1)
    have hop : ∀ p ∈ Metric.ball (0 : ℂ) δ ×ˢ Metric.ball c0 δ, upd p ∈ Metric.ball c0 δ := by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      rw [Metric.mem_ball, dist_zero_right] at hs
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ] at hx ⊢
      intro i; change ‖Function.update (blend k x) k (c0 k + s) i - c0 i‖ < δ
      by_cases hik : i = k
      · subst hik; simpa [Function.update_self] using hs
      · rw [Function.update_of_ne hik]; dsimp only [blend]; split_ifs
        · exact hx i
        · simpa [sub_self] using hδ
    have hupd_ana : AnalyticOnNhd ℂ upd (Metric.ball (0 : ℂ) δ ×ˢ Metric.ball c0 δ) := by
      let L : (ℂ × (Fin 5 → ℂ)) →L[ℂ] (Fin 5 → ℂ) :=
        ({ toFun := fun p i => if i = k then p.1 else if (i : ℕ) < k then p.2 i else 0
           map_add' := fun p q => by funext i; change (if i = k then p.1 + q.1 else if (i : ℕ) < k then p.2 i + q.2 i else 0) = (if i = k then p.1 else if (i : ℕ) < k then p.2 i else 0) + (if i = k then q.1 else if (i : ℕ) < k then q.2 i else 0); split_ifs <;> simp
           map_smul' := fun c p => by funext i; change (if i = k then c * p.1 else if (i : ℕ) < k then c * p.2 i else 0) = c * (if i = k then p.1 else if (i : ℕ) < k then p.2 i else 0); split_ifs <;> simp } :
          (ℂ × (Fin 5 → ℂ)) →ₗ[ℂ] (Fin 5 → ℂ)).toContinuousLinearMap
      let b : Fin 5 → ℂ := fun i => if i = k then c0 k else if (i : ℕ) < k then 0 else c0 i
      have heq : upd = fun p => L p + b := by
        funext p i; change Function.update (blend k p.2) k (c0 k + p.1) i =
          (if i = k then p.1 else if (i : ℕ) < k then p.2 i else 0) +
          (if i = k then c0 k else if (i : ℕ) < k then 0 else c0 i)
        by_cases hik : i = k
        · subst hik; simp [Function.update_self, add_comm]
        · rw [Function.update_of_ne hik]; dsimp only [blend]; simp only [hik, ↓reduceIte]; split_ifs <;> simp
      rw [heq]; exact fun p _ => (L.analyticAt p).add analyticAt_const
    let F : ℂ × (Fin 5 → ℂ) → ℂ := fun p => h (upd p) - h (blend k p.2)
    have hF_ana : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) δ ×ˢ Metric.ball c0 δ) := fun p hp =>
      ((hh _ (hop p hp)).comp (hupd_ana p hp)).sub
        (AnalyticAt.comp (f := fun z : ℂ × (Fin 5 → ℂ) => blend k z.2)
          (hh _ (hblend_ball k p.2 hp.2))
          (AnalyticAt.comp (f := Prod.snd) (hblend_ana k p.2 trivial) analyticAt_snd))
    have hF0 : ∀ x ∈ Metric.ball c0 δ, F (0, x) = 0 := fun x _ => by
      have hu0 : upd (0, x) = blend k x := by
        funext i; dsimp only [upd, blend]
        by_cases hik : i = k
        · subst hik; simp [Function.update_self]
        · rw [Function.update_of_ne hik]
      simp [F, hu0]
    obtain ⟨G, hG_ana, hG_mul, _⟩ := h4s_analytic_div_s_gen hδ Metric.isOpen_ball hF_ana hF0
    refine ⟨fun x => G (x k - c0 k, x), fun x hx => ?_, fun x hx => ?_⟩
    · have hxk : x k - c0 k ∈ Metric.ball (0 : ℂ) δ := by
        rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ] at hx
        simpa [Metric.mem_ball, dist_zero_right] using hx k
      exact AnalyticAt.comp (f := fun z : Fin 5 → ℂ => (z k - c0 k, z))
        (hG_ana (x k - c0 k, x) ⟨hxk, hx⟩)
        (h4s_analyticAt_prod (((ContinuousLinearMap.proj (R := ℂ) k).analyticAt x).sub analyticAt_const)
          analyticAt_id)
    · have hxk : x k - c0 k ∈ Metric.ball (0 : ℂ) δ := by
        rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hδ] at hx
        simpa [Metric.mem_ball, dist_zero_right] using hx k
      have hupd_eq : upd (x k - c0 k, x) = blend ((k : ℕ) + 1) x := by
        funext i; dsimp only [upd, blend]
        by_cases hik : i = k
        · subst hik; simp [Function.update_self]
        · rw [Function.update_of_ne hik]
          have hne : (i : ℕ) ≠ (k : ℕ) := fun h => hik (Fin.ext h)
          have hiff : (i : ℕ) < (k : ℕ) + 1 ↔ (i : ℕ) < (k : ℕ) := by omega
          simp [hiff]
      simpa only [F, hupd_eq, smul_eq_mul] using hG_mul (x k - c0 k, x) ⟨hxk, hx⟩
  choose g hg_ana hg_eq using hstep
  refine ⟨g, hg_ana, fun x hx => ?_⟩
  have htele : ∑ k : Fin 5, (h (blend ((k : ℕ) + 1) x) - h (blend k x)) = h (blend 5 x) - h (blend 0 x) := by
    simp [Fin.sum_univ_five]; ring
  have hb5 : blend 5 x = x := by funext i; simp [blend, i.isLt]
  have hb0 : blend 0 x = c0 := by funext i; simp [blend]
  have hsum : ∑ j : Fin 5, (x j - c0 j) * g j x = h x - h c0 := by
    calc ∑ j : Fin 5, (x j - c0 j) * g j x
        = ∑ j : Fin 5, (h (blend ((j : ℕ) + 1) x) - h (blend j x)) :=
          Finset.sum_congr rfl fun j _ => (hg_eq j x hx).symm
      _ = h (blend 5 x) - h (blend 0 x) := htele
      _ = h x - h c0 := by rw [hb5, hb0]
  linear_combination -hsum

private lemma h4s_hadamard_M {c0 : Fin 5 → ℂ} {δ : ℝ} (hδ : 0 < δ) :
    ∀ (M : ℕ) (h : (Fin 5 → ℂ) → ℂ),
      AnalyticOnNhd ℂ h (Metric.ball c0 δ) →
      ∃ (p : (Fin 5 → ℂ) → ℂ) (g : (Fin M → Fin 5) → (Fin 5 → ℂ) → ℂ),
        AnalyticOnNhd ℂ p Set.univ ∧
        (∀ I, AnalyticOnNhd ℂ (g I) (Metric.ball c0 δ)) ∧
        ∀ x ∈ Metric.ball c0 δ,
          h x = p x + ∑ I : Fin M → Fin 5, (∏ a : Fin M, (x (I a) - c0 (I a))) * g I x := by
  intro M
  induction M with
  | zero =>
    intro h hh
    refine ⟨fun _ => 0, fun _ => h, analyticOnNhd_const, fun _ => hh, fun x _ => ?_⟩
    rw [Fintype.sum_unique]; simp
  | succ M ih =>
    intro h hh
    obtain ⟨p, g, hp_ana, hg_ana, hh_eq⟩ := ih h hh
    choose g1 hg1_ana hg1_eq using fun I : Fin M → Fin 5 => h4s_hadamard_1 hδ (hg_ana I)
    let p' : (Fin 5 → ℂ) → ℂ := fun x =>
      p x + ∑ I : Fin M → Fin 5, (∏ a : Fin M, (x (I a) - c0 (I a))) * g I c0
    let g' : (Fin (M + 1) → Fin 5) → (Fin 5 → ℂ) → ℂ := fun J x =>
      g1 (fun a => J a.succ) (J 0) x
    have hp'_ana : AnalyticOnNhd ℂ p' Set.univ := fun x _ => by
      refine (hp_ana x trivial).add (h4s_analyticAt_sum _ _ x fun I _ => ?_)
      have hprod_ana : AnalyticAt ℂ (fun z : Fin 5 → ℂ => ∏ a : Fin M, (z (I a) - c0 (I a))) x := by
        have : ∀ s : Finset (Fin M), AnalyticAt ℂ (fun z : Fin 5 → ℂ => ∏ a ∈ s, (z (I a) - c0 (I a))) x := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simpa using (analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ)) (x := x))
          | insert a s ha ihs =>
            have : (fun z : Fin 5 → ℂ => ∏ b ∈ insert a s, (z (I b) - c0 (I b))) =
                fun z => (z (I a) - c0 (I a)) * ∏ b ∈ s, (z (I b) - c0 (I b)) :=
              funext fun z => Finset.prod_insert ha
            rw [this]
            exact (((ContinuousLinearMap.proj (R := ℂ) (I a)).analyticAt x).sub analyticAt_const).mul ihs
        exact this Finset.univ
      exact hprod_ana.mul analyticAt_const
    refine ⟨p', g', hp'_ana, fun J => hg1_ana (fun a => J a.succ) (J 0), fun x hx => ?_⟩
    rw [hh_eq x hx]
    have hsplit : ∑ J : Fin (M + 1) → Fin 5, (∏ a : Fin (M + 1), (x (J a) - c0 (J a))) * g' J x =
        ∑ I : Fin M → Fin 5, (∏ a : Fin M, (x (I a) - c0 (I a))) *
          ∑ j : Fin 5, (x j - c0 j) * g1 I j x := by
      let e : (Fin 5 × (Fin M → Fin 5)) ≃ (Fin (M + 1) → Fin 5) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun J => (J 0, fun a => J a.succ)
          left_inv := fun ⟨j, I⟩ => by ext <;> simp [Fin.cons]
          right_inv := fun J => by funext a; refine Fin.cases ?_ ?_ a <;> simp [Fin.cons] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [e, g', Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    rw [hsplit]
    dsimp only [p']
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← mul_add, ← hg1_eq I x hx]

private lemma h4s_sym_decomp (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {q0 : F1PhasePt} (_hq0_sec : q0 ∈ f1ConicSector) {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    let c0 : Fin 5 → ℂ := h4sPhaseToFive q0
    let W_src : Set F1PhasePt := {q ∈ f1ConicSector | h4sPhaseToFive q ∈ Metric.ball c0 δ}
    ∀ (n : ℕ) (m : ℤ) (P : F1ZSym),
      f1ZIsAnalytic m W_src P →
      ∃ (P_glob : F1ZSym) (G : List (ℤ × (Fin M → Fin 5) × F1ZSym)) (R_low : F1ZSym),
        f1ZIsAnalytic m f1ConicSector P_glob ∧
        (∀ e ∈ G, e.1 ≤ m ∧ f1ZIsAnalytic e.1 W_src e.2.2) ∧
        f1ZIsAnalytic (m - (n : ℤ)) W_src R_low ∧
        f1ZEqOn W_src P
          (f1ZAdd P_glob (f1ZAdd (G.foldr (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero) R_low)) := by
  intro c0 W_src
  have hOsec : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hCsec : f1IsConic f1ConicSector := fun q hq c hc => mul_ne_zero hc hq
  have hFive_ana : AnalyticOnNhd ℂ h4sPhaseToFive f1ConicSector := fun q hq => by
    have h0 : q.2 0 ≠ 0 := hq
    have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.1 i) q := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
    have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.2 i) q := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
    exact h4s_analyticAt_fin5 (hy 0) (hy 1) (hy 2) ((hp 1).div (hp 0) h0) ((hp 2).div (hp 0) h0)
  have hFive_scale : ∀ (q : F1PhasePt) {c : ℂ}, c ≠ 0 → h4sPhaseToFive (q.1, c • q.2) = h4sPhaseToFive q :=
    fun q {c} hc => by funext i; fin_cases i <;> simp [h4sPhaseToFive, mul_div_mul_left _ _ hc]
  have hOW : IsOpen W_src := hFive_ana.continuousOn.isOpen_inter_preimage hOsec Metric.isOpen_ball
  have hCW : f1IsConic W_src := fun q hq c hc => ⟨mul_ne_zero hc hq.1, by rw [hFive_scale q hc]; exact hq.2⟩
  have hCoord_ana : ∀ j : Fin 5, f1ZIsAnalytic 0 f1ConicSector (h4sCoordVanSym c0 j) := fun j =>
    h4s_f1ZIsAnalytic_ofDropQ0 hOsec hCsec
      (fun q hq => (((ContinuousLinearMap.proj (R := ℂ) j).analyticAt _).comp (hFive_ana q hq)).sub analyticAt_const)
      (fun q _ c hc => by simp [hFive_scale q hc])
  have hXProd_ana : ∀ (M' : ℕ) (m' : ℤ) (I : Fin M' → Fin 5) (G : F1ZSym),
      f1ZIsAnalytic m' W_src G → f1ZIsAnalytic m' W_src (h4sXProd c0 m' I G) := by
    intro M'
    induction M' with
    | zero => intro _ _ _ hG; exact hG
    | succ M' ih =>
      intro m' I G hG
      have h1 := h4s_f1ZProd_analytic hF1
        (h4s_f1ZIsAnalytic_mono hOW hCW (fun _ h => h.1) (hCoord_ana (I 0)))
        (ih m' (fun a => I a.succ) G hG)
      simpa [zero_add, h4sXProd] using h1
  have hXProd_prin : ∀ (M' : ℕ) (m' : ℤ) (I : Fin M' → Fin 5) (G : F1ZSym) (q : F1PhasePt),
      h4sXProd c0 m' I G m' q.1 q.2 = (∏ a : Fin M', (h4sPhaseToFive q (I a) - c0 (I a))) * G m' q.1 q.2 := by
    intro M'
    induction M' with
    | zero => intro _ _ _ _; simp [h4sXProd]
    | succ M' ih =>
      intro m' I G q
      have hprod0 : ∀ (A B : F1ZSym),
          f1ZProd 0 m' A B m' q.1 q.2 = A 0 q.1 q.2 * B m' q.1 q.2 := fun A B => by
        simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1IterP, f1IterY, f1Piece, f1ToDrop, f1MultiFact]
      rw [h4sXProd, hprod0, ih m' (fun a => I a.succ) G q, Fin.prod_univ_succ]
      simp only [h4sCoordVanSym, f1OfDrop, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, f1DropQ0]
      ring
  intro n
  induction n with
  | zero =>
    intro m P hP
    refine ⟨f1ZZero, [], P, h4s_f1ZIsAnalytic_zero hOsec hCsec m, fun _ he => by simp at he,
      by simpa using hP, fun d q _ => by simp [f1ZAdd, f1ZZero]⟩
  | succ n ih =>
    intro m P hP
    obtain ⟨P_glob, G, R_low, hPg, hG, hR, hEq⟩ := ih m P hP
    set m' : ℤ := m - (n : ℤ)
    let hfun : (Fin 5 → ℂ) → ℂ := fun x => R_low m' ![x 0, x 1, x 2] ![1, x 3, x 4]
    have hh_ana : AnalyticOnNhd ℂ hfun (Metric.ball c0 δ) := by
      intro x hx
      let emb : (Fin 5 → ℂ) → F1PhasePt := fun z => (![z 0, z 1, z 2], ![1, z 3, z 4])
      have hemb_mem : emb x ∈ W_src := by
        refine ⟨one_ne_zero, ?_⟩
        have hfive : h4sPhaseToFive (emb x) = x := by
          funext i; fin_cases i <;> simp [h4sPhaseToFive, emb]
        rwa [hfive]
      have hemb_ana : AnalyticAt ℂ emb x :=
        h4s_analyticAt_prod
          (h4s_analyticAt_fin3 ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 5)).analyticAt x)
            ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 5)).analyticAt x)
            ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 5)).analyticAt x))
          (h4s_analyticAt_fin3 analyticAt_const
            ((ContinuousLinearMap.proj (R := ℂ) (3 : Fin 5)).analyticAt x)
            ((ContinuousLinearMap.proj (R := ℂ) (4 : Fin 5)).analyticAt x))
      have hfun_eq : hfun = f1Piece (f1ToDrop m' R_low) 0 ∘ emb :=
        funext fun z => by simp [hfun, emb, f1Piece, f1ToDrop]
      rw [hfun_eq]
      exact AnalyticAt.comp (f := emb) ((hR.2.2.2.1 0).1 (emb x) hemb_mem) hemb_ana
    obtain ⟨p, g, hp_ana, hg_ana, hh_eq⟩ := h4s_hadamard_M hδ M hfun hh_ana
    let liftSym : ((Fin 5 → ℂ) → ℂ) → F1ZSym := fun f =>
      f1OfDrop m' (f1DropQ0 fun q => (q.2 0) ^ m' * f (h4sPhaseToFive q))
    have hlift_ana : ∀ (U : Set F1PhasePt) (hOU : IsOpen U) (hCU : f1IsConic U) (hUs : U ⊆ f1ConicSector)
        (f : (Fin 5 → ℂ) → ℂ), (∀ q ∈ U, AnalyticAt ℂ f (h4sPhaseToFive q)) →
        f1ZIsAnalytic m' U (liftSym f) := fun U hOU hCU hUs f hf =>
      h4s_f1ZIsAnalytic_ofDropQ0 hOU hCU
        (fun q hq => (AnalyticAt.zpow (n := m') ((((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
            (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q)) (hUs hq)).mul
          ((hf q hq).comp (hFive_ana q (hUs hq))))
        (fun q hq c hc => by
          change (c * q.2 0) ^ m' * f (h4sPhaseToFive (q.1, c • q.2)) = _
          rw [mul_zpow, hFive_scale q hc]; ring)
    let P_glob1 : F1ZSym := liftSym p
    have hPg1_ana : f1ZIsAnalytic m' f1ConicSector P_glob1 :=
      hlift_ana f1ConicSector hOsec hCsec Set.Subset.rfl p fun q _ => hp_ana _ trivial
    let G_list1 : List (ℤ × (Fin M → Fin 5) × F1ZSym) :=
      (Finset.univ : Finset (Fin M → Fin 5)).toList.map fun I => (m', I, liftSym (g I))
    have hG1_ana : ∀ e ∈ G_list1, e.1 ≤ m ∧ f1ZIsAnalytic e.1 W_src e.2.2 := by
      intro e he
      simp only [G_list1, List.mem_map] at he
      obtain ⟨I, _, rfl⟩ := he
      exact ⟨by omega, hlift_ana W_src hOW hCW (fun _ h => h.1) (g I) fun q hq => hg_ana I _ hq.2⟩
    let sumG1 : F1ZSym := G_list1.foldr (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero
    have hsumG1_ana : f1ZIsAnalytic m' W_src sumG1 := by
      have hfold : ∀ l : List (Fin M → Fin 5),
          f1ZIsAnalytic m' W_src
            ((l.map fun I => (m', I, liftSym (g I))).foldr
              (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero) := fun l => by
        induction l with
        | nil => exact h4s_f1ZIsAnalytic_zero hOW hCW m'
        | cons I l ihl =>
          exact h4s_f1ZIsAnalytic_add
            (hXProd_ana M m' I _ (hlift_ana W_src hOW hCW (fun _ h => h.1) (g I) fun q hq => hg_ana I _ hq.2))
            ihl
      exact hfold _
    have hsumG1_eval : ∀ q ∈ W_src,
        sumG1 m' q.1 q.2 = ∑ I : Fin M → Fin 5,
          (∏ a : Fin M, (h4sPhaseToFive q (I a) - c0 (I a))) * ((q.2 0) ^ m' * g I (h4sPhaseToFive q)) := by
      intro q _
      have hfold_eval : ∀ (l : List (Fin M → Fin 5)),
          ((l.map fun I => (m', I, liftSym (g I))).foldr
            (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero) m' q.1 q.2 =
          (l.map fun I => (∏ a : Fin M, (h4sPhaseToFive q (I a) - c0 (I a))) *
            ((q.2 0) ^ m' * g I (h4sPhaseToFive q))).sum := fun l => by
        induction l with
        | nil => rfl
        | cons I l ihl =>
          simp only [List.map_cons, List.foldr_cons, List.sum_cons, f1ZAdd]
          rw [hXProd_prin M m' I _ q, ihl]
          simp only [liftSym, f1OfDrop, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, f1DropQ0]
      dsimp only [sumG1, G_list1]; rw [hfold_eval]
      have htoList : ∀ (f : (Fin M → Fin 5) → ℂ),
          ((Finset.univ : Finset (Fin M → Fin 5)).toList.map f).sum = ∑ I : Fin M → Fin 5, f I := by
        intro f; rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      exact htoList _
    let R_low' : F1ZSym := f1ZSub R_low (f1ZAdd P_glob1 sumG1)
    have hR'_ana_m' : f1ZIsAnalytic m' W_src R_low' :=
      h4s_f1ZIsAnalytic_sub hR
        (h4s_f1ZIsAnalytic_add (h4s_f1ZIsAnalytic_mono hOW hCW (fun _ h => h.1) hPg1_ana) hsumG1_ana)
    have hR'_zero : ∀ q ∈ W_src, R_low' m' q.1 q.2 = 0 := by
      intro q hq
      have hhom := (hR.2.2.2.1 0).2 (q.1, ![1, q.2 1 / q.2 0, q.2 2 / q.2 0])
        (by
          have hs : (q.1, (q.2 0)⁻¹ • q.2) ∈ W_src := hCW q hq (q.2 0)⁻¹ (inv_ne_zero hq.1)
          have heq : (q.1, ![1, q.2 1 / q.2 0, q.2 2 / q.2 0]) = (q.1, (q.2 0)⁻¹ • q.2) := by
            refine Prod.ext rfl ?_; funext i; fin_cases i <;>
              simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq.1, div_eq_inv_mul]
          rwa [heq]) (q.2 0) hq.1
      have hq_eq : (q.2 0) • (![1, q.2 1 / q.2 0, q.2 2 / q.2 0] : F1Coord) = q.2 := by
        funext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hq.1]
      have hR_val : R_low m' q.1 q.2 = (q.2 0) ^ m' * hfun (h4sPhaseToFive q) := by
        simp only [f1Piece, f1ToDrop, Nat.cast_zero, sub_zero, hq_eq] at hhom
        rw [hhom]; congr 1
        dsimp only [hfun, h4sPhaseToFive]
        congr 1
        funext i; fin_cases i <;> rfl
      simp only [R_low', f1ZSub, f1ZAdd, hR_val, hsumG1_eval q hq]
      simp only [P_glob1, liftSym, f1OfDrop, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, f1DropQ0]
      rw [hh_eq (h4sPhaseToFive q) hq.2, mul_add, Finset.mul_sum]
      have hsum_eq : (∑ I : Fin M → Fin 5, (q.2 0) ^ m' *
          ((∏ a : Fin M, (h4sPhaseToFive q (I a) - c0 (I a))) * g I (h4sPhaseToFive q))) =
          ∑ I : Fin M → Fin 5, (∏ a : Fin M, (h4sPhaseToFive q (I a) - c0 (I a))) *
            ((q.2 0) ^ m' * g I (h4sPhaseToFive q)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum_eq]; ring
    have hR'_ana : f1ZIsAnalytic (m - ((n + 1 : ℕ) : ℤ)) W_src R_low' := by
      have heq : m - ((n + 1 : ℕ) : ℤ) = m' - 1 := by omega
      rw [heq]; exact h4s_f1ZIsAnalytic_drop_down hR'_ana_m' hR'_zero
    refine ⟨f1ZAdd P_glob P_glob1, G ++ G_list1, R_low',
      h4s_f1ZIsAnalytic_add hPg (h4s_f1ZIsAnalytic_shift_up (by omega : m' ≤ m) hPg1_ana),
      fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · exact hG e h1
        · exact hG1_ana e h2,
      hR'_ana, fun d q hq => ?_⟩
    have hfold_app : ∀ (l1 l2 : List (ℤ × (Fin M → Fin 5) × F1ZSym)),
        ((l1 ++ l2).foldr (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero) d q.1 q.2 =
        (l1.foldr (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero) d q.1 q.2 +
        (l2.foldr (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero) d q.1 q.2 := by
      intro l1 l2; induction l1 with
      | nil => simp [f1ZZero]
      | cons a l1 ihl => simp only [List.cons_append, List.foldr_cons, f1ZAdd, ihl]; ring
    rw [hEq d q hq]
    simp only [f1ZAdd, R_low', f1ZSub, sumG1, hfold_app]
    ring

/-- Pure black-box sheaf-local two-sided inverse upgrade: upgrades a global inverse `ψ (φ P) = P`
on `U_src` to ALL conic open sub-pairs `(V_src, V_tgt, V_rev)`. -/
private lemma h4s_sheaf_inv_upgrade (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U_src U_tgt U_rev : Set F1PhasePt} {Φ ΦInv : F1PhasePt → F1PhasePt}
    {φ ψ : F1ZSym → F1ZSym}
    (hOsrc : IsOpen U_src) (hCsrc : f1IsConic U_src) (hSsrc : U_src ⊆ f1ConicSector)
    (hSrev : U_rev ⊆ f1ConicSector)
    (hΦ_cont : ContinuousOn Φ U_tgt) (hΦInv_cont : ContinuousOn ΦInv U_rev)
    (hΦ_scale : ∀ q ∈ U_tgt, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2))
    (hΦInv_scale : ∀ q ∈ U_rev, ∀ c : ℂ, c ≠ 0 → ΦInv (q.1, c • q.2) = ((ΦInv q).1, c • (ΦInv q).2))
    (hInv_pt : ∀ q ∈ U_rev, Φ (ΦInv q) = q)
    (hφ : f1IsSheafLocalOpMap U_src U_tgt φ Φ)
    (hψ : f1IsSheafLocalOpMap U_tgt U_rev ψ ΦInv)
    (hGlob : ∀ m P, f1ZIsAnalytic m U_src P → f1ZEqOn U_rev (ψ (φ P)) P)
    {V_src V_tgt V_rev : Set F1PhasePt}
    (hOVs : IsOpen V_src) (hCVs : f1IsConic V_src) (hVs : V_src ⊆ U_src)
    (hOVt : IsOpen V_tgt) (hCVt : f1IsConic V_tgt) (hVt : V_tgt ⊆ U_tgt)
    (hOVr : IsOpen V_rev) (hCVr : f1IsConic V_rev) (hVr : V_rev ⊆ U_rev) (hVrs : V_rev ⊆ V_src)
    (hMaps1 : Set.MapsTo Φ V_tgt V_src) (hMaps2 : Set.MapsTo ΦInv V_rev V_tgt)
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m V_src P) :
    f1ZEqOn V_rev (ψ (φ P)) P := by
  have hOsec : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hCsec : f1IsConic f1ConicSector := fun q hq c hc => mul_ne_zero hc hq
  have hFive_ana : AnalyticOnNhd ℂ h4sPhaseToFive f1ConicSector := fun q hq => by
    have h0 : q.2 0 ≠ 0 := hq
    have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.1 i) q := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
    have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.2 i) q := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
    exact h4s_analyticAt_fin5 (hy 0) (hy 1) (hy 2) ((hp 1).div (hp 0) h0) ((hp 2).div (hp 0) h0)
  have hFive_scale : ∀ (q : F1PhasePt) {c : ℂ}, c ≠ 0 → h4sPhaseToFive (q.1, c • q.2) = h4sPhaseToFive q :=
    fun q {c} hc => by funext i; fin_cases i <;> simp [h4sPhaseToFive, mul_div_mul_left _ _ hc]
  have hφV := hφ V_src V_tgt hOVs hCVs hVs hOVt hCVt hVt hMaps1
  have hψV := hψ V_tgt V_rev hOVt hCVt hVt hOVr hCVr hVr hMaps2
  have hψφP_ana : f1ZIsAnalytic m V_rev (ψ (φ P)) :=
    (hψV.2.2.2.2.1 m _ (hφV.2.2.2.2.1 m P hP).1).1
  intro d q0 hq0
  by_cases hdm : m < d
  · rw [hψφP_ana.1 d hdm q0 hq0, hP.1 d hdm q0 (hVrs hq0)]
  · push Not at hdm
    set r : ℕ := (m - d).toNat
    have hdr : d = m - (r : ℤ) := by omega
    have hq0_sec : q0 ∈ f1ConicSector := hSrev (hVr hq0)
    let c0 : Fin 5 → ℂ := h4sPhaseToFive q0
    -- Choose small conic open W_src around q0 inside V_src
    have hnb_src : ∃ δ : ℝ, 0 < δ ∧
        {q ∈ f1ConicSector | h4sPhaseToFive q ∈ Metric.ball c0 δ} ⊆ V_src := by
      let emb : (Fin 5 → ℂ) → F1PhasePt := fun z => (![z 0, z 1, z 2], ![1, z 3, z 4])
      have hemb_cont : Continuous emb :=
        (continuous_pi fun i => by fin_cases i <;> exact continuous_apply _).prodMk
          (continuous_pi fun i => by
            fin_cases i
            · exact continuous_const
            · exact continuous_apply 3
            · exact continuous_apply 4)
      have hemb_q0 : emb c0 ∈ V_src := by
        have hs : (q0.1, (q0.2 0)⁻¹ • q0.2) ∈ V_src := hCVs q0 (hVrs hq0) (q0.2 0)⁻¹ (inv_ne_zero hq0_sec)
        have heq : emb c0 = (q0.1, (q0.2 0)⁻¹ • q0.2) := by
          apply Prod.ext
          · funext i; fin_cases i <;> rfl
          · funext i; fin_cases i <;>
              simp [emb, c0, h4sPhaseToFive, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq0_sec, div_eq_inv_mul]
        rwa [heq]
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (hOVs.preimage hemb_cont) c0 hemb_q0
      refine ⟨δ, hδ, fun q hq => ?_⟩
      have h1 : emb (h4sPhaseToFive q) ∈ V_src := hδ_sub hq.2
      have h2 : (q.1, q.2 0 • (emb (h4sPhaseToFive q)).2) = q := by
        refine Prod.ext rfl ?_; funext i; fin_cases i <;>
          simp [emb, h4sPhaseToFive, Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hq.1]
      have h3 : (emb (h4sPhaseToFive q)).1 = q.1 := by funext i; fin_cases i <;> rfl
      have h4 := hCVs (emb (h4sPhaseToFive q)) h1 (q.2 0) hq.1
      rwa [h3, h2] at h4
    obtain ⟨δ, hδ, hWsrc_sub⟩ := hnb_src
    let W_src : Set F1PhasePt := {q ∈ f1ConicSector | h4sPhaseToFive q ∈ Metric.ball c0 δ}
    have hOWs : IsOpen W_src := hFive_ana.continuousOn.isOpen_inter_preimage hOsec Metric.isOpen_ball
    have hCWs : f1IsConic W_src := fun q hq c hc => ⟨mul_ne_zero hc hq.1, by rw [hFive_scale q hc]; exact hq.2⟩
    have hq0_Ws : q0 ∈ W_src := ⟨hq0_sec, Metric.mem_ball_self hδ⟩
    let W_tgt : Set F1PhasePt := V_tgt ∩ Φ ⁻¹' W_src
    have hOWt : IsOpen W_tgt := (hΦ_cont.mono hVt).isOpen_inter_preimage hOVt hOWs
    have hCWt : f1IsConic W_tgt := fun q hq c hc =>
      ⟨hCVt q hq.1 c hc, by
        show Φ (q.1, c • q.2) ∈ W_src
        rw [hΦ_scale q (hVt hq.1) c hc]; exact hCWs (Φ q) hq.2 c hc⟩
    let W_rev : Set F1PhasePt := V_rev ∩ ΦInv ⁻¹' W_tgt
    have hOWr : IsOpen W_rev := (hΦInv_cont.mono hVr).isOpen_inter_preimage hOVr hOWt
    have hCWr : f1IsConic W_rev := fun q hq c hc =>
      ⟨hCVr q hq.1 c hc, by
        show ΦInv (q.1, c • q.2) ∈ W_tgt
        rw [hΦInv_scale q (hVr hq.1) c hc]; exact hCWt (ΦInv q) hq.2 c hc⟩
    have hq0_Wr : q0 ∈ W_rev :=
      ⟨hq0, hMaps2 hq0, by show Φ (ΦInv q0) ∈ W_src; rw [hInv_pt q0 (hVr hq0)]; exact hq0_Ws⟩
    have hφW := hφ W_src W_tgt hOWs hCWs (hWsrc_sub.trans hVs) hOWt hCWt (Set.inter_subset_left.trans hVt)
      (fun _ h => h.2)
    have hψW := hψ W_tgt W_rev hOWt hCWt (Set.inter_subset_left.trans hVt) hOWr hCWr
      (Set.inter_subset_left.trans hVr) (fun _ h => h.2)
    -- Apply decomposition on W_src with n := r + 1 and M := 2 * r + 1
    let M : ℕ := 2 * r + 1
    obtain ⟨P_glob, G, R_low, hPg, hG, hR, hDecomp⟩ :=
      h4s_sym_decomp hF1 hq0_sec hδ M (r + 1) m P (h4s_f1ZIsAnalytic_mono hOWs hCWs hWsrc_sub hP)
    -- Helper: both XProd and ψ (φ XProd) vanish to order M at q0
    have hCoord_ana : ∀ j : Fin 5, f1ZIsAnalytic 0 f1ConicSector (h4sCoordVanSym c0 j) := fun j =>
      h4s_f1ZIsAnalytic_ofDropQ0 hOsec hCsec
        (fun q hq => (((ContinuousLinearMap.proj (R := ℂ) j).analyticAt _).comp (hFive_ana q hq)).sub analyticAt_const)
        (fun q _ c hc => by simp [hFive_scale q hc])
    have hCoord_van : ∀ j : Fin 5, h4sVanishAt q0 1 0 (h4sCoordVanSym c0 j) := fun j k w hlen => by
      have hk : k = 0 := by omega
      have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hk; subst hw
      simp [DirectionalDerivatives.iterDirectional, f1Piece, f1ToDrop, h4sCoordVanSym, f1OfDrop, f1DropQ0, c0]
    have hψφCoord_van : ∀ j : Fin 5, h4sVanishAt q0 1 0 (ψ (φ (h4sCoordVanSym c0 j))) := fun j k w hlen => by
      have hk : k = 0 := by omega
      have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hk; subst hw
      have hX_Ws := h4s_f1ZIsAnalytic_mono hOWs hCWs (fun _ h => h.1) (hCoord_ana j)
      have hφX := hφW.2.2.2.2.1 0 _ hX_Ws
      have hψφX := hψW.2.2.2.2.1 0 _ hφX.1
      change f1Principal 0 (ψ (φ (h4sCoordVanSym c0 j))) q0 = 0
      rw [hψφX.2 q0 hq0_Wr]; dsimp only
      rw [hφX.2 (ΦInv q0) hq0_Wr.2]; dsimp only
      rw [hInv_pt q0 (hVr hq0)]
      simp [f1Principal, h4sCoordVanSym, f1OfDrop, f1DropQ0, c0]
    have hXProd_both_van : ∀ (e : ℤ × (Fin M → Fin 5) × F1ZSym),
        e.1 ≤ m → f1ZIsAnalytic e.1 W_src e.2.2 →
        h4sXProd c0 e.1 e.2.1 e.2.2 d q0.1 q0.2 = 0 ∧
        ψ (φ (h4sXProd c0 e.1 e.2.1 e.2.2)) d q0.1 q0.2 = 0 := by
      rintro ⟨me, Ie, Ge⟩ hme hGe
      have hX_van : ∀ (N : ℕ) (I : Fin N → Fin 5) (A : F1ZSym),
          f1ZIsAnalytic me W_src A →
          f1ZIsAnalytic me W_src (h4sXProd c0 me I A) ∧
          h4sVanishAt q0 N me (h4sXProd c0 me I A) ∧
          f1ZIsAnalytic me W_rev (ψ (φ (h4sXProd c0 me I A))) ∧
          h4sVanishAt q0 N me (ψ (φ (h4sXProd c0 me I A))) := by
        intro N
        induction N with
        | zero =>
          intro I A hA
          refine ⟨hA, fun _ _ hlen => by omega,
            (hψW.2.2.2.2.1 me _ (hφW.2.2.2.2.1 me A hA).1).1, fun _ _ hlen => by omega⟩
        | succ N ihN =>
          intro I A hA
          obtain ⟨hTail_a, hTail_v, hψφTail_a, hψφTail_v⟩ := ihN (fun a => I a.succ) A hA
          have hHead_a := h4s_f1ZIsAnalytic_mono hOWs hCWs (fun _ h => h.1) (hCoord_ana (I 0))
          have hProd_a : f1ZIsAnalytic me W_src (h4sXProd c0 me I A) := by
            simpa [h4sXProd, zero_add] using h4s_f1ZProd_analytic hF1 hHead_a hTail_a
          have hProd_v : h4sVanishAt q0 (N + 1) me (h4sXProd c0 me I A) := by
            have h1 := h4s_vanish_prod hq0_Ws hHead_a hTail_a (hCoord_van (I 0)) hTail_v
            simpa [h4sXProd, zero_add, add_comm] using h1
          have hψφHead_a : f1ZIsAnalytic 0 W_rev (ψ (φ (h4sCoordVanSym c0 (I 0)))) :=
            (hψW.2.2.2.2.1 0 _ (hφW.2.2.2.2.1 0 _ hHead_a).1).1
          have hψφ_eq : f1ZEqOn W_rev (ψ (φ (h4sXProd c0 me I A)))
              (f1ZProd 0 me (ψ (φ (h4sCoordVanSym c0 (I 0)))) (ψ (φ (h4sXProd c0 me (fun a => I a.succ) A)))) := by
            intro d' q hq
            have h1 := hψW.1 _ _ (hφW.2.2.2.2.2.1 0 me _ _ hHead_a hTail_a) d' q hq
            have h2 := hψW.2.2.2.2.2.1 0 me _ _ (hφW.2.2.2.2.1 0 _ hHead_a).1
              (hφW.2.2.2.2.1 me _ hTail_a).1 d' q hq
            exact h1.trans h2
          have hψφProd_a : f1ZIsAnalytic me W_rev (ψ (φ (h4sXProd c0 me I A))) :=
            (hψW.2.2.2.2.1 me _ (hφW.2.2.2.2.1 me _ hProd_a).1).1
          have hψφProd_v : h4sVanishAt q0 (N + 1) me (ψ (φ (h4sXProd c0 me I A))) := by
            have h1 := h4s_vanish_prod hq0_Wr hψφHead_a hψφTail_a (hψφCoord_van (I 0)) hψφTail_v
            intro k' w' hlen'
            have hev : f1Piece (f1ToDrop me (ψ (φ (h4sXProd c0 me I A)))) k' =ᶠ[𝓝 q0]
                f1Piece (f1ToDrop (0 + me) (f1ZProd 0 me (ψ (φ (h4sCoordVanSym c0 (I 0))))
                  (ψ (φ (h4sXProd c0 me (fun a => I a.succ) A))))) k' :=
              Filter.eventuallyEq_iff_exists_mem.mpr ⟨W_rev, hOWr.mem_nhds hq0_Wr, fun z hz => by
                simpa [f1Piece, f1ToDrop, zero_add] using hψφ_eq (me - k') z hz⟩
            rw [(DirectionalDerivatives.iterDirectional_congr w' hev).self_of_nhds]
            exact h1 k' w' (by omega)
          exact ⟨hProd_a, hProd_v, hψφProd_a, hψφProd_v⟩
      obtain ⟨hPa, hPv, hψφa, hψφv⟩ := hX_van M Ie Ge hGe
      by_cases hdme : me < d
      · exact ⟨hPa.1 d hdme q0 hq0_Ws, hψφa.1 d hdme q0 hq0_Wr⟩
      · push Not at hdme
        set ke : ℕ := (me - d).toNat
        have hdke : d = me - (ke : ℤ) := by omega
        have hke_le : ke ≤ r := by omega
        have hlt : ([] : List F1PhasePt).length + 2 * ke < M := by simp [M]; omega
        rw [hdke]
        exact ⟨hPv ke [] hlt, hψφv ke [] hlt⟩
    -- Evaluate ψ(φ P) and P using linearity of ψ ∘ φ on W_src → W_tgt → W_rev
    have hψφ_congr : ∀ A B, f1ZEqOn W_src A B → f1ZEqOn W_rev (ψ (φ A)) (ψ (φ B)) :=
      fun A B hAB => hψW.1 _ _ (hφW.1 A B hAB)
    have hψφ_add : ∀ A B, f1ZEqOn W_rev (ψ (φ (f1ZAdd A B))) (f1ZAdd (ψ (φ A)) (ψ (φ B))) :=
      fun A B d' q hq => (hψW.1 _ _ (hφW.2.2.1 A B) d' q hq).trans (hψW.2.2.1 _ _ d' q hq)
    have hψφ_zero : f1ZEqOn W_rev (ψ (φ f1ZZero)) f1ZZero := by
      have h0 : f1ZZero = f1ZSmul 0 f1ZZero := by funext _ _ _; simp [f1ZSmul, f1ZZero]
      intro d' q hq
      conv_lhs => rw [h0]
      rw [(hψW.1 _ _ (hφW.2.2.2.1 0 f1ZZero) d' q hq).trans (hψW.2.2.2.1 0 _ d' q hq)]
      simp [f1ZSmul, f1ZZero]
    have hfold_both : ∀ l : List (ℤ × (Fin M → Fin 5) × F1ZSym),
        (∀ e ∈ l, e.1 ≤ m ∧ f1ZIsAnalytic e.1 W_src e.2.2) →
        (l.foldr (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero) d q0.1 q0.2 = 0 ∧
        ψ (φ (l.foldr (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero)) d q0.1 q0.2 = 0 := by
      intro l hl
      induction l with
      | nil => exact ⟨rfl, hψφ_zero d q0 hq0_Wr⟩
      | cons e l ihl =>
        have he := hl e (List.mem_cons_self ..)
        have h1 := hXProd_both_van e he.1 he.2
        have h2 := ihl fun e' he' => hl e' (List.mem_cons_of_mem _ he')
        refine ⟨by simp only [List.foldr_cons, f1ZAdd, h1.1, h2.1, add_zero], ?_⟩
        simp only [List.foldr_cons]
        rw [hψφ_add _ _ d q0 hq0_Wr]
        simp only [f1ZAdd, h1.2, h2.2, add_zero]
    have hG_van := hfold_both G hG
    have hR_van : R_low d q0.1 q0.2 = 0 ∧ ψ (φ R_low) d q0.1 q0.2 = 0 := by
      have hgt : m - ((r + 1 : ℕ) : ℤ) < d := by omega
      have hψφR_ana : f1ZIsAnalytic (m - ((r + 1 : ℕ) : ℤ)) W_rev (ψ (φ R_low)) :=
        (hψW.2.2.2.2.1 _ _ (hφW.2.2.2.2.1 _ R_low hR).1).1
      exact ⟨hR.1 d hgt q0 hq0_Ws, hψφR_ana.1 d hgt q0 hq0_Wr⟩
    have hPg_eq : ψ (φ P_glob) d q0.1 q0.2 = P_glob d q0.1 q0.2 :=
      hGlob m P_glob (h4s_f1ZIsAnalytic_mono hOsrc hCsrc hSsrc hPg) d q0 (hVr hq0)
    calc ψ (φ P) d q0.1 q0.2
        = ψ (φ (f1ZAdd P_glob (f1ZAdd (G.foldr (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero) R_low)))
            d q0.1 q0.2 := hψφ_congr _ _ hDecomp d q0 hq0_Wr
      _ = ψ (φ P_glob) d q0.1 q0.2 +
          (ψ (φ (G.foldr (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero)) d q0.1 q0.2 +
           ψ (φ R_low) d q0.1 q0.2) := by
          rw [hψφ_add _ _ d q0 hq0_Wr]; simp only [f1ZAdd]; rw [hψφ_add _ _ d q0 hq0_Wr]; rfl
      _ = P_glob d q0.1 q0.2 +
          ((G.foldr (fun e acc => f1ZAdd (h4sXProd c0 e.1 e.2.1 e.2.2) acc) f1ZZero) d q0.1 q0.2 +
           R_low d q0.1 q0.2) := by
          rw [hPg_eq, hG_van.1, hG_van.2, hR_van.1, hR_van.2]
      _ = P d q0.1 q0.2 := (hDecomp d q0 hq0_Ws).symm

/-! ### 3. Contact Path Factorization, Tube Flows, and Tight Translation Radii -/

private lemma h4s_tube_shrink {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω : Set E} {μ0 : E} {R_t' r_dom r_out : ℝ}
    {φ ψ : ℂ → E → H2ContactPt → H2ContactPt}
    (hODt : IsOpen D_t) (hOΩ : IsOpen Ω) (hμ0 : μ0 ∈ Ω) (hRt'_pos : 0 ≤ R_t')
    (hKsub : Metric.closedBall (1 / 2 : ℂ) R_t' ⊆ D_t) (hr_dom : 0 < r_dom) (hr_out : 0 < r_out)
    (hφ_cont : ContinuousOn (fun p : ℂ × E × H2ContactPt => φ p.1 p.2.1 p.2.2)
      (D_t ×ˢ Ω ×ˢ Metric.ball (0 : H2ContactPt) r_dom))
    (hψ_cont : ContinuousOn (fun p : ℂ × E × H2ContactPt => ψ p.1 p.2.1 p.2.2)
      (D_t ×ˢ Ω ×ˢ Metric.ball (0 : H2ContactPt) r_dom))
    (hφ0 : ∀ t ∈ D_t, ∀ μ ∈ Ω, φ t μ 0 = 0) (hψ0 : ∀ t ∈ D_t, ∀ μ ∈ Ω, ψ t μ 0 = 0) :
    ∃ (Ω' : Set E) (r_in : ℝ),
      IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω ∧ 0 < r_in ∧ r_in ≤ r_dom ∧ r_in ≤ r_out ∧
      ∀ t ∈ Metric.closedBall (1 / 2 : ℂ) R_t', ∀ μ ∈ Ω', ∀ x ∈ Metric.ball (0 : H2ContactPt) r_in,
        φ t μ x ∈ Metric.ball (0 : H2ContactPt) r_out ∧
        ψ t μ x ∈ Metric.ball (0 : H2ContactPt) r_out := by
  let Kt : Set ℂ := Metric.closedBall (1 / 2 : ℂ) R_t'
  have hOprod : IsOpen (D_t ×ˢ Ω ×ˢ Metric.ball (0 : H2ContactPt) r_dom) :=
    hODt.prod (hOΩ.prod Metric.isOpen_ball)
  have hpt : ∀ t ∈ Kt, ∃ (Wt : Set ℂ) (Vt : Set E) (rt : ℝ),
      IsOpen Wt ∧ t ∈ Wt ∧ IsOpen Vt ∧ μ0 ∈ Vt ∧ Vt ⊆ Ω ∧ 0 < rt ∧ rt ≤ r_dom ∧ rt ≤ r_out ∧
      ∀ s ∈ Wt, ∀ μ ∈ Vt, ∀ x ∈ Metric.ball (0 : H2ContactPt) rt,
        φ s μ x ∈ Metric.ball (0 : H2ContactPt) r_out ∧ ψ s μ x ∈ Metric.ball (0 : H2ContactPt) r_out := by
    intro t ht
    have hmem : (t, μ0, (0 : H2ContactPt)) ∈ D_t ×ˢ Ω ×ˢ Metric.ball (0 : H2ContactPt) r_dom :=
      ⟨hKsub ht, hμ0, by simp [hr_dom]⟩
    have hpre1 := (hφ_cont.continuousAt (hOprod.mem_nhds hmem)).preimage_mem_nhds
      ((Metric.isOpen_ball (x := (0 : H2ContactPt)) (ε := r_out)).mem_nhds
        (by rw [hφ0 t (hKsub ht) μ0 hμ0]; simp [hr_out]))
    have hpre2 := (hψ_cont.continuousAt (hOprod.mem_nhds hmem)).preimage_mem_nhds
      ((Metric.isOpen_ball (x := (0 : H2ContactPt)) (ε := r_out)).mem_nhds
        (by rw [hψ0 t (hKsub ht) μ0 hμ0]; simp [hr_out]))
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hOprod.mem_nhds hmem) (Filter.inter_mem hpre1 hpre2))
    let rt : ℝ := min (min δ r_dom) r_out
    refine ⟨Metric.ball t δ, Metric.ball μ0 δ ∩ Ω, rt, Metric.isOpen_ball, Metric.mem_ball_self hδpos,
      Metric.isOpen_ball.inter hOΩ, ⟨Metric.mem_ball_self hδpos, hμ0⟩, Set.inter_subset_right,
      lt_min (lt_min hδpos hr_dom) hr_out, (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _,
      fun s hs μ hμ x hx => by
        have hdist : dist (s, μ, x) (t, μ0, (0 : H2ContactPt)) < δ := by
          rw [Prod.dist_eq, Prod.dist_eq]
          exact max_lt (Metric.mem_ball.mp hs) (max_lt (Metric.mem_ball.mp hμ.1)
            ((Metric.mem_ball.mp hx).trans_le ((min_le_left _ _).trans (min_le_left _ _))))
        exact (hδsub (Metric.mem_ball.mpr hdist)).2⟩
  choose Wt Vt rt hOWt htWt hOVt hμVt hVtΩ hrt_pos hrt_dom hrt_out hmaps using hpt
  obtain ⟨sfin, hsfin⟩ := (isCompact_closedBall (1 / 2 : ℂ) R_t').elim_finite_subcover
    (fun t : Kt => Wt t.1 t.2) (fun t => hOWt t.1 t.2) (fun t ht => Set.mem_iUnion.mpr ⟨⟨t, ht⟩, htWt t ht⟩)
  have hsne : sfin.Nonempty := by
    have hm := hsfin (by simp [Kt, hRt'_pos] : (1 / 2 : ℂ) ∈ Kt); simp only [Set.mem_iUnion] at hm
    obtain ⟨a, ha, _⟩ := hm; exact ⟨a, ha⟩
  rcases hsne with ⟨a0, ha0⟩
  have hsne' : sfin.Nonempty := ⟨a0, ha0⟩
  refine ⟨Ω ∩ ⋂ a ∈ sfin, Vt a.1 a.2, sfin.inf' hsne' (fun a => rt a.1 a.2),
    hOΩ.inter (isOpen_biInter_finset fun a _ => hOVt a.1 a.2),
    ⟨hμ0, Set.mem_iInter₂.mpr fun a _ => hμVt a.1 a.2⟩, Set.inter_subset_left,
    (Finset.lt_inf'_iff hsne').mpr fun a _ => hrt_pos a.1 a.2,
    (Finset.inf'_le (fun a => rt a.1 a.2) ha0).trans (hrt_dom a0.1 a0.2),
    (Finset.inf'_le (fun a => rt a.1 a.2) ha0).trans (hrt_out a0.1 a0.2),
    fun t ht μ hμ x hx => ?_⟩
  have hm := hsfin ht; simp only [Set.mem_iUnion] at hm; obtain ⟨a, ha, htWa⟩ := hm
  exact hmaps a.1 a.2 t htWa μ (Set.mem_iInter₂.mp hμ.2 a ha) x
    (Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans_le (Finset.inf'_le (fun b => rt b.1 b.2) ha)))

private lemma h4s_contactPath_liouville
    {φ : H2ContactPt → H2ContactPt} {c : H2ContactPt → ℂ} {r_big : ℝ}
    (hφ_ana : AnalyticOnNhd ℂ φ (Metric.ball (0 : H2ContactPt) r_big))
    (hc_ana : AnalyticOnNhd ℂ c (Metric.ball (0 : H2ContactPt) r_big))
    (hc_ne : ∀ x ∈ Metric.ball (0 : H2ContactPt) r_big, c x ≠ 0)
    (hcont : ∀ x ∈ Metric.ball (0 : H2ContactPt) r_big, ∀ v : H2ContactPt,
      h2Alpha (φ x) (fderiv ℂ φ x v) = c x * h2Alpha x v) :
    let Φ : F1PhasePt → F1PhasePt := fun q =>
      f1ContactSymplect (fun y => h2ToP9Pt (φ (p9ToH2Pt y))) (fun y => c (p9ToH2Pt y)) q
    ∀ q ∈ h2ConicTube 0 r_big, ∀ v : F1PhasePt,
      ∑ i : Fin 3, (Φ q).2 i * fderiv ℂ (fun w => (Φ w).1 i) q v = ∑ i : Fin 3, q.2 i * v.1 i := by
  intro Φ q hq v
  let pi : F1PhasePt → H2ContactPt := fun w => p9ToH2Pt (f1PhaseToContact w)
  have hpi_ball : ∀ w ∈ h2ConicTube 0 r_big, pi w ∈ Metric.ball (0 : H2ContactPt) r_big :=
    fun w hw => by simpa [pi, Metric.mem_ball, dist_zero_right] using hw.2
  have htheta_pi : ∀ (w : F1PhasePt) (hw : w ∈ f1ConicSector) (u : F1PhasePt),
      w.2 0 * h2Alpha (pi w) (fderiv ℂ pi w u) = ∑ i : Fin 3, w.2 i * u.1 i := fun w hw u => by
    have hpi_d := (h4s_pi_ana hw).differentiableAt.hasFDerivAt
    have h1 := ((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).hasFDerivAt.comp w hpi_d).unique
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
    have h2 := ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp
        (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
      (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).hasFDerivAt.comp w hpi_d).unique
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
    have h3 := ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp
        (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
      (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).hasFDerivAt.comp w hpi_d).unique
      ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
    have h0 : w.2 0 ≠ 0 := hw
    have hc1 : (fderiv ℂ pi w u).1 = u.1 0 := congrArg (fun L => L u) h1
    have hc2 : (fderiv ℂ pi w u).2.1 0 = u.1 1 := congrArg (fun L => L u) h2
    have hc3 : (fderiv ℂ pi w u).2.1 1 = u.1 2 := congrArg (fun L => L u) h3
    have hp0 : (pi w).2.2 0 = w.2 1 / w.2 0 := by simp [pi, p9ToH2Pt, f1PhaseToContact]
    have hp1 : (pi w).2.2 1 = w.2 2 / w.2 0 := by simp [pi, p9ToH2Pt, f1PhaseToContact]
    simp only [h2Alpha, hc1, hc2, hc3, hp0, hp1, Fin.sum_univ_three]
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
  have hΦ_ana : AnalyticAt ℂ Φ q := by
    have hφ_pi := (hφ_ana _ (hpi_ball q hq)).comp (h4s_pi_ana hq.1)
    have hc_pi := (hc_ana _ (hpi_ball q hq)).comp (h4s_pi_ana hq.1)
    have hp0 := ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
    have ht := (hc_pi.inv (hc_ne _ (hpi_ball q hq))).mul hp0
    obtain ⟨hz, hq0, hq1, hqp0, hqp1⟩ := h4s_contactPt_coords_ana hφ_pi
    exact h4s_analyticAt_prod (h4s_analyticAt_fin3 hz hq0 hq1)
      (h4s_analyticAt_fin3 ht (ht.mul hqp0) (ht.mul hqp1))
  have hΦ_fd := hΦ_ana.differentiableAt.hasFDerivAt
  have hcomp_c : ∀ i : Fin 3, fderiv ℂ (fun w => (Φ w).1 i) q v = (fderiv ℂ Φ q v).1 i := fun i =>
    congrArg (fun L => L v) ((((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q hΦ_fd).fderiv)
  simp_rw [hcomp_c]
  have hc_q := hc_ne _ (hpi_ball q hq)
  have hpm := h4s_contactSymplect_pi φ c hq.1 hc_q
  rw [← htheta_pi (Φ q) hpm.1 (fderiv ℂ Φ q v)]
  have hpi_comp : fderiv ℂ pi (Φ q) (fderiv ℂ Φ q v) = fderiv ℂ φ (pi q) (fderiv ℂ pi q v) := by
    have h1 := (h4s_pi_ana hpm.1).differentiableAt.hasFDerivAt.comp q hΦ_fd
    have h2 := (hφ_ana _ (hpi_ball q hq)).differentiableAt.hasFDerivAt.comp q (h4s_pi_ana hq.1).differentiableAt.hasFDerivAt
    have hev : pi ∘ Φ =ᶠ[𝓝 q] φ ∘ pi := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨h2ConicTube 0 r_big, (h4s_conicTube_basics 0 r_big).1.mem_nhds hq, fun w hw =>
        (h4s_contactSymplect_pi φ c hw.1 (hc_ne _ (hpi_ball w hw))).2.1⟩
    exact congrArg (fun L => L v) (h1.unique (h2.congr_of_eventuallyEq hev))
  have hpm1 : pi (Φ q) = φ (pi q) := hpm.2.1
  have hpm2 : (Φ q).2 0 = (c (pi q))⁻¹ * q.2 0 := hpm.2.2
  rw [hpi_comp, hpm1, hpm2, hcont _ (hpi_ball q hq) (fderiv ℂ pi q v)]
  have hcancel : (c (pi q))⁻¹ * q.2 0 * (c (pi q) * h2Alpha (pi q) (fderiv ℂ pi q v)) =
      q.2 0 * h2Alpha (pi q) (fderiv ℂ pi q v) := by field_simp [hc_q]
  rw [hcancel, htheta_pi q hq.1 v]

private lemma h4s_contactPath_ode {D_t : Set ℂ} {U_big : Set F1PhasePt}
    (hODt : IsOpen D_t) (hOU : IsOpen U_big)
    {Φ : ℂ → F1PhasePt → F1PhasePt}
    (hΦ_ana : AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => Φ p.1 p.2) (D_t ×ˢ U_big))
    (hLiouville : ∀ t ∈ D_t, ∀ q ∈ U_big, ∀ v : F1PhasePt,
      ∑ i : Fin 3, (Φ t q).2 i * fderiv ℂ (fun w => (Φ t w).1 i) q v = ∑ i : Fin 3, q.2 i * v.1 i) :
    let H : ℂ → F1PhasePt → ℂ := fun t q => ∑ i : Fin 3, (Φ t q).2 i * deriv (fun τ => (Φ τ q).1 i) t
    ∀ t ∈ D_t, ∀ q ∈ U_big, ∀ i : Fin 3,
      HasDerivAt (fun τ => (Φ τ q).1 i) (f1Poisson (H t) (fun w => (Φ t w).1 i) q) t ∧
      HasDerivAt (fun τ => (Φ τ q).2 i) (f1Poisson (H t) (fun w => (Φ t w).2 i) q) t := by
  intro H t ht q hq
  let F : ℂ × F1PhasePt → F1PhasePt := fun p => Φ p.1 p.2
  let ω : F1PhasePt → F1PhasePt → ℂ := fun u v => ∑ j : Fin 3, (u.2 j * v.1 j - u.1 j * v.2 j)
  have hω_nondeg : ∀ w : F1PhasePt, (∀ u : F1PhasePt, ω u w = 0) → w = 0 := fun w hw => by
    apply Prod.ext
    · funext i
      have h := hw (0, Pi.single i 1)
      simp only [ω, Pi.zero_apply, zero_mul, sub_zero] at h
      rwa [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
        (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, one_mul] at h
    · funext i
      have h := hw (Pi.single i 1, 0)
      simp only [ω, Pi.zero_apply, zero_mul, zero_sub] at h
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
        (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, one_mul] at h
      exact neg_eq_zero.mp h
  have hF1_ana : ∀ j : Fin 3, AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => (F p).1 j) (D_t ×ˢ U_big) :=
    fun j p hp => (((ContinuousLinearMap.proj (R := ℂ) j).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt _).comp (hΦ_ana p hp)
  have hF2_ana : ∀ j : Fin 3, AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => (F p).2 j) (D_t ×ˢ U_big) :=
    fun j p hp => (((ContinuousLinearMap.proj (R := ℂ) j).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _).comp (hΦ_ana p hp)
  have hDF_at : HasFDerivAt (Φ t) (fderiv ℂ (Φ t) q) q :=
    (AnalyticAt.comp (f := fun w : F1PhasePt => (t, w)) (hΦ_ana (t, q) ⟨ht, hq⟩)
      (h4s_analyticAt_prod analyticAt_const analyticAt_id)).differentiableAt.hasFDerivAt
  have hDF_c1 : ∀ (j : Fin 3) (v : F1PhasePt),
      (fderiv ℂ (Φ t) q v).1 j = fderiv ℂ (fun p => (F p).1 j) (t, q) (0, v) := fun j v => by
    rw [h4s_fderiv_mk_right (hΦ_ana (t, q) ⟨ht, hq⟩).differentiableAt v]
    have h2 := (((ContinuousLinearMap.proj (R := ℂ) j).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp (t, q)
      (hΦ_ana (t, q) ⟨ht, hq⟩).differentiableAt.hasFDerivAt).fderiv
    exact (congrArg (fun L => L (0, v)) h2).symm
  have hDF_c2 : ∀ (j : Fin 3) (v : F1PhasePt),
      (fderiv ℂ (Φ t) q v).2 j = fderiv ℂ (fun p => (F p).2 j) (t, q) (0, v) := fun j v => by
    rw [h4s_fderiv_mk_right (hΦ_ana (t, q) ⟨ht, hq⟩).differentiableAt v]
    have h2 := (((ContinuousLinearMap.proj (R := ℂ) j).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.comp (t, q)
      (hΦ_ana (t, q) ⟨ht, hq⟩).differentiableAt.hasFDerivAt).fderiv
    exact (congrArg (fun L => L (0, v)) h2).symm
  have hsymp : ∀ u v : F1PhasePt, ω (fderiv ℂ (Φ t) q u) (fderiv ℂ (Φ t) q v) = ω u v := fun u v => by
    have hdiff_L : ∀ a b : F1PhasePt,
        ∑ j : Fin 3, (fderiv ℂ (fun p => (F p).2 j) (t, q) (0, a) * fderiv ℂ (fun p => (F p).1 j) (t, q) (0, b) +
          (F (t, q)).2 j * fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (0, b)) (t, q) (0, a)) =
        ∑ j : Fin 3, a.2 j * b.1 j := fun a b => by
      have hLHS_eq : (fun w : F1PhasePt =>
          ∑ j : Fin 3, (F (t, w)).2 j * fderiv ℂ (fun z => (F z).1 j) (t, w) (0, b)) =ᶠ[𝓝 q]
          fun w => ∑ j : Fin 3, w.2 j * b.1 j :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_big, hOU.mem_nhds hq, fun w hw => by
          dsimp only; rw [← hLiouville t ht w hw b]; refine Finset.sum_congr rfl fun j _ => ?_; congr 1
          exact (h4s_fderiv_mk_right (hF1_ana j (t, w) ⟨ht, hw⟩).differentiableAt b).symm⟩
      have hfdL : HasFDerivAt
          (fun w : F1PhasePt => ∑ j : Fin 3, (F (t, w)).2 j * fderiv ℂ (fun z => (F z).1 j) (t, w) (0, b))
          (∑ j : Fin 3,
            ((F (t, q)).2 j • ((fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (0, b)) (t, q)).comp (ContinuousLinearMap.inr ℂ ℂ F1PhasePt)) +
             (fderiv ℂ (fun z => (F z).1 j) (t, q) (0, b)) • ((fderiv ℂ (fun p => (F p).2 j) (t, q)).comp (ContinuousLinearMap.inr ℂ ℂ F1PhasePt)))) q :=
        HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun j _ =>
          ((hF2_ana j (t, q) ⟨ht, hq⟩).differentiableAt.hasFDerivAt.comp q (h4s_hasFDerivAt_mk_right t q)).mul
            ((DirectionalDerivatives.analyticAt_directional (hF1_ana j (t, q) ⟨ht, hq⟩)
              (0, b)).differentiableAt.hasFDerivAt.comp q (h4s_hasFDerivAt_mk_right t q))
      have hfdR := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun j _ =>
        (((ContinuousLinearMap.proj (R := ℂ) j).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt (x := q)).mul_const (b.1 j)
      have huniq := congrArg (fun L => L a) (hfdL.unique (hfdR.congr_of_eventuallyEq hLHS_eq))
      simp only [sum_apply, _root_.add_apply,
        _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_snd', smul_eq_mul] at huniq
      exact ((Finset.sum_congr rfl fun j _ => by ring).trans huniq).trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)
    simp only [ω, hDF_c1, hDF_c2]
    have hsub := congrArg₂ (· - ·) (hdiff_L u v) (hdiff_L v u)
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib] at hsub
    refine Eq.trans ?_ (hsub.trans (Finset.sum_congr rfl fun j _ => by ring))
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomm_j : fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (0, u)) (t, q) (0, v) =
        fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (0, v)) (t, q) (0, u) :=
      DirectionalDerivatives.directional_commute (hF1_ana j (t, q) ⟨ht, hq⟩) (0, v) (0, u)
    rw [hcomm_j]; ring
  have hDF_surj : Function.Surjective (fderiv ℂ (Φ t) q) :=
    LinearMap.injective_iff_surjective.mp fun u1 u2 heq => by
      have hsub0 : fderiv ℂ (Φ t) q (u1 - u2) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr heq
      exact sub_eq_zero.mp (hω_nondeg (u1 - u2) fun v => by rw [← hsymp v (u1 - u2), hsub0]; simp [ω])
  let dF_t : F1PhasePt := fderiv ℂ F (t, q) (1, 0)
  have hdF_t1 : ∀ j : Fin 3, dF_t.1 j = fderiv ℂ (fun p => (F p).1 j) (t, q) (1, 0) := fun j =>
    (congrArg (fun L => L (1, 0)) ((((ContinuousLinearMap.proj (R := ℂ) j).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp (t, q)
      (hΦ_ana (t, q) ⟨ht, hq⟩).differentiableAt.hasFDerivAt).fderiv)).symm
  have hdF_t2 : ∀ j : Fin 3, dF_t.2 j = fderiv ℂ (fun p => (F p).2 j) (t, q) (1, 0) := fun j =>
    (congrArg (fun L => L (1, 0)) ((((ContinuousLinearMap.proj (R := ℂ) j).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.comp (t, q)
      (hΦ_ana (t, q) ⟨ht, hq⟩).differentiableAt.hasFDerivAt).fderiv)).symm
  have hH_deriv_eq : ∀ v : F1PhasePt, fderiv ℂ (H t) q v = ω (fderiv ℂ (Φ t) q v) dF_t := fun v => by
    have hH_ev : H t =ᶠ[𝓝 q]
        fun w => ∑ j : Fin 3, (F (t, w)).2 j * fderiv ℂ (fun z => (F z).1 j) (t, w) (1, 0) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_big, hOU.mem_nhds hq, fun w hw =>
        Finset.sum_congr rfl fun j _ => congrArg _ (h4s_hasDerivAt_mk_left_comp (hF1_ana j (t, w) ⟨ht, hw⟩).differentiableAt).deriv⟩
    have hfdH_at : HasFDerivAt
        (fun w : F1PhasePt => ∑ j : Fin 3, (F (t, w)).2 j * fderiv ℂ (fun z => (F z).1 j) (t, w) (1, 0))
        (∑ j : Fin 3,
          ((F (t, q)).2 j • ((fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (1, 0)) (t, q)).comp (ContinuousLinearMap.inr ℂ ℂ F1PhasePt)) +
           (fderiv ℂ (fun z => (F z).1 j) (t, q) (1, 0)) • ((fderiv ℂ (fun p => (F p).2 j) (t, q)).comp (ContinuousLinearMap.inr ℂ ℂ F1PhasePt)))) q :=
      HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun j _ =>
        ((hF2_ana j (t, q) ⟨ht, hq⟩).differentiableAt.hasFDerivAt.comp q (h4s_hasFDerivAt_mk_right t q)).mul
          ((DirectionalDerivatives.analyticAt_directional (hF1_ana j (t, q) ⟨ht, hq⟩)
            (1, 0)).differentiableAt.hasFDerivAt.comp q (h4s_hasFDerivAt_mk_right t q))
    have hLiouv_ev : (fun τ : ℂ =>
        ∑ j : Fin 3, (F (τ, q)).2 j * fderiv ℂ (fun z => (F z).1 j) (τ, q) (0, v)) =ᶠ[𝓝 t]
        fun _ => ∑ j : Fin 3, q.2 j * v.1 j :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨D_t, hODt.mem_nhds ht, fun τ hτ => by
        dsimp only; rw [← hLiouville τ hτ q hq v]; refine Finset.sum_congr rfl fun j _ => ?_; congr 1
        exact (h4s_fderiv_mk_right (hF1_ana j (τ, q) ⟨hτ, hq⟩).differentiableAt v).symm⟩
    have hLiouv_dt : (∑ j : Fin 3, (fderiv ℂ (fun p => (F p).2 j) (t, q) (1, 0) *
          fderiv ℂ (fun p => (F p).1 j) (t, q) (0, v) +
        (F (t, q)).2 j * fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (0, v)) (t, q) (1, 0))) = 0 :=
      (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun j _ =>
        (h4s_hasDerivAt_mk_left_comp (hF2_ana j (t, q) ⟨ht, hq⟩).differentiableAt).mul
          (h4s_hasDerivAt_mk_left_comp (DirectionalDerivatives.analyticAt_directional (hF1_ana j (t, q) ⟨ht, hq⟩)
            (0, v)).differentiableAt)).unique
        ((hasDerivAt_const t _).congr_of_eventuallyEq hLiouv_ev)
    rw [hH_ev.fderiv_eq, hfdH_at.fderiv]
    simp only [sum_apply, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      smul_eq_mul, ω, hDF_c1, hDF_c2, hdF_t1, hdF_t2]
    have hsub : (∑ j : Fin 3, ((F (t, q)).2 j *
          fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (1, 0)) (t, q) (0, v) +
        fderiv ℂ (fun p => (F p).1 j) (t, q) (1, 0) * fderiv ℂ (fun p => (F p).2 j) (t, q) (0, v))) -
      (∑ j : Fin 3, (fderiv ℂ (fun p => (F p).2 j) (t, q) (1, 0) *
          fderiv ℂ (fun p => (F p).1 j) (t, q) (0, v) +
        (F (t, q)).2 j * fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (0, v)) (t, q) (1, 0))) =
      ∑ j : Fin 3, (fderiv ℂ (fun p => (F p).2 j) (t, q) (0, v) * fderiv ℂ (fun p => (F p).1 j) (t, q) (1, 0) -
        fderiv ℂ (fun p => (F p).1 j) (t, q) (0, v) * fderiv ℂ (fun p => (F p).2 j) (t, q) (1, 0)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      have hcomm_j : fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (0, v)) (t, q) (1, 0) =
          fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (1, 0)) (t, q) (0, v) :=
        DirectionalDerivatives.directional_commute (hF1_ana j (t, q) ⟨ht, hq⟩) (1, 0) (0, v)
      rw [hcomm_j]; ring
    rw [hLiouv_dt, sub_zero] at hsub; exact hsub
  let XH : F1PhasePt := (fun j => f1DP j (H t) q, fun j => -f1DY j (H t) q)
  have hvec_eq : dF_t = fderiv ℂ (Φ t) q XH := sub_eq_zero.mp (hω_nondeg _ fun u => by
    obtain ⟨v, rfl⟩ := hDF_surj u
    have hlin : ω (fderiv ℂ (Φ t) q v) (dF_t - fderiv ℂ (Φ t) q XH) =
        ω (fderiv ℂ (Φ t) q v) dF_t - ω (fderiv ℂ (Φ t) q v) (fderiv ℂ (Φ t) q XH) := by
      simp only [ω, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hlin, ← hH_deriv_eq v, hsymp v XH, h4s_fderiv_F1PhasePt_expand]
    simp only [ω, XH, ← Finset.sum_sub_distrib]; exact Finset.sum_eq_zero fun j _ => by ring)
  intro i
  refine ⟨(h4s_hasDerivAt_mk_left_comp (hF1_ana i (t, q) ⟨ht, hq⟩).differentiableAt).congr_deriv ?_,
    (h4s_hasDerivAt_mk_left_comp (hF2_ana i (t, q) ⟨ht, hq⟩).differentiableAt).congr_deriv ?_⟩
  · rw [← hdF_t1 i, hvec_eq]
    have h1 := (((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q hDF_at).fderiv
    rw [show (fderiv ℂ (Φ t) q XH).1 i = fderiv ℂ (fun w => (Φ t w).1 i) q XH from
      (congrArg (fun L => L XH) h1).symm, h4s_fderiv_F1PhasePt_expand]
    simp only [f1Poisson, XH]; exact Finset.sum_congr rfl fun j _ => by ring
  · rw [← hdF_t2 i, hvec_eq]
    have h1 := (((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.comp q hDF_at).fderiv
    rw [show (fderiv ℂ (Φ t) q XH).2 i = fderiv ℂ (fun w => (Φ t w).2 i) q XH from
      (congrArg (fun L => L XH) h1).symm, h4s_fderiv_F1PhasePt_expand]
    simp only [f1Poisson, XH]; exact Finset.sum_congr rfl fun j _ => by ring

private lemma h4s_contactPath_isClassicalTubeFlow (hF6 : T_f_6_tube_transport_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {r_src r_tgt r_big : ℝ}
    {φ ψ : ℂ → E → H2ContactPt → H2ContactPt} {c : ℂ → E → H2ContactPt → ℂ}
    (hDt : f4IsStarTimeDom D_t) (hOΩ : IsOpen Ω_μ) (hr_tgt_big : r_tgt ≤ r_big)
    (hφ_ana : AnalyticOnNhd ℂ (fun x : ℂ × E × H2ContactPt => φ x.1 x.2.1 x.2.2)
      (D_t ×ˢ Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r_big))
    (hψ_ana : AnalyticOnNhd ℂ (fun x : ℂ × E × H2ContactPt => ψ x.1 x.2.1 x.2.2)
      (D_t ×ˢ Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r_src))
    (hc_ana : AnalyticOnNhd ℂ (fun x : ℂ × E × H2ContactPt => c x.1 x.2.1 x.2.2)
      (D_t ×ˢ Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r_big))
    (hc_ne : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_big, c t μ x ≠ 0)
    (hφ0 : ∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_big, φ 0 μ x = x)
    (hψ0 : ∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_src, ψ 0 μ x = x)
    (hφ_maps : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_tgt,
      φ t μ x ∈ Metric.ball (0 : H2ContactPt) r_src ∧ ψ t μ (φ t μ x) = x)
    (hψ_maps : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ z ∈ Metric.ball (0 : H2ContactPt) r_src,
      ψ t μ z ∈ Metric.ball (0 : H2ContactPt) r_big ∧ φ t μ (ψ t μ z) = z)
    (hcont : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_big, ∀ v : H2ContactPt,
      h2Alpha (φ t μ x) (fderiv ℂ (φ t μ) x v) = c t μ x * h2Alpha x v) :
    let U_src := h2ConicTube 0 r_src
    let U_tgt := h2ConicTube 0 r_tgt
    let U_big := h2ConicTube 0 r_big
    let Φ : ℂ → E → F1PhasePt → F1PhasePt := fun t μ q =>
      f1ContactSymplect (fun y => h2ToP9Pt (φ t μ (p9ToH2Pt y))) (fun y => c t μ (p9ToH2Pt y)) q
    let Ψ : ℂ → E → F1PhasePt → F1PhasePt := fun t μ z =>
      f1ContactSymplect (fun y => h2ToP9Pt (ψ t μ (p9ToH2Pt y)))
        (fun y => (c t μ (ψ t μ (p9ToH2Pt y)))⁻¹) z
    let H : ℂ → E → F1PhasePt → ℂ := fun t μ q =>
      ∑ i : Fin 3, (Φ t μ q).2 i * deriv (fun τ => (Φ τ μ q).1 i) t
    let B : ℂ → E → F1ZSym := fun t μ => f1OfDrop 1 (f1SkewLift (H t μ))
    f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ ∧
    f4FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U_big (fun x => B x.1 x.2) ∧
    (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, f1Principal 1 (B t μ) q = H t μ q) ∧
    (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1ZEqOn U_big (f1ZAdjoint 1 (B t μ)) (f1ZSmul (-1) (B t μ))) := by
  intro U_src U_tgt U_big Φ Ψ H B
  have hb_src := h4s_conicTube_basics 0 r_src
  have hb_tgt := h4s_conicTube_basics 0 r_tgt
  have hb_big := h4s_conicTube_basics 0 r_big
  have hsub_tb : U_tgt ⊆ U_big := fun q hq => ⟨hq.1, hq.2.trans_le hr_tgt_big⟩
  let pi : F1PhasePt → H2ContactPt := fun q => p9ToH2Pt (f1PhaseToContact q)
  have hpi_ball : ∀ {r : ℝ} {q : F1PhasePt}, q ∈ h2ConicTube 0 r → pi q ∈ Metric.ball (0 : H2ContactPt) r :=
    fun hq => by simpa [pi, Metric.mem_ball, dist_zero_right] using hq.2
  have hc_0_one : ∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_big, c 0 μ x = 1 := fun μ hμ x hx => by
    have hev : φ 0 μ =ᶠ[𝓝 x] id := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball 0 r_big, Metric.isOpen_ball.mem_nhds hx, fun y hy => hφ0 μ hμ y hy⟩
    have h1 := hcont 0 hDt.2.1 μ hμ x hx (1, 0, 0)
    rw [hφ0 μ hμ x hx, hev.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply] at h1
    simpa [h2Alpha] using h1.symm
  have hΦ_ana : AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => Φ x.1 x.2.1 x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big) := by
    intro x hx
    have hpi_x : AnalyticAt ℂ (fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, pi w.2.2)) x :=
      h4s_analyticAt_prod analyticAt_fst
        (h4s_analyticAt_prod (h4s_ana_snd_fst x)
          (AnalyticAt.comp (g := pi) (f := fun w : ℂ × E × F1PhasePt => w.2.2) (h4s_pi_ana hx.2.2.1) (h4s_ana_snd_snd x)))
    have hφ_x := AnalyticAt.comp (f := fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, pi w.2.2))
      (hφ_ana _ ⟨hx.1, hx.2.1, hpi_ball hx.2.2⟩) hpi_x
    have hc_x := AnalyticAt.comp (f := fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, pi w.2.2))
      (hc_ana _ ⟨hx.1, hx.2.1, hpi_ball hx.2.2⟩) hpi_x
    have hp0 := (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
      ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).analyticAt x
    have ht := (hc_x.inv (hc_ne x.1 hx.1 x.2.1 hx.2.1 _ (hpi_ball hx.2.2))).mul hp0
    obtain ⟨hz, hq0, hq1, hqp0, hqp1⟩ := h4s_contactPt_coords_ana hφ_x
    exact h4s_analyticAt_prod (h4s_analyticAt_fin3 hz hq0 hq1)
      (h4s_analyticAt_fin3 ht (ht.mul hqp0) (ht.mul hqp1))
  have hΨ_ana : AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => Ψ x.1 x.2.1 x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_src) := by
    intro x hx
    have hpi_x : AnalyticAt ℂ (fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, pi w.2.2)) x :=
      h4s_analyticAt_prod analyticAt_fst
        (h4s_analyticAt_prod (h4s_ana_snd_fst x)
          (AnalyticAt.comp (g := pi) (f := fun w : ℂ × E × F1PhasePt => w.2.2) (h4s_pi_ana hx.2.2.1) (h4s_ana_snd_snd x)))
    have hψ_x := AnalyticAt.comp (f := fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, pi w.2.2))
      (hψ_ana _ ⟨hx.1, hx.2.1, hpi_ball hx.2.2⟩) hpi_x
    have hc_x := AnalyticAt.comp (f := fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, ψ w.1 w.2.1 (pi w.2.2)))
      (hc_ana _ ⟨hx.1, hx.2.1, (hψ_maps x.1 hx.1 x.2.1 hx.2.1 _ (hpi_ball hx.2.2)).1⟩)
      (h4s_analyticAt_prod analyticAt_fst (h4s_analyticAt_prod (h4s_ana_snd_fst _) hψ_x))
    have hp0 := (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
      ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).analyticAt x
    have ht_raw : AnalyticAt ℂ (fun w : ℂ × E × F1PhasePt =>
        c w.1 w.2.1 (ψ w.1 w.2.1 (pi w.2.2)) * w.2.2.2 0) x := hc_x.mul hp0
    have ht : AnalyticAt ℂ (fun w : ℂ × E × F1PhasePt =>
        ((c w.1 w.2.1 (ψ w.1 w.2.1 (pi w.2.2)))⁻¹)⁻¹ * w.2.2.2 0) x :=
      ht_raw.congr (Filter.Eventually.of_forall fun _ => by dsimp only; rw [inv_inv])
    obtain ⟨hz, hq0, hq1, hqp0, hqp1⟩ := h4s_contactPt_coords_ana hψ_x
    exact h4s_analyticAt_prod (h4s_analyticAt_fin3 hz hq0 hq1)
      (h4s_analyticAt_fin3 ht (ht.mul hqp0) (ht.mul hqp1))
  have hΦ_scale : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, ∀ lam : ℂ, lam ≠ 0 →
      Φ t μ (q.1, lam • q.2) = ((Φ t μ q).1, lam • (Φ t μ q).2) := fun _ _ _ _ q _ lam hlam => by
    apply Prod.ext
    · simp only [Φ, f1ContactSymplect, f1ContactToPhase, h4s_phaseToContact_scale q hlam]
    · funext i; fin_cases i <;> simp [Φ, f1ContactSymplect, f1ContactToPhase, h4s_phaseToContact_scale q hlam] <;> ring
  have hΨ_scale : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ z ∈ U_src, ∀ lam : ℂ, lam ≠ 0 →
      Ψ t μ (z.1, lam • z.2) = ((Ψ t μ z).1, lam • (Ψ t μ z).2) := fun _ _ _ _ z _ lam hlam => by
    apply Prod.ext
    · simp only [Ψ, f1ContactSymplect, f1ContactToPhase, h4s_phaseToContact_scale z hlam]
    · funext i; fin_cases i <;> simp [Ψ, f1ContactSymplect, f1ContactToPhase, h4s_phaseToContact_scale z hlam] <;> ring
  have hH_ana : AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => H x.1 x.2.1 x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big) := by
    intro x hx
    refine h4s_analyticAt_sum _ _ _ fun i _ => ?_
    have hΦ1 : AnalyticOnNhd ℂ (fun p : ℂ × E × F1PhasePt => (Φ p.1 p.2.1 p.2.2).1 i) (D_t ×ˢ Ω_μ ×ˢ U_big) :=
      fun p hp => (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt _).comp (hΦ_ana p hp)
    have hΦ2 : AnalyticAt ℂ (fun p : ℂ × E × F1PhasePt => (Φ p.1 p.2.1 p.2.2).2 i) x :=
      (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _).comp (hΦ_ana x hx)
    have hev : (fun p : ℂ × E × F1PhasePt => deriv (fun τ => (Φ τ p.2.1 p.2.2).1 i) p.1) =ᶠ[𝓝 x]
        fun p => fderiv ℂ (fun z : ℂ × E × F1PhasePt => (Φ z.1 z.2.1 z.2.2).1 i) p (1, 0, 0) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨D_t ×ˢ Ω_μ ×ˢ U_big, (hDt.1.prod (hOΩ.prod hb_big.1)).mem_nhds hx,
        fun p hp => (h4s_hasDerivAt_mk_left_comp (hΦ1 p hp).differentiableAt).deriv⟩
    exact hΦ2.mul ((DirectionalDerivatives.analyticAt_directional (hΦ1 x hx) (1, 0, 0)).congr hev.symm)
  have hH_hom : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1IsHomog 1 U_big (H t μ) := fun t ht μ hμ q hq lam hlam => by
    simp only [H, zpow_one, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (Φ t μ (q.1, lam • q.2)).2 i = lam * (Φ t μ q).2 i := by rw [hΦ_scale t ht μ hμ q hq lam hlam]; rfl
    have hev : (fun τ => (Φ τ μ (q.1, lam • q.2)).1 i) =ᶠ[𝓝 t] fun τ => (Φ τ μ q).1 i :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨D_t, hDt.1.mem_nhds ht, fun τ hτ => by dsimp only; rw [hΦ_scale τ hτ μ hμ q hq lam hlam]⟩
    rw [h2, hev.deriv_eq]; ring
  have hB := hF6.2.2.1 (ℂ × E) (D_t ×ˢ Ω_μ) U_big (fun x => H x.1 x.2) (hDt.1.prod hOΩ) hb_big.1 hb_big.2.1
    (fun p hp => AnalyticAt.comp (f := fun z : (ℂ × E) × F1PhasePt => (z.1.1, z.1.2, z.2))
      (hH_ana (p.1.1, p.1.2, p.2) ⟨hp.1.1, hp.1.2, hp.2⟩)
      (h4s_analyticAt_prod (analyticAt_fst.comp analyticAt_fst)
        (h4s_analyticAt_prod (analyticAt_snd.comp analyticAt_fst) analyticAt_snd)))
    (fun x hx => hH_hom x.1 hx.1 x.2 hx.2)
  refine ⟨⟨hDt, hOΩ, hb_src.1, hb_src.2.1, hb_tgt.1, hb_tgt.2.1, hb_big.1, hb_big.2.1, hsub_tb,
      hH_ana, hH_hom, hΦ_ana, hΨ_ana, ?_, ?_, ?_, ?_, hΦ_scale, hΨ_scale, ?_⟩,
    hB.1, fun t ht μ hμ => hB.2.1 (t, μ) ⟨ht, hμ⟩, fun t ht μ hμ => hB.2.2 (t, μ) ⟨ht, hμ⟩⟩
  · intro t ht μ hμ q hq
    have hc_q := hc_ne t ht μ hμ _ (hpi_ball (hsub_tb hq))
    have hpm := h4s_contactSymplect_pi (φ t μ) (c t μ) hq.1 hc_q
    refine ⟨⟨hpm.1, by show ‖pi (Φ t μ q) - 0‖ < r_src; dsimp only [pi, Φ]; rw [hpm.2.1]; simpa [Metric.mem_ball, dist_zero_right] using (hφ_maps t ht μ hμ _ (hpi_ball hq)).1⟩, ?_⟩
    dsimp only [Ψ, Φ]; rw [h4s_contactSymplect_comp (ψ t μ) (φ t μ) (fun x => (c t μ (ψ t μ x))⁻¹) (c t μ) hq.1 hc_q]
    simp only [f1ContactSymplect]
    change f1ContactToPhase (h2ToP9Pt (ψ t μ (φ t μ (pi q)))) (((c t μ (ψ t μ (φ t μ (pi q))))⁻¹ * c t μ (pi q))⁻¹ * q.2 0) = q
    rw [(hφ_maps t ht μ hμ _ (hpi_ball hq)).2, inv_mul_cancel₀ hc_q, inv_one, one_mul, h4s_h2ToP9Pt_p9ToH2Pt]
    exact h4s_contactToPhase_phaseToContact hq.1
  · intro t ht μ hμ z hz
    have hψz := hψ_maps t ht μ hμ _ (hpi_ball hz)
    have hc_ψz := hc_ne t ht μ hμ _ hψz.1
    have hpm := h4s_contactSymplect_pi (ψ t μ) (fun x => (c t μ (ψ t μ x))⁻¹) hz.1 (inv_ne_zero hc_ψz)
    refine ⟨⟨hpm.1, by show ‖pi (Ψ t μ z) - 0‖ < r_big; dsimp only [pi, Ψ]; rw [hpm.2.1]; simpa [Metric.mem_ball, dist_zero_right] using hψz.1⟩, ?_⟩
    dsimp only [Φ, Ψ]; rw [h4s_contactSymplect_comp (φ t μ) (ψ t μ) (c t μ) (fun x => (c t μ (ψ t μ x))⁻¹) hz.1 (inv_ne_zero hc_ψz)]
    simp only [f1ContactSymplect]
    change f1ContactToPhase (h2ToP9Pt (φ t μ (ψ t μ (pi z)))) ((c t μ (ψ t μ (pi z)) * (c t μ (ψ t μ (pi z)))⁻¹)⁻¹ * z.2 0) = z
    rw [hψz.2, mul_inv_cancel₀ hc_ψz, inv_one, one_mul, h4s_h2ToP9Pt_p9ToH2Pt]
    exact h4s_contactToPhase_phaseToContact hz.1
  · intro μ hμ q hq
    simp only [Φ, f1ContactSymplect]
    change f1ContactToPhase (h2ToP9Pt (φ 0 μ (pi q))) ((c 0 μ (pi q))⁻¹ * q.2 0) = q
    rw [hφ0 μ hμ _ (hpi_ball hq), hc_0_one μ hμ _ (hpi_ball hq), inv_one, one_mul, h4s_h2ToP9Pt_p9ToH2Pt]
    exact h4s_contactToPhase_phaseToContact hq.1
  · intro μ hμ z hz
    simp only [Ψ, f1ContactSymplect]
    change f1ContactToPhase (h2ToP9Pt (ψ 0 μ (pi z))) (((c 0 μ (ψ 0 μ (pi z)))⁻¹)⁻¹ * z.2 0) = z
    rw [hψ0 μ hμ _ (hpi_ball hz), hc_0_one μ hμ _ (by have := (hψ_maps 0 hDt.2.1 μ hμ _ (hpi_ball hz)).1; rwa [hψ0 μ hμ _ (hpi_ball hz)] at this),
      inv_one, inv_one, one_mul, h4s_h2ToP9Pt_p9ToH2Pt]
    exact h4s_contactToPhase_phaseToContact hz.1
  · intro t ht μ hμ q hq
    exact h4s_contactPath_ode hDt.1 hb_big.1
      (fun p hp => AnalyticAt.comp (f := fun z : ℂ × F1PhasePt => (z.1, μ, z.2))
        (hΦ_ana (p.1, μ, p.2) ⟨hp.1, hμ, hp.2⟩)
        (h4s_analyticAt_prod analyticAt_fst (h4s_analyticAt_prod analyticAt_const analyticAt_snd)))
      (fun τ hτ => h4s_contactPath_liouville
        (fun x hx => AnalyticAt.comp (f := fun y : H2ContactPt => (τ, μ, y)) (hφ_ana (τ, μ, x) ⟨hτ, hμ, hx⟩)
          (h4s_analyticAt_prod analyticAt_const (h4s_analyticAt_prod analyticAt_const analyticAt_id)))
        (fun x hx => AnalyticAt.comp (f := fun y : H2ContactPt => (τ, μ, y)) (hc_ana (τ, μ, x) ⟨hτ, hμ, hx⟩)
          (h4s_analyticAt_prod analyticAt_const (h4s_analyticAt_prod analyticAt_const analyticAt_id)))
        (hc_ne τ hτ μ hμ) (hcont τ hτ μ hμ)) t ht q hq

private lemma h4s_revFlow_isClassicalTubeFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω' : Set E} {r0 r1 r2 r3 r4 r5 r6 : ℝ}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (h1Dt : (1 : ℂ) ∈ D_t) (hDt_sym : ∀ s ∈ D_t, 1 - s ∈ D_t)
    (hr62 : r6 ≤ r2) (hr42 : r4 ≤ r2) (hr51 : r5 ≤ r1) (hr31 : r3 ≤ r1)
    (hfl_main : f4IsClassicalTubeFlow D_t Ω' (h2ConicTube 0 r3) (h2ConicTube 0 r4) (h2ConicTube 0 r2) H Φ Ψ)
    (hfl_outer : f4IsClassicalTubeFlow D_t Ω' (h2ConicTube 0 r1) (h2ConicTube 0 r2) (h2ConicTube 0 r0) H Φ Ψ)
    (hΦ_to_r1 : ∀ s ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r2, Φ s μ q ∈ h2ConicTube 0 r1)
    (hΦ_to_r3 : ∀ s ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r4, Φ s μ q ∈ h2ConicTube 0 r3)
    (hΦ_to_r5 : ∀ s ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r6, Φ s μ q ∈ h2ConicTube 0 r5)
    (hΨ_to_r4 : ∀ s ∈ D_t, ∀ μ ∈ Ω', ∀ z ∈ h2ConicTube 0 r5, Ψ s μ z ∈ h2ConicTube 0 r4)
    (hΨ_to_r2 : ∀ s ∈ D_t, ∀ μ ∈ Ω', ∀ z ∈ h2ConicTube 0 r3, Ψ s μ z ∈ h2ConicTube 0 r2) :
    f4IsClassicalTubeFlow D_t Ω' (h2ConicTube 0 r4) (h2ConicTube 0 r6) (h2ConicTube 0 r2)
      (fun s μ q => -(H (1 - s) μ q))
      (fun s μ q => f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s q)
      (fun s μ z => f4RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s z) := by
  rcases hfl_main with ⟨hDt_star, hO', _, _, _, _, _, _, _, hH_ana, hH_hom, hΦ_ana, hΨ_ana, _, _, _, _, hΦ_scale, hΨ_scale, hODE_fwd⟩
  rcases hfl_outer with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hΨ_ana_o, hΦinv_o, hΨinv_o, _, _, _, hΨ_scale_o, _⟩
  have hb4 := h4s_conicTube_basics 0 r4; have hb6 := h4s_conicTube_basics 0 r6; have hb2 := h4s_conicTube_basics 0 r2
  have hsub62 : h2ConicTube 0 r6 ⊆ h2ConicTube 0 r2 := fun q hq => ⟨hq.1, hq.2.trans_le hr62⟩
  have hflip_ana : ∀ p : ℂ × E × F1PhasePt, AnalyticAt ℂ (fun x : ℂ × E × F1PhasePt => (1 - x.1, x.2.1, x.2.2)) p := fun _ =>
    h4s_analyticAt_prod (analyticAt_const.sub analyticAt_fst)
      (h4s_analyticAt_prod (h4s_ana_snd_fst _) (h4s_ana_snd_snd _))
  refine ⟨hDt_star, hO', hb4.1, hb4.2.1, hb6.1, hb6.2.1, hb2.1, hb2.2.1, hsub62,
    fun p hp => (AnalyticAt.comp (f := fun x : ℂ × E × F1PhasePt => (1 - x.1, x.2.1, x.2.2))
      (hH_ana (1 - p.1, p.2.1, p.2.2) ⟨hDt_sym p.1 hp.1, hp.2.1, hp.2.2⟩) (hflip_ana p)).neg,
    fun s hs μ hμ q hq c hc => by dsimp only; rw [hH_hom (1 - s) (hDt_sym s hs) μ hμ q hq c hc]; ring,
    fun p hp => AnalyticAt.comp (f := fun x : ℂ × E × F1PhasePt => ((1 : ℂ), x.2.1, Φ (1 - x.1) x.2.1 x.2.2))
      (hΨ_ana_o (1, p.2.1, Φ (1 - p.1) p.2.1 p.2.2) ⟨h1Dt, hp.2.1, hΦ_to_r1 (1 - p.1) (hDt_sym p.1 hp.1) p.2.1 hp.2.1 p.2.2 hp.2.2⟩)
      (h4s_analyticAt_prod analyticAt_const (h4s_analyticAt_prod (h4s_ana_snd_fst _)
        (AnalyticAt.comp (f := fun x : ℂ × E × F1PhasePt => (1 - x.1, x.2.1, x.2.2))
          (hΦ_ana (1 - p.1, p.2.1, p.2.2) ⟨hDt_sym p.1 hp.1, hp.2.1, hp.2.2⟩) (hflip_ana p)))),
    fun p hp => AnalyticAt.comp (f := fun x : ℂ × E × F1PhasePt => (1 - x.1, x.2.1, Φ 1 x.2.1 x.2.2))
      (hΨ_ana (1 - p.1, p.2.1, Φ 1 p.2.1 p.2.2) ⟨hDt_sym p.1 hp.1, hp.2.1, hΦ_to_r3 1 h1Dt p.2.1 hp.2.1 p.2.2 hp.2.2⟩)
      (h4s_analyticAt_prod (analyticAt_const.sub analyticAt_fst) (h4s_analyticAt_prod (h4s_ana_snd_fst _)
        (AnalyticAt.comp (f := fun x : ℂ × E × F1PhasePt => ((1 : ℂ), x.2.1, x.2.2))
          (hΦ_ana (1, p.2.1, p.2.2) ⟨h1Dt, hp.2.1, ⟨hp.2.2.1, hp.2.2.2.trans_le hr42⟩⟩)
          (h4s_analyticAt_prod analyticAt_const (h4s_analyticAt_prod (h4s_ana_snd_fst _) (h4s_ana_snd_snd _)))))),
    fun s hs μ hμ q hq => by
      have hq5 := hΦ_to_r5 (1 - s) (hDt_sym s hs) μ hμ q hq
      refine ⟨hΨ_to_r4 1 h1Dt μ hμ _ hq5, ?_⟩
      simp only [f4RevPsi, f4RevPhi]
      rw [(hΨinv_o 1 h1Dt μ hμ _ ⟨hq5.1, hq5.2.trans_le hr51⟩).2, (hΦinv_o (1 - s) (hDt_sym s hs) μ hμ q (hsub62 hq)).2],
    fun s hs μ hμ z hz => by
      have hz3 := hΦ_to_r3 1 h1Dt μ hμ z hz
      refine ⟨hΨ_to_r2 (1 - s) (hDt_sym s hs) μ hμ _ hz3, ?_⟩
      simp only [f4RevPhi, f4RevPsi]
      rw [(hΨinv_o (1 - s) (hDt_sym s hs) μ hμ _ ⟨hz3.1, hz3.2.trans_le hr31⟩).2, (hΦinv_o 1 h1Dt μ hμ z ⟨hz.1, hz.2.trans_le hr42⟩).2],
    fun μ hμ q hq => by simp only [f4RevPhi, sub_zero]; exact (hΦinv_o 1 h1Dt μ hμ q hq).2,
    fun μ hμ z hz => by simp only [f4RevPsi, sub_zero]; exact (hΦinv_o 1 h1Dt μ hμ z ⟨hz.1, hz.2.trans_le hr42⟩).2,
    fun s hs μ hμ q hq lam hlam => by
      simp only [f4RevPhi]
      rw [hΦ_scale (1 - s) (hDt_sym s hs) μ hμ q hq lam hlam,
        hΨ_scale_o 1 h1Dt μ hμ _ (hΦ_to_r1 (1 - s) (hDt_sym s hs) μ hμ q hq) lam hlam],
    fun s hs μ hμ z hz lam hlam => by
      simp only [f4RevPsi]
      rw [hΦ_scale 1 h1Dt μ hμ z ⟨hz.1, hz.2.trans_le hr42⟩ lam hlam,
        hΨ_scale (1 - s) (hDt_sym s hs) μ hμ _ (hΦ_to_r3 1 h1Dt μ hμ z hz) lam hlam],
    fun s hs μ hμ q hq i => ?_⟩
  have hs' := hDt_sym s hs
  let XH : F1PhasePt := (fun j => f1DP j (H (1 - s) μ) q, fun j => -f1DY j (H (1 - s) μ) q)
  have hΦ_at : HasFDerivAt (Φ (1 - s) μ) (fderiv ℂ (Φ (1 - s) μ) q) q :=
    (AnalyticAt.comp (f := fun w : F1PhasePt => (1 - s, μ, w)) (hΦ_ana (1 - s, μ, q) ⟨hs', hμ, hq⟩)
      (h4s_analyticAt_prod analyticAt_const (h4s_analyticAt_prod analyticAt_const analyticAt_id))).differentiableAt.hasFDerivAt
  have hΨ1_at : HasFDerivAt (Ψ 1 μ) (fderiv ℂ (Ψ 1 μ) (Φ (1 - s) μ q)) (Φ (1 - s) μ q) :=
    (AnalyticAt.comp (f := fun w : F1PhasePt => ((1 : ℂ), μ, w))
      (hΨ_ana_o (1, μ, Φ (1 - s) μ q) ⟨h1Dt, hμ, hΦ_to_r1 (1 - s) hs' μ hμ q hq⟩)
      (h4s_analyticAt_prod analyticAt_const (h4s_analyticAt_prod analyticAt_const analyticAt_id))).differentiableAt.hasFDerivAt
  have hcomp_c1 : ∀ j : Fin 3, HasDerivAt (fun τ => (Φ τ μ q).1 j) ((fderiv ℂ (Φ (1 - s) μ) q XH).1 j) (1 - s) := fun j => by
    refine (hODE_fwd (1 - s) hs' μ hμ q hq j).1.congr_deriv ?_
    have hpr := (((ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q hΦ_at).fderiv
    rw [show (fderiv ℂ (Φ (1 - s) μ) q XH).1 j = fderiv ℂ (fun w => (Φ (1 - s) μ w).1 j) q XH from (congrArg (fun L => L XH) hpr).symm,
      h4s_fderiv_F1PhasePt_expand]; simp only [f1Poisson, XH]; exact Finset.sum_congr rfl fun k _ => by ring
  have hcomp_c2 : ∀ j : Fin 3, HasDerivAt (fun τ => (Φ τ μ q).2 j) ((fderiv ℂ (Φ (1 - s) μ) q XH).2 j) (1 - s) := fun j => by
    refine (hODE_fwd (1 - s) hs' μ hμ q hq j).2.congr_deriv ?_
    have hpr := (((ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.comp q hΦ_at).fderiv
    rw [show (fderiv ℂ (Φ (1 - s) μ) q XH).2 j = fderiv ℂ (fun w => (Φ (1 - s) μ w).2 j) q XH from (congrArg (fun L => L XH) hpr).symm,
      h4s_fderiv_F1PhasePt_expand]; simp only [f1Poisson, XH]; exact Finset.sum_congr rfl fun k _ => by ring
  have hΦ_dt : HasDerivAt (fun τ => Φ (1 - τ) μ q) (-(fderiv ℂ (Φ (1 - s) μ) q XH)) s := by
    have hcomp_v : HasDerivAt (fun τ => Φ τ μ q) (fderiv ℂ (Φ (1 - s) μ) q XH) (1 - s) :=
      h4s_hasDerivAt_prod (h4s_hasDerivAt_fin3 hcomp_c1) (h4s_hasDerivAt_fin3 hcomp_c2)
    have hsub1 : HasDerivAt (fun τ : ℂ => 1 - τ) (-1 : ℂ) s :=
      (((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    exact (hcomp_v.scomp s hsub1).congr_deriv (by simp)
  have hcomp_rev := hΨ1_at.comp_hasDerivAt s hΦ_dt
  have hH_neg_DY : ∀ j : Fin 3, f1DY j (fun w => -(H (1 - s) μ w)) q = -f1DY j (H (1 - s) μ) q := fun j => by simp [f1DY]
  have hH_neg_DP : ∀ j : Fin 3, f1DP j (fun w => -(H (1 - s) μ w)) q = -f1DP j (H (1 - s) μ) q := fun j => by simp [f1DP]
  refine ⟨(((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp_hasDerivAt s hcomp_rev).congr_deriv ?_,
    (((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.comp_hasDerivAt s hcomp_rev).congr_deriv ?_⟩
  · have h1 : HasFDerivAt (fun w => (f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s w).1 i)
        (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).comp
          ((fderiv ℂ (Ψ 1 μ) (Φ (1 - s) μ q)).comp (fderiv ℂ (Φ (1 - s) μ) q))) q :=
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q (hΨ1_at.comp q hΦ_at)
    have h2 : fderiv ℂ (fun w => (f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s w).1 i) q (-XH) =
        (fderiv ℂ (Ψ 1 μ) (Φ (1 - s) μ q) (-(fderiv ℂ (Φ (1 - s) μ) q XH))).1 i := by rw [h1.fderiv]; simp [map_neg]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst']
    rw [← h2, h4s_fderiv_F1PhasePt_expand]; simp only [f1Poisson, XH, hH_neg_DY, hH_neg_DP, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have h1 : HasFDerivAt (fun w => (f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s w).2 i)
        (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
          ((fderiv ℂ (Ψ 1 μ) (Φ (1 - s) μ q)).comp (fderiv ℂ (Φ (1 - s) μ) q))) q :=
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.comp q (hΨ1_at.comp q hΦ_at)
    have h2 : fderiv ℂ (fun w => (f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s w).2 i) q (-XH) =
        (fderiv ℂ (Ψ 1 μ) (Φ (1 - s) μ q) (-(fderiv ℂ (Φ (1 - s) μ) q XH))).2 i := by rw [h1.fderiv]; simp [map_neg]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd']
    rw [← h2, h4s_fderiv_F1PhasePt_expand]; simp only [f1Poisson, XH, hH_neg_DY, hH_neg_DP, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]
    exact Finset.sum_congr rfl fun j _ => by ring

private lemma h4s_revB_data {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω' : Set E} {U : Set F1PhasePt} {H : ℂ → E → F1PhasePt → ℂ} {B : ℂ → E → F1ZSym}
    (hODt : IsOpen D_t) (hO' : IsOpen Ω') (hDt_sym : ∀ s ∈ D_t, 1 - s ∈ D_t)
    (hB_fam : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω') U (fun x => B x.1 x.2))
    (hB_prin : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ U, f1Principal 1 (B t μ) q = H t μ q)
    (hB_skew : ∀ t ∈ D_t, ∀ μ ∈ Ω', f1ZEqOn U (f1ZAdjoint 1 (B t μ)) (f1ZSmul (-1) (B t μ))) :
    let B_rev : ℂ → E → F1ZSym := fun s μ => f1ZSmul (-1) (B (1 - s) μ)
    f4FamilyIsAnalytic 1 (D_t ×ˢ Ω') U (fun x => B_rev x.1 x.2) ∧
    (∀ s ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ U, f1Principal 1 (B_rev s μ) q = -(H (1 - s) μ q)) ∧
    (∀ s ∈ D_t, ∀ μ ∈ Ω', f1ZEqOn U (f1ZAdjoint 1 (B_rev s μ)) (f1ZSmul (-1) (B_rev s μ))) := by
  intro B_rev
  refine ⟨⟨⟨hODt.prod hO', hB_fam.1.2.1, hB_fam.1.2.2.1,
      fun x hx d hd q hq => by simp only [B_rev, f1ZSmul, hB_fam.1.2.2.2.1 (1 - x.1, x.2) ⟨hDt_sym x.1 hx.1, hx.2⟩ d hd q hq, mul_zero],
      fun r => ⟨fun p hp => analyticAt_const.mul (AnalyticAt.comp (f := fun z : (ℂ × E) × F1PhasePt => ((1 - z.1.1, z.1.2), z.2))
          ((hB_fam.1.2.2.2.2 r).1 ((1 - p.1.1, p.1.2), p.2) ⟨⟨hDt_sym p.1.1 hp.1.1, hp.1.2⟩, hp.2⟩)
          (h4s_analyticAt_prod (h4s_analyticAt_prod (analyticAt_const.sub (analyticAt_fst.comp analyticAt_fst))
            (analyticAt_snd.comp analyticAt_fst)) analyticAt_snd)),
        fun x hx q hq c hc => by
          have h1 := (hB_fam.1.2.2.2.2 r).2 (1 - x.1, x.2) ⟨hDt_sym x.1 hx.1, hx.2⟩ q hq c hc
          simp only [f1ZPiece, B_rev, f1ZSmul] at h1 ⊢; rw [h1]; ring⟩⟩,
      fun S K hS hSsub hK hKsub => by
        let S' : Set (ℂ × E) := (fun x : ℂ × E => (1 - x.1, x.2)) '' S
        have hS' : IsCompact S' := hS.image ((continuous_const.sub continuous_fst).prodMk continuous_snd)
        have hS'sub : S' ⊆ D_t ×ˢ Ω' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨hDt_sym x.1 (hSsub hx).1, (hSsub hx).2⟩
        obtain ⟨M, A, hM, hA, hG⟩ := hB_fam.2 S' K hS' hS'sub hK hKsub
        exact ⟨M, A, hM, hA, fun x hx => ⟨hM, hA, fun r q hq => by
          have h1 := (hG (1 - x.1, x.2) ⟨x, hx, rfl⟩).2.2 r q hq
          simpa [B_rev, f1ToDrop, f1ZSmul] using h1⟩⟩⟩,
    fun s hs μ hμ q hq => by
      have h1 := hB_prin (1 - s) (hDt_sym s hs) μ hμ q hq
      simp only [f1Principal, B_rev, f1ZSmul] at h1 ⊢; rw [h1]; ring,
    fun s hs μ hμ d q hq => by
      have hBa : f1ZIsAnalytic 1 U (B (1 - s) μ) := h4s_family_pointwise hB_fam (μ := (1 - s, μ)) ⟨hDt_sym s hs, hμ⟩
      have hadj_neg : ∀ (P : F1ZSym), f1ZIsAnalytic 1 U P →
          f1ZEqOn U (f1ZAdjoint 1 (f1ZSmul (-1) P)) (f1ZSmul (-1) (f1ZAdjoint 1 P)) := by
        intro P hP d' w hw
        simp only [f1ZAdjoint, f1ZSmul, f1OfDrop]; split_ifs with hd'
        · simp only [f1DropAdjoint, f1MultiSum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
          set γ : Fin 3 → ℕ := ![a0, a1, (1 - d').toNat - r' - a0 - a1]
          obtain ⟨lP, _, hlP⟩ := h4s_f1IterP_as_list γ
          obtain ⟨lY, _, hlY⟩ := h4s_f1IterY_as_list γ
          have hPneg : AnalyticAt ℂ (f1NegMom (f1Piece (f1ToDrop 1 P) r')) w := by
            have hwn : (w.1, -w.2) ∈ U := by simpa using hP.2.2.1 w hw (-1) (by norm_num)
            have hlin : AnalyticAt ℂ (fun z : F1PhasePt => (z.1, -z.2)) w :=
              ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))).analyticAt w
            exact AnalyticAt.comp (f := fun z : F1PhasePt => (z.1, -z.2)) ((hP.2.2.2.1 r').1 _ hwn) hlin
          have h1 : f1IterP γ (f1IterY γ (f1NegMom (f1Piece (f1ToDrop 1 (f1ZSmul (-1) P)) r'))) w =
              (-1 : ℂ) * f1IterP γ (f1IterY γ (f1NegMom (f1Piece (f1ToDrop 1 P) r'))) w := by
            simp only [hlP, hlY, ← h4s_iterDirectional_append]
            exact h4s_iterDirectional_const_mul (lP ++ lY) (-1) hPneg
          rw [h1]; ring
        · ring
      rw [hadj_neg _ hBa d q hq]
      simp only [f1ZSmul, B_rev, hB_skew (1 - s) (hDt_sym s hs) μ hμ d q hq]⟩

private lemma h4s_weightedPath_param_analytic (hFac : T_h_2_contact_factor_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {ρ : ℝ} {R : E → H2ContactPt → H2ContactPt} (hOΩ : IsOpen Ω) (hρ : 0 < ρ)
    (hR_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => R p.1 p.2) (Ω ×ˢ Metric.ball (0 : H2ContactPt) ρ))
    (hR_id : ∀ μ ∈ Ω, h2HasWeightedLeadingId (R μ)) :
    let r : ℝ := ρ / 8
    0 < r ∧
    (∀ p ∈ Metric.ball (0 : ℂ) 2 ×ˢ Ω ×ˢ Metric.ball (0 : H2ContactPt) r,
      h2WeightDil p.1 p.2.2 ∈ Metric.ball (0 : H2ContactPt) ρ) ∧
    AnalyticOnNhd ℂ (fun p : ℂ × E × H2ContactPt => h2WeightedPath (R p.2.1) p.1 p.2.2)
      (Metric.ball (0 : ℂ) 2 ×ˢ Ω ×ˢ Metric.ball (0 : H2ContactPt) r) := by
  dsimp only
  let r : ℝ := ρ / 8; have hr : 0 < r := by positivity
  let Om : Set (ℂ × E × H2ContactPt) := Metric.ball (0 : ℂ) 2 ×ˢ Ω ×ˢ Metric.ball (0 : H2ContactPt) r
  have hmaps : ∀ p ∈ Om, h2WeightDil p.1 p.2.2 ∈ Metric.ball (0 : H2ContactPt) ρ := fun p hp => by
    have hp1 : ‖p.1‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hp.1
    have hsp : max (‖p.1‖ ^ 2) ‖p.1‖ ≤ 4 := max_le (by have := pow_le_pow_left₀ (norm_nonneg _) hp1.le 2; linarith) (by linarith)
    have hx : ‖p.2.2‖ < ρ / 8 := by simpa [Metric.mem_ball, dist_zero_right, r] using hp.2.2
    simp only [Metric.mem_ball, dist_zero_right]
    calc ‖h2WeightDil p.1 p.2.2‖ ≤ max (‖p.1‖ ^ 2) ‖p.1‖ * ‖p.2.2‖ := h4s_weightDil_norm_le p.1 p.2.2
      _ ≤ 4 * (ρ / 8) := mul_le_mul hsp hx.le (norm_nonneg _) (by norm_num)
      _ < ρ := by linarith
  have hcomp_ana : AnalyticOnNhd ℂ (fun p : ℂ × E × H2ContactPt => R p.2.1 (h2WeightDil p.1 p.2.2)) Om := fun p hp =>
    AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.2.1, h2WeightDil z.1 z.2.2)) (hR_ana _ ⟨hp.2.1, hmaps p hp⟩)
      (h4s_analyticAt_prod (h4s_ana_snd_fst _)
        (AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.2)) (h4s_weightDil_ana p.1 p.2.2)
          (h4s_analyticAt_prod analyticAt_fst (h4s_ana_snd_snd _))))
  have hdil0 : ∀ x : H2ContactPt, h2WeightDil 0 x = 0 := fun x => Prod.ext (by simp [h2WeightDil]) (Prod.ext (funext fun _ => by simp [h2WeightDil]) (funext fun _ => by simp [h2WeightDil]))
  have hpt_cont0 : ∀ μ ∈ Ω, ∀ x ∈ Metric.ball (0 : H2ContactPt) r, ContinuousAt (fun s : ℂ => h2WeightedPath (R μ) s x) 0 := fun μ hμ x hx => by
    have hpw := hFac.2.2.2.2.2 (R μ) 2 ρ (hR_id μ hμ) (by norm_num : (0 : ℝ) < 2) hρ
      (fun y hy => AnalyticAt.comp (f := fun z : H2ContactPt => (μ, z)) (hR_ana (μ, y) ⟨hμ, hy⟩) (h4s_analyticAt_prod analyticAt_const analyticAt_id))
    rw [show ρ / (2 * max ((2 : ℝ) ^ 2) 2) = r by dsimp only [r]; congr 1; norm_num] at hpw
    exact (AnalyticAt.comp (f := fun s : ℂ => (s, x)) (hpw.2.2.1 (0, x) ⟨Metric.mem_ball_self (by norm_num), hx⟩) (h4s_analyticAt_prod analyticAt_id analyticAt_const)).continuousAt
  have hlim_eq : ∀ {f1 f2 : ℂ → ℂ}, ContinuousAt f1 0 → ContinuousAt f2 0 →
      (∀ s ∈ Metric.ball (0 : ℂ) 2, s ≠ 0 → f1 s = f2 s) → f1 0 = f2 0 := fun {f1 f2} hc1 hc2 hne => by
    have hev : ∀ᶠ n : ℕ in Filter.atTop, f1 (((n + 1 : ℕ) : ℂ)⁻¹) = f2 (((n + 1 : ℕ) : ℂ)⁻¹) := by
      filter_upwards with n
      have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have hmem : (((n + 1 : ℕ) : ℂ)⁻¹) ∈ Metric.ball (0 : ℂ) 2 := by
        rw [Metric.mem_ball, dist_zero_right, norm_inv, Complex.norm_natCast]
        exact (inv_le_one_of_one_le₀ h1).trans_lt (by norm_num : (1 : ℝ) < 2)
      exact hne _ hmem (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
    have htend : Filter.Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℂ)⁻¹)) Filter.atTop (𝓝 (0 : ℂ)) := by
      rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
      exact ⟨N, fun n hn => by simp only [dist_zero_right, norm_inv, Complex.norm_natCast]; exact (inv_lt_comm₀ (by positivity) hε).mpr (hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn : (N : ℝ) < ((n + 1 : ℕ) : ℝ)))⟩
    exact tendsto_nhds_unique (hc1.tendsto.comp htend) ((hc2.tendsto.comp htend).congr' (hev.mono fun _ hn => hn.symm))
  have hf1_ana : AnalyticOnNhd ℂ (fun p : ℂ × E × H2ContactPt => (R p.2.1 (h2WeightDil p.1 p.2.2)).1) Om :=
    fun p hp => ((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).analyticAt _).comp (hcomp_ana p hp)
  obtain ⟨h1, hh1_ana, hh1_mul, _⟩ := h4s_analytic_div_s_gen (by norm_num : (0 : ℝ) < 2) (hOΩ.prod Metric.isOpen_ball) hf1_ana
    (fun q hq => by rw [hdil0, (hR_id q.1 hq.1).2.1]; rfl)
  have hh1_0 : ∀ q ∈ Ω ×ˢ Metric.ball (0 : H2ContactPt) r, h1 (0, q) = 0 := fun ⟨μ, x⟩ ⟨hμ, hx⟩ => by
    have hval := hlim_eq
      ((AnalyticAt.comp (f := fun s : ℂ => (s, μ, x)) (hh1_ana (0, μ, x) ⟨Metric.mem_ball_self (by norm_num), hμ, hx⟩) (h4s_analyticAt_prod analyticAt_id analyticAt_const)).continuousAt)
      (continuousAt_id.mul (continuous_fst.continuousAt.comp (hpt_cont0 μ hμ x hx)))
      fun s hs hs0 => by
        dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
        rw [show (h2WeightedPath (R μ) s x).1 = (s ^ 2)⁻¹ * (R μ (h2WeightDil s x)).1 by simp [h2WeightedPath, hs0, h2WeightDil, inv_pow],
          show (R μ (h2WeightDil s x)).1 = s * h1 (s, μ, x) by simpa [smul_eq_mul] using hh1_mul (s, μ, x) ⟨hs, hμ, hx⟩,
          show s * ((s ^ 2)⁻¹ * (s * h1 (s, μ, x))) = (s ^ 2 * (s ^ 2)⁻¹) * h1 (s, μ, x) by ring,
          mul_inv_cancel₀ (pow_ne_zero 2 hs0), one_mul]
    simpa using hval
  obtain ⟨g1, hg1_ana, hg1_mul, _⟩ := h4s_analytic_div_s_gen (by norm_num : (0 : ℝ) < 2) (hOΩ.prod Metric.isOpen_ball) hh1_ana hh1_0
  have hg1_eq : ∀ p ∈ Om, g1 p = (h2WeightedPath (R p.2.1) p.1 p.2.2).1 := fun p hp => by
    by_cases hs0 : p.1 = 0
    · rcases p with ⟨s, μ, x⟩; dsimp only at hs0 hp ⊢; subst hs0
      exact hlim_eq ((AnalyticAt.comp (f := fun s : ℂ => (s, μ, x)) (hg1_ana (0, μ, x) ⟨Metric.mem_ball_self (by norm_num), hp.2.1, hp.2.2⟩) (h4s_analyticAt_prod analyticAt_id analyticAt_const)).continuousAt)
        (continuous_fst.continuousAt.comp (hpt_cont0 μ hp.2.1 x hp.2.2)) fun s hs hsne => by
          dsimp only [Function.comp_apply]
          rw [show (h2WeightedPath (R μ) s x).1 = (s ^ 2)⁻¹ * (R μ (h2WeightDil s x)).1 by simp [h2WeightedPath, hsne, h2WeightDil, inv_pow],
            show (R μ (h2WeightDil s x)).1 = s * h1 (s, μ, x) by simpa [smul_eq_mul] using hh1_mul (s, μ, x) ⟨hs, hp.2.1, hp.2.2⟩,
            show h1 (s, μ, x) = s * g1 (s, μ, x) by simpa [smul_eq_mul] using hg1_mul (s, μ, x) ⟨hs, hp.2.1, hp.2.2⟩,
            show (s ^ 2)⁻¹ * (s * (s * g1 (s, μ, x))) = ((s ^ 2)⁻¹ * s ^ 2) * g1 (s, μ, x) by ring,
            inv_mul_cancel₀ (pow_ne_zero 2 hsne), one_mul]
    · rw [show (h2WeightedPath (R p.2.1) p.1 p.2.2).1 = (p.1 ^ 2)⁻¹ * (R p.2.1 (h2WeightDil p.1 p.2.2)).1 by simp [h2WeightedPath, hs0, h2WeightDil, inv_pow],
        show (R p.2.1 (h2WeightDil p.1 p.2.2)).1 = p.1 * h1 p by simpa [smul_eq_mul] using hh1_mul p hp,
        show h1 p = p.1 * g1 p by simpa [smul_eq_mul] using hg1_mul p hp,
        show (p.1 ^ 2)⁻¹ * (p.1 * (p.1 * g1 p)) = ((p.1 ^ 2)⁻¹ * p.1 ^ 2) * g1 p by ring,
        inv_mul_cancel₀ (pow_ne_zero 2 hs0), one_mul]
  have hdiv_c2 : ∀ proj : ((Fin 2 → ℂ) × (Fin 2 → ℂ)) →L[ℂ] ℂ,
      AnalyticOnNhd ℂ (fun p : ℂ × E × H2ContactPt => proj (h2WeightedPath (R p.2.1) p.1 p.2.2).2) Om := fun proj => by
    have hf2_ana : AnalyticOnNhd ℂ (fun p : ℂ × E × H2ContactPt => proj (R p.2.1 (h2WeightDil p.1 p.2.2)).2) Om :=
      fun p hp => ((proj.comp (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt _).comp (hcomp_ana p hp)
    obtain ⟨g2, hg2_ana, hg2_mul, _⟩ := h4s_analytic_div_s_gen (by norm_num : (0 : ℝ) < 2) (hOΩ.prod Metric.isOpen_ball) hf2_ana
      (fun q hq => by dsimp only; rw [hdil0, (hR_id q.1 hq.1).2.1]; exact map_zero proj)
    refine fun p hp => (hg2_ana p hp).congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Om, (Metric.isOpen_ball.prod (hOΩ.prod Metric.isOpen_ball)).mem_nhds hp, fun q hq => ?_⟩)
    by_cases hs0 : q.1 = 0
    · rcases q with ⟨s, μ, x⟩; dsimp only at hs0 hq ⊢; subst hs0
      exact hlim_eq ((AnalyticAt.comp (f := fun s : ℂ => (s, μ, x)) (hg2_ana (0, μ, x) ⟨Metric.mem_ball_self (by norm_num), hq.2.1, hq.2.2⟩) (h4s_analyticAt_prod analyticAt_id analyticAt_const)).continuousAt)
        ((proj.continuous.comp continuous_snd).continuousAt.comp (hpt_cont0 μ hq.2.1 x hq.2.2)) fun s hs hsne => by
          dsimp only [Function.comp_apply]
          rw [show (h2WeightedPath (R μ) s x).2 = s⁻¹ • (R μ (h2WeightDil s x)).2 by simp only [h2WeightedPath, hsne, ↓reduceIte]; rfl,
            map_smul, smul_eq_mul, show proj (R μ (h2WeightDil s x)).2 = s * g2 (s, μ, x) by simpa [smul_eq_mul] using hg2_mul (s, μ, x) ⟨hs, hq.2.1, hq.2.2⟩,
            inv_mul_cancel_left₀ hsne]
    · dsimp only
      rw [show (h2WeightedPath (R q.2.1) q.1 q.2.2).2 = q.1⁻¹ • (R q.2.1 (h2WeightDil q.1 q.2.2)).2 by simp only [h2WeightedPath, hs0, ↓reduceIte]; rfl,
        map_smul, smul_eq_mul, show proj (R q.2.1 (h2WeightDil q.1 q.2.2)).2 = q.1 * g2 q by simpa [smul_eq_mul] using hg2_mul q hq,
        inv_mul_cancel_left₀ hs0]
  have hq0 := hdiv_c2 ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)))
  have hq1 := hdiv_c2 ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)))
  have hp0 := hdiv_c2 ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)))
  have hp1 := hdiv_c2 ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)))
  exact ⟨hr, hmaps, fun p hp => h4s_analyticAt_prod
    ((hg1_ana p hp).congr (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Om, (Metric.isOpen_ball.prod (hOΩ.prod Metric.isOpen_ball)).mem_nhds hp, hg1_eq⟩))
    (h4s_analyticAt_prod
      (h4s_analyticAt_pi2 (f := fun z : ℂ × E × H2ContactPt => (h2WeightedPath (R z.2.1) z.1 z.2.2).2.1) (hq0 p hp) (hq1 p hp))
      (h4s_analyticAt_pi2 (f := fun z : ℂ × E × H2ContactPt => (h2WeightedPath (R z.2.1) z.1 z.2.2).2.2) (hp0 p hp) (hp1 p hp)))⟩

private lemma h4s_part3a_leading (hFac : T_h_2_contact_factor_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Ω_μ : Set E} {r0 : ℝ} {Phi : E → H2ContactPt → H2ContactPt} {c : E → H2ContactPt → ℂ}
    (hOΩ : IsOpen Ω_μ) (hr0 : 0 < r0)
    (hPhi_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => Phi p.1 p.2) (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0))
    (hc_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => c p.1 p.2) (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0))
    (hPhi_cont : ∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r0, ∀ v : H2ContactPt,
      h2Alpha (Phi μ x) (fderiv ℂ (Phi μ) x v) = c μ x * h2Alpha x v) :
    let a : E → H2ContactPt := fun μ => Phi μ 0
    let aInv : E → H2ContactPt := fun μ =>
      (-(a μ).1 - ((a μ).2.2 0 * (a μ).2.1 0 + (a μ).2.2 1 * (a μ).2.1 1), fun i => -(a μ).2.1 i, fun i => -(a μ).2.2 i)
    let Psi : E → H2ContactPt → H2ContactPt := fun μ x => h2ContactTrans (aInv μ) (Phi μ x)
    let L : E → Matrix (Fin 4) (Fin 4) ℂ := fun μ =>
      Matrix.of fun i j => h2ToSymp (fderiv ℂ (fun x => (Psi μ x).2) 0 (0, h2FromSymp (Pi.single j 1))) i
    let R : E → H2ContactPt → H2ContactPt := fun μ x => h2WeightedLeading (c μ 0)⁻¹ (L μ)⁻¹ (Psi μ x)
    AnalyticOnNhd ℂ a Ω_μ ∧ AnalyticOnNhd ℂ aInv Ω_μ ∧
    AnalyticOnNhd ℂ (fun p : E × H2ContactPt => Psi p.1 p.2) (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0) ∧
    (∀ i j : Fin 4, AnalyticOnNhd ℂ (fun μ => L μ i j) Ω_μ) ∧
    (∀ μ ∈ Ω_μ, c μ 0 ≠ 0 → h2IsCSp4 (c μ 0) (L μ) ∧ h2HasWeightedLeadingId (R μ)) := by
  intro a aInv Psi L R
  have ha_ana : AnalyticOnNhd ℂ a Ω_μ := fun μ hμ =>
    AnalyticAt.comp (f := fun v : E => (v, (0 : H2ContactPt))) (hPhi_ana (μ, 0) ⟨hμ, by simp [hr0]⟩) (h4s_analyticAt_prod analyticAt_id analyticAt_const)
  have haInv_ana : AnalyticOnNhd ℂ aInv Ω_μ := fun μ hμ => by
    obtain ⟨h1, hq0, hq1, hp0, hp1⟩ := h4s_contactPt_coords_ana (ha_ana μ hμ)
    exact h4s_analyticAt_prod (h1.neg.sub ((hp0.mul hq0).add (hp1.mul hq1)))
      (h4s_analyticAt_prod
        (h4s_analyticAt_pi2 (f := fun v i => -(a v).2.1 i) hq0.neg hq1.neg)
        (h4s_analyticAt_pi2 (f := fun v i => -(a v).2.2 i) hp0.neg hp1.neg))
  have hPsi_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => Psi p.1 p.2) (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0) :=
    fun p hp => h4s_contactTrans_ana_at ((haInv_ana p.1 hp.1).comp analyticAt_fst) (hPhi_ana p hp)
  have hL_ana : ∀ i j : Fin 4, AnalyticOnNhd ℂ (fun μ => L μ i j) Ω_μ := fun i j μ hμ => by
    let proj_i : ((Fin 2 → ℂ) × (Fin 2 → ℂ)) →L[ℂ] ℂ := match i with
      | ⟨0, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))
      | ⟨1, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))
      | ⟨2, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))
      | ⟨3, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))
    have hproj_eq : ∀ w : (Fin 2 → ℂ) × (Fin 2 → ℂ), proj_i w = h2ToSymp w i := fun w => by fin_cases i <;> rfl
    have hPsi_i : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => proj_i (Psi p.1 p.2).2) (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0) :=
      fun p hp => ((proj_i.comp (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt _).comp (hPsi_ana p hp)
    have hres := AnalyticAt.comp (f := fun v : E => (v, (0 : H2ContactPt)))
      (DirectionalDerivatives.analyticAt_directional (hPsi_i (μ, 0) ⟨hμ, by simp [hr0]⟩) (0, (0, h2FromSymp (Pi.single j 1))))
      (h4s_analyticAt_prod analyticAt_id analyticAt_const)
    have hev : (fun v : E => L v i j) =ᶠ[𝓝 μ]
        fun v => fderiv ℂ (fun p : E × H2ContactPt => proj_i (Psi p.1 p.2).2) (v, 0) (0, (0, h2FromSymp (Pi.single j 1))) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω_μ, hOΩ.mem_nhds hμ, fun v hv => by
        have hPsi2_diff : DifferentiableAt ℂ (fun x : H2ContactPt => (Psi v x).2) 0 :=
          (((ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).analyticAt _).comp
            (AnalyticAt.comp (f := fun x : H2ContactPt => (v, x)) (hPsi_ana (v, 0) ⟨hv, by simp [hr0]⟩)
              (h4s_analyticAt_prod analyticAt_const analyticAt_id))).differentiableAt
        have hcomp := (proj_i.hasFDerivAt.comp 0 hPsi2_diff.hasFDerivAt).fderiv
        have h1 : L v i j = fderiv ℂ (fun x => proj_i (Psi v x).2) 0 (0, h2FromSymp (Pi.single j 1)) := by
          simp only [L, Matrix.of_apply, ← hproj_eq]
          exact (congrArg (fun M => M (0, h2FromSymp (Pi.single j 1))) hcomp).symm
        exact h1.trans (h4s_fderiv_mk_right (hPsi_i (v, 0) ⟨hv, by simp [hr0]⟩).differentiableAt (0, h2FromSymp (Pi.single j 1)))⟩
    exact hres.congr hev.symm
  refine ⟨ha_ana, haInv_ana, hPsi_ana, hL_ana, fun μ hμ hcμ0 => ?_⟩
  obtain ⟨L', R', hL'csp, hR'id, hfac, _⟩ := hFac.2.2.1 (Phi μ) (c μ)
    (AnalyticAt.comp (f := fun x : H2ContactPt => (μ, x)) (hPhi_ana (μ, 0) ⟨hμ, by simp [hr0]⟩) (h4s_analyticAt_prod analyticAt_const analyticAt_id))
    (AnalyticAt.comp (f := fun x : H2ContactPt => (μ, x)) (hc_ana (μ, 0) ⟨hμ, by simp [hr0]⟩) (h4s_analyticAt_prod analyticAt_const analyticAt_id))
    hcμ0 (Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball 0 r0, Metric.isOpen_ball.mem_nhds (by simp [hr0]), fun x hx => hPhi_cont μ hμ x hx⟩)
  have hPsi_eq : ∀ᶠ x in 𝓝 (0 : H2ContactPt), Psi μ x = h2WeightedLeading (c μ 0) L' (R' x) :=
    hfac.mono fun x hx => by simp only [Psi]; rw [hx, ((hFac.1 (a μ)).2.1 _).1]
  have hL_eq : L μ = L' := by
    apply Matrix.ext; intro i j
    let hv : H2ContactPt := (0, h2FromSymp (Pi.single j 1))
    let M_clm : ((Fin 2 → ℂ) × (Fin 2 → ℂ)) →L[ℂ] ((Fin 2 → ℂ) × (Fin 2 → ℂ)) :=
      ({ toFun := fun u => h2FromSymp (L'.mulVec (h2ToSymp u))
         map_add' := fun _ _ => by apply Prod.ext <;> (funext k; fin_cases k <;> simp [h2FromSymp, h2ToSymp, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring)
         map_smul' := fun _ _ => by apply Prod.ext <;> (funext k; fin_cases k <;> simp [h2FromSymp, h2ToSymp, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring) } :
        ((Fin 2 → ℂ) × (Fin 2 → ℂ)) →ₗ[ℂ] ((Fin 2 → ℂ) × (Fin 2 → ℂ))).toContinuousLinearMap
    have hcomp := M_clm.hasFDerivAt.comp 0 ((ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).hasFDerivAt.comp 0 hR'id.1.differentiableAt.hasFDerivAt)
    have hPsi_eq2 : (fun x => (Psi μ x).2) =ᶠ[𝓝 (0 : H2ContactPt)] fun x => (h2WeightedLeading (c μ 0) L' (R' x)).2 :=
      hPsi_eq.mono fun _ hx => congrArg Prod.snd hx
    have hfd_Psi : fderiv ℂ (fun x => (Psi μ x).2) 0 hv = M_clm (h2FromSymp (Pi.single j 1)) := by
      rw [hPsi_eq2.fderiv_eq]
      have hcomp_eq : (fun x => (h2WeightedLeading (c μ 0) L' (R' x)).2) =
          ⇑M_clm ∘ ⇑(ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))) ∘ R' := rfl
      have hfd2 : (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).comp (fderiv ℂ R' 0) =
          fderiv ℂ (fun x => (R' x).2) 0 :=
        ((ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).hasFDerivAt.comp 0 hR'id.1.differentiableAt.hasFDerivAt).fderiv.symm
      rw [hcomp_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply, hfd2, hR'id.2.2.1 _]
    change h2ToSymp (fderiv ℂ (fun x => (Psi μ x).2) 0 hv) i = L' i j
    rw [hfd_Psi]
    change h2ToSymp (h2FromSymp (L'.mulVec (h2ToSymp (h2FromSymp (Pi.single j 1))))) i = L' i j
    rw [h4s_toSymp_fromSymp, h4s_toSymp_fromSymp]
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hL_eq]
  rcases hFac.2.1 (c μ 0) L' hL'csp with ⟨_, _, _, _, _, _, _, hWLinv⟩
  have hR_eq : R μ =ᶠ[𝓝 (0 : H2ContactPt)] R' := hPsi_eq.mono fun x hx => by simp only [R, hL_eq, hx]; exact (hWLinv (R' x)).1
  have hR_eq2 : (fun x => (R μ x).2) =ᶠ[𝓝 (0 : H2ContactPt)] fun x => (R' x).2 := hR_eq.mono fun _ hx => congrArg Prod.snd hx
  have hR_eq1 : (fun x => (R μ x).1) =ᶠ[𝓝 (0 : H2ContactPt)] fun x => (R' x).1 := hR_eq.mono fun _ hx => congrArg Prod.fst hx
  refine ⟨hL'csp, hR'id.1.congr hR_eq.symm, hR_eq.self_of_nhds.trans hR'id.2.1,
    fun u => by rw [hR_eq2.fderiv_eq]; exact hR'id.2.2.1 u,
    by rw [hR_eq1.fderiv_eq]; exact hR'id.2.2.2.1,
    fun u => by rw [hR_eq1.fderiv_eq]; exact hR'id.2.2.2.2.1 u,
    fun u => ?_⟩
  have hline : ContinuousAt (fun s : ℂ => ((0 : ℂ), fun i => s * u.1 i, fun i => s * u.2 i)) 0 :=
    continuousAt_const.prodMk ((continuous_pi fun _ => continuous_id.mul continuous_const).continuousAt.prodMk
      (continuous_pi fun _ => continuous_id.mul continuous_const).continuousAt)
  have h0v : ((0 : ℂ), (fun i => (0 : ℂ) * u.1 i), (fun i => (0 : ℂ) * u.2 i)) = 0 :=
    Prod.ext rfl (Prod.ext (funext fun _ => by simp) (funext fun _ => by simp))
  have hev_s : (fun s : ℂ => (R μ (0, fun i => s * u.1 i, fun i => s * u.2 i)).1) =ᶠ[𝓝 (0 : ℂ)]
      fun s => (R' (0, fun i => s * u.1 i, fun i => s * u.2 i)).1 :=
    (hline.eventually (by dsimp only; rw [h0v]; exact hR_eq)).mono fun _ hs => congrArg Prod.fst hs
  have h2eq : iteratedDeriv 2 (fun s : ℂ => (R μ (0, fun i => s * u.1 i, fun i => s * u.2 i)).1) 0 =
      iteratedDeriv 2 (fun s : ℂ => (R' (0, fun i => s * u.1 i, fun i => s * u.2 i)).1) 0 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]; exact hev_s.deriv.deriv_eq
  exact h2eq.trans (hR'id.2.2.2.2.2 u)

private lemma h4s_part3a_build_path (hFac : T_h_2_contact_factor_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Ω_μ : Set E} {μ0 : E} {r0 : ℝ} {Phi PhiInv : E → H2ContactPt → H2ContactPt} {c : E → H2ContactPt → ℂ}
    (hOΩ : IsOpen Ω_μ) (hμ0 : μ0 ∈ Ω_μ) (hr0 : 0 < r0)
    (hPhi_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => Phi p.1 p.2) (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0))
    (hPhiInv_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => PhiInv p.1 p.2) (Ω_μ ×ˢ Metric.ball (Phi μ0 0) r0))
    (hc_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => c p.1 p.2) (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0))
    (hc0 : c μ0 0 ≠ 0)
    (hPhi_cont : ∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r0, ∀ v : H2ContactPt,
      h2Alpha (Phi μ x) (fderiv ℂ (Phi μ) x v) = c μ x * h2Alpha x v)
    (hInvL : ∀ᶠ p : E × H2ContactPt in 𝓝 (μ0, (0 : H2ContactPt)), PhiInv p.1 (Phi p.1 p.2) = p.2)
    (hInvR : ∀ᶠ p : E × H2ContactPt in 𝓝 (μ0, Phi μ0 0), Phi p.1 (PhiInv p.1 p.2) = p.2) :
    let a : E → H2ContactPt := fun μ => Phi μ 0
    let aInv : E → H2ContactPt := fun μ =>
      (-(a μ).1 - ((a μ).2.2 0 * (a μ).2.1 0 + (a μ).2.2 1 * (a μ).2.1 1), fun i => -(a μ).2.1 i, fun i => -(a μ).2.2 i)
    AnalyticOnNhd ℂ a Ω_μ ∧ AnalyticOnNhd ℂ aInv Ω_μ ∧
    ∃ (Ω_3 : Set E) (r_init : ℝ) (φ_tot ψ_tot : ℂ → E → H2ContactPt → H2ContactPt) (c_tot : ℂ → E → H2ContactPt → ℂ),
      IsOpen Ω_3 ∧ μ0 ∈ Ω_3 ∧ Ω_3 ⊆ Ω_μ ∧ 0 < r_init ∧
      AnalyticOnNhd ℂ (fun x : ℂ × E × H2ContactPt => φ_tot x.1 x.2.1 x.2.2) (Metric.ball (1 / 2 : ℂ) (7 / 8) ×ˢ Ω_3 ×ˢ Metric.ball (0 : H2ContactPt) r_init) ∧
      AnalyticOnNhd ℂ (fun x : ℂ × E × H2ContactPt => ψ_tot x.1 x.2.1 x.2.2) (Metric.ball (1 / 2 : ℂ) (7 / 8) ×ˢ Ω_3 ×ˢ Metric.ball (0 : H2ContactPt) r_init) ∧
      AnalyticOnNhd ℂ (fun x : ℂ × E × H2ContactPt => c_tot x.1 x.2.1 x.2.2) (Metric.ball (1 / 2 : ℂ) (7 / 8) ×ˢ Ω_3 ×ˢ Metric.ball (0 : H2ContactPt) r_init) ∧
      (∀ t ∈ Metric.ball (1 / 2 : ℂ) (7 / 8), ∀ μ ∈ Ω_3, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_init, c_tot t μ x ≠ 0) ∧
      (∀ t ∈ Metric.ball (1 / 2 : ℂ) (7 / 8), ∀ μ ∈ Ω_3, φ_tot t μ 0 = 0) ∧
      (∀ t ∈ Metric.ball (1 / 2 : ℂ) (7 / 8), ∀ μ ∈ Ω_3, ψ_tot t μ 0 = 0) ∧
      (∀ μ ∈ Ω_3, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_init, φ_tot 0 μ x = x) ∧
      (∀ μ ∈ Ω_3, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_init, ψ_tot 0 μ x = x) ∧
      (∀ t ∈ Metric.ball (1 / 2 : ℂ) (7 / 8), ∀ μ ∈ Ω_3, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_init,
        (φ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) r_init → ψ_tot t μ (φ_tot t μ x) = x) ∧
        (ψ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) r_init → φ_tot t μ (ψ_tot t μ x) = x)) ∧
      (∀ t ∈ Metric.ball (1 / 2 : ℂ) (7 / 8), ∀ μ ∈ Ω_3, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_init, ∀ v : H2ContactPt,
        h2Alpha (φ_tot t μ x) (fderiv ℂ (φ_tot t μ) x v) = c_tot t μ x * h2Alpha x v) ∧
      (∀ μ ∈ Ω_3, (∀ x : H2ContactPt, h2ContactTrans (a μ) (φ_tot 1 μ x) = Phi μ x) ∧
        (∀ y : H2ContactPt, ψ_tot 1 μ (h2ContactTrans (aInv μ) y) = PhiInv μ y) ∧
        (∀ x : H2ContactPt, c_tot 1 μ x = c μ x)) := by
  intro a aInv
  let Psi : E → H2ContactPt → H2ContactPt := fun μ x => h2ContactTrans (aInv μ) (Phi μ x)
  let L : E → Matrix (Fin 4) (Fin 4) ℂ := fun μ =>
    Matrix.of fun i j => h2ToSymp (fderiv ℂ (fun x => (Psi μ x).2) 0 (0, h2FromSymp (Pi.single j 1))) i
  let S : E → H2ContactPt → H2ContactPt := fun μ x => h2WeightedLeading (c μ 0) (L μ) x
  let SInv : E → H2ContactPt → H2ContactPt := fun μ x => h2WeightedLeading (c μ 0)⁻¹ (L μ)⁻¹ x
  let R : E → H2ContactPt → H2ContactPt := fun μ x => SInv μ (Psi μ x)
  let RInv : E → H2ContactPt → H2ContactPt := fun μ x => PhiInv μ (h2ContactTrans (a μ) (S μ x))
  obtain ⟨ha_ana, haInv_ana, hPsi_ana, hL_ana, h2b_pt⟩ := h4s_part3a_leading hFac hOΩ hr0 hPhi_ana hc_ana hPhi_cont
  have hL0_csp : h2IsCSp4 (c μ0 0) (L μ0) := (h2b_pt μ0 hμ0 hc0).1
  obtain ⟨_, refCov, UCov, lamRelCov, LRelCov, hCovMeta, hCovSub, hCovProp⟩ :=
    hFac.2.2.2.1.2.2.2 {(c μ0 0, fun i j => L μ0 i j)} isCompact_singleton
      (fun p hp => by simp only [Set.mem_singleton_iff] at hp; subst hp; exact hL0_csp)
  have hmemU : (c μ0 0, fun i j => L μ0 i j) ∈ ⋃ k, UCov k := hCovSub rfl
  simp only [Set.mem_iUnion] at hmemU; obtain ⟨k0, hk0U⟩ := hmemU
  let lamRel := lamRelCov k0; let LRel := LRelCov k0
  have hRef_csp : h2IsCSp4 (refCov k0).1 (Matrix.of (refCov k0).2) := (hCovMeta k0).1
  have hRel_prop := hCovProp k0
  obtain ⟨LRefPath, lamRefPath, hLRefPath_ana, hlamRefPath_ana, hLRef_0, hLRef_1, hlamRef_0, hlamRef_1, hLRef_all⟩ :=
    hFac.2.2.2.1.2.2.1 (refCov k0).1 (Matrix.of (refCov k0).2) hRef_csp
  let lamS : ℂ → E → ℂ := fun t μ => lamRefPath t * lamRel t (c μ 0, fun i j => L μ i j)
  let LS : ℂ → E → Matrix (Fin 4) (Fin 4) ℂ := fun t μ => LRefPath t * LRel t (c μ 0, fun i j => L μ i j)
  have hc0_ana : AnalyticOnNhd ℂ (fun μ => c μ 0) Ω_μ := fun μ hμ =>
    AnalyticAt.comp (f := fun v : E => (v, (0 : H2ContactPt))) (hc_ana (μ, 0) ⟨hμ, by simp [hr0]⟩) (h4s_analyticAt_prod analyticAt_id analyticAt_const)
  have hpair_cont : ContinuousOn (fun μ : E => (c μ 0, fun i j : Fin 4 => L μ i j)) Ω_μ :=
    hc0_ana.continuousOn.prodMk (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => (hL_ana i j).continuousOn)
  let Ω_1 : Set E := (Ω_μ ∩ (fun μ => c μ 0) ⁻¹' {z : ℂ | z ≠ 0}) ∩ (Ω_μ ∩ (fun μ => (c μ 0, fun i j => L μ i j)) ⁻¹' UCov k0)
  have hOΩ1 : IsOpen Ω_1 := (hc0_ana.continuousOn.isOpen_inter_preimage hOΩ isOpen_ne).inter
    (hpair_cont.isOpen_inter_preimage hOΩ (hCovMeta k0).2)
  have hμ01 : μ0 ∈ Ω_1 := ⟨⟨hμ0, hc0⟩, ⟨hμ0, hk0U⟩⟩
  have hΩ1_sub : Ω_1 ⊆ Ω_μ := fun μ hμ => hμ.1.1
  have hS_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => S p.1 p.2) (Ω_1 ×ˢ Set.univ) := fun p hp =>
    h4s_weightedLeading_ana_at ((hc0_ana p.1 (hΩ1_sub hp.1)).comp analyticAt_fst)
      (fun i j => (hL_ana i j p.1 (hΩ1_sub hp.1)).comp analyticAt_fst) analyticAt_snd
  have hSInv_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => SInv p.1 p.2) (Ω_1 ×ˢ Set.univ) := fun p hp => by
    rcases hFac.2.1 (c p.1 0) (L p.1) (h2b_pt p.1 (hΩ1_sub hp.1) hp.1.1.2).1 with ⟨_, _, _, _, _, hLdet, _, _⟩
    exact h4s_weightedLeading_ana_at (((hc0_ana p.1 (hΩ1_sub hp.1)).comp analyticAt_fst).inv hp.1.1.2)
      (h4s_mat_inv_analytic (fun i j => (hL_ana i j p.1 (hΩ1_sub hp.1)).comp analyticAt_fst) hLdet.ne_zero) analyticAt_snd
  have hTS_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => h2ContactTrans (a p.1) (S p.1 p.2)) (Ω_1 ×ˢ Set.univ) :=
    fun p hp => h4s_contactTrans_ana_at ((ha_ana p.1 (hΩ1_sub hp.1)).comp analyticAt_fst) (hS_ana p hp)
  have hTS0 : h2ContactTrans (a μ0) (S μ0 0) = Phi μ0 0 := by
    rcases hFac.2.1 (c μ0 0) (L μ0) hL0_csp with ⟨_, _, _, hS0, _⟩; dsimp only [S]; rw [hS0]; exact (hFac.1 (a μ0)).1
  have hnhds_R : ∀ᶠ p : E × H2ContactPt in 𝓝 (μ0, (0 : H2ContactPt)),
      p.1 ∈ Ω_1 ∧ p.2 ∈ Metric.ball (0 : H2ContactPt) r0 ∧ c p.1 p.2 ≠ 0 ∧
      h2ContactTrans (a p.1) (S p.1 p.2) ∈ Metric.ball (Phi μ0 0) r0 ∧
      PhiInv p.1 (Phi p.1 p.2) = p.2 ∧ Phi p.1 (PhiInv p.1 (h2ContactTrans (a p.1) (S p.1 p.2))) = h2ContactTrans (a p.1) (S p.1 p.2) :=
    (continuous_fst.continuousAt.eventually (hOΩ1.mem_nhds hμ01)).and
      ((continuous_snd.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by simp [hr0]))).and
      (((hc_ana (μ0, 0) ⟨hμ0, by simp [hr0]⟩).continuousAt.eventually (isOpen_ne.mem_nhds hc0)).and
      (((hTS_ana (μ0, 0) ⟨hμ01, trivial⟩).continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by dsimp only; rw [hTS0]; simp [hr0]))).and
      (hInvL.and ((continuous_fst.continuousAt.prodMk (hTS_ana (μ0, 0) ⟨hμ01, trivial⟩).continuousAt).eventually (by dsimp only; rw [hTS0]; exact hInvR))))))
  obtain ⟨ρ_R, hρR_pos, hρR_all⟩ := Metric.eventually_nhds_iff.mp hnhds_R
  let Ω_2 : Set E := Metric.ball μ0 ρ_R ∩ Ω_1
  have hOΩ2 : IsOpen Ω_2 := Metric.isOpen_ball.inter hOΩ1; have hμ02 : μ0 ∈ Ω_2 := ⟨Metric.mem_ball_self hρR_pos, hμ01⟩
  have hΩ2_prop := fun μ (hμ : μ ∈ Ω_2) x (hx : x ∈ Metric.ball (0 : H2ContactPt) ρ_R) =>
    hρR_all (y := (μ, x)) (by rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hμ.1) (Metric.mem_ball.mp hx))
  have hR_ana2 : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => R p.1 p.2) (Ω_2 ×ˢ Metric.ball (0 : H2ContactPt) ρ_R) := fun p hp =>
    AnalyticAt.comp (f := fun z : E × H2ContactPt => (z.1, Psi z.1 z.2)) (hSInv_ana (p.1, Psi p.1 p.2) ⟨hp.1.2, trivial⟩)
      (h4s_analyticAt_prod analyticAt_fst (hPsi_ana p ⟨hΩ1_sub hp.1.2, (hΩ2_prop p.1 hp.1 p.2 hp.2).2.1⟩))
  have hRInv_ana2 : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => RInv p.1 p.2) (Ω_2 ×ˢ Metric.ball (0 : H2ContactPt) ρ_R) := fun p hp =>
    AnalyticAt.comp (f := fun z : E × H2ContactPt => (z.1, h2ContactTrans (a z.1) (S z.1 z.2)))
      (hPhiInv_ana (p.1, h2ContactTrans (a p.1) (S p.1 p.2)) ⟨hΩ1_sub hp.1.2, (hΩ2_prop p.1 hp.1 p.2 hp.2).2.2.2.1⟩)
      (h4s_analyticAt_prod analyticAt_fst (hTS_ana p ⟨hp.1.2, trivial⟩))
  have hR_inv2 : ∀ μ ∈ Ω_2, ∀ x ∈ Metric.ball (0 : H2ContactPt) ρ_R, RInv μ (R μ x) = x ∧ R μ (RInv μ x) = x := fun μ hμ x hx => by
    have hp := hΩ2_prop μ hμ x hx; rcases hFac.2.1 (c μ 0) (L μ) (h2b_pt μ (hΩ1_sub hμ.2) hμ.2.1.2).1 with ⟨_, _, _, _, _, _, _, hWLinv⟩
    refine ⟨?_, ?_⟩
    · change PhiInv μ (h2ContactTrans (a μ) (h2WeightedLeading (c μ 0) (L μ) (h2WeightedLeading (c μ 0)⁻¹ (L μ)⁻¹ (h2ContactTrans (aInv μ) (Phi μ x))))) = x
      rw [(hWLinv _).2]; dsimp only [aInv]; rw [((hFac.1 (a μ)).2.1 (Phi μ x)).2]; exact hp.2.2.2.2.1
    · change h2WeightedLeading (c μ 0)⁻¹ (L μ)⁻¹ (h2ContactTrans (aInv μ) (Phi μ (PhiInv μ (h2ContactTrans (a μ) (S μ x))))) = x
      rw [hp.2.2.2.2.2]; dsimp only [aInv]; rw [((hFac.1 (a μ)).2.1 (S μ x)).1]; exact (hWLinv x).1
  have hR_pull : ∀ μ ∈ Ω_2, ∀ x ∈ Metric.ball (0 : H2ContactPt) ρ_R, ∀ w : H2ContactPt,
      h2Alpha (R μ x) (fderiv ℂ (R μ) x w) = ((c μ 0)⁻¹ * c μ x) * h2Alpha x w := fun μ hμ x hx w => by
    have hp := hΩ2_prop μ hμ x hx
    rcases hFac.2.1 (c μ 0) (L μ) (h2b_pt μ (hΩ1_sub hμ.2) hμ.2.1.2).1 with ⟨_, _, _, _, _, _, hcspInv, _⟩
    rcases hFac.2.1 (c μ 0)⁻¹ (L μ)⁻¹ hcspInv with ⟨_, _, _, _, hSinv_cont, _, _, _⟩
    have hPsi_at := (AnalyticAt.comp (f := fun z : H2ContactPt => (μ, z)) (hPsi_ana (μ, x) ⟨hΩ1_sub hμ.2, hp.2.1⟩) (h4s_analyticAt_prod analyticAt_const analyticAt_id)).differentiableAt.hasFDerivAt
    have hSinv_at := (AnalyticAt.comp (f := fun z : H2ContactPt => (μ, z)) (hSInv_ana (μ, Psi μ x) ⟨hμ.2, trivial⟩) (h4s_analyticAt_prod analyticAt_const analyticAt_id)).differentiableAt.hasFDerivAt
    have hPhi_at := (AnalyticAt.comp (f := fun z : H2ContactPt => (μ, z)) (hPhi_ana (μ, x) ⟨hΩ1_sub hμ.2, hp.2.1⟩) (h4s_analyticAt_prod analyticAt_const analyticAt_id)).differentiableAt.hasFDerivAt
    have hfdR : fderiv ℂ (R μ) x = (fderiv ℂ (SInv μ) (Psi μ x)).comp (fderiv ℂ (Psi μ) x) := (hSinv_at.comp x hPsi_at).fderiv
    have hfdPsi : fderiv ℂ (Psi μ) x = (fderiv ℂ (h2ContactTrans (aInv μ)) (Phi μ x)).comp (fderiv ℂ (Phi μ) x) :=
      (((hFac.1 (aInv μ)).2.2.1 (Phi μ x)).differentiableAt.hasFDerivAt.comp x hPhi_at).fderiv
    rw [hfdR, ContinuousLinearMap.comp_apply]; dsimp only [R, SInv]
    rw [hSinv_cont (Psi μ x) _, hfdPsi, ContinuousLinearMap.comp_apply]; dsimp only [Psi]
    rw [(hFac.1 (aInv μ)).2.2.2.1 (Phi μ x) _, hPhi_cont μ (hΩ1_sub hμ.2) x hp.2.1 w, mul_assoc]
  have hRInv_id2 : ∀ μ ∈ Ω_2, h2HasWeightedLeadingId (RInv μ) := fun μ hμ => by
    have hRμ := (h2b_pt μ (hΩ1_sub hμ.2) hμ.2.1.2).2
    have hR0 : R μ 0 = 0 := hRμ.2.1
    have hRInv0 : RInv μ 0 = 0 := by have h := (hR_inv2 μ hμ 0 (by simp [hρR_pos])).1; rwa [hR0] at h
    exact (hFac.2.2.2.2.1 (R μ) (RInv μ) (fun x => (c μ 0)⁻¹ * c μ x) 2 (by norm_num) hRμ
      (AnalyticAt.comp (f := fun x : H2ContactPt => (μ, x)) (hRInv_ana2 (μ, 0) ⟨hμ, by simp [hρR_pos]⟩) (h4s_analyticAt_prod analyticAt_const analyticAt_id))
      hRInv0 (Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball 0 ρ_R, Metric.isOpen_ball.mem_nhds (by simp [hρR_pos]), hR_inv2 μ hμ⟩)
      (analyticAt_const.mul (AnalyticAt.comp (f := fun x : H2ContactPt => (μ, x)) (hc_ana (μ, 0) ⟨hΩ1_sub hμ.2, by simp [hr0]⟩) (h4s_analyticAt_prod analyticAt_const analyticAt_id)))
      (inv_mul_cancel₀ hμ.2.1.2)
      (Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball 0 ρ_R, Metric.isOpen_ball.mem_nhds (by simp [hρR_pos]), hR_pull μ hμ⟩)).1
  have hRW := h4s_weightedPath_param_analytic hFac hOΩ2 hρR_pos hR_ana2 (fun μ hμ => (h2b_pt μ (hΩ1_sub hμ.2) hμ.2.1.2).2)
  have hRInvW := h4s_weightedPath_param_analytic hFac hOΩ2 hρR_pos hRInv_ana2 hRInv_id2
  let r_W : ℝ := ρ_R / 8
  let φ_tot : ℂ → E → H2ContactPt → H2ContactPt := fun t μ x => h2WeightedLeading (lamS t μ) (LS t μ) (h2WeightedPath (R μ) t x)
  let ψ_tot : ℂ → E → H2ContactPt → H2ContactPt := fun t μ x => h2WeightedPath (RInv μ) t (h2WeightedLeading (lamS t μ)⁻¹ (LS t μ)⁻¹ x)
  let c_tot : ℂ → E → H2ContactPt → ℂ := fun t μ x => lamS t μ * ((c μ 0)⁻¹ * c μ (h2WeightDil t x))
  have hLS_csp : ∀ t ∈ Metric.ball (1 / 2 : ℂ) 1, ∀ μ ∈ Ω_2, h2IsCSp4 (lamS t μ) (LS t μ) := fun t ht μ hμ => by
    have h1 := hLRef_all t
    have h2 := (hRel_prop.2.2 (c μ 0, fun i j => L μ i j) hμ.2.2.2 (h2b_pt μ (hΩ1_sub hμ.2) hμ.2.1.2).1).2.2.2.2 t ht
    refine ⟨mul_ne_zero h1.1 h2.1, ?_⟩
    simp only [LS, lamS, Matrix.transpose_mul]
    calc (LRel t (c μ 0, fun i j => L μ i j)).transpose * (LRefPath t).transpose * h2J4 * (LRefPath t * LRel t (c μ 0, fun i j => L μ i j))
        = (LRel t (c μ 0, fun i j => L μ i j)).transpose * ((LRefPath t).transpose * h2J4 * LRefPath t) * LRel t (c μ 0, fun i j => L μ i j) := by
            simp only [Matrix.mul_assoc]
      _ = (LRel t (c μ 0, fun i j => L μ i j)).transpose * (lamRefPath t • h2J4) * LRel t (c μ 0, fun i j => L μ i j) := by rw [h1.2]
      _ = lamRefPath t • ((LRel t (c μ 0, fun i j => L μ i j)).transpose * h2J4 * LRel t (c μ 0, fun i j => L μ i j)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = lamRefPath t • (lamRel t (c μ 0, fun i j => L μ i j) • h2J4) := by rw [h2.2]
      _ = (lamRefPath t * lamRel t (c μ 0, fun i j => L μ i j)) • h2J4 := by rw [smul_smul]
  have hpair_at : ∀ p ∈ Metric.ball (1 / 2 : ℂ) 1 ×ˢ Ω_2, AnalyticAt ℂ (fun z : ℂ × E => (z.1, (c z.2 0, fun i j => L z.2 i j))) p := fun p hp =>
    h4s_analyticAt_prod analyticAt_fst (h4s_analyticAt_prod ((hc0_ana p.2 (hΩ1_sub hp.2.2)).comp analyticAt_snd)
      (h4s_mat4_ana fun i j => (hL_ana i j p.2 (hΩ1_sub hp.2.2)).comp analyticAt_snd))
  have hlamS_ana : AnalyticOnNhd ℂ (fun p : ℂ × E => lamS p.1 p.2) (Metric.ball (1 / 2 : ℂ) 1 ×ˢ Ω_2) := fun p hp =>
    ((hlamRefPath_ana p.1 trivial).comp analyticAt_fst).mul
      (AnalyticAt.comp (f := fun z : ℂ × E => (z.1, (c z.2 0, fun i j => L z.2 i j)))
        (hRel_prop.1 (p.1, (c p.2 0, fun i j => L p.2 i j)) ⟨hp.1, hp.2.2.2.2⟩) (hpair_at p hp))
  have hLS_ana : ∀ i j : Fin 4, AnalyticOnNhd ℂ (fun p : ℂ × E => LS p.1 p.2 i j) (Metric.ball (1 / 2 : ℂ) 1 ×ˢ Ω_2) := fun i j p hp => by
    rw [show (fun z : ℂ × E => LS z.1 z.2 i j) = fun z => ∑ k : Fin 4, LRefPath z.1 i k * LRel z.1 (c z.2 0, fun a b => L z.2 a b) k j from funext fun z => by simp [LS, Matrix.mul_apply]]
    exact h4s_analyticAt_sum _ _ _ fun k _ => ((hLRefPath_ana i k p.1 trivial).comp analyticAt_fst).mul
      (AnalyticAt.comp (f := fun z : ℂ × E => (z.1, (c z.2 0, fun a b => L z.2 a b)))
        (hRel_prop.2.1 k j (p.1, (c p.2 0, fun a b => L p.2 a b)) ⟨hp.1, hp.2.2.2.2⟩) (hpair_at p hp))
  have hB12_sub : Metric.ball (1 / 2 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) 2 := fun t ht => by
    simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at ht ⊢
    have h1 : ‖t‖ ≤ ‖t - 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := by simpa [sub_add_cancel] using norm_add_le (t - 1 / 2) (1 / 2 : ℂ)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  have hK78 : Metric.closedBall (1 / 2 : ℂ) (7 / 8) ⊆ Metric.ball (1 / 2 : ℂ) 1 := fun t ht => by simp only [Metric.mem_closedBall, Metric.mem_ball] at ht ⊢; linarith
  have hB78_sub : Metric.ball (1 / 2 : ℂ) (7 / 8) ⊆ Metric.ball (1 / 2 : ℂ) 1 := Metric.ball_subset_closedBall.trans hK78
  have hproj12 : ∀ p : ℂ × E × H2ContactPt, AnalyticAt ℂ (fun z : ℂ × E × H2ContactPt => (z.1, z.2.1)) p := fun p =>
    h4s_analyticAt_prod analyticAt_fst (h4s_ana_snd_fst p)
  have hSPath_ana : AnalyticOnNhd ℂ (fun p : ℂ × E × H2ContactPt => h2WeightedLeading (lamS p.1 p.2.1) (LS p.1 p.2.1) p.2.2) (Metric.ball (1 / 2 : ℂ) 1 ×ˢ Ω_2 ×ˢ Set.univ) := fun p hp =>
    h4s_weightedLeading_ana_at
      (AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.1)) (hlamS_ana (p.1, p.2.1) ⟨hp.1, hp.2.1⟩) (hproj12 p))
      (fun i j => AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.1)) (hLS_ana i j (p.1, p.2.1) ⟨hp.1, hp.2.1⟩) (hproj12 p))
      (h4s_ana_snd_snd p)
  have hSInvPath_ana : AnalyticOnNhd ℂ (fun p : ℂ × E × H2ContactPt => h2WeightedLeading (lamS p.1 p.2.1)⁻¹ (LS p.1 p.2.1)⁻¹ p.2.2) (Metric.ball (1 / 2 : ℂ) 1 ×ˢ Ω_2 ×ˢ Set.univ) := fun p hp => by
    rcases hFac.2.1 _ _ (hLS_csp p.1 hp.1 p.2.1 hp.2.1) with ⟨_, _, _, _, _, hLdet, _, _⟩
    exact h4s_weightedLeading_ana_at
      ((AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.1)) (hlamS_ana (p.1, p.2.1) ⟨hp.1, hp.2.1⟩) (hproj12 p)).inv (hLS_csp p.1 hp.1 p.2.1 hp.2.1).1)
      (h4s_mat_inv_analytic (fun a b => AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.1)) (hLS_ana a b (p.1, p.2.1) ⟨hp.1, hp.2.1⟩) (hproj12 p)) hLdet.ne_zero)
      (h4s_ana_snd_snd p)
  obtain ⟨Ω_3, r_init, hOΩ3, hμ03, hΩ32, hr_init, _, hr_init_W, hSInv_maps⟩ := h4s_tube_shrink Metric.isOpen_ball hOΩ2 hμ02 (by norm_num) hK78 hRW.1 hRW.1
    (hSPath_ana.continuousOn.mono fun _ hp => ⟨hp.1, hp.2.1, trivial⟩) (hSInvPath_ana.continuousOn.mono fun _ hp => ⟨hp.1, hp.2.1, trivial⟩)
    (fun t ht μ hμ => (hFac.2.1 _ _ (hLS_csp t ht μ hμ)).2.2.2.1)
    (fun t ht μ hμ => (hFac.2.1 _ _ (hFac.2.1 _ _ (hLS_csp t ht μ hμ)).2.2.2.2.2.2.1).2.2.2.1)
  have hdil0 : ∀ s : ℂ, h2WeightDil s (0 : H2ContactPt) = 0 := fun s => Prod.ext (by simp [h2WeightDil]) (Prod.ext (funext fun _ => by simp [h2WeightDil]) (funext fun _ => by simp [h2WeightDil]))
  have hdil1 : ∀ y : H2ContactPt, h2WeightDil (1 : ℂ) y = y := fun y => Prod.ext (by simp [h2WeightDil]) (Prod.ext (funext fun _ => by simp [h2WeightDil]) (funext fun _ => by simp [h2WeightDil]))
  have hwp_fix0 : ∀ (f : H2ContactPt → H2ContactPt), f 0 = 0 → ∀ t : ℂ, h2WeightedPath f t 0 = 0 := fun f hf0 t => by
    by_cases ht : t = 0 <;> simp [h2WeightedPath, ht, hdil0, hf0]
  have hwp_inv : ∀ t ∈ Metric.ball (0 : ℂ) 2, ∀ μ ∈ Ω_2, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_W,
      h2WeightedPath (RInv μ) t (h2WeightedPath (R μ) t x) = x ∧ h2WeightedPath (R μ) t (h2WeightedPath (RInv μ) t x) = x := fun t ht μ hμ x hx => by
    by_cases ht0 : t = 0
    · simp [h2WeightedPath, ht0]
    · have hd1 : ∀ y : H2ContactPt, h2WeightDil t (h2WeightDil t⁻¹ y) = y := fun y =>
        Prod.ext (by simp [h2WeightDil, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 ht0)])
          (Prod.ext (funext fun _ => by simp [h2WeightDil, ← mul_assoc, mul_inv_cancel₀ ht0]) (funext fun _ => by simp [h2WeightDil, ← mul_assoc, mul_inv_cancel₀ ht0]))
      have hd2 : ∀ y : H2ContactPt, h2WeightDil t⁻¹ (h2WeightDil t y) = y := fun y =>
        Prod.ext (by simp [h2WeightDil, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 ht0)])
          (Prod.ext (funext fun _ => by simp [h2WeightDil, ← mul_assoc, inv_mul_cancel₀ ht0]) (funext fun _ => by simp [h2WeightDil, ← mul_assoc, inv_mul_cancel₀ ht0]))
      have hri := hR_inv2 μ hμ _ (hRW.2.1 (t, μ, x) ⟨ht, hμ, hx⟩)
      simp only [h2WeightedPath, ht0, ↓reduceIte, hd1, hd2, hri.1, hri.2, and_self]
  have hS_at0 : ∀ μ ∈ Ω_3, lamS 0 μ = 1 ∧ LS 0 μ = 1 := fun μ hμ => by
    have hrel0 := hRel_prop.2.2 (c μ 0, fun i j => L μ i j) (hΩ32 hμ).2.2.2 (h2b_pt μ (hΩ1_sub (hΩ32 hμ).2) (hΩ32 hμ).2.1.2).1
    exact ⟨by simp only [lamS, lamRel, hlamRef_0, hrel0.1, mul_one], by simp only [LS, LRel, hLRef_0, hrel0.2.2.1, Matrix.mul_one]⟩
  have hS_at1 : ∀ μ ∈ Ω_3, lamS 1 μ = c μ 0 ∧ LS 1 μ = L μ := fun μ hμ => by
    have hrel1 := hRel_prop.2.2 (c μ 0, fun i j => L μ i j) (hΩ32 hμ).2.2.2 (h2b_pt μ (hΩ1_sub (hΩ32 hμ).2) (hΩ32 hμ).2.1.2).1
    rcases hFac.2.1 _ _ hRef_csp with ⟨_, _, _, _, _, href_det, _, _⟩
    exact ⟨by dsimp only [lamS, lamRel]; rw [hlamRef_1, hrel1.2.1]; exact mul_inv_cancel_left₀ hRef_csp.1 _,
      by dsimp only [LS, LRel]; rw [hLRef_1, hrel1.2.2.2.1, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ href_det, Matrix.one_mul]; rfl⟩
  have hWL_one : ∀ x : H2ContactPt, h2WeightedLeading 1 1 x = x := fun x =>
    Prod.ext (by simp [h2WeightedLeading, h2LeadingQuad]) (by simp [h2WeightedLeading, h4s_fromSymp_toSymp])
  refine ⟨ha_ana, haInv_ana, Ω_3, r_init, φ_tot, ψ_tot, c_tot, hOΩ3, hμ03, fun μ hμ => hΩ1_sub (hΩ32 hμ).2, hr_init,
    fun p hp => h4s_weightedLeading_ana_at
      (AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.1)) (hlamS_ana (p.1, p.2.1) ⟨hB78_sub hp.1, hΩ32 hp.2.1⟩) (hproj12 p))
      (fun i j => AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.1)) (hLS_ana i j (p.1, p.2.1) ⟨hB78_sub hp.1, hΩ32 hp.2.1⟩) (hproj12 p))
      (hRW.2.2 p ⟨hB12_sub (hB78_sub hp.1), hΩ32 hp.2.1, Metric.ball_subset_ball hr_init_W hp.2.2⟩),
    fun p hp => AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.1, h2WeightedLeading (lamS z.1 z.2.1)⁻¹ (LS z.1 z.2.1)⁻¹ z.2.2))
      (hRInvW.2.2 _ ⟨hB12_sub (hB78_sub hp.1), hΩ32 hp.2.1, (hSInv_maps p.1 (Metric.ball_subset_closedBall hp.1) p.2.1 hp.2.1 p.2.2 hp.2.2).2⟩)
      (h4s_analyticAt_prod analyticAt_fst (h4s_analyticAt_prod (h4s_ana_snd_fst _) (hSInvPath_ana p ⟨hB78_sub hp.1, hΩ32 hp.2.1, trivial⟩))),
    fun p hp => by
      have hdil_mem := hRW.2.1 p ⟨hB12_sub (hB78_sub hp.1), hΩ32 hp.2.1, Metric.ball_subset_ball hr_init_W hp.2.2⟩
      have h1 : AnalyticAt ℂ (fun z : ℂ × E × H2ContactPt => lamS z.1 z.2.1) p :=
        AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.1)) (hlamS_ana (p.1, p.2.1) ⟨hB78_sub hp.1, hΩ32 hp.2.1⟩) (hproj12 p)
      have h2 : AnalyticAt ℂ (fun z : ℂ × E × H2ContactPt => (c z.2.1 0)⁻¹) p :=
        (AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => z.2.1) (hc0_ana p.2.1 (hΩ1_sub (hΩ32 hp.2.1).2)) (h4s_ana_snd_fst p)).inv (hΩ32 hp.2.1).2.1.2
      have h3 : AnalyticAt ℂ (fun z : ℂ × E × H2ContactPt => c z.2.1 (h2WeightDil z.1 z.2.2)) p :=
        AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.2.1, h2WeightDil z.1 z.2.2))
          (hc_ana (p.2.1, h2WeightDil p.1 p.2.2) ⟨hΩ1_sub (hΩ32 hp.2.1).2, (hΩ2_prop p.2.1 (hΩ32 hp.2.1) _ hdil_mem).2.1⟩)
          (h4s_analyticAt_prod (h4s_ana_snd_fst p)
            (AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.2)) (h4s_weightDil_ana p.1 p.2.2) (h4s_analyticAt_prod analyticAt_fst (h4s_ana_snd_snd p))))
      exact h1.mul (h2.mul h3),
    fun t ht μ hμ x hx => mul_ne_zero (hLS_csp t (hB78_sub ht) μ (hΩ32 hμ)).1
      (mul_ne_zero (inv_ne_zero (hΩ32 hμ).2.1.2) (hΩ2_prop μ (hΩ32 hμ) _ (hRW.2.1 (t, μ, x) ⟨hB12_sub (hB78_sub ht), hΩ32 hμ, Metric.ball_subset_ball hr_init_W hx⟩)).2.2.1),
    fun t ht μ hμ => by simp only [φ_tot, hwp_fix0 (R μ) (h2b_pt μ (hΩ1_sub (hΩ32 hμ).2) (hΩ32 hμ).2.1.2).2.2.1 t]; exact (hFac.2.1 _ _ (hLS_csp t (hB78_sub ht) μ (hΩ32 hμ))).2.2.2.1,
    fun t ht μ hμ => by simp only [ψ_tot, (hFac.2.1 _ _ (hFac.2.1 _ _ (hLS_csp t (hB78_sub ht) μ (hΩ32 hμ))).2.2.2.2.2.2.1).2.2.2.1]; exact hwp_fix0 (RInv μ) (hRInv_id2 μ (hΩ32 hμ)).2.1 t,
    fun μ hμ x _ => by have h0 := hS_at0 μ hμ; simp only [φ_tot, h0.1, h0.2, h2WeightedPath, ↓reduceIte, hWL_one],
    fun μ hμ x _ => by
      have h0 := hS_at0 μ hμ
      have hM1inv : (1 : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
      simp only [ψ_tot, h0.1, h0.2, inv_one, hM1inv, h2WeightedPath, ↓reduceIte, hWL_one],
    fun t ht μ hμ x hx => by
      rcases hFac.2.1 _ _ (hLS_csp t (hB78_sub ht) μ (hΩ32 hμ)) with ⟨_, _, _, _, _, _, _, hWLinv⟩
      exact ⟨fun _ => by simp only [ψ_tot, φ_tot, (hWLinv _).1]; exact (hwp_inv t (hB12_sub (hB78_sub ht)) μ (hΩ32 hμ) x (Metric.ball_subset_ball hr_init_W hx)).1,
        fun _ => by simp only [φ_tot, ψ_tot, (hwp_inv t (hB12_sub (hB78_sub ht)) μ (hΩ32 hμ) _ (hSInv_maps t (Metric.ball_subset_closedBall ht) μ hμ x hx).2).2]; exact (hWLinv x).2⟩,
    fun t ht μ hμ x hx v => ?_,
    fun μ hμ => by
      have h1 := hS_at1 μ hμ; rcases hFac.2.1 (c μ 0) (L μ) (h2b_pt μ (hΩ1_sub (hΩ32 hμ).2) (hΩ32 hμ).2.1.2).1 with ⟨_, _, _, _, _, _, _, hWLinv⟩
      have hwp1 : ∀ (f : H2ContactPt → H2ContactPt) (y : H2ContactPt), h2WeightedPath f 1 y = f y := fun f y => by simp [h2WeightedPath, hdil1]
      exact ⟨fun x => by simp only [φ_tot, h1.1, h1.2, hwp1, R, SInv, (hWLinv (Psi μ x)).2]; exact ((hFac.1 (a μ)).2.1 (Phi μ x)).2,
        fun y => by simp only [ψ_tot, h1.1, h1.2, hwp1, RInv, S, (hWLinv _).2, aInv, ((hFac.1 (a μ)).2.1 y).2],
        fun x => by simp only [c_tot, h1.1, hdil1, mul_inv_cancel_left₀ (hΩ32 hμ).2.1.2]⟩⟩
  have hR_cont : h2Alpha (h2WeightedPath (R μ) t x) (fderiv ℂ (fun y => h2WeightedPath (R μ) t y) x v) = ((c μ 0)⁻¹ * c μ (h2WeightDil t x)) * h2Alpha x v := by
    by_cases ht0 : t = 0
    · have hfun : (fun y => h2WeightedPath (R μ) 0 y) = id := funext fun y => by simp [h2WeightedPath]
      have hd0x : h2WeightDil 0 x = 0 := Prod.ext (by simp [h2WeightDil]) (Prod.ext (funext fun _ => by simp [h2WeightDil]) (funext fun _ => by simp [h2WeightDil]))
      rw [ht0, hfun, fderiv_id, ContinuousLinearMap.id_apply, hd0x, inv_mul_cancel₀ (hΩ32 hμ).2.1.2, one_mul]; simp [h2WeightedPath]
    · obtain ⟨Dt, hDt⟩ := h4s_weightDil_lin t; obtain ⟨Dti, hDti⟩ := h4s_weightDil_lin t⁻¹
      have hfun : (fun y => h2WeightedPath (R μ) t y) = fun y => Dti (R μ (Dt y)) := funext fun y => by simp [h2WeightedPath, ht0, hDt, hDti]
      have hdil_mem := hRW.2.1 (t, μ, x) ⟨hB12_sub (hB78_sub ht), hΩ32 hμ, Metric.ball_subset_ball hr_init_W hx⟩
      have hR_at : AnalyticAt ℂ (R μ) (Dt x) := by rw [hDt]; exact AnalyticAt.comp (f := fun z : H2ContactPt => (μ, z)) (hR_ana2 (μ, h2WeightDil t x) ⟨hΩ32 hμ, hdil_mem⟩) (h4s_analyticAt_prod analyticAt_const analyticAt_id)
      have hfd : fderiv ℂ (fun y => h2WeightedPath (R μ) t y) x = Dti.comp ((fderiv ℂ (R μ) (Dt x)).comp Dt) := by
        rw [hfun]; exact (Dti.hasFDerivAt.comp x (hR_at.differentiableAt.hasFDerivAt.comp x Dt.hasFDerivAt)).fderiv
      have halpha_dil : ∀ (s : ℂ) (y w : H2ContactPt), h2Alpha (h2WeightDil s y) (h2WeightDil s w) = s ^ 2 * h2Alpha y w := fun s y w => by simp only [h2Alpha, h2WeightDil]; ring
      rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]; simp only [h2WeightedPath, ht0, ↓reduceIte, hDt, hDti]
      rw [halpha_dil t⁻¹ _ _, hR_pull μ (hΩ32 hμ) _ hdil_mem (h2WeightDil t v), halpha_dil t x v, inv_pow]
      have hsq : (t ^ 2)⁻¹ * t ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 ht0)
      linear_combination ((c μ 0)⁻¹ * c μ (h2WeightDil t x)) * h2Alpha x v * hsq
  have hRt_at : HasFDerivAt (fun y : H2ContactPt => h2WeightedPath (R μ) t y)
      (fderiv ℂ (fun y : H2ContactPt => h2WeightedPath (R μ) t y) x) x :=
    (AnalyticAt.comp (f := fun y : H2ContactPt => (t, μ, y)) (hRW.2.2 (t, μ, x) ⟨hB12_sub (hB78_sub ht), hΩ32 hμ, Metric.ball_subset_ball hr_init_W hx⟩)
      (h4s_analyticAt_prod analyticAt_const (h4s_analyticAt_prod analyticAt_const analyticAt_id))).differentiableAt.hasFDerivAt
  have hSt_at : HasFDerivAt (h2WeightedLeading (lamS t μ) (LS t μ))
      (fderiv ℂ (h2WeightedLeading (lamS t μ) (LS t μ)) (h2WeightedPath (R μ) t x)) (h2WeightedPath (R μ) t x) :=
    (h4s_weightedLeading_ana_at (lam := fun _ => lamS t μ) (L := fun _ => LS t μ)
      analyticAt_const (fun _ _ => analyticAt_const) analyticAt_id).differentiableAt.hasFDerivAt
  have hcomp_fd : fderiv ℂ (φ_tot t μ) x =
      (fderiv ℂ (h2WeightedLeading (lamS t μ) (LS t μ)) (h2WeightedPath (R μ) t x)).comp
        (fderiv ℂ (fun y : H2ContactPt => h2WeightedPath (R μ) t y) x) :=
    (hSt_at.comp x hRt_at).fderiv
  rcases hFac.2.1 _ _ (hLS_csp t (hB78_sub ht) μ (hΩ32 hμ)) with ⟨_, _, _, _, hS_cont, _, _, _⟩
  rw [hcomp_fd, ContinuousLinearMap.comp_apply]; dsimp only [φ_tot, c_tot]
  rw [hS_cont _ _, hR_cont]; ring

private lemma h4s_contactTrans_small_bound {b b0 x : H2ContactPt} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hb : ‖b - b0‖ < δ) (hx : ‖x‖ < r) :
    ‖h2ContactTrans b x - b0‖ < (1 + 2 * ‖b0‖) * r + (1 + 2 * r) * δ := by
  have hbound_pos : 0 < (1 + 2 * ‖b0‖) * r + (1 + 2 * r) * δ := by have := norm_nonneg b0; nlinarith
  have hax1 : ‖b.1 - b0.1‖ ≤ ‖b - b0‖ := norm_fst_le (b - b0)
  have haxq : ∀ i : Fin 2, ‖b.2.1 i - b0.2.1 i‖ ≤ ‖b - b0‖ := fun i =>
    (norm_le_pi_norm (b.2.1 - b0.2.1) i).trans ((norm_fst_le (b.2 - b0.2)).trans (norm_snd_le (b - b0)))
  have haxp : ∀ i : Fin 2, ‖b.2.2 i - b0.2.2 i‖ ≤ ‖b - b0‖ := fun i =>
    (norm_le_pi_norm (b.2.2 - b0.2.2) i).trans ((norm_snd_le (b.2 - b0.2)).trans (norm_snd_le (b - b0)))
  have hbp : ∀ i : Fin 2, ‖b.2.2 i‖ ≤ ‖b0‖ + δ := fun i => by
    have h1 : ‖b.2.2 i‖ ≤ ‖b.2.2 i - b0.2.2 i‖ + ‖b0.2.2 i‖ := by
      simpa [sub_add_cancel] using norm_add_le (b.2.2 i - b0.2.2 i) (b0.2.2 i)
    have h2 : ‖b0.2.2 i‖ ≤ ‖b0‖ :=
      (norm_le_pi_norm b0.2.2 i).trans ((norm_snd_le b0.2).trans (norm_snd_le b0))
    linarith [haxp i, hb]
  have hx1 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  have hxq : ∀ i : Fin 2, ‖x.2.1 i‖ ≤ ‖x‖ := fun i =>
    (norm_le_pi_norm x.2.1 i).trans ((norm_fst_le x.2).trans (norm_snd_le x))
  have hxp : ∀ i : Fin 2, ‖x.2.2 i‖ ≤ ‖x‖ := fun i =>
    (norm_le_pi_norm x.2.2 i).trans ((norm_snd_le x.2).trans (norm_snd_le x))
  have hb0_nn : 0 ≤ ‖b0‖ := norm_nonneg b0
  rw [Prod.norm_def, Prod.norm_def]; refine max_lt ?_ (max_lt ?_ ?_)
  · change ‖x.1 + b.1 - (b.2.2 0 * x.2.1 0 + b.2.2 1 * x.2.1 1) - b0.1‖ < _
    rw [show x.1 + b.1 - (b.2.2 0 * x.2.1 0 + b.2.2 1 * x.2.1 1) - b0.1 =
        (x.1 + (b.1 - b0.1)) - (b.2.2 0 * x.2.1 0 + b.2.2 1 * x.2.1 1) by ring]
    have htri : ‖(x.1 + (b.1 - b0.1)) - (b.2.2 0 * x.2.1 0 + b.2.2 1 * x.2.1 1)‖ ≤
        ‖x.1‖ + ‖b.1 - b0.1‖ + (‖b.2.2 0‖ * ‖x.2.1 0‖ + ‖b.2.2 1‖ * ‖x.2.1 1‖) := by
      calc _ ≤ ‖x.1 + (b.1 - b0.1)‖ + ‖b.2.2 0 * x.2.1 0 + b.2.2 1 * x.2.1 1‖ := norm_sub_le _ _
        _ ≤ (‖x.1‖ + ‖b.1 - b0.1‖) + (‖b.2.2 0 * x.2.1 0‖ + ‖b.2.2 1 * x.2.1 1‖) :=
            add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ = _ := by simp only [norm_mul]
    have hm0 := mul_le_mul (hbp 0) ((hxq 0).trans hx.le) (norm_nonneg _) (by linarith)
    have hm1 := mul_le_mul (hbp 1) ((hxq 1).trans hx.le) (norm_nonneg _) (by linarith)
    nlinarith only [htri, hx1, hx, hax1, hb, hm0, hm1]
  · rw [pi_norm_lt_iff hbound_pos]; intro i
    change ‖x.2.1 i + b.2.1 i - b0.2.1 i‖ < _
    rw [show x.2.1 i + b.2.1 i - b0.2.1 i = x.2.1 i + (b.2.1 i - b0.2.1 i) by ring]
    have h1 := norm_add_le (x.2.1 i) (b.2.1 i - b0.2.1 i)
    nlinarith only [h1, hxq i, hx, haxq i, hb, hb0_nn, hr, hδ]
  · rw [pi_norm_lt_iff hbound_pos]; intro i
    change ‖x.2.2 i + b.2.2 i - b0.2.2 i‖ < _
    rw [show x.2.2 i + b.2.2 i - b0.2.2 i = x.2.2 i + (b.2.2 i - b0.2.2 i) by ring]
    have h1 := norm_add_le (x.2.2 i) (b.2.2 i - b0.2.2 i)
    nlinarith only [h1, hxp i, hx, haxp i, hb, hb0_nn, hr, hδ]

private lemma h4s_contactTrans_inv_small_bound {c c0 b0 x : H2ContactPt} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (h0 : h2ContactTrans c0 b0 = 0)
    (hc : ‖c - c0‖ < δ) (hx : ‖x - b0‖ < r) :
    ‖h2ContactTrans c x‖ < (1 + 2 * ‖c0‖) * r + (1 + 2 * ‖b0‖ + 2 * r) * δ := by
  have hc0_nn : 0 ≤ ‖c0‖ := norm_nonneg c0
  have hb0_nn : 0 ≤ ‖b0‖ := norm_nonneg b0
  have hbound_pos : 0 < (1 + 2 * ‖c0‖) * r + (1 + 2 * ‖b0‖ + 2 * r) * δ := by nlinarith
  have h01 : b0.1 + c0.1 - (c0.2.2 0 * b0.2.1 0 + c0.2.2 1 * b0.2.1 1) = 0 := congrArg Prod.fst h0
  have h0q : ∀ i : Fin 2, b0.2.1 i + c0.2.1 i = 0 := fun i => congrFun (congrArg (fun p : H2ContactPt => p.2.1) h0) i
  have h0p : ∀ i : Fin 2, b0.2.2 i + c0.2.2 i = 0 := fun i => congrFun (congrArg (fun p : H2ContactPt => p.2.2) h0) i
  have hdx1 : ‖x.1 - b0.1‖ ≤ ‖x - b0‖ := norm_fst_le (x - b0)
  have hdxq : ∀ i : Fin 2, ‖x.2.1 i - b0.2.1 i‖ ≤ ‖x - b0‖ := fun i =>
    (norm_le_pi_norm (x.2.1 - b0.2.1) i).trans ((norm_fst_le (x.2 - b0.2)).trans (norm_snd_le (x - b0)))
  have hdxp : ∀ i : Fin 2, ‖x.2.2 i - b0.2.2 i‖ ≤ ‖x - b0‖ := fun i =>
    (norm_le_pi_norm (x.2.2 - b0.2.2) i).trans ((norm_snd_le (x.2 - b0.2)).trans (norm_snd_le (x - b0)))
  have hdc1 : ‖c.1 - c0.1‖ ≤ ‖c - c0‖ := norm_fst_le (c - c0)
  have hdcq : ∀ i : Fin 2, ‖c.2.1 i - c0.2.1 i‖ ≤ ‖c - c0‖ := fun i =>
    (norm_le_pi_norm (c.2.1 - c0.2.1) i).trans ((norm_fst_le (c.2 - c0.2)).trans (norm_snd_le (c - c0)))
  have hdcp : ∀ i : Fin 2, ‖c.2.2 i - c0.2.2 i‖ ≤ ‖c - c0‖ := fun i =>
    (norm_le_pi_norm (c.2.2 - c0.2.2) i).trans ((norm_snd_le (c.2 - c0.2)).trans (norm_snd_le (c - c0)))
  have hc0p : ∀ i : Fin 2, ‖c0.2.2 i‖ ≤ ‖c0‖ := fun i =>
    (norm_le_pi_norm c0.2.2 i).trans ((norm_snd_le c0.2).trans (norm_snd_le c0))
  have hxq_bd : ∀ i : Fin 2, ‖x.2.1 i‖ ≤ ‖b0‖ + r := fun i => by
    have h1 : ‖x.2.1 i‖ ≤ ‖x.2.1 i - b0.2.1 i‖ + ‖b0.2.1 i‖ := by
      simpa [sub_add_cancel] using norm_add_le (x.2.1 i - b0.2.1 i) (b0.2.1 i)
    have h2 : ‖b0.2.1 i‖ ≤ ‖b0‖ :=
      (norm_le_pi_norm b0.2.1 i).trans ((norm_fst_le b0.2).trans (norm_snd_le b0))
    linarith [hdxq i, hx]
  rw [Prod.norm_def, Prod.norm_def]; refine max_lt ?_ (max_lt ?_ ?_)
  · change ‖x.1 + c.1 - (c.2.2 0 * x.2.1 0 + c.2.2 1 * x.2.1 1)‖ < _
    have hrew : x.1 + c.1 - (c.2.2 0 * x.2.1 0 + c.2.2 1 * x.2.1 1) =
        ((x.1 - b0.1) + (c.1 - c0.1)) -
        ((c0.2.2 0 * (x.2.1 0 - b0.2.1 0) + c0.2.2 1 * (x.2.1 1 - b0.2.1 1)) +
         ((c.2.2 0 - c0.2.2 0) * x.2.1 0 + (c.2.2 1 - c0.2.2 1) * x.2.1 1)) := by linear_combination h01
    rw [hrew]
    have htri : ‖((x.1 - b0.1) + (c.1 - c0.1)) -
        ((c0.2.2 0 * (x.2.1 0 - b0.2.1 0) + c0.2.2 1 * (x.2.1 1 - b0.2.1 1)) +
         ((c.2.2 0 - c0.2.2 0) * x.2.1 0 + (c.2.2 1 - c0.2.2 1) * x.2.1 1))‖ ≤
        ‖x.1 - b0.1‖ + ‖c.1 - c0.1‖ +
        (‖c0.2.2 0‖ * ‖x.2.1 0 - b0.2.1 0‖ + ‖c0.2.2 1‖ * ‖x.2.1 1 - b0.2.1 1‖) +
        (‖c.2.2 0 - c0.2.2 0‖ * ‖x.2.1 0‖ + ‖c.2.2 1 - c0.2.2 1‖ * ‖x.2.1 1‖) := by
      have h1 := norm_sub_le ((x.1 - b0.1) + (c.1 - c0.1))
        ((c0.2.2 0 * (x.2.1 0 - b0.2.1 0) + c0.2.2 1 * (x.2.1 1 - b0.2.1 1)) +
         ((c.2.2 0 - c0.2.2 0) * x.2.1 0 + (c.2.2 1 - c0.2.2 1) * x.2.1 1))
      have h2 := norm_add_le (x.1 - b0.1) (c.1 - c0.1)
      have h3 := norm_add_le (c0.2.2 0 * (x.2.1 0 - b0.2.1 0) + c0.2.2 1 * (x.2.1 1 - b0.2.1 1))
        ((c.2.2 0 - c0.2.2 0) * x.2.1 0 + (c.2.2 1 - c0.2.2 1) * x.2.1 1)
      have h4 := norm_add_le (c0.2.2 0 * (x.2.1 0 - b0.2.1 0)) (c0.2.2 1 * (x.2.1 1 - b0.2.1 1))
      have h5 := norm_add_le ((c.2.2 0 - c0.2.2 0) * x.2.1 0) ((c.2.2 1 - c0.2.2 1) * x.2.1 1)
      simp only [norm_mul] at h4 h5; linarith
    have ha0 := mul_le_mul (hc0p 0) ((hdxq 0).trans hx.le) (norm_nonneg _) hc0_nn
    have ha1 := mul_le_mul (hc0p 1) ((hdxq 1).trans hx.le) (norm_nonneg _) hc0_nn
    have hb0' := mul_le_mul ((hdcp 0).trans hc.le) (hxq_bd 0) (norm_nonneg _) hδ
    have hb1' := mul_le_mul ((hdcp 1).trans hc.le) (hxq_bd 1) (norm_nonneg _) hδ
    nlinarith only [htri, hdx1, hx, hdc1, hc, ha0, ha1, hb0', hb1']
  · rw [pi_norm_lt_iff hbound_pos]; intro i
    change ‖x.2.1 i + c.2.1 i‖ < _
    rw [show x.2.1 i + c.2.1 i = (x.2.1 i - b0.2.1 i) + (c.2.1 i - c0.2.1 i) by linear_combination h0q i]
    have h1 := norm_add_le (x.2.1 i - b0.2.1 i) (c.2.1 i - c0.2.1 i)
    nlinarith only [h1, hdxq i, hx, hdcq i, hc, hc0_nn, hb0_nn, hr, hδ]
  · rw [pi_norm_lt_iff hbound_pos]; intro i
    change ‖x.2.2 i + c.2.2 i‖ < _
    rw [show x.2.2 i + c.2.2 i = (x.2.2 i - b0.2.2 i) + (c.2.2 i - c0.2.2 i) by linear_combination h0p i]
    have h1 := norm_add_le (x.2.2 i - b0.2.2 i) (c.2.2 i - c0.2.2 i)
    nlinarith only [h1, hdxp i, hx, hdcp i, hc, hc0_nn, hb0_nn, hr, hδ]

private lemma h4s_transOp_fam {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω' : Set E} {U_in U_out : Set F1PhasePt} {m : ℤ} {b : E → H2ContactPt} {P : E → F1ZSym}
    (hOΩ' : IsOpen Ω') (hb : AnalyticOnNhd ℂ b Ω') (hOout : IsOpen U_out) (hCout : f1IsConic U_out)
    (hmaps : ∀ μ ∈ Ω', ∀ q ∈ U_out, h2ContactTransPhase (b μ) q ∈ U_in) (hP : h2FamilyIsAnalytic m Ω' U_in P) :
    h2FamilyIsAnalytic m Ω' U_out (fun μ => h2ContactTransOpLift (b μ) (P μ)) := by
  have hphase_ana : AnalyticOnNhd ℂ (fun p : E × F1PhasePt => h2ContactTransPhase (b p.1) p.2) (Ω' ×ˢ U_out) :=
    fun p hp => h4s_contactTransPhase_ana_at ((hb p.1 hp.1).comp analyticAt_fst) analyticAt_snd
  refine ⟨⟨hOΩ', hOout, hCout, fun μ hμ d hd q hq => hP.1.2.2.2.1 μ hμ d hd _ (hmaps μ hμ q hq),
    fun r => ⟨fun p hp => AnalyticAt.comp (f := fun z : E × F1PhasePt => (z.1, h2ContactTransPhase (b z.1) z.2))
        ((hP.1.2.2.2.2 r).1 (p.1, h2ContactTransPhase (b p.1) p.2) ⟨hp.1, hmaps p.1 hp.1 p.2 hp.2⟩)
        (h4s_analyticAt_prod analyticAt_fst (hphase_ana p hp)),
      fun μ hμ q hq c hc => by
        have hscale : h2ContactTransPhase (b μ) (q.1, c • q.2) = ((h2ContactTransPhase (b μ) q).1, c • (h2ContactTransPhase (b μ) q).2) :=
          Prod.ext rfl (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase] <;> ring)
        simp only [f1ZPiece, h2ContactTransOpLift, hscale]; exact (hP.1.2.2.2.2 r).2 μ hμ _ (hmaps μ hμ q hq) c hc⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  let K' : Set F1PhasePt := (fun p : E × F1PhasePt => h2ContactTransPhase (b p.1) p.2) '' (S ×ˢ K)
  obtain ⟨M, A, hM, hA, hG⟩ := hP.2 S K' hS hSsub
    ((hS.prod hK).image_of_continuousOn (hphase_ana.continuousOn.mono (Set.prod_mono hSsub hKsub)))
    (by rintro _ ⟨⟨μ, q⟩, ⟨hμ, hq⟩, rfl⟩; exact hmaps μ (hSsub hμ) q (hKsub hq))
  exact ⟨M, A, hM, hA, fun μ hμ => ⟨hM, hA, fun r q hq => (hG μ hμ).2.2 r (h2ContactTransPhase (b μ) q) ⟨(μ, q), ⟨hμ, hq⟩, rfl⟩⟩⟩

private lemma h4s_transOp_sheaf (hFac : T_h_2_contact_factor_v1) (b : H2ContactPt)
    {U_in U_out : Set F1PhasePt} (hSin : U_in ⊆ f1ConicSector) :
    f1IsSheafLocalOpMap U_in U_out (h2ContactTransOpLift b) (h2ContactTransPhase b) := by
  intro V_src V_tgt hOs hCs hSs hOt hCt _ hMaps
  have hm := ((hFac.1 b).2.2.2.2.2 V_src hOs hCs (hSs.trans hSin)).2.2.2.1
  exact ⟨fun P Q hPQ d q hq => hm.1 P Q hPQ d q (hMaps hq),
    fun d q hq => hm.2.1 d q (hMaps hq),
    fun P Q d q hq => hm.2.2.1 P Q d q (hMaps hq),
    fun c P d q hq => hm.2.2.2.1 c P d q (hMaps hq),
    fun m P hP => let ha := (hm.2.2.2.2.1 m P hP).1
      ⟨h4s_f1ZIsAnalytic_mono hOt hCt hMaps ha, fun q hq => (hm.2.2.2.2.1 m P hP).2 q (hMaps hq)⟩,
    fun m n P Q hP hQ d q hq => hm.2.2.2.2.2.1 m n P Q hP hQ d q (hMaps hq),
    fun m P hP d q hq => hm.2.2.2.2.2.2 m P hP d q (hMaps hq)⟩

private lemma h4s_sheaf_comp {U1 U2 U3 : Set F1PhasePt}
    {Φ1 Φ2 Φ3 : F1PhasePt → F1PhasePt} {g1 g2 : F1ZSym → F1ZSym}
    (hO2 : IsOpen U2) (hC2 : f1IsConic U2)
    (_hΦ2_cont : ContinuousOn Φ2 U3)
    (_hΦ2_scale : ∀ q ∈ U3, ∀ c : ℂ, c ≠ 0 → Φ2 (q.1, c • q.2) = ((Φ2 q).1, c • (Φ2 q).2))
    (hMaps2 : Set.MapsTo Φ2 U3 U2)
    (hΦ1_cont : ContinuousOn Φ1 U2)
    (hΦ1_scale : ∀ q ∈ U2, ∀ c : ℂ, c ≠ 0 → Φ1 (q.1, c • q.2) = ((Φ1 q).1, c • (Φ1 q).2))
    (hEqΦ : ∀ q ∈ U3, Φ1 (Φ2 q) = Φ3 q)
    (hg1 : f1IsSheafLocalOpMap U1 U2 g1 Φ1)
    (hg2 : f1IsSheafLocalOpMap U2 U3 g2 Φ2) :
    f1IsSheafLocalOpMap U1 U3 (fun P => g2 (g1 P)) Φ3 := by
  intro V1 V3 hO1 hC1 hS1 hO3 hC3 hS3 hMaps13
  let V2 : Set F1PhasePt := U2 ∩ Φ1 ⁻¹' V1
  have hO2' : IsOpen V2 := hΦ1_cont.isOpen_inter_preimage hO2 hO1
  have hC2' : f1IsConic V2 := fun q hq c hc =>
    ⟨hC2 q hq.1 c hc, by show Φ1 (q.1, c • q.2) ∈ V1; rw [hΦ1_scale q hq.1 c hc]; exact hC1 (Φ1 q) hq.2 c hc⟩
  have hMaps23 : Set.MapsTo Φ2 V3 V2 := fun q hq =>
    ⟨hMaps2 (hS3 hq), by show Φ1 (Φ2 q) ∈ V1; rw [hEqΦ q (hS3 hq)]; exact hMaps13 hq⟩
  have h1 := hg1 V1 V2 hO1 hC1 hS1 hO2' hC2' Set.inter_subset_left (fun _ h => h.2)
  have h2 := hg2 V2 V3 hO2' hC2' Set.inter_subset_left hO3 hC3 hS3 hMaps23
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    fun d q hq => (h2.1 _ _ h1.2.1 d q hq).trans (h2.2.1 d q hq),
    fun P Q d q hq => (h2.1 _ _ (h1.2.2.1 P Q) d q hq).trans (h2.2.2.1 _ _ d q hq),
    fun c P d q hq => (h2.1 _ _ (h1.2.2.2.1 c P) d q hq).trans (h2.2.2.2.1 c _ d q hq),
    fun m P hP => ⟨(h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).1, fun q hq =>
      ((h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).2 q hq).trans
        (((h1.2.2.2.2.1 m P hP).2 (Φ2 q) (hMaps23 hq)).trans (by dsimp only; rw [hEqΦ q (hS3 hq)]))⟩,
    fun m n P Q hP hQ d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
        (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1 d q hq),
    fun m P hP d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP) d q hq).trans
        (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1 d q hq)⟩

/-! ### 4. Part (1): Sheaf-Local Contact Quantization of Holomorphic Darboux Families -/

/-- Build a single sheaf-local quantization operator `k μ` on `(U_src, U_tgt)` from a classical
tube flow `(D_t, Ω', U_src, U_tgt, U_big, H, Φ, Ψ, B)` using `T_f_4` Clause (6a) + `T_f_6` Clause (4). -/
private lemma h4s_flow_to_sheaf_op
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1) (hF6 : T_f_6_tube_transport_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω' : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt} {B : ℂ → E → F1ZSym}
    (h1Dt : (1 : ℂ) ∈ D_t)
    (hfl : f4IsClassicalTubeFlow D_t Ω' U_src U_tgt U_big H Φ Ψ)
    (hInvBig : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ U_big, Φ t μ q ∈ U_src → Ψ t μ (Φ t μ q) = q)
    (hB_fam : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω') U_big (fun x => B x.1 x.2))
    (hB_prin : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ U_big, f1Principal 1 (B t μ) q = H t μ q)
    (hB_skew : ∀ t ∈ D_t, ∀ μ ∈ Ω', f1ZEqOn U_big (f1ZAdjoint 1 (B t μ)) (f1ZSmul (-1) (B t μ))) :
    ∃ k : E → F1ZSym → F1ZSym,
      (∀ μ ∈ Ω', f1IsSheafLocalOpMap U_src U_tgt (k μ) (Φ 1 μ)) ∧
      (∀ μ ∈ Ω', ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        V_tgt ⊆ U_tgt → Set.MapsTo (Φ 1 μ) V_tgt V_src →
        f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (k μ P)
          (f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P 1)) ∧
      (∀ (Ω1 : Set E) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
        IsOpen Ω1 → Ω1 ⊆ Ω' →
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        (∀ μ ∈ Ω1, Set.MapsTo (Φ 1 μ) V_tgt V_src) →
        h2FamilyIsAnalytic m Ω1 V_src P →
        h2FamilyIsAnalytic m Ω1 V_tgt (fun μ => k μ (P μ))) := by
  have hOΩ' : IsOpen Ω' := hfl.2.1
  have hSub_tb : U_tgt ⊆ U_big := hfl.2.2.2.2.2.2.2.2.1
  have hQ_f4 := hF4.2.2.2.2.2.1 E D_t Ω' U_src U_tgt U_big H Φ Ψ B hfl hB_fam hB_prin
  have hsub_flow : ∀ (V : Set F1PhasePt), IsOpen V → f1IsConic V → V ⊆ U_src →
      f4IsClassicalTubeFlow D_t Ω' V ∅ U_big H Φ Ψ ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ U_big, Φ t μ q ∈ V → Ψ t μ (Φ t μ q) = q) := fun V hOV hCV hVs => by
    rcases hfl with ⟨h1, h2, _, _, _, _, h7, h8, _, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, h20⟩
    exact ⟨⟨h1, h2, hOV, hCV, isOpen_empty, fun _ h => h.elim, h7, h8, Set.empty_subset _,
      h10, h11, h12, h13.mono fun _ hp => ⟨hp.1, hp.2.1, hVs hp.2.2⟩,
      fun _ _ _ _ _ h => h.elim, fun t ht μ hμ z hz => h15 t ht μ hμ z (hVs hz),
      h16, fun μ hμ z hz => h17 μ hμ z (hVs hz), h18,
      fun t ht μ hμ z hz => h19 t ht μ hμ z (hVs hz), h20⟩,
      fun t ht μ hμ q hq hΦq => hInvBig t ht μ hμ q hq (hVs hΦq)⟩
  have hQ_f6 : ∀ (V : Set F1PhasePt), IsOpen V → f1IsConic V → V ⊆ U_src →
      let Q : ℤ → E → F1ZSym → ℂ → F1ZSym := fun m μ P t =>
        f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P t
      (∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℂ E']
        (m : ℤ) (Ω_e : Set E') (τ : E' → ℂ) (g : E' → E) (W_tgt : Set F1PhasePt) (P : E → F1ZSym),
        IsOpen Ω_e → AnalyticOnNhd ℂ τ Ω_e → AnalyticOnNhd ℂ g Ω_e →
        (∀ y ∈ Ω_e, τ y ∈ D_t ∧ g y ∈ Ω') →
        IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ U_big →
        (∀ y ∈ Ω_e, ∀ q ∈ W_tgt, Φ (τ y) (g y) q ∈ V) →
        f4FamilyIsAnalytic m Ω' V P →
        f4FamilyIsAnalytic m Ω_e W_tgt (fun y : E' => Q m (g y) (P (g y)) (τ y))) ∧
      (∀ (m : ℤ) (t0 : ℂ) (μ0 : E) (W_tgt : Set F1PhasePt) (P : F1ZSym),
        t0 ∈ D_t → μ0 ∈ Ω' →
        IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ U_big →
        (∀ q ∈ W_tgt, Φ t0 μ0 q ∈ V) →
        f1ZIsAnalytic m V P →
        f1ZIsAnalytic m W_tgt (Q m μ0 P t0)) ∧
      (∀ (t0 : ℂ) (μ0 : E) (q0 : F1PhasePt),
        t0 ∈ D_t → μ0 ∈ Ω' → q0 ∈ U_big → Φ t0 μ0 q0 ∈ V →
        (∀ (m m' : ℤ) (P : F1ZSym), m ≤ m' → f1ZIsAnalytic m V P →
          ∀ d : ℤ, Q m' μ0 P t0 d q0.1 q0.2 = Q m μ0 P t0 d q0.1 q0.2) ∧
        (∀ d : ℤ, Q 0 μ0 f1ZOne t0 d q0.1 q0.2 = f1ZOne d q0.1 q0.2) ∧
        (∀ (m : ℤ) (c : ℂ) (P1 P2 : F1ZSym), f1ZIsAnalytic m V P1 → f1ZIsAnalytic m V P2 →
          (∀ d : ℤ, Q m μ0 (f1ZAdd P1 P2) t0 d q0.1 q0.2 = f1ZAdd (Q m μ0 P1 t0) (Q m μ0 P2 t0) d q0.1 q0.2) ∧
          (∀ d : ℤ, Q m μ0 (f1ZSmul c P1) t0 d q0.1 q0.2 = f1ZSmul c (Q m μ0 P1 t0) d q0.1 q0.2)) ∧
        (∀ (m n : ℤ) (P1 P2 : F1ZSym), f1ZIsAnalytic m V P1 → f1ZIsAnalytic n V P2 →
          ∀ d : ℤ, Q (m + n) μ0 (f1ZProd m n P1 P2) t0 d q0.1 q0.2 =
            f1ZProd m n (Q m μ0 P1 t0) (Q n μ0 P2 t0) d q0.1 q0.2) ∧
        (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V P →
          (∀ τ ∈ D_t, f1ZEqOn U_big (f1ZAdjoint 1 (B τ μ0)) (f1ZSmul (-1) (B τ μ0))) →
          ∀ d : ℤ, Q m μ0 (f1ZAdjoint m P) t0 d q0.1 q0.2 = f1ZAdjoint m (Q m μ0 P t0) d q0.1 q0.2) ∧
        (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V P →
          f1Principal m (Q m μ0 P t0) q0 = f4ClassicalPullback (Φ t0 μ0) (f1Principal m P) q0) ∧
        (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V P →
          ∀ d : ℤ, d ≤ m →
            HasDerivAt (fun τ => Q m μ0 P τ d q0.1 q0.2)
              (f1ZComm 1 m (B t0 μ0) (Q m μ0 P t0) d q0.1 q0.2) t0)) := fun V hOV hCV hVs =>
    let hfV := hsub_flow V hOV hCV hVs
    hF6.2.2.2.1 E D_t Ω' V U_big H Φ Ψ B hfV.1 hfV.2 hB_fam hB_prin
  have hk_ex : ∀ μ ∈ Ω', ∃ kμ : F1ZSym → F1ZSym,
      f1IsSheafLocalOpMap U_src U_tgt kμ (Φ 1 μ) ∧
      ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        V_tgt ⊆ U_tgt → Set.MapsTo (Φ 1 μ) V_tgt V_src →
        f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (kμ P)
          (f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P 1) := by
    intro μ hμ
    let Qt : ℤ → F1ZSym → F1ZSym := fun m P =>
      f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P 1
    obtain ⟨kμ, hkμ⟩ := h4s_stalk_linear_ext (D_src := U_src) (D_tgt := U_tgt) (Φ := Φ 1 μ) (Qt := Qt)
      (fun q hq m1 m2 V1 V2 W P1 P2 hO1 hC1 hS1 hq1 hO2 hC2 hS2 hq2 hOW hqW hW12 hP1 hP2 hEq d => by
        set M := max m1 m2
        have hF1_q := (hQ_f6 V1 hO1 hC1 hS1).2.2 1 μ q h1Dt hμ (hSub_tb hq) hq1
        have hF2_q := (hQ_f6 V2 hO2 hC2 hS2).2.2 1 μ q h1Dt hμ (hSub_tb hq) hq2
        have h1 : Qt m1 P1 d q.1 q.2 = Qt M P1 d q.1 q.2 :=
          (hF1_q.1 m1 M P1 (le_max_left m1 m2) hP1 d).symm
        have h2 : Qt m2 P2 d q.1 q.2 = Qt M P2 d q.1 q.2 :=
          (hF2_q.1 m2 M P2 (le_max_right m1 m2) hP2 d).symm
        -- Conic thickening of W inside V1 ∩ V2
        let Wc : Set F1PhasePt := {z | ∃ c : ℂ, c ≠ 0 ∧ (z.1, c • z.2) ∈ W}
        have hOWc : IsOpen Wc := by
          rw [isOpen_iff_forall_mem_open]; rintro z ⟨c, hc, hzc⟩
          refine ⟨(fun w : F1PhasePt => (w.1, c • w.2)) ⁻¹' W, fun w hw => ⟨c, hc, hw⟩,
            hOW.preimage (continuous_fst.prodMk ((continuous_const (y := c)).smul continuous_snd)), hzc⟩
        have hCWc : f1IsConic Wc := fun z ⟨c, hc, hzc⟩ a ha =>
          ⟨c * a⁻¹, mul_ne_zero hc (inv_ne_zero ha), by
            have heq : (c * a⁻¹) • (a • z.2) = c • z.2 := by
              rw [smul_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one]
            simpa only [heq] using hzc⟩
        have hWc12 : Wc ⊆ V1 ∩ V2 := fun z ⟨c, hc, hzc⟩ => by
          have h12 := hW12 hzc
          have heq : c⁻¹ • (c • z.2) = z.2 := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
          exact ⟨by simpa only [heq] using hC1 _ h12.1 c⁻¹ (inv_ne_zero hc),
                 by simpa only [heq] using hC2 _ h12.2 c⁻¹ (inv_ne_zero hc)⟩
        have hqWc : Φ 1 μ q ∈ Wc := ⟨1, one_ne_zero, by simpa using hqW⟩
        have hP1M := h4s_f1ZIsAnalytic_shift_up (le_max_left m1 m2)
          (h4s_f1ZIsAnalytic_mono hOWc hCWc (hWc12.trans Set.inter_subset_left) hP1)
        have hP2M := h4s_f1ZIsAnalytic_shift_up (le_max_right m1 m2)
          (h4s_f1ZIsAnalytic_mono hOWc hCWc (hWc12.trans Set.inter_subset_right) hP2)
        have hEqWc : f1ZEqOn Wc P1 P2 := by
          intro k z ⟨c, hc, hzc⟩
          by_cases hk : M < k
          · rw [hP1M.1 k hk z ⟨c, hc, hzc⟩, hP2M.1 k hk z ⟨c, hc, hzc⟩]
          · push Not at hk
            set r' : ℕ := (M - k).toNat
            have hkr : k = M - (r' : ℤ) := by omega
            have h1c := (hP1M.2.2.2.1 r').2 z ⟨c, hc, hzc⟩ c hc
            have h2c := (hP2M.2.2.2.1 r').2 z ⟨c, hc, hzc⟩ c hc
            simp only [f1Piece, f1ToDrop] at h1c h2c
            rw [← hkr] at h1c h2c
            have hmul : c ^ k * P1 k z.1 z.2 = c ^ k * P2 k z.1 z.2 := by
              rw [← h1c, ← h2c]; exact hEq k (z.1, c • z.2) hzc
            exact mul_left_cancel₀ (zpow_ne_zero k hc) hmul
        have hloc := hQ_f4.1 M 1 μ P1 P2 Wc q h1Dt hμ hOWc (hWc12.trans (Set.inter_subset_left.trans hS1))
          hq hqWc hP1M hP2M hEqWc d
        exact h1.trans (hloc.trans h2.symm))
      (fun q hq m V c P1 P2 hOV hCV hSV hqV hP1 hP2 =>
        ((hQ_f6 V hOV hCV hSV).2.2 1 μ q h1Dt hμ (hSub_tb hq) hqV).2.2.1 m c P1 P2 hP1 hP2)
    refine ⟨kμ, fun V_src V_tgt hOs hCs hSs hOt hCt hSt hMaps => ?_,
      fun V_src V_tgt m P hOs hCs hSs hSt hMaps hP => (hkμ V_src V_tgt hOs hCs hSs hSt hMaps).2.2.2 m P hP⟩
    have hspec := hkμ V_src V_tgt hOs hCs hSs hSt hMaps
    have h6 := hQ_f6 V_src hOs hCs hSs
    refine ⟨hspec.1,
      fun d q hq => (hspec.2.2.2 0 f1ZOne (h4s_f1ZIsAnalytic_one hOs hCs) d q hq).trans
        ((h6.2.2 1 μ q h1Dt hμ (hSub_tb (hSt hq)) (hMaps hq)).2.1 d),
      hspec.2.1, hspec.2.2.1,
      fun m P hP => by
        have hQa := h6.2.1 m 1 μ V_tgt P h1Dt hμ hOt hCt (hSt.trans hSub_tb) hMaps hP
        have hEq := hspec.2.2.2 m P hP
        refine ⟨h4s_f1ZIsAnalytic_congr hQa (fun d q hq => (hEq d q hq).symm), fun q hq => ?_⟩
        simp only [f1Principal]; rw [hEq m q hq]
        exact (h6.2.2 1 μ q h1Dt hμ (hSub_tb (hSt hq)) (hMaps hq)).2.2.2.2.2.1 m P hP,
      fun m n P Q hP hQ d q hq => by
        have h6p := (h6.2.2 1 μ q h1Dt hμ (hSub_tb (hSt hq)) (hMaps hq)).2.2.2.1 m n P Q hP hQ d
        dsimp only at h6p
        rw [hspec.2.2.2 (m + n) (f1ZProd m n P Q) (h4s_f1ZProd_analytic hF1 hP hQ) d q hq]
        dsimp only [Qt]
        rw [h6p]
        exact h4s_f1ZProd_congr hOt (fun d' w hw => (hspec.2.2.2 m P hP d' w hw).symm)
          (fun d' w hw => (hspec.2.2.2 n Q hQ d' w hw).symm) d q hq,
      fun m P hP d q hq => by
        have h6a := (h6.2.2 1 μ q h1Dt hμ (hSub_tb (hSt hq)) (hMaps hq)).2.2.2.2.1 m P hP (fun τ hτ => hB_skew τ hτ μ hμ) d
        dsimp only at h6a
        rw [hspec.2.2.2 m (f1ZAdjoint m P) (h4s_f1ZAdjoint_analytic hF1 hP) d q hq]
        dsimp only [Qt]
        rw [h6a]
        exact h4s_f1ZAdjoint_congr hOt hCt (fun d' w hw => (hspec.2.2.2 m P hP d' w hw).symm) d q hq⟩
  classical
  let k : E → F1ZSym → F1ZSym := fun μ => if h : μ ∈ Ω' then Classical.choose (hk_ex μ h) else fun _ => f1ZZero
  have hk_spec : ∀ μ (hμ : μ ∈ Ω'),
      f1IsSheafLocalOpMap U_src U_tgt (k μ) (Φ 1 μ) ∧
      ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        V_tgt ⊆ U_tgt → Set.MapsTo (Φ 1 μ) V_tgt V_src →
        f1ZIsAnalytic m V_src P →
        f1ZEqOn V_tgt (k μ P)
          (f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P 1) :=
    fun μ hμ => by simp only [k, hμ, ↓reduceDIte]; exact Classical.choose_spec (hk_ex μ hμ)
  refine ⟨k, fun μ hμ => (hk_spec μ hμ).1, fun μ hμ => (hk_spec μ hμ).2,
    fun Ω1 V_src V_tgt m P hO1 hΩ1 hOs hCs hSs hOt hCt hSt hMaps hP => ?_⟩
  have hfl1 : f4IsClassicalTubeFlow D_t Ω1 V_src ∅ U_big H Φ Ψ := by
    rcases hfl with ⟨h1, _, _, _, _, _, h7, h8, _, h10, h11, h12, h13, _, h15, h16, h17, h18, h19, h20⟩
    exact ⟨h1, hO1, hOs, hCs, isOpen_empty, fun _ h => h.elim, h7, h8, Set.empty_subset _,
      h10.mono fun _ hp => ⟨hp.1, hΩ1 hp.2.1, hp.2.2⟩,
      fun t ht μ hμ => h11 t ht μ (hΩ1 hμ),
      h12.mono fun _ hp => ⟨hp.1, hΩ1 hp.2.1, hp.2.2⟩,
      h13.mono fun _ hp => ⟨hp.1, hΩ1 hp.2.1, hSs hp.2.2⟩,
      fun _ _ _ _ _ h => h.elim,
      fun t ht μ hμ z hz => h15 t ht μ (hΩ1 hμ) z (hSs hz),
      fun μ hμ => h16 μ (hΩ1 hμ),
      fun μ hμ z hz => h17 μ (hΩ1 hμ) z (hSs hz),
      fun t ht μ hμ => h18 t ht μ (hΩ1 hμ),
      fun t ht μ hμ z hz => h19 t ht μ (hΩ1 hμ) z (hSs hz),
      fun t ht μ hμ => h20 t ht μ (hΩ1 hμ)⟩
  have hB_fam1 : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω1) U_big (fun x => B x.1 x.2) :=
    h4s_family_mono_param (hfl.1.1.prod hO1) (Set.prod_mono Set.Subset.rfl hΩ1) hB_fam
  have hfam := (hF6.2.2.2.1 E D_t Ω1 V_src U_big H Φ Ψ B hfl1
    (fun t ht μ hμ q hq hΦq => hInvBig t ht μ (hΩ1 hμ) q hq (hSs hΦq))
    hB_fam1 (fun t ht μ hμ => hB_prin t ht μ (hΩ1 hμ))).1 E m Ω1 (fun _ => (1 : ℂ)) id V_tgt P
    hO1 analyticOnNhd_const analyticOnNhd_id (fun y hy => ⟨h1Dt, hy⟩) hOt hCt (hSt.trans hSub_tb) hMaps hP
  exact h4s_family_congr hfam fun μ hμ d q hq =>
    ((hk_spec μ (hΩ1 hμ)).2 V_src V_tgt m (P μ) hOs hCs hSs hSt (hMaps μ hμ) (h4s_family_pointwise hP hμ) d q hq).symm

private lemma h4s_contactToPhase_one_cont :
    Continuous (fun x : H2ContactPt => f1ContactToPhase (h2ToP9Pt x) 1) := by
  refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_)
  · fin_cases i
    · exact continuous_fst
    · exact (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
    · exact (continuous_apply 1).comp (continuous_fst.comp continuous_snd)
  · fin_cases i
    · exact continuous_const
    · exact continuous_const.mul ((continuous_apply 0).comp (continuous_snd.comp continuous_snd))
    · exact continuous_const.mul ((continuous_apply 1).comp (continuous_snd.comp continuous_snd))

private lemma h4s_family_comp_local
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Ω' : Set E} {r_mid : ℝ} {U_src U_tgt : Set F1PhasePt}
    {F1 F2 F12 : E → F1PhasePt → F1PhasePt}
    {f1 f2 : E → H2ContactPt → H2ContactPt}
    {g1 g2 : E → F1ZSym → F1ZSym}
    (hO' : IsOpen Ω')
    (hU_tgt_sec : U_tgt ⊆ f1ConicSector)
    (hF2_mid : ∀ μ ∈ Ω', Set.MapsTo (F2 μ) U_tgt (h2ConicTube 0 r_mid))
    (hF12_eq : ∀ μ ∈ Ω', ∀ q ∈ U_tgt, F1 μ (F2 μ q) = F12 μ q)
    (hF1_pi : ∀ μ ∈ Ω', ∀ z ∈ h2ConicTube 0 r_mid,
      F1 μ z ∈ f1ConicSector ∧ p9ToH2Pt (f1PhaseToContact (F1 μ z)) = f1 μ (p9ToH2Pt (f1PhaseToContact z)))
    (hF2_pi : ∀ μ ∈ Ω', ∀ q ∈ U_tgt,
      F2 μ q ∈ f1ConicSector ∧ p9ToH2Pt (f1PhaseToContact (F2 μ q)) = f2 μ (p9ToH2Pt (f1PhaseToContact q)))
    (hf1_cont : ∀ μ ∈ Ω', ∀ x ∈ Metric.ball (0 : H2ContactPt) r_mid,
      ContinuousAt (fun p : E × H2ContactPt => f1 p.1 p.2) (μ, x))
    (hf2_cont : ∀ μ ∈ Ω', ∀ q ∈ U_tgt,
      ContinuousAt (fun p : E × H2ContactPt => f2 p.1 p.2) (μ, p9ToH2Pt (f1PhaseToContact q)))
    (hg1 : ∀ (Ω_1 : Set E) (V_s V_m : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
      IsOpen Ω_1 → Ω_1 ⊆ Ω' → IsOpen V_s → f1IsConic V_s → V_s ⊆ U_src →
      IsOpen V_m → f1IsConic V_m → V_m ⊆ h2ConicTube 0 r_mid →
      (∀ μ ∈ Ω_1, Set.MapsTo (F1 μ) V_m V_s) →
      h2FamilyIsAnalytic m Ω_1 V_s P → h2FamilyIsAnalytic m Ω_1 V_m (fun μ => g1 μ (P μ)))
    (hg2 : ∀ (Ω_1 : Set E) (V_m V_t : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
      IsOpen Ω_1 → Ω_1 ⊆ Ω' → IsOpen V_m → f1IsConic V_m → V_m ⊆ h2ConicTube 0 r_mid →
      IsOpen V_t → f1IsConic V_t → V_t ⊆ U_tgt →
      (∀ μ ∈ Ω_1, Set.MapsTo (F2 μ) V_t V_m) →
      h2FamilyIsAnalytic m Ω_1 V_m P → h2FamilyIsAnalytic m Ω_1 V_t (fun μ => g2 μ (P μ)))
    {V_src V_tgt : Set F1PhasePt} {m : ℤ} {P : E → F1ZSym}
    (hOVs : IsOpen V_src) (hCVs : f1IsConic V_src) (hVs : V_src ⊆ U_src)
    (hOVt : IsOpen V_tgt) (hCVt : f1IsConic V_tgt) (hVt : V_tgt ⊆ U_tgt)
    (hMaps : ∀ μ ∈ Ω', Set.MapsTo (F12 μ) V_tgt V_src)
    (hP : h2FamilyIsAnalytic m Ω' V_src P) :
    h2FamilyIsAnalytic m Ω' V_tgt (fun μ => g2 μ (g1 μ (P μ))) := by
  refine h4s_family_of_local hO' hOVt hCVt fun μ1 hμ1 q1 hq1 => ?_
  set w1 : F1PhasePt := F2 μ1 q1
  have hw1_mid : w1 ∈ h2ConicTube 0 r_mid := hF2_mid μ1 hμ1 (hVt hq1)
  have hF1_w1 : F1 μ1 w1 ∈ V_src := by rw [hF12_eq μ1 hμ1 q1 (hVt hq1)]; exact hMaps μ1 hμ1 hq1
  have hopen_c : IsOpen {x : H2ContactPt | f1ContactToPhase (h2ToP9Pt x) 1 ∈ V_src} :=
    hOVs.preimage h4s_contactToPhase_one_cont
  have hmem_c : f1 μ1 (p9ToH2Pt (f1PhaseToContact w1)) ∈ {x : H2ContactPt | f1ContactToPhase (h2ToP9Pt x) 1 ∈ V_src} := by
    have hpm := hF1_pi μ1 hμ1 w1 hw1_mid
    change f1ContactToPhase (h2ToP9Pt (f1 μ1 (p9ToH2Pt (f1PhaseToContact w1)))) 1 ∈ V_src
    rw [← hpm.2, h4s_h2ToP9Pt_p9ToH2Pt]
    have hsc := hCVs _ hF1_w1 ((F1 μ1 w1).2 0)⁻¹ (inv_ne_zero hpm.1)
    have heq : f1ContactToPhase (f1PhaseToContact (F1 μ1 w1)) 1 =
        ((F1 μ1 w1).1, ((F1 μ1 w1).2 0)⁻¹ • (F1 μ1 w1).2) := by
      have h0 := hpm.1
      apply Prod.ext
      · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact]
      · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, inv_mul_cancel₀ h0, div_eq_inv_mul]
    rwa [heq]
  have hw1_ball : p9ToH2Pt (f1PhaseToContact w1) ∈ Metric.ball (0 : H2ContactPt) r_mid := by
    simpa [Metric.mem_ball, dist_zero_right] using hw1_mid.2
  obtain ⟨δ1, hδ1_pos, hδ1_sub⟩ := Metric.eventually_nhds_iff.mp
    ((hf1_cont μ1 hμ1 _ hw1_ball).preimage_mem_nhds (hopen_c.mem_nhds hmem_c))
  let δ2 : ℝ := min δ1 (r_mid - ‖p9ToH2Pt (f1PhaseToContact w1)‖)
  have hδ2_pos : 0 < δ2 := lt_min hδ1_pos (sub_pos.mpr (by simpa [sub_zero] using hw1_mid.2))
  let V_mid : Set F1PhasePt := h2ConicTube (p9ToH2Pt (f1PhaseToContact w1)) δ2
  have hbm := h4s_conicTube_basics (p9ToH2Pt (f1PhaseToContact w1)) δ2
  have hVm : V_mid ⊆ h2ConicTube 0 r_mid := fun z hz => ⟨hz.1, by
    show ‖p9ToH2Pt (f1PhaseToContact z) - 0‖ < r_mid
    rw [sub_zero]
    have htri : ‖p9ToH2Pt (f1PhaseToContact z)‖ ≤ ‖p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt (f1PhaseToContact w1)‖ +
        ‖p9ToH2Pt (f1PhaseToContact w1)‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt (f1PhaseToContact w1))
        (p9ToH2Pt (f1PhaseToContact w1))
    have hlt : ‖p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt (f1PhaseToContact w1)‖ < δ2 := hz.2
    have hle : δ2 ≤ r_mid - ‖p9ToH2Pt (f1PhaseToContact w1)‖ := min_le_right _ _
    linarith⟩
  have hf2_eq : f2 μ1 (p9ToH2Pt (f1PhaseToContact q1)) = p9ToH2Pt (f1PhaseToContact w1) :=
    (hF2_pi μ1 hμ1 q1 (hVt hq1)).2.symm
  obtain ⟨δ3, hδ3_pos, hδ3_sub⟩ := Metric.eventually_nhds_iff.mp
    ((hf2_cont μ1 hμ1 q1 (hVt hq1)).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by rw [hf2_eq]; exact Metric.mem_ball_self hδ2_pos)))
  let Ω_1 : Set E := Ω' ∩ Metric.ball μ1 (min δ1 δ3)
  let V_t1 : Set F1PhasePt := V_tgt ∩ h2ConicTube (p9ToH2Pt (f1PhaseToContact q1)) δ3
  have hbt1 := h4s_conicTube_basics (p9ToH2Pt (f1PhaseToContact q1)) δ3
  have hO1' : IsOpen Ω_1 := hO'.inter Metric.isOpen_ball
  have hμ1' : μ1 ∈ Ω_1 := ⟨hμ1, Metric.mem_ball_self (lt_min hδ1_pos hδ3_pos)⟩
  have hΩ1' : Ω_1 ⊆ Ω' := Set.inter_subset_left
  have hOt1 : IsOpen V_t1 := hOVt.inter hbt1.1
  have hCt1 : f1IsConic V_t1 := fun z hz lam hlam => ⟨hCVt z hz.1 lam hlam, hbt1.2.1 z hz.2 lam hlam⟩
  have hq1_sec : q1 ∈ f1ConicSector := hU_tgt_sec (hVt hq1)
  have hM1 : ∀ μ ∈ Ω_1, Set.MapsTo (F1 μ) V_mid V_src := fun μ hμ z hz => by
    have hdist : dist (μ, p9ToH2Pt (f1PhaseToContact z)) (μ1, p9ToH2Pt (f1PhaseToContact w1)) < δ1 := by
      rw [Prod.dist_eq]
      refine max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hμ.2) (min_le_left _ _)) ?_
      rw [dist_eq_norm]; exact lt_of_lt_of_le hz.2 (min_le_left _ _)
    have hmem1 : f1ContactToPhase (h2ToP9Pt (f1 μ (p9ToH2Pt (f1PhaseToContact z)))) 1 ∈ V_src := hδ1_sub hdist
    have hpm := hF1_pi μ (hΩ1' hμ) z (hVm hz)
    rw [← hpm.2, h4s_h2ToP9Pt_p9ToH2Pt] at hmem1
    have hsc := hCVs _ hmem1 ((F1 μ z).2 0) hpm.1
    have heq : ((f1ContactToPhase (f1PhaseToContact (F1 μ z)) 1).1,
        ((F1 μ z).2 0) • (f1ContactToPhase (f1PhaseToContact (F1 μ z)) 1).2) = F1 μ z := by
      have h0 := hpm.1
      apply Prod.ext
      · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact]
      · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ h0]
    rwa [heq] at hsc
  have hM2 : ∀ μ ∈ Ω_1, Set.MapsTo (F2 μ) V_t1 V_mid := fun μ hμ z hz => by
    have hpm := hF2_pi μ (hΩ1' hμ) z (hVt hz.1)
    refine ⟨hpm.1, ?_⟩
    show ‖p9ToH2Pt (f1PhaseToContact (F2 μ z)) - p9ToH2Pt (f1PhaseToContact w1)‖ < δ2
    rw [hpm.2, ← dist_eq_norm]
    exact hδ3_sub (y := (μ, p9ToH2Pt (f1PhaseToContact z))) (by
      rw [Prod.dist_eq]
      refine max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hμ.2) (min_le_right _ _)) ?_
      rw [dist_eq_norm]; exact hz.2.2)
  have hP1 := h4s_family_mono_param hO1' hΩ1' hP
  have hG1 := hg1 Ω_1 V_src V_mid m P hO1' hΩ1' hOVs hCVs hVs hbm.1 hbm.2.1 hVm hM1 hP1
  have hG2 := hg2 Ω_1 V_mid V_t1 m (fun μ => g1 μ (P μ)) hO1' hΩ1' hbm.1 hbm.2.1 hVm hOt1 hCt1
    (Set.inter_subset_left.trans hVt) hM2 hG1
  exact ⟨Ω_1, V_t1, hO1', hμ1', hΩ1', hOt1, hCt1, ⟨hq1, hq1_sec, by simp [hδ3_pos]⟩, Set.inter_subset_left, hG2⟩

/-- Part (1) of `T_h_4a_sheaf_contact_quant_v1`: sheaf-local contact quantization of holomorphic
Darboux contact families with `r_src ≤ r0`, `r_tgt ≤ r0`, sheaf-local two-sided inverses, and
analytic family preservation on all conic open sub-pairs. -/
private lemma h4s_part1_sheaf_contact_quant
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1)
    (hFac : T_h_2_contact_factor_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω_μ : Set E) (μ0 : E) (r0 : ℝ)
    (Phi PhiInv : E → H2ContactPt → H2ContactPt) (c : E → H2ContactPt → ℂ)
    (hOΩ : IsOpen Ω_μ) (hμ0 : μ0 ∈ Ω_μ) (hr0 : 0 < r0)
    (hPhi_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => Phi p.1 p.2) (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0))
    (hPhiInv_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => PhiInv p.1 p.2) (Ω_μ ×ˢ Metric.ball (Phi μ0 0) r0))
    (hc_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => c p.1 p.2) (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0))
    (hc0 : c μ0 0 ≠ 0)
    (hPhi_cont : ∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r0, ∀ v : H2ContactPt,
      h2Alpha (Phi μ x) (fderiv ℂ (Phi μ) x v) = c μ x * h2Alpha x v)
    (hInvL : ∀ᶠ p : E × H2ContactPt in 𝓝 (μ0, (0 : H2ContactPt)), PhiInv p.1 (Phi p.1 p.2) = p.2)
    (hInvR : ∀ᶠ p : E × H2ContactPt in 𝓝 (μ0, Phi μ0 0), Phi p.1 (PhiInv p.1 p.2) = p.2) :
    ∃ (Ω' : Set E) (r_src r_tgt r_rev r_inv : ℝ) (k kInv : E → F1ZSym → F1ZSym),
      IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω_μ ∧
      0 < r_rev ∧ r_rev ≤ r_src ∧ r_src ≤ r0 ∧
      0 < r_inv ∧ r_inv ≤ r_tgt ∧ r_tgt ≤ r0 ∧
      let U_src := h2ConicTube (Phi μ0 0) r_src
      let U_tgt := h2ConicTube 0 r_tgt
      let U_rev := h2ConicTube (Phi μ0 0) r_rev
      let U_inv := h2ConicTube 0 r_inv
      let Φ_sym : E → F1PhasePt → F1PhasePt := fun μ =>
        f1ContactSymplect (fun y => h2ToP9Pt (Phi μ (p9ToH2Pt y))) (fun y => c μ (p9ToH2Pt y))
      let ΦInv_sym : E → F1PhasePt → F1PhasePt := fun μ =>
        f1ContactSymplect (fun y => h2ToP9Pt (PhiInv μ (p9ToH2Pt y))) (fun y => (c μ (PhiInv μ (p9ToH2Pt y)))⁻¹)
      (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) U_tgt U_src) ∧
      (∀ μ ∈ Ω', Set.MapsTo (ΦInv_sym μ) U_rev U_tgt) ∧
      (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) U_inv U_rev) ∧
      (∀ μ ∈ Ω', f1IsSheafLocalOpMap U_src U_tgt (k μ) (Φ_sym μ)) ∧
      (∀ μ ∈ Ω', f1IsSheafLocalOpMap U_tgt U_rev (kInv μ) (ΦInv_sym μ)) ∧
      (∀ μ ∈ Ω', ∀ V_src V_tgt V_rev : Set F1PhasePt,
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev → V_rev ⊆ V_src →
        Set.MapsTo (Φ_sym μ) V_tgt V_src → Set.MapsTo (ΦInv_sym μ) V_rev V_tgt →
        ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (kInv μ (k μ P)) P) ∧
      (∀ μ ∈ Ω', ∀ V_tgt V_rev V_inv : Set F1PhasePt,
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
        IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv → V_inv ⊆ V_tgt →
        Set.MapsTo (ΦInv_sym μ) V_rev V_tgt → Set.MapsTo (Φ_sym μ) V_inv V_rev →
        ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (k μ (kInv μ P)) P) ∧
      (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) V_tgt V_src) →
        h2FamilyIsAnalytic m Ω' V_src P →
        h2FamilyIsAnalytic m Ω' V_tgt (fun μ => k μ (P μ))) ∧
      (∀ (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
        (∀ μ ∈ Ω', Set.MapsTo (ΦInv_sym μ) V_rev V_tgt) →
        h2FamilyIsAnalytic m Ω' V_tgt P →
        h2FamilyIsAnalytic m Ω' V_rev (fun μ => kInv μ (P μ))) := by
  let a : E → H2ContactPt := fun μ => Phi μ 0
  let aInv : E → H2ContactPt := fun μ =>
    (-(a μ).1 - ((a μ).2.2 0 * (a μ).2.1 0 + (a μ).2.2 1 * (a μ).2.1 1), fun i => -(a μ).2.1 i, fun i => -(a μ).2.2 i)
  obtain ⟨ha_ana, haInv_ana, Ω_3, r_init_raw, φ_tot, ψ_tot, c_tot, hOΩ3, hμ03, hΩ30, hr_init_raw,
    hφ_ana_raw, hψ_ana_raw, hc_ana_raw, hc_ne_raw, hφ_fix0, hψ_fix0, hφ0_raw, hψ0_raw, hinv_raw,
    hcont_raw, hend⟩ :=
    h4s_part3a_build_path hFac hOΩ hμ0 hr0 hPhi_ana hPhiInv_ana hc_ana hc0 hPhi_cont hInvL hInvR
  let K_inv : ℝ := 1 + 2 * ‖aInv μ0‖
  let K_fwd : ℝ := 1 + 2 * ‖a μ0‖
  have hKinv_ge1 : 1 ≤ K_inv := by dsimp only [K_inv]; linarith [norm_nonneg (aInv μ0)]
  have hKfwd_ge1 : 1 ≤ K_fwd := by dsimp only [K_fwd]; linarith [norm_nonneg (a μ0)]
  -- Shrink r_init so K_fwd * r_init ≤ r0 / 2 and r_init ≤ r0!
  let r_init : ℝ := min r_init_raw (r0 / (2 * K_fwd))
  have hr_init : 0 < r_init := lt_min hr_init_raw (div_pos hr0 (by linarith))
  have hr_init_le_raw : r_init ≤ r_init_raw := min_le_left _ _
  have hr_init_K : K_fwd * r_init ≤ r0 / 2 := by
    have hle : r_init ≤ r0 / (2 * K_fwd) := min_le_right _ _
    have hm := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ K_fwd)
    have hne : K_fwd ≠ 0 := by linarith
    have heq : K_fwd * (r0 / (2 * K_fwd)) = r0 / 2 := by field_simp [hne]
    linarith
  have hr_init_le_r0 : r_init ≤ r0 := by nlinarith
  have hball_raw : Metric.ball (0 : H2ContactPt) r_init ⊆ Metric.ball (0 : H2ContactPt) r_init_raw :=
    Metric.ball_subset_ball hr_init_le_raw
  have hdom_init : Metric.ball (1 / 2 : ℂ) (7 / 8) ×ˢ Ω_3 ×ˢ Metric.ball (0 : H2ContactPt) r_init ⊆
      Metric.ball (1 / 2 : ℂ) (7 / 8) ×ˢ Ω_3 ×ˢ Metric.ball (0 : H2ContactPt) r_init_raw :=
    fun _ hp => ⟨hp.1, hp.2.1, hball_raw hp.2.2⟩
  have hφ_ana := hφ_ana_raw.mono hdom_init
  have hψ_ana := hψ_ana_raw.mono hdom_init
  have hc_ana' := hc_ana_raw.mono hdom_init
  have hc_ne := fun t ht μ hμ x hx => hc_ne_raw t ht μ hμ x (hball_raw hx)
  have hφ0 := fun μ hμ x hx => hφ0_raw μ hμ x (hball_raw hx)
  have hψ0 := fun μ hμ x hx => hψ0_raw μ hμ x (hball_raw hx)
  have hinv : ∀ t ∈ Metric.ball (1 / 2 : ℂ) (7 / 8), ∀ μ ∈ Ω_3, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_init,
      (φ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) r_init → ψ_tot t μ (φ_tot t μ x) = x) ∧
      (ψ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) r_init → φ_tot t μ (ψ_tot t μ x) = x) := fun t ht μ hμ x hx =>
    ⟨fun h => (hinv_raw t ht μ hμ x (hball_raw hx)).1 (hball_raw h),
     fun h => (hinv_raw t ht μ hμ x (hball_raw hx)).2 (hball_raw h)⟩
  have hcont := fun t ht μ hμ x hx => hcont_raw t ht μ hμ x (hball_raw hx)
  let c_shrink : ℝ := 1 / (4 * K_inv * K_fwd)
  have hc_pos : 0 < c_shrink := by dsimp only [c_shrink]; positivity
  have hc_le1 : c_shrink ≤ 1 := by
    dsimp only [c_shrink]; rw [div_le_one (by positivity)]; nlinarith
  let D_t : Set ℂ := Metric.ball (1 / 2 : ℂ) (3 / 4)
  have hKsub : Metric.closedBall (1 / 2 : ℂ) (3 / 4) ⊆ Metric.ball (1 / 2 : ℂ) (7 / 8) := fun t ht => by
    simp only [Metric.mem_closedBall, Metric.mem_ball] at ht ⊢; linarith
  have hDt_sub : D_t ⊆ Metric.ball (1 / 2 : ℂ) (7 / 8) := Metric.ball_subset_closedBall.trans hKsub
  have h0Dt : (0 : ℂ) ∈ D_t := by simp only [D_t, Metric.mem_ball, dist_eq_norm, zero_sub, norm_neg]; norm_num
  have h1Dt : (1 : ℂ) ∈ D_t := by
    simp only [D_t, Metric.mem_ball, dist_eq_norm]; rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by ring]; norm_num
  have hDt_sym : ∀ s ∈ D_t, 1 - s ∈ D_t := fun s hs => by
    simp only [D_t, Metric.mem_ball, dist_eq_norm] at hs ⊢
    rw [show 1 - s - (1 / 2 : ℂ) = -(s - (1 / 2 : ℂ)) by ring, norm_neg]; exact hs
  have hDt_star : f4IsStarTimeDom D_t := ⟨Metric.isOpen_ball, h0Dt, fun t ht σ hσ => by
    have hcv := (convex_ball (1 / 2 : ℂ) (3 / 4)) h0Dt ht (sub_nonneg.mpr hσ.2) hσ.1 (by ring)
    simpa only [smul_zero, zero_add, Complex.real_smul] using hcv⟩
  have hstep : ∀ (Ω_in : Set E) (r_out : ℝ), IsOpen Ω_in → μ0 ∈ Ω_in → Ω_in ⊆ Ω_3 → 0 < r_out → r_out ≤ r_init →
      ∃ (Ω_n : Set E) (r_n : ℝ), IsOpen Ω_n ∧ μ0 ∈ Ω_n ∧ Ω_n ⊆ Ω_in ∧ 0 < r_n ∧ r_n ≤ r_out ∧
        ∀ t ∈ D_t, ∀ μ ∈ Ω_n, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_n,
          φ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) r_out ∧ ψ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) r_out := fun Ω_in r_out hO hμ hsub hr hrle => by
    have hdom : Metric.ball (1 / 2 : ℂ) (7 / 8) ×ˢ Ω_in ×ˢ Metric.ball (0 : H2ContactPt) r_out ⊆
        Metric.ball (1 / 2 : ℂ) (7 / 8) ×ˢ Ω_3 ×ˢ Metric.ball (0 : H2ContactPt) r_init :=
      fun _ hp => ⟨hp.1, hsub hp.2.1, Metric.ball_subset_ball hrle hp.2.2⟩
    obtain ⟨Ω_n, r_n, hOn, hμn, hΩsub, hrnp, hrnle, _, hmaps⟩ := h4s_tube_shrink Metric.isOpen_ball hO hμ (by norm_num) hKsub hr hr
      (hφ_ana.continuousOn.mono hdom) (hψ_ana.continuousOn.mono hdom)
      (fun t ht μ hμ' => hφ_fix0 t ht μ (hsub hμ')) (fun t ht μ hμ' => hψ_fix0 t ht μ (hsub hμ'))
    exact ⟨Ω_n, r_n, hOn, hμn, hΩsub, hrnp, hrnle, fun t ht μ hμ' x hx => hmaps t (Metric.ball_subset_closedBall ht) μ hμ' x hx⟩
  obtain ⟨Ω1, r1, hO1, hμ1, h10, hr1p, hr10, hm1⟩ := hstep Ω_3 r_init hOΩ3 hμ03 Set.Subset.rfl hr_init le_rfl
  obtain ⟨Ω2, r2, hO2, hμ2, h21, hr2p, hr21, hm2⟩ := hstep Ω1 r1 hO1 hμ1 h10 hr1p hr10
  obtain ⟨Ω3, r3, hO3, hμ3, h32, hr3p, hr32, hm3⟩ := hstep Ω2 r2 hO2 hμ2 (h21.trans h10) hr2p (hr21.trans hr10)
  obtain ⟨Ω4, r4, hO4, hμ4, h43, hr4p, hr43, hm4⟩ := hstep Ω3 r3 hO3 hμ3 (h32.trans (h21.trans h10)) hr3p (hr32.trans (hr21.trans hr10))
  obtain ⟨Ω5, r5, hO5, hμ5, h54, hr5p, hr54, hm5⟩ := hstep Ω4 r4 hO4 hμ4 (h43.trans (h32.trans (h21.trans h10))) hr4p (hr43.trans (hr32.trans (hr21.trans hr10)))
  obtain ⟨Ω6, r6, hO6, hμ6, h65, hr6p, hr65, hm6⟩ := hstep Ω5 r5 hO5 hμ5 (h54.trans (h43.trans (h32.trans (h21.trans h10)))) hr5p (hr54.trans (hr43.trans (hr32.trans (hr21.trans hr10))))
  let r6_in : ℝ := c_shrink * r6
  have hr6in_pos : 0 < r6_in := mul_pos hc_pos hr6p
  have hr6in_le6 : r6_in ≤ r6 := by nlinarith
  have hr60 : r6 ≤ r_init := (((((hr65.trans hr54).trans hr43).trans hr32).trans hr21).trans hr10)
  obtain ⟨Ω_q, r7, hOq, hμq, h76, hr7p, hr7_in, hm7⟩ := hstep Ω6 r6_in hO6 hμ6 (h65.trans (h54.trans (h43.trans (h32.trans (h21.trans h10))))) hr6in_pos (hr6in_le6.trans hr60)
  have hΩq6 : Ω_q ⊆ Ω6 := h76; have hΩq5 : Ω_q ⊆ Ω5 := hΩq6.trans h65; have hΩq4 : Ω_q ⊆ Ω4 := hΩq5.trans h54
  have hΩq3 : Ω_q ⊆ Ω3 := hΩq4.trans h43; have hΩq2 : Ω_q ⊆ Ω2 := hΩq3.trans h32; have hΩq1 : Ω_q ⊆ Ω1 := hΩq2.trans h21; have hΩq0 : Ω_q ⊆ Ω_3 := hΩq1.trans h10
  have hr42 : r4 ≤ r2 := hr43.trans hr32; have hr64 : r6 ≤ r4 := hr65.trans hr54; have hr62 : r6 ≤ r2 := hr64.trans hr42
  have hr51 : r5 ≤ r1 := (hr54.trans hr42).trans hr21; have hr31 : r3 ≤ r1 := hr32.trans hr21
  have hr20 : r2 ≤ r_init := hr21.trans hr10; have hr40 : r4 ≤ r_init := hr42.trans hr20
  have hr30 : r3 ≤ r_init := hr31.trans hr10; have hr76 : r7 ≤ r6 := hr7_in.trans hr6in_le6
  -- Now tighten Ω' and define r_src ≤ r0, r_rev ≤ r_src using h4s_contactTrans_small_bound
  let r_rev : ℝ := r6 / (2 * K_inv)
  have hr_rev_pos : 0 < r_rev := div_pos hr6p (by linarith)
  let δ_a : ℝ := min (r0 / (2 * (1 + 2 * r3))) (r_rev / (2 * (1 + 2 * r6_in)))
  have hδa_pos : 0 < δ_a := lt_min (div_pos hr0 (by linarith)) (div_pos hr_rev_pos (by linarith))
  let δ_inv : ℝ := r6 / (2 * (1 + 2 * ‖a μ0‖ + 2 * r_rev))
  have hδinv_pos : 0 < δ_inv := div_pos hr6p (by linarith [norm_nonneg (a μ0)])
  obtain ⟨η1, hη1_pos, hη1⟩ := Metric.continuousAt_iff.mp (ha_ana μ0 hμ0).continuousAt δ_a hδa_pos
  obtain ⟨η2, hη2_pos, hη2⟩ := Metric.continuousAt_iff.mp (haInv_ana μ0 hμ0).continuousAt δ_inv hδinv_pos
  let η : ℝ := min η1 η2
  have hη_pos : 0 < η := lt_min hη1_pos hη2_pos
  let Ω' : Set E := Metric.ball μ0 η ∩ Ω_q
  have hO' : IsOpen Ω' := Metric.isOpen_ball.inter hOq
  have hμ' : μ0 ∈ Ω' := ⟨Metric.mem_ball_self hη_pos, hμq⟩
  have hΩ'q : Ω' ⊆ Ω_q := Set.inter_subset_right
  have hΩ'3 : Ω' ⊆ Ω_3 := hΩ'q.trans hΩq0
  have hΩ'0 : Ω' ⊆ Ω_μ := hΩ'3.trans hΩ30
  let r_src : ℝ := r0
  have hr_src_pos : 0 < r_src := hr0
  have hr_rev_le_src : r_rev ≤ r_src := by
    have h1 : r_rev ≤ r6 := by rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * K_inv)]; nlinarith
    linarith [hr60, hr_init_le_r0]
  have hTinv0 : h2ContactTrans (aInv μ0) (a μ0) = 0 := by
    have h := ((hFac.1 (a μ0)).2.1 0).1; rw [(hFac.1 (a μ0)).1] at h; exact h
  have hTrans_r3 : ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r3, h2ContactTransPhase (a μ) q ∈ h2ConicTube (a μ0) r_src := fun μ hμ q hq => by
    have ha_bd : ‖a μ - a μ0‖ < δ_a := by
      rw [← dist_eq_norm]; exact hη1 (lt_of_lt_of_le (Metric.mem_ball.mp hμ.1) (min_le_left _ _))
    have hpm := h4s_contactTransPhase_pi (a μ) hq.1
    refine ⟨hpm.1, ?_⟩
    show ‖p9ToH2Pt (f1PhaseToContact (h2ContactTransPhase (a μ) q)) - a μ0‖ < r_src
    rw [hpm.2]
    have hbd := h4s_contactTrans_small_bound hr3p hδa_pos.le ha_bd (by simpa only [sub_zero] using hq.2)
    have h1 : K_fwd * r3 ≤ r0 / 2 := (mul_le_mul_of_nonneg_left hr30 (by linarith)).trans hr_init_K
    have h2 : (1 + 2 * r3) * δ_a ≤ r0 / 2 := by
      have hle : δ_a ≤ r0 / (2 * (1 + 2 * r3)) := min_le_left _ _
      have hm := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ 1 + 2 * r3)
      have hne : 1 + 2 * r3 ≠ 0 := by linarith
      have heq : (1 + 2 * r3) * (r0 / (2 * (1 + 2 * r3))) = r0 / 2 := by field_simp [hne]
      linarith
    dsimp only [K_fwd] at h1; linarith
  have hTrans_r6in : ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r6_in, h2ContactTransPhase (a μ) q ∈ h2ConicTube (a μ0) r_rev := fun μ hμ q hq => by
    have ha_bd : ‖a μ - a μ0‖ < δ_a := by
      rw [← dist_eq_norm]; exact hη1 (lt_of_lt_of_le (Metric.mem_ball.mp hμ.1) (min_le_left _ _))
    have hpm := h4s_contactTransPhase_pi (a μ) hq.1
    refine ⟨hpm.1, ?_⟩
    show ‖p9ToH2Pt (f1PhaseToContact (h2ContactTransPhase (a μ) q)) - a μ0‖ < r_rev
    rw [hpm.2]
    have hbd := h4s_contactTrans_small_bound hr6in_pos hδa_pos.le ha_bd (by simpa only [sub_zero] using hq.2)
    have h1 : (1 + 2 * ‖a μ0‖) * r6_in = r_rev / 2 := by
      dsimp only [r6_in, c_shrink, r_rev, K_inv, K_fwd]
      have hne1 : 1 + 2 * ‖aInv μ0‖ ≠ 0 := by linarith [norm_nonneg (aInv μ0)]
      have hne2 : 1 + 2 * ‖a μ0‖ ≠ 0 := by linarith [norm_nonneg (a μ0)]
      field_simp [hne1, hne2]; ring
    have h2 : (1 + 2 * r6_in) * δ_a ≤ r_rev / 2 := by
      have hle : δ_a ≤ r_rev / (2 * (1 + 2 * r6_in)) := min_le_right _ _
      have hm := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ 1 + 2 * r6_in)
      have hne : 1 + 2 * r6_in ≠ 0 := by linarith
      have heq : (1 + 2 * r6_in) * (r_rev / (2 * (1 + 2 * r6_in))) = r_rev / 2 := by field_simp [hne]
      linarith
    linarith
  have hTrans_inv : ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube (a μ0) r_rev, h2ContactTransPhase (aInv μ) q ∈ h2ConicTube 0 r6 := fun μ hμ q hq => by
    have hc_bd : ‖aInv μ - aInv μ0‖ < δ_inv := by
      rw [← dist_eq_norm]; exact hη2 (lt_of_lt_of_le (Metric.mem_ball.mp hμ.1) (min_le_right _ _))
    have hpm := h4s_contactTransPhase_pi (aInv μ) hq.1
    refine ⟨hpm.1, ?_⟩
    show ‖p9ToH2Pt (f1PhaseToContact (h2ContactTransPhase (aInv μ) q)) - 0‖ < r6
    rw [hpm.2, sub_zero]
    have hbd := h4s_contactTrans_inv_small_bound hr_rev_pos hδinv_pos.le hTinv0 hc_bd hq.2
    have h1 : (1 + 2 * ‖aInv μ0‖) * r_rev = r6 / 2 := by
      dsimp only [r_rev, K_inv]; have hne : 1 + 2 * ‖aInv μ0‖ ≠ 0 := by linarith [norm_nonneg (aInv μ0)]
      field_simp [hne]
    have h2 : (1 + 2 * ‖a μ0‖ + 2 * r_rev) * δ_inv = r6 / 2 := by
      dsimp only [δ_inv]; have hne : 1 + 2 * ‖a μ0‖ + 2 * r_rev ≠ 0 := by linarith [norm_nonneg (a μ0)]
      field_simp [hne]
    linarith
  -- Construct classical tube flows on Ω'
  let Φ : ℂ → E → F1PhasePt → F1PhasePt := fun t μ q => f1ContactSymplect (fun y => h2ToP9Pt (φ_tot t μ (p9ToH2Pt y))) (fun y => c_tot t μ (p9ToH2Pt y)) q
  let Ψ : ℂ → E → F1PhasePt → F1PhasePt := fun t μ z => f1ContactSymplect (fun y => h2ToP9Pt (ψ_tot t μ (p9ToH2Pt y))) (fun y => (c_tot t μ (ψ_tot t μ (p9ToH2Pt y)))⁻¹) z
  let H : ℂ → E → F1PhasePt → ℂ := fun t μ q => ∑ i : Fin 3, (Φ t μ q).2 i * deriv (fun τ => (Φ τ μ q).1 i) t
  let B : ℂ → E → F1ZSym := fun t μ => f1OfDrop 1 (f1SkewLift (H t μ))
  have hflow_gen : ∀ (ra rb rc : ℝ), rb ≤ rc → rc ≤ r_init → ra ≤ r_init →
      (∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ x ∈ Metric.ball (0 : H2ContactPt) rb, φ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) ra) →
      (∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ z ∈ Metric.ball (0 : H2ContactPt) ra, ψ_tot t μ z ∈ Metric.ball (0 : H2ContactPt) rc) →
      f4IsClassicalTubeFlow D_t Ω' (h2ConicTube 0 ra) (h2ConicTube 0 rb) (h2ConicTube 0 rc) H Φ Ψ ∧
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω') (h2ConicTube 0 rc) (fun x => B x.1 x.2) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 rc, f1Principal 1 (B t μ) q = H t μ q) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω', f1ZEqOn (h2ConicTube 0 rc) (f1ZAdjoint 1 (B t μ)) (f1ZSmul (-1) (B t μ))) := fun ra rb rc hbc hc0' ha0 hφm hψm =>
    h4s_contactPath_isClassicalTubeFlow hF6 hDt_star hO' hbc
      (hφ_ana.mono fun _ hp => ⟨hDt_sub hp.1, hΩ'3 hp.2.1, Metric.ball_subset_ball hc0' hp.2.2⟩)
      (hψ_ana.mono fun _ hp => ⟨hDt_sub hp.1, hΩ'3 hp.2.1, Metric.ball_subset_ball ha0 hp.2.2⟩)
      (hc_ana'.mono fun _ hp => ⟨hDt_sub hp.1, hΩ'3 hp.2.1, Metric.ball_subset_ball hc0' hp.2.2⟩)
      (fun t ht μ hμ x hx => hc_ne t (hDt_sub ht) μ (hΩ'3 hμ) x (Metric.ball_subset_ball hc0' hx))
      (fun μ hμ x hx => hφ0 μ (hΩ'3 hμ) x (Metric.ball_subset_ball hc0' hx))
      (fun μ hμ x hx => hψ0 μ (hΩ'3 hμ) x (Metric.ball_subset_ball ha0 hx))
      (fun t ht μ hμ x hx => ⟨hφm t ht μ hμ x hx, (hinv t (hDt_sub ht) μ (hΩ'3 hμ) x (Metric.ball_subset_ball (hbc.trans hc0') hx)).1
        (Metric.ball_subset_ball ha0 (hφm t ht μ hμ x hx))⟩)
      (fun t ht μ hμ z hz => ⟨hψm t ht μ hμ z hz, (hinv t (hDt_sub ht) μ (hΩ'3 hμ) z (Metric.ball_subset_ball ha0 hz)).2
        (Metric.ball_subset_ball hc0' (hψm t ht μ hμ z hz))⟩)
      (fun t ht μ hμ x hx v => hcont t (hDt_sub ht) μ (hΩ'3 hμ) x (Metric.ball_subset_ball hc0' hx) v)
  have hfl_main := hflow_gen r3 r4 r2 hr42 hr20 hr30
    (fun t ht μ hμ x hx => (hm4 t ht μ (hΩq4 (hΩ'q hμ)) x hx).1)
    (fun t ht μ hμ z hz => (hm3 t ht μ (hΩq3 (hΩ'q hμ)) z hz).2)
  have hfl_outer := hflow_gen r1 r2 r_init hr20 le_rfl hr10
    (fun t ht μ hμ x hx => (hm2 t ht μ (hΩq2 (hΩ'q hμ)) x hx).1)
    (fun t ht μ hμ z hz => (hm1 t ht μ (hΩq1 (hΩ'q hμ)) z hz).2)
  have hΦ_step : ∀ {ra rb : ℝ} (_ : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ x ∈ Metric.ball (0 : H2ContactPt) rb, φ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) ra)
      (_ : rb ≤ r_init), ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 rb, Φ t μ q ∈ h2ConicTube 0 ra := fun {ra rb} h hb t ht μ hμ q hq => by
    have hpm := h4s_contactSymplect_pi (φ_tot t μ) (c_tot t μ) hq.1
      (hc_ne t (hDt_sub ht) μ (hΩ'3 hμ) _ (Metric.ball_subset_ball hb (by simpa [Metric.mem_ball, dist_zero_right] using hq.2)))
    refine ⟨hpm.1, ?_⟩; show ‖p9ToH2Pt (f1PhaseToContact (Φ t μ q)) - 0‖ < ra
    rw [hpm.2.1]; simpa [Metric.mem_ball, dist_zero_right] using h t ht μ hμ _ (by simpa [Metric.mem_ball, dist_zero_right] using hq.2)
  have hΨ_step : ∀ {ra rb : ℝ} (_ : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ x ∈ Metric.ball (0 : H2ContactPt) rb, ψ_tot t μ x ∈ Metric.ball (0 : H2ContactPt) ra)
      (_ : ra ≤ r_init), ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ z ∈ h2ConicTube 0 rb, Ψ t μ z ∈ h2ConicTube 0 ra := fun {ra rb} h ha t ht μ hμ z hz => by
    have hψz := h t ht μ hμ _ (by simpa [Metric.mem_ball, dist_zero_right] using hz.2)
    have hpm := h4s_contactSymplect_pi (ψ_tot t μ) (fun x => (c_tot t μ (ψ_tot t μ x))⁻¹) hz.1
      (inv_ne_zero (hc_ne t (hDt_sub ht) μ (hΩ'3 hμ) _ (Metric.ball_subset_ball ha hψz)))
    refine ⟨hpm.1, ?_⟩; show ‖p9ToH2Pt (f1PhaseToContact (Ψ t μ z)) - 0‖ < ra; rw [hpm.2.1]; simpa [Metric.mem_ball, dist_zero_right] using hψz
  have hfl_rev := h4s_revFlow_isClassicalTubeFlow h1Dt hDt_sym hr62 hr42 hr51 hr31 hfl_main.1 hfl_outer.1
    (hΦ_step (fun t ht μ hμ x hx => (hm2 t ht μ (hΩq2 (hΩ'q hμ)) x hx).1) hr20)
    (hΦ_step (fun t ht μ hμ x hx => (hm4 t ht μ (hΩq4 (hΩ'q hμ)) x hx).1) hr40)
    (hΦ_step (fun t ht μ hμ x hx => (hm6 t ht μ (hΩq6 (hΩ'q hμ)) x hx).1) hr60)
    (hΨ_step (fun t ht μ hμ x hx => (hm5 t ht μ (hΩq5 (hΩ'q hμ)) x hx).2) hr40)
    (hΨ_step (fun t ht μ hμ x hx => (hm3 t ht μ (hΩq3 (hΩ'q hμ)) x hx).2) hr20)
  obtain ⟨hB_rev_fam, hB_rev_prin, hB_rev_skew⟩ := h4s_revB_data hDt_star.1 hO' hDt_sym hfl_main.2.1 hfl_main.2.2.1 hfl_main.2.2.2
  have hInvBig_fwd : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r2, Φ t μ q ∈ h2ConicTube 0 r3 → Ψ t μ (Φ t μ q) = q :=
    fun t ht μ hμ q hq _ => (hfl_outer.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht μ hμ q hq).2
  have hInvBig_rev : ∀ s ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r2,
      f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s q ∈ h2ConicTube 0 r4 →
      f4RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s (f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s q) = q := by
    intro s hs μ hμ q hq _
    simp only [f4RevPsi, f4RevPhi]
    have hq1 := (hfl_outer.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (1 - s) (hDt_sym s hs) μ hμ q hq)
    rw [(hfl_outer.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 h1Dt μ hμ _ hq1.1).2, hq1.2]
  obtain ⟨k_q, hk_q_sheaf, hk_q_eq, hk_q_fam⟩ :=
    h4s_flow_to_sheaf_op hF1 hF4 hF6 h1Dt hfl_main.1 hInvBig_fwd hfl_main.2.1 hfl_main.2.2.1 hfl_main.2.2.2
  obtain ⟨kInv_q, hkInv_q_sheaf, hkInv_q_eq, hkInv_q_fam⟩ :=
    h4s_flow_to_sheaf_op hF1 hF4 hF6 h1Dt hfl_rev hInvBig_rev hB_rev_fam hB_rev_prin hB_rev_skew
  -- Note f4RevPhi 1 1 q = Ψ 1 q on h2ConicTube 0 r6
  have hRev1_eq : ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r6,
      f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 1 q = Ψ 1 μ q := fun μ hμ q hq => by
    simp only [f4RevPhi, sub_self]
    rw [hfl_main.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ hμ q ⟨hq.1, hq.2.trans_le hr62⟩]
  have hkInv_q_sheaf' : ∀ μ ∈ Ω', f1IsSheafLocalOpMap (h2ConicTube 0 r4) (h2ConicTube 0 r6) (kInv_q μ) (Ψ 1 μ) := by
    intro μ hμ V_src V_tgt hOs hCs hSs hOt hCt hSt hMaps
    have hMaps' : Set.MapsTo (f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 1) V_tgt V_src :=
      fun q hq => by rw [hRev1_eq μ hμ q (hSt hq)]; exact hMaps hq
    have hm := hkInv_q_sheaf μ hμ V_src V_tgt hOs hCs hSs hOt hCt hSt hMaps'
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1,
      fun m P hP => ⟨(hm.2.2.2.2.1 m P hP).1, fun q hq =>
        ((hm.2.2.2.2.1 m P hP).2 q hq).trans (by dsimp only; rw [hRev1_eq μ hμ q (hSt hq)])⟩,
      hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩
  -- Global two-sided inverses for (k_q, kInv_q) via T_f_4 Clause (6e)
  rcases hfl_main.1 with ⟨_, _, _, _, _, _, _, _, _, _, _,
    hΦ_ana_m, hΨ_ana_m, hΦ_tgt_m, hΨ_src_m, _, _, hΦ_sc_m, hΨ_sc_m, _⟩
  have hQ_f4_main := hF4.2.2.2.2.2.1 E D_t Ω' (h2ConicTube 0 r3) (h2ConicTube 0 r4) (h2ConicTube 0 r2) H Φ Ψ B
    hfl_main.1 hfl_main.2.1 hfl_main.2.2.1
  have hb3 := h4s_conicTube_basics 0 r3; have hb4 := h4s_conicTube_basics 0 r4
  have hb6 := h4s_conicTube_basics 0 r6; have hb7 := h4s_conicTube_basics 0 r7
  have hΨ_64 : ∀ μ ∈ Ω', Set.MapsTo (Ψ 1 μ) (h2ConicTube 0 r6) (h2ConicTube 0 r4) :=
    fun μ hμ => hΨ_step (fun t ht μ' hμ' x hx => Metric.ball_subset_ball hr54 (hm6 t ht μ' (hΩq6 (hΩ'q hμ')) x hx).2) hr40 1 h1Dt μ hμ
  have hΦ_76 : ∀ μ ∈ Ω', Set.MapsTo (Φ 1 μ) (h2ConicTube 0 r7) (h2ConicTube 0 r6) :=
    fun μ hμ => hΦ_step (fun t ht μ' hμ' x hx => Metric.ball_subset_ball hr6in_le6 (hm7 t ht μ' (hΩ'q hμ') x hx).1) (hr76.trans hr60) 1 h1Dt μ hμ
  have hΦ_76in : ∀ μ ∈ Ω', Set.MapsTo (Φ 1 μ) (h2ConicTube 0 r7) (h2ConicTube 0 r6_in) :=
    fun μ hμ => hΦ_step (fun t ht μ' hμ' x hx => (hm7 t ht μ' (hΩ'q hμ') x hx).1) (hr76.trans hr60) 1 h1Dt μ hμ
  have hGlob_L_q : ∀ μ ∈ Ω', ∀ m P, f1ZIsAnalytic m (h2ConicTube 0 r3) P →
      f1ZEqOn (h2ConicTube 0 r6) (kInv_q μ (k_q μ P)) P := fun μ hμ m P hP d q hq => by
    have hkP_eq := hk_q_eq μ hμ (h2ConicTube 0 r3) (h2ConicTube 0 r4) m P hb3.1 hb3.2.1 Set.Subset.rfl Set.Subset.rfl
      (fun w hw => (hΦ_tgt_m 1 h1Dt μ hμ w hw).1) hP
    have hkP_ana := ((hk_q_sheaf μ hμ (h2ConicTube 0 r3) (h2ConicTube 0 r4) hb3.1 hb3.2.1 Set.Subset.rfl hb4.1 hb4.2.1 Set.Subset.rfl
      (fun w hw => (hΦ_tgt_m 1 h1Dt μ hμ w hw).1)).2.2.2.2.1 m P hP).1
    have hQt_ana := h4s_f1ZIsAnalytic_congr hkP_ana hkP_eq
    have h1 := (hkInv_q_sheaf' μ hμ (h2ConicTube 0 r4) (h2ConicTube 0 r6) hb4.1 hb4.2.1 Set.Subset.rfl hb6.1 hb6.2.1 Set.Subset.rfl
      (hΨ_64 μ hμ)).1 _ _ hkP_eq d q hq
    have h2 := hkInv_q_eq μ hμ (h2ConicTube 0 r4) (h2ConicTube 0 r6) m _ hb4.1 hb4.2.1 Set.Subset.rfl Set.Subset.rfl
      (fun w hw => by dsimp only; rw [hRev1_eq μ hμ w hw]; exact hΨ_64 μ hμ hw) hQt_ana d q hq
    have h3 := hQ_f4_main.2.2.2.2.2.2.2.2.1 m 1 μ (h2ConicTube 0 r6) P h1Dt hμ hb6.1 hb6.2.1
      (fun w hw => ⟨hw.1, hw.2.trans_le (hr64.trans hr43)⟩) (hΨ_64 μ hμ) hP d q hq
    exact h1.trans (h2.trans h3)
  have hGlob_R_q : ∀ μ ∈ Ω', ∀ m P, f1ZIsAnalytic m (h2ConicTube 0 r4) P →
      f1ZEqOn (h2ConicTube 0 r7) (k_q μ (kInv_q μ P)) P := fun μ hμ m P hP d q hq => by
    have hkInvP_eq := hkInv_q_eq μ hμ (h2ConicTube 0 r4) (h2ConicTube 0 r6) m P hb4.1 hb4.2.1 Set.Subset.rfl Set.Subset.rfl
      (fun w hw => by dsimp only; rw [hRev1_eq μ hμ w hw]; exact hΨ_64 μ hμ hw) hP
    have hkInvP_ana := ((hkInv_q_sheaf' μ hμ (h2ConicTube 0 r4) (h2ConicTube 0 r6) hb4.1 hb4.2.1 Set.Subset.rfl hb6.1 hb6.2.1 Set.Subset.rfl
      (hΨ_64 μ hμ)).2.2.2.2.1 m P hP).1
    have hQrev_ana := h4s_f1ZIsAnalytic_congr hkInvP_ana hkInvP_eq
    have h6_sub_3 : h2ConicTube 0 r6 ⊆ h2ConicTube 0 r3 := fun w hw => ⟨hw.1, hw.2.trans_le (hr64.trans hr43)⟩
    have h7_sub_4 : h2ConicTube 0 r7 ⊆ h2ConicTube 0 r4 := fun w hw => ⟨hw.1, hw.2.trans_le (hr76.trans hr64)⟩
    have h1 := (hk_q_sheaf μ hμ (h2ConicTube 0 r6) (h2ConicTube 0 r7) hb6.1 hb6.2.1 h6_sub_3 hb7.1 hb7.2.1 h7_sub_4
      (hΦ_76 μ hμ)).1 _ _ hkInvP_eq d q hq
    have h2 := hk_q_eq μ hμ (h2ConicTube 0 r6) (h2ConicTube 0 r7) m _ hb6.1 hb6.2.1 h6_sub_3 h7_sub_4
      (hΦ_76 μ hμ) hQrev_ana d q hq
    have h3 := hQ_f4_main.2.2.2.2.2.2.2.2.2 m 1 μ (h2ConicTube 0 r6) (h2ConicTube 0 r7) P h1Dt hμ hb6.1 hb6.2.1 h6_sub_3
      hb7.1 hb7.2.1 h7_sub_4 (hΨ_64 μ hμ) (hΦ_76 μ hμ) hP d q hq
    exact h1.trans (h2.trans h3)
  -- Compose with exact contact translations a μ / aInv μ
  let k : E → F1ZSym → F1ZSym := fun μ P => k_q μ (h2ContactTransOpLift (a μ) P)
  let kInv : E → F1ZSym → F1ZSym := fun μ P => h2ContactTransOpLift (aInv μ) (kInv_q μ P)
  let U_src := h2ConicTube (Phi μ0 0) r_src
  let U_tgt := h2ConicTube 0 r4
  let U_rev := h2ConicTube (Phi μ0 0) r_rev
  let U_inv := h2ConicTube 0 r7
  let Φ_sym : E → F1PhasePt → F1PhasePt := fun μ =>
    f1ContactSymplect (fun y => h2ToP9Pt (Phi μ (p9ToH2Pt y))) (fun y => c μ (p9ToH2Pt y))
  let ΦInv_sym : E → F1PhasePt → F1PhasePt := fun μ =>
    f1ContactSymplect (fun y => h2ToP9Pt (PhiInv μ (p9ToH2Pt y))) (fun y => (c μ (PhiInv μ (p9ToH2Pt y)))⁻¹)
  have hTr_inv_LR : ∀ (μ : E) (q : F1PhasePt),
      h2ContactTransPhase (aInv μ) (h2ContactTransPhase (a μ) q) = q ∧
      h2ContactTransPhase (a μ) (h2ContactTransPhase (aInv μ) q) = q := fun μ q =>
    ⟨((hFac.1 (a μ)).2.2.2.2.1 q).1, ((hFac.1 (a μ)).2.2.2.2.1 q).2.1⟩
  have hΦ_eq_comp : ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r4, h2ContactTransPhase (a μ) (Φ 1 μ q) = Φ_sym μ q := fun μ hμ q hq => by
    have hc_q := hc_ne 1 (hDt_sub h1Dt) μ (hΩ'3 hμ) _ (Metric.ball_subset_ball hr40 (by simpa [Metric.mem_ball, dist_zero_right] using hq.2))
    have hpm := h4s_contactSymplect_pi (φ_tot 1 μ) (c_tot 1 μ) hq.1 hc_q
    dsimp only [Φ]
    rw [h4s_contactTransPhase_eq_symplect (a μ) hpm.1,
      h4s_contactSymplect_comp (h2ContactTrans (a μ)) (φ_tot 1 μ) (fun _ => (1 : ℂ)) (c_tot 1 μ) hq.1 hc_q]
    dsimp only [Φ_sym, a]
    simp only [f1ContactSymplect, one_mul, (hend μ (hΩ'3 hμ)).1, (hend μ (hΩ'3 hμ)).2.2]
  have hΦInv_eq_comp : ∀ μ ∈ Ω', ∀ q ∈ U_rev, Ψ 1 μ (h2ContactTransPhase (aInv μ) q) = ΦInv_sym μ q := fun μ hμ q hq => by
    have htr_sym := h4s_contactTransPhase_eq_symplect (aInv μ) hq.1
    dsimp only [Ψ]
    rw [htr_sym,
      h4s_contactSymplect_comp (ψ_tot 1 μ) (h2ContactTrans (aInv μ))
        (fun x => (c_tot 1 μ (ψ_tot 1 μ x))⁻¹) (fun _ => (1 : ℂ)) hq.1 one_ne_zero]
    dsimp only [ΦInv_sym, aInv, a]
    simp only [f1ContactSymplect, mul_one, (hend μ (hΩ'3 hμ)).2.1, (hend μ (hΩ'3 hμ)).2.2]
  have hΦ_maps_src : ∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) U_tgt U_src := fun μ hμ q hq => by
    rw [← hΦ_eq_comp μ hμ q hq]
    exact hTrans_r3 μ hμ _ (hΦ_tgt_m 1 h1Dt μ hμ q hq).1
  have hΦInv_maps_tgt : ∀ μ ∈ Ω', Set.MapsTo (ΦInv_sym μ) U_rev U_tgt := fun μ hμ q hq => by
    rw [← hΦInv_eq_comp μ hμ q hq]
    exact hΨ_64 μ hμ (hTrans_inv μ hμ q hq)
  have hΦ_maps_rev : ∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) U_inv U_rev := fun μ hμ q hq => by
    have hq4 : q ∈ U_tgt := ⟨hq.1, hq.2.trans_le (hr76.trans hr64)⟩
    rw [← hΦ_eq_comp μ hμ q hq4]
    exact hTrans_r6in μ hμ _ (hΦ_76in μ hμ hq)
  have hb_src := h4s_conicTube_basics (Phi μ0 0) r_src
  have hb_rev := h4s_conicTube_basics (Phi μ0 0) r_rev
  have hTr_cont : ∀ b : H2ContactPt, Continuous (h2ContactTransPhase b) := fun b =>
    continuous_iff_continuousAt.mpr fun q =>
      (h4s_contactTransPhase_ana_at (b := fun _ => b) (q := id) (a := q) analyticAt_const analyticAt_id).continuousAt
  have hTr_scale : ∀ (b : H2ContactPt) (q : F1PhasePt) (lam : ℂ), lam ≠ 0 →
      h2ContactTransPhase b (q.1, lam • q.2) = ((h2ContactTransPhase b q).1, lam • (h2ContactTransPhase b q).2) := fun b q lam _ =>
    Prod.ext rfl (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase] <;> ring)
  have hk_sheaf : ∀ μ ∈ Ω', f1IsSheafLocalOpMap U_src U_tgt (k μ) (Φ_sym μ) := fun μ hμ =>
    h4s_sheaf_comp hb3.1 hb3.2.1
      (hΦ_ana_m.continuousOn.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        fun q hq => ⟨h1Dt, hμ, ⟨hq.1, hq.2.trans_le hr42⟩⟩)
      (fun q hq c hc => hΦ_sc_m 1 h1Dt μ hμ q ⟨hq.1, hq.2.trans_le hr42⟩ c hc)
      (fun q hq => (hΦ_tgt_m 1 h1Dt μ hμ q hq).1)
      (hTr_cont (a μ)).continuousOn (fun q _ c hc => hTr_scale (a μ) q c hc)
      (hΦ_eq_comp μ hμ) (h4s_transOp_sheaf hFac (a μ) hb_src.2.2) (hk_q_sheaf μ hμ)
  have hkInv_sheaf : ∀ μ ∈ Ω', f1IsSheafLocalOpMap U_tgt U_rev (kInv μ) (ΦInv_sym μ) := fun μ hμ =>
    h4s_sheaf_comp hb6.1 hb6.2.1
      (hTr_cont (aInv μ)).continuousOn (fun q _ c hc => hTr_scale (aInv μ) q c hc)
      (hTrans_inv μ hμ)
      (hΨ_ana_m.continuousOn.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        fun z hz => ⟨h1Dt, hμ, ⟨hz.1, hz.2.trans_le (hr64.trans hr43)⟩⟩)
      (fun z hz c hc => hΨ_sc_m 1 h1Dt μ hμ z ⟨hz.1, hz.2.trans_le (hr64.trans hr43)⟩ c hc)
      (hΦInv_eq_comp μ hμ) (hkInv_q_sheaf' μ hμ) (h4s_transOp_sheaf hFac (aInv μ) hb6.2.2)
  have hGlob_L : ∀ μ ∈ Ω', ∀ m P, f1ZIsAnalytic m U_src P → f1ZEqOn U_rev (kInv μ (k μ P)) P := fun μ hμ m P hP d q hq => by
    have hTP_ana : f1ZIsAnalytic m (h2ConicTube 0 r3) (h2ContactTransOpLift (a μ) P) :=
      ((h4s_transOp_sheaf hFac (a μ) hb_src.2.2 U_src (h2ConicTube 0 r3) hb_src.1 hb_src.2.1 Set.Subset.rfl hb3.1 hb3.2.1 Set.Subset.rfl
        (hTrans_r3 μ hμ)).2.2.2.2.1 m P hP).1
    have h1 := hGlob_L_q μ hμ m _ hTP_ana d (h2ContactTransPhase (aInv μ) q) (hTrans_inv μ hμ q hq)
    have h2 : h2ContactTransOpLift (aInv μ) (h2ContactTransOpLift (a μ) P) d q.1 q.2 = P d q.1 q.2 := by
      simp only [h2ContactTransOpLift, Prod.mk.eta, (hTr_inv_LR μ q).2]
    exact h1.trans h2
  have hGlob_R : ∀ μ ∈ Ω', ∀ m P, f1ZIsAnalytic m U_tgt P → f1ZEqOn U_inv (k μ (kInv μ P)) P := fun μ hμ m P hP d q hq => by
    have h1 : h2ContactTransOpLift (a μ) (h2ContactTransOpLift (aInv μ) (kInv_q μ P)) = kInv_q μ P := by
      funext d' y p; simp only [h2ContactTransOpLift, Prod.mk.eta, (hTr_inv_LR μ (y, p)).1]
    show k_q μ (h2ContactTransOpLift (a μ) (h2ContactTransOpLift (aInv μ) (kInv_q μ P))) d q.1 q.2 = P d q.1 q.2
    rw [h1]
    exact hGlob_R_q μ hμ m P hP d q hq
  have hΦ_inv_L : ∀ μ ∈ Ω', ∀ q ∈ U_rev, Φ_sym μ (ΦInv_sym μ q) = q := fun μ hμ q hq => by
    rw [← hΦInv_eq_comp μ hμ q hq, ← hΦ_eq_comp μ hμ _ (hΨ_64 μ hμ (hTrans_inv μ hμ q hq))]
    have htr := hTrans_inv μ hμ q hq
    rw [(hΨ_src_m 1 h1Dt μ hμ _ ⟨htr.1, htr.2.trans_le (hr64.trans hr43)⟩).2]
    exact (hTr_inv_LR μ q).2
  have hΦ_inv_R : ∀ μ ∈ Ω', ∀ q ∈ U_inv, ΦInv_sym μ (Φ_sym μ q) = q := fun μ hμ q hq => by
    have hq4 : q ∈ U_tgt := ⟨hq.1, hq.2.trans_le (hr76.trans hr64)⟩
    rw [← hΦ_eq_comp μ hμ q hq4, ← hΦInv_eq_comp μ hμ _ (hTrans_r6in μ hμ _ (hΦ_76in μ hμ hq)),
      (hTr_inv_LR μ _).1]
    exact (hΦ_tgt_m 1 h1Dt μ hμ q hq4).2
  have hΦ_cont_sym : ∀ μ ∈ Ω', ContinuousOn (Φ_sym μ) U_tgt := fun μ hμ =>
    ((hTr_cont (a μ)).continuousOn.comp
      (hΦ_ana_m.continuousOn.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        fun q hq => ⟨h1Dt, hμ, ⟨hq.1, hq.2.trans_le hr42⟩⟩)
      fun _ _ => Set.mem_univ _).congr fun q hq => (hΦ_eq_comp μ hμ q hq).symm
  have hΦInv_cont_sym : ∀ μ ∈ Ω', ContinuousOn (ΦInv_sym μ) U_rev := fun μ hμ =>
    ((hΨ_ana_m.continuousOn.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        fun z hz => ⟨h1Dt, hμ, ⟨hz.1, hz.2.trans_le (hr64.trans hr43)⟩⟩).comp
      (hTr_cont (aInv μ)).continuousOn (hTrans_inv μ hμ)).congr fun q hq => (hΦInv_eq_comp μ hμ q hq).symm
  have hΦ_scale_sym : ∀ μ ∈ Ω', ∀ q ∈ U_tgt, ∀ lam : ℂ, lam ≠ 0 →
      Φ_sym μ (q.1, lam • q.2) = ((Φ_sym μ q).1, lam • (Φ_sym μ q).2) := fun μ hμ q hq lam hlam => by
    rw [← hΦ_eq_comp μ hμ (q.1, lam • q.2) (hb4.2.1 q hq lam hlam), ← hΦ_eq_comp μ hμ q hq,
      hΦ_sc_m 1 h1Dt μ hμ q ⟨hq.1, hq.2.trans_le hr42⟩ lam hlam,
      hTr_scale (a μ) _ lam hlam]
  have hΦInv_scale_sym : ∀ μ ∈ Ω', ∀ q ∈ U_rev, ∀ lam : ℂ, lam ≠ 0 →
      ΦInv_sym μ (q.1, lam • q.2) = ((ΦInv_sym μ q).1, lam • (ΦInv_sym μ q).2) := fun μ hμ q hq lam hlam => by
    rw [← hΦInv_eq_comp μ hμ (q.1, lam • q.2) (hb_rev.2.1 q hq lam hlam), ← hΦInv_eq_comp μ hμ q hq,
      hTr_scale (aInv μ) q lam hlam]
    have htr := hTrans_inv μ hμ q hq
    exact hΨ_sc_m 1 h1Dt μ hμ _ ⟨htr.1, htr.2.trans_le (hr64.trans hr43)⟩ lam hlam
  refine ⟨Ω', r_src, r4, r_rev, r7, k, kInv, hO', hμ', hΩ'0,
    hr_rev_pos, hr_rev_le_src, le_refl r0, hr7p, hr76.trans hr64, hr40.trans hr_init_le_r0,
    hΦ_maps_src, hΦInv_maps_tgt, hΦ_maps_rev, hk_sheaf, hkInv_sheaf, ?_, ?_, ?_, ?_⟩
  · -- Sheaf-local left inverse kInv (k P) = P on arbitrary (V_src, V_tgt, V_rev)
    intro μ hμ V_src V_tgt V_rev hOVs hCVs hVs hOVt hCVt hVt hOVr hCVr hVr hVrs hM1 hM2 m P hP
    exact h4s_sheaf_inv_upgrade hF1 hb_src.1 hb_src.2.1 hb_src.2.2 hb_rev.2.2
      (hΦ_cont_sym μ hμ) (hΦInv_cont_sym μ hμ) (hΦ_scale_sym μ hμ) (hΦInv_scale_sym μ hμ)
      (hΦ_inv_L μ hμ) (hk_sheaf μ hμ) (hkInv_sheaf μ hμ) (hGlob_L μ hμ)
      hOVs hCVs hVs hOVt hCVt hVt hOVr hCVr hVr hVrs hM1 hM2 hP
  · -- Sheaf-local right inverse k (kInv P) = P on arbitrary (V_tgt, V_rev, V_inv)
    intro μ hμ V_tgt V_rev V_inv hOVt hCVt hVt hOVr hCVr hVr hOVi hCVi hVi hVit hM1 hM2 m P hP
    have hk_sub : f1IsSheafLocalOpMap U_rev U_inv (k μ) (Φ_sym μ) :=
      fun V1 V2 hO1 hC1 hS1 hO2 hC2 hS2 hM =>
        hk_sheaf μ hμ V1 V2 hO1 hC1 (hS1.trans fun q hq => ⟨hq.1, hq.2.trans_le hr_rev_le_src⟩)
          hO2 hC2 (hS2.trans fun q hq => ⟨hq.1, hq.2.trans_le (hr76.trans hr64)⟩) hM
    exact h4s_sheaf_inv_upgrade hF1 hb4.1 hb4.2.1 hb4.2.2 hb7.2.2
      (hΦInv_cont_sym μ hμ) ((hΦ_cont_sym μ hμ).mono fun q hq => ⟨hq.1, hq.2.trans_le (hr76.trans hr64)⟩)
      (hΦInv_scale_sym μ hμ) (fun q hq lam hlam => hΦ_scale_sym μ hμ q ⟨hq.1, hq.2.trans_le (hr76.trans hr64)⟩ lam hlam)
      (hΦ_inv_R μ hμ) (hkInv_sheaf μ hμ) hk_sub (hGlob_R μ hμ)
      hOVt hCVt hVt hOVr hCVr hVr hOVi hCVi hVi hVit hM1 hM2 hP
  · -- Analytic family preservation for k on arbitrary (V_src, V_tgt)
    intro V_src V_tgt m P hOVs hCVs hVs hOVt hCVt hVt hMaps hP
    exact h4s_family_comp_local (r_mid := r3) (U_src := U_src) (U_tgt := U_tgt)
      (F1 := fun μ => h2ContactTransPhase (a μ)) (F2 := Φ 1) (F12 := Φ_sym)
      (f1 := fun μ => h2ContactTrans (a μ)) (f2 := φ_tot 1)
      (g1 := fun μ => h2ContactTransOpLift (a μ)) (g2 := k_q)
      hO' hb4.2.2
      (fun μ hμ q hq => (hΦ_tgt_m 1 h1Dt μ hμ q hq).1)
      hΦ_eq_comp
      (fun μ _ z hz => h4s_contactTransPhase_pi (a μ) hz.1)
      (fun μ hμ q hq => by
        have hc_q := hc_ne 1 (hDt_sub h1Dt) μ (hΩ'3 hμ) _ (Metric.ball_subset_ball hr40 (by simpa [Metric.mem_ball, dist_zero_right] using hq.2))
        have hpm := h4s_contactSymplect_pi (φ_tot 1 μ) (c_tot 1 μ) hq.1 hc_q
        exact ⟨hpm.1, hpm.2.1⟩)
      (fun μ hμ x _ =>
        have h : AnalyticAt ℂ (fun p : E × H2ContactPt => h2ContactTrans (a p.1) p.2) (μ, x) :=
          h4s_contactTrans_ana_at
            (AnalyticAt.comp (g := a) (f := Prod.fst) (ha_ana μ (hΩ'0 hμ)) analyticAt_fst) analyticAt_snd
        h.continuousAt)
      (fun μ hμ q hq =>
        have h : AnalyticAt ℂ (fun p : E × H2ContactPt => φ_tot 1 p.1 p.2) (μ, p9ToH2Pt (f1PhaseToContact q)) :=
          AnalyticAt.comp (g := fun x : ℂ × E × H2ContactPt => φ_tot x.1 x.2.1 x.2.2)
            (f := fun z : E × H2ContactPt => ((1 : ℂ), z.1, z.2))
            (hφ_ana (1, μ, p9ToH2Pt (f1PhaseToContact q))
              ⟨hDt_sub h1Dt, hΩ'3 hμ, Metric.ball_subset_ball hr40 (by simpa [Metric.mem_ball, dist_zero_right] using hq.2)⟩)
            (h4s_analyticAt_prod analyticAt_const analyticAt_id)
        h.continuousAt)
      (fun Ω_1 V_s V_m m' P' hO1' hΩ1' _ _ _ hOm hCm _ hMtr hP' =>
        h4s_transOp_fam hO1' (ha_ana.mono (hΩ1'.trans hΩ'0)) hOm hCm hMtr hP')
      (fun Ω_1 V_m V_t m' P' hO1' hΩ1' hOm hCm hVm3 hOt1 hCt1 hVt1 hMΦ hP' =>
        hk_q_fam Ω_1 V_m V_t m' P' hO1' hΩ1' hOm hCm hVm3 hOt1 hCt1 hVt1 hMΦ hP')
      hOVs hCVs hVs hOVt hCVt hVt hMaps hP
  · -- Analytic family preservation for kInv on arbitrary (V_tgt, V_rev)
    intro V_tgt V_rev m P hOVt hCVt hVt hOVr hCVr hVr hMaps hP
    exact h4s_family_comp_local (r_mid := r6) (U_src := U_tgt) (U_tgt := U_rev)
      (F1 := Ψ 1) (F2 := fun μ => h2ContactTransPhase (aInv μ)) (F12 := ΦInv_sym)
      (f1 := ψ_tot 1) (f2 := fun μ => h2ContactTrans (aInv μ))
      (g1 := kInv_q) (g2 := fun μ => h2ContactTransOpLift (aInv μ))
      hO' hb_rev.2.2
      hTrans_inv
      hΦInv_eq_comp
      (fun μ hμ z hz => by
        have hψz := (hm6 1 h1Dt μ (hΩq6 (hΩ'q hμ)) _ (by simpa [Metric.mem_ball, dist_zero_right] using hz.2)).2
        have hc_ψ := inv_ne_zero (hc_ne 1 (hDt_sub h1Dt) μ (hΩ'3 hμ) _ (Metric.ball_subset_ball (hr51.trans hr10) hψz))
        have hpm := h4s_contactSymplect_pi (ψ_tot 1 μ) (fun x => (c_tot 1 μ (ψ_tot 1 μ x))⁻¹) hz.1 hc_ψ
        exact ⟨hpm.1, hpm.2.1⟩)
      (fun μ _ q hq => h4s_contactTransPhase_pi (aInv μ) hq.1)
      (fun μ hμ x hx =>
        have h : AnalyticAt ℂ (fun p : E × H2ContactPt => ψ_tot 1 p.1 p.2) (μ, x) :=
          AnalyticAt.comp (g := fun x : ℂ × E × H2ContactPt => ψ_tot x.1 x.2.1 x.2.2)
            (f := fun z : E × H2ContactPt => ((1 : ℂ), z.1, z.2))
            (hψ_ana (1, μ, x) ⟨hDt_sub h1Dt, hΩ'3 hμ, Metric.ball_subset_ball hr60 hx⟩)
            (h4s_analyticAt_prod analyticAt_const analyticAt_id)
        h.continuousAt)
      (fun μ hμ q _ =>
        have h : AnalyticAt ℂ (fun p : E × H2ContactPt => h2ContactTrans (aInv p.1) p.2) (μ, p9ToH2Pt (f1PhaseToContact q)) :=
          h4s_contactTrans_ana_at
            (AnalyticAt.comp (g := aInv) (f := Prod.fst) (haInv_ana μ (hΩ'0 hμ)) analyticAt_fst) analyticAt_snd
        h.continuousAt)
      (fun Ω_1 V_s V_m m' P' hO1' hΩ1' hOs hCs hVs hOm hCm hVm6 hMψ hP' =>
        hkInv_q_fam Ω_1 V_s V_m m' P' hO1' hΩ1' hOs hCs hVs hOm hCm hVm6
          (fun μ hμ z hz => by dsimp only; rw [hRev1_eq μ (hΩ1' hμ) z (hVm6 hz)]; exact hMψ μ hμ hz) hP')
      (fun Ω_1 V_m V_t m' P' hO1' hΩ1' _ _ _ hOt1 hCt1 _ hMtr hP' =>
        h4s_transOp_fam hO1' (haInv_ana.mono (hΩ1'.trans hΩ'0)) hOt1 hCt1 hMtr hP')
      hOVt hCVt hVt hOVr hCVr hVr hMaps hP

/-! ### 5. Part (2): Sheaf-Local Normalized Unitary Gluing & Uniqueness via `T_f_8` Clause (7) -/

private lemma h4s_part2_sheaf_unitary_gluing
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω_μ : Set E) (U_src U_tgt : Set F1PhasePt)
    (Φ ΦInv : E → F1PhasePt → F1PhasePt)
    (φ1 φ1Inv φ2 : E → F1ZSym → F1ZSym)
    (hOΩ : IsOpen Ω_μ) (hOsrc : IsOpen U_src) (hCsrc : f1IsConic U_src) (_hSsrc : U_src ⊆ f1ConicSector)
    (hOtgt : IsOpen U_tgt) (hCtgt : f1IsConic U_tgt) (hStgt : U_tgt ⊆ f1ConicSector)
    (hΦ : ∀ μ ∈ Ω_μ, ContinuousOn (Φ μ) U_tgt ∧ ContinuousOn (ΦInv μ) U_src ∧
      (∀ q ∈ U_tgt, ∀ c : ℂ, c ≠ 0 → Φ μ (q.1, c • q.2) = ((Φ μ q).1, c • (Φ μ q).2)) ∧
      (∀ z ∈ U_src, ∀ c : ℂ, c ≠ 0 → ΦInv μ (z.1, c • z.2) = ((ΦInv μ z).1, c • (ΦInv μ z).2)) ∧
      Set.MapsTo (Φ μ) U_tgt U_src ∧ Set.MapsTo (ΦInv μ) U_src U_tgt ∧
      (∀ q ∈ U_tgt, ΦInv μ (Φ μ q) = q) ∧ (∀ z ∈ U_src, Φ μ (ΦInv μ z) = z))
    (hφ1 : ∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap U_src U_tgt (φ1 μ) (Φ μ))
    (hφ1Inv : ∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap U_tgt U_src (φ1Inv μ) (ΦInv μ))
    (hφ2 : ∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap U_src U_tgt (φ2 μ) (Φ μ))
    (_hR : ∀ μ ∈ Ω_μ, ∀ V : Set F1PhasePt, IsOpen V → f1IsConic V → V ⊆ U_tgt →
      ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (φ1 μ (φ1Inv μ P)) P)
    (hL : ∀ μ ∈ Ω_μ, ∀ V : Set F1PhasePt, IsOpen V → f1IsConic V → V ⊆ U_src →
      ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (φ1Inv μ (φ1 μ P)) P)
    (hY : ∀ i : Fin 3, h2FamilyIsAnalytic 0 Ω_μ U_tgt (fun μ => φ2 μ (φ1Inv μ (f1ZCoordY i)))) :
    ∃ P : E → F1ZSym,
      h2FamilyIsAnalytic 0 Ω_μ U_tgt P ∧
      h2FamilyIsAnalytic 0 Ω_μ U_tgt (fun μ => f1ZAdjoint 0 (P μ)) ∧
      ∀ μ ∈ Ω_μ,
        f1FirstUnitClass U_tgt (P μ) ∧
        f1ZEqOn U_tgt (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne ∧
        f1ZEqOn U_tgt (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne ∧
        (∀ V_src V_tgt : Set F1PhasePt,
          IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
          Set.MapsTo (Φ μ) V_tgt V_src →
          ∀ m A, f1ZIsAnalytic m V_src A →
            f1ZEqOn V_tgt (φ2 μ A)
              (f1ZProd m 0 (f1ZProd 0 m (P μ) (φ1 μ A)) (f1ZAdjoint 0 (P μ)))) ∧
        (∀ P' : F1ZSym,
          f1ZIsAnalytic 0 U_tgt P' → f1FirstUnitClass U_tgt P' →
          f1ZEqOn U_tgt (f1ZProd 0 0 (f1ZAdjoint 0 P') P') f1ZOne →
          (∀ i : Fin 3,
            f1ZEqOn U_tgt (φ2 μ (φ1Inv μ (f1ZCoordY i)))
              (f1ZProd 0 0 (f1ZProd 0 0 P' (f1ZCoordY i)) (f1ZAdjoint 0 P'))) →
          f1ZEqOn U_tgt P' (P μ)) := by
  let ψ : E → F1ZSym → F1ZSym := fun μ A => φ2 μ (φ1Inv μ A)
  have hψ_sheaf : ∀ μ ∈ Ω_μ, f1IsSheafLocalOpMap U_tgt U_tgt (ψ μ) id := fun μ hμ =>
    h4s_sheaf_comp hOsrc hCsrc (hΦ μ hμ).1 (hΦ μ hμ).2.2.1 (hΦ μ hμ).2.2.2.2.1
      (hΦ μ hμ).2.1 (hΦ μ hμ).2.2.2.1 (fun q hq => (hΦ μ hμ).2.2.2.2.2.2.1 q hq)
      (hφ1Inv μ hμ) (hφ2 μ hμ)
  have hψ_loc : ∀ μ ∈ Ω_μ, ∀ V : Set F1PhasePt, V ⊆ U_tgt → IsOpen V → f1IsConic V →
      f1IsLocalOpMap V V (ψ μ) id := fun μ hμ V hVU hOV hCV => by
    have hm := hψ_sheaf μ hμ V V hOV hCV hVU hOV hCV hVU (fun _ h => h)
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩
  have hY_diff : ∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω_μ U_tgt (fun μ => f4CoordDiff ψ μ i) := fun i => by
    have hYi := hY i
    have hCoord_fam : f4FamilyIsAnalytic 0 Ω_μ U_tgt (fun _ => f1ZCoordY i) :=
      ⟨⟨hOΩ, hOtgt, hCtgt, fun _ _ d hd _ _ => by simp [f1ZCoordY, f1OfDrop, not_le.mpr hd],
        fun r => ⟨by
            by_cases hr : r = 0
            · subst hr
              have heq : (fun p : E × F1PhasePt => f1ZCoordY i (0 - (0 : ℕ)) p.2.1 p.2.2) =
                  fun p => p.2.1 i := funext fun _ => by simp [f1ZCoordY, f1OfDrop, f1DropQ0]
              rw [heq]; exact fun p _ => (((ContinuousLinearMap.proj (R := ℂ) i).comp
                (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt p.2).comp analyticAt_snd
            · have heq : (fun p : E × F1PhasePt => f1ZCoordY i (0 - (r : ℤ)) p.2.1 p.2.2) =
                  fun _ => 0 := funext fun _ => by simp [f1ZCoordY, f1OfDrop, f1DropQ0, hr]
              rw [heq]; exact analyticOnNhd_const,
          fun _ _ q _ c _ => by
            by_cases hr : r = 0
            · subst hr; simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]
            · simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0, hr]⟩⟩,
       fun S K hS _ hK _ => by
         obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
           (((continuous_apply i).comp continuous_fst).continuousOn)
         refine ⟨max C 0, 1, le_max_right C 0, zero_lt_one, fun _ _ => ⟨le_max_right C 0, zero_lt_one, fun r q hq => ?_⟩⟩
         by_cases hr : r = 0
         · subst hr
           have hCq : ‖q.1 i‖ ≤ max C 0 := (hC q hq).trans (le_max_left C 0)
           simpa only [f1ToDrop, Nat.cast_zero, sub_zero, f1ZCoordY, f1OfDrop, le_refl, ↓reduceIte,
             sub_self, Int.toNat_zero, f1DropQ0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one] using hCq
         · have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
           have hn : (0 - (0 - (r : ℤ))).toNat = r := by omega
           simp only [f1ToDrop, f1ZCoordY, f1OfDrop, hle, ↓reduceIte, hn, f1DropQ0, hr, norm_zero]; positivity⟩
    refine ⟨⟨hOΩ, hOtgt, hCtgt,
      fun μ hμ d hd q hq => by
        have h1 := hYi.1.2.2.2.1 μ hμ d hd q hq
        have h2 := hCoord_fam.1.2.2.2.1 μ hμ d hd q hq
        dsimp only at h1 h2
        simp only [f4CoordDiff, f1ZSub, ψ]; rw [h1, h2, sub_self],
      fun r => ⟨(hYi.1.2.2.2.2 r).1.sub (hCoord_fam.1.2.2.2.2 r).1,
        fun μ hμ q hq c hc => by
          have h1 := (hYi.1.2.2.2.2 r).2 μ hμ q hq c hc
          have h2 := (hCoord_fam.1.2.2.2.2 r).2 μ hμ q hq c hc
          simp only [f1ZPiece, f4CoordDiff, f1ZSub, ψ] at h1 h2 ⊢; rw [h1, h2]; ring⟩⟩,
      fun S K hS hSsub hK hKsub => ?_⟩
    obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hYi.2 S K hS hSsub hK hKsub
    obtain ⟨M2, A2, hM2, hA2, hG2⟩ := hCoord_fam.2 S K hS hSsub hK hKsub
    refine ⟨M1 + M2, max A1 A2, by linarith, lt_max_of_lt_left hA1, fun μ hμ =>
      ⟨by linarith, lt_max_of_lt_left hA1, fun r q hq => ?_⟩⟩
    have h1 := ((hG1 μ hμ).2.2 r q hq).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA1.le (le_max_left A1 A2) r) hM1) (by positivity))
    have h2 := ((hG2 μ hμ).2.2 r q hq).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA2.le (le_max_right A1 A2) r) hM2) (by positivity))
    calc ‖f1ToDrop 0 (f4CoordDiff ψ μ i) r q.1 q.2‖
        ≤ ‖f1ToDrop 0 (ψ μ (f1ZCoordY i)) r q.1 q.2‖ + ‖f1ToDrop 0 (f1ZCoordY i) r q.1 q.2‖ := norm_sub_le _ _
      _ ≤ (M1 + M2) * max A1 A2 ^ r * (r.factorial : ℝ) := by linarith
  have h8 := hF8.2.2.2.2.2.2 E Ω_μ U_tgt ψ hOΩ hOtgt hCtgt hStgt hψ_loc hY_diff
  refine ⟨fun μ => f1EulerInnerUnit (f4CoordDiff ψ μ), h8.1, h8.2.1, fun μ hμ => ?_⟩
  have h8μ := h8.2.2.1 μ hμ
  refine ⟨h8μ.1, h8μ.2.1, h8μ.2.2.1, ?_, ?_⟩
  · intro V_src V_tgt hOVs hCVs hVs hOVt hCVt hVt hMaps m A hA
    -- Apply T_f_8 Clause (7) on V_tgt and identify the Euler inner unit with P μ on V_tgt!
    have hY_V : ∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω_μ V_tgt (fun μ' => f4CoordDiff ψ μ' i) := fun i =>
      ⟨⟨hOΩ, hOVt, hCVt, fun μ' hμ' d hd q hq => (hY_diff i).1.2.2.2.1 μ' hμ' d hd q (hVt hq),
        fun r => ⟨((hY_diff i).1.2.2.2.2 r).1.mono fun _ hp => ⟨hp.1, hVt hp.2⟩,
          fun μ' hμ' q hq c hc => ((hY_diff i).1.2.2.2.2 r).2 μ' hμ' q (hVt hq) c hc⟩⟩,
       fun S K hS hSsub hK hKsub => (hY_diff i).2 S K hS hSsub hK (hKsub.trans hVt)⟩
    have h8V := hF8.2.2.2.2.2.2 E Ω_μ V_tgt ψ hOΩ hOVt hCVt (hVt.trans hStgt)
      (fun μ' hμ' W hWV hOW hCW => hψ_loc μ' hμ' W (hWV.trans hVt) hOW hCW) hY_V
    have hφ1A : f1ZIsAnalytic m V_tgt (φ1 μ A) :=
      ((hφ1 μ hμ V_src V_tgt hOVs hCVs hVs hOVt hCVt hVt hMaps).2.2.2.2.1 m A hA).1
    have hconj := (h8V.2.2.1 μ hμ).2.2.2.2.1 m (φ1 μ A) hφ1A
    have hInvA : f1ZEqOn V_src (φ1Inv μ (φ1 μ A)) A := hL μ hμ V_src hOVs hCVs hVs m A hA
    have hφ2_eq : f1ZEqOn V_tgt (φ2 μ (φ1Inv μ (φ1 μ A))) (φ2 μ A) :=
      (hφ2 μ hμ V_src V_tgt hOVs hCVs hVs hOVt hCVt hVt hMaps).1 _ _ hInvA
    intro d q hq
    exact (hφ2_eq d q hq).symm.trans (hconj d q hq)
  · intro P' hP'a hP'1 hP'u hP'conj
    -- Show f1ZEqOn U_tgt (f1ZAdjoint 0 P') (f1NormUnitInv P') via finite-prefix associativity
    have hInv_id : f1ZEqOn U_tgt (f1ZAdjoint 0 P') (f1NormUnitInv P') := by
      let A : F1DropSym := f1ToDrop 0 P'
      let B : F1DropSym := f1ToDrop 0 (f1ZAdjoint 0 P')
      have hPa_a : f1ZIsAnalytic 0 U_tgt (f1ZAdjoint 0 P') := h4s_f1ZAdjoint_analytic hF1 hP'a
      have hA_da : f1DropIsAnalytic 0 U_tgt A := ⟨hP'a.2.1, hP'a.2.2.1, hP'a.2.2.2.1, hP'a.2.2.2.2⟩
      have hB_da : f1DropIsAnalytic 0 U_tgt B := ⟨hPa_a.2.1, hPa_a.2.2.1, hPa_a.2.2.2.1, hPa_a.2.2.2.2⟩
      have hA0 : ∀ q ∈ U_tgt, A 0 q.1 q.2 = 1 := fun q hq => hP'1.2 q hq
      have hBA_one : ∀ k, ∀ q ∈ U_tgt, f1DropProd B A k q.1 q.2 = f1DropOne k q.1 q.2 := fun k q hq => by
        have h := hP'u (-(k : ℤ)) q hq
        have hle : (-(k : ℤ)) ≤ 0 := by omega
        have hn : (0 - (-(k : ℤ))).toNat = k := by omega
        simpa [f1ZProd, f1ZOne, f1OfDrop, hle, hn, A, B] using h
      have hPref_gt : ∀ n k, n < k → ∀ y p, f1NormUnitInvPrefix A n k y p = 0 := by
        intro n
        induction n with
        | zero =>
          intro k hk y p
          have hne : k ≠ 0 := by omega
          simp [f1NormUnitInvPrefix, f1DropOne, hne]
        | succ n _ =>
          intro k hk y p
          have h1 : ¬ k ≤ n := by omega
          have h2 : k ≠ n + 1 := by omega
          simp [f1NormUnitInvPrefix, h1, h2]
      have hPref_ana : ∀ n, f1DropIsAnalytic 0 U_tgt (f1NormUnitInvPrefix A n) := by
        intro n
        induction n with
        | zero =>
          have h1a := h4s_f1ZIsAnalytic_one hOtgt hCtgt
          have heq : f1NormUnitInvPrefix A 0 = f1ToDrop 0 f1ZOne := by
            funext r y p; by_cases hr : r = 0
            · subst hr; simp [f1NormUnitInvPrefix, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
            · simp [f1NormUnitInvPrefix, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
          rw [heq]; exact ⟨h1a.2.1, h1a.2.2.1, h1a.2.2.2.1, h1a.2.2.2.2⟩
        | succ n ihn =>
          have hprod_ana := (hF1.1 U_tgt 0 0 0 A (f1NormUnitInvPrefix A n) f1DropOne hA_da ihn
            (by
              have h1a := h4s_f1ZIsAnalytic_one hOtgt hCtgt
              have heq : f1DropOne = f1ToDrop 0 f1ZOne := by
                funext r y p; by_cases hr : r = 0 <;> simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
              rw [heq]; exact ⟨h1a.2.1, h1a.2.2.1, h1a.2.2.2.1, h1a.2.2.2.2⟩)).2.2.2
          refine ⟨hOtgt, hCtgt, fun k => ?_, fun K hK hKU => ?_⟩
          · by_cases hkn : k ≤ n
            · have heq : f1Piece (f1NormUnitInvPrefix A (n + 1)) k = f1Piece (f1NormUnitInvPrefix A n) k :=
                funext fun q => by simp [f1Piece, f1NormUnitInvPrefix, hkn]
              rw [heq]; exact ihn.2.2.1 k
            · by_cases hke : k = n + 1
              · subst hke
                have heq : f1Piece (f1NormUnitInvPrefix A (n + 1)) (n + 1) =
                    fun q => -(f1Piece (f1DropProd A (f1NormUnitInvPrefix A n)) (n + 1) q) :=
                  funext fun q => by simp [f1Piece, f1NormUnitInvPrefix]
                rw [heq]
                exact ⟨(hprod_ana.2.2.1 (n + 1)).1.neg, fun q hq c hc => by
                  dsimp only; rw [(hprod_ana.2.2.1 (n + 1)).2 q hq c hc, add_zero, mul_neg]⟩
              · have heq : f1Piece (f1NormUnitInvPrefix A (n + 1)) k = fun _ => 0 :=
                  funext fun q => by simp [f1Piece, f1NormUnitInvPrefix, hkn, hke]
                rw [heq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
          · have hbd : ∀ j ∈ Finset.range (n + 2), ∃ C : ℝ, 0 ≤ C ∧
                ∀ q ∈ K, ‖f1NormUnitInvPrefix A (n + 1) j q.1 q.2‖ ≤ C := fun j _ => by
              have hcont : ContinuousOn (f1Piece (f1NormUnitInvPrefix A (n + 1)) j) K := by
                by_cases hjn : j ≤ n
                · have heq : f1Piece (f1NormUnitInvPrefix A (n + 1)) j = f1Piece (f1NormUnitInvPrefix A n) j :=
                    funext fun q => by simp [f1Piece, f1NormUnitInvPrefix, hjn]
                  rw [heq]; exact (ihn.2.2.1 j).1.continuousOn.mono hKU
                · by_cases hje : j = n + 1
                  · subst hje
                    have heq : f1Piece (f1NormUnitInvPrefix A (n + 1)) (n + 1) =
                        fun q => -(f1Piece (f1DropProd A (f1NormUnitInvPrefix A n)) (n + 1) q) :=
                      funext fun q => by simp [f1Piece, f1NormUnitInvPrefix]
                    rw [heq]; exact (hprod_ana.2.2.1 (n + 1)).1.continuousOn.neg.mono hKU
                  · have heq : f1Piece (f1NormUnitInvPrefix A (n + 1)) j = fun _ => 0 :=
                      funext fun q => by simp [f1Piece, f1NormUnitInvPrefix, hjn, hje]
                    rw [heq]; exact continuousOn_const
              obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
              exact ⟨max C 0, le_max_right C 0, fun q hq => (hC q hq).trans (le_max_left C 0)⟩
            choose Cf hCnn hCbd using fun j : Fin (n + 2) => hbd j (Finset.mem_range.mpr j.isLt)
            let M : ℝ := ∑ j : Fin (n + 2), Cf j
            have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => hCnn j
            refine ⟨M, 1, hM, zero_lt_one, fun r q hq => ?_⟩
            by_cases hr : r < n + 2
            · have h1 := hCbd ⟨r, hr⟩ q hq
              have hle : Cf ⟨r, hr⟩ ≤ M := Finset.single_le_sum (fun j _ => hCnn j) (Finset.mem_univ _)
              have hfac : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
              have hmul : M ≤ M * 1 ^ r * (r.factorial : ℝ) := by rw [one_pow, mul_one]; nlinarith
              exact h1.trans (hle.trans hmul)
            · rw [hPref_gt (n + 1) r (by omega), norm_zero]; positivity
      have hDropProd_congr_upto : ∀ (k : ℕ) (P1 P2 Q1 Q2 : F1DropSym),
          (∀ j ≤ k, ∀ q ∈ U_tgt, P1 j q.1 q.2 = P2 j q.1 q.2) →
          (∀ j ≤ k, ∀ q ∈ U_tgt, Q1 j q.1 q.2 = Q2 j q.1 q.2) →
          ∀ q ∈ U_tgt, f1DropProd P1 Q1 k q.1 q.2 = f1DropProd P2 Q2 k q.1 q.2 := by
        intro k P1 P2 Q1 Q2 hP hQ q hq
        have hIterY : ∀ (α : Fin 3 → ℕ) (f g : F1PhasePt → ℂ),
            (∀ w ∈ U_tgt, f w = g w) → ∀ z ∈ U_tgt, f1IterY α f z = f1IterY α g z := by
          have hstep : ∀ (i : Fin 3) (n : ℕ) (f g : F1PhasePt → ℂ),
              (∀ w ∈ U_tgt, f w = g w) → ∀ z ∈ U_tgt, (f1DY i)^[n] f z = (f1DY i)^[n] g z := fun i n => by
            induction n with
            | zero => intro f g hfg z hz; exact hfg z hz
            | succ n ih =>
              intro f g hfg z hz
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              have hev : (f1DY i)^[n] f =ᶠ[𝓝 z] (f1DY i)^[n] g :=
                Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_tgt, hOtgt.mem_nhds hz, fun w hw => ih f g hfg w hw⟩
              exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (Pi.single i 1, 0)) (hev.fderiv_eq (𝕜 := ℂ))
          intro α f g hfg z hz
          exact hstep 2 (α 2) _ _ (fun w hw => hstep 1 (α 1) _ _ (fun u hu => hstep 0 (α 0) f g hfg u hu) w hw) z hz
        have hIterP : ∀ (α : Fin 3 → ℕ) (f g : F1PhasePt → ℂ),
            (∀ w ∈ U_tgt, f w = g w) → ∀ z ∈ U_tgt, f1IterP α f z = f1IterP α g z := by
          have hstep : ∀ (i : Fin 3) (n : ℕ) (f g : F1PhasePt → ℂ),
              (∀ w ∈ U_tgt, f w = g w) → ∀ z ∈ U_tgt, (f1DP i)^[n] f z = (f1DP i)^[n] g z := fun i n => by
            induction n with
            | zero => intro f g hfg z hz; exact hfg z hz
            | succ n ih =>
              intro f g hfg z hz
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              have hev : (f1DP i)^[n] f =ᶠ[𝓝 z] (f1DP i)^[n] g :=
                Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_tgt, hOtgt.mem_nhds hz, fun w hw => ih f g hfg w hw⟩
              exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (0, Pi.single i 1)) (hev.fderiv_eq (𝕜 := ℂ))
          intro α f g hfg z hz
          exact hstep 2 (α 2) _ _ (fun w hw => hstep 1 (α 1) _ _ (fun u hu => hstep 0 (α 0) f g hfg u hu) w hw) z hz
        simp only [f1DropProd, f1MultiSum]
        refine Finset.sum_congr rfl fun k1 hk1 => Finset.sum_congr rfl fun k2 hk2 =>
          Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
        have hk1' : k1 ≤ k := by have := Finset.mem_range.mp hk1; omega
        have hk2' : k2 ≤ k := by have := Finset.mem_range.mp hk2; omega
        congr 1; congr 1
        · exact hIterP _ _ _ (fun w hw => hP k1 hk1' w hw) q hq
        · exact hIterY _ _ _ (fun w hw => hQ k2 hk2' w hw) q hq
      have hAN_one : ∀ n k, k ≤ n → ∀ q ∈ U_tgt,
          f1DropProd A (f1NormUnitInvPrefix A n) k q.1 q.2 = f1DropOne k q.1 q.2 := by
        intro n
        induction n with
        | zero =>
          intro k hk q hq
          have hk0 : k = 0 := by omega
          subst hk0
          simp [f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1NormUnitInvPrefix, f1DropOne, hA0 q hq]
        | succ n ih =>
          intro k hk q hq
          by_cases hkn : k ≤ n
          · rw [hDropProd_congr_upto k A A (f1NormUnitInvPrefix A (n + 1)) (f1NormUnitInvPrefix A n)
              (fun _ _ _ _ => rfl) (fun j hj w _ => by simp [f1NormUnitInvPrefix, hj.trans hkn]) q hq]
            exact ih k hkn q hq
          · have hke : k = n + 1 := by omega
            subst hke
            have hsplit : f1DropProd A (f1NormUnitInvPrefix A (n + 1)) (n + 1) q.1 q.2 -
                f1DropProd A (f1NormUnitInvPrefix A n) (n + 1) q.1 q.2 =
                f1NormUnitInvPrefix A (n + 1) (n + 1) q.1 q.2 := by
              simp only [f1DropProd, ← Finset.sum_sub_distrib]
              rw [Finset.sum_range_succ']
              rw [Finset.sum_eq_zero fun k1 _ => Finset.sum_eq_zero fun k2 hk2 => by
                have hk2' : k2 ≤ n := by have := Finset.mem_range.mp hk2; omega
                have hpiece : f1Piece (f1NormUnitInvPrefix A (n + 1)) k2 = f1Piece (f1NormUnitInvPrefix A n) k2 :=
                  funext fun w => by simp [f1Piece, f1NormUnitInvPrefix, hk2']
                rw [hpiece, sub_self], zero_add]
              simp only [Nat.sub_zero]
              rw [Finset.sum_range_succ]
              rw [Finset.sum_eq_zero fun k2 hk2 => by
                have hk2' : k2 ≤ n := by have := Finset.mem_range.mp hk2; omega
                have hpiece : f1Piece (f1NormUnitInvPrefix A (n + 1)) k2 = f1Piece (f1NormUnitInvPrefix A n) k2 :=
                  funext fun w => by simp [f1Piece, f1NormUnitInvPrefix, hk2']
                rw [hpiece, sub_self], zero_add, Nat.sub_self]
              simp only [f1MultiSum, zero_add, Finset.sum_range_one, Nat.sub_zero, f1MultiFact,
                Nat.factorial_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, Nat.cast_one, inv_one, one_mul,
                f1IterP, f1IterY, Function.iterate_zero, id_eq, f1Piece, hA0 q hq,
                hPref_gt n (n + 1) (Nat.lt_succ_self n), sub_zero]
            have hdef : f1NormUnitInvPrefix A (n + 1) (n + 1) q.1 q.2 =
                -(f1DropProd A (f1NormUnitInvPrefix A n) (n + 1) q.1 q.2) := by
              simp [f1NormUnitInvPrefix]
            have h0 : f1DropOne (n + 1) q.1 q.2 = 0 := by simp [f1DropOne]
            rw [h0]; linear_combination hsplit + hdef
      intro d q hq
      by_cases hd : d ≤ 0
      · set k : ℕ := (0 - d).toNat
        have hdk : d = -(k : ℤ) := by omega
        have hN_eq : f1NormUnitInv P' d q.1 q.2 = f1NormUnitInvPrefix A k k q.1 q.2 := by
          simp [f1NormUnitInv, f1NormUnitInvDrop, f1OfDrop, hd, k, A]
        have hB_eq : f1ZAdjoint 0 P' d q.1 q.2 = B k q.1 q.2 := by
          simp [B, f1ToDrop, hdk]
        rw [hB_eq, hN_eq]
        have hassoc := hF1.1 U_tgt 0 0 0 B A (f1NormUnitInvPrefix A k) hB_da hA_da (hPref_ana k)
        have hL : f1DropProd (f1DropProd B A) (f1NormUnitInvPrefix A k) k q.1 q.2 =
            f1NormUnitInvPrefix A k k q.1 q.2 := by
          rw [hDropProd_congr_upto k (f1DropProd B A) f1DropOne (f1NormUnitInvPrefix A k) (f1NormUnitInvPrefix A k)
            (fun j _ w hw => hBA_one j w hw) (fun _ _ _ _ => rfl) q hq]
          exact (hF1.1 U_tgt 0 0 0 (f1NormUnitInvPrefix A k) A B (hPref_ana k) hA_da hB_da).1 k q hq
        have hR : f1DropProd B (f1DropProd A (f1NormUnitInvPrefix A k)) k q.1 q.2 = B k q.1 q.2 := by
          rw [hDropProd_congr_upto k B B (f1DropProd A (f1NormUnitInvPrefix A k)) f1DropOne
            (fun _ _ _ _ => rfl) (fun j hj w hw => hAN_one k j hj w hw) q hq]
          exact hassoc.2.1 k q hq
        exact hR.symm.trans ((hassoc.2.2.1 k q hq).symm.trans hL)
      · rw [hPa_a.1 d (not_le.mp hd) q hq]; simp [f1NormUnitInv, f1OfDrop, hd]
    exact h8μ.2.2.2.2.2 P' hP'a hP'1 fun i d q hq =>
      (hP'conj i d q hq).trans (h4s_f1ZProd_congr hOtgt (fun _ _ _ => rfl) hInv_id d q hq)

/-! ### 6. Final Theorem -/

theorem S_h_4a_sheaf_contact_quant_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF6 : T_f_6_tube_transport_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hFac : T_h_2_contact_factor_v1) :
    T_h_4a_sheaf_contact_quant_v1 :=
  ⟨fun _ _ _ _ Ω_μ μ0 r0 Phi PhiInv c hOΩ hμ0 hr0 hPhi hPhiInv hc hc0 hcont hInvL hInvR =>
      h4s_part1_sheaf_contact_quant hF1 hF4 hF6 hFac Ω_μ μ0 r0 Phi PhiInv c
        hOΩ hμ0 hr0 hPhi hPhiInv hc hc0 hcont hInvL hInvR,
   fun _ _ _ _ Ω_μ U_src U_tgt Φ ΦInv φ1 φ1Inv φ2 hOΩ hOs hCs hSs hOt hCt hSt hΦ h1 h1Inv h2 hR hL hY =>
      h4s_part2_sheaf_unitary_gluing hF1 hF8 Ω_μ U_src U_tgt Φ ΦInv φ1 φ1Inv φ2
        hOΩ hOs hCs hSs hOt hCt hSt hΦ h1 h1Inv h2 hR hL hY⟩

end ProjectiveTwistorEinsteinGerms.Cards

end