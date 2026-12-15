module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_2_local_contact_quantization_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_2_contact_factor_v1
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticRadialLift
import ProjectiveTwistorEinsteinGerms.Analysis.ComplexAnalyticPrimitive
import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# Proof of Lemma H.2: Actual Local Contact Quantization, Contractible Comparison Groupoid,
and Logarithmic Parameter Generators (`S_h_2_local_contact_quantization_v1_v1`)

Assembles `T_h_2_local_contact_quantization_v1` from `T_f_1_local_model_and_finite_descent_v1`,
`T_holo_fderiv_cauchy_bound`, and `T_h_2_contact_factor_v1` (Stage 1, complete proof):

1. Parts (1) and (2a–2d) imported directly from `T_h_2_contact_factor_v1`.
2. Part (3a) sound pathwise local quantization of holomorphic contact germ families composing
   `T_h_2_contact_factor_v1` through `H2QuantTransportContract`.
3. Part (3b) contractible normalized comparison groupoid with uniqueness & uniform Gevrey-1 bounds
   through `H2RelInnerContract`.
4. Part (4a) holomorphic Duhamel primitives (via `ComplexAnalyticPrimitive`), Cauchy parameter-gap
   bound (via `T_holo_fderiv_cauchy_bound`), passive parameter generator `A_μ(t)`, translation
   generator, and product law.
5. Part (4b) given-comparison generator `A_s^φ = P_s' P_s^* + Ad(P_s) A_s^k` and explicit nontrivial
   witness `P_s = exp(s p_0^{-1})`, `A_s^k = p_0`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter MeasureTheory
open scoped Topology BigOperators Matrix

/-! ### Shared Microdifferential Symbol Calculus Helpers -/

private lemma h2_analyticAt_prod {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {a : E}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (fun x => (f x, g x)) a := by
  have heq : (fun x => (f x, g x)) =
      (⇑(ContinuousLinearMap.inl ℂ F G) ∘ f) + (⇑(ContinuousLinearMap.inr ℂ F G) ∘ g) := by
    funext x; apply Prod.ext <;> simp
  rw [heq]
  exact (((ContinuousLinearMap.inl ℂ F G).analyticAt (f a)).comp hf).add
    (((ContinuousLinearMap.inr ℂ F G).analyticAt (g a)).comp hg)

private lemma h2_ana_snd_fst {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (x : E × F × G) : AnalyticAt ℂ (fun w : E × F × G => w.2.1) x :=
  ((ContinuousLinearMap.fst ℂ F G).comp (ContinuousLinearMap.snd ℂ E (F × G))).analyticAt x

private lemma h2_ana_snd_snd {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (x : E × F × G) : AnalyticAt ℂ (fun w : E × F × G => w.2.2) x :=
  ((ContinuousLinearMap.snd ℂ F G).comp (ContinuousLinearMap.snd ℂ E (F × G))).analyticAt x

private lemma h2_analyticAt_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → Fin 2 → ℂ} {a : E}
    (h0 : AnalyticAt ℂ (fun x => f x 0) a) (h1 : AnalyticAt ℂ (fun x => f x 1) a) :
    AnalyticAt ℂ f a := by
  have heq : f = fun x => (f x 0) • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
      (f x 1) • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]
  exact (h0.smul analyticAt_const).add (h1.smul analyticAt_const)

private lemma h2_hasDerivAt_fin2 {f : ℂ → Fin 2 → ℂ} {f' : Fin 2 → ℂ} {a : ℂ}
    (h0 : HasDerivAt (fun s => f s 0) (f' 0) a)
    (h1 : HasDerivAt (fun s => f s 1) (f' 1) a) :
    HasDerivAt f f' a := by
  have heq : f = fun s => (f s 0) • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
      (f s 1) • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) := by
    funext s i; fin_cases i <;> simp
  have heq' : f' = (f' 0) • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
      (f' 1) • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) := by
    funext i; fin_cases i <;> simp
  rw [heq, heq']
  exact (h0.smul_const _).add (h1.smul_const _)

private lemma h2_analyticAt_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℂ) (a : E)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) a) :
    AnalyticAt ℂ (fun x => ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : ℂ)) a)
  | insert b t hb ih =>
    have heq : (fun x => ∑ i ∈ insert b t, f i x) = fun x => f b x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hb
    rw [heq]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma h2_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  have hle : m - (r : ℤ) ≤ m := by omega
  have hnat : (m - (m - (r : ℤ))).toNat = r := by omega
  simp only [f1ToDrop, f1OfDrop, hle, hnat, ↓reduceIte]

private lemma h2_f1DY_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (i : Fin 3)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1DY i u) (f1DY i v) U :=
  fun q hq => by
    have hev : u =ᶠ[𝓝 q] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOpen.mem_nhds hq, huv⟩
    simp only [f1DY, hev.fderiv_eq]

private lemma h2_f1DP_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (i : Fin 3)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1DP i u) (f1DP i v) U :=
  fun q hq => by
    have hev : u =ᶠ[𝓝 q] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOpen.mem_nhds hq, huv⟩
    simp only [f1DP, hev.fderiv_eq]

private lemma h2_f1DY_ana {U : Set F1PhasePt} (i : Fin 3) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) : AnalyticOnNhd ℂ (f1DY i u) U := fun q hq => by
  obtain ⟨p, r, hp⟩ := hu q hq
  exact ((ContinuousLinearMap.apply ℂ ℂ
    (Pi.single i (1 : ℂ), (0 : F1Coord))).comp_hasFPowerSeriesOnBall hp.fderiv).analyticAt

private lemma h2_f1DP_ana {U : Set F1PhasePt} (i : Fin 3) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) : AnalyticOnNhd ℂ (f1DP i u) U := fun q hq => by
  obtain ⟨p, r, hp⟩ := hu q hq
  exact ((ContinuousLinearMap.apply ℂ ℂ
    ((0 : F1Coord), Pi.single i (1 : ℂ))).comp_hasFPowerSeriesOnBall hp.fderiv).analyticAt

private lemma h2_f1DY_add {U : Set F1PhasePt} (i : Fin 3) {u v : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) (hv : AnalyticOnNhd ℂ v U) :
    Set.EqOn (f1DY i (fun w => u w + v w)) (fun w => f1DY i u w + f1DY i v w) U := fun q hq => by
  simp only [f1DY]
  rw [fderiv_fun_add (hu q hq).differentiableAt (hv q hq).differentiableAt]
  rfl

private lemma h2_f1DP_add {U : Set F1PhasePt} (i : Fin 3) {u v : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) (hv : AnalyticOnNhd ℂ v U) :
    Set.EqOn (f1DP i (fun w => u w + v w)) (fun w => f1DP i u w + f1DP i v w) U := fun q hq => by
  simp only [f1DP]
  rw [fderiv_fun_add (hu q hq).differentiableAt (hv q hq).differentiableAt]
  rfl

private lemma h2_f1DY_smul {U : Set F1PhasePt} (i : Fin 3) (c : ℂ) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1DY i (fun w => c * u w)) (fun w => c * f1DY i u w) U := fun q hq => by
  simp only [f1DY]
  rw [((hu q hq).differentiableAt.hasFDerivAt.const_mul c).fderiv]
  rfl

private lemma h2_f1DP_smul {U : Set F1PhasePt} (i : Fin 3) (c : ℂ) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1DP i (fun w => c * u w)) (fun w => c * f1DP i u w) U := fun q hq => by
  simp only [f1DP]
  rw [((hu q hq).differentiableAt.hasFDerivAt.const_mul c).fderiv]
  rfl

private lemma h2_iter_congr {U : Set F1PhasePt} {D : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hD : ∀ u v, Set.EqOn u v U → Set.EqOn (D u) (D v) U) :
    ∀ (n : ℕ) (u v : F1PhasePt → ℂ), Set.EqOn u v U → Set.EqOn (D^[n] u) (D^[n] v) U
  | 0, _, _, huv => huv
  | n + 1, u, v, huv => h2_iter_congr hD n (D u) (D v) (hD u v huv)

private lemma h2_iter_ana {U : Set F1PhasePt} {D : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hD : ∀ u, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ (D u) U) :
    ∀ (n : ℕ) (u : F1PhasePt → ℂ), AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ (D^[n] u) U
  | 0, _, hu => hu
  | n + 1, u, hu => h2_iter_ana hD n (D u) (hD u hu)

private lemma h2_iter_add {U : Set F1PhasePt} {D : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hDc : ∀ u v, Set.EqOn u v U → Set.EqOn (D u) (D v) U)
    (hDa : ∀ u, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ (D u) U)
    (hDadd : ∀ u v, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
      Set.EqOn (D (fun w => u w + v w)) (fun w => D u w + D v w) U)
    (n : ℕ) :
    ∀ (u v : F1PhasePt → ℂ), AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
      Set.EqOn (D^[n] (fun w => u w + v w)) (fun w => D^[n] u w + D^[n] v w) U := by
  induction n with
  | zero => intro u v _ _ _ _; rfl
  | succ n ih =>
    intro u v hu hv q hq
    simp only [Function.iterate_succ_apply]
    rw [h2_iter_congr hDc n _ _ (hDadd u v hu hv) hq,
      ih (D u) (D v) (hDa u hu) (hDa v hv) hq]

private lemma h2_iter_smul {U : Set F1PhasePt} (c : ℂ) {D : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hDc : ∀ u v, Set.EqOn u v U → Set.EqOn (D u) (D v) U)
    (hDa : ∀ u, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ (D u) U)
    (hDs : ∀ u, AnalyticOnNhd ℂ u U → Set.EqOn (D (fun w => c * u w)) (fun w => c * D u w) U)
    (n : ℕ) :
    ∀ (u : F1PhasePt → ℂ), AnalyticOnNhd ℂ u U →
      Set.EqOn (D^[n] (fun w => c * u w)) (fun w => c * D^[n] u w) U := by
  induction n with
  | zero => intro u _ _ _; rfl
  | succ n ih =>
    intro u hu q hq
    simp only [Function.iterate_succ_apply]
    rw [h2_iter_congr hDc n _ _ (hDs u hu) hq,
      ih (D u) (hDa u hu) hq]

private lemma h2_f1IterY_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1IterY α u) (f1IterY α v) U :=
  h2_iter_congr (fun _ _ h => h2_f1DY_congr hOpen 2 h) (α 2) _ _
    (h2_iter_congr (fun _ _ h => h2_f1DY_congr hOpen 1 h) (α 1) _ _
      (h2_iter_congr (fun _ _ h => h2_f1DY_congr hOpen 0 h) (α 0) u v huv))

private lemma h2_f1IterP_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1IterP α u) (f1IterP α v) U :=
  h2_iter_congr (fun _ _ h => h2_f1DP_congr hOpen 2 h) (α 2) _ _
    (h2_iter_congr (fun _ _ h => h2_f1DP_congr hOpen 1 h) (α 1) _ _
      (h2_iter_congr (fun _ _ h => h2_f1DP_congr hOpen 0 h) (α 0) u v huv))

private lemma h2_f1IterY_ana {U : Set F1PhasePt} (α : Fin 3 → ℕ) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) : AnalyticOnNhd ℂ (f1IterY α u) U :=
  h2_iter_ana (fun _ h => h2_f1DY_ana 2 h) (α 2) _
    (h2_iter_ana (fun _ h => h2_f1DY_ana 1 h) (α 1) _
      (h2_iter_ana (fun _ h => h2_f1DY_ana 0 h) (α 0) u hu))

private lemma h2_f1IterY_add {U : Set F1PhasePt} (hOpen : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) (hv : AnalyticOnNhd ℂ v U) :
    Set.EqOn (f1IterY α (fun w => u w + v w)) (fun w => f1IterY α u w + f1IterY α v w) U := by
  have h0 := h2_iter_add (fun _ _ h => h2_f1DY_congr hOpen 0 h) (fun _ h => h2_f1DY_ana 0 h)
    (fun _ _ ha hb => h2_f1DY_add 0 ha hb) (α 0) u v hu hv
  have hu0 := h2_iter_ana (fun _ h => h2_f1DY_ana 0 h) (α 0) u hu
  have hv0 := h2_iter_ana (fun _ h => h2_f1DY_ana 0 h) (α 0) v hv
  have h1 := h2_iter_add (fun _ _ h => h2_f1DY_congr hOpen 1 h) (fun _ h => h2_f1DY_ana 1 h)
    (fun _ _ ha hb => h2_f1DY_add 1 ha hb) (α 1) _ _ hu0 hv0
  have hu1 := h2_iter_ana (fun _ h => h2_f1DY_ana 1 h) (α 1) _ hu0
  have hv1 := h2_iter_ana (fun _ h => h2_f1DY_ana 1 h) (α 1) _ hv0
  have h2 := h2_iter_add (fun _ _ h => h2_f1DY_congr hOpen 2 h) (fun _ h => h2_f1DY_ana 2 h)
    (fun _ _ ha hb => h2_f1DY_add 2 ha hb) (α 2) _ _ hu1 hv1
  intro q hq
  simp only [f1IterY]
  have ha := h2_iter_congr (fun _ _ h => h2_f1DY_congr hOpen 1 h) (α 1) _ _ h0
  have hb := h2_iter_congr (fun _ _ h => h2_f1DY_congr hOpen 2 h) (α 2) _ _
    (fun w hw => (ha hw).trans (h1 hw))
  exact (hb hq).trans (h2 hq)

private lemma h2_f1IterP_add {U : Set F1PhasePt} (hOpen : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) (hv : AnalyticOnNhd ℂ v U) :
    Set.EqOn (f1IterP α (fun w => u w + v w)) (fun w => f1IterP α u w + f1IterP α v w) U := by
  have h0 := h2_iter_add (fun _ _ h => h2_f1DP_congr hOpen 0 h) (fun _ h => h2_f1DP_ana 0 h)
    (fun _ _ ha hb => h2_f1DP_add 0 ha hb) (α 0) u v hu hv
  have hu0 := h2_iter_ana (fun _ h => h2_f1DP_ana 0 h) (α 0) u hu
  have hv0 := h2_iter_ana (fun _ h => h2_f1DP_ana 0 h) (α 0) v hv
  have h1 := h2_iter_add (fun _ _ h => h2_f1DP_congr hOpen 1 h) (fun _ h => h2_f1DP_ana 1 h)
    (fun _ _ ha hb => h2_f1DP_add 1 ha hb) (α 1) _ _ hu0 hv0
  have hu1 := h2_iter_ana (fun _ h => h2_f1DP_ana 1 h) (α 1) _ hu0
  have hv1 := h2_iter_ana (fun _ h => h2_f1DP_ana 1 h) (α 1) _ hv0
  have h2 := h2_iter_add (fun _ _ h => h2_f1DP_congr hOpen 2 h) (fun _ h => h2_f1DP_ana 2 h)
    (fun _ _ ha hb => h2_f1DP_add 2 ha hb) (α 2) _ _ hu1 hv1
  intro q hq
  simp only [f1IterP]
  have ha := h2_iter_congr (fun _ _ h => h2_f1DP_congr hOpen 1 h) (α 1) _ _ h0
  have hb := h2_iter_congr (fun _ _ h => h2_f1DP_congr hOpen 2 h) (α 2) _ _
    (fun w hw => (ha hw).trans (h1 hw))
  exact (hb hq).trans (h2 hq)

private lemma h2_f1IterY_smul {U : Set F1PhasePt} (hOpen : IsOpen U) (c : ℂ) (α : Fin 3 → ℕ)
    {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1IterY α (fun w => c * u w)) (fun w => c * f1IterY α u w) U := by
  have h0 := h2_iter_smul c (fun _ _ h => h2_f1DY_congr hOpen 0 h) (fun _ h => h2_f1DY_ana 0 h)
    (fun _ ha => h2_f1DY_smul 0 c ha) (α 0) u hu
  have hu0 := h2_iter_ana (fun _ h => h2_f1DY_ana 0 h) (α 0) u hu
  have h1 := h2_iter_smul c (fun _ _ h => h2_f1DY_congr hOpen 1 h) (fun _ h => h2_f1DY_ana 1 h)
    (fun _ ha => h2_f1DY_smul 1 c ha) (α 1) _ hu0
  have hu1 := h2_iter_ana (fun _ h => h2_f1DY_ana 1 h) (α 1) _ hu0
  have h2 := h2_iter_smul c (fun _ _ h => h2_f1DY_congr hOpen 2 h) (fun _ h => h2_f1DY_ana 2 h)
    (fun _ ha => h2_f1DY_smul 2 c ha) (α 2) _ hu1
  intro q hq
  simp only [f1IterY]
  have ha := h2_iter_congr (fun _ _ h => h2_f1DY_congr hOpen 1 h) (α 1) _ _ h0
  have hb := h2_iter_congr (fun _ _ h => h2_f1DY_congr hOpen 2 h) (α 2) _ _
    (fun w hw => (ha hw).trans (h1 hw))
  exact (hb hq).trans (h2 hq)

private lemma h2_f1IterP_smul {U : Set F1PhasePt} (hOpen : IsOpen U) (c : ℂ) (α : Fin 3 → ℕ)
    {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1IterP α (fun w => c * u w)) (fun w => c * f1IterP α u w) U := by
  have h0 := h2_iter_smul c (fun _ _ h => h2_f1DP_congr hOpen 0 h) (fun _ h => h2_f1DP_ana 0 h)
    (fun _ ha => h2_f1DP_smul 0 c ha) (α 0) u hu
  have hu0 := h2_iter_ana (fun _ h => h2_f1DP_ana 0 h) (α 0) u hu
  have h1 := h2_iter_smul c (fun _ _ h => h2_f1DP_congr hOpen 1 h) (fun _ h => h2_f1DP_ana 1 h)
    (fun _ ha => h2_f1DP_smul 1 c ha) (α 1) _ hu0
  have hu1 := h2_iter_ana (fun _ h => h2_f1DP_ana 1 h) (α 1) _ hu0
  have h2 := h2_iter_smul c (fun _ _ h => h2_f1DP_congr hOpen 2 h) (fun _ h => h2_f1DP_ana 2 h)
    (fun _ ha => h2_f1DP_smul 2 c ha) (α 2) _ hu1
  intro q hq
  simp only [f1IterP]
  have ha := h2_iter_congr (fun _ _ h => h2_f1DP_congr hOpen 1 h) (α 1) _ _ h0
  have hb := h2_iter_congr (fun _ _ h => h2_f1DP_congr hOpen 2 h) (α 2) _ _
    (fun w hw => (ha hw).trans (h1 hw))
  exact (hb hq).trans (h2 hq)

private lemma h2_f1NegMom_ana {U : Set F1PhasePt} (hConic : f1IsConic U) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) : AnalyticOnNhd ℂ (f1NegMom u) U := fun q hq => by
  have hqneg : (q.1, -q.2) ∈ U := by
    have := hConic q hq (-1) (by norm_num); simpa using this
  have hlin : AnalyticAt ℂ (fun w : F1PhasePt => (w.1, -w.2)) q :=
    ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod
      (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))).analyticAt q
  change AnalyticAt ℂ (u ∘ fun w : F1PhasePt => (w.1, -w.2)) q
  exact AnalyticAt.comp (g := u) (f := fun w : F1PhasePt => (w.1, -w.2))
    (hu (q.1, -q.2) hqneg) hlin

private lemma h2_f1ZIsAnalytic_one {U : Set F1PhasePt} (hOpen : IsOpen U) (hConic : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ 0 := not_le.mpr hd
      simp [f1ZOne, f1OfDrop, hnot],
    hOpen, hConic, fun r => ⟨?_, ?_⟩, fun K _ _ => ?_⟩
  · have hpiece : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => if r = 0 then (1 : ℂ) else 0 := by
      funext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    rw [hpiece]; exact analyticOnNhd_const
  · intro q _ c _
    by_cases hr : r = 0
    · subst hr; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    · simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
  · refine ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩
    by_cases hr : r = 0
    · subst hr; simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    · simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]

private lemma h2_f1ZIsAnalytic_add {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZAdd P Q) := by
  refine ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
  · exact (hP.2.2.2.1 r).1.add (hQ.2.2.2.1 r).1
  · intro q hq c hc
    have h1 := (hP.2.2.2.1 r).2 q hq c hc
    have h2 := (hQ.2.2.2.1 r).2 q hq c hc
    simp only [f1Piece, f1ToDrop] at h1 h2
    simp only [f1Piece, f1ToDrop, f1ZAdd]
    rw [h1, h2, mul_add]
  · obtain ⟨MP, AP, hMP, hAP, hGP⟩ := hP.2.2.2.2 K hK hKU
    obtain ⟨MQ, AQ, hMQ, hAQ, hGQ⟩ := hQ.2.2.2.2 K hK hKU
    refine ⟨MP + MQ, max AP AQ, add_nonneg hMP hMQ, lt_of_lt_of_le hAP (le_max_left _ _),
      fun r q hq => ?_⟩
    have h1 : ‖P (m - r) q.1 q.2‖ ≤ MP * (max AP AQ) ^ r * (r.factorial : ℝ) := by
      refine le_trans (hGP r q hq) ?_; gcongr; exact le_max_left _ _
    have h2 : ‖Q (m - r) q.1 q.2‖ ≤ MQ * (max AP AQ) ^ r * (r.factorial : ℝ) := by
      refine le_trans (hGQ r q hq) ?_; gcongr; exact le_max_right _ _
    calc
      ‖f1ToDrop m (f1ZAdd P Q) r q.1 q.2‖
        = ‖P (m - r) q.1 q.2 + Q (m - r) q.1 q.2‖ := rfl
      _ ≤ ‖P (m - r) q.1 q.2‖ + ‖Q (m - r) q.1 q.2‖ := norm_add_le _ _
      _ ≤ (MP + MQ) * (max AP AQ) ^ r * (r.factorial : ℝ) := by linarith

private lemma h2_f1ZIsAnalytic_smul {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (c : ℂ)
    (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZSmul c P) := by
  refine ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
  · exact (analyticOnNhd_const (v := c)).mul (hP.2.2.2.1 r).1
  · intro q hq lam hlam
    have h1 := (hP.2.2.2.1 r).2 q hq lam hlam
    simp only [f1Piece, f1ToDrop] at h1
    simp only [f1Piece, f1ToDrop, f1ZSmul]
    rw [h1]; ring
  · obtain ⟨MP, AP, hMP, hAP, hGP⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨‖c‖ * MP, AP, mul_nonneg (norm_nonneg c) hMP, hAP, fun r q hq => ?_⟩
    simp only [f1ToDrop, f1ZSmul, norm_mul]
    calc
      ‖c‖ * ‖P (m - r) q.1 q.2‖ ≤ ‖c‖ * (MP * AP ^ r * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hGP r q hq) (norm_nonneg c)
      _ = ‖c‖ * MP * AP ^ r * (r.factorial : ℝ) := by ring

private lemma h2_f1ZIsAnalytic_sub {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZSub P Q) := by
  have h : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  rw [h]; exact h2_f1ZIsAnalytic_add hP (h2_f1ZIsAnalytic_smul (-1) hQ)

private lemma h2_f1ZIsAnalytic_shift_up {m m' : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hmm' : m ≤ m') (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m' U P := by
  refine ⟨fun d hd q hq => hP.1 d (lt_of_le_of_lt hmm' hd) q hq,
    hP.2.1, hP.2.2.1, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
  · by_cases hr : (m' - r : ℤ) ≤ m
    · set s : ℕ := (m - (m' - r)).toNat
      have hs : (m - s : ℤ) = m' - r := by omega
      have hpeq : f1Piece (f1ToDrop m' P) r = f1Piece (f1ToDrop m P) s := by
        funext q; simp only [f1Piece, f1ToDrop, hs]
      rw [hpeq]; exact (hP.2.2.2.1 s).1
    · have hgt : m < m' - r := lt_of_not_ge hr
      intro q hq
      have hev : f1Piece (f1ToDrop m' P) r =ᶠ[𝓝 q] fun _ => (0 : ℂ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hP.2.1.mem_nhds hq, fun w hw => hP.1 (m' - r) hgt w hw⟩
      exact analyticAt_const.congr hev.symm
  · intro q hq c hc
    by_cases hr : (m' - r : ℤ) ≤ m
    · set s : ℕ := (m - (m' - r)).toNat
      have hs : (m - s : ℤ) = m' - r := by omega
      have h1 := (hP.2.2.2.1 s).2 q hq c hc
      simp only [f1Piece, f1ToDrop, hs] at h1
      exact h1
    · have hgt : m < m' - r := lt_of_not_ge hr
      have hcq : (q.1, c • q.2) ∈ U := hP.2.2.1 q hq c hc
      simp only [f1Piece, f1ToDrop, hP.1 (m' - r) hgt _ hcq, hP.1 (m' - r) hgt q hq, mul_zero]
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨M, max A 1, hM, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun r q hq => ?_⟩
    by_cases hr : (m' - r : ℤ) ≤ m
    · set s : ℕ := (m - (m' - r)).toNat
      have hs : (m - s : ℤ) = m' - r := by omega
      have hsr : s ≤ r := by omega
      have h1 := hG s q hq
      simp only [f1ToDrop, hs] at h1
      have hA1 : 1 ≤ max A 1 := le_max_right _ _
      have hAA : A ≤ max A 1 := le_max_left _ _
      have hpow : A ^ s ≤ (max A 1) ^ r :=
        le_trans (pow_le_pow_left₀ (le_of_lt hA) hAA s) (pow_le_pow_right₀ hA1 hsr)
      have hfac : (s.factorial : ℝ) ≤ (r.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hsr
      calc
        ‖f1ToDrop m' P r q.1 q.2‖ = ‖P (m' - r) q.1 q.2‖ := rfl
        _ ≤ M * A ^ s * (s.factorial : ℝ) := h1
        _ ≤ M * (max A 1) ^ r * (r.factorial : ℝ) := by gcongr
    · have hgt : m < m' - r := lt_of_not_ge hr
      simp only [f1ToDrop, hP.1 (m' - r) hgt q (hKU hq), norm_zero]
      positivity

private lemma h2_f1ZIsAnalytic_drop_one {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hF : f1InFiltration (m - 1) U P) :
    f1ZIsAnalytic (m - 1) U P := by
  refine ⟨hF, hP.2.1, hP.2.2.1, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
  · have hsub : (m - 1 : ℤ) - (r : ℤ) = m - ((r + 1 : ℕ) : ℤ) := by omega
    have hpeq : f1Piece (f1ToDrop (m - 1) P) r = f1Piece (f1ToDrop m P) (r + 1) := by
      funext q; simp only [f1Piece, f1ToDrop, hsub]
    rw [hpeq]; exact (hP.2.2.2.1 (r + 1)).1
  · intro q hq c hc
    have hsub : (m - 1 : ℤ) - (r : ℤ) = m - ((r + 1 : ℕ) : ℤ) := by omega
    have h1 := (hP.2.2.2.1 (r + 1)).2 q hq c hc
    simp only [f1Piece, f1ToDrop] at h1 ⊢
    rw [hsub]; exact h1
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨2 * M * A, 2 * A, by positivity, by positivity, fun r q hq => ?_⟩
    have hsub : (m - 1 : ℤ) - (r : ℤ) = m - ((r + 1 : ℕ) : ℤ) := by omega
    have h1 := hG (r + 1) q hq
    simp only [f1ToDrop] at h1 ⊢
    rw [hsub]
    have hpow2 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
      have hnat : ∀ n : ℕ, n + 1 ≤ 2 ^ (n + 1) := fun n => by
        induction n with
        | zero => norm_num
        | succ k ih =>
          have h1le : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
          have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ]; ring
          linarith
      exact_mod_cast hnat r
    have hfac : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    calc
      ‖P (m - ((r + 1 : ℕ) : ℤ)) q.1 q.2‖
        ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := h1
      _ = M * A ^ (r + 1) * (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) := by rw [hfac]
      _ ≤ M * A ^ (r + 1) * ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) := by gcongr
      _ = (2 * M * A) * (2 * A) ^ r * (r.factorial : ℝ) := by
          rw [mul_pow, pow_succ A, pow_succ (2 : ℝ)]; ring

private lemma h2_f1ZProd_congr_left {m n : ℤ} {U : Set F1PhasePt} {P1 P2 Q : F1ZSym}
    (hOpen : IsOpen U) (hP : f1ZEqOn U P1 P2) :
    f1ZEqOn U (f1ZProd m n P1 Q) (f1ZProd m n P2 Q) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun a0 _ => ?_
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
    have hEq : Set.EqOn (f1Piece (f1ToDrop m P1) r) (f1Piece (f1ToDrop m P2) r) U :=
      fun w hw => hP (m - r) w hw
    rw [h2_f1IterP_congr hOpen α hEq hq]
  · rfl

private lemma h2_f1ZProd_congr_right {m n : ℤ} {U : Set F1PhasePt} {P Q1 Q2 : F1ZSym}
    (hOpen : IsOpen U) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P Q1) (f1ZProd m n P Q2) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun a0 _ => ?_
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
    have hEq : Set.EqOn (f1Piece (f1ToDrop n Q1) s) (f1Piece (f1ToDrop n Q2) s) U :=
      fun w hw => hQ (n - s) w hw
    rw [h2_f1IterY_congr hOpen α hEq hq]
  · rfl

private lemma h2_f1ZAdjoint_congr {m : ℤ} {U : Set F1PhasePt}
    (hOpen : IsOpen U) (hConic : f1IsConic U) {P1 P2 : F1ZSym} (hP : f1ZEqOn U P1 P2) :
    f1ZEqOn U (f1ZAdjoint m P1) (f1ZAdjoint m P2) := by
  intro d q hq
  simp only [f1ZAdjoint, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropAdjoint, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun a0 _ => ?_
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m - d).toNat - r - a0 - a1]
    have hEq : Set.EqOn (f1NegMom (f1Piece (f1ToDrop m P1) r))
        (f1NegMom (f1Piece (f1ToDrop m P2) r)) U := fun w hw => by
      have hwneg : (w.1, -w.2) ∈ U := by
        have := hConic w hw (-1) (by norm_num); simpa using this
      exact hP (m - r) (w.1, -w.2) hwneg
    rw [h2_f1IterP_congr hOpen α (h2_f1IterY_congr hOpen α hEq) hq]
  · rfl

private lemma h2_f1ZAdjoint_add {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZEqOn U (f1ZAdjoint m (f1ZAdd P Q)) (f1ZAdd (f1ZAdjoint m P) (f1ZAdjoint m Q)) := by
  intro d q hq
  simp only [f1ZAdjoint, f1OfDrop, f1ZAdd]
  split_ifs with hd
  · simp only [f1DropAdjoint, f1MultiSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m - d).toNat - r - a0 - a1]
    have hu := h2_f1NegMom_ana hP.2.2.1 (hP.2.2.2.1 r).1
    have hv := h2_f1NegMom_ana hP.2.2.1 (hQ.2.2.2.1 r).1
    have hneg_add : f1NegMom (f1Piece (f1ToDrop m (f1ZAdd P Q)) r) =
        fun w => f1NegMom (f1Piece (f1ToDrop m P) r) w + f1NegMom (f1Piece (f1ToDrop m Q) r) w := rfl
    rw [hneg_add]
    have hY := h2_f1IterY_add hP.2.1 α hu hv
    rw [h2_f1IterP_congr hP.2.1 α hY hq,
      h2_f1IterP_add hP.2.1 α (h2_f1IterY_ana α hu) (h2_f1IterY_ana α hv) hq, mul_add]
  · simp

private lemma h2_f1ZAdjoint_smul {m : ℤ} {U : Set F1PhasePt} (c : ℂ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZAdjoint m (f1ZSmul c P)) (f1ZSmul c (f1ZAdjoint m P)) := by
  intro d q hq
  simp only [f1ZAdjoint, f1OfDrop, f1ZSmul]
  split_ifs with hd
  · simp only [f1DropAdjoint, f1MultiSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun a0 _ => ?_
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m - d).toNat - r - a0 - a1]
    have hu := h2_f1NegMom_ana hP.2.2.1 (hP.2.2.2.1 r).1
    have hneg_s : f1NegMom (f1Piece (f1ToDrop m (f1ZSmul c P)) r) =
        fun w => c * f1NegMom (f1Piece (f1ToDrop m P) r) w := rfl
    rw [hneg_s]
    have hY := h2_f1IterY_smul hP.2.1 c α hu
    rw [h2_f1IterP_congr hP.2.1 α hY hq, h2_f1IterP_smul hP.2.1 c α (h2_f1IterY_ana α hu) hq]
    ring
  · simp

private lemma h2_f1ZProd_add_left {m n : ℤ} {U : Set F1PhasePt} {P1 P2 Q : F1ZSym}
    (hP1 : f1ZIsAnalytic m U P1) (hP2 : f1ZIsAnalytic m U P2) :
    f1ZEqOn U (f1ZProd m n (f1ZAdd P1 P2) Q) (f1ZAdd (f1ZProd m n P1 Q) (f1ZProd m n P2 Q)) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop, f1ZAdd]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
    have hpiece : f1Piece (f1ToDrop m (f1ZAdd P1 P2)) r =
        fun w => f1Piece (f1ToDrop m P1) r w + f1Piece (f1ToDrop m P2) r w := rfl
    rw [hpiece, h2_f1IterP_add hP1.2.1 α (hP1.2.2.2.1 r).1 (hP2.2.2.2.1 r).1 hq]; ring
  · simp

private lemma h2_f1ZProd_add_right {m n : ℤ} {U : Set F1PhasePt} {P Q1 Q2 : F1ZSym}
    (hQ1 : f1ZIsAnalytic n U Q1) (hQ2 : f1ZIsAnalytic n U Q2) :
    f1ZEqOn U (f1ZProd m n P (f1ZAdd Q1 Q2)) (f1ZAdd (f1ZProd m n P Q1) (f1ZProd m n P Q2)) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop, f1ZAdd]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
    have hpiece : f1Piece (f1ToDrop n (f1ZAdd Q1 Q2)) s =
        fun w => f1Piece (f1ToDrop n Q1) s w + f1Piece (f1ToDrop n Q2) s w := rfl
    rw [hpiece, h2_f1IterY_add hQ1.2.1 α (hQ1.2.2.2.1 s).1 (hQ2.2.2.2.1 s).1 hq]; ring
  · simp

private lemma h2_f1ZProd_smul_left {m n : ℤ} {U : Set F1PhasePt} (c : ℂ) {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd m n (f1ZSmul c P) Q) (f1ZSmul c (f1ZProd m n P Q)) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop, f1ZSmul]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun a0 _ => ?_
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
    have hpiece : f1Piece (f1ToDrop m (f1ZSmul c P)) r =
        fun w => c * f1Piece (f1ToDrop m P) r w := rfl
    rw [hpiece, h2_f1IterP_smul hP.2.1 c α (hP.2.2.2.1 r).1 hq]; ring
  · simp

private lemma h2_f1ZProd_smul_right {m n : ℤ} {U : Set F1PhasePt} (c : ℂ) {P Q : F1ZSym}
    (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZProd m n P (f1ZSmul c Q)) (f1ZSmul c (f1ZProd m n P Q)) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop, f1ZSmul]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun a0 _ => ?_
    refine Finset.sum_congr rfl fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
    have hpiece : f1Piece (f1ToDrop n (f1ZSmul c Q)) s =
        fun w => c * f1Piece (f1ToDrop n Q) s w := rfl
    rw [hpiece, h2_f1IterY_smul hQ.2.1 c α (hQ.2.2.2.1 s).1 hq]; ring
  · simp

private lemma h2_f1ZProd_zero_left {m n : ℤ} {U : Set F1PhasePt} (Q : F1ZSym)
    (hOpen : IsOpen U) (hConic : f1IsConic U) :
    f1ZEqOn U (f1ZProd m n f1ZZero Q) f1ZZero := by
  have hz : f1ZIsAnalytic m U f1ZZero :=
    ⟨fun _ _ _ _ => rfl, hOpen, hConic,
      fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩,
      fun _ _ _ => ⟨0, 1, le_refl _, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩
  have h0 : f1ZZero = f1ZSmul 0 f1ZZero := by funext d y p; simp [f1ZZero, f1ZSmul]
  intro d q hq
  rw [h0, h2_f1ZProd_smul_left 0 hz d q hq]; simp [f1ZSmul, f1ZZero]

private lemma h2_f1ZProd_zero_right {m n : ℤ} {U : Set F1PhasePt} (P : F1ZSym)
    (hOpen : IsOpen U) (hConic : f1IsConic U) :
    f1ZEqOn U (f1ZProd m n P f1ZZero) f1ZZero := by
  have hz : f1ZIsAnalytic n U f1ZZero :=
    ⟨fun _ _ _ _ => rfl, hOpen, hConic,
      fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩,
      fun _ _ _ => ⟨0, 1, le_refl _, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩
  have h0 : f1ZZero = f1ZSmul 0 f1ZZero := by funext d y p; simp [f1ZZero, f1ZSmul]
  intro d q hq
  rw [h0, h2_f1ZProd_smul_right 0 hz d q hq]; simp [f1ZSmul, f1ZZero]

private lemma h2_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m n : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  have hd := (hF1.1 U m n m (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop m P) hP.2 hQ.2 hP.2).2.2.2
  refine ⟨fun d hd' q _ => by
      have hnot : ¬ d ≤ m + n := not_le.mpr hd'
      simp [f1ZProd, f1OfDrop, hnot],
    hd.1, hd.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · simp only [f1ZProd, h2_f1ToDrop_ofDrop]
    exact hd.2.2.1 r
  · simp only [f1ZProd, h2_f1ToDrop_ofDrop]
    exact hd.2.2.2 K hK hKU

private lemma h2_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  have hd := (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).1
  refine ⟨fun d hd' q _ => by
      have hnot : ¬ d ≤ m := not_le.mpr hd'
      simp [f1ZAdjoint, f1OfDrop, hnot],
    hd.1, hd.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · simp only [f1ZAdjoint, h2_f1ToDrop_ofDrop]
    exact hd.2.2.1 r
  · simp only [f1ZAdjoint, h2_f1ToDrop_ofDrop]
    exact hd.2.2.2 K hK hKU

private lemma h2_f1ZProd_one_left (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop, zero_add]
  split_ifs with hd
  · rw [show f1ToDrop 0 f1ZOne = f1DropOne from h2_f1ToDrop_ofDrop 0 f1DropOne,
      (hF1.1 U m m m (f1ToDrop m P) (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2 hP.2).1
        (m - d).toNat q hq]
    have heq : m - ((m - d).toNat : ℤ) = d := by omega
    simp only [f1ToDrop, heq]
  · exact (hP.1 d (lt_of_not_ge hd) q hq).symm

private lemma h2_f1ZProd_one_right (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd m 0 P f1ZOne) P := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop, add_zero]
  split_ifs with hd
  · rw [show f1ToDrop 0 f1ZOne = f1DropOne from h2_f1ToDrop_ofDrop 0 f1DropOne,
      (hF1.1 U m m m (f1ToDrop m P) (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2 hP.2).2.1
        (m - d).toNat q hq]
    have heq : m - ((m - d).toNat : ℤ) = d := by omega
    simp only [f1ToDrop, heq]
  · exact (hP.1 d (lt_of_not_ge hd) q hq).symm

private lemma h2_f1ZProd_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m n l : ℤ} {U : Set F1PhasePt} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop, add_assoc, h2_f1ToDrop_ofDrop]
  split_ifs with hd
  · exact (hF1.1 U m n l (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop l R) hP.2 hQ.2 hR.2).2.2.1
      (m + (n + l) - d).toNat q hq
  · rfl

private lemma h2_f1ZAdjoint_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m n : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  intro d q hq
  simp only [f1ZAdjoint, f1ZProd, f1OfDrop, add_comm n m, h2_f1ToDrop_ofDrop]
  split_ifs with hd
  · exact (hF1.2.2.1 U m n (f1ToDrop m P) (f1ToDrop n Q) hP.2 hQ.2).2.2.2.1
      (m + n - d).toNat q hq
  · rfl

private lemma h2_f1ZAdjoint_invol (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZAdjoint m (f1ZAdjoint m P)) P := by
  intro d q hq
  simp only [f1ZAdjoint, f1OfDrop, h2_f1ToDrop_ofDrop]
  split_ifs with hd
  · rw [(hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).2.2.1 (m - d).toNat q hq]
    have heq : m - ((m - d).toNat : ℤ) = d := by omega
    simp only [f1ToDrop, heq]
  · exact (hP.1 d (lt_of_not_ge hd) q hq).symm

private lemma h2_f1ZProd_principal (m n : ℤ) (P Q : F1ZSym) (q : F1PhasePt) :
    f1Principal (m + n) (f1ZProd m n P Q) q = f1Principal m P q * f1Principal n Q q := by
  simp [f1Principal, f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact,
    f1IterP, f1IterY, f1Piece, f1ToDrop]

private lemma h2_f1ZAdjoint_principal (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) {q : F1PhasePt}
    (hq : q ∈ U) :
    f1Principal m (f1ZAdjoint m P) q = (-1 : ℂ) ^ m * f1Principal m P q := by
  have h0 := (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).2.2.2.2.1 q hq
  simpa [f1Principal, f1ZAdjoint, f1OfDrop, f1ToDrop] using h0

private lemma h2_f1LocalOpMap_sub {Dsrc Dtgt : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap Dsrc Dtgt φ E) (P Q : F1ZSym) :
    f1ZEqOn Dtgt (φ (f1ZSub P Q)) (f1ZSub (φ P) (φ Q)) := by
  have hsub : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  intro d q hq
  rw [hsub, hφ.2.2.1 P (f1ZSmul (-1) Q) d q hq]
  simp only [f1ZAdd, f1ZSub]
  rw [hφ.2.2.2.1 (-1) Q d q hq]
  simp [f1ZSmul, sub_eq_add_neg]

private lemma h2_f1LocalOpMap_zero {Dsrc Dtgt : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap Dsrc Dtgt φ E) :
    f1ZEqOn Dtgt (φ f1ZZero) f1ZZero := by
  have hz : f1ZZero = f1ZSmul 0 f1ZZero := by funext d y p; simp [f1ZZero, f1ZSmul]
  intro d q hq
  rw [hz, hφ.2.2.2.1 0 f1ZZero d q hq]
  simp [f1ZSmul, f1ZZero]

private lemma h2_f1LocalOpMap_comm {Dsrc Dtgt : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap Dsrc Dtgt φ E) {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m Dsrc P) (hQ : f1ZIsAnalytic n Dsrc Q) :
    f1ZEqOn Dtgt (φ (f1ZComm m n P Q)) (f1ZComm m n (φ P) (φ Q)) := by
  intro d q hq
  simp only [f1ZComm]
  rw [h2_f1LocalOpMap_sub hφ _ _ d q hq]
  simp only [f1ZSub]
  rw [hφ.2.2.2.2.2.1 m n P Q hP hQ d q hq, hφ.2.2.2.2.2.1 n m Q P hQ hP d q hq]


/-! ### Shared Contact Translation, Matrix, and Radial Integral Helpers -/

private def h2ContactTransPhaseLin (a : H2ContactPt) : F1PhasePt →L[ℂ] F1PhasePt :=
  ({ toFun := fun q =>
       (![q.1 0 - (a.2.2 0 * q.1 1 + a.2.2 1 * q.1 2), q.1 1, q.1 2],
        ![q.2 0, q.2 1 + a.2.2 0 * q.2 0, q.2 2 + a.2.2 1 * q.2 0])
     map_add' := fun q r => by
       apply Prod.ext <;> (funext i; fin_cases i <;> simp <;> ring)
     map_smul' := fun c q => by
       apply Prod.ext <;> (funext i; fin_cases i <;> simp <;> ring) } :
    F1PhasePt →ₗ[ℂ] F1PhasePt).toContinuousLinearMap


private lemma h2ContactTransPhase_eq_lin_add (a : H2ContactPt) (q : F1PhasePt) :
    h2ContactTransPhase a q = h2ContactTransPhaseLin a q + (![a.1, a.2.1 0, a.2.1 1], 0) := by
  apply Prod.ext
  · funext i; fin_cases i
    · change q.1 0 + a.1 - (a.2.2 0 * q.1 1 + a.2.2 1 * q.1 2) =
        (q.1 0 - (a.2.2 0 * q.1 1 + a.2.2 1 * q.1 2)) + a.1
      ring
    · rfl
    · rfl
  · funext i; fin_cases i <;> simp [h2ContactTransPhase, h2ContactTransPhaseLin]


private lemma h2_contactTransPhase_chain_DY (a : H2ContactPt) {U : Set F1PhasePt}
    {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) {q : F1PhasePt}
    (hq : h2ContactTransPhase a q ∈ U) :
    f1DY 0 (fun w => u (h2ContactTransPhase a w)) q = f1DY 0 u (h2ContactTransPhase a q) ∧
    f1DY 1 (fun w => u (h2ContactTransPhase a w)) q =
      f1DY 1 u (h2ContactTransPhase a q) + (-a.2.2 0) * f1DY 0 u (h2ContactTransPhase a q) ∧
    f1DY 2 (fun w => u (h2ContactTransPhase a w)) q =
      f1DY 2 u (h2ContactTransPhase a q) + (-a.2.2 1) * f1DY 0 u (h2ContactTransPhase a q) := by
  have hPhi : HasFDerivAt (h2ContactTransPhase a) (h2ContactTransPhaseLin a) q := by
    have heq : h2ContactTransPhase a =
        fun w => h2ContactTransPhaseLin a w + (![a.1, a.2.1 0, a.2.1 1], 0) :=
      funext (h2ContactTransPhase_eq_lin_add a)
    rw [heq]; exact (h2ContactTransPhaseLin a).hasFDerivAt.add_const _
  have hcomp : HasFDerivAt (fun w => u (h2ContactTransPhase a w))
      ((fderiv ℂ u (h2ContactTransPhase a q)).comp (h2ContactTransPhaseLin a)) q :=
    (hu _ hq).differentiableAt.hasFDerivAt.comp q hPhi
  refine ⟨?_, ?_, ?_⟩
  · simp only [f1DY, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    congr 1; apply Prod.ext <;> (funext i; fin_cases i <;> simp [h2ContactTransPhaseLin])
  · simp only [f1DY, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hv : h2ContactTransPhaseLin a (Pi.single 1 (1 : ℂ), 0) =
        (Pi.single 1 (1 : ℂ), 0) + (-a.2.2 0) • (Pi.single 0 (1 : ℂ), 0) := by
      apply Prod.ext <;> (funext i; fin_cases i <;> simp [h2ContactTransPhaseLin])
    rw [hv, map_add, map_smul, smul_eq_mul]
  · simp only [f1DY, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hv : h2ContactTransPhaseLin a (Pi.single 2 (1 : ℂ), 0) =
        (Pi.single 2 (1 : ℂ), 0) + (-a.2.2 1) • (Pi.single 0 (1 : ℂ), 0) := by
      apply Prod.ext <;> (funext i; fin_cases i <;> simp [h2ContactTransPhaseLin])
    rw [hv, map_add, map_smul, smul_eq_mul]

private lemma h2_contactTransPhase_chain_DP (a : H2ContactPt) {U : Set F1PhasePt}
    {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) {q : F1PhasePt}
    (hq : h2ContactTransPhase a q ∈ U) :
    f1DP 0 (fun w => u (h2ContactTransPhase a w)) q =
      f1DP 0 u (h2ContactTransPhase a q) +
        (a.2.2 0 * f1DP 1 u (h2ContactTransPhase a q) +
         a.2.2 1 * f1DP 2 u (h2ContactTransPhase a q)) ∧
    f1DP 1 (fun w => u (h2ContactTransPhase a w)) q = f1DP 1 u (h2ContactTransPhase a q) ∧
    f1DP 2 (fun w => u (h2ContactTransPhase a w)) q = f1DP 2 u (h2ContactTransPhase a q) := by
  have hPhi : HasFDerivAt (h2ContactTransPhase a) (h2ContactTransPhaseLin a) q := by
    have heq : h2ContactTransPhase a =
        fun w => h2ContactTransPhaseLin a w + (![a.1, a.2.1 0, a.2.1 1], 0) :=
      funext (h2ContactTransPhase_eq_lin_add a)
    rw [heq]; exact (h2ContactTransPhaseLin a).hasFDerivAt.add_const _
  have hcomp : HasFDerivAt (fun w => u (h2ContactTransPhase a w))
      ((fderiv ℂ u (h2ContactTransPhase a q)).comp (h2ContactTransPhaseLin a)) q :=
    (hu _ hq).differentiableAt.hasFDerivAt.comp q hPhi
  refine ⟨?_, ?_, ?_⟩
  · simp only [f1DP, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hv : h2ContactTransPhaseLin a (0, Pi.single 0 (1 : ℂ)) =
        (0, Pi.single 0 (1 : ℂ)) +
          (a.2.2 0 • ((0 : F1Coord), Pi.single 1 (1 : ℂ)) +
           a.2.2 1 • ((0 : F1Coord), Pi.single 2 (1 : ℂ))) := by
      apply Prod.ext <;> (funext i; fin_cases i <;> simp [h2ContactTransPhaseLin])
    rw [hv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  · simp only [f1DP, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    congr 1; apply Prod.ext <;> (funext i; fin_cases i <;> simp [h2ContactTransPhaseLin])
  · simp only [f1DP, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    congr 1; apply Prod.ext <;> (funext i; fin_cases i <;> simp [h2ContactTransPhaseLin])


private lemma h2_fromSymp_toSymp (qp : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    h2FromSymp (h2ToSymp qp) = qp := by
  apply Prod.ext <;> (funext i; fin_cases i <;> rfl)

private lemma h2_toSymp_fromSymp (u : Fin 4 → ℂ) :
    h2ToSymp (h2FromSymp u) = u := by
  funext i; fin_cases i <;> rfl


private lemma h2_mat_det_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → Matrix (Fin 4) (Fin 4) ℂ} {a : E}
    (hF : ∀ i j : Fin 4, AnalyticAt ℂ (fun x => F x i j) a) :
    AnalyticAt ℂ (fun x => (F x).det) a := by
  have heq : (fun x => (F x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 4, F x (σ i) i := by
    funext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine h2_analyticAt_sum _ _ _ fun σ _ => analyticAt_const.mul ?_
  have hprod : ∀ (s : Finset (Fin 4)), AnalyticAt ℂ (fun x => ∏ i ∈ s, F x (σ i) i) a := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using analyticAt_const
    | @insert i s hi ih =>
      have : (fun x => ∏ j ∈ insert i s, F x (σ j) j) =
          fun x => F x (σ i) i * ∏ j ∈ s, F x (σ j) j := by
        funext x; exact Finset.prod_insert hi
      rw [this]; exact (hF (σ i) i).mul ih
  exact hprod Finset.univ

private lemma h2_mat_inv_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
  refine ((h2_mat_det_analytic hF).inv hdet).mul (h2_mat_det_analytic fun r c => ?_)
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


private def h2SegIntCLM (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] :
    C(AnalyticRadialLift.Segment, F) →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun h => ∫ t in (0 : ℝ)..1, h (Set.projIcc (0 : ℝ) 1 zero_le_one t)
      map_add' := fun h1 h2 => by
        have hc1 : Continuous (fun t : ℝ => h1 (Set.projIcc (0 : ℝ) 1 zero_le_one t)) :=
          h1.continuous.comp continuous_projIcc
        have hc2 : Continuous (fun t : ℝ => h2 (Set.projIcc (0 : ℝ) 1 zero_le_one t)) :=
          h2.continuous.comp continuous_projIcc
        exact intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)
      map_smul' := fun c h => by
        exact intervalIntegral.integral_smul c (fun t : ℝ => h (Set.projIcc (0 : ℝ) 1 zero_le_one t)) }
    1
    (fun h => by
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖h (Set.projIcc (0 : ℝ) 1 zero_le_one t)‖ ≤ ‖h‖ :=
        fun t _ => ContinuousMap.norm_coe_le_norm h _
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      simpa using h1)

private lemma h2_analytic_div_s_gen {X F : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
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
      AnalyticAt.comp (g := fun q : ℂ × X => fderiv ℂ f q (1, 0)) (f := swapL) (hD1_ana (0, p.2) ⟨by simp [hS], hp.2⟩) (swapL.analyticAt (p.2, 0))
    obtain ⟨radial, hrad_ana, hrad_eq⟩ := AnalyticRadialLift.exists_radial_lift A p.2 hA_ana
    have hcomp_ana : AnalyticAt ℂ (fun q : ℂ × X => h2SegIntCLM F (radial (swapR q))) (0, p.2) :=
      ((h2SegIntCLM F).analyticAt _).comp (AnalyticAt.comp (g := radial) (f := swapR) hrad_ana (swapR.analyticAt (0, p.2)))
    have hEq : g =ᶠ[𝓝 ((0 : ℂ), p.2)] fun q : ℂ × X => h2SegIntCLM F (radial (swapR q)) := by
      filter_upwards [(swapR.continuous.continuousAt (x := ((0 : ℂ), p.2))).eventually hrad_eq] with q hq
      change ∫ t in (0 : ℝ)..1, fderiv ℂ f (((t : ℝ) : ℂ) * q.1, q.2) (1, 0) =
        ∫ t in (0 : ℝ)..1, radial (swapR q) (Set.projIcc (0 : ℝ) 1 zero_le_one t)
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using ht
      rw [hq (Set.projIcc (0 : ℝ) 1 zero_le_one t)]; simp [A, swapR, Set.projIcc_of_mem zero_le_one ht']
    exact hcomp_ana.congr hEq.symm


private lemma h2_radial_int_analytic {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {R : ℝ} {U : Set X} {g : ℂ × X → ℂ} (hOU : IsOpen U)
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) R ×ˢ U)) :
    AnalyticOnNhd ℂ (fun p : ℂ × X => ∫ s in (0 : ℝ)..1, g ((s : ℂ) * p.1, p.2))
      (Metric.ball (0 : ℂ) R ×ˢ U) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  let swapL : X × ℂ →L[ℂ] ℂ × X := (ContinuousLinearMap.snd ℂ X ℂ).prod (ContinuousLinearMap.fst ℂ X ℂ)
  let A : X × ℂ → ℂ := fun y => g (y.2, y.1)
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ (ser : FormalMultilinearSeries ℂ (X × ℂ) ℂ) (r : ENNReal) (δ : ℝ),
      0 < δ ∧ ENNReal.ofReal δ ≤ r ∧ HasFPowerSeriesOnBall A ser (x₀, (u : ℂ) * t₀) r := fun u hu => by
    have hA_u : AnalyticAt ℂ A (x₀, (u : ℂ) * t₀) :=
      AnalyticAt.comp (g := g) (f := swapL)
        (hg ((u : ℂ) * t₀, x₀) ⟨ComplexAnalyticPrimitive.linear_scale_mem_ball R t₀ ht₀ u hu, hx₀⟩) (swapL.analyticAt _)
    rcases hA_u with ⟨ser, r, hser⟩
    by_cases htop : r = ⊤
    · exact ⟨ser, r, 1, zero_lt_one, htop ▸ le_top, hser⟩
    · exact ⟨ser, r, r.toReal, ENNReal.toReal_pos hser.r_pos.ne' htop, (ENNReal.ofReal_toReal htop).le, hser⟩
  choose ser r δ hδ_pos hδ_le hser using hpt
  obtain ⟨sfin, hsfin⟩ := isCompact_Icc.elim_finite_subcover
    (fun u : Set.Icc (0 : ℝ) 1 => Metric.ball u.1 (δ u.1 u.2 / (2 * (‖t₀‖ + 1))))
    (fun _ => Metric.isOpen_ball) (fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (by have := hδ_pos u hu; positivity)⟩)
  have hsne : sfin.Nonempty := by
    have hm := hsfin (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1); simp only [Set.mem_iUnion] at hm
    obtain ⟨a, ha, _⟩ := hm; exact ⟨a, ha⟩
  let η : ℝ := sfin.inf' hsne (fun a => δ a.1 a.2 / (2 * (‖t₀‖ + 1)))
  have hη_pos : 0 < η := (Finset.lt_inf'_iff hsne).mpr fun a _ => by have := hδ_pos a.1 a.2; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt η⁻¹
  let N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_inv : 1 / (N : ℝ) < η := by
    rw [one_div]; exact (inv_lt_comm₀ hN_pos hη_pos).mpr (hn.trans (by exact_mod_cast Nat.lt_succ_self n : (n : ℝ) < (N : ℝ)))
  have hpiece : ∀ k ∈ Finset.range N,
      AnalyticAt ℂ (fun p : ℂ × X => ∫ s in (0 : ℝ)..1, g ((((k : ℝ) / (N : ℝ) + s / (N : ℝ) : ℝ) : ℂ) * p.1, p.2)) (t₀, x₀) := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hak_mem : (k : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hk_lt.le)⟩
    have hm := hsfin hak_mem; simp only [Set.mem_iUnion] at hm
    obtain ⟨a, ha_sfin, ha_ball⟩ := hm
    have hη_le : η ≤ δ a.1 a.2 / (2 * (‖t₀‖ + 1)) := Finset.inf'_le _ ha_sfin
    let c_k : C(AnalyticRadialLift.Segment, ℂ) :=
      ⟨fun s => ((((k : ℝ) / (N : ℝ) + (s : ℝ) / (N : ℝ) : ℝ) : ℂ)),
        Complex.continuous_ofReal.comp (continuous_const.add (continuous_subtype_val.div_const (N : ℝ)))⟩
    let γ_k : ℂ →L[ℂ] C(AnalyticRadialLift.Segment, ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight c_k
    let Φ_k : ℂ × X →L[ℂ] X × C(AnalyticRadialLift.Segment, ℂ) :=
      (ContinuousLinearMap.snd ℂ ℂ X).prod (γ_k.comp (ContinuousLinearMap.fst ℂ ℂ X))
    let center : X × C(AnalyticRadialLift.Segment, ℂ) := (x₀, ContinuousMap.const AnalyticRadialLift.Segment ((a.1 : ℂ) * t₀))
    let N_a : X × C(AnalyticRadialLift.Segment, ℂ) → C(AnalyticRadialLift.Segment, ℂ) :=
      fun y => (AnalyticPathComposition.liftSeries (ser a.1 a.2)).sum (y - center)
    have hdist_lt : ‖Φ_k (t₀, x₀) - center‖ < δ a.1 a.2 := by
      have ha_abs : |(k : ℝ) / (N : ℝ) - a.1| < δ a.1 a.2 / (2 * (‖t₀‖ + 1)) := by
        simpa [Metric.mem_ball, Real.dist_eq] using ha_ball
      let B : ℝ := (|(k : ℝ) / (N : ℝ) - a.1| + 1 / (N : ℝ)) * ‖t₀‖
      have hB_lt : B < δ a.1 a.2 := by
        have hpos1 : 0 < ‖t₀‖ + 1 := by positivity
        have hsum_lt : |(k : ℝ) / (N : ℝ) - a.1| + 1 / (N : ℝ) < δ a.1 a.2 / (‖t₀‖ + 1) := by
          have : δ a.1 a.2 / (2 * (‖t₀‖ + 1)) + δ a.1 a.2 / (2 * (‖t₀‖ + 1)) = δ a.1 a.2 / (‖t₀‖ + 1) := by
            field_simp [hpos1.ne']; ring
          linarith
        calc B ≤ (|(k : ℝ) / (N : ℝ) - a.1| + 1 / (N : ℝ)) * (‖t₀‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ < (δ a.1 a.2 / (‖t₀‖ + 1)) * (‖t₀‖ + 1) := mul_lt_mul_of_pos_right hsum_lt hpos1
          _ = δ a.1 a.2 := div_mul_cancel₀ _ hpos1.ne'
      have h2_le : ‖γ_k t₀ - ContinuousMap.const AnalyticRadialLift.Segment ((a.1 : ℂ) * t₀)‖ ≤ B := by
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s => ?_
        change ‖t₀ * ((((k : ℝ) / (N : ℝ) + (s : ℝ) / (N : ℝ) : ℝ) : ℂ)) - (a.1 : ℂ) * t₀‖ ≤ B
        rw [show t₀ * ((((k : ℝ) / (N : ℝ) + (s : ℝ) / (N : ℝ) : ℝ) : ℂ)) - (a.1 : ℂ) * t₀ =
            ((((k : ℝ) / (N : ℝ) - a.1 + (s : ℝ) / (N : ℝ) : ℝ) : ℂ)) * t₀ by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg t₀)
        have hs_le : |(s : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
          rw [abs_of_nonneg (div_nonneg s.2.1 hN_pos.le)]; exact div_le_div_of_nonneg_right s.2.2 hN_pos.le
        exact (abs_add_le _ _).trans (add_le_add le_rfl hs_le)
      change max ‖x₀ - x₀‖ ‖γ_k t₀ - ContinuousMap.const AnalyticRadialLift.Segment ((a.1 : ℂ) * t₀)‖ < δ a.1 a.2
      rw [sub_self, norm_zero]; exact max_lt (hδ_pos a.1 a.2) (h2_le.trans_lt hB_lt)
    have hy_mem : Φ_k (t₀, x₀) - center ∈ Metric.eball (0 : X × C(AnalyticRadialLift.Segment, ℂ)) (r a.1 a.2) := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ((ENNReal.ofReal_lt_ofReal_iff (hδ_pos a.1 a.2)).mpr hdist_lt).trans_le (hδ_le a.1 a.2)
    have hpos_rad : 0 < (AnalyticPathComposition.liftSeries (ser a.1 a.2)).radius :=
      (hser a.1 a.2).radius_pos.trans_le (AnalyticPathComposition.radius_le_liftSeries _)
    have hNa_ana : AnalyticAt ℂ N_a (Φ_k (t₀, x₀)) :=
      (((AnalyticPathComposition.liftSeries (ser a.1 a.2)).hasFPowerSeriesOnBall hpos_rad).analyticAt_of_mem
        (lt_of_lt_of_le hy_mem ((hser a.1 a.2).r_le.trans (AnalyticPathComposition.radius_le_liftSeries _)))).comp
        (f := fun z => z - center) (analyticAt_id.sub analyticAt_const)
    have hcomp_ana : AnalyticAt ℂ (fun p : ℂ × X => h2SegIntCLM ℂ (N_a (Φ_k p))) (t₀, x₀) :=
      ((h2SegIntCLM ℂ).analyticAt (N_a (Φ_k (t₀, x₀)))).comp (g := h2SegIntCLM ℂ) (f := fun p => N_a (Φ_k p))
        (hNa_ana.comp (g := N_a) (f := Φ_k) (Φ_k.analyticAt (t₀, x₀)))
    have hev_mem : ∀ᶠ p : ℂ × X in 𝓝 (t₀, x₀), Φ_k p - center ∈ Metric.eball (0 : X × C(AnalyticRadialLift.Segment, ℂ)) (r a.1 a.2) :=
      ((Φ_k.continuous.sub continuous_const).continuousAt (x := (t₀, x₀))).eventually (Metric.isOpen_eball.mem_nhds hy_mem)
    refine hcomp_ana.congr (hev_mem.mono fun p hp => ?_)
    change ∫ s in (0 : ℝ)..1, N_a (Φ_k p) (Set.projIcc (0 : ℝ) 1 zero_le_one s) = _
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using hs
    rw [AnalyticPathComposition.liftedSum_apply A (ser a.1 a.2) x₀ ((a.1 : ℂ) * t₀) (hser a.1 a.2) (Φ_k p) hp]
    simp [A, Φ_k, γ_k, c_k, Set.projIcc_of_mem zero_le_one hs', mul_comm]
  have hsum_ana : AnalyticAt ℂ (fun p : ℂ × X =>
      ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..1, g ((((k : ℝ) / (N : ℝ) + s / (N : ℝ) : ℝ) : ℂ) * p.1, p.2)) (t₀, x₀) :=
    analyticAt_const.mul (h2_analyticAt_sum _ _ _ hpiece)
  refine hsum_ana.congr (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Metric.ball (0 : ℂ) R ×ˢ U, (Metric.isOpen_ball.prod hOU).mem_nhds ⟨ht₀, hx₀⟩, fun p hp => ?_⟩)
  have hcont : ContinuousOn (fun u : ℝ => g ((u : ℂ) * p.1, p.2)) (Set.Icc (0 : ℝ) 1) :=
    hg.continuousOn.comp (((Complex.continuous_ofReal.mul continuous_const).prodMk continuous_const).continuousOn)
      fun u hu => ⟨ComplexAnalyticPrimitive.linear_scale_mem_ball R p.1 hp.1 u hu, hp.2⟩
  let hf : C(AnalyticRadialLift.Segment, ℂ) := ⟨fun s => g ((s.1 : ℂ) * p.1, p.2), hcont.domRestrict⟩
  let h_ext : ℝ → ℂ := fun u => hf (Set.projIcc (0 : ℝ) 1 zero_le_one u)
  have h_ext_cont : Continuous h_ext := hf.continuous.comp continuous_projIcc
  have hsub_piece : ∀ k : ℕ, k < N →
      ((N : ℂ)⁻¹) * ∫ s in (0 : ℝ)..1, g ((((k : ℝ) / (N : ℝ) + s / (N : ℝ) : ℝ) : ℂ) * p.1, p.2) =
        ∫ u in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), h_ext u := fun k hk => by
    have heq_int : (∫ s in (0 : ℝ)..1, g ((((k : ℝ) / (N : ℝ) + s / (N : ℝ) : ℝ) : ℂ) * p.1, p.2)) =
        ∫ s in (0 : ℝ)..1, h_ext ((k : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ * s) := intervalIntegral.integral_congr fun s hs => by
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using hs
      have hmem : (k : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ * s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by have := hs'.1; positivity, by
          have hk1 : ((k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
          have h1 : (k : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ * s ≤ ((k : ℝ) + 1) / (N : ℝ) := by
            rw [add_div, div_eq_inv_mul 1 (N : ℝ)]; nlinarith [hs'.2, inv_pos.mpr hN_pos]
          exact h1.trans ((div_le_one hN_pos).mpr hk1)⟩
      simp only [h_ext, Set.projIcc_of_mem zero_le_one hmem, hf]
      congr 2; push_cast; ring
    rw [heq_int, ← intervalIntegral.integral_const_mul]
    let F : ℝ → ℂ := fun s => ∫ u in ((k : ℝ) / (N : ℝ))..((k : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ * s), h_ext u
    have hF_der : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (((N : ℂ)⁻¹) * h_ext ((k : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ * s)) s := fun s _ => by
      have h1 : HasDerivAt (fun x : ℝ => ∫ u in ((k : ℝ) / (N : ℝ))..x, h_ext u)
          (h_ext ((k : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ * s)) ((k : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ * s) :=
        intervalIntegral.integral_hasDerivAt_right (h_ext_cont.intervalIntegrable _ _)
          h_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter h_ext_cont.continuousAt
      have h2 : HasDerivAt (fun t : ℝ => (k : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ * t) (N : ℝ)⁻¹ s := by
        simpa using ((hasDerivAt_id s).const_mul (N : ℝ)⁻¹).const_add ((k : ℝ) / (N : ℝ))
      have h3 : HasDerivAt
          ((fun x : ℝ => ∫ u in ((k : ℝ) / (N : ℝ))..x, h_ext u) ∘ fun t : ℝ => (k : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ * t)
          ((N : ℝ)⁻¹ • h_ext ((k : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ * s)) s :=
        h1.scomp s h2
      exact h3.congr_deriv (by simp [Complex.real_smul])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_der
      ((continuous_const.mul (h_ext_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))).intervalIntegrable 0 1)
    have hF0 : F 0 = 0 := by simp [F]
    have hF1 : F 1 = ∫ u in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), h_ext u := by
      simp only [F, mul_one]; congr 1; push_cast; field_simp [hN_pos.ne']
    rw [hftc, hF1, hF0, sub_zero]
  have hsum_adj : ∀ m : ℕ, ∑ k ∈ Finset.range m, ∫ u in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), h_ext u =
      ∫ u in (0 : ℝ)..((m : ℝ) / (N : ℝ)), h_ext u := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih,
        intervalIntegral.integral_add_adjacent_intervals (h_ext_cont.intervalIntegrable _ _) (h_ext_cont.intervalIntegrable _ _)]
  dsimp only
  rw [Finset.mul_sum, Finset.sum_congr rfl fun k hk => hsub_piece k (Finset.mem_range.mp hk), hsum_adj N,
    div_self hN_pos.ne']
  exact intervalIntegral.integral_congr fun s hs => by
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using hs
    simp only [h_ext, Set.projIcc_of_mem zero_le_one hs', hf]; rfl

private lemma h2_weightDil_ana (s : ℂ) (x : H2ContactPt) :
    AnalyticAt ℂ (fun p : ℂ × H2ContactPt => h2WeightDil p.1 p.2) (s, x) := by
  have h1 : AnalyticAt ℂ (fun p : ℂ × H2ContactPt => p.1 ^ 2 * p.2.1) (s, x) :=
    (analyticAt_fst.pow 2).mul (analyticAt_fst.comp analyticAt_snd)
  have h2 : AnalyticAt ℂ (fun p : ℂ × H2ContactPt => p.1 • p.2.2) (s, x) :=
    analyticAt_fst.smul (analyticAt_snd.comp analyticAt_snd)
  exact h2_analyticAt_prod h1 h2

private lemma h2_weightDil_norm_le (s : ℂ) (x : H2ContactPt) :
    ‖h2WeightDil s x‖ ≤ max (‖s‖ ^ 2) ‖s‖ * ‖x‖ := by
  have h1 : ‖s ^ 2 * x.1‖ ≤ max (‖s‖ ^ 2) ‖s‖ * ‖x‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (le_max_left _ _) (norm_fst_le x) (norm_nonneg _)
      (le_trans (pow_nonneg (norm_nonneg s) 2) (le_max_left _ _))
  have h2 : ‖((fun i => s * x.2.1 i), (fun i => s * x.2.2 i))‖ ≤ max (‖s‖ ^ 2) ‖s‖ * ‖x‖ := by
    have hsm : ((fun i => s * x.2.1 i), (fun i => s * x.2.2 i)) = s • x.2 := rfl
    rw [hsm, norm_smul]
    exact mul_le_mul (le_max_right _ _) (norm_snd_le x) (norm_nonneg _)
      (le_trans (norm_nonneg s) (le_max_right _ _))
  exact max_le h1 h2

private lemma h2_weightDil_lin (s : ℂ) :
    ∃ D : H2ContactPt →L[ℂ] H2ContactPt, ∀ x, D x = h2WeightDil s x := by
  refine ⟨({ toFun := h2WeightDil s
             map_add' := fun x y => by
               apply Prod.ext
               · change s ^ 2 * (x.1 + y.1) = s ^ 2 * x.1 + s ^ 2 * y.1; ring
               · apply Prod.ext <;> (funext i; change s * (_ + _) = s * _ + s * _; ring)
             map_smul' := fun c x => by
               apply Prod.ext
               · change s ^ 2 * (c * x.1) = c * (s ^ 2 * x.1); ring
               · apply Prod.ext <;> (funext i; change s * (c * _) = c * (s * _); ring) } :
    H2ContactPt →ₗ[ℂ] H2ContactPt).toContinuousLinearMap, fun _ => by simp⟩


/-! ### Part 3b: Contractible Normalized Comparison Groupoid and Finite Coherence Diagrams -/

private lemma h2_f1ZIsAnalytic_to_formal {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsFormalAnalytic m U P :=
  ⟨hP.2.1, hP.2.2.1, hP.1, hP.2.2.2.1⟩

private lemma h2_family_pointwise {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : h2FamilyIsAnalytic m Ω U P) {μ : E} (hμ : μ ∈ Ω) :
    f1ZIsAnalytic m U (P μ) := by
  refine ⟨hP.1.2.2.2.1 μ hμ, hP.1.2.1, hP.1.2.2.1, fun r => ⟨?_, (hP.1.2.2.2.2 r).2 μ hμ⟩,
    fun K hK hKU => ?_⟩
  · intro q hq
    exact AnalyticAt.comp (f := fun x : F1PhasePt => (μ, x))
      ((hP.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩)
      (analyticAt_const.prod (analyticAt_id (𝕜 := ℂ)))
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2 {μ} K isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hK hKU
    exact ⟨M, A, hG μ rfl⟩

private lemma h2_family_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P Q : E → F1ZSym}
    (hP : h2FamilyIsAnalytic m Ω U P) (hQ : h2FamilyIsAnalytic m Ω U Q) :
    h2FamilyIsAnalytic m Ω U (fun μ => f1ZSub (P μ) (Q μ)) := by
  refine ⟨⟨hP.1.1, hP.1.2.1, hP.1.2.2.1, fun μ hμ d hd q hq => by
      simp [f1ZSub, hP.1.2.2.2.1 μ hμ d hd q hq, hQ.1.2.2.2.1 μ hμ d hd q hq],
    fun r => ⟨fun x hx => ((hP.1.2.2.2.2 r).1 x hx).sub ((hQ.1.2.2.2.2 r).1 x hx),
      fun μ hμ q hq c hc => by
        have hp := (hP.1.2.2.2.2 r).2 μ hμ q hq c hc
        have hq' := (hQ.1.2.2.2.2 r).2 μ hμ q hq c hc
        simp only [f1ZPiece, f1ZSub] at hp hq' ⊢
        rw [hp, hq']; ring⟩⟩, fun S K hS hSΩ hK hKU => ?_⟩
  obtain ⟨MP, AP, hMP, hAP, hGP⟩ := hP.2 S K hS hSΩ hK hKU
  obtain ⟨MQ, AQ, hMQ, hAQ, hGQ⟩ := hQ.2 S K hS hSΩ hK hKU
  let A : ℝ := max AP AQ
  have hApos : 0 < A := lt_of_lt_of_le hAP (le_max_left _ _)
  refine ⟨MP + MQ, A, add_nonneg hMP hMQ, hApos, fun μ hμ =>
    ⟨add_nonneg hMP hMQ, hApos, fun r q hq => ?_⟩⟩
  have hp := (hGP μ hμ).2.2 r q hq
  have hq' := (hGQ μ hμ).2.2 r q hq
  have hAp : AP ^ r ≤ A ^ r := pow_le_pow_left₀ (le_of_lt hAP) (le_max_left _ _) r
  have hAq : AQ ^ r ≤ A ^ r := pow_le_pow_left₀ (le_of_lt hAQ) (le_max_right _ _) r
  have hfac : 0 ≤ (r.factorial : ℝ) := Nat.cast_nonneg _
  calc
    ‖f1ToDrop m (f1ZSub (P μ) (Q μ)) r q.1 q.2‖
      = ‖f1ToDrop m (P μ) r q.1 q.2 - f1ToDrop m (Q μ) r q.1 q.2‖ := rfl
    _ ≤ ‖f1ToDrop m (P μ) r q.1 q.2‖ + ‖f1ToDrop m (Q μ) r q.1 q.2‖ := norm_sub_le _ _
    _ ≤ MP * AP ^ r * (r.factorial : ℝ) + MQ * AQ ^ r * (r.factorial : ℝ) := add_le_add hp hq'
    _ ≤ MP * A ^ r * (r.factorial : ℝ) + MQ * A ^ r * (r.factorial : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAp hMP) hfac)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAq hMQ) hfac)
    _ = (MP + MQ) * A ^ r * (r.factorial : ℝ) := by ring

private lemma h2_family_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P Q : E → F1ZSym}
    (hP : h2FamilyIsAnalytic m Ω U P) (hEq : ∀ μ ∈ Ω, f1ZEqOn U (P μ) (Q μ)) :
    h2FamilyIsAnalytic m Ω U Q := by
  refine ⟨⟨hP.1.1, hP.1.2.1, hP.1.2.2.1, fun μ hμ d hd q hq => by
      rw [← hEq μ hμ d q hq]; exact hP.1.2.2.2.1 μ hμ d hd q hq,
    fun r => ⟨fun x hx => ?_, fun μ hμ q hq c hc => ?_⟩⟩, fun S K hS hSΩ hK hKU => ?_⟩
  · have hev : (fun y : E × F1PhasePt => P y.1 (m - r) y.2.1 y.2.2) =ᶠ[𝓝 x]
        (fun y : E × F1PhasePt => Q y.1 (m - r) y.2.1 y.2.2) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ω ×ˢ U, (hP.1.1.prod hP.1.2.1).mem_nhds hx, fun y hy => hEq y.1 hy.1 (m - r) y.2 hy.2⟩
    exact ((hP.1.2.2.2.2 r).1 x hx).congr hev
  · have hcq : (q.1, c • q.2) ∈ U := hP.1.2.2.1 q hq c hc
    have hp := (hP.1.2.2.2.2 r).2 μ hμ q hq c hc
    simp only [f1ZPiece] at hp ⊢
    rw [← hEq μ hμ (m - r) (q.1, c • q.2) hcq, ← hEq μ hμ (m - r) q hq]; exact hp
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2 S K hS hSΩ hK hKU
    exact ⟨M, A, hM, hA, fun μ hμ => ⟨hM, hA, fun r q hq => by
      dsimp only
      have : f1ToDrop m (Q μ) r q.1 q.2 = f1ToDrop m (P μ) r q.1 q.2 :=
        (hEq μ (hSΩ hμ) (m - r) q (hKU hq)).symm
      rw [this]; exact (hG μ hμ).2.2 r q hq⟩⟩

private lemma h2_f1ZIsAnalytic_coordY {U : Set F1PhasePt} (hOpen : IsOpen U) (hConic : f1IsConic U)
    (i : Fin 3) : f1ZIsAnalytic 0 U (f1ZCoordY i) := by
  refine ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ 0 := not_le.mpr hd
      simp [f1ZCoordY, f1OfDrop, hnot],
    hOpen, hConic, fun r => ⟨?_, ?_⟩, fun K hK _ => ?_⟩
  · rcases r with _ | r
    · have hp : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun q : F1PhasePt => q.1 i := by
        funext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [hp]
      intro q _
      exact ((ContinuousLinearMap.proj (R := ℂ) i).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
    · have hp : f1Piece (f1ToDrop 0 (f1ZCoordY i)) (r + 1) = fun _ => (0 : ℂ) := by
        funext q
        simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [hp]; exact analyticOnNhd_const
  · intro q _ c _
    rcases r with _ | r
    · simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
    · simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      ((continuous_apply i).comp continuous_fst).continuousOn
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
    rcases r with _ | r
    · simpa [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0] using (hM q hq).trans (le_max_left M 0)
    · have hle : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0 := by omega
      have hne : ((0 : ℤ) - ((0 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
      simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hle, hne, ↓reduceIte, norm_zero]
      positivity

private lemma h2_family_coordY {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} (hOΩ : IsOpen Ω) (hOpen : IsOpen U) (hConic : f1IsConic U)
    (i : Fin 3) : h2FamilyIsAnalytic 0 Ω U (fun _ => f1ZCoordY i) := by
  have hy := h2_f1ZIsAnalytic_coordY hOpen hConic i
  refine ⟨⟨hOΩ, hOpen, hConic, fun _ _ => hy.1, fun r => ⟨?_, fun _ _ => (hy.2.2.2.1 r).2⟩⟩,
    fun S K _ _ hK hKU => ?_⟩
  · intro x hx
    exact AnalyticAt.comp (f := fun p : E × F1PhasePt => p.2) ((hy.2.2.2.1 r).1 x.2 hx.2) analyticAt_snd
  · obtain ⟨M, A, hM, hA, hG⟩ := hy.2.2.2.2 K hK hKU
    exact ⟨M, A, hM, hA, fun _ _ => ⟨hM, hA, hG⟩⟩

private lemma h2_firstUnit_conj_unique (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hInner : H2RelInnerContract)
    {U1 U2 : Set F1PhasePt} (hO2 : IsOpen U2)
    {f : F1ZSym → F1ZSym} {V1 V2 : F1ZSym}
    (hSurjY : ∀ i : Fin 3, ∃ A : F1ZSym, f1ZIsAnalytic 0 U1 A ∧ f1ZEqOn U2 (f A) (f1ZCoordY i))
    (hV1 : f1ZIsAnalytic 0 U2 V1) (hV1u : f1FirstUnitClass U2 V1)
    (hV1l : f1ZEqOn U2 (f1ZProd 0 0 (f1ZAdjoint 0 V1) V1) f1ZOne)
    (hV1r : f1ZEqOn U2 (f1ZProd 0 0 V1 (f1ZAdjoint 0 V1)) f1ZOne)
    (hV2 : f1ZIsAnalytic 0 U2 V2) (hV2u : f1FirstUnitClass U2 V2)
    (hV2l : f1ZEqOn U2 (f1ZProd 0 0 (f1ZAdjoint 0 V2) V2) f1ZOne)
    (hEqConj : ∀ m A, f1ZIsAnalytic m U1 A →
      f1ZEqOn U2 (f1ZProd m 0 (f1ZProd 0 m V2 (f A)) (f1ZAdjoint 0 V2))
        (f1ZProd m 0 (f1ZProd 0 m V1 (f A)) (f1ZAdjoint 0 V1))) :
    f1ZEqOn U2 V2 V1 := by
  have hV1a : f1ZIsAnalytic 0 U2 (f1ZAdjoint 0 V1) := h2_f1ZAdjoint_analytic hF1 hV1
  have hV2a : f1ZIsAnalytic 0 U2 (f1ZAdjoint 0 V2) := h2_f1ZAdjoint_analytic hF1 hV2
  let W : F1ZSym := f1ZProd 0 0 (f1ZAdjoint 0 V1) V2
  have hW_ana : f1ZIsAnalytic 0 U2 W := by
    simpa only [zero_add] using h2_f1ZProd_analytic hF1 hV1a hV2
  have hV1au : f1FirstUnitClass U2 (f1ZAdjoint 0 V1) := ⟨hV1a.1, fun q hq => by
    have hp := h2_f1ZAdjoint_principal hF1 hV1 hq
    simp only [f1Principal, zpow_zero, one_mul] at hp
    rw [hp, hV1u.2 q hq]⟩
  have hW_u : f1FirstUnitClass U2 W := ⟨hW_ana.1, fun q hq => by
    have hp := h2_f1ZProd_principal 0 0 (f1ZAdjoint 0 V1) V2 q
    simp only [zero_add, f1Principal] at hp
    dsimp only [W]
    rw [hp, hV1au.2 q hq, hV2u.2 q hq, mul_one]⟩
  have hW_comm : ∀ i : Fin 3, f1ZEqOn U2 (f1ZComm 0 0 W (f1ZCoordY i)) f1ZZero := by
    intro i
    obtain ⟨A, hA, hfA⟩ := hSurjY i
    have hYi : f1ZIsAnalytic 0 U2 (f1ZCoordY i) := h2_f1ZIsAnalytic_coordY hO2 hV1.2.2.1 i
    have hconj : f1ZEqOn U2
        (f1ZProd 0 0 (f1ZProd 0 0 V2 (f1ZCoordY i)) (f1ZAdjoint 0 V2))
        (f1ZProd 0 0 (f1ZProd 0 0 V1 (f1ZCoordY i)) (f1ZAdjoint 0 V1)) := fun d q hq => by
      have h1 := hEqConj 0 A hA d q hq
      rw [h2_f1ZProd_congr_left hO2 (h2_f1ZProd_congr_right hO2 hfA) d q hq,
        h2_f1ZProd_congr_left hO2 (h2_f1ZProd_congr_right hO2 hfA) d q hq] at h1
      exact h1
    have hV2Y : f1ZIsAnalytic 0 U2 (f1ZProd 0 0 V2 (f1ZCoordY i)) := by
      simpa only [zero_add] using h2_f1ZProd_analytic hF1 hV2 hYi
    have hV1Y : f1ZIsAnalytic 0 U2 (f1ZProd 0 0 V1 (f1ZCoordY i)) := by
      simpa only [zero_add] using h2_f1ZProd_analytic hF1 hV1 hYi
    have hL_ana : f1ZIsAnalytic 0 U2 (f1ZProd 0 0 (f1ZProd 0 0 V2 (f1ZCoordY i)) (f1ZAdjoint 0 V2)) := by
      simpa only [zero_add] using h2_f1ZProd_analytic hF1 hV2Y hV2a
    have hR_ana : f1ZIsAnalytic 0 U2 (f1ZProd 0 0 (f1ZProd 0 0 V1 (f1ZCoordY i)) (f1ZAdjoint 0 V1)) := by
      simpa only [zero_add] using h2_f1ZProd_analytic hF1 hV1Y hV1a
    have hmul : f1ZEqOn U2 (f1ZProd 0 0 W (f1ZCoordY i)) (f1ZProd 0 0 (f1ZCoordY i) W) := fun d q hq => by
      have hL1 : f1ZEqOn U2
          (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 V1) (f1ZProd 0 0 (f1ZProd 0 0 V2 (f1ZCoordY i)) (f1ZAdjoint 0 V2))) V2)
          (f1ZProd 0 0 W (f1ZCoordY i)) := fun d' q' hq' => by
        have ha1 := h2_f1ZProd_assoc hF1 hV1a hL_ana hV2 d' q' hq'
        simp only [zero_add] at ha1
        rw [ha1]
        have hinner : f1ZEqOn U2
            (f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 V2 (f1ZCoordY i)) (f1ZAdjoint 0 V2)) V2)
            (f1ZProd 0 0 V2 (f1ZCoordY i)) := fun d'' q'' hq'' => by
          have ha2 := h2_f1ZProd_assoc hF1 hV2Y hV2a hV2 d'' q'' hq''
          simp only [zero_add] at ha2
          rw [ha2, h2_f1ZProd_congr_right hO2 hV2l d'' q'' hq'',
            h2_f1ZProd_one_right hF1 hV2Y d'' q'' hq'']
        rw [h2_f1ZProd_congr_right hO2 hinner d' q' hq']
        have ha3 := h2_f1ZProd_assoc hF1 hV1a hV2 hYi d' q' hq'
        simpa only [zero_add] using ha3.symm
      have hR1 : f1ZEqOn U2
          (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 V1) (f1ZProd 0 0 (f1ZProd 0 0 V1 (f1ZCoordY i)) (f1ZAdjoint 0 V1))) V2)
          (f1ZProd 0 0 (f1ZCoordY i) W) := fun d' q' hq' => by
        have hleft : f1ZEqOn U2
            (f1ZProd 0 0 (f1ZAdjoint 0 V1) (f1ZProd 0 0 (f1ZProd 0 0 V1 (f1ZCoordY i)) (f1ZAdjoint 0 V1)))
            (f1ZProd 0 0 (f1ZCoordY i) (f1ZAdjoint 0 V1)) := fun d'' q'' hq'' => by
          have ha1 := h2_f1ZProd_assoc hF1 hV1a hV1Y hV1a d'' q'' hq''
          simp only [zero_add] at ha1
          rw [← ha1]
          have hll : f1ZEqOn U2 (f1ZProd 0 0 (f1ZAdjoint 0 V1) (f1ZProd 0 0 V1 (f1ZCoordY i))) (f1ZCoordY i) :=
            fun d3 q3 hq3 => by
              have ha2 := h2_f1ZProd_assoc hF1 hV1a hV1 hYi d3 q3 hq3
              simp only [zero_add] at ha2
              rw [← ha2, h2_f1ZProd_congr_left hO2 hV1l d3 q3 hq3,
                h2_f1ZProd_one_left hF1 hYi d3 q3 hq3]
          rw [h2_f1ZProd_congr_left hO2 hll d'' q'' hq'']
        rw [h2_f1ZProd_congr_left hO2 hleft d' q' hq']
        have ha3 := h2_f1ZProd_assoc hF1 hYi hV1a hV2 d' q' hq'
        simpa only [zero_add] using ha3
      rw [← hL1 d q hq,
        h2_f1ZProd_congr_left hO2 (h2_f1ZProd_congr_right hO2 hconj) d q hq, hR1 d q hq]
    intro d q hq
    simp only [f1ZComm, f1ZSub, f1ZZero, hmul d q hq, sub_self]
  have hW_one : f1ZEqOn U2 W f1ZOne := hInner.2 U2 W (h2_f1ZIsAnalytic_to_formal hW_ana) hW_u hW_comm
  intro d q hq
  have ha := h2_f1ZProd_assoc hF1 hV1 hV1a hV2 d q hq
  simp only [zero_add] at ha
  rw [← h2_f1ZProd_one_left hF1 hV2 d q hq, ← h2_f1ZProd_congr_left hO2 hV1r d q hq, ha,
    h2_f1ZProd_congr_right hO2 hW_one d q hq, h2_f1ZProd_one_right hF1 hV1 d q hq]

private lemma h2_part3b (hF1 : T_f_1_local_model_and_finite_descent_v1) :
    H2RelInnerContract →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Ω_μ : Set E) (Usrc Utgt Urev Uinv : Set F1PhasePt)
      (k kInv : E → F1ZSym → F1ZSym)
      (E_cl EInv_cl : E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)),
      IsOpen Ω_μ → IsOpen Usrc → f1IsConic Usrc → Usrc ⊆ f1ConicSector →
      IsOpen Utgt → f1IsConic Utgt → Utgt ⊆ f1ConicSector →
      IsOpen Urev → f1IsConic Urev → Urev ⊆ Usrc →
      IsOpen Uinv → f1IsConic Uinv → Uinv ⊆ Utgt →
      (∀ μ ∈ Ω_μ, f1IsLocalOpMap Usrc Utgt (k μ) (E_cl μ)) →
      (∀ μ ∈ Ω_μ, f1IsLocalOpMap Urev Uinv (k μ) (E_cl μ)) →
      (∀ μ ∈ Ω_μ, f1IsLocalOpMap Utgt Urev (kInv μ) (EInv_cl μ)) →
      (∀ μ ∈ Ω_μ, ∀ m P, f1ZIsAnalytic m Usrc P → f1ZEqOn Urev (kInv μ (k μ P)) P) →
      (∀ μ ∈ Ω_μ, ∀ m P, f1ZIsAnalytic m Utgt P → f1ZEqOn Uinv (k μ (kInv μ P)) P) →
      (∀ (m : ℤ) (P : E → F1ZSym),
        h2FamilyIsAnalytic m Ω_μ Usrc P → h2FamilyIsAnalytic m Ω_μ Utgt (fun μ => k μ (P μ))) →
      (∀ (m : ℤ) (P : E → F1ZSym),
        h2FamilyIsAnalytic m Ω_μ Urev P → h2FamilyIsAnalytic m Ω_μ Uinv (fun μ => k μ (P μ))) →
      (∀ (m : ℤ) (P : E → F1ZSym),
        h2FamilyIsAnalytic m Ω_μ Utgt P → h2FamilyIsAnalytic m Ω_μ Urev (fun μ => kInv μ (P μ))) →
      (∀ phi : E → F1ZSym → F1ZSym,
        (∀ μ ∈ Ω_μ, f1IsLocalOpMap Usrc Utgt (phi μ) (E_cl μ)) →
        (∀ μ ∈ Ω_μ, ∀ V : Set F1PhasePt, V ⊆ Urev → IsOpen V → f1IsConic V →
          f1IsStructuredLocalAuto V (h2LeftQuot (kInv μ) (phi μ))) →
        (∀ i : Fin 3, h2FamilyIsAnalytic 0 Ω_μ Utgt (fun μ => phi μ (f1ZCoordY i))) →
        ∃ P : E → F1ZSym,
          h2FamilyIsAnalytic 0 Ω_μ Uinv P ∧
          h2FamilyIsAnalytic 0 Ω_μ Uinv (fun μ => f1ZAdjoint 0 (P μ)) ∧
          ∀ μ ∈ Ω_μ,
            f1FirstUnitClass Uinv (P μ) ∧
            f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne ∧
            f1ZEqOn Uinv (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne ∧
            (∀ m A, f1ZIsAnalytic m Usrc A →
              f1ZEqOn Uinv (phi μ A) (f1ZProd m 0 (f1ZProd 0 m (P μ) (k μ A)) (f1ZAdjoint 0 (P μ)))) ∧
            (∀ P' : F1ZSym,
              f1ZIsAnalytic 0 Uinv P' → f1FirstUnitClass Uinv P' →
              f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 P') P') f1ZOne →
              (∀ m A, f1ZIsAnalytic m Urev A →
                f1ZEqOn Uinv
                  (f1ZProd m 0 (f1ZProd 0 m P' (k μ A)) (f1ZAdjoint 0 P'))
                  (f1ZProd m 0 (f1ZProd 0 m (P μ) (k μ A)) (f1ZAdjoint 0 (P μ)))) →
              f1ZEqOn Uinv P' (P μ))) ∧
      (∀ (phi1 phi2 phi3 : E → F1ZSym → F1ZSym) (P1 P2 P3 : E → F1ZSym),
        (∀ μ ∈ Ω_μ,
          f1ZIsAnalytic 0 Uinv (P1 μ) ∧ f1FirstUnitClass Uinv (P1 μ) ∧
          f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P1 μ)) (P1 μ)) f1ZOne ∧
          f1ZEqOn Uinv (f1ZProd 0 0 (P1 μ) (f1ZAdjoint 0 (P1 μ))) f1ZOne ∧
          f1ZIsAnalytic 0 Uinv (P2 μ) ∧ f1FirstUnitClass Uinv (P2 μ) ∧
          f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P2 μ)) (P2 μ)) f1ZOne ∧
          f1ZEqOn Uinv (f1ZProd 0 0 (P2 μ) (f1ZAdjoint 0 (P2 μ))) f1ZOne ∧
          f1ZIsAnalytic 0 Uinv (P3 μ) ∧ f1FirstUnitClass Uinv (P3 μ) ∧
          f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P3 μ)) (P3 μ)) f1ZOne ∧
          f1ZEqOn Uinv (f1ZProd 0 0 (P3 μ) (f1ZAdjoint 0 (P3 μ))) f1ZOne ∧
          ∀ m A, f1ZIsAnalytic m Urev A →
            f1ZEqOn Uinv (phi1 μ A)
              (f1ZProd m 0 (f1ZProd 0 m (P1 μ) (k μ A)) (f1ZAdjoint 0 (P1 μ))) ∧
            f1ZEqOn Uinv (phi2 μ A)
              (f1ZProd m 0 (f1ZProd 0 m (P2 μ) (k μ A)) (f1ZAdjoint 0 (P2 μ))) ∧
            f1ZEqOn Uinv (phi3 μ A)
              (f1ZProd m 0 (f1ZProd 0 m (P3 μ) (k μ A)) (f1ZAdjoint 0 (P3 μ)))) →
        ∀ μ ∈ Ω_μ,
          let U21 : F1ZSym := f1ZProd 0 0 (P2 μ) (f1ZAdjoint 0 (P1 μ))
          let U32 : F1ZSym := f1ZProd 0 0 (P3 μ) (f1ZAdjoint 0 (P2 μ))
          let U31 : F1ZSym := f1ZProd 0 0 (P3 μ) (f1ZAdjoint 0 (P1 μ))
          let U12 : F1ZSym := f1ZProd 0 0 (P1 μ) (f1ZAdjoint 0 (P2 μ))
          f1ZIsAnalytic 0 Uinv U21 ∧ f1FirstUnitClass Uinv U21 ∧
          f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 U21) U21) f1ZOne ∧
          f1ZEqOn Uinv (f1ZProd 0 0 U21 (f1ZAdjoint 0 U21)) f1ZOne ∧
          (∀ m A, f1ZIsAnalytic m Urev A →
            f1ZEqOn Uinv (phi2 μ A) (f1ZProd m 0 (f1ZProd 0 m U21 (phi1 μ A)) (f1ZAdjoint 0 U21))) ∧
          (∀ U' : F1ZSym,
            f1ZIsAnalytic 0 Uinv U' → f1FirstUnitClass Uinv U' →
            f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 U') U') f1ZOne →
            (∀ m A, f1ZIsAnalytic m Urev A →
              f1ZEqOn Uinv (phi2 μ A) (f1ZProd m 0 (f1ZProd 0 m U' (phi1 μ A)) (f1ZAdjoint 0 U'))) →
            f1ZEqOn Uinv U' U21) ∧
          (∀ U' : F1ZSym,
            f1ZIsAnalytic 0 Uinv U' → f1FirstUnitClass Uinv U' →
            f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 U') U') f1ZOne →
            (∀ m A, f1ZIsAnalytic m Urev A →
              f1ZEqOn Uinv (phi1 μ A) (f1ZProd m 0 (f1ZProd 0 m U' (phi1 μ A)) (f1ZAdjoint 0 U'))) →
            f1ZEqOn Uinv U' f1ZOne) ∧
          f1ZEqOn Uinv (f1ZAdjoint 0 U21) U12 ∧
          f1ZEqOn Uinv (f1ZProd 0 0 U32 U21) U31) ∧
      (∀ (μ : E) (U3 : Set F1PhasePt) (psi1 psi1Inv psi2 : F1ZSym → F1ZSym)
          (E2 E2Inv : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (U1 U2 : F1ZSym),
        μ ∈ Ω_μ → IsOpen U3 → f1IsConic U3 → U3 ⊆ f1ConicSector →
        f1IsLocalOpMap Uinv U3 psi1 E2 →
        f1IsLocalOpMap U3 Utgt psi1Inv E2Inv →
        (∀ m P, f1ZIsAnalytic m U3 P → f1ZEqOn U3 (psi1 (psi1Inv P)) P) →
        f1ZIsAnalytic 0 Uinv U1 → f1FirstUnitClass Uinv U1 →
        f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 U1) U1) f1ZOne →
        f1ZEqOn Uinv (f1ZProd 0 0 U1 (f1ZAdjoint 0 U1)) f1ZOne →
        f1ZIsAnalytic 0 U3 U2 → f1FirstUnitClass U3 U2 →
        f1ZEqOn U3 (f1ZProd 0 0 (f1ZAdjoint 0 U2) U2) f1ZOne →
        f1ZEqOn U3 (f1ZProd 0 0 U2 (f1ZAdjoint 0 U2)) f1ZOne →
        (∀ m A, f1ZIsAnalytic m Uinv A →
          f1ZEqOn U3 (psi2 A) (f1ZProd m 0 (f1ZProd 0 m U2 (psi1 A)) (f1ZAdjoint 0 U2))) →
        let Ucomp : F1ZSym := f1ZProd 0 0 U2 (psi1 U1)
        f1ZIsAnalytic 0 U3 Ucomp ∧ f1FirstUnitClass U3 Ucomp ∧
        f1ZEqOn U3 (f1ZProd 0 0 (f1ZAdjoint 0 Ucomp) Ucomp) f1ZOne ∧
        f1ZEqOn U3 (f1ZProd 0 0 Ucomp (f1ZAdjoint 0 Ucomp)) f1ZOne ∧
        (∀ m A, f1ZIsAnalytic m Urev A →
          f1ZEqOn U3
            (psi2 (f1ZProd m 0 (f1ZProd 0 m U1 (k μ A)) (f1ZAdjoint 0 U1)))
            (f1ZProd m 0 (f1ZProd 0 m Ucomp (psi1 (k μ A))) (f1ZAdjoint 0 Ucomp))) ∧
        (∀ U' : F1ZSym,
          f1ZIsAnalytic 0 U3 U' → f1FirstUnitClass U3 U' →
          f1ZEqOn U3 (f1ZProd 0 0 (f1ZAdjoint 0 U') U') f1ZOne →
          (∀ m A, f1ZIsAnalytic m Urev A →
            f1ZEqOn U3
              (psi2 (f1ZProd m 0 (f1ZProd 0 m U1 (k μ A)) (f1ZAdjoint 0 U1)))
              (f1ZProd m 0 (f1ZProd 0 m U' (psi1 (k μ A))) (f1ZAdjoint 0 U'))) →
          f1ZEqOn U3 U' Ucomp)) := by
  intro hInner E _ _ _ Ω_μ Usrc Utgt Urev Uinv k kInv E_cl EInv_cl
    hOΩ _ _ hSsrc hOtgt hCtgt _ hOrev hCrev hrev_sub hOinv hCinv _
    _ hk_rev hkInv _ hk_kInv _ hk_fam_rev hkInv_fam
  have hMap_firstUnit : ∀ {D1 D2 : Set F1PhasePt} {f : F1ZSym → F1ZSym}
      {Ef : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)} {W : F1ZSym},
      IsOpen D1 → f1IsConic D1 → f1IsLocalOpMap D1 D2 f Ef →
      f1ZIsAnalytic 0 D1 W → f1FirstUnitClass D1 W → f1FirstUnitClass D2 (f W) := by
    intro D1 D2 f Ef W hO1 hC1 hf hW hW1
    have h1a : f1ZIsAnalytic 0 D1 f1ZOne := h2_f1ZIsAnalytic_one hO1 hC1
    let W' : F1ZSym := f1ZSub W f1ZOne
    have hW'0 : f1ZIsAnalytic 0 D1 W' := h2_f1ZIsAnalytic_sub hW h1a
    have hW'F : f1InFiltration (-1) D1 W' := fun d hd q hq => by
      by_cases hd0 : d = 0
      · subst hd0; simp [W', f1ZSub, hW1.2 q hq, f1ZOne, f1OfDrop, f1DropOne]
      · have hpos : (0 : ℤ) < d := by omega
        simp [W', f1ZSub, hW.1 d hpos q hq, h1a.1 d hpos q hq]
    have hW'neg1 : f1ZIsAnalytic (-1) D1 W' := h2_f1ZIsAnalytic_drop_one hW'0 hW'F
    have hfW' : f1ZIsAnalytic (-1) D2 (f W') := (hf.2.2.2.2.1 (-1) W' hW'neg1).1
    have hW_eq : f1ZEqOn D1 W (f1ZAdd f1ZOne W') := fun d q _ => by
      simp [W', f1ZAdd, f1ZSub]
    refine ⟨(hf.2.2.2.2.1 0 W hW).1.1, fun q hq => ?_⟩
    rw [hf.1 _ _ hW_eq 0 q hq, hf.2.2.1 f1ZOne W' 0 q hq]
    simp only [f1ZAdd]
    rw [hf.2.1 0 q hq, hfW'.1 0 (by omega) q hq]
    simp [f1ZOne, f1OfDrop, f1DropOne]
  have hProd_firstUnit : ∀ {D : Set F1PhasePt} {A B : F1ZSym},
      f1ZIsAnalytic 0 D A → f1FirstUnitClass D A →
      f1ZIsAnalytic 0 D B → f1FirstUnitClass D B → f1FirstUnitClass D (f1ZProd 0 0 A B) := by
    intro D A B hA hA1 hB hB1
    refine ⟨(h2_f1ZProd_analytic hF1 hA hB).1, fun q hq => ?_⟩
    have hp := h2_f1ZProd_principal 0 0 A B q
    simp only [zero_add, f1Principal] at hp
    rw [hp, hA1.2 q hq, hB1.2 q hq, mul_one]
  have hAdj_firstUnit : ∀ {D : Set F1PhasePt} {A : F1ZSym},
      f1ZIsAnalytic 0 D A → f1FirstUnitClass D A → f1FirstUnitClass D (f1ZAdjoint 0 A) := by
    intro D A hA hA1
    refine ⟨(h2_f1ZAdjoint_analytic hF1 hA).1, fun q hq => ?_⟩
    have hp := h2_f1ZAdjoint_principal hF1 hA hq
    simp only [f1Principal, zpow_zero, one_mul] at hp
    rw [hp, hA1.2 q hq]
  have hk_surjY : ∀ μ ∈ Ω_μ, ∀ i : Fin 3,
      ∃ A : F1ZSym, f1ZIsAnalytic 0 Urev A ∧ f1ZEqOn Uinv (k μ A) (f1ZCoordY i) :=
    fun μ hμ i =>
      ⟨kInv μ (f1ZCoordY i),
        ((hkInv μ hμ).2.2.2.2.1 0 _ (h2_f1ZIsAnalytic_coordY hOtgt hCtgt i)).1,
        hk_kInv μ hμ 0 _ (h2_f1ZIsAnalytic_coordY hOtgt hCtgt i)⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Existence, joint holomorphy, uniform Gevrey-1 bounds for P & P^* on Uinv, and uniqueness
    intro phi hphi hAuto hphiY
    let ψ : E → F1ZSym → F1ZSym := fun μ => h2LeftQuot (kInv μ) (phi μ)
    have hΔ_fam : ∀ i : Fin 3,
        h2FamilyIsAnalytic 0 Ω_μ Urev (fun μ => f1ZSub (ψ μ (f1ZCoordY i)) (f1ZCoordY i)) :=
      fun i => h2_family_sub (hkInv_fam 0 _ (hphiY i)) (h2_family_coordY hOΩ hOrev hCrev i)
    have hIn := hInner.1 E Ω_μ Urev ψ hOΩ hOrev hCrev (hrev_sub.trans hSsrc) hAuto hΔ_fam
    let Q : E → F1ZSym := fun μ => f1EulerInnerUnit (fun i => f1ZSub (ψ μ (f1ZCoordY i)) (f1ZCoordY i))
    have hQ_fam : h2FamilyIsAnalytic 0 Ω_μ Urev Q := hIn.1
    have hQadj_fam : h2FamilyIsAnalytic 0 Ω_μ Urev (fun μ => f1ZAdjoint 0 (Q μ)) := hIn.2.1
    let P : E → F1ZSym := fun μ => k μ (Q μ)
    have hP_fam : h2FamilyIsAnalytic 0 Ω_μ Uinv P := hk_fam_rev 0 Q hQ_fam
    have hPadj_fam : h2FamilyIsAnalytic 0 Ω_μ Uinv (fun μ => f1ZAdjoint 0 (P μ)) :=
      h2_family_congr (hk_fam_rev 0 _ hQadj_fam) fun μ hμ =>
        (hk_rev μ hμ).2.2.2.2.2.2 0 (Q μ) (h2_family_pointwise hQ_fam hμ)
    refine ⟨P, hP_fam, hPadj_fam, fun μ hμ => ?_⟩
    have hQμ := hIn.2.2 μ hμ
    have hQ_ana : f1ZIsAnalytic 0 Urev (Q μ) := h2_family_pointwise hQ_fam hμ
    have hQ_adj_ana : f1ZIsAnalytic 0 Urev (f1ZAdjoint 0 (Q μ)) := h2_f1ZAdjoint_analytic hF1 hQ_ana
    have hP_ana : f1ZIsAnalytic 0 Uinv (P μ) := h2_family_pointwise hP_fam hμ
    have hP_u : f1FirstUnitClass Uinv (P μ) := hMap_firstUnit hOrev hCrev (hk_rev μ hμ) hQ_ana hQμ.1
    have hP_adj : f1ZEqOn Uinv (f1ZAdjoint 0 (P μ)) (k μ (f1ZAdjoint 0 (Q μ))) := fun d q hq =>
      ((hk_rev μ hμ).2.2.2.2.2.2 0 (Q μ) hQ_ana d q hq).symm
    have hP_lu : f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne := fun d q hq => by
      rw [h2_f1ZProd_congr_left hOinv hP_adj d q hq,
        ← (hk_rev μ hμ).2.2.2.2.2.1 0 0 (f1ZAdjoint 0 (Q μ)) (Q μ) hQ_adj_ana hQ_ana d q hq,
        (hk_rev μ hμ).1 _ _ hQμ.2.1 d q hq, (hk_rev μ hμ).2.1 d q hq]
    have hP_ru : f1ZEqOn Uinv (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne := fun d q hq => by
      rw [h2_f1ZProd_congr_right hOinv hP_adj d q hq,
        ← (hk_rev μ hμ).2.2.2.2.2.1 0 0 (Q μ) (f1ZAdjoint 0 (Q μ)) hQ_ana hQ_adj_ana d q hq,
        (hk_rev μ hμ).1 _ _ hQμ.2.2.1 d q hq, (hk_rev μ hμ).2.1 d q hq]
    have hP_conj : ∀ m A, f1ZIsAnalytic m Usrc A →
        f1ZEqOn Uinv (phi μ A) (f1ZProd m 0 (f1ZProd 0 m (P μ) (k μ A)) (f1ZAdjoint 0 (P μ))) := by
      intro m A hA d q hq
      have hA_rev : f1ZIsAnalytic m Urev A :=
        ⟨fun d' hd' w hw => hA.1 d' hd' w (hrev_sub hw), hOrev, hCrev,
          fun r => ⟨fun w hw => (hA.2.2.2.1 r).1 w (hrev_sub hw),
            fun w hw c hc => (hA.2.2.2.1 r).2 w (hrev_sub hw) c hc⟩,
          fun K hK hKsub => hA.2.2.2.2 K hK (hKsub.trans hrev_sub)⟩
      have hphiA_ana : f1ZIsAnalytic m Utgt (phi μ A) := ((hphi μ hμ).2.2.2.2.1 m A hA).1
      have hQA_ana : f1ZIsAnalytic m Urev (f1ZProd 0 m (Q μ) A) := by
        simpa only [zero_add] using h2_f1ZProd_analytic hF1 hQ_ana hA_rev
      have h1 : phi μ A d q.1 q.2 = k μ (ψ μ A) d q.1 q.2 :=
        (hk_kInv μ hμ m (phi μ A) hphiA_ana d q hq).symm
      rw [h1, (hk_rev μ hμ).1 _ _ (hQμ.2.2.2.2.1 m A (h2_f1ZIsAnalytic_to_formal hA_rev)) d q hq,
        (hk_rev μ hμ).2.2.2.2.2.1 m 0 (f1ZProd 0 m (Q μ) A) (f1ZAdjoint 0 (Q μ)) hQA_ana hQ_adj_ana d q hq,
        h2_f1ZProd_congr_left hOinv ((hk_rev μ hμ).2.2.2.2.2.1 0 m (Q μ) A hQ_ana hA_rev) d q hq,
        h2_f1ZProd_congr_right hOinv (fun d' q' hq' => (hP_adj d' q' hq').symm) d q hq]
    refine ⟨hP_u, hP_lu, hP_ru, hP_conj, fun P' hP'_ana hP'_u hP'_lu hP'_conj =>
      h2_firstUnit_conj_unique hF1 hInner hOinv (hk_surjY μ hμ) hP_ana hP_u hP_lu hP_ru
        hP'_ana hP'_u hP'_lu hP'_conj⟩
  · -- Pairwise comparison U21 = P2 P1^*: uniqueness, identity, inverse, and triangle coherence
    intro phi1 phi2 phi3 P1 P2 P3 hall μ hμ
    rcases hall μ hμ with
      ⟨hP1, hP1u, hP1l, hP1r, hP2, hP2u, hP2l, hP2r, hP3, hP3u, hP3l, hP3r, hconj⟩
    let U21 := f1ZProd 0 0 (P2 μ) (f1ZAdjoint 0 (P1 μ))
    let U32 := f1ZProd 0 0 (P3 μ) (f1ZAdjoint 0 (P2 μ))
    let U31 := f1ZProd 0 0 (P3 μ) (f1ZAdjoint 0 (P1 μ))
    let U12 := f1ZProd 0 0 (P1 μ) (f1ZAdjoint 0 (P2 μ))
    have hP1a := h2_f1ZAdjoint_analytic hF1 hP1
    have hP2a := h2_f1ZAdjoint_analytic hF1 hP2
    have hP3a := h2_f1ZAdjoint_analytic hF1 hP3
    have hU21_ana : f1ZIsAnalytic 0 Uinv U21 := by
      simpa only [zero_add] using h2_f1ZProd_analytic hF1 hP2 hP1a
    have hU21_adj : f1ZEqOn Uinv (f1ZAdjoint 0 U21) U12 := fun d q hq => by
      have h1 := h2_f1ZAdjoint_prod hF1 hP2 hP1a d q hq
      simp only [zero_add] at h1
      rw [h1, h2_f1ZProd_congr_left hOinv (h2_f1ZAdjoint_invol hF1 hP1) d q hq]
    have hU12_ana : f1ZIsAnalytic 0 Uinv U12 := by
      simpa only [zero_add] using h2_f1ZProd_analytic hF1 hP1 hP2a
    have hU21_lu : f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 U21) U21) f1ZOne := fun d q hq => by
      have h1 : f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P2 μ)) U21) (f1ZAdjoint 0 (P1 μ)) := fun d' q' hq' => by
        have ha := h2_f1ZProd_assoc hF1 hP2a hP2 hP1a d' q' hq'
        simp only [zero_add] at ha
        rw [← ha, h2_f1ZProd_congr_left hOinv hP2l d' q' hq', h2_f1ZProd_one_left hF1 hP1a d' q' hq']
      rw [h2_f1ZProd_congr_left hOinv hU21_adj d q hq]
      have ha1 := h2_f1ZProd_assoc hF1 hP1 hP2a hU21_ana d q hq
      simp only [zero_add] at ha1
      rw [ha1, h2_f1ZProd_congr_right hOinv h1 d q hq, hP1r d q hq]
    have hU21_ru : f1ZEqOn Uinv (f1ZProd 0 0 U21 (f1ZAdjoint 0 U21)) f1ZOne := fun d q hq => by
      have h1 : f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P1 μ)) U12) (f1ZAdjoint 0 (P2 μ)) := fun d' q' hq' => by
        have ha := h2_f1ZProd_assoc hF1 hP1a hP1 hP2a d' q' hq'
        simp only [zero_add] at ha
        rw [← ha, h2_f1ZProd_congr_left hOinv hP1l d' q' hq', h2_f1ZProd_one_left hF1 hP2a d' q' hq']
      rw [h2_f1ZProd_congr_right hOinv hU21_adj d q hq]
      have ha1 := h2_f1ZProd_assoc hF1 hP2 hP1a hU12_ana d q hq
      simp only [zero_add] at ha1
      rw [ha1, h2_f1ZProd_congr_right hOinv h1 d q hq, hP2r d q hq]
    -- Helper: Ad(U')(phi1 μ A) = Ad(U' P1 μ)(k μ A)
    have hAd_comp_P1 : ∀ (U' : F1ZSym),
        f1ZIsAnalytic 0 Uinv U' →
        ∀ m A, f1ZIsAnalytic m Urev A →
          f1ZEqOn Uinv
            (f1ZProd m 0 (f1ZProd 0 m U' (phi1 μ A)) (f1ZAdjoint 0 U'))
            (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 U' (P1 μ)) (k μ A))
              (f1ZAdjoint 0 (f1ZProd 0 0 U' (P1 μ)))) := by
      intro U' hU' m A hA d q hq
      have hU'a := h2_f1ZAdjoint_analytic hF1 hU'
      have hkA : f1ZIsAnalytic m Uinv (k μ A) := ((hk_rev μ hμ).2.2.2.2.1 m A hA).1
      have hP1kA : f1ZIsAnalytic m Uinv (f1ZProd 0 m (P1 μ) (k μ A)) := by
        simpa only [zero_add] using h2_f1ZProd_analytic hF1 hP1 hkA
      have hU'P1 : f1ZIsAnalytic 0 Uinv (f1ZProd 0 0 U' (P1 μ)) := by
        simpa only [zero_add] using h2_f1ZProd_analytic hF1 hU' hP1
      have hU'P1kA : f1ZIsAnalytic m Uinv (f1ZProd 0 m (f1ZProd 0 0 U' (P1 μ)) (k μ A)) := by
        simpa only [zero_add] using h2_f1ZProd_analytic hF1 hU'P1 hkA
      have hAdj : f1ZEqOn Uinv (f1ZAdjoint 0 (f1ZProd 0 0 U' (P1 μ)))
          (f1ZProd 0 0 (f1ZAdjoint 0 (P1 μ)) (f1ZAdjoint 0 U')) := fun d' q' hq' => by
        simpa only [zero_add] using h2_f1ZAdjoint_prod hF1 hU' hP1 d' q' hq'
      have hL : f1ZEqOn Uinv (f1ZProd 0 m U' (phi1 μ A))
          (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 U' (P1 μ)) (k μ A)) (f1ZAdjoint 0 (P1 μ))) := fun d' q' hq' => by
        rw [h2_f1ZProd_congr_right hOinv (hconj m A hA).1 d' q' hq']
        have ha1 := h2_f1ZProd_assoc hF1 hU' hP1kA hP1a d' q' hq'
        simp only [zero_add, add_zero] at ha1
        rw [← ha1, h2_f1ZProd_congr_left hOinv (fun d'' q'' hq'' => by
          have ha2 := h2_f1ZProd_assoc hF1 hU' hP1 hkA d'' q'' hq''
          simp only [zero_add] at ha2; exact ha2.symm) d' q' hq']
      rw [h2_f1ZProd_congr_left hOinv hL d q hq, h2_f1ZProd_congr_right hOinv hAdj d q hq]
      have ha3 := h2_f1ZProd_assoc hF1 hU'P1kA hP1a hU'a d q hq
      simpa only [add_zero, zero_add] using ha3
    have hU'P1_lu : ∀ (U' : F1ZSym),
        f1ZIsAnalytic 0 Uinv U' →
        f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 U') U') f1ZOne →
        f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 U' (P1 μ))) (f1ZProd 0 0 U' (P1 μ))) f1ZOne := by
      intro U' hU' hU'l d q hq
      have hU'a := h2_f1ZAdjoint_analytic hF1 hU'
      have hU'P1 : f1ZIsAnalytic 0 Uinv (f1ZProd 0 0 U' (P1 μ)) := by
        simpa only [zero_add] using h2_f1ZProd_analytic hF1 hU' hP1
      have hAdj : f1ZEqOn Uinv (f1ZAdjoint 0 (f1ZProd 0 0 U' (P1 μ)))
          (f1ZProd 0 0 (f1ZAdjoint 0 (P1 μ)) (f1ZAdjoint 0 U')) := fun d' q' hq' => by
        simpa only [zero_add] using h2_f1ZAdjoint_prod hF1 hU' hP1 d' q' hq'
      rw [h2_f1ZProd_congr_left hOinv hAdj d q hq]
      have ha1 := h2_f1ZProd_assoc hF1 hP1a hU'a hU'P1 d q hq
      simp only [zero_add] at ha1
      rw [ha1]
      have hmid : f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 U') (f1ZProd 0 0 U' (P1 μ))) (P1 μ) := fun d' q' hq' => by
        have ha2 := h2_f1ZProd_assoc hF1 hU'a hU' hP1 d' q' hq'
        simp only [zero_add] at ha2
        rw [← ha2, h2_f1ZProd_congr_left hOinv hU'l d' q' hq', h2_f1ZProd_one_left hF1 hP1 d' q' hq']
      rw [h2_f1ZProd_congr_right hOinv hmid d q hq, hP1l d q hq]
    refine ⟨hU21_ana, hProd_firstUnit hP2 hP2u hP1a (hAdj_firstUnit hP1 hP1u),
      hU21_lu, hU21_ru, ?_, ?_, ?_, hU21_adj, ?_⟩
    · intro m A hA d q hq
      have hkA : f1ZIsAnalytic m Uinv (k μ A) := ((hk_rev μ hμ).2.2.2.2.1 m A hA).1
      have hP1kA : f1ZIsAnalytic m Uinv (f1ZProd 0 m (P1 μ) (k μ A)) := by
        simpa only [zero_add] using h2_f1ZProd_analytic hF1 hP1 hkA
      have hstep1 : f1ZEqOn Uinv
          (f1ZProd 0 m U21 (f1ZProd m 0 (f1ZProd 0 m (P1 μ) (k μ A)) (f1ZAdjoint 0 (P1 μ))))
          (f1ZProd m 0 (f1ZProd 0 m (P2 μ) (k μ A)) (f1ZAdjoint 0 (P1 μ))) := by
        have hinner : f1ZEqOn Uinv (f1ZProd 0 m U21 (f1ZProd 0 m (P1 μ) (k μ A)))
            (f1ZProd 0 m (P2 μ) (k μ A)) := fun d' q' hq' => by
          have h1 := h2_f1ZProd_assoc hF1 hP2 hP1a hP1kA d' q' hq'
          simp only [zero_add] at h1
          rw [h1, h2_f1ZProd_congr_right hOinv (fun d'' q'' hq'' => by
            have h2' := h2_f1ZProd_assoc hF1 hP1a hP1 hkA d'' q'' hq''
            simp only [zero_add] at h2'
            rw [← h2', h2_f1ZProd_congr_left hOinv hP1l d'' q'' hq'',
              h2_f1ZProd_one_left hF1 hkA d'' q'' hq'']) d' q' hq']
        intro d' q' hq'
        have ha := h2_f1ZProd_assoc hF1 hU21_ana hP1kA hP1a d' q' hq'
        simp only [zero_add, add_zero] at ha
        rw [← ha, h2_f1ZProd_congr_left hOinv hinner d' q' hq']
      have hP2kA : f1ZIsAnalytic m Uinv (f1ZProd 0 m (P2 μ) (k μ A)) := by
        simpa only [zero_add] using h2_f1ZProd_analytic hF1 hP2 hkA
      rw [(hconj m A hA).2.1 d q hq,
        h2_f1ZProd_congr_left hOinv (h2_f1ZProd_congr_right hOinv (hconj m A hA).1) d q hq,
        h2_f1ZProd_congr_left hOinv hstep1 d q hq,
        h2_f1ZProd_congr_right hOinv hU21_adj d q hq]
      have ha1 := h2_f1ZProd_assoc hF1 hP2kA hP1a hU12_ana d q hq
      simp only [add_zero] at ha1
      rw [ha1]
      have hright : f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P1 μ)) U12) (f1ZAdjoint 0 (P2 μ)) := fun d' q' hq' => by
        have ha2 := h2_f1ZProd_assoc hF1 hP1a hP1 hP2a d' q' hq'
        simp only [zero_add] at ha2
        rw [← ha2, h2_f1ZProd_congr_left hOinv hP1l d' q' hq', h2_f1ZProd_one_left hF1 hP2a d' q' hq']
      rw [h2_f1ZProd_congr_right hOinv hright d q hq]
    · -- Uniqueness of U21
      intro U' hU' hU'u hU'l hU'conj
      have hU'P1_ana : f1ZIsAnalytic 0 Uinv (f1ZProd 0 0 U' (P1 μ)) := by
        simpa only [zero_add] using h2_f1ZProd_analytic hF1 hU' hP1
      have hEq : f1ZEqOn Uinv (f1ZProd 0 0 U' (P1 μ)) (P2 μ) :=
        h2_firstUnit_conj_unique hF1 hInner hOinv (hk_surjY μ hμ) hP2 hP2u hP2l hP2r
          hU'P1_ana (hProd_firstUnit hU' hU'u hP1 hP1u) (hU'P1_lu U' hU' hU'l)
          fun m A hA d q hq =>
            (hAd_comp_P1 U' hU' m A hA d q hq).symm.trans
              ((hU'conj m A hA d q hq).symm.trans ((hconj m A hA).2.1 d q hq))
      intro d q hq
      have ha := h2_f1ZProd_assoc hF1 hU' hP1 hP1a d q hq
      simp only [zero_add] at ha
      rw [← h2_f1ZProd_one_right hF1 hU' d q hq, ← h2_f1ZProd_congr_right hOinv hP1r d q hq, ← ha,
        h2_f1ZProd_congr_left hOinv hEq d q hq]
    · -- Uniqueness of identity self-comparison (U' = 1)
      intro U' hU' hU'u hU'l hU'conj
      have hU'P1_ana : f1ZIsAnalytic 0 Uinv (f1ZProd 0 0 U' (P1 μ)) := by
        simpa only [zero_add] using h2_f1ZProd_analytic hF1 hU' hP1
      have hEq : f1ZEqOn Uinv (f1ZProd 0 0 U' (P1 μ)) (P1 μ) :=
        h2_firstUnit_conj_unique hF1 hInner hOinv (hk_surjY μ hμ) hP1 hP1u hP1l hP1r
          hU'P1_ana (hProd_firstUnit hU' hU'u hP1 hP1u) (hU'P1_lu U' hU' hU'l)
          fun m A hA d q hq =>
            (hAd_comp_P1 U' hU' m A hA d q hq).symm.trans
              ((hU'conj m A hA d q hq).symm.trans ((hconj m A hA).1 d q hq))
      intro d q hq
      have ha := h2_f1ZProd_assoc hF1 hU' hP1 hP1a d q hq
      simp only [zero_add] at ha
      rw [← h2_f1ZProd_one_right hF1 hU' d q hq, ← h2_f1ZProd_congr_right hOinv hP1r d q hq, ← ha,
        h2_f1ZProd_congr_left hOinv hEq d q hq, hP1r d q hq]
    · intro d q hq
      have h1 : f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P2 μ)) U21) (f1ZAdjoint 0 (P1 μ)) := fun d' q' hq' => by
        have ha := h2_f1ZProd_assoc hF1 hP2a hP2 hP1a d' q' hq'
        simp only [zero_add] at ha
        rw [← ha, h2_f1ZProd_congr_left hOinv hP2l d' q' hq', h2_f1ZProd_one_left hF1 hP1a d' q' hq']
      have ha1 := h2_f1ZProd_assoc hF1 hP3 hP2a hU21_ana d q hq
      simp only [zero_add] at ha1
      rw [ha1, h2_f1ZProd_congr_right hOinv h1 d q hq]
  · -- Horizontal composition coherence with uniqueness of Ucomp
    intro μ U3 psi1 psi1Inv psi2 E2 E2Inv U1 U2 hμ hO3 hC3 _ hpsi1 hpsi1Inv hpsi1_inv
      hU1 hU1u hU1l hU1r hU2 hU2u hU2l hU2r hpsi2
    let psiU1 : F1ZSym := psi1 U1
    let Ucomp : F1ZSym := f1ZProd 0 0 U2 psiU1
    have hpsiU1_ana : f1ZIsAnalytic 0 U3 psiU1 := (hpsi1.2.2.2.2.1 0 U1 hU1).1
    have hpsiU1_u : f1FirstUnitClass U3 psiU1 := hMap_firstUnit hOinv hCinv hpsi1 hU1 hU1u
    have hU1a : f1ZIsAnalytic 0 Uinv (f1ZAdjoint 0 U1) := h2_f1ZAdjoint_analytic hF1 hU1
    have hU2a : f1ZIsAnalytic 0 U3 (f1ZAdjoint 0 U2) := h2_f1ZAdjoint_analytic hF1 hU2
    have hpsiU1a : f1ZIsAnalytic 0 U3 (f1ZAdjoint 0 psiU1) := h2_f1ZAdjoint_analytic hF1 hpsiU1_ana
    have hpsiU1_adj : f1ZEqOn U3 (f1ZAdjoint 0 psiU1) (psi1 (f1ZAdjoint 0 U1)) := fun d q hq =>
      (hpsi1.2.2.2.2.2.2 0 U1 hU1 d q hq).symm
    have hpsiU1_lu : f1ZEqOn U3 (f1ZProd 0 0 (f1ZAdjoint 0 psiU1) psiU1) f1ZOne := fun d q hq => by
      rw [h2_f1ZProd_congr_left hO3 hpsiU1_adj d q hq,
        ← hpsi1.2.2.2.2.2.1 0 0 (f1ZAdjoint 0 U1) U1 hU1a hU1 d q hq,
        hpsi1.1 _ _ hU1l d q hq, hpsi1.2.1 d q hq]
    have hpsiU1_ru : f1ZEqOn U3 (f1ZProd 0 0 psiU1 (f1ZAdjoint 0 psiU1)) f1ZOne := fun d q hq => by
      rw [h2_f1ZProd_congr_right hO3 hpsiU1_adj d q hq,
        ← hpsi1.2.2.2.2.2.1 0 0 U1 (f1ZAdjoint 0 U1) hU1 hU1a d q hq,
        hpsi1.1 _ _ hU1r d q hq, hpsi1.2.1 d q hq]
    have hUcomp_ana : f1ZIsAnalytic 0 U3 Ucomp := by
      simpa only [zero_add] using h2_f1ZProd_analytic hF1 hU2 hpsiU1_ana
    have hUcomp_u : f1FirstUnitClass U3 Ucomp := hProd_firstUnit hU2 hU2u hpsiU1_ana hpsiU1_u
    have hUcomp_adj : f1ZEqOn U3 (f1ZAdjoint 0 Ucomp) (f1ZProd 0 0 (f1ZAdjoint 0 psiU1) (f1ZAdjoint 0 U2)) :=
      fun d q hq => by
        have h1 := h2_f1ZAdjoint_prod hF1 hU2 hpsiU1_ana d q hq
        simpa only [zero_add] using h1
    have hUcomp_lu : f1ZEqOn U3 (f1ZProd 0 0 (f1ZAdjoint 0 Ucomp) Ucomp) f1ZOne := fun d q hq => by
      rw [h2_f1ZProd_congr_left hO3 hUcomp_adj d q hq]
      have ha1 := h2_f1ZProd_assoc hF1 hpsiU1a hU2a hUcomp_ana d q hq
      simp only [zero_add] at ha1
      rw [ha1]
      have hmid : f1ZEqOn U3 (f1ZProd 0 0 (f1ZAdjoint 0 U2) Ucomp) psiU1 := fun d' q' hq' => by
        have ha2 := h2_f1ZProd_assoc hF1 hU2a hU2 hpsiU1_ana d' q' hq'
        simp only [zero_add] at ha2
        rw [← ha2, h2_f1ZProd_congr_left hO3 hU2l d' q' hq',
          h2_f1ZProd_one_left hF1 hpsiU1_ana d' q' hq']
      rw [h2_f1ZProd_congr_right hO3 hmid d q hq, hpsiU1_lu d q hq]
    have hUcomp_ru : f1ZEqOn U3 (f1ZProd 0 0 Ucomp (f1ZAdjoint 0 Ucomp)) f1ZOne := fun d q hq => by
      rw [h2_f1ZProd_congr_right hO3 hUcomp_adj d q hq]
      have hprod_a : f1ZIsAnalytic 0 U3 (f1ZProd 0 0 (f1ZAdjoint 0 psiU1) (f1ZAdjoint 0 U2)) := by
        simpa only [zero_add] using h2_f1ZProd_analytic hF1 hpsiU1a hU2a
      have ha1 := h2_f1ZProd_assoc hF1 hU2 hpsiU1_ana hprod_a d q hq
      simp only [zero_add] at ha1
      rw [ha1]
      have hmid : f1ZEqOn U3 (f1ZProd 0 0 psiU1 (f1ZProd 0 0 (f1ZAdjoint 0 psiU1) (f1ZAdjoint 0 U2)))
          (f1ZAdjoint 0 U2) := fun d' q' hq' => by
        have ha2 := h2_f1ZProd_assoc hF1 hpsiU1_ana hpsiU1a hU2a d' q' hq'
        simp only [zero_add] at ha2
        rw [← ha2, h2_f1ZProd_congr_left hO3 hpsiU1_ru d' q' hq',
          h2_f1ZProd_one_left hF1 hU2a d' q' hq']
      rw [h2_f1ZProd_congr_right hO3 hmid d q hq, hU2r d q hq]
    have hUcomp_conj : ∀ m A, f1ZIsAnalytic m Urev A →
        f1ZEqOn U3
          (psi2 (f1ZProd m 0 (f1ZProd 0 m U1 (k μ A)) (f1ZAdjoint 0 U1)))
          (f1ZProd m 0 (f1ZProd 0 m Ucomp (psi1 (k μ A))) (f1ZAdjoint 0 Ucomp)) := by
      intro m A hA d q hq
      have hkA : f1ZIsAnalytic m Uinv (k μ A) := ((hk_rev μ hμ).2.2.2.2.1 m A hA).1
      have hU1kA : f1ZIsAnalytic m Uinv (f1ZProd 0 m U1 (k μ A)) := by
        simpa only [zero_add] using h2_f1ZProd_analytic hF1 hU1 hkA
      have hconjA : f1ZIsAnalytic m Uinv (f1ZProd m 0 (f1ZProd 0 m U1 (k μ A)) (f1ZAdjoint 0 U1)) := by
        simpa only [add_zero] using h2_f1ZProd_analytic hF1 hU1kA hU1a
      have hpsikA : f1ZIsAnalytic m U3 (psi1 (k μ A)) := (hpsi1.2.2.2.2.1 m (k μ A) hkA).1
      have hpsiU1kA : f1ZIsAnalytic m U3 (f1ZProd 0 m psiU1 (psi1 (k μ A))) := by
        simpa only [zero_add] using h2_f1ZProd_analytic hF1 hpsiU1_ana hpsikA
      have hstep_psi1 : f1ZEqOn U3
          (psi1 (f1ZProd m 0 (f1ZProd 0 m U1 (k μ A)) (f1ZAdjoint 0 U1)))
          (f1ZProd m 0 (f1ZProd 0 m psiU1 (psi1 (k μ A))) (f1ZAdjoint 0 psiU1)) := fun d' q' hq' => by
        rw [hpsi1.2.2.2.2.2.1 m 0 _ _ hU1kA hU1a d' q' hq',
          h2_f1ZProd_congr_left hO3 (hpsi1.2.2.2.2.2.1 0 m U1 (k μ A) hU1 hkA) d' q' hq',
          h2_f1ZProd_congr_right hO3 (fun d'' q'' hq'' => (hpsiU1_adj d'' q'' hq'').symm) d' q' hq']
      rw [hpsi2 m _ hconjA d q hq,
        h2_f1ZProd_congr_left hO3 (h2_f1ZProd_congr_right hO3 hstep_psi1) d q hq,
        h2_f1ZProd_congr_right hO3 hUcomp_adj d q hq]
      have hL_assoc : f1ZEqOn U3
          (f1ZProd 0 m U2 (f1ZProd m 0 (f1ZProd 0 m psiU1 (psi1 (k μ A))) (f1ZAdjoint 0 psiU1)))
          (f1ZProd m 0 (f1ZProd 0 m Ucomp (psi1 (k μ A))) (f1ZAdjoint 0 psiU1)) := fun d' q' hq' => by
        have ha1 := h2_f1ZProd_assoc hF1 hU2 hpsiU1kA hpsiU1a d' q' hq'
        simp only [zero_add, add_zero] at ha1
        rw [← ha1, h2_f1ZProd_congr_left hO3 (fun d'' q'' hq'' => by
          have ha2' := h2_f1ZProd_assoc hF1 hU2 hpsiU1_ana hpsikA d'' q'' hq''
          simp only [zero_add] at ha2'; exact ha2'.symm) d' q' hq']
      have hUcompkA : f1ZIsAnalytic m U3 (f1ZProd 0 m Ucomp (psi1 (k μ A))) := by
        simpa only [zero_add] using h2_f1ZProd_analytic hF1 hUcomp_ana hpsikA
      rw [h2_f1ZProd_congr_left hO3 hL_assoc d q hq]
      have ha3 := h2_f1ZProd_assoc hF1 hUcompkA hpsiU1a hU2a d q hq
      simpa only [add_zero, zero_add] using ha3
    have hcomp_surjY : ∀ i : Fin 3,
        ∃ A : F1ZSym, f1ZIsAnalytic 0 Urev A ∧ f1ZEqOn U3 (psi1 (k μ A)) (f1ZCoordY i) := by
      intro i
      have hYi : f1ZIsAnalytic 0 U3 (f1ZCoordY i) := h2_f1ZIsAnalytic_coordY hO3 hC3 i
      have hB : f1ZIsAnalytic 0 Utgt (psi1Inv (f1ZCoordY i)) := (hpsi1Inv.2.2.2.2.1 0 _ hYi).1
      refine ⟨kInv μ (psi1Inv (f1ZCoordY i)), ((hkInv μ hμ).2.2.2.2.1 0 _ hB).1, fun d q hq => ?_⟩
      rw [hpsi1.1 _ _ (hk_kInv μ hμ 0 _ hB) d q hq, hpsi1_inv 0 _ hYi d q hq]
    refine ⟨hUcomp_ana, hUcomp_u, hUcomp_lu, hUcomp_ru, hUcomp_conj,
      fun U' hU' hU'u hU'l hU'conj =>
        h2_firstUnit_conj_unique hF1 hInner hO3 hcomp_surjY hUcomp_ana hUcomp_u hUcomp_lu hUcomp_ru
          hU' hU'u hU'l fun m A hA d q hq =>
            (hU'conj m A hA d q hq).symm.trans (hUcomp_conj m A hA d q hq)⟩

/-! ### Part 4a: Holomorphic Duhamel Primitive, Cauchy Gap Bound, and Passive/Translation Generators -/

private lemma h2_fderiv_F1PhasePt_expand (f : F1PhasePt → ℂ) (q v : F1PhasePt) :
    fderiv ℂ f q v =
      ∑ i : Fin 3, (v.1 i * f1DY i f q + v.2 i * f1DP i f q) := by
  have hv : v = ∑ i : Fin 3,
      (v.1 i • (Pi.single i (1 : ℂ), (0 : F1Coord)) +
       v.2 i • ((0 : F1Coord), Pi.single i (1 : ℂ))) := by
    apply Prod.ext <;> (funext j; fin_cases j <;> simp [Fin.sum_univ_three])
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

private lemma h2_hasDerivAt_fin3 {f : ℂ → Fin 3 → ℂ} {f' : Fin 3 → ℂ} {a : ℂ}
    (h0 : HasDerivAt (fun s => f s 0) (f' 0) a)
    (h1 : HasDerivAt (fun s => f s 1) (f' 1) a)
    (h2 : HasDerivAt (fun s => f s 2) (f' 2) a) :
    HasDerivAt f f' a := by
  have heq : f = fun s =>
      (f s 0) • (Pi.single 0 (1 : ℂ) : Fin 3 → ℂ) +
      (f s 1) • (Pi.single 1 (1 : ℂ) : Fin 3 → ℂ) +
      (f s 2) • (Pi.single 2 (1 : ℂ) : Fin 3 → ℂ) := by
    funext s i; fin_cases i <;> simp
  have heq' : f' =
      (f' 0) • (Pi.single 0 (1 : ℂ) : Fin 3 → ℂ) +
      (f' 1) • (Pi.single 1 (1 : ℂ) : Fin 3 → ℂ) +
      (f' 2) • (Pi.single 2 (1 : ℂ) : Fin 3 → ℂ) := by
    funext i; fin_cases i <;> simp
  rw [heq, heq']
  exact ((h0.smul_const _).add (h1.smul_const _)).add (h2.smul_const _)

private lemma h2_hasDerivAt_mk_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : ℂ) (x : E) : HasDerivAt (fun u : ℂ => (u, x)) ((1 : ℂ), (0 : E)) a :=
  (hasDerivAt_id a).prodMk (hasDerivAt_const a x)

private lemma h2_hasDerivAt_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E} {g : ℂ → F} {f' : E} {g' : F} {a : ℂ}
    (hf : HasDerivAt f f' a) (hg : HasDerivAt g g' a) :
    HasDerivAt (fun u => (f u, g u)) (f', g') a :=
  hf.prodMk hg

private lemma h2_hasDerivAt_mk_left_comp {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : ℂ × E → G} {a : ℂ} {x : E} (hf : DifferentiableAt ℂ f (a, x)) :
    HasDerivAt (fun τ : ℂ => f (τ, x)) (fderiv ℂ f (a, x) (1, 0)) a :=
  hf.hasFDerivAt.comp_hasDerivAt a (h2_hasDerivAt_mk_left a x)

private lemma h2_hasFDerivAt_mk_right {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (a : E) (x : F) :
    HasFDerivAt (fun y : F => (a, y)) (ContinuousLinearMap.inr ℂ E F) x :=
  (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)

private lemma h2_fderiv_mk_right {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E × F → G} {a : E} {x : F} (hf : DifferentiableAt ℂ f (a, x)) (v : F) :
    fderiv ℂ (fun y : F => f (a, y)) x v = fderiv ℂ f (a, x) (0, v) := by
  have hfd : HasFDerivAt (fun y : F => f (a, y))
      ((fderiv ℂ f (a, x)).comp (ContinuousLinearMap.inr ℂ E F)) x :=
    hf.hasFDerivAt.comp x (h2_hasFDerivAt_mk_right a x)
  rw [hfd.fderiv]; rfl

private lemma h2_hasDerivAt_iter_dir {D : Set ℂ} {U : Set F1PhasePt}
    (hOD : IsOpen D) (hOU : IsOpen U) (v : F1PhasePt) (n : ℕ) :
    ∀ {f : ℂ → F1PhasePt → ℂ},
      AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => f p.1 p.2) (D ×ˢ U) →
      AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt =>
        ((fun g y => fderiv ℂ g y v)^[n] (f p.1)) p.2) (D ×ˢ U) ∧
      ∀ a ∈ D, ∀ x ∈ U,
        HasDerivAt (fun u => ((fun g y => fderiv ℂ g y v)^[n] (f u)) x)
          (((fun g y => fderiv ℂ g y v)^[n] (fun y => deriv (fun u => f u y) a)) x) a := by
  induction n with
  | zero =>
    intro f hf
    refine ⟨hf, fun a ha x hx => ?_⟩
    have hcomp : AnalyticAt ℂ (fun u => f u x) a :=
      AnalyticAt.comp (f := fun u : ℂ => (u, x)) (hf (a, x) ⟨ha, hx⟩)
        (h2_analyticAt_prod analyticAt_id analyticAt_const)
    exact hcomp.differentiableAt.hasDerivAt
  | succ n ih =>
    intro f hf
    obtain ⟨hG_ana, hG_der⟩ := ih hf
    let G : ℂ × F1PhasePt → ℂ := fun p => ((fun g y => fderiv ℂ g y v)^[n] (f p.1)) p.2
    have hdir_eq : ∀ p ∈ D ×ˢ U,
        fderiv ℂ (fun y => G (p.1, y)) p.2 v = fderiv ℂ G p (0, v) := fun p hp =>
      h2_fderiv_mk_right (hG_ana p hp).differentiableAt v
    have hstep_ana : AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt =>
        ((fun g y => fderiv ℂ g y v)^[n + 1] (f p.1)) p.2) (D ×ˢ U) := by
      intro p hp
      have hev : (fun q : ℂ × F1PhasePt => ((fun g y => fderiv ℂ g y v)^[n + 1] (f q.1)) q.2) =ᶠ[𝓝 p]
          fun q => fderiv ℂ G q (0, v) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨D ×ˢ U, (hOD.prod hOU).mem_nhds hp, fun q hq => by
            dsimp only
            rw [Function.iterate_succ_apply']
            exact hdir_eq q hq⟩
      exact (DirectionalDerivatives.analyticAt_directional (hG_ana p hp) (0, v)).congr hev.symm
    refine ⟨hstep_ana, fun a ha x hx => ?_⟩
    have hcomp : AnalyticAt ℂ
        (fun u => ((fun g y => fderiv ℂ g y v)^[n + 1] (f u)) x) a :=
      AnalyticAt.comp (f := fun u : ℂ => (u, x)) (hstep_ana (a, x) ⟨ha, hx⟩)
        (h2_analyticAt_prod analyticAt_id analyticAt_const)
    have hderiv_lhs : deriv (fun u => ((fun g y => fderiv ℂ g y v)^[n + 1] (f u)) x) a =
        fderiv ℂ (fun q => fderiv ℂ G q (0, v)) (a, x) (1, 0) := by
      have hev : (fun u => ((fun g y => fderiv ℂ g y v)^[n + 1] (f u)) x) =ᶠ[𝓝 a]
          fun u => fderiv ℂ G (u, x) (0, v) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨D, hOD.mem_nhds ha, fun u hu => by
            dsimp only
            rw [Function.iterate_succ_apply']
            exact hdir_eq (u, x) ⟨hu, hx⟩⟩
      rw [hev.deriv_eq]
      have hfd := (DirectionalDerivatives.analyticAt_directional (hG_ana (a, x) ⟨ha, hx⟩)
        (0, v)).differentiableAt.hasFDerivAt.comp_hasDerivAt a (h2_hasDerivAt_mk_left a x)
      exact hfd.deriv
    have hcomm := DirectionalDerivatives.directional_commute (hG_ana (a, x) ⟨ha, hx⟩) (1, 0) (0, v)
    have hderiv_rhs : fderiv ℂ (fun q => fderiv ℂ G q (1, 0)) (a, x) (0, v) =
        ((fun g y => fderiv ℂ g y v)^[n + 1] (fun y => deriv (fun u => f u y) a)) x := by
      rw [Function.iterate_succ_apply']
      have h1 : fderiv ℂ (fun q => fderiv ℂ G q (1, 0)) (a, x) (0, v) =
          fderiv ℂ (fun y => fderiv ℂ G (a, y) (1, 0)) x v :=
        (h2_fderiv_mk_right (DirectionalDerivatives.analyticAt_directional (hG_ana (a, x) ⟨ha, hx⟩) (1, 0)).differentiableAt v).symm
      rw [h1]
      have hev : (fun y => fderiv ℂ G (a, y) (1, 0)) =ᶠ[𝓝 x]
          ((fun g y => fderiv ℂ g y v)^[n] (fun y => deriv (fun u => f u y) a)) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hx, fun y hy => by
          have hfd_t := (hG_ana (a, y) ⟨ha, hy⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt a
            (h2_hasDerivAt_mk_left a y)
          exact hfd_t.deriv.symm.trans (hG_der a ha y hy).deriv⟩
      rw [hev.fderiv_eq]
    have heq_val : deriv (fun u => ((fun g y => fderiv ℂ g y v)^[n + 1] (f u)) x) a =
        ((fun g y => fderiv ℂ g y v)^[n + 1] (fun y => deriv (fun u => f u y) a)) x :=
      hderiv_lhs.trans (hcomm.trans hderiv_rhs)
    rw [← heq_val]
    exact hcomp.differentiableAt.hasDerivAt

private lemma h2_iter_dir_congr {U : Set F1PhasePt} (hOU : IsOpen U) (v : F1PhasePt) (n : ℕ)
    {g1 g2 : F1PhasePt → ℂ} (hEq : Set.EqOn g1 g2 U) :
    Set.EqOn ((fun g y => fderiv ℂ g y v)^[n] g1) ((fun g y => fderiv ℂ g y v)^[n] g2) U :=
  h2_iter_congr (fun f1 f2 h x hx => by
    have hev : f1 =ᶠ[𝓝 x] f2 := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hx, h⟩
    exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (hev.fderiv_eq (𝕜 := ℂ))) n g1 g2 hEq

private lemma h2_hasDerivAt_f1IterY {D : Set ℂ} {U : Set F1PhasePt}
    (hOD : IsOpen D) (hOU : IsOpen U) (α : Fin 3 → ℕ)
    {f df : ℂ → F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => f p.1 p.2) (D ×ˢ U))
    (hdf : ∀ a ∈ D, ∀ x ∈ U, HasDerivAt (fun u => f u x) (df a x) a) :
    AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => f1IterY α (f p.1) p.2) (D ×ˢ U) ∧
    ∀ a ∈ D, ∀ x ∈ U,
      HasDerivAt (fun u => f1IterY α (f u) x) (f1IterY α (df a) x) a := by
  have h0 := h2_hasDerivAt_iter_dir (f := f) hOD hOU (Pi.single 0 1, (0 : F1Coord)) (α 0) hf
  have h1 := h2_hasDerivAt_iter_dir (f := fun u => (f1DY 0)^[α 0] (f u)) hOD hOU
    (Pi.single 1 1, (0 : F1Coord)) (α 1) h0.1
  have h2 := h2_hasDerivAt_iter_dir (f := fun u => (f1DY 1)^[α 1] ((f1DY 0)^[α 0] (f u))) hOD hOU
    (Pi.single 2 1, (0 : F1Coord)) (α 2) h1.1
  refine ⟨h2.1, fun a ha x hx => ?_⟩
  have hraw := h2.2 a ha x hx
  have heq0 : Set.EqOn (fun y => deriv (fun u => f u y) a) (df a) U :=
    fun y hy => (hdf a ha y hy).deriv
  have heq1 : Set.EqOn (fun y => deriv (fun u => ((f1DY 0)^[α 0] (f u)) y) a)
      ((f1DY 0)^[α 0] (df a)) U := fun y hy =>
    (h0.2 a ha y hy).deriv.trans
      (h2_iter_dir_congr hOU (Pi.single 0 1, (0 : F1Coord)) (α 0) heq0 hy)
  have heq2 : Set.EqOn (fun y => deriv (fun u => ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] (f u))) y) a)
      ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] (df a))) U := fun y hy =>
    (h1.2 a ha y hy).deriv.trans
      (h2_iter_dir_congr hOU (Pi.single 1 1, (0 : F1Coord)) (α 1) heq1 hy)
  have hfin := h2_iter_dir_congr hOU (Pi.single 2 1, (0 : F1Coord)) (α 2) heq2 hx
  exact hraw.congr_deriv hfin

private lemma h2_hasDerivAt_f1IterP {D : Set ℂ} {U : Set F1PhasePt}
    (hOD : IsOpen D) (hOU : IsOpen U) (α : Fin 3 → ℕ)
    {f df : ℂ → F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => f p.1 p.2) (D ×ˢ U))
    (hdf : ∀ a ∈ D, ∀ x ∈ U, HasDerivAt (fun u => f u x) (df a x) a) :
    AnalyticOnNhd ℂ (fun p : ℂ × F1PhasePt => f1IterP α (f p.1) p.2) (D ×ˢ U) ∧
    ∀ a ∈ D, ∀ x ∈ U,
      HasDerivAt (fun u => f1IterP α (f u) x) (f1IterP α (df a) x) a := by
  have h0 := h2_hasDerivAt_iter_dir (f := f) hOD hOU ((0 : F1Coord), Pi.single 0 1) (α 0) hf
  have h1 := h2_hasDerivAt_iter_dir (f := fun u => (f1DP 0)^[α 0] (f u)) hOD hOU
    ((0 : F1Coord), Pi.single 1 1) (α 1) h0.1
  have h2 := h2_hasDerivAt_iter_dir (f := fun u => (f1DP 1)^[α 1] ((f1DP 0)^[α 0] (f u))) hOD hOU
    ((0 : F1Coord), Pi.single 2 1) (α 2) h1.1
  refine ⟨h2.1, fun a ha x hx => ?_⟩
  have hraw := h2.2 a ha x hx
  have heq0 : Set.EqOn (fun y => deriv (fun u => f u y) a) (df a) U :=
    fun y hy => (hdf a ha y hy).deriv
  have heq1 : Set.EqOn (fun y => deriv (fun u => ((f1DP 0)^[α 0] (f u)) y) a)
      ((f1DP 0)^[α 0] (df a)) U := fun y hy =>
    (h0.2 a ha y hy).deriv.trans
      (h2_iter_dir_congr hOU ((0 : F1Coord), Pi.single 0 1) (α 0) heq0 hy)
  have heq2 : Set.EqOn (fun y => deriv (fun u => ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] (f u))) y) a)
      ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] (df a))) U := fun y hy =>
    (h1.2 a ha y hy).deriv.trans
      (h2_iter_dir_congr hOU ((0 : F1Coord), Pi.single 1 1) (α 1) heq1 hy)
  have hfin := h2_iter_dir_congr hOU ((0 : F1Coord), Pi.single 2 1) (α 2) heq2 hx
  exact hraw.congr_deriv hfin

private lemma h2_hasDerivAt_f1ZAdjoint {D : Set ℂ} {U : Set F1PhasePt} {m : ℤ}
    {I dI : ℂ → F1ZSym}
    (hI : h2FamilyIsFormalAnalytic m D U I)
    (hdI : ∀ a ∈ D, ∀ d : ℤ, ∀ q ∈ U, HasDerivAt (fun u => I u d q.1 q.2) (dI a d q.1 q.2) a) :
    ∀ a ∈ D, ∀ d : ℤ, ∀ q ∈ U,
      HasDerivAt (fun u => f1ZAdjoint m (I u) d q.1 q.2) (f1ZAdjoint m (dI a) d q.1 q.2) a := by
  intro a ha d q hq
  simp only [f1ZAdjoint, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropAdjoint, f1MultiSum]
    refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun a0 _ =>
      HasDerivAt.fun_sum fun a1 _ => ?_
    let α : Fin 3 → ℕ := ![a0, a1, (m - d).toNat - r - a0 - a1]
    have hneg_ana : AnalyticOnNhd ℂ
        (fun p : ℂ × F1PhasePt => f1NegMom (f1Piece (f1ToDrop m (I p.1)) r) p.2) (D ×ˢ U) := by
      intro p hp
      have hneg_mem : (p.1, (p.2.1, -p.2.2)) ∈ D ×ˢ U := by
        refine ⟨hp.1, ?_⟩
        have := hI.2.2.1 p.2 hp.2 (-1) (by norm_num)
        simpa using this
      have hlin : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => (x.1, (x.2.1, -x.2.2))) p :=
        h2_analyticAt_prod analyticAt_fst
          (((ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod
            (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))).analyticAt p.2 |>.comp analyticAt_snd)
      exact AnalyticAt.comp (f := fun x : ℂ × F1PhasePt => (x.1, (x.2.1, -x.2.2)))
        ((hI.2.2.2.2 r).1 _ hneg_mem) hlin
    have hneg_der : ∀ t ∈ D, ∀ w ∈ U,
        HasDerivAt (fun u => f1NegMom (f1Piece (f1ToDrop m (I u)) r) w)
          (f1NegMom (f1Piece (f1ToDrop m (dI t)) r) w) t := fun t ht w hw => by
      have hwneg : (w.1, -w.2) ∈ U := by
        have := hI.2.2.1 w hw (-1) (by norm_num); simpa using this
      exact hdI t ht (m - r) (w.1, -w.2) hwneg
    have hY := h2_hasDerivAt_f1IterY (f := fun u => f1NegMom (f1Piece (f1ToDrop m (I u)) r))
      (df := fun t => f1NegMom (f1Piece (f1ToDrop m (dI t)) r)) hI.1 hI.2.1 α hneg_ana hneg_der
    have hP := h2_hasDerivAt_f1IterP (f := fun u => f1IterY α (f1NegMom (f1Piece (f1ToDrop m (I u)) r)))
      (df := fun t => f1IterY α (f1NegMom (f1Piece (f1ToDrop m (dI t)) r))) hI.1 hI.2.1 α hY.1 hY.2
    exact (hP.2 a ha q hq).const_mul _
  · exact hasDerivAt_const a (0 : ℂ)

private lemma h2_hasDerivAt_f1ZComm_left {D : Set ℂ} {U : Set F1PhasePt} {m n : ℤ}
    {I dI : ℂ → F1ZSym} {P : F1ZSym}
    (hI : h2FamilyIsFormalAnalytic m D U I)
    (hdI : ∀ a ∈ D, ∀ d : ℤ, ∀ q ∈ U, HasDerivAt (fun u => I u d q.1 q.2) (dI a d q.1 q.2) a) :
    ∀ a ∈ D, ∀ d : ℤ, ∀ q ∈ U,
      HasDerivAt (fun u => f1ZComm m n (I u) P d q.1 q.2) (f1ZComm m n (dI a) P d q.1 q.2) a := by
  intro a ha d q hq
  have hL : HasDerivAt (fun u => f1ZProd m n (I u) P d q.1 q.2)
      (f1ZProd m n (dI a) P d q.1 q.2) a := by
    simp only [f1ZProd, f1OfDrop]
    split_ifs with hd
    · simp only [f1DropProd, f1MultiSum]
      refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun s _ =>
        HasDerivAt.fun_sum fun a0 _ => HasDerivAt.fun_sum fun a1 _ => ?_
      let α : Fin 3 → ℕ := ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      have hP_der := (h2_hasDerivAt_f1IterP (f := fun u => f1Piece (f1ToDrop m (I u)) r)
        (df := fun t => f1Piece (f1ToDrop m (dI t)) r) hI.1 hI.2.1 α (hI.2.2.2.2 r).1
        (fun t ht w hw => hdI t ht (m - r) w hw)).2 a ha q hq
      exact (hP_der.const_mul _).mul_const _
    · exact hasDerivAt_const a (0 : ℂ)
  have hR : HasDerivAt (fun u => f1ZProd n m P (I u) d q.1 q.2)
      (f1ZProd n m P (dI a) d q.1 q.2) a := by
    simp only [f1ZProd, f1OfDrop]
    split_ifs with hd
    · simp only [f1DropProd, f1MultiSum]
      refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun s _ =>
        HasDerivAt.fun_sum fun a0 _ => HasDerivAt.fun_sum fun a1 _ => ?_
      let α : Fin 3 → ℕ := ![a0, a1, (n + m - d).toNat - r - s - a0 - a1]
      have hY_der := (h2_hasDerivAt_f1IterY (f := fun u => f1Piece (f1ToDrop m (I u)) s)
        (df := fun t => f1Piece (f1ToDrop m (dI t)) s) hI.1 hI.2.1 α (hI.2.2.2.2 s).1
        (fun t ht w hw => hdI t ht (m - s) w hw)).2 a ha q hq
      exact hY_der.const_mul _
    · exact hasDerivAt_const a (0 : ℂ)
  exact hL.sub hR

private lemma h2_ball_const_of_deriv_zero {R : ℝ} (_hR : 0 < R) {F : ℂ → ℂ}
    (hF : ∀ u ∈ Metric.ball (0 : ℂ) R, HasDerivAt F 0 u) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) R) :
    F t = F 0 := by
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => F (((x : ℝ) : ℂ) * t)) 0 s := by
    intro s hs
    have hmem : ((s : ℝ) : ℂ) * t ∈ Metric.ball (0 : ℂ) R := by
      simp only [Metric.mem_ball, dist_zero_right] at ht ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg t) hs.2).trans_lt ht
    have hlin : HasDerivAt (fun x : ℝ => ((x : ℝ) : ℂ) * t) t s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const t
    have hcomp := ((hF _ hmem).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hlin
    exact hcomp.congr_deriv (by simp)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => F (((x : ℝ) : ℂ) * t)) (s := Set.Icc (0 : ℝ) 1)
    (f' := fun _ => (0 : ℂ)) (C := 0)
    (fun s hs => (hseg s hs).hasDerivWithinAt)
    (fun _ _ => by simp) (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, Complex.ofReal_one, one_mul,
    Complex.ofReal_zero] at hmvt
  exact hmvt

private lemma h2_iter3_kill2 {D : Fin 3 → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hzero : ∀ (i : Fin 3) (n : ℕ), (D i)^[n] (fun _ => (0 : ℂ)) = fun _ => 0)
    {H : F1PhasePt → ℂ} (hkill : ∀ i j : Fin 3, D i (D j H) = fun _ => 0)
    (α : Fin 3 → ℕ) (hα : 2 ≤ α 0 + α 1 + α 2) :
    (D 2)^[α 2] ((D 1)^[α 1] ((D 0)^[α 0] H)) = fun _ => 0 := by
  by_cases h0 : 2 ≤ α 0
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h0
    rw [show α 0 = k + 1 + 1 by omega, Function.iterate_succ_apply, Function.iterate_succ_apply,
      hkill 0 0, hzero, hzero, hzero]
  · by_cases h01 : α 0 = 1
    · rw [h01, Function.iterate_one]
      by_cases h1 : 1 ≤ α 1
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
        rw [show α 1 = k + 1 by omega, Function.iterate_succ_apply, hkill 1 0, hzero, hzero]
      · have h2 : 1 ≤ α 2 := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
        rw [show α 1 = 0 by omega, Function.iterate_zero_apply,
          show α 2 = k + 1 by omega, Function.iterate_succ_apply, hkill 2 0, hzero]
    · have hz0 : α 0 = 0 := by omega
      rw [hz0, Function.iterate_zero_apply]
      by_cases h1 : 2 ≤ α 1
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
        rw [show α 1 = k + 1 + 1 by omega, Function.iterate_succ_apply,
          Function.iterate_succ_apply, hkill 1 1, hzero, hzero]
      · by_cases h11 : α 1 = 1
        · have h2 : 1 ≤ α 2 := by omega
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
          rw [h11, Function.iterate_one, show α 2 = k + 1 by omega,
            Function.iterate_succ_apply, hkill 2 1, hzero]
        · have h2 : 2 ≤ α 2 := by omega
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
          rw [show α 1 = 0 by omega, Function.iterate_zero_apply,
            show α 2 = k + 1 + 1 by omega, Function.iterate_succ_apply,
            Function.iterate_succ_apply, hkill 2 2, hzero]

private lemma h2_contactTransGen_deriv_identities (a a' : H2ContactPt) :
    let H : F1PhasePt → ℂ := fun q =>
      (a'.1 + a.2.2 0 * a'.2.1 0 + a.2.2 1 * a'.2.1 1 -
        a'.2.2 0 * q.1 1 - a'.2.2 1 * q.1 2) * q.2 0 +
        a'.2.1 0 * q.2 1 + a'.2.1 1 * q.2 2
    (∀ q : F1PhasePt, AnalyticAt ℂ H q) ∧
    (∀ q : F1PhasePt,
      f1DY 0 H q = 0 ∧
      f1DY 1 H q = -a'.2.2 0 * q.2 0 ∧
      f1DY 2 H q = -a'.2.2 1 * q.2 0 ∧
      f1DP 0 H q = a'.1 + a.2.2 0 * a'.2.1 0 + a.2.2 1 * a'.2.1 1 -
        a'.2.2 0 * q.1 1 - a'.2.2 1 * q.1 2 ∧
      f1DP 1 H q = a'.2.1 0 ∧
      f1DP 2 H q = a'.2.1 1) ∧
    (∀ α : Fin 3 → ℕ, 2 ≤ α 0 + α 1 + α 2 → ∀ q : F1PhasePt,
      f1IterP α H q = 0 ∧ f1IterY α H q = 0) ∧
    (∀ α : Fin 3 → ℕ, α ≠ 0 → ∀ q : F1PhasePt,
      f1IterP α (f1IterY α (f1NegMom H)) q = 0) := by
  intro H
  let pY : Fin 3 → F1PhasePt →L[ℂ] ℂ := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
  let pP : Fin 3 → F1PhasePt →L[ℂ] ℂ := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  have hH_ana : ∀ q : F1PhasePt, AnalyticAt ℂ H q := fun q =>
    (((((analyticAt_const.sub (analyticAt_const.mul ((pY 1).analyticAt q))).sub
      (analyticAt_const.mul ((pY 2).analyticAt q))).mul ((pP 0).analyticAt q)).add
      (analyticAt_const.mul ((pP 1).analyticAt q))).add (analyticAt_const.mul ((pP 2).analyticAt q)))
  have hfdH : ∀ q v : F1PhasePt, fderiv ℂ H q v =
      (-a'.2.2 0 * v.1 1 - a'.2.2 1 * v.1 2) * q.2 0 +
      (a'.1 + a.2.2 0 * a'.2.1 0 + a.2.2 1 * a'.2.1 1 -
        a'.2.2 0 * q.1 1 - a'.2.2 1 * q.1 2) * v.2 0 +
      a'.2.1 0 * v.2 1 + a'.2.1 1 * v.2 2 := fun q v => by
    have hc := ((hasFDerivAt_const (a'.1 + a.2.2 0 * a'.2.1 0 + a.2.2 1 * a'.2.1 1) q).sub
      ((pY 1).hasFDerivAt.const_mul (a'.2.2 0))).sub ((pY 2).hasFDerivAt.const_mul (a'.2.2 1))
    have hH_fd : HasFDerivAt H
        (((a'.1 + a.2.2 0 * a'.2.1 0 + a.2.2 1 * a'.2.1 1 -
            a'.2.2 0 * q.1 1 - a'.2.2 1 * q.1 2) • pP 0 +
          (pP 0 q) • ((0 : F1PhasePt →L[ℂ] ℂ) - a'.2.2 0 • pY 1 - a'.2.2 1 • pY 2)) +
          a'.2.1 0 • pP 1 + a'.2.1 1 • pP 2) q :=
      ((hc.mul (pP 0).hasFDerivAt).add ((pP 1).hasFDerivAt.const_mul (a'.2.1 0))).add
        ((pP 2).hasFDerivAt.const_mul (a'.2.1 1))
    rw [hH_fd.fderiv]; simp [pY, pP]; ring
  have hfirst : ∀ q : F1PhasePt,
      f1DY 0 H q = 0 ∧ f1DY 1 H q = -a'.2.2 0 * q.2 0 ∧ f1DY 2 H q = -a'.2.2 1 * q.2 0 ∧
      f1DP 0 H q = a'.1 + a.2.2 0 * a'.2.1 0 + a.2.2 1 * a'.2.1 1 -
        a'.2.2 0 * q.1 1 - a'.2.2 1 * q.1 2 ∧
      f1DP 1 H q = a'.2.1 0 ∧ f1DP 2 H q = a'.2.1 1 := fun q => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [f1DY, f1DP, hfdH] <;> simp
  have hzeroY : ∀ (i : Fin 3) (n : ℕ), (f1DY i)^[n] (fun _ => (0 : ℂ)) = fun _ => 0 := fun i n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; funext w; simp [f1DY]
  have hzeroP : ∀ (i : Fin 3) (n : ℕ), (f1DP i)^[n] (fun _ => (0 : ℂ)) = fun _ => 0 := fun i n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; funext w; simp [f1DP]
  have hDY_eq : f1DY 0 H = (fun _ => 0) ∧ f1DY 1 H = (fun w => -a'.2.2 0 * w.2 0) ∧
      f1DY 2 H = (fun w => -a'.2.2 1 * w.2 0) :=
    ⟨funext fun q => (hfirst q).1, funext fun q => (hfirst q).2.1, funext fun q => (hfirst q).2.2.1⟩
  have hDP_eq : f1DP 0 H = (fun w => a'.1 + a.2.2 0 * a'.2.1 0 + a.2.2 1 * a'.2.1 1 -
        a'.2.2 0 * w.1 1 - a'.2.2 1 * w.1 2) ∧
      f1DP 1 H = (fun _ => a'.2.1 0) ∧ f1DP 2 H = (fun _ => a'.2.1 1) :=
    ⟨funext fun q => (hfirst q).2.2.2.1, funext fun q => (hfirst q).2.2.2.2.1,
      funext fun q => (hfirst q).2.2.2.2.2⟩
  have hDP_kill2 : ∀ i j : Fin 3, f1DP i (f1DP j H) = fun _ => 0 := fun i j => by
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [hDP_eq.1]; funext w
      have hfd : HasFDerivAt
          (fun u : F1PhasePt => a'.1 + a.2.2 0 * a'.2.1 0 + a.2.2 1 * a'.2.1 1 -
            a'.2.2 0 * u.1 1 - a'.2.2 1 * u.1 2)
          ((0 : F1PhasePt →L[ℂ] ℂ) - a'.2.2 0 • pY 1 - a'.2.2 1 • pY 2) w :=
        ((hasFDerivAt_const (a'.1 + a.2.2 0 * a'.2.1 0 + a.2.2 1 * a'.2.1 1) w).sub
          ((pY 1).hasFDerivAt.const_mul (a'.2.2 0))).sub ((pY 2).hasFDerivAt.const_mul (a'.2.2 1))
      simp [f1DP, hfd.fderiv, pY]
    · rw [hDP_eq.2.1]; funext w; simp [f1DP]
    · rw [hDP_eq.2.2]; funext w; simp [f1DP]
  have hDY_kill2 : ∀ i j : Fin 3, f1DY i (f1DY j H) = fun _ => 0 := fun i j => by
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [hDY_eq.1]; funext w; simp [f1DY]
    · rw [hDY_eq.2.1]; funext w
      have hfd : HasFDerivAt (fun u : F1PhasePt => -a'.2.2 0 * u.2 0) ((-a'.2.2 0) • pP 0) w :=
        (pP 0).hasFDerivAt.const_mul (-a'.2.2 0)
      rw [f1DY, hfd.fderiv]; simp [pP]
    · rw [hDY_eq.2.2]; funext w
      have hfd : HasFDerivAt (fun u : F1PhasePt => -a'.2.2 1 * u.2 0) ((-a'.2.2 1) • pP 0) w :=
        (pP 0).hasFDerivAt.const_mul (-a'.2.2 1)
      rw [f1DY, hfd.fderiv]; simp [pP]
  have hkill2 : ∀ α : Fin 3 → ℕ, 2 ≤ α 0 + α 1 + α 2 → ∀ q : F1PhasePt,
      f1IterP α H q = 0 ∧ f1IterY α H q = 0 := fun α hα q =>
    ⟨congrFun (h2_iter3_kill2 hzeroP hDP_kill2 α hα) q,
     congrFun (h2_iter3_kill2 hzeroY hDY_kill2 α hα) q⟩
  refine ⟨hH_ana, hfirst, hkill2, fun α hα q => ?_⟩
  have hH_univ : AnalyticOnNhd ℂ H Set.univ := fun w _ => hH_ana w
  have hneg_eq : f1NegMom H = fun w => (-1 : ℂ) * H w := by
    funext w; simp only [f1NegMom, H, Pi.neg_apply]; ring
  have hneg_Y : Set.EqOn (f1IterY α (f1NegMom H)) (fun w => (-1 : ℂ) * f1IterY α H w) Set.univ := by
    rw [hneg_eq]; exact h2_f1IterY_smul isOpen_univ (-1) α hH_univ
  rw [h2_f1IterP_congr isOpen_univ α hneg_Y (Set.mem_univ q),
    h2_f1IterP_smul isOpen_univ (-1) α (h2_f1IterY_ana α hH_univ) (Set.mem_univ q)]
  suffices h : f1IterP α (f1IterY α H) q = 0 by dsimp only; rw [h, mul_zero]
  by_cases hlen : 2 ≤ α 0 + α 1 + α 2
  · rw [show f1IterY α H = fun _ => 0 from funext fun w => (hkill2 α hlen w).2]
    simp only [f1IterP, hzeroP]
  · have hcases : (α 0 = 1 ∧ α 1 = 0 ∧ α 2 = 0) ∨ (α 0 = 0 ∧ α 1 = 1 ∧ α 2 = 0) ∨
        (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 1) := by
      have : α 0 + α 1 + α 2 ≠ 0 := fun hz => hα (by funext i; simp only [Pi.zero_apply]; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> omega)
      omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · simp [f1IterP, f1IterY, h0, h1, h2, hDY_eq.1, f1DP]
    · simp only [f1IterP, f1IterY, h0, h1, h2, Function.iterate_zero_apply, Function.iterate_one, hDY_eq.2.1, f1DP]
      have hfd : HasFDerivAt (fun u : F1PhasePt => -a'.2.2 0 * u.2 0) ((-a'.2.2 0) • pP 0) q :=
        (pP 0).hasFDerivAt.const_mul (-a'.2.2 0)
      rw [hfd.fderiv]; simp [pP]
    · simp only [f1IterP, f1IterY, h0, h1, h2, Function.iterate_zero_apply, Function.iterate_one, hDY_eq.2.2, f1DP]
      have hfd : HasFDerivAt (fun u : F1PhasePt => -a'.2.2 1 * u.2 0) ((-a'.2.2 1) • pP 0) q :=
        (pP 0).hasFDerivAt.const_mul (-a'.2.2 1)
      rw [hfd.fderiv]; simp [pP]

private lemma h2_part4a_duhamel
    (R : ℝ) (U : Set F1PhasePt) (m : ℤ) (g : ℂ → F1ZSym)
    (hR : 0 < R) (hg : h2FamilyIsAnalytic m (Metric.ball (0 : ℂ) R) U g) :
    ∃ I : ℂ → F1ZSym,
      f1ZEqOn U (I 0) f1ZZero ∧
      h2FamilyIsAnalytic m (Metric.ball (0 : ℂ) R) U I ∧
      (∀ t ∈ Metric.ball (0 : ℂ) R, ∀ d : ℤ, ∀ q ∈ U,
        HasDerivAt (fun u => I u d q.1 q.2) (g t d q.1 q.2) t) := by
  let I : ℂ → F1ZSym := fun t d y p =>
    if d ≤ m then ComplexAnalyticPrimitive.primitive (fun u => g u d y p) t else 0
  have hI_eq_int : ∀ (r : ℕ) (t : ℂ) (q : F1PhasePt),
      I t (m - (r : ℤ)) q.1 q.2 =
        t * ∫ s in (0 : ℝ)..1, g ((s : ℂ) * t) (m - (r : ℤ)) q.1 q.2 := fun r t q => by
    have hle : m - (r : ℤ) ≤ m := by omega
    simp only [I, hle, ↓reduceIte, ComplexAnalyticPrimitive.primitive,
      ComplexAnalyticPrimitive.J, ComplexPowerRadialAnalytic.powerRadialIntegral, pow_one]
  refine ⟨I, ?_, ⟨⟨Metric.isOpen_ball, hg.1.2.1, hg.1.2.2.1, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro d q _; simp only [I, f1ZZero]; split_ifs
    · exact ComplexAnalyticPrimitive.primitive_zero _
    · rfl
  · intro t _ d hd q _; simp [I, not_le.mpr hd]
  · intro r
    have hgr := (hg.1.2.2.2.2 r).1
    refine ⟨fun p hp => (analyticAt_fst.mul (h2_radial_int_analytic hg.1.2.1 hgr p hp)).congr
      (Filter.Eventually.of_forall fun q => (hI_eq_int r q.1 q.2).symm), ?_⟩
    · intro t ht q hq c hc
      simp only [f1ZPiece]; rw [hI_eq_int r t (q.1, c • q.2), hI_eq_int r t q]
      have heq_int : (∫ s in (0 : ℝ)..1, g ((s : ℂ) * t) (m - (r : ℤ)) q.1 (c • q.2)) =
          ∫ s in (0 : ℝ)..1, c ^ (m - (r : ℤ)) * g ((s : ℂ) * t) (m - (r : ℤ)) q.1 q.2 :=
        intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le zero_le_one] at hs
          exact (hg.1.2.2.2.2 r).2 ((s : ℂ) * t)
            (ComplexAnalyticPrimitive.linear_scale_mem_ball R t ht s hs) q hq c hc
      rw [heq_int, intervalIntegral.integral_const_mul]; ring
  · intro S K hS hSB hK hKU
    let S_star : Set ℂ := (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ S)
    have hS_star_comp : IsCompact S_star :=
      (isCompact_Icc.prod hS).image ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)
    have hS_star_sub : S_star ⊆ Metric.ball (0 : ℂ) R := by
      rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      exact ComplexAnalyticPrimitive.linear_scale_mem_ball R t (hSB ht) s hs
    obtain ⟨M, A, hM, hA, hG⟩ := hg.2 S_star K hS_star_comp hS_star_sub hK hKU
    refine ⟨R * M, A, mul_nonneg hR.le hM, hA, fun t ht => ⟨mul_nonneg hR.le hM, hA, fun r q hq => ?_⟩⟩
    simp only [f1ToDrop]; rw [hI_eq_int r t q, norm_mul]
    have ht_le : ‖t‖ ≤ R := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hSB ht)
    have hint_le : ‖∫ s in (0 : ℝ)..1, g ((s : ℂ) * t) (m - (r : ℤ)) q.1 q.2‖ ≤
        M * A ^ r * (r.factorial : ℝ) := by
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s : ℝ => g ((s : ℂ) * t) (m - (r : ℤ)) q.1 q.2)
        (C := M * A ^ r * (r.factorial : ℝ)) (a := (0 : ℝ)) (b := 1) fun s hs => by
          rw [Set.uIoc_of_le zero_le_one] at hs
          exact (hG _ ⟨(s, t), ⟨⟨hs.1.le, hs.2⟩, ht⟩, rfl⟩).2.2 r q hq
    calc
      ‖t‖ * ‖∫ s in (0 : ℝ)..1, g ((s : ℂ) * t) (m - (r : ℤ)) q.1 q.2‖
        ≤ R * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul ht_le hint_le (norm_nonneg _) hR.le
      _ = (R * M) * A ^ r * (r.factorial : ℝ) := by ring
  · intro t ht d q hq
    by_cases hd : d ≤ m
    · rw [show (fun u => I u d q.1 q.2) = ComplexAnalyticPrimitive.primitive (fun u => g u d q.1 q.2) from
        funext fun u => by simp [I, hd]]
      have hr_eq : m - ((m - d).toNat : ℤ) = d := by omega
      have hg_u : AnalyticOnNhd ℂ (fun u => g u d q.1 q.2) (Metric.ball (0 : ℂ) R) := fun u hu =>
        AnalyticAt.comp (g := fun x : ℂ × F1PhasePt => g x.1 d x.2.1 x.2.2) (f := fun v : ℂ => (v, q))
          (by simpa only [hr_eq] using (hg.1.2.2.2.2 (m - d).toNat).1 (u, q) ⟨hu, hq⟩)
          (h2_analyticAt_prod analyticAt_id analyticAt_const)
      exact ComplexAnalyticPrimitive.hasDerivAt_primitive R _ hg_u t ht
    · rw [show (fun u => I u d q.1 q.2) = fun _ => (0 : ℂ) from funext fun u => by simp [I, hd],
        hg.1.2.2.2.1 t ht d (lt_of_not_ge hd) q hq]
      exact hasDerivAt_const t (0 : ℂ)

private lemma h2_part4a_cauchy (hCauchy : T_holo_fderiv_cauchy_bound)
    (D_t Ω_μ : Set ℂ) (U K : Set F1PhasePt) (S_t : Set ℂ) (μ0 : ℂ) (r_μ M A : ℝ)
    (B : ℂ → ℂ → F1ZSym)
    (_hOD : IsOpen D_t) (_hOΩ : IsOpen Ω_μ) (_hOU : IsOpen U) (_hCU : f1IsConic U) (hr : 0 < r_μ)
    (hSD : S_t ⊆ D_t) (hBall : Metric.closedBall μ0 r_μ ⊆ Ω_μ) (hKU : K ⊆ U)
    (hAna : h2FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U (fun x : ℂ × ℂ => B x.1 x.2))
    (hGev : f1DropHasUniformGevrey (S_t ×ˢ Metric.closedBall μ0 r_μ) K
      (fun x : ℂ × ℂ => f1ToDrop 1 (B x.1 x.2)) M A) :
    let dB : ℂ → F1ZSym := fun t d y p => deriv (fun μ => B t μ d y p) μ0
    f1DropHasUniformGevrey S_t K (fun t => f1ToDrop 1 (dB t)) (M / r_μ) A := by
  dsimp only
  refine ⟨div_nonneg hGev.1 hr.le, hGev.2.1, fun t ht => ⟨div_nonneg hGev.1 hr.le, hGev.2.1, fun r q hq => ?_⟩⟩
  let f : ℂ → ℂ := fun μ => B t μ (1 - (r : ℤ)) q.1 q.2
  have hf_ana : AnalyticOnNhd ℂ f Ω_μ := fun μ hμ =>
    AnalyticAt.comp (f := fun v : ℂ => ((t, v), q))
      ((hAna.1.2.2.2.2 r).1 ((t, μ), q) ⟨⟨hSD ht, hμ⟩, hKU hq⟩)
      (h2_analyticAt_prod (h2_analyticAt_prod analyticAt_const analyticAt_id) analyticAt_const)
  have hbd := hCauchy ℂ f μ0 r_μ (M * A ^ r * (r.factorial : ℝ)) hr
    (hf_ana.differentiableOn.mono (Metric.ball_subset_closedBall.trans hBall))
    fun z hz => (hGev.2.2 (t, z) ⟨ht, Metric.ball_subset_closedBall hz⟩).2.2 r q hq
  have hder_le : ‖deriv f μ0‖ ≤ ‖fderiv ℂ f μ0‖ := by
    have h1 := (hf_ana μ0 (hBall (Metric.mem_closedBall_self hr.le))).differentiableAt.hasDerivAt
    have h2 : fderiv ℂ f μ0 1 = deriv f μ0 := by rw [h1.hasFDerivAt.fderiv]; simp
    simpa [h2] using (fderiv ℂ f μ0).le_opNorm (1 : ℂ)
  calc
    ‖f1ToDrop 1 (fun d y p => deriv (fun μ => B t μ d y p) μ0) r q.1 q.2‖ = ‖deriv f μ0‖ := rfl
    _ ≤ ‖fderiv ℂ f μ0‖ := hder_le
    _ ≤ (M * A ^ r * (r.factorial : ℝ)) / r_μ := hbd
    _ = (M / r_μ) * A ^ r * (r.factorial : ℝ) := by ring

private lemma h2_part4a_passive
    (R : ℝ) (U : Set F1PhasePt) (k kInv : ℂ → F1ZSym → F1ZSym)
    (B dB I : ℂ → F1ZSym) (dkMu : ℂ → F1ZSym → F1ZSym)
    (E EInv : ℂ → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (hR : 0 < R) (hOpen : IsOpen U) (hConic : f1IsConic U) (_hSub : U ⊆ f1ConicSector)
    (hfam : ∀ t ∈ Metric.ball (0 : ℂ) R,
      f1IsLocalOpMap U U (k t) (E t) ∧ f1IsLocalOpMap U U (kInv t) (EInv t) ∧
      (∀ m P, f1ZIsAnalytic m U P → f1ZEqOn U (kInv t (k t P)) P) ∧
      (∀ m P, f1ZIsAnalytic m U P → f1ZEqOn U (k t (kInv t P)) P) ∧
      f1ZIsAnalytic 1 U (B t) ∧ f1ZIsAnalytic 1 U (dB t) ∧
      f1ZEqOn U (f1ZAdjoint 1 (dB t)) (f1ZSmul (-1) (dB t)))
    (hI_fam : h2FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R) U I)
    (hDuh : h2IsDuhamelPrim (Metric.ball (0 : ℂ) R) U kInv dB I)
    (hdiff : ∀ m P, f1ZIsAnalytic m U P →
      f1ZEqOn U (dkMu 0 P) f1ZZero ∧ (∀ t ∈ Metric.ball (0 : ℂ) R, f1ZIsAnalytic m U (dkMu t P)) ∧
      ∃ Wderiv : ℂ → F1ZSym, (∀ t ∈ Metric.ball (0 : ℂ) R, f1ZIsAnalytic m U (Wderiv t)) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) R, ∀ d : ℤ, ∀ q ∈ U,
          HasDerivAt (fun u => dkMu u P d q.1 q.2)
            (f1ZAdd (f1ZComm 1 m (dB t) (k t P)) (f1ZComm 1 m (B t) (dkMu t P)) d q.1 q.2) t ∧
          HasDerivAt (fun u => kInv u (dkMu u P) d q.1 q.2) (Wderiv t d q.1 q.2) t ∧
          HasDerivAt (fun u => k u (kInv u (dkMu u P)) d q.1 q.2)
            (f1ZAdd (f1ZComm 1 m (B t) (k t (kInv t (dkMu t P)))) (k t (Wderiv t)) d q.1 q.2) t) :
    let Amu : ℂ → F1ZSym := h2PassiveGenerator k I
    f1ZEqOn U (Amu 0) f1ZZero ∧
    (∀ t ∈ Metric.ball (0 : ℂ) R,
      f1ZIsAnalytic 1 U (Amu t) ∧
      f1ZEqOn U (f1ZAdjoint 1 (I t)) (f1ZSmul (-1) (I t)) ∧
      f1ZEqOn U (f1ZAdjoint 1 (Amu t)) (f1ZSmul (-1) (Amu t)) ∧
      ∀ m Q, f1ZIsAnalytic m U Q → f1ZEqOn U (dkMu t (kInv t Q)) (f1ZComm 1 m (Amu t) Q)) := by
  dsimp only
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simp [hR]
  have hI_skew : ∀ t ∈ Metric.ball (0 : ℂ) R, f1ZEqOn U (f1ZAdjoint 1 (I t)) (f1ZSmul (-1) (I t)) := by
    intro t ht d q hq
    have hsub0 : ∀ u ∈ Metric.ball (0 : ℂ) R,
        HasDerivAt (fun v => f1ZAdjoint 1 (I v) d q.1 q.2 - f1ZSmul (-1) (I v) d q.1 q.2) 0 u := by
      intro u hu
      obtain ⟨_, hkInv, _, _, _, hdB, hdBs⟩ := hfam u hu
      have hsub := (h2_hasDerivAt_f1ZAdjoint hI_fam.1 hDuh.2 u hu d q hq).sub
        ((hDuh.2 u hu d q hq).const_mul (-1 : ℂ))
      have h0 : f1ZAdjoint 1 (kInv u (dB u)) d q.1 q.2 - (-1 : ℂ) * kInv u (dB u) d q.1 q.2 = 0 := by
        rw [← hkInv.2.2.2.2.2.2 1 (dB u) hdB d q hq, hkInv.1 _ _ hdBs d q hq, hkInv.2.2.2.1 (-1) (dB u) d q hq]
        simp [f1ZSmul]
      rwa [h0] at hsub
    have hval0 : f1ZAdjoint 1 (I 0) d q.1 q.2 - f1ZSmul (-1) (I 0) d q.1 q.2 = 0 := by
      rw [h2_f1ZAdjoint_congr hOpen hConic hDuh.1 d q hq]
      have hz : f1ZIsAnalytic 1 U f1ZZero :=
        ⟨fun _ _ _ _ => rfl, hOpen, hConic,
          fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩,
          fun _ _ _ => ⟨0, 1, le_refl _, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩
      have h0 : f1ZZero = f1ZSmul 0 f1ZZero := by funext d' y' p'; simp [f1ZZero, f1ZSmul]
      rw [h0, h2_f1ZAdjoint_smul 0 hz d q hq]; simp only [f1ZSmul, hDuh.1 d q hq, f1ZZero]; ring
    exact sub_eq_zero.mp ((h2_ball_const_of_deriv_zero hR hsub0 ht).trans hval0)
  refine ⟨fun d q hq => by
      rw [h2PassiveGenerator, (hfam 0 h0mem).1.1 _ _ hDuh.1 d q hq, h2_f1LocalOpMap_zero (hfam 0 h0mem).1 d q hq],
    fun t ht => ?_⟩
  obtain ⟨hkt, hkInvt, _, hk_kInvt, _, _, _⟩ := hfam t ht
  have hIt_ana : f1ZIsAnalytic 1 U (I t) := h2_family_pointwise hI_fam ht
  refine ⟨(hkt.2.2.2.2.1 1 (I t) hIt_ana).1, hI_skew t ht, fun d q hq => by
      rw [h2PassiveGenerator, ← hkt.2.2.2.2.2.2 1 (I t) hIt_ana d q hq,
        hkt.1 _ _ (hI_skew t ht) d q hq, hkt.2.2.2.1 (-1) (I t) d q hq],
    fun m Q hQ d q hq => ?_⟩
  let P : F1ZSym := kInv t Q
  have hP : f1ZIsAnalytic m U P := (hkInvt.2.2.2.2.1 m Q hQ).1
  obtain ⟨hdk0, hdk_ana, Wderiv, hW_ana, hderivs⟩ := hdiff m P hP
  have hW_eq : ∀ u ∈ Metric.ball (0 : ℂ) R, f1ZEqOn U (Wderiv u) (f1ZComm 1 m (kInv u (dB u)) P) := by
    intro u hu
    obtain ⟨hku, hkInvu, hkInv_ku, hk_kInvu, _, hdBu, _⟩ := hfam u hu
    have hku_W : f1ZEqOn U (k u (Wderiv u)) (f1ZComm 1 m (dB u) (k u P)) := fun d' q' hq' => by
      have hEq : (fun v => k v (kInv v (dkMu v P)) d' q'.1 q'.2) =ᶠ[𝓝 u] fun v => dkMu v P d' q'.1 q'.2 :=
        Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hu) fun v hv =>
          (hfam v hv).2.2.2.1 m (dkMu v P) (hdk_ana v hv) d' q' hq'
      have huniq := ((hderivs u hu d' q' hq').2.2.congr_of_eventuallyEq hEq.symm).unique (hderivs u hu d' q' hq').1
      simp only [f1ZAdd] at huniq
      have hcomm_eq : f1ZComm 1 m (B u) (k u (kInv u (dkMu u P))) d' q'.1 q'.2 =
          f1ZComm 1 m (B u) (dkMu u P) d' q'.1 q'.2 := by
        have hkk := hk_kInvu m (dkMu u P) (hdk_ana u hu)
        simp only [f1ZComm, f1ZSub]
        rw [h2_f1ZProd_congr_right hOpen hkk d' q' hq', h2_f1ZProd_congr_left hOpen hkk d' q' hq']
      rw [hcomm_eq] at huniq; linear_combination huniq
    intro d' q' hq'
    rw [← hkInv_ku m (Wderiv u) (hW_ana u hu) d' q' hq', hkInvu.1 _ _ hku_W d' q' hq',
      h2_f1LocalOpMap_comm hkInvu hdBu (hku.2.2.2.2.1 m P hP).1 d' q' hq']
    simp only [f1ZComm, f1ZSub]
    rw [h2_f1ZProd_congr_right hOpen (hkInv_ku m P hP) d' q' hq',
      h2_f1ZProd_congr_left hOpen (hkInv_ku m P hP) d' q' hq']
  have hkey : f1ZEqOn U (kInv t (dkMu t P)) (f1ZComm 1 m (I t) P) := fun d' q' hq' => by
    have hsub0 : ∀ v ∈ Metric.ball (0 : ℂ) R,
        HasDerivAt (fun w => kInv w (dkMu w P) d' q'.1 q'.2 - f1ZComm 1 m (I w) P d' q'.1 q'.2) 0 v :=
      fun v hv => by
        have h3 := (hderivs v hv d' q' hq').2.1.sub (h2_hasDerivAt_f1ZComm_left (n := m) (P := P) hI_fam.1 hDuh.2 v hv d' q' hq')
        rwa [hW_eq v hv d' q' hq', sub_self] at h3
    have hval0 : kInv 0 (dkMu 0 P) d' q'.1 q'.2 - f1ZComm 1 m (I 0) P d' q'.1 q'.2 = 0 := by
      rw [(hfam 0 h0mem).2.1.1 _ _ hdk0 d' q' hq', h2_f1LocalOpMap_zero (hfam 0 h0mem).2.1 d' q' hq']
      simp only [f1ZComm, f1ZSub]
      rw [h2_f1ZProd_congr_left hOpen hDuh.1 d' q' hq', h2_f1ZProd_congr_right hOpen hDuh.1 d' q' hq',
        h2_f1ZProd_zero_left P hOpen hConic d' q' hq', h2_f1ZProd_zero_right P hOpen hConic d' q' hq']
      simp [f1ZZero]
    exact sub_eq_zero.mp ((h2_ball_const_of_deriv_zero hR hsub0 ht).trans hval0)
  rw [← hk_kInvt m (dkMu t P) (hdk_ana t ht) d q hq, hkt.1 _ _ hkey d q hq,
    h2_f1LocalOpMap_comm hkt hIt_ana hP d q hq]
  simp only [h2PassiveGenerator, f1ZComm, f1ZSub]
  rw [h2_f1ZProd_congr_right hOpen (hk_kInvt m Q hQ) d q hq,
    h2_f1ZProd_congr_left hOpen (hk_kInvt m Q hQ) d q hq]

private lemma h2_part4a_trans (hFac : T_h_2_contact_factor_v1)
    (D : Set ℂ) (a a' : ℂ → H2ContactPt) (U : Set F1PhasePt) (m : ℤ) (P : F1ZSym)
    (_hOD : IsOpen D) (hOU : IsOpen U) (hCU : f1IsConic U) (hSU : U ⊆ f1ConicSector)
    (ha_der : ∀ s ∈ D, HasDerivAt a (a' s) s) (hP : f1ZIsAnalytic m U P)
    (s : ℂ) (hs : s ∈ D) :
    let Atrans : F1ZSym := h2ContactTransGen (a s) (a' s)
    let V : Set F1PhasePt := h2ContactTransPhase (a s) ⁻¹' U
    f1ZIsAnalytic 1 V Atrans ∧
    f1ZEqOn V (f1ZAdjoint 1 Atrans) (f1ZSmul (-1) Atrans) ∧
    ∀ d : ℤ, ∀ q ∈ V,
      HasDerivAt (fun u => h2ContactTransOpLift (a u) P d q.1 q.2)
        (f1ZComm 1 m Atrans (h2ContactTransOpLift (a s) P) d q.1 q.2) s := by
  dsimp only
  let V : Set F1PhasePt := h2ContactTransPhase (a s) ⁻¹' U
  let H : F1PhasePt → ℂ := fun q =>
    ((a' s).1 + (a s).2.2 0 * (a' s).2.1 0 + (a s).2.2 1 * (a' s).2.1 1 -
      (a' s).2.2 0 * q.1 1 - (a' s).2.2 1 * q.1 2) * q.2 0 +
      (a' s).2.1 0 * q.2 1 + (a' s).2.1 1 * q.2 2
  have hp1 := (hFac.1 (a s)).2.2.2.2.2 U hOU hCU hSU
  have hH_id := h2_contactTransGen_deriv_identities (a s) (a' s)
  have hzeroY : ∀ (i : Fin 3) (n : ℕ), (f1DY i)^[n] (fun _ => (0 : ℂ)) = fun _ => 0 := fun i n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; funext w; simp [f1DY]
  have hzeroP : ∀ (i : Fin 3) (n : ℕ), (f1DP i)^[n] (fun _ => (0 : ℂ)) = fun _ => 0 := fun i n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; funext w; simp [f1DP]
  have hA_ana : f1ZIsAnalytic 1 V (h2ContactTransGen (a s) (a' s)) := by
    refine ⟨fun d hd q _ => by simp [h2ContactTransGen, f1OfDrop, not_le.mpr hd],
      hp1.1, hp1.2.1, fun r => ⟨?_, ?_⟩, fun K hK _ => ?_⟩
    · cases r with
      | zero =>
        rw [show f1Piece (f1ToDrop 1 (h2ContactTransGen (a s) (a' s))) 0 = H from
          funext fun q => by simp [f1Piece, f1ToDrop, h2ContactTransGen, f1OfDrop, f1DropQ0, H]]
        exact fun q _ => hH_id.1 q
      | succ r =>
        have hle : 1 - ((r + 1 : ℕ) : ℤ) ≤ 1 := by omega
        have hne : (1 - (1 - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
        rw [show f1Piece (f1ToDrop 1 (h2ContactTransGen (a s) (a' s))) (r + 1) = fun _ => 0 from
          funext fun q => by simp only [f1Piece, f1ToDrop, h2ContactTransGen, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hne]]
        exact analyticOnNhd_const
    · intro q _ c _
      cases r with
      | zero =>
        simp only [f1Piece, f1ToDrop, h2ContactTransGen, f1OfDrop, f1DropQ0,
          Nat.cast_zero, sub_zero, le_refl, ↓reduceIte, sub_self, Int.toNat_zero, zpow_one,
          Pi.smul_apply, smul_eq_mul]; ring
      | succ r =>
        have hle : 1 - ((r + 1 : ℕ) : ℤ) ≤ 1 := by omega
        have hne : (1 - (1 - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
        simp only [f1Piece, f1ToDrop, h2ContactTransGen, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hne, mul_zero]
    · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
        (fun q _ => (hH_id.1 q).continuousAt.continuousWithinAt)
      refine ⟨max C 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
      cases r with
      | zero =>
        rw [show f1ToDrop 1 (h2ContactTransGen (a s) (a' s)) 0 q.1 q.2 = H q from by
          simp [f1ToDrop, h2ContactTransGen, f1OfDrop, f1DropQ0, H]]
        simpa using (hC q hq).trans (le_max_left C 0)
      | succ r =>
        have hle : 1 - ((r + 1 : ℕ) : ℤ) ≤ 1 := by omega
        have hne : (1 - (1 - ((r + 1 : ℕ) : ℤ))).toNat ≠ 0 := by omega
        simp only [f1ToDrop, h2ContactTransGen, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hne, norm_zero]
        positivity
  have hA_skew : f1ZEqOn V (f1ZAdjoint 1 (h2ContactTransGen (a s) (a' s)))
      (f1ZSmul (-1) (h2ContactTransGen (a s) (a' s))) := by
    intro d q _
    simp only [f1ZAdjoint, f1ZSmul, h2ContactTransGen, f1OfDrop]
    split_ifs with hd
    · simp only [f1DropAdjoint, h2_f1ToDrop_ofDrop, f1MultiSum]
      rw [Finset.sum_eq_single 0 (fun r _ hr => Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => by
          rw [show f1NegMom (f1Piece (f1DropQ0 H) r) = fun _ => 0 from
            funext fun w => by simp [f1NegMom, f1Piece, f1DropQ0, hr]]
          simp [f1IterY, f1IterP, hzeroY, hzeroP])
        (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h)]
      cases hto : (1 - d).toNat with
      | zero =>
        simp only [Nat.sub_zero, zero_add, Finset.range_one, Finset.sum_singleton, f1MultiFact,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul,
          f1IterP, f1IterY, Function.iterate_zero_apply, f1NegMom, f1Piece, f1DropQ0, ↓reduceIte,
          Pi.neg_apply]; ring
      | succ k =>
        simp only [Nat.sub_zero, f1DropQ0, Nat.succ_ne_zero, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        have ha0' : a0 ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
        have ha1' : a1 ≤ k + 1 - a0 := by have := Finset.mem_range.mp ha1; omega
        have hne0 : (![a0, a1, k + 1 - a0 - a1] : Fin 3 → ℕ) ≠ 0 := fun h0 => by
          have c0 : a0 = 0 := congrFun h0 0; have c1 : a1 = 0 := congrFun h0 1
          have c2 : k + 1 - a0 - a1 = 0 := congrFun h0 2; omega
        rw [show f1Piece (f1DropQ0 H) 0 = H from rfl, hH_id.2.2.2 _ hne0 q, mul_zero]
    · simp
  refine ⟨hA_ana, hA_skew, fun d q hq => ?_⟩
  have hqU : h2ContactTransPhase (a s) q ∈ U := hq
  have ha_s := ha_der s hs
  have hphi_der : HasDerivAt (fun u => h2ContactTransPhase (a u) q)
      (![(a' s).1 - ((a' s).2.2 0 * q.1 1 + (a' s).2.2 1 * q.1 2), (a' s).2.1 0, (a' s).2.1 1],
       ![0, (a' s).2.2 0 * q.2 0, (a' s).2.2 1 * q.2 0]) s := by
    have hz : HasDerivAt (fun u => (a u).1) ((a' s).1) s :=
      (ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).hasFDerivAt.comp_hasDerivAt s ha_s
    have hq1 : ∀ i : Fin 2, HasDerivAt (fun u => (a u).2.1 i) ((a' s).2.1 i) s := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) i).comp
        ((ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).comp
          (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))))).hasFDerivAt.comp_hasDerivAt s ha_s
    have hp1 : ∀ i : Fin 2, HasDerivAt (fun u => (a u).2.2 i) ((a' s).2.2 i) s := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) i).comp
        ((ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).comp
          (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))))).hasFDerivAt.comp_hasDerivAt s ha_s
    refine h2_hasDerivAt_prod (h2_hasDerivAt_fin3 ?_ ?_ ?_) (h2_hasDerivAt_fin3 ?_ ?_ ?_)
    · exact (((hz.const_add (q.1 0)).sub (((hp1 0).mul_const (q.1 1)).add ((hp1 1).mul_const (q.1 2)))) :
        HasDerivAt (fun u => (h2ContactTransPhase (a u) q).1 0) _ s)
    · exact ((hq1 0).const_add (q.1 1) : HasDerivAt (fun u => (h2ContactTransPhase (a u) q).1 1) _ s)
    · exact ((hq1 1).const_add (q.1 2) : HasDerivAt (fun u => (h2ContactTransPhase (a u) q).1 2) _ s)
    · exact (hasDerivAt_const s (q.2 0) : HasDerivAt (fun u => (h2ContactTransPhase (a u) q).2 0) _ s)
    · exact (((hp1 0).mul_const (q.2 0)).const_add (q.2 1) : HasDerivAt (fun u => (h2ContactTransPhase (a u) q).2 1) _ s)
    · exact (((hp1 1).mul_const (q.2 0)).const_add (q.2 2) : HasDerivAt (fun u => (h2ContactTransPhase (a u) q).2 2) _ s)
  by_cases hd : d ≤ m
  · set Q : F1ZSym := h2ContactTransOpLift (a s) P
    set r0 : ℕ := (m - d).toNat
    have hr0 : m - (r0 : ℤ) = d := by omega
    have hPd_ana : AnalyticOnNhd ℂ (f1ZPiece P d) U := by
      have hp := (hP.2.2.2.1 r0).1
      rwa [show f1Piece (f1ToDrop m P) r0 = f1ZPiece P d from funext fun w => by simp only [f1Piece, f1ToDrop, f1ZPiece, hr0]] at hp
    have hcomp := (hPd_ana _ hqU).differentiableAt.hasFDerivAt.comp_hasDerivAt s hphi_der
    have hcomm_eq : f1ZComm 1 m (h2ContactTransGen (a s) (a' s)) Q d q.1 q.2 = f1Poisson H (f1ZPiece Q d) q := by
      have hle1 : d ≤ 1 + m := by omega
      have hle2 : d ≤ m + 1 := by omega
      have hk_eq : (1 + m - d).toNat = r0 + 1 := by omega
      have hk_eq' : (m + 1 - d).toNat = r0 + 1 := by omega
      simp only [f1ZComm, f1ZSub, f1ZProd, f1OfDrop, hle1, hle2, ↓reduceIte, hk_eq, hk_eq',
        f1DropProd, f1MultiSum, h2ContactTransGen, h2_f1ToDrop_ofDrop]
      rw [Finset.sum_eq_single 0 (fun r _ hr =>
          Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => by
            rw [show f1Piece (f1DropQ0 H) r = fun _ => 0 from funext fun w => by simp [f1Piece, f1DropQ0, hr]]
            simp [f1IterP, hzeroP])
        (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h)]
      have hR_s0 : ∀ r ∈ Finset.range (r0 + 1 + 1),
          (∑ s' ∈ Finset.range (r0 + 1 + 1 - r),
            ∑ a0 ∈ Finset.range (r0 + 1 - r - s' + 1),
              ∑ a1 ∈ Finset.range (r0 + 1 - r - s' + 1 - a0),
                ((f1MultiFact ![a0, a1, r0 + 1 - r - s' - a0 - a1] : ℂ))⁻¹ *
                  f1IterP ![a0, a1, r0 + 1 - r - s' - a0 - a1] (f1Piece (f1ToDrop m Q) r) q *
                  f1IterY ![a0, a1, r0 + 1 - r - s' - a0 - a1] (f1Piece (f1DropQ0 H) s') q) =
          ∑ a0 ∈ Finset.range (r0 + 1 - r + 1),
            ∑ a1 ∈ Finset.range (r0 + 1 - r + 1 - a0),
              ((f1MultiFact ![a0, a1, r0 + 1 - r - a0 - a1] : ℂ))⁻¹ *
                f1IterP ![a0, a1, r0 + 1 - r - a0 - a1] (f1Piece (f1ToDrop m Q) r) q *
                f1IterY ![a0, a1, r0 + 1 - r - a0 - a1] H q := fun r hr => by
        rw [Finset.sum_eq_single 0 (fun s' _ hs' => Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => by
            rw [show f1Piece (f1DropQ0 H) s' = fun _ => 0 from funext fun w => by simp [f1Piece, f1DropQ0, hs']]
            simp [f1IterY, hzeroY])
          (fun h => absurd (Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)) h)]
        simp only [Nat.sub_zero]; rfl
      rw [Finset.sum_congr rfl hR_s0]
      simp only [Nat.sub_zero]
      have hsplit : ∀ f : ℕ → ℂ, ∑ k ∈ Finset.range (r0 + 1 + 1), f k =
          (∑ k ∈ Finset.range r0, f k) + f r0 + f (r0 + 1) := fun f => by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [hsplit, hsplit]
      rw [Finset.sum_eq_zero (s := Finset.range r0) (fun s' hs' => Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => by
            have hs'' := Finset.mem_range.mp hs'
            have ha0' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
            have ha1' := Finset.mem_range.mp ha1
            rw [show f1Piece (f1DropQ0 H) 0 = H from rfl,
              (hH_id.2.2.1 ![a0, a1, r0 + 1 - s' - a0 - a1] (by simp; omega) q).1, mul_zero, zero_mul]),
          Finset.sum_eq_zero (s := Finset.range r0) (fun r hr => Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => by
            have hr' := Finset.mem_range.mp hr
            have ha0' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
            have ha1' := Finset.mem_range.mp ha1
            rw [(hH_id.2.2.1 ![a0, a1, r0 + 1 - r - a0 - a1] (by simp; omega) q).2, mul_zero]),
          zero_add, zero_add]
      have hsub1 : r0 + 1 - r0 = 1 := by omega
      have hsub0 : r0 + 1 - (r0 + 1) = 0 := Nat.sub_self _
      simp only [hsub1, hsub0, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, Nat.sub_zero, Nat.sub_self, f1MultiFact, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Nat.factorial_zero, Nat.factorial_one, mul_one, one_mul, Nat.cast_one, inv_one,
        f1IterP, f1IterY, Function.iterate_zero_apply, Function.iterate_one, f1Poisson, Fin.sum_univ_three]
      rw [show f1Piece (f1ToDrop m Q) r0 = f1ZPiece Q d from funext fun w => by simp only [f1Piece, f1ToDrop, f1ZPiece, hr0],
        show f1Piece (f1DropQ0 H) 0 = H from rfl]; ring
    rw [hcomm_eq]
    refine hcomp.congr_deriv ?_
    rw [h2_fderiv_F1PhasePt_expand]
    simp only [f1Poisson, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hH0 : f1DY 0 H q = 0 := (hH_id.2.1 q).1
    have hH1 : f1DY 1 H q = -(a' s).2.2 0 * q.2 0 := (hH_id.2.1 q).2.1
    have hH2 : f1DY 2 H q = -(a' s).2.2 1 * q.2 0 := (hH_id.2.1 q).2.2.1
    have hHp0 : f1DP 0 H q = (a' s).1 + (a s).2.2 0 * (a' s).2.1 0 + (a s).2.2 1 * (a' s).2.1 1 -
        (a' s).2.2 0 * q.1 1 - (a' s).2.2 1 * q.1 2 := (hH_id.2.1 q).2.2.2.1
    have hHp1 : f1DP 1 H q = (a' s).2.1 0 := (hH_id.2.1 q).2.2.2.2.1
    have hHp2 : f1DP 2 H q = (a' s).2.1 1 := (hH_id.2.1 q).2.2.2.2.2
    rw [hH0, hH1, hH2, hHp0, hHp1, hHp2,
      show f1ZPiece Q d = fun w => f1ZPiece P d (h2ContactTransPhase (a s) w) from rfl,
      (h2_contactTransPhase_chain_DY (a s) hPd_ana hqU).1,
      (h2_contactTransPhase_chain_DY (a s) hPd_ana hqU).2.1,
      (h2_contactTransPhase_chain_DY (a s) hPd_ana hqU).2.2,
      (h2_contactTransPhase_chain_DP (a s) hPd_ana hqU).2.1,
      (h2_contactTransPhase_chain_DP (a s) hPd_ana hqU).2.2]; ring
  · have hgt : m < d := lt_of_not_ge hd
    have hev : (fun u => h2ContactTransOpLift (a u) P d q.1 q.2) =ᶠ[𝓝 s] fun _ => (0 : ℂ) :=
      (hphi_der.continuousAt.eventually (hOU.mem_nhds hqU)).mono fun u hu => hP.1 d hgt _ hu
    have hcomm0 : f1ZComm 1 m (h2ContactTransGen (a s) (a' s)) (h2ContactTransOpLift (a s) P) d q.1 q.2 = 0 := by
      by_cases hd1 : d = 1 + m
      · subst hd1
        have hle2 : 1 + m ≤ m + 1 := by omega
        have hn2 : (m + 1 - (1 + m)).toNat = 0 := by omega
        simp only [f1ZComm, f1ZSub, f1ZProd, f1OfDrop, le_refl, hle2, ↓reduceIte, sub_self, Int.toNat_zero, hn2,
          f1DropProd, Nat.sub_zero, zero_add, Finset.range_one, Finset.sum_singleton, f1MultiSum,
          f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Nat.factorial_zero, mul_one, Nat.cast_one, inv_one,
          one_mul, f1IterP, f1IterY, Function.iterate_zero_apply]; ring
      · simp [f1ZComm, f1ZSub, f1ZProd, f1OfDrop, show ¬ d ≤ 1 + m by omega, show ¬ d ≤ m + 1 by omega]
    rw [hcomm0]; exact (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hev

private lemma h2_part4a_prod
    (U1 U2 U3 : Set F1PhasePt) (k1 k2 : F1ZSym → F1ZSym)
    (E1 E2 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (A1 A2 : F1ZSym)
    (_hO1 : IsOpen U1) (_hC1 : f1IsConic U1) (_hS1 : U1 ⊆ f1ConicSector)
    (_hO2 : IsOpen U2) (_hC2 : f1IsConic U2) (_hS2 : U2 ⊆ f1ConicSector)
    (_hO3 : IsOpen U3) (_hC3 : f1IsConic U3) (_hS3 : U3 ⊆ f1ConicSector)
    (hk1 : f1IsLocalOpMap U2 U3 k1 E1) (hk2 : f1IsLocalOpMap U1 U2 k2 E2)
    (hA1 : f1ZIsAnalytic 1 U3 A1) (hA1s : f1ZEqOn U3 (f1ZAdjoint 1 A1) (f1ZSmul (-1) A1))
    (hA2 : f1ZIsAnalytic 1 U2 A2) (hA2s : f1ZEqOn U2 (f1ZAdjoint 1 A2) (f1ZSmul (-1) A2)) :
    let A12 : F1ZSym := f1ZAdd A1 (k1 A2)
    f1ZIsAnalytic 1 U3 A12 ∧
    f1ZEqOn U3 (f1ZAdjoint 1 A12) (f1ZSmul (-1) A12) ∧
    (f1ZEqOn U2 A2 f1ZZero → f1ZEqOn U3 A12 A1) ∧
    ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U1 P →
      f1ZEqOn U3
        (f1ZAdd (f1ZComm 1 m A1 (k1 (k2 P))) (k1 (f1ZComm 1 m A2 (k2 P))))
        (f1ZComm 1 m A12 (k1 (k2 P))) := by
  dsimp only
  have hk1A2 : f1ZIsAnalytic 1 U3 (k1 A2) := (hk1.2.2.2.2.1 1 A2 hA2).1
  have hk1A2_skew : f1ZEqOn U3 (f1ZAdjoint 1 (k1 A2)) (f1ZSmul (-1) (k1 A2)) := fun d q hq => by
    rw [← hk1.2.2.2.2.2.2 1 A2 hA2 d q hq, hk1.1 _ _ hA2s d q hq, hk1.2.2.2.1 (-1) A2 d q hq]
  refine ⟨h2_f1ZIsAnalytic_add hA1 hk1A2, fun d q hq => by
      rw [h2_f1ZAdjoint_add hA1 hk1A2 d q hq]; simp only [f1ZAdd, f1ZSmul]
      rw [hA1s d q hq, hk1A2_skew d q hq]; simp only [f1ZSmul]; ring,
    fun hA2_0 d q hq => by
      simp only [f1ZAdd]; rw [hk1.1 _ _ hA2_0 d q hq, h2_f1LocalOpMap_zero hk1 d q hq]; simp [f1ZZero],
    fun m P hP d q hq => by
      simp only [f1ZAdd]
      rw [h2_f1LocalOpMap_comm hk1 hA2 (hk2.2.2.2.2.1 m P hP).1 d q hq]
      simp only [f1ZComm, f1ZSub]
      rw [h2_f1ZProd_add_left hA1 hk1A2 d q hq, h2_f1ZProd_add_right hA1 hk1A2 d q hq]
      simp only [f1ZAdd]; ring⟩

private lemma h2_part4a (hCauchy : T_holo_fderiv_cauchy_bound) (hFac : T_h_2_contact_factor_v1) :
    ((∀ (R : ℝ) (U : Set F1PhasePt) (m : ℤ) (g : ℂ → F1ZSym),
        0 < R → h2FamilyIsAnalytic m (Metric.ball (0 : ℂ) R) U g →
        ∃ I : ℂ → F1ZSym, f1ZEqOn U (I 0) f1ZZero ∧ h2FamilyIsAnalytic m (Metric.ball (0 : ℂ) R) U I ∧
          (∀ t ∈ Metric.ball (0 : ℂ) R, ∀ d : ℤ, ∀ q ∈ U, HasDerivAt (fun u => I u d q.1 q.2) (g t d q.1 q.2) t)) ∧
     (∀ (D_t Ω_μ : Set ℂ) (U K : Set F1PhasePt) (S_t : Set ℂ) (μ0 : ℂ) (r_μ M A : ℝ) (B : ℂ → ℂ → F1ZSym),
        IsOpen D_t → IsOpen Ω_μ → IsOpen U → f1IsConic U → 0 < r_μ →
        S_t ⊆ D_t → Metric.closedBall μ0 r_μ ⊆ Ω_μ → K ⊆ U →
        h2FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U (fun x : ℂ × ℂ => B x.1 x.2) →
        f1DropHasUniformGevrey (S_t ×ˢ Metric.closedBall μ0 r_μ) K
          (fun x : ℂ × ℂ => f1ToDrop 1 (B x.1 x.2)) M A →
        let dB : ℂ → F1ZSym := fun t d y p => deriv (fun μ => B t μ d y p) μ0
        f1DropHasUniformGevrey S_t K (fun t => f1ToDrop 1 (dB t)) (M / r_μ) A) ∧
     (∀ (R : ℝ) (U : Set F1PhasePt) (k kInv : ℂ → F1ZSym → F1ZSym)
        (B dB I : ℂ → F1ZSym) (dkMu : ℂ → F1ZSym → F1ZSym)
        (E EInv : ℂ → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)),
        0 < R → IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
        (∀ t ∈ Metric.ball (0 : ℂ) R,
          f1IsLocalOpMap U U (k t) (E t) ∧ f1IsLocalOpMap U U (kInv t) (EInv t) ∧
          (∀ m P, f1ZIsAnalytic m U P → f1ZEqOn U (kInv t (k t P)) P) ∧
          (∀ m P, f1ZIsAnalytic m U P → f1ZEqOn U (k t (kInv t P)) P) ∧
          f1ZIsAnalytic 1 U (B t) ∧ f1ZIsAnalytic 1 U (dB t) ∧
          f1ZEqOn U (f1ZAdjoint 1 (dB t)) (f1ZSmul (-1) (dB t))) →
        h2FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R) U I →
        h2IsDuhamelPrim (Metric.ball (0 : ℂ) R) U kInv dB I →
        (∀ m P, f1ZIsAnalytic m U P →
          f1ZEqOn U (dkMu 0 P) f1ZZero ∧ (∀ t ∈ Metric.ball (0 : ℂ) R, f1ZIsAnalytic m U (dkMu t P)) ∧
          ∃ Wderiv : ℂ → F1ZSym, (∀ t ∈ Metric.ball (0 : ℂ) R, f1ZIsAnalytic m U (Wderiv t)) ∧
            ∀ t ∈ Metric.ball (0 : ℂ) R, ∀ d : ℤ, ∀ q ∈ U,
              HasDerivAt (fun u => dkMu u P d q.1 q.2)
                (f1ZAdd (f1ZComm 1 m (dB t) (k t P)) (f1ZComm 1 m (B t) (dkMu t P)) d q.1 q.2) t ∧
              HasDerivAt (fun u => kInv u (dkMu u P) d q.1 q.2) (Wderiv t d q.1 q.2) t ∧
              HasDerivAt (fun u => k u (kInv u (dkMu u P)) d q.1 q.2)
                (f1ZAdd (f1ZComm 1 m (B t) (k t (kInv t (dkMu t P)))) (k t (Wderiv t)) d q.1 q.2) t) →
        let Amu : ℂ → F1ZSym := h2PassiveGenerator k I
        f1ZEqOn U (Amu 0) f1ZZero ∧
        (∀ t ∈ Metric.ball (0 : ℂ) R,
          f1ZIsAnalytic 1 U (Amu t) ∧ f1ZEqOn U (f1ZAdjoint 1 (I t)) (f1ZSmul (-1) (I t)) ∧
          f1ZEqOn U (f1ZAdjoint 1 (Amu t)) (f1ZSmul (-1) (Amu t)) ∧
          ∀ m Q, f1ZIsAnalytic m U Q → f1ZEqOn U (dkMu t (kInv t Q)) (f1ZComm 1 m (Amu t) Q))) ∧
     (∀ (D : Set ℂ) (a a' : ℂ → H2ContactPt) (U : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen D → IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
        (∀ s ∈ D, HasDerivAt a (a' s) s) → f1ZIsAnalytic m U P →
        ∀ s ∈ D,
          let Atrans : F1ZSym := h2ContactTransGen (a s) (a' s)
          let V : Set F1PhasePt := h2ContactTransPhase (a s) ⁻¹' U
          f1ZIsAnalytic 1 V Atrans ∧ f1ZEqOn V (f1ZAdjoint 1 Atrans) (f1ZSmul (-1) Atrans) ∧
          ∀ d : ℤ, ∀ q ∈ V,
            HasDerivAt (fun u => h2ContactTransOpLift (a u) P d q.1 q.2)
              (f1ZComm 1 m Atrans (h2ContactTransOpLift (a s) P) d q.1 q.2) s) ∧
     (∀ (U1 U2 U3 : Set F1PhasePt) (k1 k2 : F1ZSym → F1ZSym)
        (E1 E2 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (A1 A2 : F1ZSym),
        IsOpen U1 → f1IsConic U1 → U1 ⊆ f1ConicSector →
        IsOpen U2 → f1IsConic U2 → U2 ⊆ f1ConicSector →
        IsOpen U3 → f1IsConic U3 → U3 ⊆ f1ConicSector →
        f1IsLocalOpMap U2 U3 k1 E1 → f1IsLocalOpMap U1 U2 k2 E2 →
        f1ZIsAnalytic 1 U3 A1 → f1ZEqOn U3 (f1ZAdjoint 1 A1) (f1ZSmul (-1) A1) →
        f1ZIsAnalytic 1 U2 A2 → f1ZEqOn U2 (f1ZAdjoint 1 A2) (f1ZSmul (-1) A2) →
        let A12 : F1ZSym := f1ZAdd A1 (k1 A2)
        f1ZIsAnalytic 1 U3 A12 ∧ f1ZEqOn U3 (f1ZAdjoint 1 A12) (f1ZSmul (-1) A12) ∧
        (f1ZEqOn U2 A2 f1ZZero → f1ZEqOn U3 A12 A1) ∧
        ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U1 P →
          f1ZEqOn U3 (f1ZAdd (f1ZComm 1 m A1 (k1 (k2 P))) (k1 (f1ZComm 1 m A2 (k2 P))))
            (f1ZComm 1 m A12 (k1 (k2 P))))) :=
  ⟨h2_part4a_duhamel, h2_part4a_cauchy hCauchy, h2_part4a_passive, h2_part4a_trans hFac, h2_part4a_prod⟩

/-! ### Part 4b: Given-Comparison Generator `A_s^φ` and Nontrivial Witness `P_s = exp(s p_0^{-1})` -/

private lemma h2_f1ZIsAnalytic_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hEq : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q := by
  refine ⟨fun d hd q hq => by rw [← hEq d q hq]; exact hP.1 d hd q hq,
    hP.2.1, hP.2.2.1, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
  · intro q hq
    have hev : f1Piece (f1ToDrop m Q) r =ᶠ[𝓝 q] f1Piece (f1ToDrop m P) r :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨U, hP.2.1.mem_nhds hq, fun w hw => (hEq (m - r) w hw).symm⟩
    exact ((hP.2.2.2.1 r).1 q hq).congr hev.symm
  · intro q hq c hc
    have hcq : (q.1, c • q.2) ∈ U := hP.2.2.1 q hq c hc
    have h1 := (hP.2.2.2.1 r).2 q hq c hc
    simp only [f1Piece, f1ToDrop] at h1 ⊢
    rw [← hEq (m - r) (q.1, c • q.2) hcq, ← hEq (m - r) q hq]; exact h1
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
    exact ⟨M, A, hM, hA, fun r q hq => by
      have : f1ToDrop m Q r q.1 q.2 = f1ToDrop m P r q.1 q.2 := (hEq (m - r) q (hKU hq)).symm
      rw [this]; exact hG r q hq⟩

private def h2ExpP0Inv (s : ℂ) : F1ZSym :=
  f1OfDrop 0 fun k _ p => s ^ k / (k.factorial : ℂ) * (p 0)⁻¹ ^ k

private def h2ExpP0InvDeriv (s : ℂ) : F1ZSym :=
  f1OfDrop (-1) fun k _ p => s ^ k / (k.factorial : ℂ) * (p 0)⁻¹ ^ (k + 1)

private def h2P0InvSym : F1ZSym :=
  fun d _ p => if d = -1 then (p 0)⁻¹ else 0

private lemma h2_f1DY_of_yIndep (i : Fin 3) (g : F1Coord → ℂ) (q : F1PhasePt) :
    f1DY i (fun w : F1PhasePt => g w.2) q = 0 := by
  simp only [f1DY]
  by_cases hg : DifferentiableAt ℂ g q.2
  · have hfd : HasFDerivAt (fun w : F1PhasePt => g w.2)
        ((fderiv ℂ g q.2).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) q :=
      hg.hasFDerivAt.comp q hasFDerivAt_snd
    rw [hfd.fderiv]; simp
  · have hnd : ¬ DifferentiableAt ℂ (fun w : F1PhasePt => g w.2) q := by
      intro hd; apply hg
      have hsec : HasFDerivAt (fun p : F1Coord => (q.1, p))
          (ContinuousLinearMap.inr ℂ F1Coord F1Coord) q.2 :=
        (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
      exact DifferentiableAt.comp (f := fun p : F1Coord => (q.1, p))
        (g := fun w : F1PhasePt => g w.2) q.2 hd hsec.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hnd]; simp

private lemma h2_f1IterY_of_yIndep (α : Fin 3 → ℕ) (hα : α ≠ 0) (g : F1Coord → ℂ) (q : F1PhasePt) :
    f1IterY α (fun w : F1PhasePt => g w.2) q = 0 := by
  have hzero_iter : ∀ (i : Fin 3) (n : ℕ), (f1DY i)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
    intro i n
    induction n with
    | zero => rfl
    | succ n ih => funext w; simp [Function.iterate_succ_apply', ih, f1DY]
  have hdy0 : ∀ (i : Fin 3), f1DY i (fun w : F1PhasePt => g w.2) = fun _ => 0 := fun i =>
    funext fun w => h2_f1DY_of_yIndep i g w
  have hpos : 0 < α 0 ∨ 0 < α 1 ∨ 0 < α 2 := by
    by_cases h0 : 0 < α 0
    · exact Or.inl h0
    · by_cases h1 : 0 < α 1
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : 0 < α 2
        · exact Or.inr (Or.inr h2)
        · exfalso; apply hα; funext i; fin_cases i
          · change α 0 = 0; omega
          · change α 1 = 0; omega
          · change α 2 = 0; omega
  simp only [f1IterY]
  rcases hpos with h0 | h1 | h2
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h0)
    rw [hk, Function.iterate_succ_apply, hdy0 0, hzero_iter 0 k, hzero_iter 1 (α 1), hzero_iter 2 (α 2)]
  · by_cases h0 : α 0 = 0
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h1)
      rw [h0, Function.iterate_zero_apply, hk, Function.iterate_succ_apply, hdy0 1,
        hzero_iter 1 k, hzero_iter 2 (α 2)]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hk, Function.iterate_succ_apply, hdy0 0, hzero_iter 0 k, hzero_iter 1 (α 1), hzero_iter 2 (α 2)]
  · by_cases h0 : α 0 = 0
    · by_cases h1 : α 1 = 0
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h2)
        rw [h0, h1, Function.iterate_zero_apply, Function.iterate_zero_apply, hk,
          Function.iterate_succ_apply, hdy0 2, hzero_iter 2 k]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
        rw [h0, Function.iterate_zero_apply, hk, Function.iterate_succ_apply, hdy0 1,
          hzero_iter 1 k, hzero_iter 2 (α 2)]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hk, Function.iterate_succ_apply, hdy0 0, hzero_iter 0 k, hzero_iter 1 (α 1), hzero_iter 2 (α 2)]

private lemma h2_f1MultiSum_yIndep (k : ℕ) (f : (Fin 3 → ℕ) → ℂ)
    (hf : ∀ α : Fin 3 → ℕ, α ≠ 0 → f α = 0) :
    f1MultiSum k f = if k = 0 then f 0 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [f1MultiSum, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, ↓reduceIte]
    congr 1; funext i; fin_cases i <;> rfl
  · simp only [hk, ↓reduceIte, f1MultiSum]
    apply Finset.sum_eq_zero; intro a0 ha0
    apply Finset.sum_eq_zero; intro a1 ha1
    apply hf; intro heq
    have h0 := congrFun heq 0; have h1 := congrFun heq 1; have h2 := congrFun heq 2
    simp at h0 h1 h2
    have hle : a0 + a1 ≤ k := by simp only [Finset.mem_range] at ha0 ha1; omega
    omega

private lemma h2_f1ZProd_yIndep (m n : ℤ) (P Q : F1ZSym)
    (hQ : ∀ d y1 y2 p, Q d y1 p = Q d y2 p) (d : ℤ) (q : F1PhasePt) :
    f1ZProd m n P Q d q.1 q.2 =
      if d ≤ m + n then
        ∑ r ∈ Finset.range ((m + n - d).toNat + 1),
          P (m - (r : ℤ)) q.1 q.2 * Q (n - (((m + n - d).toNat - r : ℕ) : ℤ)) q.1 q.2
      else 0 := by
  simp only [f1ZProd, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropProd]
    set k : ℕ := (m + n - d).toNat
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hterm : ∀ x ∈ Finset.range (k + 1 - r),
        f1MultiSum (k - r - x)
          (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1Piece (f1ToDrop m P) r) q *
            f1IterY α (f1Piece (f1ToDrop n Q) x) q) =
        if x = k - r then P (m - r) q.1 q.2 * Q (n - x) q.1 q.2 else 0 := by
      intro x hx
      have hxle : x ≤ k - r := by have := Finset.mem_range.mp hx; omega
      have hms := h2_f1MultiSum_yIndep (k - r - x)
        (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1Piece (f1ToDrop m P) r) q *
          f1IterY α (f1Piece (f1ToDrop n Q) x) q)
        (fun α hα => by
          have hp : f1Piece (f1ToDrop n Q) x = fun w : F1PhasePt => Q (n - x) 0 w.2 := by
            funext w; exact hQ (n - x) w.1 0 w.2
          rw [hp, h2_f1IterY_of_yIndep α hα (fun p => Q (n - x) 0 p) q, mul_zero])
      rw [hms]
      have hiff : k - r - x = 0 ↔ x = k - r := by omega
      by_cases hxr : x = k - r
      · simp only [hxr, Nat.sub_self, ↓reduceIte]
        simp [f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
      · have hne : k - r - x ≠ 0 := fun h => hxr (hiff.mp h)
        simp [hne, hxr]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : k - r ∈ Finset.range (k + 1 - r) := by rw [Finset.mem_range]; omega
    simp [hmem]
  · rfl

private lemma h2_f1ZAdjoint_yIndep (m : ℤ) (P : F1ZSym)
    (hP : ∀ d y1 y2 p, P d y1 p = P d y2 p) (d : ℤ) (q : F1PhasePt) :
    f1ZAdjoint m P d q.1 q.2 = if d ≤ m then P d q.1 (-q.2) else 0 := by
  simp only [f1ZAdjoint, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropAdjoint]
    set k : ℕ := (m - d).toNat
    have hterm : ∀ r ∈ Finset.range (k + 1),
        f1MultiSum (k - r)
          (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop m P) r))) q) =
        if r = k then P (m - r) q.1 (-q.2) else 0 := by
      intro r hr
      have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hms := h2_f1MultiSum_yIndep (k - r)
        (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop m P) r))) q)
        (fun α hα => by
          have hp : f1NegMom (f1Piece (f1ToDrop m P) r) = fun w : F1PhasePt => P (m - r) 0 (-w.2) := by
            funext w; exact hP (m - r) w.1 0 (-w.2)
          have hiter0 : f1IterY α (f1NegMom (f1Piece (f1ToDrop m P) r)) = fun _ => 0 := by
            funext w; rw [hp]; exact h2_f1IterY_of_yIndep α hα (fun p => P (m - r) 0 (-p)) w
          have hP0 : ∀ (β : Fin 3 → ℕ), f1IterP β (fun _ : F1PhasePt => (0 : ℂ)) q = 0 := by
            intro β
            have hz : ∀ (i : Fin 3) (n : ℕ),
                (f1DP i)^[n] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
              intro i n
              induction n with
              | zero => rfl
              | succ n ih => funext w; simp [Function.iterate_succ_apply', ih, f1DP]
            simp [f1IterP, hz]
          rw [hiter0, hP0, mul_zero])
      rw [hms]
      have hiff : k - r = 0 ↔ r = k := by omega
      by_cases hrk : r = k
      · simp only [hrk, Nat.sub_self, ↓reduceIte]
        simp [f1MultiFact, f1IterP, f1IterY, f1NegMom, f1Piece, f1ToDrop]
      · have hne : k - r ≠ 0 := fun h => hrk (hiff.mp h)
        simp [hne, hrk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hmd : m - (k : ℤ) = d := by omega
    simp [hmem, hmd]
  · rfl

private lemma h2_part4b_decomp (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P Pderiv Ak : F1ZSym}
    (hOpen : IsOpen U) (hP : f1ZIsAnalytic 0 U P) (hPu : f1FirstUnitClass U P)
    (hPd : f1ZIsAnalytic (-1) U Pderiv)
    (hUnitDeriv : f1ZEqOn U
      (f1ZAdd (f1ZProd 0 0 Pderiv (f1ZAdjoint 0 P)) (f1ZProd 0 0 P (f1ZAdjoint 0 Pderiv)))
      f1ZZero)
    (hAk : f1ZIsAnalytic 1 U Ak)
    (hAkS : f1ZEqOn U (f1ZAdjoint 1 Ak) (f1ZSmul (-1) Ak)) :
    let Pinv := f1ZAdjoint 0 P
    let term1 := f1ZProd 0 0 Pderiv Pinv
    let term2 := f1ZProd 1 0 (f1ZProd 0 1 P Ak) Pinv
    let Aphi := h2GivenCompGenerator P Pinv Pderiv Ak
    f1ZIsAnalytic (-1) U term1 ∧
    f1ZEqOn U (f1ZAdjoint (-1) term1) (f1ZSmul (-1) term1) ∧
    f1ZIsAnalytic 1 U term2 ∧
    f1ZEqOn U (f1ZAdjoint 1 term2) (f1ZSmul (-1) term2) ∧
    f1ZIsAnalytic 1 U Aphi ∧
    f1ZEqOn U (f1ZAdjoint 1 Aphi) (f1ZSmul (-1) Aphi) ∧
    (∀ q ∈ U, f1Principal 1 Aphi q = f1Principal 1 Ak q) := by
    dsimp only
    let Pinv := f1ZAdjoint 0 P
    let term1 := f1ZProd 0 0 Pderiv Pinv
    let term2 := f1ZProd 1 0 (f1ZProd 0 1 P Ak) Pinv
    let Aphi := h2GivenCompGenerator P Pinv Pderiv Ak
    have hPinv : f1ZIsAnalytic 0 U Pinv := h2_f1ZAdjoint_analytic hF1 hP
    have hPd0 : f1ZIsAnalytic 0 U Pderiv := h2_f1ZIsAnalytic_shift_up (by omega) hPd
    have hPd_adj0 : f1ZIsAnalytic 0 U (f1ZAdjoint 0 Pderiv) := h2_f1ZAdjoint_analytic hF1 hPd0
    have hterm1_eq : f1ZEqOn U term1 (f1ZProd (-1) 0 Pderiv Pinv) :=
      (hF1.2.1 U (-1) 0 0 0 Pderiv Pinv (by omega) (le_refl _) hPd hPinv).1
    have hterm1_neg1 : f1ZIsAnalytic (-1) U term1 :=
      h2_f1ZIsAnalytic_congr
        (by simpa only [add_zero] using h2_f1ZProd_analytic hF1 hPd hPinv)
        (fun d q hq => (hterm1_eq d q hq).symm)
    have hterm1_1 : f1ZIsAnalytic 1 U term1 := h2_f1ZIsAnalytic_shift_up (by omega) hterm1_neg1
    have hterm1_skew0 : f1ZEqOn U (f1ZAdjoint 0 term1) (f1ZSmul (-1) term1) := by
      intro d q hq
      have h1 := h2_f1ZAdjoint_prod hF1 hPd0 hPinv d q hq
      simp only [zero_add] at h1
      rw [h1, h2_f1ZProd_congr_left hOpen (h2_f1ZAdjoint_invol hF1 hP) d q hq]
      have hu := hUnitDeriv d q hq
      simp only [f1ZAdd, f1ZZero] at hu
      simp only [f1ZSmul]
      linear_combination hu
    have hterm1_skew_neg1 : f1ZEqOn U (f1ZAdjoint (-1) term1) (f1ZSmul (-1) term1) := fun d q hq => by
      have hord := (hF1.2.1 U (-1) 0 0 0 term1 P (by omega) (le_refl _) hterm1_neg1 hP).2.1 d q hq
      rw [← hord, hterm1_skew0 d q hq]
    have hterm1_skew1 : f1ZEqOn U (f1ZAdjoint 1 term1) (f1ZSmul (-1) term1) := fun d q hq => by
      have hord := (hF1.2.1 U (-1) 1 0 0 term1 P (by omega) (le_refl _) hterm1_neg1 hP).2.1 d q hq
      rw [hord, hterm1_skew_neg1 d q hq]
    have hPAk : f1ZIsAnalytic 1 U (f1ZProd 0 1 P Ak) := by
      simpa only [zero_add] using h2_f1ZProd_analytic hF1 hP hAk
    have hterm2_1 : f1ZIsAnalytic 1 U term2 := by
      simpa only [add_zero] using h2_f1ZProd_analytic hF1 hPAk hPinv
    have hterm2_skew1 : f1ZEqOn U (f1ZAdjoint 1 term2) (f1ZSmul (-1) term2) := by
      intro d q hq
      have h1 := h2_f1ZAdjoint_prod hF1 hPAk hPinv d q hq
      simp only [add_zero] at h1
      rw [h1, h2_f1ZProd_congr_left hOpen (h2_f1ZAdjoint_invol hF1 hP) d q hq]
      have h2 : f1ZEqOn U (f1ZAdjoint 1 (f1ZProd 0 1 P Ak)) (f1ZSmul (-1) (f1ZProd 1 0 Ak Pinv)) := by
        intro d' q' hq'
        have ha := h2_f1ZAdjoint_prod hF1 hP hAk d' q' hq'
        simp only [zero_add] at ha
        rw [ha, h2_f1ZProd_congr_left hOpen hAkS d' q' hq', h2_f1ZProd_smul_left (-1) hAk d' q' hq']
      rw [h2_f1ZProd_congr_right hOpen h2 d q hq,
        h2_f1ZProd_smul_right (-1) (by simpa only [add_zero] using h2_f1ZProd_analytic hF1 hAk hPinv) d q hq]
      have hassoc := h2_f1ZProd_assoc hF1 hP hAk hPinv d q hq
      simp only [zero_add, add_zero] at hassoc
      simp only [f1ZSmul, term2, hassoc]
    have hAphi_1 : f1ZIsAnalytic 1 U Aphi := h2_f1ZIsAnalytic_add hterm1_1 hterm2_1
    have hAphi_skew1 : f1ZEqOn U (f1ZAdjoint 1 Aphi) (f1ZSmul (-1) Aphi) := fun d q hq => by
      dsimp only [Aphi, h2GivenCompGenerator]
      rw [h2_f1ZAdjoint_add hterm1_1 hterm2_1 d q hq]
      simp only [f1ZAdd, f1ZSmul]
      rw [hterm1_skew1 d q hq, hterm2_skew1 d q hq]
      simp only [f1ZSmul]; ring
    refine ⟨hterm1_neg1, hterm1_skew_neg1, hterm2_1, hterm2_skew1, hAphi_1, hAphi_skew1, ?_⟩
    -- Principal symbol σ_1(Aphi) = σ_1(Ak)
    intro q hq
    have ht1_zero : f1ZProd 0 0 Pderiv (f1ZAdjoint 0 P) 1 q.1 q.2 = 0 :=
      hterm1_neg1.1 1 (by omega) q hq
    have hPinv0 : f1Principal 0 Pinv q = 1 := by
      have hp := h2_f1ZAdjoint_principal hF1 hP hq
      simp only [zpow_zero, one_mul] at hp
      rw [hp]; exact hPu.2 q hq
    simp only [h2GivenCompGenerator, f1Principal, f1ZAdd, ht1_zero, zero_add]
    change f1Principal 1 term2 q = f1Principal 1 Ak q
    have hp1 : f1Principal 1 term2 q = f1Principal 1 (f1ZProd 0 1 P Ak) q * f1Principal 0 Pinv q := by
      simpa only [add_zero] using h2_f1ZProd_principal 1 0 (f1ZProd 0 1 P Ak) Pinv q
    have hp2 : f1Principal 1 (f1ZProd 0 1 P Ak) q = f1Principal 0 P q * f1Principal 1 Ak q := by
      simpa only [zero_add] using h2_f1ZProd_principal 0 1 P Ak q
    have hP0 : f1Principal 0 P q = 1 := hPu.2 q hq
    rw [hp1, hp2, hPinv0, hP0, one_mul, mul_one]

private lemma h2_part4b_deriv_law (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P Pderiv Ak : F1ZSym}
    (hOpen : IsOpen U) (hP : f1ZIsAnalytic 0 U P)
    (hPl : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne)
    (hPd : f1ZIsAnalytic (-1) U Pderiv)
    (hUnitDeriv : f1ZEqOn U
      (f1ZAdd (f1ZProd 0 0 Pderiv (f1ZAdjoint 0 P)) (f1ZProd 0 0 P (f1ZAdjoint 0 Pderiv)))
      f1ZZero)
    (hAk : f1ZIsAnalytic 1 U Ak)
    (hterm1_neg1 : f1ZIsAnalytic (-1) U (f1ZProd 0 0 Pderiv (f1ZAdjoint 0 P)))
    (hterm2_1 : f1ZIsAnalytic 1 U (f1ZProd 1 0 (f1ZProd 0 1 P Ak) (f1ZAdjoint 0 P)))
    (m : ℤ) (Q : F1ZSym) (hQ : f1ZIsAnalytic m U Q) :
    let Pinv := f1ZAdjoint 0 P
    let Aphi := h2GivenCompGenerator P Pinv Pderiv Ak
    let R := f1ZProd m 0 (f1ZProd 0 m P Q) Pinv
    f1ZEqOn U
      (f1ZAdd
        (f1ZAdd (f1ZProd m 0 (f1ZProd 0 m Pderiv Q) Pinv)
          (f1ZProd m 0 (f1ZProd 0 m P (f1ZComm 1 m Ak Q)) Pinv))
        (f1ZProd m 0 (f1ZProd 0 m P Q) (f1ZAdjoint 0 Pderiv)))
      (f1ZComm 1 m Aphi R) := by
      dsimp only
      let Pinv := f1ZAdjoint 0 P
      let term1 := f1ZProd 0 0 Pderiv Pinv
      let term2 := f1ZProd 1 0 (f1ZProd 0 1 P Ak) Pinv
      let Aphi := h2GivenCompGenerator P Pinv Pderiv Ak
      let R := f1ZProd m 0 (f1ZProd 0 m P Q) Pinv
      have hPinv : f1ZIsAnalytic 0 U Pinv := h2_f1ZAdjoint_analytic hF1 hP
      have hPd0 : f1ZIsAnalytic 0 U Pderiv := h2_f1ZIsAnalytic_shift_up (by omega) hPd
      have hPd_adj0 : f1ZIsAnalytic 0 U (f1ZAdjoint 0 Pderiv) := h2_f1ZAdjoint_analytic hF1 hPd0
      have hterm1_1 : f1ZIsAnalytic 1 U term1 := h2_f1ZIsAnalytic_shift_up (by omega) hterm1_neg1
      have hPAk : f1ZIsAnalytic 1 U (f1ZProd 0 1 P Ak) := by
        simpa only [zero_add] using h2_f1ZProd_analytic hF1 hP hAk
      have hPQ : f1ZIsAnalytic m U (f1ZProd 0 m P Q) := by
        simpa only [zero_add] using h2_f1ZProd_analytic hF1 hP hQ
      have hR : f1ZIsAnalytic m U R := by
        simpa only [add_zero] using h2_f1ZProd_analytic hF1 hPQ hPinv
      -- (1) [term1, R] = Pderiv * Q * Pinv + P * Q * Pderiv^*
      have hterm1_R : f1ZEqOn U (f1ZProd 1 m term1 R) (f1ZProd m 0 (f1ZProd 0 m Pderiv Q) Pinv) := by
        intro d q hq
        have hord := (hF1.2.1 U 0 1 m m term1 R (by omega) (le_refl _)
          (h2_f1ZIsAnalytic_shift_up (by omega) hterm1_neg1) hR).1 d q hq
        rw [hord]
        have ha1 := h2_f1ZProd_assoc hF1 hPd0 hPinv hR d q hq
        simp only [zero_add] at ha1
        rw [ha1]
        have hmid : f1ZEqOn U (f1ZProd 0 m Pinv R) (f1ZProd m 0 Q Pinv) := fun d' q' hq' => by
          have ha2 := h2_f1ZProd_assoc hF1 hPinv hPQ hPinv d' q' hq'
          simp only [zero_add, add_zero] at ha2
          rw [← ha2, h2_f1ZProd_congr_left hOpen (fun d'' q'' hq'' => by
            have ha3' := h2_f1ZProd_assoc hF1 hPinv hP hQ d'' q'' hq''
            simp only [zero_add] at ha3'
            rw [← ha3', h2_f1ZProd_congr_left hOpen hPl d'' q'' hq'',
              h2_f1ZProd_one_left hF1 hQ d'' q'' hq'']) d' q' hq']
        rw [h2_f1ZProd_congr_right hOpen hmid d q hq]
        have ha4 := h2_f1ZProd_assoc hF1 hPd0 hQ hPinv d q hq
        simpa only [zero_add, add_zero] using ha4.symm
      have hR_term1 : f1ZEqOn U (f1ZProd m 1 R term1)
          (f1ZSmul (-1) (f1ZProd m 0 (f1ZProd 0 m P Q) (f1ZAdjoint 0 Pderiv))) := by
        intro d q hq
        have hord := (hF1.2.1 U m m 0 1 R term1 (le_refl _) (by omega) hR
          (h2_f1ZIsAnalytic_shift_up (by omega) hterm1_neg1)).1 d q hq
        rw [hord]
        have ht1_neg : f1ZEqOn U term1 (f1ZSmul (-1) (f1ZProd 0 0 P (f1ZAdjoint 0 Pderiv))) := by
          intro d' q' hq'
          have hu := hUnitDeriv d' q' hq'
          simp only [f1ZAdd, f1ZZero, f1ZSmul] at hu ⊢
          linear_combination hu
        rw [h2_f1ZProd_congr_right hOpen ht1_neg d q hq,
          h2_f1ZProd_smul_right (-1)
            (by simpa only [zero_add] using h2_f1ZProd_analytic hF1 hP hPd_adj0) d q hq]
        simp only [f1ZSmul]
        apply congrArg ((-1 : ℂ) * ·)
        have hP_Pda : f1ZIsAnalytic 0 U (f1ZProd 0 0 P (f1ZAdjoint 0 Pderiv)) := by
          simpa only [zero_add] using h2_f1ZProd_analytic hF1 hP hPd_adj0
        have ha1 := h2_f1ZProd_assoc hF1 hPQ hPinv hP_Pda d q hq
        simp only [add_zero] at ha1
        rw [ha1]
        have hmid : f1ZEqOn U (f1ZProd 0 0 Pinv (f1ZProd 0 0 P (f1ZAdjoint 0 Pderiv)))
            (f1ZAdjoint 0 Pderiv) := fun d' q' hq' => by
          have ha2 := h2_f1ZProd_assoc hF1 hPinv hP hPd_adj0 d' q' hq'
          simp only [zero_add] at ha2
          rw [← ha2, h2_f1ZProd_congr_left hOpen hPl d' q' hq',
            h2_f1ZProd_one_left hF1 hPd_adj0 d' q' hq']
        rw [h2_f1ZProd_congr_right hOpen hmid d q hq]
      -- (2) [term2, R] = P * [Ak, Q] * Pinv
      have hterm2_R : f1ZEqOn U (f1ZProd 1 m term2 R)
          (f1ZProd (1 + m) 0 (f1ZProd 0 (1 + m) P (f1ZProd 1 m Ak Q)) Pinv) := by
        intro d q hq
        have ha1 := h2_f1ZProd_assoc hF1 hPAk hPinv hR d q hq
        simp only [add_zero, zero_add] at ha1
        rw [ha1]
        have hmid : f1ZEqOn U (f1ZProd 0 m Pinv R) (f1ZProd m 0 Q Pinv) := fun d' q' hq' => by
          have ha2 := h2_f1ZProd_assoc hF1 hPinv hPQ hPinv d' q' hq'
          simp only [zero_add, add_zero] at ha2
          rw [← ha2, h2_f1ZProd_congr_left hOpen (fun d'' q'' hq'' => by
            have ha3 := h2_f1ZProd_assoc hF1 hPinv hP hQ d'' q'' hq''
            simp only [zero_add] at ha3
            rw [← ha3, h2_f1ZProd_congr_left hOpen hPl d'' q'' hq'',
              h2_f1ZProd_one_left hF1 hQ d'' q'' hq'']) d' q' hq']
        rw [h2_f1ZProd_congr_right hOpen hmid d q hq]
        have hQPi : f1ZIsAnalytic m U (f1ZProd m 0 Q Pinv) := by
          simpa only [add_zero] using h2_f1ZProd_analytic hF1 hQ hPinv
        have ha4 := h2_f1ZProd_assoc hF1 hP hAk hQPi d q hq
        have hAkQ : f1ZIsAnalytic (1 + m) U (f1ZProd 1 m Ak Q) := h2_f1ZProd_analytic hF1 hAk hQ
        have ha6 := h2_f1ZProd_assoc hF1 hP hAkQ hPinv d q hq
        simp only [zero_add, add_zero] at ha4 ha6
        rw [ha4, h2_f1ZProd_congr_right hOpen (fun d' q' hq' => by
          have ha5' := h2_f1ZProd_assoc hF1 hAk hQ hPinv d' q' hq'
          simp only [add_zero] at ha5'; exact ha5'.symm) d q hq, ← ha6]
      have hR_term2 : f1ZEqOn U (f1ZProd m 1 R term2)
          (f1ZProd (m + 1) 0 (f1ZProd 0 (m + 1) P (f1ZProd m 1 Q Ak)) Pinv) := by
        intro d q hq
        have ha1 := h2_f1ZProd_assoc hF1 hPQ hPinv hterm2_1 d q hq
        simp only [add_zero, zero_add] at ha1
        rw [ha1]
        have hmid : f1ZEqOn U (f1ZProd 0 1 Pinv term2) (f1ZProd 1 0 Ak Pinv) := fun d' q' hq' => by
          have ha2 := h2_f1ZProd_assoc hF1 hPinv hPAk hPinv d' q' hq'
          simp only [zero_add, add_zero] at ha2
          rw [← ha2, h2_f1ZProd_congr_left hOpen (fun d'' q'' hq'' => by
            have ha3 := h2_f1ZProd_assoc hF1 hPinv hP hAk d'' q'' hq''
            simp only [zero_add] at ha3
            rw [← ha3, h2_f1ZProd_congr_left hOpen hPl d'' q'' hq'',
              h2_f1ZProd_one_left hF1 hAk d'' q'' hq'']) d' q' hq']
        rw [h2_f1ZProd_congr_right hOpen hmid d q hq]
        have hAkPi : f1ZIsAnalytic 1 U (f1ZProd 1 0 Ak Pinv) := by
          simpa only [add_zero] using h2_f1ZProd_analytic hF1 hAk hPinv
        have ha4 := h2_f1ZProd_assoc hF1 hP hQ hAkPi d q hq
        have hQAk : f1ZIsAnalytic (m + 1) U (f1ZProd m 1 Q Ak) := h2_f1ZProd_analytic hF1 hQ hAk
        have ha6 := h2_f1ZProd_assoc hF1 hP hQAk hPinv d q hq
        simp only [zero_add, add_zero] at ha4 ha6
        rw [ha4, h2_f1ZProd_congr_right hOpen (fun d' q' hq' => by
          have ha5 := h2_f1ZProd_assoc hF1 hQ hAk hPinv d' q' hq'
          simp only [add_zero] at ha5; exact ha5.symm) d q hq, ← ha6]
      -- Show P * [Ak, Q] * Pinv = term2 * R - R * term2 via order-bound independence
      have hComm_ana : f1ZIsAnalytic m U (f1ZComm 1 m Ak Q) := by
        have h1 : f1ZIsAnalytic (1 + m) U (f1ZProd 1 m Ak Q) := h2_f1ZProd_analytic hF1 hAk hQ
        have h2 : f1ZIsAnalytic (1 + m) U (f1ZProd m 1 Q Ak) := by
          rw [add_comm 1 m]; exact h2_f1ZProd_analytic hF1 hQ hAk
        have hsub : f1ZIsAnalytic (1 + m) U (f1ZComm 1 m Ak Q) := h2_f1ZIsAnalytic_sub h1 h2
        have hF : f1InFiltration m U (f1ZComm 1 m Ak Q) := by
          have h := (hF1.2.1 U 1 1 m m Ak Q (le_refl _) (le_refl _) hAk hQ).2.2.1
          simpa only [add_sub_cancel_left] using h
        have hdrop := h2_f1ZIsAnalytic_drop_one hsub (by simpa only [add_sub_cancel_left] using hF)
        simpa only [add_sub_cancel_left] using hdrop
      have hterm2_comm : f1ZEqOn U
          (f1ZProd m 0 (f1ZProd 0 m P (f1ZComm 1 m Ak Q)) Pinv)
          (f1ZComm 1 m term2 R) := by
        intro d q hq
        have hPComm : f1ZIsAnalytic m U (f1ZProd 0 m P (f1ZComm 1 m Ak Q)) := by
          simpa only [zero_add] using h2_f1ZProd_analytic hF1 hP hComm_ana
        have hord1 := (hF1.2.1 U m (1 + m) 0 0 (f1ZProd 0 m P (f1ZComm 1 m Ak Q)) Pinv
          (by omega) (le_refl _) hPComm hPinv).1 d q hq
        have hord2 : f1ZEqOn U (f1ZProd 0 m P (f1ZComm 1 m Ak Q))
            (f1ZProd 0 (1 + m) P (f1ZComm 1 m Ak Q)) := fun d' q' hq' =>
          ((hF1.2.1 U 0 0 m (1 + m) P (f1ZComm 1 m Ak Q) (le_refl _) (by omega) hP hComm_ana).1
            d' q' hq').symm
        have h1a : f1ZIsAnalytic (1 + m) U (f1ZProd 1 m Ak Q) := h2_f1ZProd_analytic hF1 hAk hQ
        have h2a : f1ZIsAnalytic (1 + m) U (f1ZProd m 1 Q Ak) := by
          rw [add_comm 1 m]; exact h2_f1ZProd_analytic hF1 hQ hAk
        have hsub_eq : f1ZComm 1 m Ak Q = f1ZAdd (f1ZProd 1 m Ak Q) (f1ZSmul (-1) (f1ZProd m 1 Q Ak)) := by
          funext d' y p; simp [f1ZComm, f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
        have hP_sub : f1ZEqOn U (f1ZProd 0 (1 + m) P (f1ZComm 1 m Ak Q))
            (f1ZAdd (f1ZProd 0 (1 + m) P (f1ZProd 1 m Ak Q))
              (f1ZSmul (-1) (f1ZProd 0 (1 + m) P (f1ZProd m 1 Q Ak)))) := fun d' q' hq' => by
          rw [hsub_eq, h2_f1ZProd_add_right h1a (h2_f1ZIsAnalytic_smul (-1) h2a) d' q' hq']
          simp only [f1ZAdd]
          rw [h2_f1ZProd_smul_right (-1) h2a d' q' hq']
        have hP1a : f1ZIsAnalytic (1 + m) U (f1ZProd 0 (1 + m) P (f1ZProd 1 m Ak Q)) := by
          simpa only [zero_add] using h2_f1ZProd_analytic hF1 hP h1a
        have hP2a : f1ZIsAnalytic (1 + m) U (f1ZProd 0 (1 + m) P (f1ZProd m 1 Q Ak)) := by
          simpa only [zero_add] using h2_f1ZProd_analytic hF1 hP h2a
        rw [← hord1, h2_f1ZProd_congr_left hOpen hord2 d q hq,
          h2_f1ZProd_congr_left hOpen hP_sub d q hq,
          h2_f1ZProd_add_left hP1a (h2_f1ZIsAnalytic_smul (-1) hP2a) d q hq]
        simp only [f1ZAdd, f1ZComm, f1ZSub]
        rw [h2_f1ZProd_smul_left (-1) hP2a d q hq, hterm2_R d q hq, hR_term2 d q hq]
        have hcomm_idx : f1ZProd (1 + m) 0 (f1ZProd 0 (1 + m) P (f1ZProd m 1 Q Ak)) Pinv d q.1 q.2 =
            f1ZProd (m + 1) 0 (f1ZProd 0 (m + 1) P (f1ZProd m 1 Q Ak)) Pinv d q.1 q.2 := by
          have hc : (1 + m : ℤ) = m + 1 := add_comm 1 m
          simp only [hc]
        simp only [f1ZSmul]
        rw [hcomm_idx]; ring
      -- Assemble [Aphi, R] = [term1, R] + [term2, R]
      intro d q hq
      simp only [f1ZAdd, f1ZComm, f1ZSub, h2GivenCompGenerator]
      rw [h2_f1ZProd_add_left hterm1_1 hterm2_1 d q hq,
        h2_f1ZProd_add_right hterm1_1 hterm2_1 d q hq]
      simp only [f1ZAdd]
      rw [hterm1_R d q hq, hR_term1 d q hq]
      have hc2 := hterm2_comm d q hq
      simp only [f1ZComm, f1ZSub] at hc2
      rw [hc2]
      simp only [f1ZSmul]; ring

private lemma h2_part4b_witness (hF1 : T_f_1_local_model_and_finite_descent_v1) :
    ∃ (P Pderiv : ℂ → F1ZSym) (Ak : F1ZSym),
      f1ZIsAnalytic 1 f1ConicSector Ak ∧
      f1ZEqOn f1ConicSector (f1ZAdjoint 1 Ak) (f1ZSmul (-1) Ak) ∧
      (∀ s : ℂ,
        f1ZIsAnalytic 0 f1ConicSector (P s) ∧
        f1FirstUnitClass f1ConicSector (P s) ∧
        f1ZEqOn f1ConicSector (f1ZProd 0 0 (f1ZAdjoint 0 (P s)) (P s)) f1ZOne ∧
        f1ZEqOn f1ConicSector (f1ZProd 0 0 (P s) (f1ZAdjoint 0 (P s))) f1ZOne ∧
        f1ZIsAnalytic (-1) f1ConicSector (Pderiv s) ∧
        (∀ d : ℤ, ∀ q ∈ f1ConicSector,
          HasDerivAt (fun u => P u d q.1 q.2) (Pderiv s d q.1 q.2) s) ∧
        f1ZEqOn f1ConicSector
          (f1ZAdd (f1ZProd 0 0 (Pderiv s) (f1ZAdjoint 0 (P s)))
            (f1ZProd 0 0 (P s) (f1ZAdjoint 0 (Pderiv s))))
          f1ZZero) ∧
      ∃ q ∈ f1ConicSector,
        f1ZProd 0 0 (Pderiv 1) (f1ZAdjoint 0 (P 1)) (-1) q.1 q.2 ≠ 0 ∧
        h2GivenCompGenerator (P 1) (f1ZAdjoint 0 (P 1)) (Pderiv 1) Ak (-1) q.1 q.2 ≠
          Ak (-1) q.1 q.2 := by
    have hOpen : IsOpen f1ConicSector :=
      isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
    have hConic : f1IsConic f1ConicSector := fun q hq c hc => by
      change c * q.2 0 ≠ 0; exact mul_ne_zero hc hq
    have hAk_ana : f1ZIsAnalytic 1 f1ConicSector (f1ZCoordP 0) := by
      refine ⟨fun d hd q _ => by
          have hnot : ¬ d ≤ 1 := not_le.mpr hd
          simp [f1ZCoordP, f1OfDrop, hnot],
        hOpen, hConic, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
      · by_cases hr : r = 0
        · subst hr
          have hp : f1Piece (f1ToDrop 1 (f1ZCoordP 0)) 0 = fun q : F1PhasePt => q.2 0 := by
            funext q; simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]
          rw [hp]
          intro q _
          exact ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
            (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
        · have hp : f1Piece (f1ToDrop 1 (f1ZCoordP 0)) r = fun _ => (0 : ℂ) := by
            funext q
            have hle : (1 : ℤ) - (r : ℤ) ≤ 1 := by omega
            simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, hle, hr]
          rw [hp]; exact analyticOnNhd_const
      · intro q _ c _
        by_cases hr : r = 0
        · subst hr; simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]
        · have hle : (1 : ℤ) - (r : ℤ) ≤ 1 := by omega
          simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, hle, hr]
      · have hcont : ContinuousOn (fun q : F1PhasePt => q.2 0) K :=
          ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousOn
        obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
        refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
        by_cases hr : r = 0
        · subst hr
          simpa [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0] using (hM q hq).trans (le_max_left M 0)
        · have hle : (1 : ℤ) - (r : ℤ) ≤ 1 := by omega
          have hne : ((1 : ℤ) - ((1 : ℤ) - (r : ℤ))).toNat ≠ 0 := by omega
          simp only [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, hle, hne, ↓reduceIte, norm_zero]
          positivity
    have hAk_skew : f1ZEqOn f1ConicSector (f1ZAdjoint 1 (f1ZCoordP 0)) (f1ZSmul (-1) (f1ZCoordP 0)) := by
      intro d q _
      rw [h2_f1ZAdjoint_yIndep 1 (f1ZCoordP 0) (fun _ _ _ _ => rfl) d q]
      by_cases hd : d ≤ 1
      · simp only [hd, ↓reduceIte, f1ZSmul, f1ZCoordP, f1OfDrop, f1DropQ0]
        split_ifs <;> simp
      · simp [f1ZSmul, f1ZCoordP, f1OfDrop, hd]
    have hExp_ana : ∀ s : ℂ, f1ZIsAnalytic 0 f1ConicSector (h2ExpP0Inv s) := by
      intro s
      refine ⟨fun d hd q _ => by
          have hnot : ¬ d ≤ 0 := not_le.mpr hd
          simp [h2ExpP0Inv, f1OfDrop, hnot],
        hOpen, hConic, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
      · have hp : f1Piece (f1ToDrop 0 (h2ExpP0Inv s)) r =
            fun q : F1PhasePt => (s ^ r / (r.factorial : ℂ)) * (q.2 0)⁻¹ ^ r := by
          funext q; simp [f1Piece, f1ToDrop, h2ExpP0Inv, f1OfDrop]
        rw [hp]
        intro q hq
        have hproj : AnalyticAt ℂ (fun w : F1PhasePt => w.2 0) q :=
          ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
            (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
        exact analyticAt_const.mul ((hproj.inv hq).pow r)
      · intro q _ c _
        have hle : -(r : ℤ) ≤ 0 := by omega
        have htr : (- -(r : ℤ)).toNat = r := by omega
        simp only [f1Piece, f1ToDrop, h2ExpP0Inv, f1OfDrop, zero_sub, hle, ↓reduceIte,
          Pi.smul_apply, smul_eq_mul, zpow_neg, zpow_natCast, inv_pow, mul_inv, mul_pow]
        rw [htr]; ring
      · by_cases hKne : K.Nonempty
        · have hcont : ContinuousOn (fun q : F1PhasePt => ‖q.2 0‖) K :=
            (continuous_norm.comp ((continuous_apply (0 : Fin 3)).comp continuous_snd)).continuousOn
          obtain ⟨q0, hq0K, hmin⟩ := hK.exists_isMinOn hKne hcont
          have hpos : 0 < ‖q0.2 0‖ := norm_pos_iff.mpr (hKU hq0K)
          let A : ℝ := max 1 (‖s‖ / ‖q0.2 0‖)
          refine ⟨1, A, zero_le_one, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r q hq => ?_⟩
          have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
          have hnat : ((0 : ℤ) - ((0 : ℤ) - (r : ℤ))).toNat = r := by omega
          simp only [f1ToDrop, h2ExpP0Inv, f1OfDrop, hle, hnat, ↓reduceIte]
          have hinvle : ‖q.2 0‖⁻¹ ≤ ‖q0.2 0‖⁻¹ := inv_anti₀ hpos (hmin hq)
          have hfac1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
          rw [norm_mul, norm_div, norm_pow, norm_pow, norm_inv, Complex.norm_natCast]
          have h1 : ‖s‖ ^ r / (r.factorial : ℝ) * (‖q.2 0‖⁻¹) ^ r ≤ (‖s‖ / ‖q0.2 0‖) ^ r := by
            rw [div_pow, div_eq_mul_inv]
            have hstep : ‖s‖ ^ r / (r.factorial : ℝ) ≤ ‖s‖ ^ r :=
              div_le_self (pow_nonneg (norm_nonneg s) r) hfac1
            have hpow : (‖q.2 0‖⁻¹) ^ r ≤ (‖q0.2 0‖ ^ r)⁻¹ := by
              rw [← inv_pow]
              exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinvle r
            exact mul_le_mul hstep hpow (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) r)
              (pow_nonneg (norm_nonneg s) r)
          calc
            ‖s‖ ^ r / (r.factorial : ℝ) * (‖q.2 0‖⁻¹) ^ r ≤ (‖s‖ / ‖q0.2 0‖) ^ r := h1
            _ ≤ A ^ r := pow_le_pow_left₀ (div_nonneg (norm_nonneg s) (le_of_lt hpos))
                (le_max_right _ _) r
            _ ≤ 1 * A ^ r * (r.factorial : ℝ) := by
                rw [one_mul]
                exact le_mul_of_one_le_right (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) r) hfac1
        · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
          exact ⟨0, 1, le_refl _, zero_lt_one, fun _ _ hq => False.elim hq⟩
    have hExpDeriv_ana : ∀ s : ℂ, f1ZIsAnalytic (-1) f1ConicSector (h2ExpP0InvDeriv s) := by
      intro s
      refine ⟨fun d hd q _ => by
          have hnot : ¬ d ≤ -1 := not_le.mpr hd
          simp [h2ExpP0InvDeriv, f1OfDrop, hnot],
        hOpen, hConic, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
      · have hp : f1Piece (f1ToDrop (-1) (h2ExpP0InvDeriv s)) r =
            fun q : F1PhasePt => (s ^ r / (r.factorial : ℂ)) * (q.2 0)⁻¹ ^ (r + 1) := by
          funext q
          have hle : (-1 : ℤ) - (r : ℤ) ≤ -1 := by omega
          simp [f1Piece, f1ToDrop, h2ExpP0InvDeriv, f1OfDrop, hle]
        rw [hp]
        intro q hq
        have hproj : AnalyticAt ℂ (fun w : F1PhasePt => w.2 0) q :=
          ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
            (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
        exact analyticAt_const.mul ((hproj.inv hq).pow (r + 1))
      · intro q _ c _
        have hle : (-1 : ℤ) - (r : ℤ) ≤ -1 := by omega
        have hnat : ((-1 : ℤ) - ((-1 : ℤ) - (r : ℤ))).toNat = r := by omega
        have hzp : c ^ ((-1 : ℤ) - (r : ℤ)) = (c⁻¹) ^ (r + 1) := by
          have heq : (-1 : ℤ) - (r : ℤ) = -((r + 1 : ℕ) : ℤ) := by omega
          rw [heq, zpow_neg, zpow_natCast, inv_pow]
        simp only [f1Piece, f1ToDrop, h2ExpP0InvDeriv, f1OfDrop, hle, hnat, ↓reduceIte,
          Pi.smul_apply, smul_eq_mul, hzp, mul_inv, mul_pow]
        ring
      · by_cases hKne : K.Nonempty
        · have hcont : ContinuousOn (fun q : F1PhasePt => ‖q.2 0‖) K :=
            (continuous_norm.comp ((continuous_apply (0 : Fin 3)).comp continuous_snd)).continuousOn
          obtain ⟨q0, hq0K, hmin⟩ := hK.exists_isMinOn hKne hcont
          have hpos : 0 < ‖q0.2 0‖ := norm_pos_iff.mpr (hKU hq0K)
          let A : ℝ := max 1 (‖s‖ / ‖q0.2 0‖)
          refine ⟨‖q0.2 0‖⁻¹, A, inv_nonneg.mpr (le_of_lt hpos),
            lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r q hq => ?_⟩
          have hle : (-1 : ℤ) - (r : ℤ) ≤ -1 := by omega
          have hnat : ((-1 : ℤ) - ((-1 : ℤ) - (r : ℤ))).toNat = r := by omega
          simp only [f1ToDrop, h2ExpP0InvDeriv, f1OfDrop, hle, hnat, ↓reduceIte]
          have hinvle : ‖q.2 0‖⁻¹ ≤ ‖q0.2 0‖⁻¹ := inv_anti₀ hpos (hmin hq)
          have hfac1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
          rw [norm_mul, norm_div, norm_pow, norm_pow, norm_inv, Complex.norm_natCast, pow_succ]
          have h1 : ‖s‖ ^ r / (r.factorial : ℝ) * (‖q.2 0‖⁻¹) ^ r ≤ (‖s‖ / ‖q0.2 0‖) ^ r := by
            rw [div_pow, div_eq_mul_inv]
            have hstep : ‖s‖ ^ r / (r.factorial : ℝ) ≤ ‖s‖ ^ r :=
              div_le_self (pow_nonneg (norm_nonneg s) r) hfac1
            have hpow : (‖q.2 0‖⁻¹) ^ r ≤ (‖q0.2 0‖ ^ r)⁻¹ := by
              rw [← inv_pow]
              exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinvle r
            exact mul_le_mul hstep hpow (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) r)
              (pow_nonneg (norm_nonneg s) r)
          calc
            ‖s‖ ^ r / (r.factorial : ℝ) * ((‖q.2 0‖⁻¹) ^ r * ‖q.2 0‖⁻¹)
              = ‖q.2 0‖⁻¹ * (‖s‖ ^ r / (r.factorial : ℝ) * (‖q.2 0‖⁻¹) ^ r) := by ring
            _ ≤ ‖q0.2 0‖⁻¹ * (‖s‖ / ‖q0.2 0‖) ^ r :=
                mul_le_mul hinvle h1 (by positivity) (inv_nonneg.mpr (le_of_lt hpos))
            _ ≤ ‖q0.2 0‖⁻¹ * A ^ r := by
                gcongr; exact le_max_right _ _
            _ ≤ ‖q0.2 0‖⁻¹ * A ^ r * (r.factorial : ℝ) :=
                le_mul_of_one_le_right (by positivity) hfac1
        · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
          exact ⟨0, 1, le_refl _, zero_lt_one, fun _ _ hq => False.elim hq⟩
    have hExp_prod : ∀ s t : ℂ,
        f1ZEqOn f1ConicSector (f1ZProd 0 0 (h2ExpP0Inv s) (h2ExpP0Inv t)) (h2ExpP0Inv (s + t)) := by
      intro s t d q _
      rw [h2_f1ZProd_yIndep 0 0 (h2ExpP0Inv s) (h2ExpP0Inv t) (fun _ _ _ _ => rfl) d q]
      simp only [zero_add, h2ExpP0Inv, f1OfDrop]
      split_ifs with hd
      · set k : ℕ := (0 - d).toNat
        have hpow : ∀ r ∈ Finset.range (k + 1),
            (if (0 : ℤ) - (r : ℤ) ≤ 0 then
                s ^ ((0 : ℤ) - ((0 : ℤ) - (r : ℤ))).toNat /
                  (((0 : ℤ) - ((0 : ℤ) - (r : ℤ))).toNat.factorial : ℂ) *
                  (q.2 0)⁻¹ ^ ((0 : ℤ) - ((0 : ℤ) - (r : ℤ))).toNat
              else 0) *
            (if (0 : ℤ) - ((k - r : ℕ) : ℤ) ≤ 0 then
                t ^ ((0 : ℤ) - ((0 : ℤ) - ((k - r : ℕ) : ℤ))).toNat /
                  (((0 : ℤ) - ((0 : ℤ) - ((k - r : ℕ) : ℤ))).toNat.factorial : ℂ) *
                  (q.2 0)⁻¹ ^ ((0 : ℤ) - ((0 : ℤ) - ((k - r : ℕ) : ℤ))).toNat
              else 0) =
            (((k.choose r : ℂ) * s ^ r * t ^ (k - r)) / (k.factorial : ℂ)) * (q.2 0)⁻¹ ^ k := by
          intro r hr
          have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have h1 : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
          have h2 : ((0 : ℤ) - ((0 : ℤ) - (r : ℤ))).toNat = r := by omega
          have h3 : (0 : ℤ) - ((k - r : ℕ) : ℤ) ≤ 0 := by omega
          have h4 : ((0 : ℤ) - ((0 : ℤ) - ((k - r : ℕ) : ℤ))).toNat = k - r := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte]
          have hchoose : (k.choose r : ℂ) * (r.factorial : ℂ) * ((k - r).factorial : ℂ) =
              (k.factorial : ℂ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrle
          have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
          have hkrf : ((k - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r))
          have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hpp : (q.2 0)⁻¹ ^ r * (q.2 0)⁻¹ ^ (k - r) = (q.2 0)⁻¹ ^ k := by
            rw [← pow_add, Nat.add_sub_of_le hrle]
          calc
            (s ^ r / (r.factorial : ℂ) * (q.2 0)⁻¹ ^ r) *
                (t ^ (k - r) / ((k - r).factorial : ℂ) * (q.2 0)⁻¹ ^ (k - r))
              = (s ^ r * t ^ (k - r)) / ((r.factorial : ℂ) * ((k - r).factorial : ℂ)) *
                  ((q.2 0)⁻¹ ^ r * (q.2 0)⁻¹ ^ (k - r)) := by ring
            _ = (s ^ r * t ^ (k - r)) / ((r.factorial : ℂ) * ((k - r).factorial : ℂ)) *
                  (q.2 0)⁻¹ ^ k := by rw [hpp]
            _ = ((k.choose r : ℂ) * s ^ r * t ^ (k - r)) / (k.factorial : ℂ) * (q.2 0)⁻¹ ^ k := by
                congr 1; field_simp [hrf, hkrf, hkf]
                linear_combination s ^ r * t ^ (k - r) * hchoose.symm
        rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul, ← Finset.sum_div]
        apply congrArg (fun x => x / (k.factorial : ℂ) * (q.2 0)⁻¹ ^ k)
        rw [add_pow]; refine Finset.sum_congr rfl fun r _ => by ring
      · rfl
    have hExp_adj : ∀ s : ℂ, f1ZEqOn f1ConicSector (f1ZAdjoint 0 (h2ExpP0Inv s)) (h2ExpP0Inv (-s)) := by
      intro s d q _
      rw [h2_f1ZAdjoint_yIndep 0 (h2ExpP0Inv s) (fun _ _ _ _ => rfl) d q]
      simp only [h2ExpP0Inv, f1OfDrop]
      split_ifs with hd
      · simp only [Pi.neg_apply, inv_neg]
        rw [neg_pow s, neg_pow (q.2 0)⁻¹]; ring
      · rfl
    have hExp_zero : f1ZEqOn f1ConicSector (h2ExpP0Inv 0) f1ZOne := by
      intro d q _
      simp only [h2ExpP0Inv, f1ZOne, f1OfDrop, f1DropOne]
      split_ifs with hd h0
      · rw [h0]; simp
      · rw [zero_pow h0]; simp
      · rfl
    have hDeriv_prod : ∀ s : ℂ,
        f1ZEqOn f1ConicSector (f1ZProd 0 0 (h2ExpP0InvDeriv s) (h2ExpP0Inv (-s))) h2P0InvSym := by
      intro s d q _
      rw [h2_f1ZProd_yIndep 0 0 (h2ExpP0InvDeriv s) (h2ExpP0Inv (-s)) (fun _ _ _ _ => rfl) d q]
      simp only [zero_add]
      by_cases hd : d ≤ 0
      · simp only [hd, ↓reduceIte]
        by_cases hd0 : d = 0
        · subst hd0
          simp [h2ExpP0InvDeriv, h2P0InvSym, f1OfDrop]
        · set k : ℕ := (-1 - d).toNat
          have hkd : (0 - d).toNat = k + 1 := by omega
          rw [hkd, Finset.sum_range_succ']
          have h0term : h2ExpP0InvDeriv s (0 - (0 : ℕ)) q.1 q.2 *
              h2ExpP0Inv (-s) (0 - ((k + 1 - 0 : ℕ) : ℤ)) q.1 q.2 = 0 := by
            simp [h2ExpP0InvDeriv, f1OfDrop]
          rw [h0term, add_zero]
          have hpow : ∀ r ∈ Finset.range (k + 1),
              h2ExpP0InvDeriv s (0 - ((r + 1 : ℕ) : ℤ)) q.1 q.2 *
                h2ExpP0Inv (-s) (0 - ((k + 1 - (r + 1) : ℕ) : ℤ)) q.1 q.2 =
              (((k.choose r : ℂ) * s ^ r * (-s) ^ (k - r)) / (k.factorial : ℂ)) *
                (q.2 0)⁻¹ ^ (k + 1) := by
            intro r hr
            have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have h1 : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ -1 := by omega
            have h2 : (-1 - ((0 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat = r := by omega
            have h3 : (0 : ℤ) - ((k + 1 - (r + 1) : ℕ) : ℤ) ≤ 0 := by omega
            have h4 : (0 - ((0 : ℤ) - ((k + 1 - (r + 1) : ℕ) : ℤ))).toNat = k - r := by omega
            simp only [h2ExpP0InvDeriv, h2ExpP0Inv, f1OfDrop, h1, h2, h3, h4, ↓reduceIte]
            have hchoose : (k.choose r : ℂ) * (r.factorial : ℂ) * ((k - r).factorial : ℂ) =
                (k.factorial : ℂ) := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrle
            have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
            have hkrf : ((k - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r))
            have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            have hpp : (q.2 0)⁻¹ ^ (r + 1) * (q.2 0)⁻¹ ^ (k - r) = (q.2 0)⁻¹ ^ (k + 1) := by
              rw [← pow_add]; congr 1; omega
            calc
              (s ^ r / (r.factorial : ℂ) * (q.2 0)⁻¹ ^ (r + 1)) *
                  ((-s) ^ (k - r) / ((k - r).factorial : ℂ) * (q.2 0)⁻¹ ^ (k - r))
                = (s ^ r * (-s) ^ (k - r)) / ((r.factorial : ℂ) * ((k - r).factorial : ℂ)) *
                    ((q.2 0)⁻¹ ^ (r + 1) * (q.2 0)⁻¹ ^ (k - r)) := by ring
              _ = (s ^ r * (-s) ^ (k - r)) / ((r.factorial : ℂ) * ((k - r).factorial : ℂ)) *
                    (q.2 0)⁻¹ ^ (k + 1) := by rw [hpp]
              _ = ((k.choose r : ℂ) * s ^ r * (-s) ^ (k - r)) / (k.factorial : ℂ) *
                    (q.2 0)⁻¹ ^ (k + 1) := by
                  congr 1; field_simp [hrf, hkrf, hkf]
                  linear_combination s ^ r * (-s) ^ (k - r) * hchoose.symm
          rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul, ← Finset.sum_div]
          have hbin : ∑ r ∈ Finset.range (k + 1), (k.choose r : ℂ) * s ^ r * (-s) ^ (k - r) =
              (s + (-s)) ^ k := by
            rw [add_pow]; refine Finset.sum_congr rfl fun r _ => by ring
          rw [hbin, add_neg_cancel]
          by_cases hk0 : k = 0
          · have hd_neg1 : d = -1 := by omega
            simp [hk0, hd_neg1, h2P0InvSym]
          · have hd_ne : d ≠ -1 := by omega
            rw [zero_pow hk0]
            simp [hd_ne, h2P0InvSym]
      · have hd_ne : d ≠ -1 := by omega
        simp [hd, hd_ne, h2P0InvSym]
    refine ⟨h2ExpP0Inv, h2ExpP0InvDeriv, f1ZCoordP 0, hAk_ana, hAk_skew, ?_, ?_⟩
    · intro s
      refine ⟨hExp_ana s, ⟨(hExp_ana s).1, fun q _ => by simp [h2ExpP0Inv, f1OfDrop]⟩, ?_, ?_,
        hExpDeriv_ana s, ?_, ?_⟩
      · intro d q hq
        rw [h2_f1ZProd_congr_left hOpen (hExp_adj s) d q hq,
          hExp_prod (-s) s d q hq, neg_add_cancel, hExp_zero d q hq]
      · intro d q hq
        rw [h2_f1ZProd_congr_right hOpen (hExp_adj s) d q hq,
          hExp_prod s (-s) d q hq, add_neg_cancel, hExp_zero d q hq]
      · intro d q _
        by_cases hd : d ≤ -1
        · set k : ℕ := (-1 - d).toNat
          have h0 : d ≤ 0 := by omega
          have hkd : (-d).toNat = k + 1 := by omega
          have hfun : (fun u => h2ExpP0Inv u d q.1 q.2) =
              fun u => u ^ (k + 1) / (((k + 1).factorial : ℂ)) * (q.2 0)⁻¹ ^ (k + 1) := by
            funext u; simp [h2ExpP0Inv, f1OfDrop, h0, hkd]
          have hval : h2ExpP0InvDeriv s d q.1 q.2 =
              s ^ k / (k.factorial : ℂ) * (q.2 0)⁻¹ ^ (k + 1) := by
            simp [h2ExpP0InvDeriv, f1OfDrop, hd, k]
          rw [hfun, hval]
          have hpow_d : HasDerivAt (fun u : ℂ => u ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * s ^ k) s :=
            (hasDerivAt_pow (k + 1) s).congr_deriv (by simp)
          have htot := (hpow_d.div_const (((k + 1).factorial : ℂ))).mul_const ((q.2 0)⁻¹ ^ (k + 1))
          refine htot.congr_deriv ?_
          have h1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          have h2 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          rw [Nat.factorial_succ, Nat.cast_mul]
          field_simp [h1, h2]
        · have hfun_const : ∃ c : ℂ, ∀ u : ℂ, h2ExpP0Inv u d q.1 q.2 = c := by
            by_cases hd0 : d = 0
            · subst hd0; exact ⟨1, fun u => by simp [h2ExpP0Inv, f1OfDrop]⟩
            · have hpos : ¬ d ≤ 0 := by omega
              exact ⟨0, fun u => by simp [h2ExpP0Inv, f1OfDrop, hpos]⟩
          obtain ⟨c, hc⟩ := hfun_const
          have hfun : (fun u => h2ExpP0Inv u d q.1 q.2) = fun _ => c := funext hc
          have hval : h2ExpP0InvDeriv s d q.1 q.2 = 0 := by simp [h2ExpP0InvDeriv, f1OfDrop, hd]
          rw [hfun, hval]; exact hasDerivAt_const s c
      · intro d q hq
        have hP0_ana : f1ZIsAnalytic 0 f1ConicSector (h2ExpP0InvDeriv s) :=
          h2_f1ZIsAnalytic_shift_up (by omega) (hExpDeriv_ana s)
        have hP_adj_ana : f1ZIsAnalytic 0 f1ConicSector (f1ZAdjoint 0 (h2ExpP0Inv s)) :=
          h2_f1ZAdjoint_analytic hF1 (hExp_ana s)
        have hterm1 : f1ZProd 0 0 (h2ExpP0InvDeriv s) (f1ZAdjoint 0 (h2ExpP0Inv s)) d q.1 q.2 =
            h2P0InvSym d q.1 q.2 := by
          rw [h2_f1ZProd_congr_right hOpen (hExp_adj s) d q hq, hDeriv_prod s d q hq]
        have hterm2 : f1ZProd 0 0 (h2ExpP0Inv s) (f1ZAdjoint 0 (h2ExpP0InvDeriv s)) d q.1 q.2 =
            -h2P0InvSym d q.1 q.2 := by
          have ha := h2_f1ZAdjoint_prod hF1 hP0_ana hP_adj_ana d q hq
          simp only [zero_add] at ha
          rw [h2_f1ZProd_congr_left hOpen (h2_f1ZAdjoint_invol hF1 (hExp_ana s)) d q hq] at ha
          rw [← ha, h2_f1ZAdjoint_congr hOpen hConic (fun d' q' hq' => by
            rw [h2_f1ZProd_congr_right hOpen (hExp_adj s) d' q' hq', hDeriv_prod s d' q' hq']) d q hq,
            h2_f1ZAdjoint_yIndep 0 h2P0InvSym (fun _ _ _ _ => rfl) d q]
          by_cases hd1 : d = -1
          · subst hd1; simp [h2P0InvSym]
          · simp [h2P0InvSym, hd1]
        simp only [f1ZAdd, f1ZZero, hterm1, hterm2, add_neg_cancel]
    · -- Witness point q = (0, ![1, 0, 0])
      refine ⟨(0, ![1, 0, 0]), by simp [f1ConicSector], ?_, ?_⟩
      · have h1 := hDeriv_prod 1 (-1) (0, ![1, 0, 0]) (by simp [f1ConicSector])
        rw [h2_f1ZProd_congr_right hOpen (hExp_adj 1) (-1) (0, ![1, 0, 0]) (by simp [f1ConicSector]), h1]
        simp [h2P0InvSym]
      · have h1 : f1ZProd 0 0 (h2ExpP0InvDeriv 1) (f1ZAdjoint 0 (h2ExpP0Inv 1)) (-1) 0 ![1, 0, 0] = 1 := by
          rw [h2_f1ZProd_congr_right hOpen (hExp_adj 1) (-1) (0, ![1, 0, 0]) (by simp [f1ConicSector]),
            hDeriv_prod 1 (-1) (0, ![1, 0, 0]) (by simp [f1ConicSector])]
          simp [h2P0InvSym]
        have hcomm_Ak : f1ZEqOn f1ConicSector
            (f1ZProd 0 1 (h2ExpP0Inv 1) (f1ZCoordP 0))
            (f1ZProd 1 0 (f1ZCoordP 0) (h2ExpP0Inv 1)) := by
          intro d q _
          rw [h2_f1ZProd_yIndep 0 1 (h2ExpP0Inv 1) (f1ZCoordP 0) (fun _ _ _ _ => rfl) d q,
            h2_f1ZProd_yIndep 1 0 (f1ZCoordP 0) (h2ExpP0Inv 1) (fun _ _ _ _ => rfl) d q]
          simp only [zero_add, add_zero]
          split_ifs with hd
          · set k : ℕ := (1 - d).toNat
            have hL : ∑ r ∈ Finset.range (k + 1),
                h2ExpP0Inv 1 (0 - r) q.1 q.2 * f1ZCoordP 0 (1 - (k - r : ℕ)) q.1 q.2 =
                h2ExpP0Inv 1 (0 - k) q.1 q.2 * q.2 0 := by
              have ht : ∀ r ∈ Finset.range (k + 1),
                  h2ExpP0Inv 1 (0 - r) q.1 q.2 * f1ZCoordP 0 (1 - (k - r : ℕ)) q.1 q.2 =
                  if r = k then h2ExpP0Inv 1 (0 - r) q.1 q.2 * q.2 0 else 0 := by
                intro r hr
                have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                by_cases hrk : r = k
                · simp [hrk, f1ZCoordP, f1OfDrop, f1DropQ0]
                · have hne : k - r ≠ 0 := by omega
                  have hle : (1 : ℤ) - ((k - r : ℕ) : ℤ) ≤ 1 := by omega
                  simp [hrk, f1ZCoordP, f1OfDrop, f1DropQ0, hle, hne]
              rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']
              simp [Finset.mem_range]
            have hR : ∑ r ∈ Finset.range (k + 1),
                f1ZCoordP 0 (1 - r) q.1 q.2 * h2ExpP0Inv 1 (0 - (k - r : ℕ)) q.1 q.2 =
                q.2 0 * h2ExpP0Inv 1 (0 - k) q.1 q.2 := by
              have ht : ∀ r ∈ Finset.range (k + 1),
                  f1ZCoordP 0 (1 - r) q.1 q.2 * h2ExpP0Inv 1 (0 - (k - r : ℕ)) q.1 q.2 =
                  if r = 0 then q.2 0 * h2ExpP0Inv 1 (0 - (k - r : ℕ)) q.1 q.2 else 0 := by
                intro r _
                by_cases hr0 : r = 0
                · simp [hr0, f1ZCoordP, f1OfDrop, f1DropQ0]
                · have hle : (1 : ℤ) - (r : ℤ) ≤ 1 := by omega
                  simp [hr0, f1ZCoordP, f1OfDrop, f1DropQ0, hle]
              rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']
              simp
            rw [hL, hR]; ring
          · rfl
        have hterm2 : f1ZProd 1 0 (f1ZProd 0 1 (h2ExpP0Inv 1) (f1ZCoordP 0))
            (f1ZAdjoint 0 (h2ExpP0Inv 1)) (-1) 0 ![1, 0, 0] = f1ZCoordP 0 (-1) 0 ![1, 0, 0] := by
          have hq : ((0 : F1Coord), (![1, 0, 0] : F1Coord)) ∈ f1ConicSector := by simp [f1ConicSector]
          rw [h2_f1ZProd_congr_left hOpen hcomm_Ak (-1) _ hq]
          have hP_adj_ana : f1ZIsAnalytic 0 f1ConicSector (f1ZAdjoint 0 (h2ExpP0Inv 1)) :=
            h2_f1ZAdjoint_analytic hF1 (hExp_ana 1)
          have ha := h2_f1ZProd_assoc hF1 hAk_ana (hExp_ana 1) hP_adj_ana (-1) _ hq
          simp only [add_zero] at ha
          rw [ha]
          have hru : f1ZEqOn f1ConicSector (f1ZProd 0 0 (h2ExpP0Inv 1) (f1ZAdjoint 0 (h2ExpP0Inv 1))) f1ZOne :=
            fun d' q' hq' => by
              rw [h2_f1ZProd_congr_right hOpen (hExp_adj 1) d' q' hq', hExp_prod 1 (-1) d' q' hq',
                add_neg_cancel, hExp_zero d' q' hq']
          rw [h2_f1ZProd_congr_right hOpen hru (-1) _ hq, h2_f1ZProd_one_right hF1 hAk_ana (-1) _ hq]
        simp only [h2GivenCompGenerator, f1ZAdd, h1, hterm2]
        intro heq
        have h10 : (1 : ℂ) = 0 := by linear_combination heq
        norm_num at h10

private lemma h2_part4b (hF1 : T_f_1_local_model_and_finite_descent_v1) :
    ((∀ (U : Set F1PhasePt) (P Pderiv Ak : F1ZSym),
        IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
        f1ZIsAnalytic 0 U P → f1FirstUnitClass U P →
        f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne →
        f1ZEqOn U (f1ZProd 0 0 P (f1ZAdjoint 0 P)) f1ZOne →
        f1ZIsAnalytic (-1) U Pderiv →
        f1ZEqOn U
          (f1ZAdd (f1ZProd 0 0 Pderiv (f1ZAdjoint 0 P)) (f1ZProd 0 0 P (f1ZAdjoint 0 Pderiv)))
          f1ZZero →
        f1ZIsAnalytic 1 U Ak →
        f1ZEqOn U (f1ZAdjoint 1 Ak) (f1ZSmul (-1) Ak) →
        let Pinv := f1ZAdjoint 0 P
        let term1 := f1ZProd 0 0 Pderiv Pinv
        let term2 := f1ZProd 1 0 (f1ZProd 0 1 P Ak) Pinv
        let Aphi := h2GivenCompGenerator P Pinv Pderiv Ak
        f1ZIsAnalytic (-1) U term1 ∧
        f1ZEqOn U (f1ZAdjoint (-1) term1) (f1ZSmul (-1) term1) ∧
        f1ZIsAnalytic 1 U term2 ∧
        f1ZEqOn U (f1ZAdjoint 1 term2) (f1ZSmul (-1) term2) ∧
        f1ZIsAnalytic 1 U Aphi ∧
        f1ZEqOn U (f1ZAdjoint 1 Aphi) (f1ZSmul (-1) Aphi) ∧
        (∀ q ∈ U, f1Principal 1 Aphi q = f1Principal 1 Ak q) ∧
        ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U Q →
          let R := f1ZProd m 0 (f1ZProd 0 m P Q) Pinv
          f1ZEqOn U
            (f1ZAdd
              (f1ZAdd (f1ZProd m 0 (f1ZProd 0 m Pderiv Q) Pinv)
                (f1ZProd m 0 (f1ZProd 0 m P (f1ZComm 1 m Ak Q)) Pinv))
              (f1ZProd m 0 (f1ZProd 0 m P Q) (f1ZAdjoint 0 Pderiv)))
            (f1ZComm 1 m Aphi R)) ∧
     (∃ (P Pderiv : ℂ → F1ZSym) (Ak : F1ZSym),
        f1ZIsAnalytic 1 f1ConicSector Ak ∧
        f1ZEqOn f1ConicSector (f1ZAdjoint 1 Ak) (f1ZSmul (-1) Ak) ∧
        (∀ s : ℂ,
          f1ZIsAnalytic 0 f1ConicSector (P s) ∧
          f1FirstUnitClass f1ConicSector (P s) ∧
          f1ZEqOn f1ConicSector (f1ZProd 0 0 (f1ZAdjoint 0 (P s)) (P s)) f1ZOne ∧
          f1ZEqOn f1ConicSector (f1ZProd 0 0 (P s) (f1ZAdjoint 0 (P s))) f1ZOne ∧
          f1ZIsAnalytic (-1) f1ConicSector (Pderiv s) ∧
          (∀ d : ℤ, ∀ q ∈ f1ConicSector,
            HasDerivAt (fun u => P u d q.1 q.2) (Pderiv s d q.1 q.2) s) ∧
          f1ZEqOn f1ConicSector
            (f1ZAdd (f1ZProd 0 0 (Pderiv s) (f1ZAdjoint 0 (P s)))
              (f1ZProd 0 0 (P s) (f1ZAdjoint 0 (Pderiv s))))
            f1ZZero) ∧
        ∃ q ∈ f1ConicSector,
          f1ZProd 0 0 (Pderiv 1) (f1ZAdjoint 0 (P 1)) (-1) q.1 q.2 ≠ 0 ∧
          h2GivenCompGenerator (P 1) (f1ZAdjoint 0 (P 1)) (Pderiv 1) Ak (-1) q.1 q.2 ≠
            Ak (-1) q.1 q.2)) :=
  ⟨fun _ _ _ _ hOpen _ _ hP hPu hPl _ hPd hUnitDeriv hAk hAkS =>
      let hd := h2_part4b_decomp hF1 hOpen hP hPu hPd hUnitDeriv hAk hAkS
      ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2,
        fun m Q hQ => h2_part4b_deriv_law hF1 hOpen hP hPl hPd hUnitDeriv hAk hd.1 hd.2.2.1 m Q hQ⟩,
    h2_part4b_witness hF1⟩

/-! ### Part 3a: Pathwise Local Quantization of Holomorphic Contact Germ Families -/

private lemma h2_analyticAt_fin3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 f2 : E → ℂ} {a : E}
    (h0 : AnalyticAt ℂ f0 a) (h1 : AnalyticAt ℂ f1 a) (h2 : AnalyticAt ℂ f2 a) :
    AnalyticAt ℂ (fun x => (![f0 x, f1 x, f2 x] : F1Coord)) a := by
  have heq : (fun x => (![f0 x, f1 x, f2 x] : F1Coord)) =
      fun x => f0 x • Pi.single 0 (1 : ℂ) + f1 x • Pi.single 1 (1 : ℂ) + f2 x • Pi.single 2 (1 : ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]; exact ((h0.smul analyticAt_const).add (h1.smul analyticAt_const)).add (h2.smul analyticAt_const)

private lemma h2_contactPt_coords_ana {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → H2ContactPt} {a : E} (hf : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (fun x => (f x).1) a ∧
    AnalyticAt ℂ (fun x => (f x).2.1 0) a ∧ AnalyticAt ℂ (fun x => (f x).2.1 1) a ∧
    AnalyticAt ℂ (fun x => (f x).2.2 0) a ∧ AnalyticAt ℂ (fun x => (f x).2.2 1) a :=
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

private lemma h2_weightedLeading_ana_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {lam : E → ℂ} {L : E → Matrix (Fin 4) (Fin 4) ℂ} {g : E → H2ContactPt} {a : E}
    (hlam : AnalyticAt ℂ lam a) (hL : ∀ i j : Fin 4, AnalyticAt ℂ (fun x => L x i j) a)
    (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (fun x => h2WeightedLeading (lam x) (L x) (g x)) a := by
  obtain ⟨hz, hq0, hq1, hp0, hp1⟩ := h2_contactPt_coords_ana hg
  have hu : ∀ j : Fin 4, AnalyticAt ℂ (fun x => h2ToSymp (g x).2 j) a := fun j => by
    fin_cases j; exacts [hq0, hq1, hp0, hp1]
  have hmul : ∀ i : Fin 4, AnalyticAt ℂ (fun x => (L x).mulVec (h2ToSymp (g x).2) i) a := fun i => by
    rw [show (fun x => (L x).mulVec (h2ToSymp (g x).2) i) = fun x => ∑ j : Fin 4, L x i j * h2ToSymp (g x).2 j from
      funext fun x => by simp [Matrix.mulVec, dotProduct]]
    exact h2_analyticAt_sum _ _ _ fun j _ => (hL i j).mul (hu j)
  have hQ : AnalyticAt ℂ (fun x => h2LeadingQuad (lam x) (L x) (h2ToSymp (g x).2)) a :=
    (analyticAt_const (v := (1 / 2 : ℂ))).mul ((hlam.mul (((hu 2).mul (hu 0)).add ((hu 3).mul (hu 1)))).sub
      (((hmul 2).mul (hmul 0)).add ((hmul 3).mul (hmul 1))))
  exact h2_analyticAt_prod ((hlam.mul hz).add hQ)
    (h2_analyticAt_prod (h2_analyticAt_fin2 (hmul 0) (hmul 1)) (h2_analyticAt_fin2 (hmul 2) (hmul 3)))

private lemma h2_contactTrans_ana_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {b f : E → H2ContactPt} {a : E} (hb : AnalyticAt ℂ b a) (hf : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (fun x => h2ContactTrans (b x) (f x)) a := by
  obtain ⟨b1, bq0, bq1, bp0, bp1⟩ := h2_contactPt_coords_ana hb
  obtain ⟨f1, fq0, fq1, fp0, fp1⟩ := h2_contactPt_coords_ana hf
  exact h2_analyticAt_prod ((f1.add b1).sub ((bp0.mul fq0).add (bp1.mul fq1)))
    (h2_analyticAt_prod (h2_analyticAt_fin2 (fq0.add bq0) (fq1.add bq1))
      (h2_analyticAt_fin2 (fp0.add bp0) (fp1.add bp1)))

private lemma h2_contactTransPhase_ana_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {b : E → H2ContactPt} {q : E → F1PhasePt} {a : E}
    (hb : AnalyticAt ℂ b a) (hq : AnalyticAt ℂ q a) :
    AnalyticAt ℂ (fun x => h2ContactTransPhase (b x) (q x)) a := by
  obtain ⟨b1, bq0, bq1, bp0, bp1⟩ := h2_contactPt_coords_ana hb
  have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun x => (q x).1 i) a := fun i =>
    (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt _).comp hq
  have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun x => (q x).2 i) a := fun i =>
    (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _).comp hq
  exact h2_analyticAt_prod
    (h2_analyticAt_fin3 (((hy 0).add b1).sub ((bp0.mul (hy 1)).add (bp1.mul (hy 2))))
      ((hy 1).add bq0) ((hy 2).add bq1))
    (h2_analyticAt_fin3 (hp 0) ((hp 1).add (bp0.mul (hp 0))) ((hp 2).add (bp1.mul (hp 0))))

private lemma h2_p9ToH2Pt_h2ToP9Pt (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> (funext i; fin_cases i <;> rfl)

private lemma h2_h2ToP9Pt_p9ToH2Pt (x : P9Pt) : h2ToP9Pt (p9ToH2Pt x) = x := by
  funext i; fin_cases i <;> rfl

private lemma h2_phaseToContact_contactToPhase (x : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h2_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  have h0 : q.2 0 ≠ 0 := hq
  apply Prod.ext
  · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact]
  · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ h0]

private lemma h2_phaseToContact_scale (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private lemma h2_pi_ana {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    AnalyticAt ℂ (fun w : F1PhasePt => p9ToH2Pt (f1PhaseToContact w)) q := by
  have h0 : q.2 0 ≠ 0 := hq
  have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.1 i) q := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.2 i) q := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  exact h2_analyticAt_prod (hy 0)
    (h2_analyticAt_prod (h2_analyticAt_fin2 (hy 1) (hy 2))
      (h2_analyticAt_fin2 ((hp 1).div (hp 0) h0) ((hp 2).div (hp 0) h0)))

private lemma h2_conicTube_basics (a0 : H2ContactPt) (r : ℝ) :
    IsOpen (h2ConicTube a0 r) ∧ f1IsConic (h2ConicTube a0 r) ∧ h2ConicTube a0 r ⊆ f1ConicSector := by
  have hOsec : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  refine ⟨?_, ?_, fun q hq => hq.1⟩
  · rw [Metric.isOpen_iff]; intro q hq
    have hcont : ContinuousAt (fun w : F1PhasePt => ‖p9ToH2Pt (f1PhaseToContact w) - a0‖) q :=
      ((h2_pi_ana hq.1).continuousAt.sub continuousAt_const).norm
    exact Metric.mem_nhds_iff.mp (Filter.inter_mem (hOsec.mem_nhds hq.1)
      (hcont.preimage_mem_nhds ((isOpen_gt' r).mem_nhds hq.2)))
  · intro q hq c hc
    exact ⟨mul_ne_zero hc hq.1, by
      show ‖p9ToH2Pt (f1PhaseToContact (q.1, c • q.2)) - a0‖ < r
      rw [h2_phaseToContact_scale q hc]; exact hq.2⟩

private lemma h2_contactSymplect_pi (φ : H2ContactPt → H2ContactPt) (c : H2ContactPt → ℂ)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc : c (p9ToH2Pt (f1PhaseToContact q)) ≠ 0) :
    let Φq := f1ContactSymplect (fun y => h2ToP9Pt (φ (p9ToH2Pt y))) (fun y => c (p9ToH2Pt y)) q
    Φq ∈ f1ConicSector ∧
    p9ToH2Pt (f1PhaseToContact Φq) = φ (p9ToH2Pt (f1PhaseToContact q)) ∧
    Φq.2 0 = (c (p9ToH2Pt (f1PhaseToContact q)))⁻¹ * q.2 0 := by
  dsimp only
  have ht : (c (p9ToH2Pt (f1PhaseToContact q)))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hq
  exact ⟨ht, by simp only [f1ContactSymplect, h2_phaseToContact_contactToPhase _ ht, h2_p9ToH2Pt_h2ToP9Pt],
    by simp [f1ContactSymplect, f1ContactToPhase]⟩

private lemma h2_contactSymplect_comp
    (φ1 φ2 : H2ContactPt → H2ContactPt) (c1 c2 : H2ContactPt → ℂ)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc2 : c2 (p9ToH2Pt (f1PhaseToContact q)) ≠ 0) :
    f1ContactSymplect (fun y => h2ToP9Pt (φ1 (p9ToH2Pt y))) (fun y => c1 (p9ToH2Pt y))
      (f1ContactSymplect (fun y => h2ToP9Pt (φ2 (p9ToH2Pt y))) (fun y => c2 (p9ToH2Pt y)) q) =
    f1ContactSymplect (fun y => h2ToP9Pt (φ1 (φ2 (p9ToH2Pt y))))
      (fun y => c1 (φ2 (p9ToH2Pt y)) * c2 (p9ToH2Pt y)) q := by
  have hpi := h2_contactSymplect_pi φ2 c2 hq hc2
  simp only [f1ContactSymplect] at hpi ⊢
  rw [hpi.2.1, hpi.2.2]; congr 1; rw [mul_inv_rev]; ring

private lemma h2_contactTransPhase_eq_symplect (a : H2ContactPt) {q : F1PhasePt}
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

private lemma h2_joint_iter_dir {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {Ω : Set P} {U : Set F1PhasePt} (hOΩ : IsOpen Ω) (hOU : IsOpen U) (v : F1PhasePt) (n : ℕ) :
    ∀ {f : P → F1PhasePt → ℂ},
      AnalyticOnNhd ℂ (fun x : P × F1PhasePt => f x.1 x.2) (Ω ×ˢ U) →
      AnalyticOnNhd ℂ (fun x : P × F1PhasePt =>
        ((fun g y => fderiv ℂ g y v)^[n] (f x.1)) x.2) (Ω ×ˢ U) := by
  induction n with
  | zero => intro f hf; exact hf
  | succ n ih =>
    intro f hf; have hG := ih hf
    let G : P × F1PhasePt → ℂ := fun x => ((fun g y => fderiv ℂ g y v)^[n] (f x.1)) x.2
    intro x hx
    have hev : (fun z : P × F1PhasePt => ((fun g y => fderiv ℂ g y v)^[n + 1] (f z.1)) z.2) =ᶠ[𝓝 x]
        fun z => fderiv ℂ G z (0, v) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω ×ˢ U, (hOΩ.prod hOU).mem_nhds hx, fun z hz => by
        dsimp only; rw [Function.iterate_succ_apply']
        exact h2_fderiv_mk_right (hG z hz).differentiableAt v⟩
    exact (DirectionalDerivatives.analyticAt_directional (hG x hx) (0, v)).congr hev.symm

private lemma h2_contactPath_liouville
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
    have hpi_d := (h2_pi_ana hw).differentiableAt.hasFDerivAt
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
    have hφ_pi := (hφ_ana _ (hpi_ball q hq)).comp (h2_pi_ana hq.1)
    have hc_pi := (hc_ana _ (hpi_ball q hq)).comp (h2_pi_ana hq.1)
    have hp0 := ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
    have ht := (hc_pi.inv (hc_ne _ (hpi_ball q hq))).mul hp0
    obtain ⟨hz, hq0, hq1, hqp0, hqp1⟩ := h2_contactPt_coords_ana hφ_pi
    exact h2_analyticAt_prod (h2_analyticAt_fin3 hz hq0 hq1)
      (h2_analyticAt_fin3 ht (ht.mul hqp0) (ht.mul hqp1))
  have hΦ_fd := hΦ_ana.differentiableAt.hasFDerivAt
  have hcomp_c : ∀ i : Fin 3, fderiv ℂ (fun w => (Φ w).1 i) q v = (fderiv ℂ Φ q v).1 i := fun i =>
    congrArg (fun L => L v) ((((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q hΦ_fd).fderiv)
  simp_rw [hcomp_c]
  have hc_q := hc_ne _ (hpi_ball q hq)
  have hpm := h2_contactSymplect_pi φ c hq.1 hc_q
  rw [← htheta_pi (Φ q) hpm.1 (fderiv ℂ Φ q v)]
  have hpi_comp : fderiv ℂ pi (Φ q) (fderiv ℂ Φ q v) = fderiv ℂ φ (pi q) (fderiv ℂ pi q v) := by
    have h1 := (h2_pi_ana hpm.1).differentiableAt.hasFDerivAt.comp q hΦ_fd
    have h2 := (hφ_ana _ (hpi_ball q hq)).differentiableAt.hasFDerivAt.comp q (h2_pi_ana hq.1).differentiableAt.hasFDerivAt
    have hev : pi ∘ Φ =ᶠ[𝓝 q] φ ∘ pi := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨h2ConicTube 0 r_big, (h2_conicTube_basics 0 r_big).1.mem_nhds hq, fun w hw =>
        (h2_contactSymplect_pi φ c hw.1 (hc_ne _ (hpi_ball w hw))).2.1⟩
    exact congrArg (fun L => L v) (h1.unique (h2.congr_of_eventuallyEq hev))
  have hpm1 : pi (Φ q) = φ (pi q) := hpm.2.1
  have hpm2 : (Φ q).2 0 = (c (pi q))⁻¹ * q.2 0 := hpm.2.2
  rw [hpi_comp, hpm1, hpm2, hcont _ (hpi_ball q hq) (fderiv ℂ pi q v)]
  have hcancel : (c (pi q))⁻¹ * q.2 0 * (c (pi q) * h2Alpha (pi q) (fderiv ℂ pi q v)) =
      q.2 0 * h2Alpha (pi q) (fderiv ℂ pi q v) := by field_simp [hc_q]
  rw [hcancel, htheta_pi q hq.1 v]

private lemma h2_contactPath_ode {D_t : Set ℂ} {U_big : Set F1PhasePt}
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
      (h2_analyticAt_prod analyticAt_const analyticAt_id)).differentiableAt.hasFDerivAt
  have hDF_c1 : ∀ (j : Fin 3) (v : F1PhasePt),
      (fderiv ℂ (Φ t) q v).1 j = fderiv ℂ (fun p => (F p).1 j) (t, q) (0, v) := fun j v => by
    rw [h2_fderiv_mk_right (hΦ_ana (t, q) ⟨ht, hq⟩).differentiableAt v]
    have h2 := (((ContinuousLinearMap.proj (R := ℂ) j).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp (t, q)
      (hΦ_ana (t, q) ⟨ht, hq⟩).differentiableAt.hasFDerivAt).fderiv
    exact (congrArg (fun L => L (0, v)) h2).symm
  have hDF_c2 : ∀ (j : Fin 3) (v : F1PhasePt),
      (fderiv ℂ (Φ t) q v).2 j = fderiv ℂ (fun p => (F p).2 j) (t, q) (0, v) := fun j v => by
    rw [h2_fderiv_mk_right (hΦ_ana (t, q) ⟨ht, hq⟩).differentiableAt v]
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
          exact (h2_fderiv_mk_right (hF1_ana j (t, w) ⟨ht, hw⟩).differentiableAt b).symm⟩
      have hfdL : HasFDerivAt
          (fun w : F1PhasePt => ∑ j : Fin 3, (F (t, w)).2 j * fderiv ℂ (fun z => (F z).1 j) (t, w) (0, b))
          (∑ j : Fin 3,
            ((F (t, q)).2 j • ((fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (0, b)) (t, q)).comp (ContinuousLinearMap.inr ℂ ℂ F1PhasePt)) +
             (fderiv ℂ (fun z => (F z).1 j) (t, q) (0, b)) • ((fderiv ℂ (fun p => (F p).2 j) (t, q)).comp (ContinuousLinearMap.inr ℂ ℂ F1PhasePt)))) q :=
        HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun j _ =>
          ((hF2_ana j (t, q) ⟨ht, hq⟩).differentiableAt.hasFDerivAt.comp q (h2_hasFDerivAt_mk_right t q)).mul
            ((DirectionalDerivatives.analyticAt_directional (hF1_ana j (t, q) ⟨ht, hq⟩)
              (0, b)).differentiableAt.hasFDerivAt.comp q (h2_hasFDerivAt_mk_right t q))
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
        Finset.sum_congr rfl fun j _ => congrArg _ (h2_hasDerivAt_mk_left_comp (hF1_ana j (t, w) ⟨ht, hw⟩).differentiableAt).deriv⟩
    have hfdH_at : HasFDerivAt
        (fun w : F1PhasePt => ∑ j : Fin 3, (F (t, w)).2 j * fderiv ℂ (fun z => (F z).1 j) (t, w) (1, 0))
        (∑ j : Fin 3,
          ((F (t, q)).2 j • ((fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (1, 0)) (t, q)).comp (ContinuousLinearMap.inr ℂ ℂ F1PhasePt)) +
           (fderiv ℂ (fun z => (F z).1 j) (t, q) (1, 0)) • ((fderiv ℂ (fun p => (F p).2 j) (t, q)).comp (ContinuousLinearMap.inr ℂ ℂ F1PhasePt)))) q :=
      HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun j _ =>
        ((hF2_ana j (t, q) ⟨ht, hq⟩).differentiableAt.hasFDerivAt.comp q (h2_hasFDerivAt_mk_right t q)).mul
          ((DirectionalDerivatives.analyticAt_directional (hF1_ana j (t, q) ⟨ht, hq⟩)
            (1, 0)).differentiableAt.hasFDerivAt.comp q (h2_hasFDerivAt_mk_right t q))
    have hLiouv_ev : (fun τ : ℂ =>
        ∑ j : Fin 3, (F (τ, q)).2 j * fderiv ℂ (fun z => (F z).1 j) (τ, q) (0, v)) =ᶠ[𝓝 t]
        fun _ => ∑ j : Fin 3, q.2 j * v.1 j :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨D_t, hODt.mem_nhds ht, fun τ hτ => by
        dsimp only; rw [← hLiouville τ hτ q hq v]; refine Finset.sum_congr rfl fun j _ => ?_; congr 1
        exact (h2_fderiv_mk_right (hF1_ana j (τ, q) ⟨hτ, hq⟩).differentiableAt v).symm⟩
    have hLiouv_dt : (∑ j : Fin 3, (fderiv ℂ (fun p => (F p).2 j) (t, q) (1, 0) *
          fderiv ℂ (fun p => (F p).1 j) (t, q) (0, v) +
        (F (t, q)).2 j * fderiv ℂ (fun p => fderiv ℂ (fun z => (F z).1 j) p (0, v)) (t, q) (1, 0))) = 0 :=
      (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun j _ =>
        (h2_hasDerivAt_mk_left_comp (hF2_ana j (t, q) ⟨ht, hq⟩).differentiableAt).mul
          (h2_hasDerivAt_mk_left_comp (DirectionalDerivatives.analyticAt_directional (hF1_ana j (t, q) ⟨ht, hq⟩)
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
    rw [hlin, ← hH_deriv_eq v, hsymp v XH, h2_fderiv_F1PhasePt_expand]
    simp only [ω, XH, ← Finset.sum_sub_distrib]; exact Finset.sum_eq_zero fun j _ => by ring)
  intro i
  refine ⟨(h2_hasDerivAt_mk_left_comp (hF1_ana i (t, q) ⟨ht, hq⟩).differentiableAt).congr_deriv ?_,
    (h2_hasDerivAt_mk_left_comp (hF2_ana i (t, q) ⟨ht, hq⟩).differentiableAt).congr_deriv ?_⟩
  · rw [← hdF_t1 i, hvec_eq]
    have h1 := (((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q hDF_at).fderiv
    rw [show (fderiv ℂ (Φ t) q XH).1 i = fderiv ℂ (fun w => (Φ t w).1 i) q XH from
      (congrArg (fun L => L XH) h1).symm, h2_fderiv_F1PhasePt_expand]
    simp only [f1Poisson, XH]; exact Finset.sum_congr rfl fun j _ => by ring
  · rw [← hdF_t2 i, hvec_eq]
    have h1 := (((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.comp q hDF_at).fderiv
    rw [show (fderiv ℂ (Φ t) q XH).2 i = fderiv ℂ (fun w => (Φ t w).2 i) q XH from
      (congrArg (fun L => L XH) h1).symm, h2_fderiv_F1PhasePt_expand]
    simp only [f1Poisson, XH]; exact Finset.sum_congr rfl fun j _ => by ring

private lemma h2_skewLift_family_ana (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {Ω : Set P} {U_big : Set F1PhasePt} {H : P → F1PhasePt → ℂ}
    (hOΩ : IsOpen Ω) (hOU : IsOpen U_big) (hCU : f1IsConic U_big)
    (hH_ana : AnalyticOnNhd ℂ (fun p : P × F1PhasePt => H p.1 p.2) (Ω ×ˢ U_big))
    (hH_hom : ∀ μ ∈ Ω, f1IsHomog 1 U_big (H μ)) :
    let B : P → F1ZSym := fun μ => f1OfDrop 1 (f1SkewLift (H μ))
    h2FamilyIsAnalytic 1 Ω U_big B ∧
    (∀ μ ∈ Ω, ∀ q ∈ U_big, f1Principal 1 (B μ) q = H μ q) ∧
    (∀ μ ∈ Ω, f1ZEqOn U_big (f1ZAdjoint 1 (B μ)) (f1ZSmul (-1) (B μ))) := by
  intro B
  have hB_pt : ∀ μ ∈ Ω, f1DropIsAnalytic 1 U_big (f1SkewLift (H μ)) ∧
      (∀ q ∈ U_big, f1SkewLift (H μ) 0 q.1 q.2 = H μ q) ∧
      (∀ k, ∀ q ∈ U_big, f1DropAdjoint (f1SkewLift (H μ)) k q.1 q.2 = -f1SkewLift (H μ) k q.1 q.2) :=
    fun μ hμ => hF1.2.2.2.1 U_big (H μ) hOU hCU
      (fun q hq => AnalyticAt.comp (f := fun w : F1PhasePt => (μ, w)) (hH_ana (μ, q) ⟨hμ, hq⟩)
        (h2_analyticAt_prod analyticAt_const analyticAt_id)) (hH_hom μ hμ)
  have hHneg : AnalyticOnNhd ℂ (fun p : P × F1PhasePt => f1NegMom (H p.1) p.2) (Ω ×ˢ U_big) := by
    intro p hp
    have hneg_mem : (p.1, (p.2.1, -p.2.2)) ∈ Ω ×ˢ U_big :=
      ⟨hp.1, by simpa using hCU p.2 hp.2 (-1) (by norm_num)⟩
    have hlin : AnalyticAt ℂ (fun z : P × F1PhasePt => (z.1, (z.2.1, -z.2.2))) p :=
      h2_analyticAt_prod analyticAt_fst
        (((ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod
          (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))).analyticAt p.2 |>.comp analyticAt_snd)
    exact AnalyticAt.comp (f := fun z : P × F1PhasePt => (z.1, (z.2.1, -z.2.2))) (hH_ana _ hneg_mem) hlin
  have hiter_ana : ∀ α : Fin 3 → ℕ, AnalyticOnNhd ℂ
      (fun p : P × F1PhasePt => f1IterP α (f1IterY α (f1NegMom (H p.1))) p.2) (Ω ×ˢ U_big) := fun α =>
    have hY0 := h2_joint_iter_dir (f := fun μ => f1NegMom (H μ)) hOΩ hOU (Pi.single 0 1, (0 : F1Coord)) (α 0) hHneg
    have hY1 := h2_joint_iter_dir (f := fun μ => (f1DY 0)^[α 0] (f1NegMom (H μ))) hOΩ hOU (Pi.single 1 1, (0 : F1Coord)) (α 1) hY0
    have hY2 := h2_joint_iter_dir (f := fun μ => (f1DY 1)^[α 1] ((f1DY 0)^[α 0] (f1NegMom (H μ)))) hOΩ hOU (Pi.single 2 1, (0 : F1Coord)) (α 2) hY1
    have hP0 := h2_joint_iter_dir (f := fun μ => f1IterY α (f1NegMom (H μ))) hOΩ hOU ((0 : F1Coord), Pi.single 0 1) (α 0) hY2
    have hP1 := h2_joint_iter_dir (f := fun μ => (f1DP 0)^[α 0] (f1IterY α (f1NegMom (H μ)))) hOΩ hOU ((0 : F1Coord), Pi.single 1 1) (α 1) hP0
    h2_joint_iter_dir (f := fun μ => (f1DP 1)^[α 1] ((f1DP 0)^[α 0] (f1IterY α (f1NegMom (H μ))))) hOΩ hOU ((0 : F1Coord), Pi.single 2 1) (α 2) hP1
  refine ⟨⟨⟨hOΩ, hOU, hCU, fun _ _ d hd _ _ => by simp [B, f1OfDrop, not_le.mpr hd], fun r => ⟨?_, fun μ hμ => ?_⟩⟩, ?_⟩,
    fun μ hμ q hq => by
      simp only [f1Principal, B, f1OfDrop, le_refl, ↓reduceIte, sub_self, Int.toNat_zero]
      exact (hB_pt μ hμ).2.1 q hq,
    fun μ hμ d q hq => by
      simp only [f1ZAdjoint, f1ZSmul, B, f1OfDrop, h2_f1ToDrop_ofDrop]
      split_ifs with hd
      · rw [(hB_pt μ hμ).2.2 (1 - d).toNat q hq]; ring
      · ring⟩
  · have hle : (1 - (r : ℤ)) ≤ 1 := by omega
    have hn : (1 - (1 - (r : ℤ))).toNat = r := by omega
    have hpiece_eq : (fun p : P × F1PhasePt => B p.1 (1 - (r : ℤ)) p.2.1 p.2.2) =
        fun p => (1 / 2 : ℂ) * ((if r = 0 then H p.1 p.2 else 0) -
          ∑ a0 ∈ Finset.range (r + 1), ∑ a1 ∈ Finset.range (r + 1 - a0),
            ((f1MultiFact ![a0, a1, r - a0 - a1] : ℂ))⁻¹ *
              f1IterP ![a0, a1, r - a0 - a1] (f1IterY ![a0, a1, r - a0 - a1] (f1NegMom (H p.1))) p.2) := by
      funext p
      simp only [B, f1OfDrop, hle, ↓reduceIte, hn, f1SkewLift, f1DropQ0, f1DropAdjoint, f1MultiSum]
      congr 2
      have hzeroY : ∀ (i : Fin 3) (n : ℕ), (f1DY i)^[n] (fun _ => (0 : ℂ)) = fun _ => 0 := fun i n => by
        induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih]; funext w; simp [f1DY]
      have hzeroP : ∀ (i : Fin 3) (n : ℕ), (f1DP i)^[n] (fun _ => (0 : ℂ)) = fun _ => 0 := fun i n => by
        induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih]; funext w; simp [f1DP]
      rw [Finset.sum_eq_single 0 (fun r' _ hr' => Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => by
          rw [show f1NegMom (f1Piece (f1DropQ0 (H p.1)) r') = fun _ => 0 from
            funext fun w => by simp [f1NegMom, f1Piece, f1DropQ0, hr']]
          simp [f1IterY, f1IterP, hzeroY, hzeroP])
        (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h)]
      simp only [Nat.sub_zero]; rfl
    rw [hpiece_eq]; intro p hp
    have hhead : AnalyticAt ℂ (fun p : P × F1PhasePt => if r = 0 then H p.1 p.2 else 0) p := by
      by_cases hr0 : r = 0
      · simp only [hr0, ↓reduceIte]; exact hH_ana p hp
      · simp only [hr0, ↓reduceIte]; exact analyticAt_const
    exact analyticAt_const.mul (hhead.sub (h2_analyticAt_sum _ _ _ fun a0 _ =>
      h2_analyticAt_sum _ _ _ fun a1 _ => analyticAt_const.mul (hiter_ana ![a0, a1, r - a0 - a1] p hp)))
  · intro q hq c hc
    have hle : (1 - (r : ℤ)) ≤ 1 := by omega
    have hn : (1 - (1 - (r : ℤ))).toNat = r := by omega
    simpa only [f1ZPiece, f1Piece, B, f1OfDrop, hle, ↓reduceIte, hn] using ((hB_pt μ hμ).1.2.2.1 r).2 q hq c hc
  · intro S K hS hSsub hK hKsub
    have hrad : ∃ rad : ℝ, 0 < rad ∧
        ∀ q ∈ K, Metric.closedBall q.1 rad ×ˢ Metric.closedBall q.2 rad ⊆ U_big := by
      by_cases hKne : K.Nonempty
      · choose δ hδpos hδsub using fun q (hq : q ∈ K) => Metric.isOpen_iff.mp hOU q (hKsub hq)
        obtain ⟨sfin, hsfin⟩ := hK.elim_finite_subcover (fun q : K => Metric.ball q.1 (δ q.1 q.2 / 2))
          (fun _ => Metric.isOpen_ball) (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hδpos q hq))⟩)
        have hsne : sfin.Nonempty := by
          obtain ⟨q0, hq0⟩ := hKne; have hm := hsfin hq0; simp only [Set.mem_iUnion] at hm
          obtain ⟨a, ha, _⟩ := hm; exact ⟨a, ha⟩
        let rad : ℝ := sfin.inf' hsne (fun a => δ a.1 a.2 / 4)
        refine ⟨rad, (Finset.lt_inf'_iff hsne).mpr fun a _ => by have := hδpos a.1 a.2; linarith, fun q hq z hz => ?_⟩
        have hm := hsfin hq; simp only [Set.mem_iUnion] at hm; obtain ⟨a, ha, hqa⟩ := hm
        have hrad_le : rad ≤ δ a.1 a.2 / 4 := Finset.inf'_le (fun b => δ b.1 b.2 / 4) ha
        have hzq : dist z q ≤ rad := by rw [Prod.dist_eq]; exact max_le (Metric.mem_closedBall.mp hz.1) (Metric.mem_closedBall.mp hz.2)
        have hza : dist z a.1 < δ a.1 a.2 := by
          have := dist_triangle z q a.1; have := Metric.mem_ball.mp hqa; have := hδpos a.1 a.2; linarith
        exact hδsub a.1 a.2 (Metric.mem_ball.mpr hza)
      · rw [Set.not_nonempty_iff_eq_empty] at hKne; exact ⟨1, zero_lt_one, fun q hq => by simp [hKne] at hq⟩
    obtain ⟨rad, hrad_pos, hrad_sub⟩ := hrad
    let K_thick : Set F1PhasePt := (fun p : F1PhasePt × F1PhasePt => p.1 + p.2) '' (K ×ˢ Metric.closedBall 0 rad)
    have hKt_sub : K_thick ⊆ U_big := by
      rintro _ ⟨⟨q, d⟩, ⟨hq, hd⟩, rfl⟩; apply hrad_sub q hq
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hd
      exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using (le_max_left _ _).trans hd,
        by simpa [Metric.mem_closedBall, dist_eq_norm] using (le_max_right _ _).trans hd⟩
    obtain ⟨C, hC⟩ := (hS.prod ((hK.prod (isCompact_closedBall (0 : F1PhasePt) rad)).image continuous_add)).exists_bound_of_continuousOn
      (hH_ana.continuousOn.mono (Set.prod_mono hSsub hKt_sub))
    refine ⟨max C 0, 3 / (rad * rad), ?_⟩
    simpa only [B, h2_f1ToDrop_ofDrop] using hF1.2.2.2.2.1 P S U_big K H rad rad (max C 0) hOU hCU
      hrad_pos hrad_pos (le_max_right C 0)
      (fun μ hμ => ⟨fun q hq => AnalyticAt.comp (f := fun w : F1PhasePt => (μ, w)) (hH_ana (μ, q) ⟨hSsub hμ, hq⟩)
        (h2_analyticAt_prod analyticAt_const analyticAt_id), hH_hom μ (hSsub hμ)⟩)
      hrad_sub (fun μ hμ q hq z hz => (hC (μ, z) ⟨hμ, ⟨(q, z - q), ⟨hq, by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        exact max_le (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.1)
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2)⟩, add_sub_cancel q z⟩⟩).trans (le_max_left C 0))

private lemma h2_contactPath_isClassicalTubeFlow (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {r_src r_tgt r_big : ℝ}
    {φ ψ : ℂ → E → H2ContactPt → H2ContactPt} {c : ℂ → E → H2ContactPt → ℂ}
    (hDt : h2IsStarTimeDom D_t) (hOΩ : IsOpen Ω_μ) (hr_tgt_big : r_tgt ≤ r_big)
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
    h2IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ ∧
    h2FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U_big (fun x => B x.1 x.2) ∧
    (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, f1Principal 1 (B t μ) q = H t μ q) ∧
    (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1ZEqOn U_big (f1ZAdjoint 1 (B t μ)) (f1ZSmul (-1) (B t μ))) := by
  intro U_src U_tgt U_big Φ Ψ H B
  have hb_src := h2_conicTube_basics 0 r_src
  have hb_tgt := h2_conicTube_basics 0 r_tgt
  have hb_big := h2_conicTube_basics 0 r_big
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
      h2_analyticAt_prod analyticAt_fst
        (h2_analyticAt_prod (h2_ana_snd_fst x)
          (AnalyticAt.comp (g := pi) (f := fun w : ℂ × E × F1PhasePt => w.2.2) (h2_pi_ana hx.2.2.1) (h2_ana_snd_snd x)))
    have hφ_x := AnalyticAt.comp (f := fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, pi w.2.2))
      (hφ_ana _ ⟨hx.1, hx.2.1, hpi_ball hx.2.2⟩) hpi_x
    have hc_x := AnalyticAt.comp (f := fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, pi w.2.2))
      (hc_ana _ ⟨hx.1, hx.2.1, hpi_ball hx.2.2⟩) hpi_x
    have hp0 := (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
      ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).analyticAt x
    have ht := (hc_x.inv (hc_ne x.1 hx.1 x.2.1 hx.2.1 _ (hpi_ball hx.2.2))).mul hp0
    obtain ⟨hz, hq0, hq1, hqp0, hqp1⟩ := h2_contactPt_coords_ana hφ_x
    exact h2_analyticAt_prod (h2_analyticAt_fin3 hz hq0 hq1)
      (h2_analyticAt_fin3 ht (ht.mul hqp0) (ht.mul hqp1))
  have hΨ_ana : AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => Ψ x.1 x.2.1 x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_src) := by
    intro x hx
    have hpi_x : AnalyticAt ℂ (fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, pi w.2.2)) x :=
      h2_analyticAt_prod analyticAt_fst
        (h2_analyticAt_prod (h2_ana_snd_fst x)
          (AnalyticAt.comp (g := pi) (f := fun w : ℂ × E × F1PhasePt => w.2.2) (h2_pi_ana hx.2.2.1) (h2_ana_snd_snd x)))
    have hψ_x := AnalyticAt.comp (f := fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, pi w.2.2))
      (hψ_ana _ ⟨hx.1, hx.2.1, hpi_ball hx.2.2⟩) hpi_x
    have hc_x := AnalyticAt.comp (f := fun w : ℂ × E × F1PhasePt => (w.1, w.2.1, ψ w.1 w.2.1 (pi w.2.2)))
      (hc_ana _ ⟨hx.1, hx.2.1, (hψ_maps x.1 hx.1 x.2.1 hx.2.1 _ (hpi_ball hx.2.2)).1⟩)
      (h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod (h2_ana_snd_fst _) hψ_x))
    have hp0 := (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
      ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).analyticAt x
    have ht_raw : AnalyticAt ℂ (fun w : ℂ × E × F1PhasePt =>
        c w.1 w.2.1 (ψ w.1 w.2.1 (pi w.2.2)) * w.2.2.2 0) x := hc_x.mul hp0
    have ht : AnalyticAt ℂ (fun w : ℂ × E × F1PhasePt =>
        ((c w.1 w.2.1 (ψ w.1 w.2.1 (pi w.2.2)))⁻¹)⁻¹ * w.2.2.2 0) x :=
      ht_raw.congr (Filter.Eventually.of_forall fun _ => by dsimp only; rw [inv_inv])
    obtain ⟨hz, hq0, hq1, hqp0, hqp1⟩ := h2_contactPt_coords_ana hψ_x
    exact h2_analyticAt_prod (h2_analyticAt_fin3 hz hq0 hq1)
      (h2_analyticAt_fin3 ht (ht.mul hqp0) (ht.mul hqp1))
  have hΦ_scale : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, ∀ lam : ℂ, lam ≠ 0 →
      Φ t μ (q.1, lam • q.2) = ((Φ t μ q).1, lam • (Φ t μ q).2) := fun _ _ _ _ q _ lam hlam => by
    apply Prod.ext
    · simp only [Φ, f1ContactSymplect, f1ContactToPhase, h2_phaseToContact_scale q hlam]
    · funext i; fin_cases i <;> simp [Φ, f1ContactSymplect, f1ContactToPhase, h2_phaseToContact_scale q hlam] <;> ring
  have hΨ_scale : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ z ∈ U_src, ∀ lam : ℂ, lam ≠ 0 →
      Ψ t μ (z.1, lam • z.2) = ((Ψ t μ z).1, lam • (Ψ t μ z).2) := fun _ _ _ _ z _ lam hlam => by
    apply Prod.ext
    · simp only [Ψ, f1ContactSymplect, f1ContactToPhase, h2_phaseToContact_scale z hlam]
    · funext i; fin_cases i <;> simp [Ψ, f1ContactSymplect, f1ContactToPhase, h2_phaseToContact_scale z hlam] <;> ring
  have hH_ana : AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => H x.1 x.2.1 x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big) := by
    intro x hx
    refine h2_analyticAt_sum _ _ _ fun i _ => ?_
    have hΦ1 : AnalyticOnNhd ℂ (fun p : ℂ × E × F1PhasePt => (Φ p.1 p.2.1 p.2.2).1 i) (D_t ×ˢ Ω_μ ×ˢ U_big) :=
      fun p hp => (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt _).comp (hΦ_ana p hp)
    have hΦ2 : AnalyticAt ℂ (fun p : ℂ × E × F1PhasePt => (Φ p.1 p.2.1 p.2.2).2 i) x :=
      (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _).comp (hΦ_ana x hx)
    have hev : (fun p : ℂ × E × F1PhasePt => deriv (fun τ => (Φ τ p.2.1 p.2.2).1 i) p.1) =ᶠ[𝓝 x]
        fun p => fderiv ℂ (fun z : ℂ × E × F1PhasePt => (Φ z.1 z.2.1 z.2.2).1 i) p (1, 0, 0) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨D_t ×ˢ Ω_μ ×ˢ U_big, (hDt.1.prod (hOΩ.prod hb_big.1)).mem_nhds hx,
        fun p hp => (h2_hasDerivAt_mk_left_comp (hΦ1 p hp).differentiableAt).deriv⟩
    exact hΦ2.mul ((DirectionalDerivatives.analyticAt_directional (hΦ1 x hx) (1, 0, 0)).congr hev.symm)
  have hH_hom : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1IsHomog 1 U_big (H t μ) := fun t ht μ hμ q hq lam hlam => by
    simp only [H, zpow_one, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (Φ t μ (q.1, lam • q.2)).2 i = lam * (Φ t μ q).2 i := by rw [hΦ_scale t ht μ hμ q hq lam hlam]; rfl
    have hev : (fun τ => (Φ τ μ (q.1, lam • q.2)).1 i) =ᶠ[𝓝 t] fun τ => (Φ τ μ q).1 i :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨D_t, hDt.1.mem_nhds ht, fun τ hτ => by dsimp only; rw [hΦ_scale τ hτ μ hμ q hq lam hlam]⟩
    rw [h2, hev.deriv_eq]; ring
  have hB := h2_skewLift_family_ana hF1 (hDt.1.prod hOΩ) hb_big.1 hb_big.2.1
    (fun p hp => AnalyticAt.comp (f := fun z : (ℂ × E) × F1PhasePt => (z.1.1, z.1.2, z.2))
      (hH_ana (p.1.1, p.1.2, p.2) ⟨hp.1.1, hp.1.2, hp.2⟩)
      (h2_analyticAt_prod (analyticAt_fst.comp analyticAt_fst)
        (h2_analyticAt_prod (analyticAt_snd.comp analyticAt_fst) analyticAt_snd)))
    (fun x hx => hH_hom x.1 hx.1 x.2 hx.2)
  refine ⟨⟨hDt, hOΩ, hb_src.1, hb_src.2.1, hb_tgt.1, hb_tgt.2.1, hb_big.1, hb_big.2.1, hsub_tb,
      hH_ana, hH_hom, hΦ_ana, hΨ_ana, ?_, ?_, ?_, ?_, hΦ_scale, hΨ_scale, ?_⟩,
    hB.1, fun t ht μ hμ => hB.2.1 (t, μ) ⟨ht, hμ⟩, fun t ht μ hμ => hB.2.2 (t, μ) ⟨ht, hμ⟩⟩
  · intro t ht μ hμ q hq
    have hc_q := hc_ne t ht μ hμ _ (hpi_ball (hsub_tb hq))
    have hpm := h2_contactSymplect_pi (φ t μ) (c t μ) hq.1 hc_q
    refine ⟨⟨hpm.1, by show ‖pi (Φ t μ q) - 0‖ < r_src; dsimp only [pi, Φ]; rw [hpm.2.1]; simpa [Metric.mem_ball, dist_zero_right] using (hφ_maps t ht μ hμ _ (hpi_ball hq)).1⟩, ?_⟩
    dsimp only [Ψ, Φ]; rw [h2_contactSymplect_comp (ψ t μ) (φ t μ) (fun x => (c t μ (ψ t μ x))⁻¹) (c t μ) hq.1 hc_q]
    simp only [f1ContactSymplect]
    change f1ContactToPhase (h2ToP9Pt (ψ t μ (φ t μ (pi q)))) (((c t μ (ψ t μ (φ t μ (pi q))))⁻¹ * c t μ (pi q))⁻¹ * q.2 0) = q
    rw [(hφ_maps t ht μ hμ _ (hpi_ball hq)).2, inv_mul_cancel₀ hc_q, inv_one, one_mul, h2_h2ToP9Pt_p9ToH2Pt]
    exact h2_contactToPhase_phaseToContact hq.1
  · intro t ht μ hμ z hz
    have hψz := hψ_maps t ht μ hμ _ (hpi_ball hz)
    have hc_ψz := hc_ne t ht μ hμ _ hψz.1
    have hpm := h2_contactSymplect_pi (ψ t μ) (fun x => (c t μ (ψ t μ x))⁻¹) hz.1 (inv_ne_zero hc_ψz)
    refine ⟨⟨hpm.1, by show ‖pi (Ψ t μ z) - 0‖ < r_big; dsimp only [pi, Ψ]; rw [hpm.2.1]; simpa [Metric.mem_ball, dist_zero_right] using hψz.1⟩, ?_⟩
    dsimp only [Φ, Ψ]; rw [h2_contactSymplect_comp (φ t μ) (ψ t μ) (c t μ) (fun x => (c t μ (ψ t μ x))⁻¹) hz.1 (inv_ne_zero hc_ψz)]
    simp only [f1ContactSymplect]
    change f1ContactToPhase (h2ToP9Pt (φ t μ (ψ t μ (pi z)))) ((c t μ (ψ t μ (pi z)) * (c t μ (ψ t μ (pi z)))⁻¹)⁻¹ * z.2 0) = z
    rw [hψz.2, mul_inv_cancel₀ hc_ψz, inv_one, one_mul, h2_h2ToP9Pt_p9ToH2Pt]
    exact h2_contactToPhase_phaseToContact hz.1
  · intro μ hμ q hq
    simp only [Φ, f1ContactSymplect]
    change f1ContactToPhase (h2ToP9Pt (φ 0 μ (pi q))) ((c 0 μ (pi q))⁻¹ * q.2 0) = q
    rw [hφ0 μ hμ _ (hpi_ball hq), hc_0_one μ hμ _ (hpi_ball hq), inv_one, one_mul, h2_h2ToP9Pt_p9ToH2Pt]
    exact h2_contactToPhase_phaseToContact hq.1
  · intro μ hμ z hz
    simp only [Ψ, f1ContactSymplect]
    change f1ContactToPhase (h2ToP9Pt (ψ 0 μ (pi z))) (((c 0 μ (ψ 0 μ (pi z)))⁻¹)⁻¹ * z.2 0) = z
    rw [hψ0 μ hμ _ (hpi_ball hz), hc_0_one μ hμ _ (by have := (hψ_maps 0 hDt.2.1 μ hμ _ (hpi_ball hz)).1; rwa [hψ0 μ hμ _ (hpi_ball hz)] at this),
      inv_one, inv_one, one_mul, h2_h2ToP9Pt_p9ToH2Pt]
    exact h2_contactToPhase_phaseToContact hz.1
  · intro t ht μ hμ q hq
    exact h2_contactPath_ode hDt.1 hb_big.1
      (fun p hp => AnalyticAt.comp (f := fun z : ℂ × F1PhasePt => (z.1, μ, z.2))
        (hΦ_ana (p.1, μ, p.2) ⟨hp.1, hμ, hp.2⟩)
        (h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod analyticAt_const analyticAt_snd)))
      (fun τ hτ => h2_contactPath_liouville
        (fun x hx => AnalyticAt.comp (f := fun y : H2ContactPt => (τ, μ, y)) (hφ_ana (τ, μ, x) ⟨hτ, hμ, hx⟩)
          (h2_analyticAt_prod analyticAt_const (h2_analyticAt_prod analyticAt_const analyticAt_id)))
        (fun x hx => AnalyticAt.comp (f := fun y : H2ContactPt => (τ, μ, y)) (hc_ana (τ, μ, x) ⟨hτ, hμ, hx⟩)
          (h2_analyticAt_prod analyticAt_const (h2_analyticAt_prod analyticAt_const analyticAt_id)))
        (hc_ne τ hτ μ hμ) (hcont τ hτ μ hμ)) t ht q hq

private lemma h2_linear_extend_Qt (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U_src U_tgt U_rev U_inv : Set F1PhasePt}
    (hOsrc : IsOpen U_src) (hCsrc : f1IsConic U_src)
    (hOtgt : IsOpen U_tgt) (hCtgt : f1IsConic U_tgt)
    (hOrev : IsOpen U_rev) (hCrev : f1IsConic U_rev)
    (hOinv : IsOpen U_inv) (hCinv : f1IsConic U_inv)
    (hrev_sub : U_rev ⊆ U_src) (_hinv_sub : U_inv ⊆ U_tgt)
    {Φ : F1PhasePt → F1PhasePt} {Qt : ℤ → F1ZSym → F1ZSym}
    (hloc_src : ∀ m P P', f1ZIsAnalytic m U_src P → f1ZIsAnalytic m U_src P' →
      f1ZEqOn U_src P P' → f1ZEqOn U_tgt (Qt m P) (Qt m P'))
    (hloc_rev : ∀ m P P', f1ZIsAnalytic m U_rev P → f1ZIsAnalytic m U_rev P' →
      f1ZEqOn U_rev P P' → f1ZEqOn U_inv (Qt m P) (Qt m P'))
    (hfilt_src : ∀ m m' P, m ≤ m' → f1ZIsAnalytic m U_src P → f1ZEqOn U_tgt (Qt m' P) (Qt m P))
    (hfilt_rev : ∀ m m' P, m ≤ m' → f1ZIsAnalytic m U_rev P → f1ZEqOn U_inv (Qt m' P) (Qt m P))
    (hone : f1ZEqOn U_tgt (Qt 0 f1ZOne) f1ZOne)
    (hone_rev : f1ZEqOn U_inv (Qt 0 f1ZOne) f1ZOne)
    (hlin_src : ∀ m c P1 P2, f1ZIsAnalytic m U_src P1 → f1ZIsAnalytic m U_src P2 →
      f1ZEqOn U_tgt (Qt m (f1ZAdd P1 P2)) (f1ZAdd (Qt m P1) (Qt m P2)) ∧
      f1ZEqOn U_tgt (Qt m (f1ZSmul c P1)) (f1ZSmul c (Qt m P1)))
    (hlin_rev : ∀ m c P1 P2, f1ZIsAnalytic m U_rev P1 → f1ZIsAnalytic m U_rev P2 →
      f1ZEqOn U_inv (Qt m (f1ZAdd P1 P2)) (f1ZAdd (Qt m P1) (Qt m P2)) ∧
      f1ZEqOn U_inv (Qt m (f1ZSmul c P1)) (f1ZSmul c (Qt m P1)))
    (hana : ∀ m P, f1ZIsAnalytic m U_src P →
      f1ZIsAnalytic m U_tgt (Qt m P) ∧ ∀ q ∈ U_tgt, f1Principal m (Qt m P) q = f1Principal m P (Φ q))
    (hana_rev : ∀ m P, f1ZIsAnalytic m U_rev P →
      f1ZIsAnalytic m U_inv (Qt m P) ∧ ∀ q ∈ U_inv, f1Principal m (Qt m P) q = f1Principal m P (Φ q))
    (hprod : ∀ m n P Q, f1ZIsAnalytic m U_src P → f1ZIsAnalytic n U_src Q →
      f1ZEqOn U_tgt (Qt (m + n) (f1ZProd m n P Q)) (f1ZProd m n (Qt m P) (Qt n Q)))
    (hprod_rev : ∀ m n P Q, f1ZIsAnalytic m U_rev P → f1ZIsAnalytic n U_rev Q →
      f1ZEqOn U_inv (Qt (m + n) (f1ZProd m n P Q)) (f1ZProd m n (Qt m P) (Qt n Q)))
    (hadj : ∀ m P, f1ZIsAnalytic m U_src P →
      f1ZEqOn U_tgt (Qt m (f1ZAdjoint m P)) (f1ZAdjoint m (Qt m P)))
    (hadj_rev : ∀ m P, f1ZIsAnalytic m U_rev P →
      f1ZEqOn U_inv (Qt m (f1ZAdjoint m P)) (f1ZAdjoint m (Qt m P))) :
    ∃ k : F1ZSym → F1ZSym,
      f1IsLocalOpMap U_src U_tgt k (fun f q => f (Φ q)) ∧
      f1IsLocalOpMap U_rev U_inv k (fun f q => f (Φ q)) ∧
      (∀ m P, f1ZIsAnalytic m U_src P → f1ZEqOn U_tgt (k P) (Qt m P)) ∧
      (∀ m R, f1ZIsAnalytic m U_rev R → f1ZEqOn U_inv (k R) (Qt m R)) := by
  have hex_one : ∀ (D_in D_out : Set F1PhasePt), IsOpen D_in → f1IsConic D_in →
      (∀ m P P', f1ZIsAnalytic m D_in P → f1ZIsAnalytic m D_in P' →
        f1ZEqOn D_in P P' → f1ZEqOn D_out (Qt m P) (Qt m P')) →
      (∀ m m' P, m ≤ m' → f1ZIsAnalytic m D_in P → f1ZEqOn D_out (Qt m' P) (Qt m P)) →
      (∀ m c P1 P2, f1ZIsAnalytic m D_in P1 → f1ZIsAnalytic m D_in P2 →
        f1ZEqOn D_out (Qt m (f1ZAdd P1 P2)) (f1ZAdd (Qt m P1) (Qt m P2)) ∧
        f1ZEqOn D_out (Qt m (f1ZSmul c P1)) (f1ZSmul c (Qt m P1))) →
      ∃ k0 : F1ZSym → F1ZSym,
        (∀ P Q, f1ZEqOn D_in P Q → f1ZEqOn D_out (k0 P) (k0 Q)) ∧
        (∀ P Q, f1ZEqOn D_out (k0 (f1ZAdd P Q)) (f1ZAdd (k0 P) (k0 Q))) ∧
        (∀ c P, f1ZEqOn D_out (k0 (f1ZSmul c P)) (f1ZSmul c (k0 P))) ∧
        (∀ m P, f1ZIsAnalytic m D_in P → f1ZEqOn D_out (k0 P) (Qt m P)) := by
    intro D_in D_out hODin hCDin hloc hfilt hlin
    let V_in := ℤ × D_in → ℂ
    let V_out := ℤ × D_out → ℂ
    let res : F1ZSym → V_in := fun P x => P x.1 x.2.1.1 x.2.1.2
    have hzero_ana : f1ZIsAnalytic 0 D_in f1ZZero :=
      ⟨fun _ _ _ _ => rfl, hODin, hCDin,
        fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩,
        fun _ _ _ => ⟨0, 1, le_refl _, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩
    let S : Submodule ℂ V_in :=
      { carrier := {v : V_in | ∃ m : ℤ, ∃ P : F1ZSym, f1ZIsAnalytic m D_in P ∧ res P = v}
        zero_mem' := ⟨0, f1ZZero, hzero_ana, rfl⟩
        add_mem' := by
          rintro v1 v2 ⟨m1, P1, hP1, rfl⟩ ⟨m2, P2, hP2, rfl⟩
          exact ⟨max m1 m2, f1ZAdd P1 P2,
            h2_f1ZIsAnalytic_add (h2_f1ZIsAnalytic_shift_up (le_max_left m1 m2) hP1)
              (h2_f1ZIsAnalytic_shift_up (le_max_right m1 m2) hP2), rfl⟩
        smul_mem' := by
          rintro c v ⟨m, P, hP, rfl⟩; exact ⟨m, f1ZSmul c P, h2_f1ZIsAnalytic_smul c hP, rfl⟩ }
    have hwd : ∀ (v : S) (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m D_in P → res P = v.1 →
        ∀ x : ℤ × D_out,
          Qt (Classical.choose v.2) (Classical.choose (Classical.choose_spec v.2)) x.1 x.2.1.1 x.2.1.2 =
          Qt m P x.1 x.2.1.1 x.2.1.2 := fun v m P hP hres x => by
      set m0 := Classical.choose v.2
      set P0 := Classical.choose (Classical.choose_spec v.2)
      have hspec := Classical.choose_spec (Classical.choose_spec v.2)
      have hEq : f1ZEqOn D_in P0 P := fun d q hq => congrFun (hspec.2.trans hres.symm) (d, ⟨q, hq⟩)
      set M := max m0 m
      exact (hfilt m0 M P0 (le_max_left m0 m) hspec.1 x.1 x.2.1 x.2.2).symm.trans
        ((hloc M P0 P (h2_f1ZIsAnalytic_shift_up (le_max_left m0 m) hspec.1)
          (h2_f1ZIsAnalytic_shift_up (le_max_right m0 m) hP) hEq x.1 x.2.1 x.2.2).trans
          (hfilt m M P (le_max_right m0 m) hP x.1 x.2.1 x.2.2))
    classical
    let T0 : S →ₗ[ℂ] V_out :=
      { toFun := fun v x =>
          Qt (Classical.choose v.2) (Classical.choose (Classical.choose_spec v.2)) x.1 x.2.1.1 x.2.1.2
        map_add' := fun v1 v2 => by
          obtain ⟨m1, P1, hP1, hr1⟩ := v1.2; obtain ⟨m2, P2, hP2, hr2⟩ := v2.2
          set M := max m1 m2
          have hP1M := h2_f1ZIsAnalytic_shift_up (le_max_left m1 m2) hP1
          have hP2M := h2_f1ZIsAnalytic_shift_up (le_max_right m1 m2) hP2
          funext x
          have hadd_res : res (f1ZAdd P1 P2) = (v1 + v2).1 := by
            funext y; change P1 y.1 y.2.1.1 y.2.1.2 + P2 y.1 y.2.1.1 y.2.1.2 = v1.1 y + v2.1 y
            rw [← congrFun hr1 y, ← congrFun hr2 y]
          rw [hwd (v1 + v2) M (f1ZAdd P1 P2) (h2_f1ZIsAnalytic_add hP1M hP2M) hadd_res x,
            (hlin M 1 P1 P2 hP1M hP2M).1 x.1 x.2.1 x.2.2]
          change Qt M P1 x.1 x.2.1.1 x.2.1.2 + Qt M P2 x.1 x.2.1.1 x.2.1.2 =
            Qt (Classical.choose v1.2) (Classical.choose (Classical.choose_spec v1.2)) x.1 x.2.1.1 x.2.1.2 +
            Qt (Classical.choose v2.2) (Classical.choose (Classical.choose_spec v2.2)) x.1 x.2.1.1 x.2.1.2
          rw [hwd v1 M P1 hP1M hr1 x, hwd v2 M P2 hP2M hr2 x]
        map_smul' := fun c v => by
          obtain ⟨m, P, hP, hr⟩ := v.2; funext x
          have hsmul_res : res (f1ZSmul c P) = (c • v).1 := by
            funext y; change c * P y.1 y.2.1.1 y.2.1.2 = c * v.1 y
            rw [← congrFun hr y]
          rw [hwd (c • v) m (f1ZSmul c P) (h2_f1ZIsAnalytic_smul c hP) hsmul_res x,
            (hlin m c P P hP hP).2 x.1 x.2.1 x.2.2]
          change c * Qt m P x.1 x.2.1.1 x.2.1.2 =
            c * Qt (Classical.choose v.2) (Classical.choose (Classical.choose_spec v.2)) x.1 x.2.1.1 x.2.1.2
          rw [hwd v m P hP hr x] }
    obtain ⟨Rcomp, hRcomp⟩ := Submodule.exists_isCompl S
    let T : V_in →ₗ[ℂ] V_out := T0.comp (Submodule.projectionOnto S Rcomp hRcomp)
    let k0 : F1ZSym → F1ZSym := fun P d y p =>
      if h : (y, p) ∈ D_out then T (res P) (d, ⟨(y, p), h⟩) else 0
    refine ⟨k0,
      fun P Q hPQ d q hq => by
        have hres : res P = res Q := by funext x; exact hPQ x.1 x.2.1 x.2.2
        simp only [k0, hq, ↓reduceDIte, hres],
      fun P Q d q hq => by
        have hres : res (f1ZAdd P Q) = res P + res Q := rfl
        simp only [k0, hq, ↓reduceDIte, hres, map_add, f1ZAdd]; rfl,
      fun c P d q hq => by
        have hres : res (f1ZSmul c P) = c • res P := rfl
        simp only [k0, hq, ↓reduceDIte, hres, map_smul, f1ZSmul]; rfl,
      fun m P hP d q hq => by
        have hmem : res P ∈ S := ⟨m, P, hP, rfl⟩
        simp only [k0, hq, ↓reduceDIte, T, LinearMap.comp_apply,
          Submodule.projectionOnto_apply_left hRcomp ⟨res P, hmem⟩]
        exact hwd ⟨res P, hmem⟩ m P hP rfl (d, ⟨q, hq⟩)⟩
  obtain ⟨k_src, hk_src_cong, hk_src_add, hk_src_smul, hk_src_eq⟩ :=
    hex_one U_src U_tgt hOsrc hCsrc hloc_src hfilt_src hlin_src
  obtain ⟨k_rev, hk_rev_cong, hk_rev_add, hk_rev_smul, hk_rev_eq⟩ :=
    hex_one U_rev U_inv hOrev hCrev hloc_rev hfilt_rev hlin_rev
  classical
  let k : F1ZSym → F1ZSym := fun P d y p => if (y, p) ∈ U_inv then k_rev P d y p else k_src P d y p
  have hk_eq_src : ∀ m P, f1ZIsAnalytic m U_src P → f1ZEqOn U_tgt (k P) (Qt m P) := fun m P hP d q hq => by
    simp only [k]; split_ifs with hqi
    · exact hk_rev_eq m P ⟨fun d' hd' w hw => hP.1 d' hd' w (hrev_sub hw), hOrev, hCrev,
        fun r => ⟨fun w hw => (hP.2.2.2.1 r).1 w (hrev_sub hw), fun w hw c hc => (hP.2.2.2.1 r).2 w (hrev_sub hw) c hc⟩,
        fun K hK hKsub => hP.2.2.2.2 K hK (hKsub.trans hrev_sub)⟩ d q hqi
    · exact hk_src_eq m P hP d q hq
  have hk_eq_rev : ∀ m R, f1ZIsAnalytic m U_rev R → f1ZEqOn U_inv (k R) (Qt m R) := fun m R hR d q hq => by
    simp only [k, hq, ↓reduceIte]; exact hk_rev_eq m R hR d q hq
  refine ⟨k, ⟨fun P Q hPQ d q hq => by
      simp only [k]; split_ifs with hqi
      · exact hk_rev_cong P Q (fun d' w hw => hPQ d' w (hrev_sub hw)) d q hqi
      · exact hk_src_cong P Q hPQ d q hq,
    fun d q hq => by rw [hk_eq_src 0 f1ZOne (h2_f1ZIsAnalytic_one hOsrc hCsrc) d q hq, hone d q hq],
    fun P Q d q hq => by simp only [k, f1ZAdd]; split_ifs with hqi; exacts [hk_rev_add P Q d q hqi, hk_src_add P Q d q hq],
    fun c P d q hq => by simp only [k, f1ZSmul]; split_ifs with hqi; exacts [hk_rev_smul c P d q hqi, hk_src_smul c P d q hq],
    fun m P hP => by
      have hQt := hana m P hP; have heq := hk_eq_src m P hP
      exact ⟨h2_f1ZIsAnalytic_congr hQt.1 (fun d q hq => (heq d q hq).symm),
        fun q hq => by simp only [f1Principal]; rw [heq m q hq]; exact hQt.2 q hq⟩,
    fun m n P Q hP hQ d q hq => by
      rw [hk_eq_src (m + n) _ (h2_f1ZProd_analytic hF1 hP hQ) d q hq, hprod m n P Q hP hQ d q hq,
        h2_f1ZProd_congr_left hOtgt (fun d' w hw => (hk_eq_src m P hP d' w hw).symm) d q hq,
        h2_f1ZProd_congr_right hOtgt (fun d' w hw => (hk_eq_src n Q hQ d' w hw).symm) d q hq],
    fun m P hP d q hq => by
      rw [hk_eq_src m _ (h2_f1ZAdjoint_analytic hF1 hP) d q hq, hadj m P hP d q hq,
        h2_f1ZAdjoint_congr hOtgt hCtgt (fun d' w hw => (hk_eq_src m P hP d' w hw).symm) d q hq]⟩,
    ⟨fun P Q hPQ d q hq => by simp only [k, hq, ↓reduceIte]; exact hk_rev_cong P Q hPQ d q hq,
    fun d q hq => by rw [hk_eq_rev 0 f1ZOne (h2_f1ZIsAnalytic_one hOrev hCrev) d q hq, hone_rev d q hq],
    fun P Q d q hq => by simp only [k, f1ZAdd, hq, ↓reduceIte]; exact hk_rev_add P Q d q hq,
    fun c P d q hq => by simp only [k, f1ZSmul, hq, ↓reduceIte]; exact hk_rev_smul c P d q hq,
    fun m P hP => by
      have hQt := hana_rev m P hP; have heq := hk_eq_rev m P hP
      exact ⟨h2_f1ZIsAnalytic_congr hQt.1 (fun d q hq => (heq d q hq).symm),
        fun q hq => by simp only [f1Principal]; rw [heq m q hq]; exact hQt.2 q hq⟩,
    fun m n P Q hP hQ d q hq => by
      rw [hk_eq_rev (m + n) _ (h2_f1ZProd_analytic hF1 hP hQ) d q hq, hprod_rev m n P Q hP hQ d q hq,
        h2_f1ZProd_congr_left hOinv (fun d' w hw => (hk_eq_rev m P hP d' w hw).symm) d q hq,
        h2_f1ZProd_congr_right hOinv (fun d' w hw => (hk_eq_rev n Q hQ d' w hw).symm) d q hq],
    fun m P hP d q hq => by
      rw [hk_eq_rev m _ (h2_f1ZAdjoint_analytic hF1 hP) d q hq, hadj_rev m P hP d q hq,
        h2_f1ZAdjoint_congr hOinv hCinv (fun d' w hw => (hk_eq_rev m P hP d' w hw).symm) d q hq]⟩,
    hk_eq_src, hk_eq_rev⟩

private lemma h2_tube_shrink {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
      ((Metric.isOpen_ball (x := (0 : H2ContactPt)) (ε := r_out)).mem_nhds (by rw [hφ0 t (hKsub ht) μ0 hμ0]; simp [hr_out]))
    have hpre2 := (hψ_cont.continuousAt (hOprod.mem_nhds hmem)).preimage_mem_nhds
      ((Metric.isOpen_ball (x := (0 : H2ContactPt)) (ε := r_out)).mem_nhds (by rw [hψ0 t (hKsub ht) μ0 hμ0]; simp [hr_out]))
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hOprod.mem_nhds hmem) (Filter.inter_mem hpre1 hpre2))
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
  have ha0_ex : ∃ a, a ∈ sfin := hsne
  rcases ha0_ex with ⟨a0, ha0⟩
  refine ⟨Ω ∩ ⋂ a ∈ sfin, Vt a.1 a.2, sfin.inf' hsne (fun a => rt a.1 a.2),
    hOΩ.inter (isOpen_biInter_finset fun a _ => hOVt a.1 a.2),
    ⟨hμ0, Set.mem_iInter₂.mpr fun a _ => hμVt a.1 a.2⟩, Set.inter_subset_left,
    (Finset.lt_inf'_iff hsne).mpr fun a _ => hrt_pos a.1 a.2,
    (Finset.inf'_le (fun a => rt a.1 a.2) ha0).trans (hrt_dom a0.1 a0.2),
    (Finset.inf'_le (fun a => rt a.1 a.2) ha0).trans (hrt_out a0.1 a0.2),
    fun t ht μ hμ x hx => ?_⟩
  have hm := hsfin ht; simp only [Set.mem_iUnion] at hm; obtain ⟨a, ha, htWa⟩ := hm
  exact hmaps a.1 a.2 t htWa μ (Set.mem_iInter₂.mp hμ.2 a ha) x
    (Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans_le (Finset.inf'_le (fun b => rt b.1 b.2) ha)))

private lemma h2_tubeFlow_mono_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω Ω_sub : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hfl : h2IsClassicalTubeFlow D_t Ω U_src U_tgt U_big H Φ Ψ)
    (hOsub : IsOpen Ω_sub) (hsub : Ω_sub ⊆ Ω) :
    h2IsClassicalTubeFlow D_t Ω_sub U_src U_tgt U_big H Φ Ψ := by
  rcases hfl with ⟨h1, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  exact ⟨h1, hOsub, h3, h4, h5, h6, h7, h8, h9,
    h10.mono fun _ hp => ⟨hp.1, hsub hp.2.1, hp.2.2⟩, fun t ht μ hμ => h11 t ht μ (hsub hμ),
    h12.mono fun _ hp => ⟨hp.1, hsub hp.2.1, hp.2.2⟩, h13.mono fun _ hp => ⟨hp.1, hsub hp.2.1, hp.2.2⟩,
    fun t ht μ hμ => h14 t ht μ (hsub hμ), fun t ht μ hμ => h15 t ht μ (hsub hμ),
    fun μ hμ => h16 μ (hsub hμ), fun μ hμ => h17 μ (hsub hμ),
    fun t ht μ hμ => h18 t ht μ (hsub hμ), fun t ht μ hμ => h19 t ht μ (hsub hμ),
    fun t ht μ hμ => h20 t ht μ (hsub hμ)⟩

private lemma h2_tubeFlow_maps {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hfl : h2IsClassicalTubeFlow D_t Ω U_src U_tgt U_big H Φ Ψ) :
    ∀ t ∈ D_t, ∀ μ ∈ Ω, ∀ q ∈ U_tgt, Φ t μ q ∈ U_src ∧ Ψ t μ (Φ t μ q) = q := by
  rcases hfl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h14, _⟩; exact h14

private lemma h2_tubeFlow_at0 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hfl : h2IsClassicalTubeFlow D_t Ω U_src U_tgt U_big H Φ Ψ) :
    ∀ μ ∈ Ω, ∀ q ∈ U_big, Φ 0 μ q = q := by
  rcases hfl with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h16, _⟩; exact h16

private lemma h2_family_mono_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {D_t : Set ℂ} {Ω Ω_sub : Set E} {U : Set F1PhasePt} {B : ℂ → E → F1ZSym}
    (hB : h2FamilyIsAnalytic m (D_t ×ˢ Ω) U (fun x => B x.1 x.2))
    (hODt : IsOpen D_t) (hOsub : IsOpen Ω_sub) (hsub : Ω_sub ⊆ Ω) :
    h2FamilyIsAnalytic m (D_t ×ˢ Ω_sub) U (fun x => B x.1 x.2) :=
  ⟨⟨hODt.prod hOsub, hB.1.2.1, hB.1.2.2.1, fun x hx => hB.1.2.2.2.1 x ⟨hx.1, hsub hx.2⟩,
    fun r => ⟨(hB.1.2.2.2.2 r).1.mono fun _ hp => ⟨⟨hp.1.1, hsub hp.1.2⟩, hp.2⟩,
      fun x hx => (hB.1.2.2.2.2 r).2 x ⟨hx.1, hsub hx.2⟩⟩⟩,
   fun S K hS hSsub hK hKsub =>
    hB.2 S K hS (fun _ hx => ⟨(hSsub hx).1, hsub (hSsub hx).2⟩) hK hKsub⟩

private lemma h2_family_eval_at1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {D_t : Set ℂ} {Ω : Set E} {U : Set F1PhasePt} {F : ℂ × E → F1ZSym}
    (hOΩ : IsOpen Ω) (h1Dt : (1 : ℂ) ∈ D_t) (hF : h2FamilyIsAnalytic m (D_t ×ˢ Ω) U F) :
    h2FamilyIsAnalytic m Ω U (fun μ => F (1, μ)) := by
  refine ⟨⟨hOΩ, hF.1.2.1, hF.1.2.2.1, fun μ hμ => hF.1.2.2.2.1 (1, μ) ⟨h1Dt, hμ⟩,
    fun r => ⟨fun p hp => AnalyticAt.comp (f := fun z : E × F1PhasePt => ((1, z.1), z.2))
        ((hF.1.2.2.2.2 r).1 ((1, p.1), p.2) ⟨⟨h1Dt, hp.1⟩, hp.2⟩)
        (h2_analyticAt_prod (h2_analyticAt_prod analyticAt_const analyticAt_fst) analyticAt_snd),
      fun μ hμ => (hF.1.2.2.2.2 r).2 (1, μ) ⟨h1Dt, hμ⟩⟩⟩, fun S K hS hSsub hK hKsub => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hF.2 ({(1 : ℂ)} ×ˢ S) K (isCompact_singleton.prod hS)
    (Set.prod_mono (Set.singleton_subset_iff.mpr h1Dt) hSsub) hK hKsub
  exact ⟨M, A, hM, hA, fun μ hμ => hG (1, μ) ⟨rfl, hμ⟩⟩

private lemma h2_family_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : F1ZSym} (hOΩ : IsOpen Ω) (hP : f1ZIsAnalytic m U P) :
    h2FamilyIsAnalytic m Ω U (fun _ => P) :=
  ⟨⟨hOΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun p hp => ((hP.2.2.2.1 r).1 p.2 hp.2).comp analyticAt_snd, fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
   fun _ K _ _ hK hKU => by
    obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
    exact ⟨M, A, hM, hA, fun _ _ => ⟨hM, hA, hG⟩⟩⟩

private lemma h2_revFlow_isClassicalTubeFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω' : Set E} {r0 r1 r2 r3 r4 r5 r6 : ℝ}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (h1Dt : (1 : ℂ) ∈ D_t) (hDt_sym : ∀ s ∈ D_t, 1 - s ∈ D_t)
    (hr62 : r6 ≤ r2) (hr42 : r4 ≤ r2) (hr51 : r5 ≤ r1) (hr31 : r3 ≤ r1)
    (hfl_main : h2IsClassicalTubeFlow D_t Ω' (h2ConicTube 0 r3) (h2ConicTube 0 r4) (h2ConicTube 0 r2) H Φ Ψ)
    (hfl_outer : h2IsClassicalTubeFlow D_t Ω' (h2ConicTube 0 r1) (h2ConicTube 0 r2) (h2ConicTube 0 r0) H Φ Ψ)
    (hΦ_to_r1 : ∀ s ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r2, Φ s μ q ∈ h2ConicTube 0 r1)
    (hΦ_to_r3 : ∀ s ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r4, Φ s μ q ∈ h2ConicTube 0 r3)
    (hΦ_to_r5 : ∀ s ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r6, Φ s μ q ∈ h2ConicTube 0 r5)
    (hΨ_to_r4 : ∀ s ∈ D_t, ∀ μ ∈ Ω', ∀ z ∈ h2ConicTube 0 r5, Ψ s μ z ∈ h2ConicTube 0 r4)
    (hΨ_to_r2 : ∀ s ∈ D_t, ∀ μ ∈ Ω', ∀ z ∈ h2ConicTube 0 r3, Ψ s μ z ∈ h2ConicTube 0 r2) :
    h2IsClassicalTubeFlow D_t Ω' (h2ConicTube 0 r4) (h2ConicTube 0 r6) (h2ConicTube 0 r2)
      (fun s μ q => -(H (1 - s) μ q))
      (fun s μ q => h2RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s q)
      (fun s μ z => h2RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s z) := by
  rcases hfl_main with ⟨hDt_star, hO', _, _, _, _, _, _, _, hH_ana, hH_hom, hΦ_ana, hΨ_ana, _, _, _, _, hΦ_scale, hΨ_scale, hODE_fwd⟩
  rcases hfl_outer with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hΨ_ana_o, hΦinv_o, hΨinv_o, _, _, _, hΨ_scale_o, _⟩
  have hb4 := h2_conicTube_basics 0 r4; have hb6 := h2_conicTube_basics 0 r6; have hb2 := h2_conicTube_basics 0 r2
  have hsub62 : h2ConicTube 0 r6 ⊆ h2ConicTube 0 r2 := fun q hq => ⟨hq.1, hq.2.trans_le hr62⟩
  have hflip_ana : ∀ p : ℂ × E × F1PhasePt, AnalyticAt ℂ (fun x : ℂ × E × F1PhasePt => (1 - x.1, x.2.1, x.2.2)) p := fun _ =>
    h2_analyticAt_prod (analyticAt_const.sub analyticAt_fst)
      (h2_analyticAt_prod (h2_ana_snd_fst _) (h2_ana_snd_snd _))
  refine ⟨hDt_star, hO', hb4.1, hb4.2.1, hb6.1, hb6.2.1, hb2.1, hb2.2.1, hsub62,
    fun p hp => (AnalyticAt.comp (f := fun x : ℂ × E × F1PhasePt => (1 - x.1, x.2.1, x.2.2))
      (hH_ana (1 - p.1, p.2.1, p.2.2) ⟨hDt_sym p.1 hp.1, hp.2.1, hp.2.2⟩) (hflip_ana p)).neg,
    fun s hs μ hμ q hq c hc => by dsimp only; rw [hH_hom (1 - s) (hDt_sym s hs) μ hμ q hq c hc]; ring,
    fun p hp => AnalyticAt.comp (f := fun x : ℂ × E × F1PhasePt => ((1 : ℂ), x.2.1, Φ (1 - x.1) x.2.1 x.2.2))
      (hΨ_ana_o (1, p.2.1, Φ (1 - p.1) p.2.1 p.2.2) ⟨h1Dt, hp.2.1, hΦ_to_r1 (1 - p.1) (hDt_sym p.1 hp.1) p.2.1 hp.2.1 p.2.2 hp.2.2⟩)
      (h2_analyticAt_prod analyticAt_const (h2_analyticAt_prod (h2_ana_snd_fst _)
        (AnalyticAt.comp (f := fun x : ℂ × E × F1PhasePt => (1 - x.1, x.2.1, x.2.2))
          (hΦ_ana (1 - p.1, p.2.1, p.2.2) ⟨hDt_sym p.1 hp.1, hp.2.1, hp.2.2⟩) (hflip_ana p)))),
    fun p hp => AnalyticAt.comp (f := fun x : ℂ × E × F1PhasePt => (1 - x.1, x.2.1, Φ 1 x.2.1 x.2.2))
      (hΨ_ana (1 - p.1, p.2.1, Φ 1 p.2.1 p.2.2) ⟨hDt_sym p.1 hp.1, hp.2.1, hΦ_to_r3 1 h1Dt p.2.1 hp.2.1 p.2.2 hp.2.2⟩)
      (h2_analyticAt_prod (analyticAt_const.sub analyticAt_fst) (h2_analyticAt_prod (h2_ana_snd_fst _)
        (AnalyticAt.comp (f := fun x : ℂ × E × F1PhasePt => ((1 : ℂ), x.2.1, x.2.2))
          (hΦ_ana (1, p.2.1, p.2.2) ⟨h1Dt, hp.2.1, ⟨hp.2.2.1, hp.2.2.2.trans_le hr42⟩⟩)
          (h2_analyticAt_prod analyticAt_const (h2_analyticAt_prod (h2_ana_snd_fst _) (h2_ana_snd_snd _)))))),
    fun s hs μ hμ q hq => by
      have hq5 := hΦ_to_r5 (1 - s) (hDt_sym s hs) μ hμ q hq
      refine ⟨hΨ_to_r4 1 h1Dt μ hμ _ hq5, ?_⟩
      simp only [h2RevPsi, h2RevPhi]
      rw [(hΨinv_o 1 h1Dt μ hμ _ ⟨hq5.1, hq5.2.trans_le hr51⟩).2, (hΦinv_o (1 - s) (hDt_sym s hs) μ hμ q (hsub62 hq)).2],
    fun s hs μ hμ z hz => by
      have hz3 := hΦ_to_r3 1 h1Dt μ hμ z hz
      refine ⟨hΨ_to_r2 (1 - s) (hDt_sym s hs) μ hμ _ hz3, ?_⟩
      simp only [h2RevPhi, h2RevPsi]
      rw [(hΨinv_o (1 - s) (hDt_sym s hs) μ hμ _ ⟨hz3.1, hz3.2.trans_le hr31⟩).2, (hΦinv_o 1 h1Dt μ hμ z ⟨hz.1, hz.2.trans_le hr42⟩).2],
    fun μ hμ q hq => by simp only [h2RevPhi, sub_zero]; exact (hΦinv_o 1 h1Dt μ hμ q hq).2,
    fun μ hμ z hz => by simp only [h2RevPsi, sub_zero]; exact (hΦinv_o 1 h1Dt μ hμ z ⟨hz.1, hz.2.trans_le hr42⟩).2,
    fun s hs μ hμ q hq lam hlam => by
      simp only [h2RevPhi]
      rw [hΦ_scale (1 - s) (hDt_sym s hs) μ hμ q hq lam hlam,
        hΨ_scale_o 1 h1Dt μ hμ _ (hΦ_to_r1 (1 - s) (hDt_sym s hs) μ hμ q hq) lam hlam],
    fun s hs μ hμ z hz lam hlam => by
      simp only [h2RevPsi]
      rw [hΦ_scale 1 h1Dt μ hμ z ⟨hz.1, hz.2.trans_le hr42⟩ lam hlam,
        hΨ_scale (1 - s) (hDt_sym s hs) μ hμ _ (hΦ_to_r3 1 h1Dt μ hμ z hz) lam hlam],
    fun s hs μ hμ q hq i => ?_⟩
  have hs' := hDt_sym s hs
  let XH : F1PhasePt := (fun j => f1DP j (H (1 - s) μ) q, fun j => -f1DY j (H (1 - s) μ) q)
  have hΦ_at : HasFDerivAt (Φ (1 - s) μ) (fderiv ℂ (Φ (1 - s) μ) q) q :=
    (AnalyticAt.comp (f := fun w : F1PhasePt => (1 - s, μ, w)) (hΦ_ana (1 - s, μ, q) ⟨hs', hμ, hq⟩)
      (h2_analyticAt_prod analyticAt_const (h2_analyticAt_prod analyticAt_const analyticAt_id))).differentiableAt.hasFDerivAt
  have hΨ1_at : HasFDerivAt (Ψ 1 μ) (fderiv ℂ (Ψ 1 μ) (Φ (1 - s) μ q)) (Φ (1 - s) μ q) :=
    (AnalyticAt.comp (f := fun w : F1PhasePt => ((1 : ℂ), μ, w))
      (hΨ_ana_o (1, μ, Φ (1 - s) μ q) ⟨h1Dt, hμ, hΦ_to_r1 (1 - s) hs' μ hμ q hq⟩)
      (h2_analyticAt_prod analyticAt_const (h2_analyticAt_prod analyticAt_const analyticAt_id))).differentiableAt.hasFDerivAt
  have hcomp_c1 : ∀ j : Fin 3, HasDerivAt (fun τ => (Φ τ μ q).1 j) ((fderiv ℂ (Φ (1 - s) μ) q XH).1 j) (1 - s) := fun j => by
    refine (hODE_fwd (1 - s) hs' μ hμ q hq j).1.congr_deriv ?_
    have hpr := (((ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q hΦ_at).fderiv
    rw [show (fderiv ℂ (Φ (1 - s) μ) q XH).1 j = fderiv ℂ (fun w => (Φ (1 - s) μ w).1 j) q XH from (congrArg (fun L => L XH) hpr).symm,
      h2_fderiv_F1PhasePt_expand]; simp only [f1Poisson, XH]; exact Finset.sum_congr rfl fun k _ => by ring
  have hcomp_c2 : ∀ j : Fin 3, HasDerivAt (fun τ => (Φ τ μ q).2 j) ((fderiv ℂ (Φ (1 - s) μ) q XH).2 j) (1 - s) := fun j => by
    refine (hODE_fwd (1 - s) hs' μ hμ q hq j).2.congr_deriv ?_
    have hpr := (((ContinuousLinearMap.proj (R := ℂ) j).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.comp q hΦ_at).fderiv
    rw [show (fderiv ℂ (Φ (1 - s) μ) q XH).2 j = fderiv ℂ (fun w => (Φ (1 - s) μ w).2 j) q XH from (congrArg (fun L => L XH) hpr).symm,
      h2_fderiv_F1PhasePt_expand]; simp only [f1Poisson, XH]; exact Finset.sum_congr rfl fun k _ => by ring
  have hΦ_dt : HasDerivAt (fun τ => Φ (1 - τ) μ q) (-(fderiv ℂ (Φ (1 - s) μ) q XH)) s := by
    have hcomp_v : HasDerivAt (fun τ => Φ τ μ q) (fderiv ℂ (Φ (1 - s) μ) q XH) (1 - s) :=
      h2_hasDerivAt_prod (h2_hasDerivAt_fin3 (hcomp_c1 0) (hcomp_c1 1) (hcomp_c1 2))
        (h2_hasDerivAt_fin3 (hcomp_c2 0) (hcomp_c2 1) (hcomp_c2 2))
    have hsub1 : HasDerivAt (fun τ : ℂ => 1 - τ) (-1 : ℂ) s :=
      (((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    have hcomp_s : HasDerivAt ((fun τ => Φ τ μ q) ∘ fun τ => 1 - τ) ((-1 : ℂ) • fderiv ℂ (Φ (1 - s) μ) q XH) s :=
      hcomp_v.scomp s hsub1
    exact hcomp_s.congr_deriv (by simp)
  have hcomp_rev := hΨ1_at.comp_hasDerivAt s hΦ_dt
  have hH_neg_DY : ∀ j : Fin 3, f1DY j (fun w => -(H (1 - s) μ w)) q = -f1DY j (H (1 - s) μ) q := fun j => by
    simp [f1DY]
  have hH_neg_DP : ∀ j : Fin 3, f1DP j (fun w => -(H (1 - s) μ w)) q = -f1DP j (H (1 - s) μ) q := fun j => by
    simp [f1DP]
  refine ⟨(((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp_hasDerivAt s hcomp_rev).congr_deriv ?_,
    (((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.comp_hasDerivAt s hcomp_rev).congr_deriv ?_⟩
  · have h1 : HasFDerivAt (fun w => (h2RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s w).1 i)
        (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).comp
          ((fderiv ℂ (Ψ 1 μ) (Φ (1 - s) μ q)).comp (fderiv ℂ (Φ (1 - s) μ) q))) q :=
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q (hΨ1_at.comp q hΦ_at)
    have h2 : fderiv ℂ (fun w => (h2RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s w).1 i) q (-XH) =
        (fderiv ℂ (Ψ 1 μ) (Φ (1 - s) μ q) (-(fderiv ℂ (Φ (1 - s) μ) q XH))).1 i := by rw [h1.fderiv]; simp [map_neg]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst']
    rw [← h2, h2_fderiv_F1PhasePt_expand]; simp only [f1Poisson, XH, hH_neg_DY, hH_neg_DP, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have h1 : HasFDerivAt (fun w => (h2RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s w).2 i)
        (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
          ((fderiv ℂ (Ψ 1 μ) (Φ (1 - s) μ q)).comp (fderiv ℂ (Φ (1 - s) μ) q))) q :=
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.comp q (hΨ1_at.comp q hΦ_at)
    have h2 : fderiv ℂ (fun w => (h2RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s w).2 i) q (-XH) =
        (fderiv ℂ (Ψ 1 μ) (Φ (1 - s) μ q) (-(fderiv ℂ (Φ (1 - s) μ) q XH))).2 i := by rw [h1.fderiv]; simp [map_neg]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd']
    rw [← h2, h2_fderiv_F1PhasePt_expand]; simp only [f1Poisson, XH, hH_neg_DY, hH_neg_DP, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]
    exact Finset.sum_congr rfl fun j _ => by ring

private lemma h2_revB_data {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω' : Set E} {U : Set F1PhasePt} {H : ℂ → E → F1PhasePt → ℂ} {B : ℂ → E → F1ZSym}
    (hODt : IsOpen D_t) (hO' : IsOpen Ω') (hDt_sym : ∀ s ∈ D_t, 1 - s ∈ D_t)
    (hB_fam : h2FamilyIsAnalytic 1 (D_t ×ˢ Ω') U (fun x => B x.1 x.2))
    (hB_prin : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ U, f1Principal 1 (B t μ) q = H t μ q)
    (hB_skew : ∀ t ∈ D_t, ∀ μ ∈ Ω', f1ZEqOn U (f1ZAdjoint 1 (B t μ)) (f1ZSmul (-1) (B t μ))) :
    let B_rev : ℂ → E → F1ZSym := fun s μ => f1ZSmul (-1) (B (1 - s) μ)
    h2FamilyIsAnalytic 1 (D_t ×ˢ Ω') U (fun x => B_rev x.1 x.2) ∧
    (∀ s ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ U, f1Principal 1 (B_rev s μ) q = -(H (1 - s) μ q)) ∧
    (∀ s ∈ D_t, ∀ μ ∈ Ω', f1ZEqOn U (f1ZAdjoint 1 (B_rev s μ)) (f1ZSmul (-1) (B_rev s μ))) := by
  intro B_rev
  refine ⟨⟨⟨hODt.prod hO', hB_fam.1.2.1, hB_fam.1.2.2.1,
      fun x hx d hd q hq => by simp only [B_rev, f1ZSmul, hB_fam.1.2.2.2.1 (1 - x.1, x.2) ⟨hDt_sym x.1 hx.1, hx.2⟩ d hd q hq, mul_zero],
      fun r => ⟨fun p hp => analyticAt_const.mul (AnalyticAt.comp (f := fun z : (ℂ × E) × F1PhasePt => ((1 - z.1.1, z.1.2), z.2))
          ((hB_fam.1.2.2.2.2 r).1 ((1 - p.1.1, p.1.2), p.2) ⟨⟨hDt_sym p.1.1 hp.1.1, hp.1.2⟩, hp.2⟩)
          (h2_analyticAt_prod (h2_analyticAt_prod (analyticAt_const.sub (analyticAt_fst.comp analyticAt_fst))
            (analyticAt_snd.comp analyticAt_fst)) analyticAt_snd)),
        fun x hx q hq c hc => by
          have hh := (hB_fam.1.2.2.2.2 r).2 (1 - x.1, x.2) ⟨hDt_sym x.1 hx.1, hx.2⟩ q hq c hc
          simp only [f1ZPiece] at hh
          simp only [f1ZPiece, B_rev, f1ZSmul]
          rw [hh]; ring⟩⟩,
      fun S K hS hSsub hK hKsub => by
        obtain ⟨M, A, hM, hA, hG⟩ := hB_fam.2 ((fun x : ℂ × E => (1 - x.1, x.2)) '' S) K
          (hS.image ((continuous_const.sub continuous_fst).prodMk continuous_snd))
          (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hDt_sym x.1 (hSsub hx).1, (hSsub hx).2⟩) hK hKsub
        exact ⟨M, A, hM, hA, fun x hx => ⟨hM, hA, fun r q hq => by
          simpa [B_rev, f1ToDrop, f1ZSmul] using (hG (1 - x.1, x.2) ⟨x, hx, rfl⟩).2.2 r q hq⟩⟩⟩,
    fun s hs μ hμ q hq => by
      have hp := hB_prin (1 - s) (hDt_sym s hs) μ hμ q hq
      simp only [f1Principal] at hp
      simp only [f1Principal, B_rev, f1ZSmul, hp]; ring,
    fun s hs μ hμ d q hq => by
      dsimp only [B_rev]
      have hBs : f1ZIsAnalytic 1 U (B (1 - s) μ) := h2_family_pointwise (μ := (1 - s, μ)) hB_fam ⟨hDt_sym s hs, hμ⟩
      rw [h2_f1ZAdjoint_smul (-1) hBs d q hq]
      simp only [f1ZSmul, hB_skew (1 - s) (hDt_sym s hs) μ hμ d q hq]⟩

private lemma h2_quantize_from_flows (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hQ : H2QuantTransportContract)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω' : Set E} {U_src U_tgt U_big U_rev U_rev_in U_inv U_sbig : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt} {B : ℂ → E → F1ZSym}
    (hODt : IsOpen D_t) (h1Dt : (1 : ℂ) ∈ D_t) (hO' : IsOpen Ω')
    (hOsrc : IsOpen U_src) (hCsrc : f1IsConic U_src)
    (hOtgt : IsOpen U_tgt) (hCtgt : f1IsConic U_tgt)
    (hOrev : IsOpen U_rev) (hCrev : f1IsConic U_rev)
    (hOrevIn : IsOpen U_rev_in) (hCrevIn : f1IsConic U_rev_in)
    (hOinv : IsOpen U_inv) (hCinv : f1IsConic U_inv)
    (hrevIn_sub_rev : U_rev_in ⊆ U_rev)
    (hrev_sub_src : U_rev ⊆ U_src) (hrev_sub_big : U_rev ⊆ U_big) (hinv_sub_tgt : U_inv ⊆ U_tgt)
    (hfl_main : h2IsClassicalTubeFlow D_t Ω' U_src U_tgt U_big H Φ Ψ)
    (hB_main_fam : h2FamilyIsAnalytic 1 (D_t ×ˢ Ω') U_big (fun x => B x.1 x.2))
    (hB_main_prin : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ U_big, f1Principal 1 (B t μ) q = H t μ q)
    (hB_main_skew : ∀ t ∈ D_t, ∀ μ ∈ Ω', f1ZEqOn U_big (f1ZAdjoint 1 (B t μ)) (f1ZSmul (-1) (B t μ)))
    (hfl_small : h2IsClassicalTubeFlow D_t Ω' U_rev_in U_inv U_sbig H Φ Ψ)
    (hB_small_fam : h2FamilyIsAnalytic 1 (D_t ×ˢ Ω') U_sbig (fun x => B x.1 x.2))
    (hB_small_prin : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ U_sbig, f1Principal 1 (B t μ) q = H t μ q)
    (hB_small_skew : ∀ t ∈ D_t, ∀ μ ∈ Ω', f1ZEqOn U_sbig (f1ZAdjoint 1 (B t μ)) (f1ZSmul (-1) (B t μ)))
    (hfl_rev : h2IsClassicalTubeFlow D_t Ω' U_tgt U_rev U_big
      (fun s μ q => -(H (1 - s) μ q))
      (fun s μ q => h2RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s q)
      (fun s μ z => h2RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s z))
    (hB_rev_fam : h2FamilyIsAnalytic 1 (D_t ×ˢ Ω') U_big (fun x => f1ZSmul (-1) (B (1 - x.1) x.2)))
    (hB_rev_prin : ∀ s ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ U_big, f1Principal 1 (f1ZSmul (-1) (B (1 - s) μ)) q = -(H (1 - s) μ q))
    (hB_rev_skew : ∀ s ∈ D_t, ∀ μ ∈ Ω', f1ZEqOn U_big (f1ZAdjoint 1 (f1ZSmul (-1) (B (1 - s) μ))) (f1ZSmul (-1) (f1ZSmul (-1) (B (1 - s) μ))))
    (hΨ_mem : ∀ μ ∈ Ω', ∀ w ∈ U_rev, Ψ 1 μ w ∈ U_tgt)
    (hΦ_mem : ∀ μ ∈ Ω', ∀ w ∈ U_inv, Φ 1 μ w ∈ U_rev_in) :
    ∃ (k kInv : E → F1ZSym → F1ZSym),
      (∀ μ ∈ Ω', f1IsLocalOpMap U_src U_tgt (k μ) (fun f q => f (Φ 1 μ q))) ∧
      (∀ μ ∈ Ω', f1IsLocalOpMap U_rev_in U_inv (k μ) (fun f q => f (Φ 1 μ q))) ∧
      (∀ μ ∈ Ω', f1IsLocalOpMap U_tgt U_rev (kInv μ) (fun f q => f (Ψ 1 μ q))) ∧
      (∀ (Ω_sub : Set E), IsOpen Ω_sub → Ω_sub ⊆ Ω' → ∀ (m : ℤ) (P : E → F1ZSym),
        h2FamilyIsAnalytic m Ω_sub U_src P → h2FamilyIsAnalytic m Ω_sub U_tgt (fun μ => k μ (P μ))) ∧
      (∀ (Ω_sub : Set E), IsOpen Ω_sub → Ω_sub ⊆ Ω' → ∀ (m : ℤ) (P : E → F1ZSym),
        h2FamilyIsAnalytic m Ω_sub U_rev_in P → h2FamilyIsAnalytic m Ω_sub U_inv (fun μ => k μ (P μ))) ∧
      (∀ (Ω_sub : Set E), IsOpen Ω_sub → Ω_sub ⊆ Ω' → ∀ (m : ℤ) (P : E → F1ZSym),
        h2FamilyIsAnalytic m Ω_sub U_tgt P → h2FamilyIsAnalytic m Ω_sub U_rev (fun μ => kInv μ (P μ))) ∧
      (∀ μ ∈ Ω', ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_src P → f1ZEqOn U_rev (kInv μ (k μ P)) P) ∧
      (∀ μ ∈ Ω', ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_tgt P → f1ZEqOn U_inv (k μ (kInv μ P)) P) := by
  let Φ_rev : ℂ → E → F1PhasePt → F1PhasePt := fun s μ q => h2RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s q
  let Ψ_rev : ℂ → E → F1PhasePt → F1PhasePt := fun s μ z => h2RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) 1 s z
  let H_rev : ℂ → E → F1PhasePt → ℂ := fun s μ q => -(H (1 - s) μ q)
  let B_rev : ℂ → E → F1ZSym := fun s μ => f1ZSmul (-1) (B (1 - s) μ)
  obtain ⟨Q, hQspec⟩ := hQ
  obtain ⟨hQm_loc, hQm_fam, hQm_filt, hQm_one, hQm_lin, hQm_prod, hQm_adj, _, hQm_invL, hQm_invR⟩ :=
    hQspec E D_t Ω' U_src U_tgt U_big H Φ Ψ B hfl_main hB_main_fam hB_main_prin
  obtain ⟨hQs_loc, hQs_fam, hQs_filt, hQs_one, hQs_lin, hQs_prod, hQs_adj, _, _, _⟩ :=
    hQspec E D_t Ω' U_rev_in U_inv U_sbig H Φ Ψ B hfl_small hB_small_fam hB_small_prin
  obtain ⟨hQr_loc, hQr_fam, hQr_filt, hQr_one, hQr_lin, hQr_prod, hQr_adj, _, _, _⟩ :=
    hQspec E D_t Ω' U_tgt U_rev U_big H_rev Φ_rev Ψ_rev B_rev hfl_rev hB_rev_fam hB_rev_prin
  have hk_ex : ∀ μ ∈ Ω', ∃ kμ : F1ZSym → F1ZSym,
      f1IsLocalOpMap U_src U_tgt kμ (fun f q => f (Φ 1 μ q)) ∧
      f1IsLocalOpMap U_rev_in U_inv kμ (fun f q => f (Φ 1 μ q)) ∧
      (∀ m P, f1ZIsAnalytic m U_src P → f1ZEqOn U_tgt (kμ P) (Q (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P 1)) ∧
      (∀ m R, f1ZIsAnalytic m U_rev_in R → f1ZEqOn U_inv (kμ R) (Q (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m R 1)) := fun μ hμ =>
    h2_linear_extend_Qt hF1 hOsrc hCsrc hOtgt hCtgt hOrevIn hCrevIn hOinv hCinv (hrevIn_sub_rev.trans hrev_sub_src) hinv_sub_tgt
      (fun m P P' hP hP' hEq d q hq => hQm_loc m 1 μ P P' U_src q h1Dt hμ hOsrc Set.Subset.rfl hq (h2_tubeFlow_maps hfl_main 1 h1Dt μ hμ q hq).1 hP hP' hEq d)
      (fun m P P' hP hP' hEq d q hq => hQs_loc m 1 μ P P' U_rev_in q h1Dt hμ hOrevIn Set.Subset.rfl hq (h2_tubeFlow_maps hfl_small 1 h1Dt μ hμ q hq).1 hP hP' hEq d)
      (fun m m' P hmm' hP => hQm_filt m m' 1 μ P h1Dt hμ hmm' hP)
      (fun m m' P hmm' hP => hQs_filt m m' 1 μ P h1Dt hμ hmm' hP)
      (hQm_one 1 μ h1Dt hμ)
      (hQs_one 1 μ h1Dt hμ)
      (fun m c P1 P2 hP1 hP2 => hQm_lin m 1 μ c P1 P2 h1Dt hμ hP1 hP2)
      (fun m c P1 P2 hP1 hP2 => hQs_lin m 1 μ c P1 P2 h1Dt hμ hP1 hP2)
      (fun m P hP => let hres := hQm_fam m (fun _ => P) (h2_family_const hO' hP); ⟨h2_family_pointwise (μ := (1, μ)) hres.1 ⟨h1Dt, hμ⟩, fun q hq => hres.2.2.1 1 h1Dt μ hμ q hq⟩)
      (fun m P hP => let hres := hQs_fam m (fun _ => P) (h2_family_const hO' hP); ⟨h2_family_pointwise (μ := (1, μ)) hres.1 ⟨h1Dt, hμ⟩, fun q hq => hres.2.2.1 1 h1Dt μ hμ q hq⟩)
      (fun m n P Q' hP hQ' => hQm_prod m n 1 μ P Q' h1Dt hμ hP hQ')
      (fun m n P Q' hP hQ' => hQs_prod m n 1 μ P Q' h1Dt hμ hP hQ')
      (fun m P hP => hQm_adj m 1 μ P h1Dt hμ hP fun τ hτ => hB_main_skew τ hτ μ hμ)
      (fun m P hP => hQs_adj m 1 μ P h1Dt hμ hP fun τ hτ => hB_small_skew τ hτ μ hμ)
  have hkInv_ex : ∀ μ ∈ Ω', ∃ kInvμ : F1ZSym → F1ZSym,
      f1IsLocalOpMap U_tgt U_rev kInvμ (fun f q => f (Φ_rev 1 μ q)) ∧
      (∀ m P, f1ZIsAnalytic m U_tgt P → f1ZEqOn U_rev (kInvμ P) (Q (fun s => B_rev s μ) (fun s => Φ_rev s μ) (fun s => Ψ_rev s μ) m P 1)) := fun μ hμ => by
    obtain ⟨kInvμ, hmap, _, heq, _⟩ := h2_linear_extend_Qt hF1 hOtgt hCtgt hOrev hCrev hOtgt hCtgt hOrev hCrev Set.Subset.rfl Set.Subset.rfl
      (fun m P P' hP hP' hEq d q hq => hQr_loc m 1 μ P P' U_tgt q h1Dt hμ hOtgt Set.Subset.rfl hq (h2_tubeFlow_maps hfl_rev 1 h1Dt μ hμ q hq).1 hP hP' hEq d)
      (fun m P P' hP hP' hEq d q hq => hQr_loc m 1 μ P P' U_tgt q h1Dt hμ hOtgt Set.Subset.rfl hq (h2_tubeFlow_maps hfl_rev 1 h1Dt μ hμ q hq).1 hP hP' hEq d)
      (fun m m' P hmm' hP => hQr_filt m m' 1 μ P h1Dt hμ hmm' hP)
      (fun m m' P hmm' hP => hQr_filt m m' 1 μ P h1Dt hμ hmm' hP)
      (hQr_one 1 μ h1Dt hμ)
      (hQr_one 1 μ h1Dt hμ)
      (fun m c P1 P2 hP1 hP2 => hQr_lin m 1 μ c P1 P2 h1Dt hμ hP1 hP2)
      (fun m c P1 P2 hP1 hP2 => hQr_lin m 1 μ c P1 P2 h1Dt hμ hP1 hP2)
      (fun m P hP => let hres := hQr_fam m (fun _ => P) (h2_family_const hO' hP); ⟨h2_family_pointwise (μ := (1, μ)) hres.1 ⟨h1Dt, hμ⟩, fun q hq => hres.2.2.1 1 h1Dt μ hμ q hq⟩)
      (fun m P hP => let hres := hQr_fam m (fun _ => P) (h2_family_const hO' hP); ⟨h2_family_pointwise (μ := (1, μ)) hres.1 ⟨h1Dt, hμ⟩, fun q hq => hres.2.2.1 1 h1Dt μ hμ q hq⟩)
      (fun m n P Q' hP hQ' => hQr_prod m n 1 μ P Q' h1Dt hμ hP hQ')
      (fun m n P Q' hP hQ' => hQr_prod m n 1 μ P Q' h1Dt hμ hP hQ')
      (fun m P hP => hQr_adj m 1 μ P h1Dt hμ hP fun s hs => hB_rev_skew s hs μ hμ)
      (fun m P hP => hQr_adj m 1 μ P h1Dt hμ hP fun s hs => hB_rev_skew s hs μ hμ)
    exact ⟨kInvμ, hmap, heq⟩
  classical
  let k : E → F1ZSym → F1ZSym := fun μ => if h : μ ∈ Ω' then Classical.choose (hk_ex μ h) else fun _ => f1ZZero
  let kInv : E → F1ZSym → F1ZSym := fun μ => if h : μ ∈ Ω' then Classical.choose (hkInv_ex μ h) else fun _ => f1ZZero
  have hk_spec : ∀ μ (hμ : μ ∈ Ω'),
      f1IsLocalOpMap U_src U_tgt (k μ) (fun f q => f (Φ 1 μ q)) ∧
      f1IsLocalOpMap U_rev_in U_inv (k μ) (fun f q => f (Φ 1 μ q)) ∧
      (∀ m P, f1ZIsAnalytic m U_src P → f1ZEqOn U_tgt (k μ P) (Q (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P 1)) ∧
      (∀ m R, f1ZIsAnalytic m U_rev_in R → f1ZEqOn U_inv (k μ R) (Q (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m R 1)) :=
    fun μ hμ => by simp only [k, hμ, ↓reduceDIte]; exact Classical.choose_spec (hk_ex μ hμ)
  have hkInv_spec : ∀ μ (hμ : μ ∈ Ω'),
      f1IsLocalOpMap U_tgt U_rev (kInv μ) (fun f q => f (Φ_rev 1 μ q)) ∧
      (∀ m P, f1ZIsAnalytic m U_tgt P → f1ZEqOn U_rev (kInv μ P) (Q (fun s => B_rev s μ) (fun s => Φ_rev s μ) (fun s => Ψ_rev s μ) m P 1)) :=
    fun μ hμ => by simp only [kInv, hμ, ↓reduceDIte]; exact Classical.choose_spec (hkInv_ex μ hμ)
  refine ⟨k, kInv,
    fun μ hμ => (hk_spec μ hμ).1,
    fun μ hμ => (hk_spec μ hμ).2.1,
    fun μ hμ => by
      have hm := (hkInv_spec μ hμ).1
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, fun m P hP => ⟨(hm.2.2.2.2.1 m P hP).1, fun q hq => by
          rw [(hm.2.2.2.2.1 m P hP).2 q hq]; simp only [Φ_rev, h2RevPhi, sub_self]
          rw [h2_tubeFlow_at0 hfl_main μ hμ q (hrev_sub_big hq)]⟩,
        hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩,
    fun Ω_sub hOsub hsubΩ m P hP => by
      have hQm_sub := hQspec E D_t Ω_sub U_src U_tgt U_big H Φ Ψ B
        (h2_tubeFlow_mono_param hfl_main hOsub hsubΩ) (h2_family_mono_param hB_main_fam hODt hOsub hsubΩ)
        (fun t ht μ hμ => hB_main_prin t ht μ (hsubΩ hμ))
      exact h2_family_congr (h2_family_eval_at1 hOsub h1Dt (hQm_sub.2.1 m P hP).1) fun μ hμ d q hq =>
        ((hk_spec μ (hsubΩ hμ)).2.2.1 m (P μ) (h2_family_pointwise hP hμ) d q hq).symm,
    fun Ω_sub hOsub hsubΩ m P hP => by
      have hQs_sub := hQspec E D_t Ω_sub U_rev_in U_inv U_sbig H Φ Ψ B
        (h2_tubeFlow_mono_param hfl_small hOsub hsubΩ) (h2_family_mono_param hB_small_fam hODt hOsub hsubΩ)
        (fun t ht μ hμ => hB_small_prin t ht μ (hsubΩ hμ))
      exact h2_family_congr (h2_family_eval_at1 hOsub h1Dt (hQs_sub.2.1 m P hP).1) fun μ hμ d q hq =>
        ((hk_spec μ (hsubΩ hμ)).2.2.2 m (P μ) (h2_family_pointwise hP hμ) d q hq).symm,
    fun Ω_sub hOsub hsubΩ m P hP => by
      have hQr_sub := hQspec E D_t Ω_sub U_tgt U_rev U_big H_rev Φ_rev Ψ_rev B_rev
        (h2_tubeFlow_mono_param hfl_rev hOsub hsubΩ) (h2_family_mono_param hB_rev_fam hODt hOsub hsubΩ)
        (fun s hs μ hμ => hB_rev_prin s hs μ (hsubΩ hμ))
      exact h2_family_congr (h2_family_eval_at1 hOsub h1Dt (hQr_sub.2.1 m P hP).1) fun μ hμ d q hq =>
        ((hkInv_spec μ (hsubΩ hμ)).2 m (P μ) (h2_family_pointwise hP hμ) d q hq).symm,
    fun μ hμ m P hP d q hq => by
      have hkP_eq := (hk_spec μ hμ).2.2.1 m P hP
      have hQt_ana := h2_f1ZIsAnalytic_congr ((hk_spec μ hμ).1.2.2.2.2.1 m P hP).1 hkP_eq
      exact ((hkInv_spec μ hμ).1.1 _ _ hkP_eq d q hq).trans (((hkInv_spec μ hμ).2 m _ hQt_ana d q hq).trans
        (hQm_invL m 1 μ U_rev P h1Dt hμ hOrev hCrev hrev_sub_src (hΨ_mem μ hμ) hP d q hq)),
    fun μ hμ m P hP d q hq => by
      have hkInv_eq := (hkInv_spec μ hμ).2 m P hP
      have hkInv_ana := ((hkInv_spec μ hμ).1.2.2.2.2.1 m P hP).1
      have hkInv_ana_in : f1ZIsAnalytic m U_rev_in (kInv μ P) :=
        ⟨fun d' hd' w hw => hkInv_ana.1 d' hd' w (hrevIn_sub_rev hw), hOrevIn, hCrevIn,
          fun r => ⟨fun w hw => (hkInv_ana.2.2.2.1 r).1 w (hrevIn_sub_rev hw),
            fun w hw c hc => (hkInv_ana.2.2.2.1 r).2 w (hrevIn_sub_rev hw) c hc⟩,
          fun K hK hKsub => hkInv_ana.2.2.2.2 K hK (hKsub.trans hrevIn_sub_rev)⟩
      have hkInv_eq_in : f1ZEqOn U_rev_in (kInv μ P) (Q (fun s => B_rev s μ) (fun s => Φ_rev s μ) (fun s => Ψ_rev s μ) m P 1) :=
        fun d' w hw => hkInv_eq d' w (hrevIn_sub_rev hw)
      have hQrev_ana_in := h2_f1ZIsAnalytic_congr hkInv_ana_in hkInv_eq_in
      exact ((hk_spec μ hμ).2.2.2 m _ hkInv_ana_in d q hq).trans
        ((hQs_loc m 1 μ (kInv μ P) _ U_rev_in q h1Dt hμ hOrevIn Set.Subset.rfl hq (h2_tubeFlow_maps hfl_small 1 h1Dt μ hμ q hq).1
          hkInv_ana_in hQrev_ana_in hkInv_eq_in d).trans
          (hQm_invR m 1 μ U_rev_in U_inv P h1Dt hμ hOrevIn hCrevIn (hrevIn_sub_rev.trans hrev_sub_src) hOinv hCinv hinv_sub_tgt
            (fun w hw => hΨ_mem μ hμ w (hrevIn_sub_rev hw)) (hΦ_mem μ hμ) hP d q hq))⟩

private lemma h2_quantize_contactPath (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hQ : H2QuantTransportContract)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Ω_0 : Set E} {μ0 : E} {r_init c_shrink : ℝ}
    {φ ψ : ℂ → E → H2ContactPt → H2ContactPt} {c : ℂ → E → H2ContactPt → ℂ}
    (hOΩ0 : IsOpen Ω_0) (hμ0 : μ0 ∈ Ω_0) (hr_init : 0 < r_init)
    (hc_pos : 0 < c_shrink) (hc_le1 : c_shrink ≤ 1)
    (hφ_ana : AnalyticOnNhd ℂ (fun x : ℂ × E × H2ContactPt => φ x.1 x.2.1 x.2.2)
      (Metric.ball (1 / 2 : ℂ) (7 / 8) ×ˢ Ω_0 ×ˢ Metric.ball (0 : H2ContactPt) r_init))
    (hψ_ana : AnalyticOnNhd ℂ (fun x : ℂ × E × H2ContactPt => ψ x.1 x.2.1 x.2.2)
      (Metric.ball (1 / 2 : ℂ) (7 / 8) ×ˢ Ω_0 ×ˢ Metric.ball (0 : H2ContactPt) r_init))
    (hc_ana : AnalyticOnNhd ℂ (fun x : ℂ × E × H2ContactPt => c x.1 x.2.1 x.2.2)
      (Metric.ball (1 / 2 : ℂ) (7 / 8) ×ˢ Ω_0 ×ˢ Metric.ball (0 : H2ContactPt) r_init))
    (hc_ne : ∀ t ∈ Metric.ball (1 / 2 : ℂ) (7 / 8), ∀ μ ∈ Ω_0, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_init, c t μ x ≠ 0)
    (hφ_fix0 : ∀ t ∈ Metric.ball (1 / 2 : ℂ) (7 / 8), ∀ μ ∈ Ω_0, φ t μ 0 = 0)
    (hψ_fix0 : ∀ t ∈ Metric.ball (1 / 2 : ℂ) (7 / 8), ∀ μ ∈ Ω_0, ψ t μ 0 = 0)
    (hφ0 : ∀ μ ∈ Ω_0, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_init, φ 0 μ x = x)
    (hψ0 : ∀ μ ∈ Ω_0, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_init, ψ 0 μ x = x)
    (hinv : ∀ t ∈ Metric.ball (1 / 2 : ℂ) (7 / 8), ∀ μ ∈ Ω_0, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_init,
      (φ t μ x ∈ Metric.ball (0 : H2ContactPt) r_init → ψ t μ (φ t μ x) = x) ∧
      (ψ t μ x ∈ Metric.ball (0 : H2ContactPt) r_init → φ t μ (ψ t μ x) = x))
    (hcont : ∀ t ∈ Metric.ball (1 / 2 : ℂ) (7 / 8), ∀ μ ∈ Ω_0, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_init,
      ∀ v : H2ContactPt, h2Alpha (φ t μ x) (fderiv ℂ (φ t μ) x v) = c t μ x * h2Alpha x v) :
    ∃ (Ω' : Set E) (r_src r_tgt r_rev r_inv : ℝ) (k kInv : E → F1ZSym → F1ZSym),
      IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω_0 ∧
      0 < r_rev ∧ r_rev ≤ r_src ∧ r_src ≤ r_init ∧ 0 < r_inv ∧ r_inv ≤ r_tgt ∧ r_tgt ≤ r_src ∧
      let U_src := h2ConicTube 0 r_src
      let U_tgt := h2ConicTube 0 r_tgt
      let U_rev := h2ConicTube 0 r_rev
      let U_rev_in := h2ConicTube 0 (c_shrink * r_rev)
      let U_inv := h2ConicTube 0 r_inv
      let E_cl : E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun μ f q =>
        f (f1ContactSymplect (fun y => h2ToP9Pt (φ 1 μ (p9ToH2Pt y))) (fun y => c 1 μ (p9ToH2Pt y)) q)
      let EInv_cl : E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun μ f q =>
        f (f1ContactSymplect (fun y => h2ToP9Pt (ψ 1 μ (p9ToH2Pt y))) (fun y => (c 1 μ (ψ 1 μ (p9ToH2Pt y)))⁻¹) q)
      (∀ μ ∈ Ω', f1IsLocalOpMap U_src U_tgt (k μ) (E_cl μ)) ∧
      (∀ μ ∈ Ω', f1IsLocalOpMap U_rev_in U_inv (k μ) (E_cl μ)) ∧
      (∀ μ ∈ Ω', f1IsLocalOpMap U_tgt U_rev (kInv μ) (EInv_cl μ)) ∧
      (∀ (Ω_sub : Set E), IsOpen Ω_sub → Ω_sub ⊆ Ω' → ∀ (m : ℤ) (P : E → F1ZSym),
        h2FamilyIsAnalytic m Ω_sub U_src P → h2FamilyIsAnalytic m Ω_sub U_tgt (fun μ => k μ (P μ))) ∧
      (∀ (Ω_sub : Set E), IsOpen Ω_sub → Ω_sub ⊆ Ω' → ∀ (m : ℤ) (P : E → F1ZSym),
        h2FamilyIsAnalytic m Ω_sub U_rev_in P → h2FamilyIsAnalytic m Ω_sub U_inv (fun μ => k μ (P μ))) ∧
      (∀ (Ω_sub : Set E), IsOpen Ω_sub → Ω_sub ⊆ Ω' → ∀ (m : ℤ) (P : E → F1ZSym),
        h2FamilyIsAnalytic m Ω_sub U_tgt P → h2FamilyIsAnalytic m Ω_sub U_rev (fun μ => kInv μ (P μ))) ∧
      (∀ μ ∈ Ω', ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_src P → f1ZEqOn U_rev (kInv μ (k μ P)) P) ∧
      (∀ μ ∈ Ω', ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_tgt P → f1ZEqOn U_inv (k μ (kInv μ P)) P) := by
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
  have hDt_star : h2IsStarTimeDom D_t := ⟨Metric.isOpen_ball, h0Dt, fun t ht σ hσ => by
    have hcv := (convex_ball (1 / 2 : ℂ) (3 / 4)) h0Dt ht (sub_nonneg.mpr hσ.2) hσ.1 (by ring)
    simpa only [smul_zero, zero_add, Complex.real_smul] using hcv⟩
  have hstep : ∀ (Ω_in : Set E) (r_out : ℝ), IsOpen Ω_in → μ0 ∈ Ω_in → Ω_in ⊆ Ω_0 → 0 < r_out → r_out ≤ r_init →
      ∃ (Ω_n : Set E) (r_n : ℝ), IsOpen Ω_n ∧ μ0 ∈ Ω_n ∧ Ω_n ⊆ Ω_in ∧ 0 < r_n ∧ r_n ≤ r_out ∧
        ∀ t ∈ D_t, ∀ μ ∈ Ω_n, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_n,
          φ t μ x ∈ Metric.ball (0 : H2ContactPt) r_out ∧ ψ t μ x ∈ Metric.ball (0 : H2ContactPt) r_out := fun Ω_in r_out hO hμ hsub hr hrle => by
    have hdom : Metric.ball (1 / 2 : ℂ) (7 / 8) ×ˢ Ω_in ×ˢ Metric.ball (0 : H2ContactPt) r_out ⊆
        Metric.ball (1 / 2 : ℂ) (7 / 8) ×ˢ Ω_0 ×ˢ Metric.ball (0 : H2ContactPt) r_init :=
      fun _ hp => ⟨hp.1, hsub hp.2.1, Metric.ball_subset_ball hrle hp.2.2⟩
    obtain ⟨Ω_n, r_n, hOn, hμn, hΩsub, hrnp, hrnle, _, hmaps⟩ := h2_tube_shrink Metric.isOpen_ball hO hμ (by norm_num) hKsub hr hr
      (hφ_ana.continuousOn.mono hdom) (hψ_ana.continuousOn.mono hdom) (fun t ht μ hμ' => hφ_fix0 t ht μ (hsub hμ')) (fun t ht μ hμ' => hψ_fix0 t ht μ (hsub hμ'))
    exact ⟨Ω_n, r_n, hOn, hμn, hΩsub, hrnp, hrnle, fun t ht μ hμ' x hx => hmaps t (Metric.ball_subset_closedBall ht) μ hμ' x hx⟩
  obtain ⟨Ω1, r1, hO1, hμ1, h10, hr1p, hr10, hm1⟩ := hstep Ω_0 r_init hOΩ0 hμ0 Set.Subset.rfl hr_init le_rfl
  obtain ⟨Ω2, r2, hO2, hμ2, h21, hr2p, hr21, hm2⟩ := hstep Ω1 r1 hO1 hμ1 h10 hr1p hr10
  obtain ⟨Ω3, r3, hO3, hμ3, h32, hr3p, hr32, hm3⟩ := hstep Ω2 r2 hO2 hμ2 (h21.trans h10) hr2p (hr21.trans hr10)
  obtain ⟨Ω4, r4, hO4, hμ4, h43, hr4p, hr43, hm4⟩ := hstep Ω3 r3 hO3 hμ3 (h32.trans (h21.trans h10)) hr3p (hr32.trans (hr21.trans hr10))
  obtain ⟨Ω5, r5, hO5, hμ5, h54, hr5p, hr54, hm5⟩ := hstep Ω4 r4 hO4 hμ4 (h43.trans (h32.trans (h21.trans h10))) hr4p (hr43.trans (hr32.trans (hr21.trans hr10)))
  obtain ⟨Ω6, r6, hO6, hμ6, h65, hr6p, hr65, hm6⟩ := hstep Ω5 r5 hO5 hμ5 (h54.trans (h43.trans (h32.trans (h21.trans h10)))) hr5p (hr54.trans (hr43.trans (hr32.trans (hr21.trans hr10))))
  let r6_in : ℝ := c_shrink * r6
  have hr6in_pos : 0 < r6_in := mul_pos hc_pos hr6p
  have hr6in_le6 : r6_in ≤ r6 := by nlinarith
  have hr60 : r6 ≤ r_init := (((((hr65.trans hr54).trans hr43).trans hr32).trans hr21).trans hr10)
  obtain ⟨Ω', r7, hO', hμ', h76, hr7p, hr7_in, hm7⟩ := hstep Ω6 r6_in hO6 hμ6 (h65.trans (h54.trans (h43.trans (h32.trans (h21.trans h10))))) hr6in_pos (hr6in_le6.trans hr60)
  have hΩ'6 : Ω' ⊆ Ω6 := h76; have hΩ'5 : Ω' ⊆ Ω5 := hΩ'6.trans h65; have hΩ'4 : Ω' ⊆ Ω4 := hΩ'5.trans h54
  have hΩ'3 : Ω' ⊆ Ω3 := hΩ'4.trans h43; have hΩ'2 : Ω' ⊆ Ω2 := hΩ'3.trans h32; have hΩ'1 : Ω' ⊆ Ω1 := hΩ'2.trans h21; have hΩ'0 : Ω' ⊆ Ω_0 := hΩ'1.trans h10
  have hr42 : r4 ≤ r2 := hr43.trans hr32; have hr64 : r6 ≤ r4 := hr65.trans hr54; have hr62 : r6 ≤ r2 := hr64.trans hr42
  have hr51 : r5 ≤ r1 := (hr54.trans hr42).trans hr21; have hr31 : r3 ≤ r1 := hr32.trans hr21
  have hr20 : r2 ≤ r_init := hr21.trans hr10; have hr40 : r4 ≤ r_init := hr42.trans hr20
  have hr76 : r7 ≤ r6 := hr7_in.trans hr6in_le6
  let Φ : ℂ → E → F1PhasePt → F1PhasePt := fun t μ q => f1ContactSymplect (fun y => h2ToP9Pt (φ t μ (p9ToH2Pt y))) (fun y => c t μ (p9ToH2Pt y)) q
  let Ψ : ℂ → E → F1PhasePt → F1PhasePt := fun t μ z => f1ContactSymplect (fun y => h2ToP9Pt (ψ t μ (p9ToH2Pt y))) (fun y => (c t μ (ψ t μ (p9ToH2Pt y)))⁻¹) z
  let H : ℂ → E → F1PhasePt → ℂ := fun t μ q => ∑ i : Fin 3, (Φ t μ q).2 i * deriv (fun τ => (Φ τ μ q).1 i) t
  let B : ℂ → E → F1ZSym := fun t μ => f1OfDrop 1 (f1SkewLift (H t μ))
  have hflow_gen : ∀ (ra rb rc : ℝ), rb ≤ rc → rc ≤ r_init → ra ≤ r_init →
      (∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ x ∈ Metric.ball (0 : H2ContactPt) rb, φ t μ x ∈ Metric.ball (0 : H2ContactPt) ra) →
      (∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ z ∈ Metric.ball (0 : H2ContactPt) ra, ψ t μ z ∈ Metric.ball (0 : H2ContactPt) rc) →
      h2IsClassicalTubeFlow D_t Ω' (h2ConicTube 0 ra) (h2ConicTube 0 rb) (h2ConicTube 0 rc) H Φ Ψ ∧
      h2FamilyIsAnalytic 1 (D_t ×ˢ Ω') (h2ConicTube 0 rc) (fun x => B x.1 x.2) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 rc, f1Principal 1 (B t μ) q = H t μ q) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω', f1ZEqOn (h2ConicTube 0 rc) (f1ZAdjoint 1 (B t μ)) (f1ZSmul (-1) (B t μ))) := fun ra rb rc hbc hc0 ha0 hφm hψm =>
    h2_contactPath_isClassicalTubeFlow hF1 hDt_star hO' hbc
      (hφ_ana.mono fun _ hp => ⟨hDt_sub hp.1, hΩ'0 hp.2.1, Metric.ball_subset_ball hc0 hp.2.2⟩)
      (hψ_ana.mono fun _ hp => ⟨hDt_sub hp.1, hΩ'0 hp.2.1, Metric.ball_subset_ball ha0 hp.2.2⟩)
      (hc_ana.mono fun _ hp => ⟨hDt_sub hp.1, hΩ'0 hp.2.1, Metric.ball_subset_ball hc0 hp.2.2⟩)
      (fun t ht μ hμ x hx => hc_ne t (hDt_sub ht) μ (hΩ'0 hμ) x (Metric.ball_subset_ball hc0 hx))
      (fun μ hμ x hx => hφ0 μ (hΩ'0 hμ) x (Metric.ball_subset_ball hc0 hx))
      (fun μ hμ x hx => hψ0 μ (hΩ'0 hμ) x (Metric.ball_subset_ball ha0 hx))
      (fun t ht μ hμ x hx => ⟨hφm t ht μ hμ x hx, (hinv t (hDt_sub ht) μ (hΩ'0 hμ) x (Metric.ball_subset_ball (hbc.trans hc0) hx)).1
        (Metric.ball_subset_ball ha0 (hφm t ht μ hμ x hx))⟩)
      (fun t ht μ hμ z hz => ⟨hψm t ht μ hμ z hz, (hinv t (hDt_sub ht) μ (hΩ'0 hμ) z (Metric.ball_subset_ball ha0 hz)).2
        (Metric.ball_subset_ball hc0 (hψm t ht μ hμ z hz))⟩)
      (fun t ht μ hμ x hx v => hcont t (hDt_sub ht) μ (hΩ'0 hμ) x (Metric.ball_subset_ball hc0 hx) v)
  have hfl_main := hflow_gen r3 r4 r2 hr42 hr20 (hr31.trans hr10) (fun t ht μ hμ x hx => (hm4 t ht μ (hΩ'4 hμ) x hx).1) (fun t ht μ hμ z hz => (hm3 t ht μ (hΩ'3 hμ) z hz).2)
  have hfl_small := hflow_gen r6_in r7 r5 (hr76.trans hr65) (hr51.trans hr10) (hr6in_le6.trans hr60)
    (fun t ht μ hμ x hx => (hm7 t ht μ hμ x hx).1)
    (fun t ht μ hμ z hz => (hm6 t ht μ (hΩ'6 hμ) z (Metric.ball_subset_ball hr6in_le6 hz)).2)
  have hfl_outer := hflow_gen r1 r2 r_init hr20 le_rfl hr10 (fun t ht μ hμ x hx => (hm2 t ht μ (hΩ'2 hμ) x hx).1) (fun t ht μ hμ z hz => (hm1 t ht μ (hΩ'1 hμ) z hz).2)
  have hΦ_step : ∀ {ra rb : ℝ} (_ : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ x ∈ Metric.ball (0 : H2ContactPt) rb, φ t μ x ∈ Metric.ball (0 : H2ContactPt) ra)
      (_ : rb ≤ r_init), ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 rb, Φ t μ q ∈ h2ConicTube 0 ra := fun {ra rb} h hb t ht μ hμ q hq => by
    have hpm := h2_contactSymplect_pi (φ t μ) (c t μ) hq.1 (hc_ne t (hDt_sub ht) μ (hΩ'0 hμ) _ (Metric.ball_subset_ball hb (by simpa [Metric.mem_ball, dist_zero_right] using hq.2)))
    refine ⟨hpm.1, ?_⟩; show ‖p9ToH2Pt (f1PhaseToContact (Φ t μ q)) - 0‖ < ra
    rw [hpm.2.1]; simpa [Metric.mem_ball, dist_zero_right] using h t ht μ hμ _ (by simpa [Metric.mem_ball, dist_zero_right] using hq.2)
  have hΨ_step : ∀ {ra rb : ℝ} (_ : ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ x ∈ Metric.ball (0 : H2ContactPt) rb, ψ t μ x ∈ Metric.ball (0 : H2ContactPt) ra)
      (_ : ra ≤ r_init), ∀ t ∈ D_t, ∀ μ ∈ Ω', ∀ z ∈ h2ConicTube 0 rb, Ψ t μ z ∈ h2ConicTube 0 ra := fun {ra rb} h ha t ht μ hμ z hz => by
    have hψz := h t ht μ hμ _ (by simpa [Metric.mem_ball, dist_zero_right] using hz.2)
    have hpm := h2_contactSymplect_pi (ψ t μ) (fun x => (c t μ (ψ t μ x))⁻¹) hz.1 (inv_ne_zero (hc_ne t (hDt_sub ht) μ (hΩ'0 hμ) _ (Metric.ball_subset_ball ha hψz)))
    refine ⟨hpm.1, ?_⟩; show ‖p9ToH2Pt (f1PhaseToContact (Ψ t μ z)) - 0‖ < ra; rw [hpm.2.1]; simpa [Metric.mem_ball, dist_zero_right] using hψz
  have hfl_rev := h2_revFlow_isClassicalTubeFlow h1Dt hDt_sym hr62 hr42 hr51 hr31 hfl_main.1 hfl_outer.1
    (hΦ_step (fun t ht μ hμ x hx => (hm2 t ht μ (hΩ'2 hμ) x hx).1) hr20)
    (hΦ_step (fun t ht μ hμ x hx => (hm4 t ht μ (hΩ'4 hμ) x hx).1) hr40)
    (hΦ_step (fun t ht μ hμ x hx => (hm6 t ht μ (hΩ'6 hμ) x hx).1) hr60)
    (hΨ_step (fun t ht μ hμ x hx => (hm5 t ht μ (hΩ'5 hμ) x hx).2) hr40)
    (hΨ_step (fun t ht μ hμ x hx => (hm3 t ht μ (hΩ'3 hμ) x hx).2) hr20)
  obtain ⟨hB_rev_fam, hB_rev_prin, hB_rev_skew⟩ := h2_revB_data hDt_star.1 hO' hDt_sym hfl_main.2.1 hfl_main.2.2.1 hfl_main.2.2.2
  have hb3 := h2_conicTube_basics 0 r3; have hb4 := h2_conicTube_basics 0 r4
  have hb6 := h2_conicTube_basics 0 r6; have hb6in := h2_conicTube_basics 0 r6_in; have hb7 := h2_conicTube_basics 0 r7
  obtain ⟨k, kInv, hk_map, hk_map_in, hkInv_map, hk_fam, hk_fam_in, hkInv_fam, hk_L, hk_R⟩ :=
    h2_quantize_from_flows hF1 hQ hDt_star.1 h1Dt hO' hb3.1 hb3.2.1 hb4.1 hb4.2.1 hb6.1 hb6.2.1 hb6in.1 hb6in.2.1 hb7.1 hb7.2.1
      (fun _ hq => ⟨hq.1, hq.2.trans_le hr6in_le6⟩)
      (fun _ hq => ⟨hq.1, hq.2.trans_le (hr64.trans hr43)⟩)
      (show h2ConicTube 0 r6 ⊆ h2ConicTube 0 r2 from fun _ hq => ⟨hq.1, hq.2.trans_le hr62⟩)
      (fun _ hq => ⟨hq.1, hq.2.trans_le (hr76.trans hr64)⟩)
      hfl_main.1 hfl_main.2.1 hfl_main.2.2.1 hfl_main.2.2.2
      hfl_small.1 hfl_small.2.1 hfl_small.2.2.1 hfl_small.2.2.2
      hfl_rev hB_rev_fam hB_rev_prin hB_rev_skew
      (fun μ hμ => hΨ_step (fun t ht μ' hμ' x hx => Metric.ball_subset_ball hr54 (hm6 t ht μ' (hΩ'6 hμ') x hx).2) hr40 1 h1Dt μ hμ)
      (fun μ hμ => hΦ_step (fun t ht μ' hμ' x hx => (hm7 t ht μ' hμ' x hx).1) (hr76.trans hr60) 1 h1Dt μ hμ)
  exact ⟨Ω', r3, r4, r6, r7, k, kInv, hO', hμ', hΩ'0, hr6p, hr64.trans hr43, hr31.trans hr10, hr7p, hr76.trans hr64, hr43,
    hk_map, hk_map_in, hkInv_map, hk_fam, hk_fam_in, hkInv_fam, hk_L, hk_R⟩

private lemma h2_weightedPath_param_analytic (hFac : T_h_2_contact_factor_v1)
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
    calc ‖h2WeightDil p.1 p.2.2‖ ≤ max (‖p.1‖ ^ 2) ‖p.1‖ * ‖p.2.2‖ := h2_weightDil_norm_le p.1 p.2.2
      _ ≤ 4 * (ρ / 8) := mul_le_mul hsp hx.le (norm_nonneg _) (by norm_num)
      _ < ρ := by linarith
  have hcomp_ana : AnalyticOnNhd ℂ (fun p : ℂ × E × H2ContactPt => R p.2.1 (h2WeightDil p.1 p.2.2)) Om := fun p hp =>
    AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.2.1, h2WeightDil z.1 z.2.2)) (hR_ana _ ⟨hp.2.1, hmaps p hp⟩)
      (h2_analyticAt_prod (h2_ana_snd_fst _)
        (AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.2)) (h2_weightDil_ana p.1 p.2.2)
          (h2_analyticAt_prod analyticAt_fst (h2_ana_snd_snd _))))
  have hdil0 : ∀ x : H2ContactPt, h2WeightDil 0 x = 0 := fun x => Prod.ext (by simp [h2WeightDil]) (Prod.ext (funext fun _ => by simp [h2WeightDil]) (funext fun _ => by simp [h2WeightDil]))
  have hpt_cont0 : ∀ μ ∈ Ω, ∀ x ∈ Metric.ball (0 : H2ContactPt) r, ContinuousAt (fun s : ℂ => h2WeightedPath (R μ) s x) 0 := fun μ hμ x hx => by
    have hpw := hFac.2.2.2.2.2 (R μ) 2 ρ (hR_id μ hμ) (by norm_num : (0 : ℝ) < 2) hρ
      (fun y hy => AnalyticAt.comp (f := fun z : H2ContactPt => (μ, z)) (hR_ana (μ, y) ⟨hμ, hy⟩) (h2_analyticAt_prod analyticAt_const analyticAt_id))
    rw [show ρ / (2 * max ((2 : ℝ) ^ 2) 2) = r by dsimp only [r]; congr 1; norm_num] at hpw
    exact (AnalyticAt.comp (f := fun s : ℂ => (s, x)) (hpw.2.2.1 (0, x) ⟨Metric.mem_ball_self (by norm_num), hx⟩) (h2_analyticAt_prod analyticAt_id analyticAt_const)).continuousAt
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
  obtain ⟨h1, hh1_ana, hh1_mul, _⟩ := h2_analytic_div_s_gen (by norm_num : (0 : ℝ) < 2) (hOΩ.prod Metric.isOpen_ball) hf1_ana
    (fun q hq => by rw [hdil0, (hR_id q.1 hq.1).2.1]; rfl)
  have hh1_0 : ∀ q ∈ Ω ×ˢ Metric.ball (0 : H2ContactPt) r, h1 (0, q) = 0 := fun ⟨μ, x⟩ ⟨hμ, hx⟩ => by
    have hval := hlim_eq
      ((AnalyticAt.comp (f := fun s : ℂ => (s, μ, x)) (hh1_ana (0, μ, x) ⟨Metric.mem_ball_self (by norm_num), hμ, hx⟩) (h2_analyticAt_prod analyticAt_id analyticAt_const)).continuousAt)
      (continuousAt_id.mul (continuous_fst.continuousAt.comp (hpt_cont0 μ hμ x hx)))
      fun s hs hs0 => by
        dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
        rw [show (h2WeightedPath (R μ) s x).1 = (s ^ 2)⁻¹ * (R μ (h2WeightDil s x)).1 by simp [h2WeightedPath, hs0, h2WeightDil, inv_pow],
          show (R μ (h2WeightDil s x)).1 = s * h1 (s, μ, x) by simpa [smul_eq_mul] using hh1_mul (s, μ, x) ⟨hs, hμ, hx⟩,
          show s * ((s ^ 2)⁻¹ * (s * h1 (s, μ, x))) = (s ^ 2 * (s ^ 2)⁻¹) * h1 (s, μ, x) by ring,
          mul_inv_cancel₀ (pow_ne_zero 2 hs0), one_mul]
    simpa using hval
  obtain ⟨g1, hg1_ana, hg1_mul, _⟩ := h2_analytic_div_s_gen (by norm_num : (0 : ℝ) < 2) (hOΩ.prod Metric.isOpen_ball) hh1_ana hh1_0
  have hg1_eq : ∀ p ∈ Om, g1 p = (h2WeightedPath (R p.2.1) p.1 p.2.2).1 := fun p hp => by
    by_cases hs0 : p.1 = 0
    · rcases p with ⟨s, μ, x⟩; dsimp only at hs0 hp ⊢; subst hs0
      exact hlim_eq ((AnalyticAt.comp (f := fun s : ℂ => (s, μ, x)) (hg1_ana (0, μ, x) ⟨Metric.mem_ball_self (by norm_num), hp.2.1, hp.2.2⟩) (h2_analyticAt_prod analyticAt_id analyticAt_const)).continuousAt)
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
    obtain ⟨g2, hg2_ana, hg2_mul, _⟩ := h2_analytic_div_s_gen (by norm_num : (0 : ℝ) < 2) (hOΩ.prod Metric.isOpen_ball) hf2_ana
      (fun q hq => by dsimp only; rw [hdil0, (hR_id q.1 hq.1).2.1]; exact map_zero proj)
    refine fun p hp => (hg2_ana p hp).congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Om, (Metric.isOpen_ball.prod (hOΩ.prod Metric.isOpen_ball)).mem_nhds hp, fun q hq => ?_⟩)
    by_cases hs0 : q.1 = 0
    · rcases q with ⟨s, μ, x⟩; dsimp only at hs0 hq ⊢; subst hs0
      exact hlim_eq ((AnalyticAt.comp (f := fun s : ℂ => (s, μ, x)) (hg2_ana (0, μ, x) ⟨Metric.mem_ball_self (by norm_num), hq.2.1, hq.2.2⟩) (h2_analyticAt_prod analyticAt_id analyticAt_const)).continuousAt)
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
  exact ⟨hr, hmaps, fun p hp => h2_analyticAt_prod
    ((hg1_ana p hp).congr (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Om, (Metric.isOpen_ball.prod (hOΩ.prod Metric.isOpen_ball)).mem_nhds hp, hg1_eq⟩))
    (h2_analyticAt_prod (h2_analyticAt_fin2 (hq0 p hp) (hq1 p hp)) (h2_analyticAt_fin2 (hp0 p hp) (hp1 p hp)))⟩

private lemma h2_mat4_ana {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L : E → Matrix (Fin 4) (Fin 4) ℂ} {p : E} (hL : ∀ i j : Fin 4, AnalyticAt ℂ (fun z => L z i j) p) :
    AnalyticAt ℂ (fun z => fun i j : Fin 4 => L z i j) p := by
  have heq : (fun z => fun r s : Fin 4 => L z r s) =
      fun z => ∑ i : Fin 4, ∑ j : Fin 4, L z i j • (fun r s : Fin 4 => if r = i ∧ s = j then (1 : ℂ) else 0) := by
    funext z r s; fin_cases r <;> fin_cases s <;> simp [Fin.sum_univ_four]
  have hsum4 : ∀ (f : Fin 4 → E → (Fin 4 → Fin 4 → ℂ)), (∀ k, AnalyticAt ℂ (f k) p) → AnalyticAt ℂ (fun z => ∑ k : Fin 4, f k z) p := fun f hf => by
    rw [show (fun z => ∑ k : Fin 4, f k z) = fun z => ((f 0 z + f 1 z) + f 2 z) + f 3 z from funext fun z => by simp [Fin.sum_univ_four]]
    exact (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)
  rw [heq]; exact hsum4 _ fun i => hsum4 _ fun j => (hL i j).smul analyticAt_const

private lemma h2_part3a_leading (hFac : T_h_2_contact_factor_v1) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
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
    AnalyticAt.comp (f := fun v : E => (v, (0 : H2ContactPt))) (hPhi_ana (μ, 0) ⟨hμ, by simp [hr0]⟩) (h2_analyticAt_prod analyticAt_id analyticAt_const)
  have haInv_ana : AnalyticOnNhd ℂ aInv Ω_μ := fun μ hμ => by
    obtain ⟨h1, hq0, hq1, hp0, hp1⟩ := h2_contactPt_coords_ana (ha_ana μ hμ)
    exact h2_analyticAt_prod (h1.neg.sub ((hp0.mul hq0).add (hp1.mul hq1)))
      (h2_analyticAt_prod (h2_analyticAt_fin2 hq0.neg hq1.neg) (h2_analyticAt_fin2 hp0.neg hp1.neg))
  have hPsi_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => Psi p.1 p.2) (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0) :=
    fun p hp => h2_contactTrans_ana_at ((haInv_ana p.1 hp.1).comp analyticAt_fst) (hPhi_ana p hp)
  have hL_ana : ∀ i j : Fin 4, AnalyticOnNhd ℂ (fun μ => L μ i j) Ω_μ := fun i j μ hμ => by
    let proj_i : ((Fin 2 → ℂ) × (Fin 2 → ℂ)) →L[ℂ] ℂ := match i with
      | ⟨0, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))
      | ⟨1, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))
      | ⟨2, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))
      | ⟨3, _⟩ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))
    have hproj_eq : ∀ w : (Fin 2 → ℂ) × (Fin 2 → ℂ), proj_i w = h2ToSymp w i := fun w => by
      fin_cases i <;> rfl
    have hPsi_i : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => proj_i (Psi p.1 p.2).2) (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0) :=
      fun p hp => ((proj_i.comp (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt _).comp (hPsi_ana p hp)
    have hres := AnalyticAt.comp (f := fun v : E => (v, (0 : H2ContactPt)))
      (DirectionalDerivatives.analyticAt_directional (hPsi_i (μ, 0) ⟨hμ, by simp [hr0]⟩) (0, (0, h2FromSymp (Pi.single j 1))))
      (h2_analyticAt_prod analyticAt_id analyticAt_const)
    have hev : (fun v : E => L v i j) =ᶠ[𝓝 μ]
        fun v => fderiv ℂ (fun p : E × H2ContactPt => proj_i (Psi p.1 p.2).2) (v, 0) (0, (0, h2FromSymp (Pi.single j 1))) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω_μ, hOΩ.mem_nhds hμ, fun v hv => by
        have hPsi2_diff : DifferentiableAt ℂ (fun x : H2ContactPt => (Psi v x).2) 0 :=
          (((ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).analyticAt _).comp
            (AnalyticAt.comp (f := fun x : H2ContactPt => (v, x)) (hPsi_ana (v, 0) ⟨hv, by simp [hr0]⟩)
              (h2_analyticAt_prod analyticAt_const analyticAt_id))).differentiableAt
        have hcomp := (proj_i.hasFDerivAt.comp 0 hPsi2_diff.hasFDerivAt).fderiv
        have h1 : L v i j = fderiv ℂ (fun x => proj_i (Psi v x).2) 0 (0, h2FromSymp (Pi.single j 1)) := by
          simp only [L, Matrix.of_apply, ← hproj_eq]
          exact (congrArg (fun M => M (0, h2FromSymp (Pi.single j 1))) hcomp).symm
        exact h1.trans (h2_fderiv_mk_right (hPsi_i (v, 0) ⟨hv, by simp [hr0]⟩).differentiableAt (0, h2FromSymp (Pi.single j 1)))⟩
    exact hres.congr hev.symm
  refine ⟨ha_ana, haInv_ana, hPsi_ana, hL_ana, fun μ hμ hcμ0 => ?_⟩
  obtain ⟨L', R', hL'csp, hR'id, hfac, _⟩ := hFac.2.2.1 (Phi μ) (c μ)
    (AnalyticAt.comp (f := fun x : H2ContactPt => (μ, x)) (hPhi_ana (μ, 0) ⟨hμ, by simp [hr0]⟩) (h2_analyticAt_prod analyticAt_const analyticAt_id))
    (AnalyticAt.comp (f := fun x : H2ContactPt => (μ, x)) (hc_ana (μ, 0) ⟨hμ, by simp [hr0]⟩) (h2_analyticAt_prod analyticAt_const analyticAt_id))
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
    rw [h2_toSymp_fromSymp, h2_toSymp_fromSymp]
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
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    exact hev_s.deriv.deriv_eq
  exact h2eq.trans (hR'id.2.2.2.2.2 u)

private lemma h2_part3a_build_path (hFac : T_h_2_contact_factor_v1)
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
  obtain ⟨ha_ana, haInv_ana, hPsi_ana, hL_ana, h2b_pt⟩ := h2_part3a_leading hFac hOΩ hr0 hPhi_ana hc_ana hPhi_cont
  have hL0_csp : h2IsCSp4 (c μ0 0) (L μ0) := (h2b_pt μ0 hμ0 hc0).1
  obtain ⟨_, refCov, UCov, lamRelCov, LRelCov, hCovMeta, hCovSub, hCovProp⟩ :=
    hFac.2.2.2.1.2.2.2 {(c μ0 0, fun i j => L μ0 i j)} isCompact_singleton (fun p hp => by simp only [Set.mem_singleton_iff] at hp; subst hp; exact hL0_csp)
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
    AnalyticAt.comp (f := fun v : E => (v, (0 : H2ContactPt))) (hc_ana (μ, 0) ⟨hμ, by simp [hr0]⟩) (h2_analyticAt_prod analyticAt_id analyticAt_const)
  have hpair_cont : ContinuousOn (fun μ : E => (c μ 0, fun i j : Fin 4 => L μ i j)) Ω_μ :=
    hc0_ana.continuousOn.prodMk (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => (hL_ana i j).continuousOn)
  let Ω_1 : Set E := (Ω_μ ∩ (fun μ => c μ 0) ⁻¹' {z : ℂ | z ≠ 0}) ∩ (Ω_μ ∩ (fun μ => (c μ 0, fun i j => L μ i j)) ⁻¹' UCov k0)
  have hOΩ1 : IsOpen Ω_1 := (hc0_ana.continuousOn.isOpen_inter_preimage hOΩ isOpen_ne).inter
    (hpair_cont.isOpen_inter_preimage hOΩ (hCovMeta k0).2)
  have hμ01 : μ0 ∈ Ω_1 := ⟨⟨hμ0, hc0⟩, ⟨hμ0, hk0U⟩⟩
  have hΩ1_sub : Ω_1 ⊆ Ω_μ := fun μ hμ => hμ.1.1
  have hS_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => S p.1 p.2) (Ω_1 ×ˢ Set.univ) := fun p hp =>
    h2_weightedLeading_ana_at ((hc0_ana p.1 (hΩ1_sub hp.1)).comp analyticAt_fst)
      (fun i j => (hL_ana i j p.1 (hΩ1_sub hp.1)).comp analyticAt_fst) analyticAt_snd
  have hSInv_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => SInv p.1 p.2) (Ω_1 ×ˢ Set.univ) := fun p hp => by
    rcases hFac.2.1 (c p.1 0) (L p.1) (h2b_pt p.1 (hΩ1_sub hp.1) hp.1.1.2).1 with ⟨_, _, _, _, _, hLdet, _, _⟩
    exact h2_weightedLeading_ana_at (((hc0_ana p.1 (hΩ1_sub hp.1)).comp analyticAt_fst).inv hp.1.1.2)
      (h2_mat_inv_analytic (fun i j => (hL_ana i j p.1 (hΩ1_sub hp.1)).comp analyticAt_fst) hLdet.ne_zero) analyticAt_snd
  have hTS_ana : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => h2ContactTrans (a p.1) (S p.1 p.2)) (Ω_1 ×ˢ Set.univ) :=
    fun p hp => h2_contactTrans_ana_at ((ha_ana p.1 (hΩ1_sub hp.1)).comp analyticAt_fst) (hS_ana p hp)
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
      (h2_analyticAt_prod analyticAt_fst (hPsi_ana p ⟨hΩ1_sub hp.1.2, (hΩ2_prop p.1 hp.1 p.2 hp.2).2.1⟩))
  have hRInv_ana2 : AnalyticOnNhd ℂ (fun p : E × H2ContactPt => RInv p.1 p.2) (Ω_2 ×ˢ Metric.ball (0 : H2ContactPt) ρ_R) := fun p hp =>
    AnalyticAt.comp (f := fun z : E × H2ContactPt => (z.1, h2ContactTrans (a z.1) (S z.1 z.2)))
      (hPhiInv_ana (p.1, h2ContactTrans (a p.1) (S p.1 p.2)) ⟨hΩ1_sub hp.1.2, (hΩ2_prop p.1 hp.1 p.2 hp.2).2.2.2.1⟩)
      (h2_analyticAt_prod analyticAt_fst (hTS_ana p ⟨hp.1.2, trivial⟩))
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
    have hPsi_at := (AnalyticAt.comp (f := fun z : H2ContactPt => (μ, z)) (hPsi_ana (μ, x) ⟨hΩ1_sub hμ.2, hp.2.1⟩) (h2_analyticAt_prod analyticAt_const analyticAt_id)).differentiableAt.hasFDerivAt
    have hSinv_at := (AnalyticAt.comp (f := fun z : H2ContactPt => (μ, z)) (hSInv_ana (μ, Psi μ x) ⟨hμ.2, trivial⟩) (h2_analyticAt_prod analyticAt_const analyticAt_id)).differentiableAt.hasFDerivAt
    have hPhi_at := (AnalyticAt.comp (f := fun z : H2ContactPt => (μ, z)) (hPhi_ana (μ, x) ⟨hΩ1_sub hμ.2, hp.2.1⟩) (h2_analyticAt_prod analyticAt_const analyticAt_id)).differentiableAt.hasFDerivAt
    have hfdR : fderiv ℂ (R μ) x = (fderiv ℂ (SInv μ) (Psi μ x)).comp (fderiv ℂ (Psi μ) x) := (hSinv_at.comp x hPsi_at).fderiv
    have hfdPsi : fderiv ℂ (Psi μ) x = (fderiv ℂ (h2ContactTrans (aInv μ)) (Phi μ x)).comp (fderiv ℂ (Phi μ) x) :=
      (((hFac.1 (aInv μ)).2.2.1 (Phi μ x)).differentiableAt.hasFDerivAt.comp x hPhi_at).fderiv
    rw [hfdR, ContinuousLinearMap.comp_apply]
    dsimp only [R, SInv]
    rw [hSinv_cont (Psi μ x) _, hfdPsi, ContinuousLinearMap.comp_apply]
    dsimp only [Psi]
    rw [(hFac.1 (aInv μ)).2.2.2.1 (Phi μ x) _, hPhi_cont μ (hΩ1_sub hμ.2) x hp.2.1 w, mul_assoc]
  have hRInv_id2 : ∀ μ ∈ Ω_2, h2HasWeightedLeadingId (RInv μ) := fun μ hμ => by
    have hRμ := (h2b_pt μ (hΩ1_sub hμ.2) hμ.2.1.2).2
    have hR0 : R μ 0 = 0 := hRμ.2.1
    have hRInv0 : RInv μ 0 = 0 := by have h := (hR_inv2 μ hμ 0 (by simp [hρR_pos])).1; rwa [hR0] at h
    exact (hFac.2.2.2.2.1 (R μ) (RInv μ) (fun x => (c μ 0)⁻¹ * c μ x) 2 (by norm_num) hRμ
      (AnalyticAt.comp (f := fun x : H2ContactPt => (μ, x)) (hRInv_ana2 (μ, 0) ⟨hμ, by simp [hρR_pos]⟩) (h2_analyticAt_prod analyticAt_const analyticAt_id))
      hRInv0 (Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball 0 ρ_R, Metric.isOpen_ball.mem_nhds (by simp [hρR_pos]), hR_inv2 μ hμ⟩)
      (analyticAt_const.mul (AnalyticAt.comp (f := fun x : H2ContactPt => (μ, x)) (hc_ana (μ, 0) ⟨hΩ1_sub hμ.2, by simp [hr0]⟩) (h2_analyticAt_prod analyticAt_const analyticAt_id)))
      (inv_mul_cancel₀ hμ.2.1.2)
      (Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball 0 ρ_R, Metric.isOpen_ball.mem_nhds (by simp [hρR_pos]), hR_pull μ hμ⟩)).1
  have hRW := h2_weightedPath_param_analytic hFac hOΩ2 hρR_pos hR_ana2 (fun μ hμ => (h2b_pt μ (hΩ1_sub hμ.2) hμ.2.1.2).2)
  have hRInvW := h2_weightedPath_param_analytic hFac hOΩ2 hρR_pos hRInv_ana2 hRInv_id2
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
    h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod ((hc0_ana p.2 (hΩ1_sub hp.2.2)).comp analyticAt_snd)
      (h2_mat4_ana fun i j => (hL_ana i j p.2 (hΩ1_sub hp.2.2)).comp analyticAt_snd))
  have hlamS_ana : AnalyticOnNhd ℂ (fun p : ℂ × E => lamS p.1 p.2) (Metric.ball (1 / 2 : ℂ) 1 ×ˢ Ω_2) := fun p hp =>
    ((hlamRefPath_ana p.1 trivial).comp analyticAt_fst).mul
      (AnalyticAt.comp (f := fun z : ℂ × E => (z.1, (c z.2 0, fun i j => L z.2 i j)))
        (hRel_prop.1 (p.1, (c p.2 0, fun i j => L p.2 i j)) ⟨hp.1, hp.2.2.2.2⟩) (hpair_at p hp))
  have hLS_ana : ∀ i j : Fin 4, AnalyticOnNhd ℂ (fun p : ℂ × E => LS p.1 p.2 i j) (Metric.ball (1 / 2 : ℂ) 1 ×ˢ Ω_2) := fun i j p hp => by
    rw [show (fun z : ℂ × E => LS z.1 z.2 i j) = fun z => ∑ k : Fin 4, LRefPath z.1 i k * LRel z.1 (c z.2 0, fun a b => L z.2 a b) k j from funext fun z => by simp [LS, Matrix.mul_apply]]
    exact h2_analyticAt_sum _ _ _ fun k _ => ((hLRefPath_ana i k p.1 trivial).comp analyticAt_fst).mul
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
    h2_analyticAt_prod analyticAt_fst (h2_ana_snd_fst p)
  have hSPath_ana : AnalyticOnNhd ℂ (fun p : ℂ × E × H2ContactPt => h2WeightedLeading (lamS p.1 p.2.1) (LS p.1 p.2.1) p.2.2) (Metric.ball (1 / 2 : ℂ) 1 ×ˢ Ω_2 ×ˢ Set.univ) := fun p hp =>
    h2_weightedLeading_ana_at
      (AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.1)) (hlamS_ana (p.1, p.2.1) ⟨hp.1, hp.2.1⟩) (hproj12 p))
      (fun i j => AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.1)) (hLS_ana i j (p.1, p.2.1) ⟨hp.1, hp.2.1⟩) (hproj12 p))
      (h2_ana_snd_snd p)
  have hSInvPath_ana : AnalyticOnNhd ℂ (fun p : ℂ × E × H2ContactPt => h2WeightedLeading (lamS p.1 p.2.1)⁻¹ (LS p.1 p.2.1)⁻¹ p.2.2) (Metric.ball (1 / 2 : ℂ) 1 ×ˢ Ω_2 ×ˢ Set.univ) := fun p hp => by
    rcases hFac.2.1 _ _ (hLS_csp p.1 hp.1 p.2.1 hp.2.1) with ⟨_, _, _, _, _, hLdet, _, _⟩
    exact h2_weightedLeading_ana_at
      ((AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.1)) (hlamS_ana (p.1, p.2.1) ⟨hp.1, hp.2.1⟩) (hproj12 p)).inv (hLS_csp p.1 hp.1 p.2.1 hp.2.1).1)
      (h2_mat_inv_analytic (fun a b => AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.1)) (hLS_ana a b (p.1, p.2.1) ⟨hp.1, hp.2.1⟩) (hproj12 p)) hLdet.ne_zero)
      (h2_ana_snd_snd p)
  obtain ⟨Ω_3, r_init, hOΩ3, hμ03, hΩ32, hr_init, _, hr_init_W, hSInv_maps⟩ := h2_tube_shrink Metric.isOpen_ball hOΩ2 hμ02 (by norm_num) hK78 hRW.1 hRW.1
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
    Prod.ext (by simp [h2WeightedLeading, h2LeadingQuad]) (by simp [h2WeightedLeading, h2_fromSymp_toSymp])
  refine ⟨ha_ana, haInv_ana, Ω_3, r_init, φ_tot, ψ_tot, c_tot, hOΩ3, hμ03, fun μ hμ => hΩ1_sub (hΩ32 hμ).2, hr_init,
    fun p hp => h2_weightedLeading_ana_at
      (AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.1)) (hlamS_ana (p.1, p.2.1) ⟨hB78_sub hp.1, hΩ32 hp.2.1⟩) (hproj12 p))
      (fun i j => AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.1)) (hLS_ana i j (p.1, p.2.1) ⟨hB78_sub hp.1, hΩ32 hp.2.1⟩) (hproj12 p))
      (hRW.2.2 p ⟨hB12_sub (hB78_sub hp.1), hΩ32 hp.2.1, Metric.ball_subset_ball hr_init_W hp.2.2⟩),
    fun p hp => AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.1, h2WeightedLeading (lamS z.1 z.2.1)⁻¹ (LS z.1 z.2.1)⁻¹ z.2.2))
      (hRInvW.2.2 _ ⟨hB12_sub (hB78_sub hp.1), hΩ32 hp.2.1, (hSInv_maps p.1 (Metric.ball_subset_closedBall hp.1) p.2.1 hp.2.1 p.2.2 hp.2.2).2⟩)
      (h2_analyticAt_prod analyticAt_fst (h2_analyticAt_prod (h2_ana_snd_fst _) (hSInvPath_ana p ⟨hB78_sub hp.1, hΩ32 hp.2.1, trivial⟩))),
    fun p hp => by
      have hdil_mem := hRW.2.1 p ⟨hB12_sub (hB78_sub hp.1), hΩ32 hp.2.1, Metric.ball_subset_ball hr_init_W hp.2.2⟩
      have h1 : AnalyticAt ℂ (fun z : ℂ × E × H2ContactPt => lamS z.1 z.2.1) p :=
        AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.1)) (hlamS_ana (p.1, p.2.1) ⟨hB78_sub hp.1, hΩ32 hp.2.1⟩) (hproj12 p)
      have h2 : AnalyticAt ℂ (fun z : ℂ × E × H2ContactPt => (c z.2.1 0)⁻¹) p :=
        (AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => z.2.1) (hc0_ana p.2.1 (hΩ1_sub (hΩ32 hp.2.1).2)) (h2_ana_snd_fst p)).inv (hΩ32 hp.2.1).2.1.2
      have h3 : AnalyticAt ℂ (fun z : ℂ × E × H2ContactPt => c z.2.1 (h2WeightDil z.1 z.2.2)) p :=
        AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.2.1, h2WeightDil z.1 z.2.2))
          (hc_ana (p.2.1, h2WeightDil p.1 p.2.2) ⟨hΩ1_sub (hΩ32 hp.2.1).2, (hΩ2_prop p.2.1 (hΩ32 hp.2.1) _ hdil_mem).2.1⟩)
          (h2_analyticAt_prod (h2_ana_snd_fst p)
            (AnalyticAt.comp (f := fun z : ℂ × E × H2ContactPt => (z.1, z.2.2)) (h2_weightDil_ana p.1 p.2.2) (h2_analyticAt_prod analyticAt_fst (h2_ana_snd_snd p))))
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
    · obtain ⟨Dt, hDt⟩ := h2_weightDil_lin t; obtain ⟨Dti, hDti⟩ := h2_weightDil_lin t⁻¹
      have hfun : (fun y => h2WeightedPath (R μ) t y) = fun y => Dti (R μ (Dt y)) := funext fun y => by simp [h2WeightedPath, ht0, hDt, hDti]
      have hdil_mem := hRW.2.1 (t, μ, x) ⟨hB12_sub (hB78_sub ht), hΩ32 hμ, Metric.ball_subset_ball hr_init_W hx⟩
      have hR_at : AnalyticAt ℂ (R μ) (Dt x) := by rw [hDt]; exact AnalyticAt.comp (f := fun z : H2ContactPt => (μ, z)) (hR_ana2 (μ, h2WeightDil t x) ⟨hΩ32 hμ, hdil_mem⟩) (h2_analyticAt_prod analyticAt_const analyticAt_id)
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
      (h2_analyticAt_prod analyticAt_const (h2_analyticAt_prod analyticAt_const analyticAt_id))).differentiableAt.hasFDerivAt
  have hSt_at : HasFDerivAt (h2WeightedLeading (lamS t μ) (LS t μ))
      (fderiv ℂ (h2WeightedLeading (lamS t μ) (LS t μ)) (h2WeightedPath (R μ) t x)) (h2WeightedPath (R μ) t x) :=
    (h2_weightedLeading_ana_at (lam := fun _ => lamS t μ) (L := fun _ => LS t μ)
      analyticAt_const (fun _ _ => analyticAt_const) analyticAt_id).differentiableAt.hasFDerivAt
  have hcomp_fd : fderiv ℂ (φ_tot t μ) x =
      (fderiv ℂ (h2WeightedLeading (lamS t μ) (LS t μ)) (h2WeightedPath (R μ) t x)).comp
        (fderiv ℂ (fun y : H2ContactPt => h2WeightedPath (R μ) t y) x) :=
    (hSt_at.comp x hRt_at).fderiv
  rcases hFac.2.1 _ _ (hLS_csp t (hB78_sub ht) μ (hΩ32 hμ)) with ⟨_, _, _, _, hS_cont, _, _, _⟩
  rw [hcomp_fd, ContinuousLinearMap.comp_apply]
  dsimp only [φ_tot, c_tot]
  rw [hS_cont _ _, hR_cont]; ring

private lemma h2_transOp_fam {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω' : Set E} {U_in U_out : Set F1PhasePt} {m : ℤ} {b : E → H2ContactPt} {P : E → F1ZSym}
    (hOΩ' : IsOpen Ω') (hb : AnalyticOnNhd ℂ b Ω') (hOout : IsOpen U_out) (hCout : f1IsConic U_out)
    (hmaps : ∀ μ ∈ Ω', ∀ q ∈ U_out, h2ContactTransPhase (b μ) q ∈ U_in) (hP : h2FamilyIsAnalytic m Ω' U_in P) :
    h2FamilyIsAnalytic m Ω' U_out (fun μ => h2ContactTransOpLift (b μ) (P μ)) := by
  have hphase_ana : AnalyticOnNhd ℂ (fun p : E × F1PhasePt => h2ContactTransPhase (b p.1) p.2) (Ω' ×ˢ U_out) :=
    fun p hp => h2_contactTransPhase_ana_at ((hb p.1 hp.1).comp analyticAt_fst) analyticAt_snd
  refine ⟨⟨hOΩ', hOout, hCout, fun μ hμ d hd q hq => hP.1.2.2.2.1 μ hμ d hd _ (hmaps μ hμ q hq),
    fun r => ⟨fun p hp => AnalyticAt.comp (f := fun z : E × F1PhasePt => (z.1, h2ContactTransPhase (b z.1) z.2))
        ((hP.1.2.2.2.2 r).1 (p.1, h2ContactTransPhase (b p.1) p.2) ⟨hp.1, hmaps p.1 hp.1 p.2 hp.2⟩)
        (h2_analyticAt_prod analyticAt_fst (hphase_ana p hp)),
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

private lemma h2_transOp_sub_map (hFac : T_h_2_contact_factor_v1) {U_in U_out : Set F1PhasePt} (b : H2ContactPt)
    (hOin : IsOpen U_in) (hCin : f1IsConic U_in) (hSin : U_in ⊆ f1ConicSector)
    (hOout : IsOpen U_out) (hCout : f1IsConic U_out) (hmaps : ∀ q ∈ U_out, h2ContactTransPhase b q ∈ U_in) :
    f1IsLocalOpMap U_in U_out (h2ContactTransOpLift b) (fun f q => f (h2ContactTransPhase b q)) := by
  have hm := ((hFac.1 b).2.2.2.2.2 U_in hOin hCin hSin).2.2.2.1
  exact ⟨fun P Q hPQ d q hq => hm.1 P Q hPQ d q (hmaps q hq), fun d q hq => hm.2.1 d q (hmaps q hq),
    fun P Q d q hq => hm.2.2.1 P Q d q (hmaps q hq), fun c P d q hq => hm.2.2.2.1 c P d q (hmaps q hq),
    fun m P hP => let ha := (hm.2.2.2.2.1 m P hP).1
      ⟨⟨fun d hd q hq => ha.1 d hd q (hmaps q hq), hOout, hCout,
        fun r => ⟨fun q hq => (ha.2.2.2.1 r).1 q (hmaps q hq), fun q hq c hc => (ha.2.2.2.1 r).2 q (hmaps q hq) c hc⟩,
        fun K hK hKsub => ha.2.2.2.2 K hK (hKsub.trans hmaps)⟩, fun q hq => (hm.2.2.2.2.1 m P hP).2 q (hmaps q hq)⟩,
    fun m n P Q hP hQ d q hq => hm.2.2.2.2.2.1 m n P Q hP hQ d q (hmaps q hq),
    fun m P hP d q hq => hm.2.2.2.2.2.2 m P hP d q (hmaps q hq)⟩

private lemma h2_localOpMap_comp {U1 U2 U3 : Set F1PhasePt}
    {g1 g2 : F1ZSym → F1ZSym} {E1 E2 E3 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hg1 : f1IsLocalOpMap U1 U2 g1 E1) (hg2 : f1IsLocalOpMap U2 U3 g2 E2)
    (hE : ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U1 P → ∀ q ∈ U3,
      E2 (f1Principal m (g1 P)) q = E3 (f1Principal m P) q) :
    f1IsLocalOpMap U1 U3 (fun P => g2 (g1 P)) E3 :=
  ⟨fun P Q hPQ => hg2.1 _ _ (hg1.1 P Q hPQ),
   fun d q hq => (hg2.1 _ _ hg1.2.1 d q hq).trans (hg2.2.1 d q hq),
   fun P Q d q hq => (hg2.1 _ _ (hg1.2.2.1 P Q) d q hq).trans (hg2.2.2.1 _ _ d q hq),
   fun c P d q hq => (hg2.1 _ _ (hg1.2.2.2.1 c P) d q hq).trans (hg2.2.2.2.1 c _ d q hq),
   fun m P hP => ⟨(hg2.2.2.2.2.1 m _ (hg1.2.2.2.2.1 m P hP).1).1,
     fun q hq => ((hg2.2.2.2.2.1 m _ (hg1.2.2.2.2.1 m P hP).1).2 q hq).trans (hE m P hP q hq)⟩,
   fun m n P Q hP hQ d q hq =>
     (hg2.1 _ _ (hg1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
       (hg2.2.2.2.2.2.1 m n _ _ (hg1.2.2.2.2.1 m P hP).1 (hg1.2.2.2.2.1 n Q hQ).1 d q hq),
   fun m P hP d q hq =>
     (hg2.1 _ _ (hg1.2.2.2.2.2.2 m P hP) d q hq).trans
       (hg2.2.2.2.2.2.2 m _ (hg1.2.2.2.2.1 m P hP).1 d q hq)⟩

private lemma h2_contactTrans_norm_bound {b b0 x : H2ContactPt} {r : ℝ}
    (hr : 0 < r) (hb : ‖b - b0‖ < 1) (hx : ‖x‖ < r) :
    ‖h2ContactTrans b x - b0‖ < (1 + 2 * (‖b0‖ + 1)) * r + 2 := by
  have hr_src : 0 < (1 + 2 * (‖b0‖ + 1)) * r + 2 := by positivity
  have hb_norm : ‖b‖ ≤ ‖b0‖ + 1 := by
    have h1 : ‖b‖ ≤ ‖b - b0‖ + ‖b0‖ := by simpa [sub_add_cancel] using norm_add_le (b - b0) b0
    linarith only [h1, hb]
  have hax1 : ‖b.1 - b0.1‖ ≤ ‖b - b0‖ := norm_fst_le (b - b0)
  have haxq : ∀ i : Fin 2, ‖b.2.1 i - b0.2.1 i‖ ≤ ‖b - b0‖ := fun i =>
    (norm_le_pi_norm (b.2.1 - b0.2.1) i).trans ((norm_fst_le (b.2 - b0.2)).trans (norm_snd_le (b - b0)))
  have haxp : ∀ i : Fin 2, ‖b.2.2 i - b0.2.2 i‖ ≤ ‖b - b0‖ := fun i =>
    (norm_le_pi_norm (b.2.2 - b0.2.2) i).trans ((norm_snd_le (b.2 - b0.2)).trans (norm_snd_le (b - b0)))
  have hap : ∀ i : Fin 2, ‖b.2.2 i‖ ≤ ‖b‖ := fun i =>
    (norm_le_pi_norm b.2.2 i).trans ((norm_snd_le b.2).trans (norm_snd_le b))
  have hx1 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  have hxq : ∀ i : Fin 2, ‖x.2.1 i‖ ≤ ‖x‖ := fun i =>
    (norm_le_pi_norm x.2.1 i).trans ((norm_fst_le x.2).trans (norm_snd_le x))
  have hxp : ∀ i : Fin 2, ‖x.2.2 i‖ ≤ ‖x‖ := fun i =>
    (norm_le_pi_norm x.2.2 i).trans ((norm_snd_le x.2).trans (norm_snd_le x))
  have hpos : 0 ≤ (‖b0‖ + 1) * r := by positivity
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
    have hm0 := mul_le_mul ((hap 0).trans hb_norm) ((hxq 0).trans hx.le) (norm_nonneg _) (by positivity)
    have hm1 := mul_le_mul ((hap 1).trans hb_norm) ((hxq 1).trans hx.le) (norm_nonneg _) (by positivity)
    linarith only [htri, hx1, hx, hax1, hb, hm0, hm1]
  · rw [pi_norm_lt_iff hr_src]; intro i
    change ‖x.2.1 i + b.2.1 i - b0.2.1 i‖ < _
    rw [show x.2.1 i + b.2.1 i - b0.2.1 i = x.2.1 i + (b.2.1 i - b0.2.1 i) by ring]
    have h1 := norm_add_le (x.2.1 i) (b.2.1 i - b0.2.1 i)
    linarith only [h1, hxq i, hx, haxq i, hb, hpos]
  · rw [pi_norm_lt_iff hr_src]; intro i
    change ‖x.2.2 i + b.2.2 i - b0.2.2 i‖ < _
    rw [show x.2.2 i + b.2.2 i - b0.2.2 i = x.2.2 i + (b.2.2 i - b0.2.2 i) by ring]
    have h1 := norm_add_le (x.2.2 i) (b.2.2 i - b0.2.2 i)
    linarith only [h1, hxp i, hx, haxp i, hb, hpos]

private lemma h2_contactTransPhase_pi (b : H2ContactPt) {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    h2ContactTransPhase b q ∈ f1ConicSector ∧
    p9ToH2Pt (f1PhaseToContact (h2ContactTransPhase b q)) = h2ContactTrans b (p9ToH2Pt (f1PhaseToContact q)) := by
  have hpm := h2_contactSymplect_pi (h2ContactTrans b) (fun _ => 1) hq one_ne_zero
  rw [h2_contactTransPhase_eq_symplect b hq]
  exact ⟨hpm.1, hpm.2.1⟩

private lemma h2_contactTrans_small_bound {b b0 x : H2ContactPt} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hb : ‖b - b0‖ < δ) (hx : ‖x‖ < r) :
    ‖h2ContactTrans b x - b0‖ < (1 + 2 * ‖b0‖) * r + (1 + 2 * r) * δ := by
  have hbound_pos : 0 < (1 + 2 * ‖b0‖) * r + (1 + 2 * r) * δ := by
    have := norm_nonneg b0; nlinarith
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

private lemma h2_contactTrans_inv_small_bound {c c0 b0 x : H2ContactPt} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (h0 : h2ContactTrans c0 b0 = 0)
    (hc : ‖c - c0‖ < δ) (hx : ‖x - b0‖ < r) :
    ‖h2ContactTrans c x‖ < (1 + 2 * ‖c0‖) * r + (1 + 2 * ‖b0‖ + 2 * r) * δ := by
  have hc0_nn : 0 ≤ ‖c0‖ := norm_nonneg c0
  have hb0_nn : 0 ≤ ‖b0‖ := norm_nonneg b0
  have hbound_pos : 0 < (1 + 2 * ‖c0‖) * r + (1 + 2 * ‖b0‖ + 2 * r) * δ := by nlinarith
  have h01 : b0.1 + c0.1 - (c0.2.2 0 * b0.2.1 0 + c0.2.2 1 * b0.2.1 1) = 0 :=
    congrArg Prod.fst h0
  have h0q : ∀ i : Fin 2, b0.2.1 i + c0.2.1 i = 0 := fun i =>
    congrFun (congrArg (fun p : H2ContactPt => p.2.1) h0) i
  have h0p : ∀ i : Fin 2, b0.2.2 i + c0.2.2 i = 0 := fun i =>
    congrFun (congrArg (fun p : H2ContactPt => p.2.2) h0) i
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
         ((c.2.2 0 - c0.2.2 0) * x.2.1 0 + (c.2.2 1 - c0.2.2 1) * x.2.1 1)) := by
      linear_combination h01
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
      simp only [norm_mul] at h4 h5
      linarith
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

private lemma h2_part3a_trans_maps
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω_μ Ω_q : Set E} {μ0 : E} {r_src_q r_rev_q : ℝ}
    {a aInv : E → H2ContactPt}
    (hOΩq : IsOpen Ω_q) (hμ0 : μ0 ∈ Ω_μ) (hμ0q : μ0 ∈ Ω_q)
    (hrrq_pos : 0 < r_rev_q) (hrrq_le : r_rev_q ≤ r_src_q)
    (ha_ana : AnalyticOnNhd ℂ a Ω_μ)
    (haInv_ana : AnalyticOnNhd ℂ aInv Ω_μ)
    (hTinv0 : h2ContactTrans (aInv μ0) (a μ0) = 0) :
    let K_inv : ℝ := 1 + 2 * ‖aInv μ0‖
    let K_fwd : ℝ := 1 + 2 * ‖a μ0‖
    let c_shrink : ℝ := 1 / (4 * K_inv * K_fwd)
    ∃ (Ω' : Set E) (r_src r_rev : ℝ),
      IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω_q ∧ 0 < r_src ∧ 0 < r_rev ∧ r_rev ≤ r_src ∧
      (∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 r_src_q, h2ContactTransPhase (a μ) q ∈ h2ConicTube (a μ0) r_src) ∧
      (∀ μ ∈ Ω', ∀ q ∈ h2ConicTube 0 (c_shrink * r_rev_q), h2ContactTransPhase (a μ) q ∈ h2ConicTube (a μ0) r_rev) ∧
      (∀ μ ∈ Ω', ∀ q ∈ h2ConicTube (a μ0) r_rev, h2ContactTransPhase (aInv μ) q ∈ h2ConicTube 0 r_rev_q) := by
  intro K_inv K_fwd c_shrink
  have hKinv_ge1 : 1 ≤ K_inv := by dsimp only [K_inv]; linarith [norm_nonneg (aInv μ0)]
  have hKfwd_ge1 : 1 ≤ K_fwd := by dsimp only [K_fwd]; linarith [norm_nonneg (a μ0)]
  have hrsq_pos : 0 < r_src_q := hrrq_pos.trans_le hrrq_le
  let r_src : ℝ := (1 + 2 * (‖a μ0‖ + 1)) * r_src_q + 2
  have hr_src_pos : 0 < r_src := by positivity
  let r_rev : ℝ := r_rev_q / (2 * K_inv)
  have hr_rev_pos : 0 < r_rev := div_pos hrrq_pos (by linarith)
  have hr_rev_le : r_rev ≤ r_src := by
    have h1 : r_rev ≤ r_rev_q := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * K_inv)]; nlinarith
    have h2 : r_src_q ≤ r_src := by dsimp only [r_src]; nlinarith [norm_nonneg (a μ0)]
    linarith
  let r_rev_in : ℝ := c_shrink * r_rev_q
  have hr_rev_in_pos : 0 < r_rev_in := by dsimp only [r_rev_in, c_shrink]; positivity
  let δ_a : ℝ := min 1 (r_rev / (2 * (1 + 2 * r_rev_in)))
  have hδa_pos : 0 < δ_a := lt_min zero_lt_one (div_pos hr_rev_pos (by linarith))
  let δ_inv : ℝ := r_rev_q / (2 * (1 + 2 * ‖a μ0‖ + 2 * r_rev))
  have hδinv_pos : 0 < δ_inv := div_pos hrrq_pos (by linarith [norm_nonneg (a μ0)])
  obtain ⟨η1, hη1_pos, hη1⟩ := Metric.continuousAt_iff.mp (ha_ana μ0 hμ0).continuousAt δ_a hδa_pos
  obtain ⟨η2, hη2_pos, hη2⟩ := Metric.continuousAt_iff.mp (haInv_ana μ0 hμ0).continuousAt δ_inv hδinv_pos
  let η : ℝ := min η1 η2
  have hη_pos : 0 < η := lt_min hη1_pos hη2_pos
  let Ω' : Set E := Metric.ball μ0 η ∩ Ω_q
  refine ⟨Ω', r_src, r_rev, Metric.isOpen_ball.inter hOΩq, ⟨Metric.mem_ball_self hη_pos, hμ0q⟩,
    Set.inter_subset_right, hr_src_pos, hr_rev_pos, hr_rev_le, ?_, ?_, ?_⟩
  · intro μ hμ q hq
    have ha_bd : ‖a μ - a μ0‖ < 1 := by
      have h1 : dist (a μ) (a μ0) < δ_a := hη1 (lt_of_lt_of_le (Metric.mem_ball.mp hμ.1) (min_le_left _ _))
      rw [dist_eq_norm] at h1
      exact lt_of_lt_of_le h1 (min_le_left _ _)
    have hpm := h2_contactTransPhase_pi (a μ) hq.1
    refine ⟨hpm.1, ?_⟩
    show ‖p9ToH2Pt (f1PhaseToContact (h2ContactTransPhase (a μ) q)) - a μ0‖ < r_src
    rw [hpm.2]
    exact h2_contactTrans_norm_bound hrsq_pos ha_bd (by simpa only [sub_zero] using hq.2)
  · intro μ hμ q hq
    have ha_bd : ‖a μ - a μ0‖ < δ_a := by
      rw [← dist_eq_norm]
      exact hη1 (lt_of_lt_of_le (Metric.mem_ball.mp hμ.1) (min_le_left _ _))
    have hpm := h2_contactTransPhase_pi (a μ) hq.1
    refine ⟨hpm.1, ?_⟩
    show ‖p9ToH2Pt (f1PhaseToContact (h2ContactTransPhase (a μ) q)) - a μ0‖ < r_rev
    rw [hpm.2]
    have hbd := h2_contactTrans_small_bound hr_rev_in_pos hδa_pos.le ha_bd (by simpa only [sub_zero] using hq.2)
    have h1 : (1 + 2 * ‖a μ0‖) * r_rev_in = r_rev / 2 := by
      dsimp only [r_rev_in, c_shrink, r_rev, K_inv, K_fwd]
      have hne1 : 1 + 2 * ‖aInv μ0‖ ≠ 0 := by linarith [norm_nonneg (aInv μ0)]
      have hne2 : 1 + 2 * ‖a μ0‖ ≠ 0 := by linarith [norm_nonneg (a μ0)]
      field_simp [hne1, hne2]; ring
    have h2 : (1 + 2 * r_rev_in) * δ_a ≤ r_rev / 2 := by
      have hle : δ_a ≤ r_rev / (2 * (1 + 2 * r_rev_in)) := min_le_right _ _
      have hm := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ 1 + 2 * r_rev_in)
      have hne : 1 + 2 * r_rev_in ≠ 0 := by linarith
      have heq : (1 + 2 * r_rev_in) * (r_rev / (2 * (1 + 2 * r_rev_in))) = r_rev / 2 := by
        field_simp [hne]
      linarith
    linarith
  · intro μ hμ q hq
    have hc_bd : ‖aInv μ - aInv μ0‖ < δ_inv := by
      rw [← dist_eq_norm]
      exact hη2 (lt_of_lt_of_le (Metric.mem_ball.mp hμ.1) (min_le_right _ _))
    have hpm := h2_contactTransPhase_pi (aInv μ) hq.1
    refine ⟨hpm.1, ?_⟩
    show ‖p9ToH2Pt (f1PhaseToContact (h2ContactTransPhase (aInv μ) q)) - 0‖ < r_rev_q
    rw [hpm.2, sub_zero]
    have hbd := h2_contactTrans_inv_small_bound hr_rev_pos hδinv_pos.le hTinv0 hc_bd hq.2
    have h1 : (1 + 2 * ‖aInv μ0‖) * r_rev = r_rev_q / 2 := by
      dsimp only [r_rev, K_inv]
      have hne : 1 + 2 * ‖aInv μ0‖ ≠ 0 := by linarith [norm_nonneg (aInv μ0)]
      field_simp [hne]
    have h2 : (1 + 2 * ‖a μ0‖ + 2 * r_rev) * δ_inv = r_rev_q / 2 := by
      dsimp only [δ_inv]
      have hne : 1 + 2 * ‖a μ0‖ + 2 * r_rev ≠ 0 := by linarith [norm_nonneg (a μ0)]
      field_simp [hne]
    linarith

private lemma h2_part3a (hF1 : T_f_1_local_model_and_finite_descent_v1) (hFac : T_h_2_contact_factor_v1) :
    H2QuantTransportContract →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Ω_μ : Set E) (μ0 : E) (r0 : ℝ) (Phi PhiInv : E → H2ContactPt → H2ContactPt) (c : E → H2ContactPt → ℂ),
      IsOpen Ω_μ → μ0 ∈ Ω_μ → 0 < r0 →
      AnalyticOnNhd ℂ (fun p : E × H2ContactPt => Phi p.1 p.2) (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0) →
      AnalyticOnNhd ℂ (fun p : E × H2ContactPt => PhiInv p.1 p.2) (Ω_μ ×ˢ Metric.ball (Phi μ0 0) r0) →
      AnalyticOnNhd ℂ (fun p : E × H2ContactPt => c p.1 p.2) (Ω_μ ×ˢ Metric.ball (0 : H2ContactPt) r0) →
      c μ0 0 ≠ 0 →
      (∀ μ ∈ Ω_μ, ∀ x ∈ Metric.ball (0 : H2ContactPt) r0, ∀ v : H2ContactPt,
        h2Alpha (Phi μ x) (fderiv ℂ (Phi μ) x v) = c μ x * h2Alpha x v) →
      (∀ᶠ p : E × H2ContactPt in 𝓝 (μ0, (0 : H2ContactPt)), PhiInv p.1 (Phi p.1 p.2) = p.2) →
      (∀ᶠ p : E × H2ContactPt in 𝓝 (μ0, Phi μ0 0), Phi p.1 (PhiInv p.1 p.2) = p.2) →
      ∃ (Ω' : Set E) (r_src r_tgt r_rev r_inv : ℝ) (k kInv : E → F1ZSym → F1ZSym),
        IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω_μ ∧ 0 < r_rev ∧ r_rev ≤ r_src ∧ 0 < r_inv ∧ r_inv ≤ r_tgt ∧
        let U_src := h2ConicTube (Phi μ0 0) r_src
        let U_tgt := h2ConicTube 0 r_tgt
        let U_rev := h2ConicTube (Phi μ0 0) r_rev
        let U_inv := h2ConicTube 0 r_inv
        let E_cl : E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun μ f q =>
          f (f1ContactSymplect (fun y => h2ToP9Pt (Phi μ (p9ToH2Pt y))) (fun y => c μ (p9ToH2Pt y)) q)
        let EInv_cl : E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun μ f q =>
          f (f1ContactSymplect (fun y => h2ToP9Pt (PhiInv μ (p9ToH2Pt y))) (fun y => (c μ (PhiInv μ (p9ToH2Pt y)))⁻¹) q)
        (∀ μ ∈ Ω', f1IsLocalOpMap U_src U_tgt (k μ) (E_cl μ)) ∧
        (∀ μ ∈ Ω', f1IsLocalOpMap U_rev U_inv (k μ) (E_cl μ)) ∧
        (∀ μ ∈ Ω', f1IsLocalOpMap U_tgt U_rev (kInv μ) (EInv_cl μ)) ∧
        (∀ (m : ℤ) (P : E → F1ZSym), h2FamilyIsAnalytic m Ω' U_src P → h2FamilyIsAnalytic m Ω' U_tgt (fun μ => k μ (P μ))) ∧
        (∀ (m : ℤ) (P : E → F1ZSym), h2FamilyIsAnalytic m Ω' U_rev P → h2FamilyIsAnalytic m Ω' U_inv (fun μ => k μ (P μ))) ∧
        (∀ (m : ℤ) (P : E → F1ZSym), h2FamilyIsAnalytic m Ω' U_tgt P → h2FamilyIsAnalytic m Ω' U_rev (fun μ => kInv μ (P μ))) ∧
        (∀ μ ∈ Ω', ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_src P → f1ZEqOn U_rev (kInv μ (k μ P)) P) ∧
        (∀ μ ∈ Ω', ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_tgt P → f1ZEqOn U_inv (k μ (kInv μ P)) P) := by
  intro hQ E _ _ _ Ω_μ μ0 r0 Phi PhiInv c hOΩ hμ0 hr0 hPhi_ana hPhiInv_ana hc_ana hc0 hPhi_cont hInvL hInvR
  let a : E → H2ContactPt := fun μ => Phi μ 0
  let aInv : E → H2ContactPt := fun μ =>
    (-(a μ).1 - ((a μ).2.2 0 * (a μ).2.1 0 + (a μ).2.2 1 * (a μ).2.1 1), fun i => -(a μ).2.1 i, fun i => -(a μ).2.2 i)
  let K_inv : ℝ := 1 + 2 * ‖aInv μ0‖
  let K_fwd : ℝ := 1 + 2 * ‖a μ0‖
  let c_shrink : ℝ := 1 / (4 * K_inv * K_fwd)
  have hc_pos : 0 < c_shrink := by
    dsimp only [c_shrink, K_inv, K_fwd]
    have := norm_nonneg (aInv μ0); have := norm_nonneg (a μ0); positivity
  have hc_le1 : c_shrink ≤ 1 := by
    dsimp only [c_shrink, K_inv, K_fwd]
    have h1 : 1 ≤ 1 + 2 * ‖aInv μ0‖ := by linarith [norm_nonneg (aInv μ0)]
    have h2 : 1 ≤ 1 + 2 * ‖a μ0‖ := by linarith [norm_nonneg (a μ0)]
    rw [div_le_one (by positivity)]; nlinarith
  obtain ⟨ha_ana, haInv_ana, Ω_3, r_init, φ_tot, ψ_tot, c_tot, hOΩ3, hμ03, hΩ3_sub, hr_init,
      hφ_ana, hψ_ana, hc_tot_ana, hc_tot_ne, hφ_fix0, hψ_fix0, hφ0, hψ0, hinv, hφ_cont, h1_ids⟩ :=
    h2_part3a_build_path hFac hOΩ hμ0 hr0 hPhi_ana hPhiInv_ana hc_ana hc0 hPhi_cont hInvL hInvR
  obtain ⟨Ω_q, r_src_q, r_tgt_q, r_rev_q, r_inv_q, k_tot, kInv_tot,
      hOΩq, hμ0q, hΩq3, hrrq_pos, hrrq_le, hrsq_le, hriq_pos, hriq_le, hrtq_le,
      hk_tot_map, hk_tot_map_in, hkInv_tot_map, hk_tot_fam, hk_tot_fam_in, hkInv_tot_fam, hk_tot_L, hk_tot_R⟩ :=
    h2_quantize_contactPath hF1 hQ hOΩ3 hμ03 hr_init hc_pos hc_le1 hφ_ana hψ_ana hc_tot_ana hc_tot_ne hφ_fix0 hψ_fix0 hφ0 hψ0 hinv hφ_cont
  obtain ⟨Ω', r_src, r_rev, hOΩ', hμ0', hΩ'q, _, hr_rev_pos, hr_rev_le, hT_fwd_maps, hT_fwd_in_maps, hT_rev_maps⟩ :=
    h2_part3a_trans_maps (a := a) (aInv := aInv) hOΩq hμ0 hμ0q hrrq_pos hrrq_le ha_ana haInv_ana
      (by have h1 := ((hFac.1 (a μ0)).2.1 0).1; rw [(hFac.1 (a μ0)).1] at h1; exact h1)
  have hΩ'_sub : Ω' ⊆ Ω_μ := hΩ'q.trans (hΩq3.trans hΩ3_sub)
  let k : E → F1ZSym → F1ZSym := fun μ P => k_tot μ (h2ContactTransOpLift (a μ) P)
  let kInv : E → F1ZSym → F1ZSym := fun μ Q => h2ContactTransOpLift (aInv μ) (kInv_tot μ Q)
  have hb_src := h2_conicTube_basics (Phi μ0 0) r_src; have hb_rev := h2_conicTube_basics (Phi μ0 0) r_rev
  have hb_srcq := h2_conicTube_basics 0 r_src_q; have hb_revq := h2_conicTube_basics 0 r_rev_q
  have hb_revq_in := h2_conicTube_basics 0 (c_shrink * r_rev_q)
  refine ⟨Ω', r_src, r_tgt_q, r_rev, r_inv_q, k, kInv, hOΩ', hμ0', hΩ'_sub, hr_rev_pos, hr_rev_le, hriq_pos, hriq_le,
    fun μ hμ => h2_localOpMap_comp
      (h2_transOp_sub_map hFac (a μ) hb_src.1 hb_src.2.1 hb_src.2.2 hb_srcq.1 hb_srcq.2.1 (hT_fwd_maps μ hμ))
      (hk_tot_map μ (hΩ'q hμ)) fun m P _ q hq => by
        have h1_c := hc_tot_ne 1 (by simp only [Metric.mem_ball, dist_eq_norm]; rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by ring]; norm_num)
          μ (hΩq3 (hΩ'q hμ)) (p9ToH2Pt (f1PhaseToContact q)) (Metric.ball_subset_ball (hrtq_le.trans hrsq_le) (by simpa [Metric.mem_ball, dist_zero_right] using hq.2))
        have hpm := h2_contactSymplect_pi (φ_tot 1 μ) (c_tot 1 μ) hq.1 h1_c
        change f1Principal m P (h2ContactTransPhase (a μ) (f1ContactSymplect (fun y => h2ToP9Pt (φ_tot 1 μ (p9ToH2Pt y))) (fun y => c_tot 1 μ (p9ToH2Pt y)) q)) = _
        rw [h2_contactTransPhase_eq_symplect (a μ) hpm.1, h2_contactSymplect_comp (h2ContactTrans (a μ)) (φ_tot 1 μ) (fun _ => 1) (c_tot 1 μ) hq.1 h1_c]
        congr 1; simp only [f1ContactSymplect, one_mul, a, (h1_ids μ (hΩq3 (hΩ'q hμ))).1, (h1_ids μ (hΩq3 (hΩ'q hμ))).2.2],
    fun μ hμ => h2_localOpMap_comp
      (h2_transOp_sub_map hFac (a μ) hb_rev.1 hb_rev.2.1 hb_rev.2.2 hb_revq_in.1 hb_revq_in.2.1 (hT_fwd_in_maps μ hμ))
      (hk_tot_map_in μ (hΩ'q hμ)) fun m P _ q hq => by
        have h1_c := hc_tot_ne 1 (by simp only [Metric.mem_ball, dist_eq_norm]; rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by ring]; norm_num)
          μ (hΩq3 (hΩ'q hμ)) (p9ToH2Pt (f1PhaseToContact q)) (Metric.ball_subset_ball ((hriq_le.trans hrtq_le).trans hrsq_le) (by simpa [Metric.mem_ball, dist_zero_right] using hq.2))
        have hpm := h2_contactSymplect_pi (φ_tot 1 μ) (c_tot 1 μ) hq.1 h1_c
        change f1Principal m P (h2ContactTransPhase (a μ) (f1ContactSymplect (fun y => h2ToP9Pt (φ_tot 1 μ (p9ToH2Pt y))) (fun y => c_tot 1 μ (p9ToH2Pt y)) q)) = _
        rw [h2_contactTransPhase_eq_symplect (a μ) hpm.1, h2_contactSymplect_comp (h2ContactTrans (a μ)) (φ_tot 1 μ) (fun _ => 1) (c_tot 1 μ) hq.1 h1_c]
        congr 1; simp only [f1ContactSymplect, one_mul, a, (h1_ids μ (hΩq3 (hΩ'q hμ))).1, (h1_ids μ (hΩq3 (hΩ'q hμ))).2.2],
    fun μ hμ => h2_localOpMap_comp
      (hkInv_tot_map μ (hΩ'q hμ))
      (h2_transOp_sub_map hFac (aInv μ) hb_revq.1 hb_revq.2.1 hb_revq.2.2 hb_rev.1 hb_rev.2.1 (hT_rev_maps μ hμ))
      fun m P hP q hq => by
        have hq' : h2ContactTransPhase (aInv μ) q ∈ h2ConicTube 0 r_rev_q := hT_rev_maps μ hμ q hq
        rw [((hkInv_tot_map μ (hΩ'q hμ)).2.2.2.2.1 m P hP).2 _ hq']
        dsimp only
        rw [h2_contactTransPhase_eq_symplect (aInv μ) hq.1,
          h2_contactSymplect_comp (ψ_tot 1 μ) (h2ContactTrans (aInv μ)) (fun x => (c_tot 1 μ (ψ_tot 1 μ x))⁻¹) (fun _ => 1) hq.1 one_ne_zero]
        congr 1; simp only [f1ContactSymplect, mul_one, aInv, a, (h1_ids μ (hΩq3 (hΩ'q hμ))).2.1, (h1_ids μ (hΩq3 (hΩ'q hμ))).2.2],
    fun m P hP => hk_tot_fam Ω' hOΩ' hΩ'q m _ (h2_transOp_fam hOΩ' (ha_ana.mono hΩ'_sub) hb_srcq.1 hb_srcq.2.1 hT_fwd_maps hP),
    fun m P hP => hk_tot_fam_in Ω' hOΩ' hΩ'q m _ (h2_transOp_fam hOΩ' (ha_ana.mono hΩ'_sub) hb_revq_in.1 hb_revq_in.2.1 hT_fwd_in_maps hP),
    fun m P hP => h2_transOp_fam hOΩ' (haInv_ana.mono hΩ'_sub) hb_rev.1 hb_rev.2.1 hT_rev_maps (hkInv_tot_fam Ω' hOΩ' hΩ'q m P hP),
    fun μ hμ m P hP d q hq => by
      have hT := h2_transOp_sub_map hFac (a μ) hb_src.1 hb_src.2.1 hb_src.2.2 hb_srcq.1 hb_srcq.2.1 (hT_fwd_maps μ hμ)
      change kInv_tot μ (k_tot μ (h2ContactTransOpLift (a μ) P)) d (h2ContactTransPhase (aInv μ) q).1 (h2ContactTransPhase (aInv μ) q).2 = P d q.1 q.2
      rw [hk_tot_L μ (hΩ'q hμ) m _ (hT.2.2.2.2.1 m P hP).1 d _ (hT_rev_maps μ hμ q hq)]
      change P d (h2ContactTransPhase (a μ) (h2ContactTransPhase (aInv μ) q)).1 (h2ContactTransPhase (a μ) (h2ContactTransPhase (aInv μ) q)).2 = P d q.1 q.2
      dsimp only [aInv]; rw [((hFac.1 (a μ)).2.2.2.2.1 q).2.1],
    fun μ hμ m P hP d q hq => by
      have hcancel : h2ContactTransOpLift (a μ) (h2ContactTransOpLift (aInv μ) (kInv_tot μ P)) = kInv_tot μ P :=
        funext fun d => funext fun y => funext fun p => by
          change kInv_tot μ P d (h2ContactTransPhase (aInv μ) (h2ContactTransPhase (a μ) (y, p))).1
            (h2ContactTransPhase (aInv μ) (h2ContactTransPhase (a μ) (y, p))).2 = kInv_tot μ P d y p
          dsimp only [aInv]; rw [((hFac.1 (a μ)).2.2.2.2.1 (y, p)).1]
      simp only [k, kInv, hcancel]; exact hk_tot_R μ (hΩ'q hμ) m P hP d q hq⟩

/-! ### Main Theorem -/

/-- Complete proof of Lemma H.2 (`T_h_2_local_contact_quantization_v1`). -/
theorem S_h_2_local_contact_quantization_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hCauchy : T_holo_fderiv_cauchy_bound)
    (hFac : T_h_2_contact_factor_v1) :
    T_h_2_local_contact_quantization_v1 :=
  ⟨hFac.1, hFac.2.1, hFac.2.2.1, hFac.2.2.2.1,
    hFac.2.2.2.2.1, h2_part3a hF1 hFac, h2_part3b hF1, h2_part4a hCauchy hFac, h2_part4b hF1⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
