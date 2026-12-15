module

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
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Lemma H.2 Classical Contact Factorization (`S_h_2_contact_factor_v1_v1`)

Proves `T_h_2_contact_factor_v1` unconditionally (Stage 1, zero `T_*` hypotheses):

1. Contact translation `T_a` and exact half-density operator lift `h2ContactTransOpLift a`.
2. Weighted leading conformal symplectic map `S(z, q, p) = (lam z + Q(q, p), L(q, p))` and exact
   weighted leading factorization `Φ = T_a ∘ S ∘ R`.
3. Constructive Artin transvection generation of `Sp_4(ℂ)`, global holomorphic path-connectedness
   of `CSp_4(ℂ)`, and compact finite Cayley reference cover (L4611).
4. Nonlinear weighted path `R_s = δ_s^{-1} R δ_s` analyticity, inversion, contact pullback,
   multiplier margin, and explicit-radius analyticity via `AnalyticRadialLift`.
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


/-! ### Part 1: Contact Translation `T_a` and Exact Half-Density Lift `h2ContactTransOpLift` -/

private def h2ContactTransLin (a : H2ContactPt) : H2ContactPt →L[ℂ] H2ContactPt :=
  ({ toFun := fun x => (x.1 - (a.2.2 0 * x.2.1 0 + a.2.2 1 * x.2.1 1), x.2.1, x.2.2)
     map_add' := fun x y => by
       apply Prod.ext
       · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
       · rfl
     map_smul' := fun c x => by
       apply Prod.ext
       · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
       · rfl } : H2ContactPt →ₗ[ℂ] H2ContactPt).toContinuousLinearMap

private def h2ContactTransPhaseLin (a : H2ContactPt) : F1PhasePt →L[ℂ] F1PhasePt :=
  ({ toFun := fun q =>
       (![q.1 0 - (a.2.2 0 * q.1 1 + a.2.2 1 * q.1 2), q.1 1, q.1 2],
        ![q.2 0, q.2 1 + a.2.2 0 * q.2 0, q.2 2 + a.2.2 1 * q.2 0])
     map_add' := fun q r => by
       apply Prod.ext <;> (funext i; fin_cases i <;> simp <;> ring)
     map_smul' := fun c q => by
       apply Prod.ext <;> (funext i; fin_cases i <;> simp <;> ring) } :
    F1PhasePt →ₗ[ℂ] F1PhasePt).toContinuousLinearMap

private lemma h2ContactTrans_eq_lin_add (a x : H2ContactPt) :
    h2ContactTrans a x = h2ContactTransLin a x + a := by
  apply Prod.ext
  · change x.1 + a.1 - (a.2.2 0 * x.2.1 0 + a.2.2 1 * x.2.1 1) =
      (x.1 - (a.2.2 0 * x.2.1 0 + a.2.2 1 * x.2.1 1)) + a.1
    ring
  · rfl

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

private def h2BidiffPow : ℕ → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ
  | 0, f, g => fun q => f q * g q
  | k + 1, f, g => fun q => ∑ i : Fin 3, h2BidiffPow k (f1DP i f) (f1DY i g) q

private def h2LapPow : ℕ → (F1PhasePt → ℂ) → F1PhasePt → ℂ
  | 0, u => u
  | k + 1, u => fun q => ∑ i : Fin 3, h2LapPow k (f1DP i (f1DY i u)) q

private lemma h2_f1MultiSum_step (k : ℕ) (F : (Fin 3 → ℕ) → ℂ) :
    ((k + 1 : ℕ) : ℂ) * f1MultiSum (k + 1) (fun β => ((f1MultiFact β : ℂ))⁻¹ * F β) =
      ∑ i : Fin 3, f1MultiSum k (fun α => ((f1MultiFact α : ℂ))⁻¹ * F (α + Pi.single i 1)) := by
  have hfact_inv : ∀ n : ℕ, ((n + 1 : ℕ) : ℂ) * (((n + 1).factorial : ℂ))⁻¹ =
      ((n.factorial : ℂ))⁻¹ := fun n => by
    have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    field_simp [h1, h2]
  have hvec0 : ∀ a0 a1 a2 : ℕ,
      (![a0, a1, a2] : Fin 3 → ℕ) + Pi.single 0 1 = ![a0 + 1, a1, a2] := fun a0 a1 a2 => by
    funext i; fin_cases i <;> simp
  have hvec1 : ∀ a0 a1 a2 : ℕ,
      (![a0, a1, a2] : Fin 3 → ℕ) + Pi.single 1 1 = ![a0, a1 + 1, a2] := fun a0 a1 a2 => by
    funext i; fin_cases i <;> simp
  have hvec2 : ∀ a0 a1 a2 : ℕ,
      (![a0, a1, a2] : Fin 3 → ℕ) + Pi.single 2 1 = ![a0, a1, a2 + 1] := fun a0 a1 a2 => by
    funext i; fin_cases i <;> simp
  simp only [Fin.sum_univ_three]
  -- Split LHS ((k+1) = b0 + b1 + (k+1-b0-b1)) into three sums
  have hsplit : ((k + 1 : ℕ) : ℂ) * f1MultiSum (k + 1) (fun β => ((f1MultiFact β : ℂ))⁻¹ * F β) =
      (∑ b0 ∈ Finset.range (k + 2), ∑ b1 ∈ Finset.range (k + 2 - b0),
        (b0 : ℂ) * (((f1MultiFact ![b0, b1, k + 1 - b0 - b1] : ℂ))⁻¹ * F ![b0, b1, k + 1 - b0 - b1])) +
      (∑ b0 ∈ Finset.range (k + 2), ∑ b1 ∈ Finset.range (k + 2 - b0),
        (b1 : ℂ) * (((f1MultiFact ![b0, b1, k + 1 - b0 - b1] : ℂ))⁻¹ * F ![b0, b1, k + 1 - b0 - b1])) +
      (∑ b0 ∈ Finset.range (k + 2), ∑ b1 ∈ Finset.range (k + 2 - b0),
        ((k + 1 - b0 - b1 : ℕ) : ℂ) *
          (((f1MultiFact ![b0, b1, k + 1 - b0 - b1] : ℂ))⁻¹ * F ![b0, b1, k + 1 - b0 - b1])) := by
    simp only [f1MultiSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b0 hb0 => ?_
    refine Finset.sum_congr rfl fun b1 hb1 => ?_
    have hle : b0 + b1 ≤ k + 1 := by
      simp only [Finset.mem_range] at hb0 hb1; omega
    have hsum_nat : b0 + b1 + (k + 1 - b0 - b1) = k + 1 := by omega
    have hsum_c : ((k + 1 : ℕ) : ℂ) = (b0 : ℂ) + (b1 : ℂ) + ((k + 1 - b0 - b1 : ℕ) : ℂ) := by
      exact_mod_cast hsum_nat.symm
    rw [hsum_c]; ring
  rw [hsplit]
  congr 1
  · congr 1
    · -- i = 0 sum
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, f1MultiSum]
      refine Finset.sum_congr rfl fun a0 _ => ?_
      have hr : k + 2 - (a0 + 1) = k + 1 - a0 := by omega
      rw [hr]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      have hsub : k + 1 - (a0 + 1) - a1 = k - a0 - a1 := by omega
      rw [hsub, hvec0]
      simp only [f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [Nat.cast_mul, mul_inv]
      have hre : ((a0 + 1 : ℕ) : ℂ) *
          ((((a0 + 1).factorial : ℂ))⁻¹ * ((a1.factorial : ℂ))⁻¹ *
            (((k - a0 - a1).factorial : ℂ))⁻¹ * F ![a0 + 1, a1, k - a0 - a1]) =
          (((a0 + 1 : ℕ) : ℂ) * (((a0 + 1).factorial : ℂ))⁻¹) * ((a1.factorial : ℂ))⁻¹ *
            (((k - a0 - a1).factorial : ℂ))⁻¹ * F ![a0 + 1, a1, k - a0 - a1] := by ring
      rw [hre, hfact_inv a0]
    · -- i = 1 sum
      rw [Finset.sum_range_succ]
      have hlast : ∑ b1 ∈ Finset.range (k + 2 - (k + 1)),
          (b1 : ℂ) * (((f1MultiFact ![k + 1, b1, k + 1 - (k + 1) - b1] : ℂ))⁻¹ *
            F ![k + 1, b1, k + 1 - (k + 1) - b1]) = 0 := by
        have h1 : k + 2 - (k + 1) = 1 := by omega
        rw [h1, Finset.range_one, Finset.sum_singleton]; simp
      rw [hlast, add_zero, f1MultiSum]
      refine Finset.sum_congr rfl fun a0 ha0 => ?_
      have ha0le : a0 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
      have hr : k + 2 - a0 = (k + 1 - a0) + 1 := by omega
      rw [hr, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      have hsub : k + 1 - a0 - (a1 + 1) = k - a0 - a1 := by omega
      rw [hsub, hvec1]
      simp only [f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [Nat.cast_mul, mul_inv]
      have hre : ((a1 + 1 : ℕ) : ℂ) *
          (((a0.factorial : ℂ))⁻¹ * (((a1 + 1).factorial : ℂ))⁻¹ *
            (((k - a0 - a1).factorial : ℂ))⁻¹ * F ![a0, a1 + 1, k - a0 - a1]) =
          ((a0.factorial : ℂ))⁻¹ * (((a1 + 1 : ℕ) : ℂ) * (((a1 + 1).factorial : ℂ))⁻¹) *
            (((k - a0 - a1).factorial : ℂ))⁻¹ * F ![a0, a1 + 1, k - a0 - a1] := by ring
      rw [hre, hfact_inv a1]
  · -- i = 2 sum
    rw [Finset.sum_range_succ]
    have hlast0 : ∑ b1 ∈ Finset.range (k + 2 - (k + 1)),
        ((k + 1 - (k + 1) - b1 : ℕ) : ℂ) *
          (((f1MultiFact ![k + 1, b1, k + 1 - (k + 1) - b1] : ℂ))⁻¹ *
            F ![k + 1, b1, k + 1 - (k + 1) - b1]) = 0 := by
      have h1 : k + 2 - (k + 1) = 1 := by omega
      rw [h1, Finset.range_one, Finset.sum_singleton]; simp
    rw [hlast0, add_zero, f1MultiSum]
    refine Finset.sum_congr rfl fun a0 ha0 => ?_
    have ha0le : a0 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
    have hr : k + 2 - a0 = (k + 1 - a0) + 1 := by omega
    rw [hr, Finset.sum_range_succ]
    have hlast1 : ((k + 1 - a0 - (k + 1 - a0) : ℕ) : ℂ) *
        (((f1MultiFact ![a0, k + 1 - a0, k + 1 - a0 - (k + 1 - a0)] : ℂ))⁻¹ *
          F ![a0, k + 1 - a0, k + 1 - a0 - (k + 1 - a0)]) = 0 := by
      simp
    rw [hlast1, add_zero]
    refine Finset.sum_congr rfl fun a1 ha1 => ?_
    have ha1le : a1 ≤ k - a0 := by
      have := Finset.mem_range.mp ha1; omega
    have hsub : k + 1 - a0 - a1 = (k - a0 - a1) + 1 := by omega
    rw [hsub, hvec2]
    simp only [f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [Nat.cast_mul, mul_inv]
    have hre : (((k - a0 - a1) + 1 : ℕ) : ℂ) *
        (((a0.factorial : ℂ))⁻¹ * ((a1.factorial : ℂ))⁻¹ *
          ((((k - a0 - a1) + 1).factorial : ℂ))⁻¹ * F ![a0, a1, k - a0 - a1 + 1]) =
        ((a0.factorial : ℂ))⁻¹ * ((a1.factorial : ℂ))⁻¹ *
          ((((k - a0 - a1) + 1 : ℕ) : ℂ) * ((((k - a0 - a1) + 1).factorial : ℂ))⁻¹) *
          F ![a0, a1, k - a0 - a1 + 1] := by ring
    rw [hre, hfact_inv (k - a0 - a1)]

private lemma h2_f1DY_comm {U : Set F1PhasePt} (i j : Fin 3) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) {q : F1PhasePt} (hq : q ∈ U) :
    f1DY i (f1DY j u) q = f1DY j (f1DY i u) q :=
  DirectionalDerivatives.directional_commute (hu q hq)
    (Pi.single i (1 : ℂ), (0 : F1Coord)) (Pi.single j (1 : ℂ), (0 : F1Coord))

private lemma h2_f1DP_comm {U : Set F1PhasePt} (i j : Fin 3) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) {q : F1PhasePt} (hq : q ∈ U) :
    f1DP i (f1DP j u) q = f1DP j (f1DP i u) q :=
  DirectionalDerivatives.directional_commute (hu q hq)
    ((0 : F1Coord), Pi.single i (1 : ℂ)) ((0 : F1Coord), Pi.single j (1 : ℂ))

private lemma h2_f1DY_f1DP_comm {U : Set F1PhasePt} (i j : Fin 3) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) {q : F1PhasePt} (hq : q ∈ U) :
    f1DY i (f1DP j u) q = f1DP j (f1DY i u) q :=
  DirectionalDerivatives.directional_commute (hu q hq)
    (Pi.single i (1 : ℂ), (0 : F1Coord)) ((0 : F1Coord), Pi.single j (1 : ℂ))

private lemma h2_iter_comm {U : Set F1PhasePt}
    {D1 D2 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hD1c : ∀ u v, Set.EqOn u v U → Set.EqOn (D1 u) (D1 v) U)
    (hD1a : ∀ u, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ (D1 u) U)
    (hcomm : ∀ u, AnalyticOnNhd ℂ u U → Set.EqOn (D1 (D2 u)) (D2 (D1 u)) U)
    (n : ℕ) :
    ∀ u, AnalyticOnNhd ℂ u U → Set.EqOn (D1^[n] (D2 u)) (D2 (D1^[n] u)) U := by
  induction n with
  | zero => intro u _ _ _; rfl
  | succ n ih =>
    intro u hu q hq
    simp only [Function.iterate_succ_apply]
    have h1 := h2_iter_congr hD1c n _ _ (hcomm u hu) hq
    have h2 := ih (D1 u) (hD1a u hu) hq
    exact h1.trans h2

private lemma h2_f1IterY_succ {U : Set F1PhasePt} (hOpen : IsOpen U) (α : Fin 3 → ℕ) (i : Fin 3)
    {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1IterY α (f1DY i u)) (f1IterY (α + Pi.single i 1) u) U := by
  have hYcomm : ∀ (a b : Fin 3) (n : ℕ) (v : F1PhasePt → ℂ), AnalyticOnNhd ℂ v U →
      Set.EqOn ((f1DY a)^[n] (f1DY b v)) (f1DY b ((f1DY a)^[n] v)) U := fun a b n =>
    h2_iter_comm (fun _ _ h => h2_f1DY_congr hOpen a h) (fun _ h => h2_f1DY_ana a h)
      (fun _ h _ hq => h2_f1DY_comm a b h hq) n
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · intro q _
    simp only [f1IterY, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), add_zero]
    rw [Function.iterate_succ_apply]
  · intro q hq
    simp only [f1IterY, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), add_zero]
    have h0 := hYcomm 0 1 (α 0) u hu
    have h1 := h2_iter_congr (fun _ _ h => h2_f1DY_congr hOpen 1 h) (α 1) _ _ h0
    have h2 := h2_iter_congr (fun _ _ h => h2_f1DY_congr hOpen 2 h) (α 2) _ _ h1 hq
    simpa only [Function.iterate_succ_apply] using h2
  · intro q hq
    simp only [f1IterY, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), add_zero]
    have h0 := hYcomm 0 2 (α 0) u hu
    have hu0 := h2_iter_ana (fun _ h => h2_f1DY_ana 0 h) (α 0) u hu
    have h1a := h2_iter_congr (fun _ _ h => h2_f1DY_congr hOpen 1 h) (α 1) _ _ h0
    have h1b := hYcomm 1 2 (α 1) _ hu0
    have h1 : Set.EqOn ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] (f1DY 2 u)))
        (f1DY 2 ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] u))) U :=
      fun w hw => (h1a hw).trans (h1b hw)
    have h2 := h2_iter_congr (fun _ _ h => h2_f1DY_congr hOpen 2 h) (α 2) _ _ h1 hq
    simpa only [Function.iterate_succ_apply] using h2

private lemma h2_f1IterP_succ {U : Set F1PhasePt} (hOpen : IsOpen U) (α : Fin 3 → ℕ) (i : Fin 3)
    {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1IterP α (f1DP i u)) (f1IterP (α + Pi.single i 1) u) U := by
  have hPcomm : ∀ (a b : Fin 3) (n : ℕ) (v : F1PhasePt → ℂ), AnalyticOnNhd ℂ v U →
      Set.EqOn ((f1DP a)^[n] (f1DP b v)) (f1DP b ((f1DP a)^[n] v)) U := fun a b n =>
    h2_iter_comm (fun _ _ h => h2_f1DP_congr hOpen a h) (fun _ h => h2_f1DP_ana a h)
      (fun _ h _ hq => h2_f1DP_comm a b h hq) n
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · intro q _
    simp only [f1IterP, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), add_zero]
    rw [Function.iterate_succ_apply]
  · intro q hq
    simp only [f1IterP, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), add_zero]
    have h0 := hPcomm 0 1 (α 0) u hu
    have h1 := h2_iter_congr (fun _ _ h => h2_f1DP_congr hOpen 1 h) (α 1) _ _ h0
    have h2 := h2_iter_congr (fun _ _ h => h2_f1DP_congr hOpen 2 h) (α 2) _ _ h1 hq
    simpa only [Function.iterate_succ_apply] using h2
  · intro q hq
    simp only [f1IterP, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), add_zero]
    have h0 := hPcomm 0 2 (α 0) u hu
    have hu0 := h2_iter_ana (fun _ h => h2_f1DP_ana 0 h) (α 0) u hu
    have h1a := h2_iter_congr (fun _ _ h => h2_f1DP_congr hOpen 1 h) (α 1) _ _ h0
    have h1b := hPcomm 1 2 (α 1) _ hu0
    have h1 : Set.EqOn ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] (f1DP 2 u)))
        (f1DP 2 ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] u))) U :=
      fun w hw => (h1a hw).trans (h1b hw)
    have h2 := h2_iter_congr (fun _ _ h => h2_f1DP_congr hOpen 2 h) (α 2) _ _ h1 hq
    simpa only [Function.iterate_succ_apply] using h2

private lemma h2_f1IterY_comm_f1DP {U : Set F1PhasePt} (hOpen : IsOpen U) (α : Fin 3 → ℕ) (i : Fin 3)
    {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1IterY α (f1DP i u)) (f1DP i (f1IterY α u)) U := by
  have hYP : ∀ (a : Fin 3) (n : ℕ) (v : F1PhasePt → ℂ), AnalyticOnNhd ℂ v U →
      Set.EqOn ((f1DY a)^[n] (f1DP i v)) (f1DP i ((f1DY a)^[n] v)) U := fun a n =>
    h2_iter_comm (fun _ _ h => h2_f1DY_congr hOpen a h) (fun _ h => h2_f1DY_ana a h)
      (fun _ h _ hq => h2_f1DY_f1DP_comm a i h hq) n
  have h0 := hYP 0 (α 0) u hu
  have hu0 := h2_iter_ana (fun _ h => h2_f1DY_ana 0 h) (α 0) u hu
  have h1a := h2_iter_congr (fun _ _ h => h2_f1DY_congr hOpen 1 h) (α 1) _ _ h0
  have h1b := hYP 1 (α 1) _ hu0
  have hu1 := h2_iter_ana (fun _ h => h2_f1DY_ana 1 h) (α 1) _ hu0
  have h1 : Set.EqOn ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] (f1DP i u)))
      (f1DP i ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] u))) U := fun w hw => (h1a hw).trans (h1b hw)
  have h2a := h2_iter_congr (fun _ _ h => h2_f1DY_congr hOpen 2 h) (α 2) _ _ h1
  have h2b := hYP 2 (α 2) _ hu1
  exact fun q hq => (h2a hq).trans (h2b hq)

private lemma h2_bidiffPow_eq_fact_multiSum {U : Set F1PhasePt} (hOpen : IsOpen U) (k : ℕ) :
    ∀ {f g : F1PhasePt → ℂ}, AnalyticOnNhd ℂ f U → AnalyticOnNhd ℂ g U →
      ∀ q ∈ U, h2BidiffPow k f g q =
        (k.factorial : ℂ) * f1MultiSum k
          (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α f q * f1IterY α g q) := by
  induction k with
  | zero =>
    intro f g _ _ q _
    simp [h2BidiffPow, f1MultiSum, f1MultiFact, f1IterP, f1IterY]
  | succ k ih =>
    intro f g hf hg q hq
    simp only [h2BidiffPow]
    have hstep : ∑ i : Fin 3, h2BidiffPow k (f1DP i f) (f1DY i g) q =
        (k.factorial : ℂ) * ∑ i : Fin 3, f1MultiSum k
          (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            (f1IterP (α + Pi.single i 1) f q * f1IterY (α + Pi.single i 1) g q)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih (h2_f1DP_ana i hf) (h2_f1DY_ana i hg) q hq]
      congr 1
      simp only [f1MultiSum]
      refine Finset.sum_congr rfl fun a0 _ => ?_
      refine Finset.sum_congr rfl fun a1 _ => ?_
      let α : Fin 3 → ℕ := ![a0, a1, k - a0 - a1]
      rw [h2_f1IterP_succ hOpen α i hf hq, h2_f1IterY_succ hOpen α i hg hq, mul_assoc]
    rw [hstep, ← h2_f1MultiSum_step k (fun β => f1IterP β f q * f1IterY β g q)]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hmul : ((k.factorial : ℂ) * (((k + 1 : ℕ) : ℂ) *
        f1MultiSum (k + 1) (fun β => ((f1MultiFact β : ℂ))⁻¹ * (f1IterP β f q * f1IterY β g q)))) =
        (((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ)) *
        f1MultiSum (k + 1) (fun β => ((f1MultiFact β : ℂ))⁻¹ * f1IterP β f q * f1IterY β g q) := by
      have harg : (fun β => ((f1MultiFact β : ℂ))⁻¹ * (f1IterP β f q * f1IterY β g q)) =
          (fun β => ((f1MultiFact β : ℂ))⁻¹ * f1IterP β f q * f1IterY β g q) := by
        funext β; ring
      rw [harg]; ring
    exact hmul

private lemma h2_lapPow_eq_fact_multiSum {U : Set F1PhasePt} (hOpen : IsOpen U) (k : ℕ) :
    ∀ {u : F1PhasePt → ℂ}, AnalyticOnNhd ℂ u U →
      ∀ q ∈ U, h2LapPow k u q =
        (k.factorial : ℂ) * f1MultiSum k
          (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1IterY α u) q) := by
  induction k with
  | zero =>
    intro u _ q _
    simp [h2LapPow, f1MultiSum, f1MultiFact, f1IterP, f1IterY]
  | succ k ih =>
    intro u hu q hq
    simp only [h2LapPow]
    have hstep : ∑ i : Fin 3, h2LapPow k (f1DP i (f1DY i u)) q =
        (k.factorial : ℂ) * ∑ i : Fin 3, f1MultiSum k
          (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP (α + Pi.single i 1) (f1IterY (α + Pi.single i 1) u) q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hui : AnalyticOnNhd ℂ (f1DY i u) U := h2_f1DY_ana i hu
      rw [ih (h2_f1DP_ana i hui) q hq]
      congr 1
      simp only [f1MultiSum]
      refine Finset.sum_congr rfl fun a0 _ => ?_
      refine Finset.sum_congr rfl fun a1 _ => ?_
      let α : Fin 3 → ℕ := ![a0, a1, k - a0 - a1]
      have h1 := h2_f1IterP_congr hOpen α (h2_f1IterY_comm_f1DP hOpen α i hui) hq
      have h2 := h2_f1IterP_succ hOpen α i (h2_f1IterY_ana α hui) hq
      have h3 := h2_f1IterP_congr hOpen (α + Pi.single i 1) (h2_f1IterY_succ hOpen α i hu) hq
      rw [h1, h2, h3]
    rw [hstep, ← h2_f1MultiSum_step k (fun β => f1IterP β (f1IterY β u) q)]
    rw [Nat.factorial_succ, Nat.cast_mul]; ring

private lemma h2_bidiffPow_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (k : ℕ) :
    ∀ {f1 f2 g1 g2 : F1PhasePt → ℂ}, Set.EqOn f1 f2 U → Set.EqOn g1 g2 U →
      Set.EqOn (h2BidiffPow k f1 g1) (h2BidiffPow k f2 g2) U := by
  induction k with
  | zero => intro f1 f2 g1 g2 hf hg q hq; simp [h2BidiffPow, hf hq, hg hq]
  | succ k ih =>
    intro f1 f2 g1 g2 hf hg q hq
    simp only [h2BidiffPow]
    refine Finset.sum_congr rfl fun i _ =>
      ih (h2_f1DP_congr hOpen i hf) (h2_f1DY_congr hOpen i hg) hq

private lemma h2_bidiffPow_add_left {U : Set F1PhasePt} (hOpen : IsOpen U) (k : ℕ) :
    ∀ {f1 f2 g : F1PhasePt → ℂ}, AnalyticOnNhd ℂ f1 U → AnalyticOnNhd ℂ f2 U →
      Set.EqOn (h2BidiffPow k (fun w => f1 w + f2 w) g)
        (fun w => h2BidiffPow k f1 g w + h2BidiffPow k f2 g w) U := by
  induction k with
  | zero => intro f1 f2 g _ _ q _; simp [h2BidiffPow, add_mul]
  | succ k ih =>
    intro f1 f2 g hf1 hf2 q hq
    simp only [h2BidiffPow, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by
      rw [h2_bidiffPow_congr hOpen k (h2_f1DP_add i hf1 hf2) (fun _ _ => rfl) hq,
        ih (h2_f1DP_ana i hf1) (h2_f1DP_ana i hf2) hq]

private lemma h2_bidiffPow_add_right {U : Set F1PhasePt} (hOpen : IsOpen U) (k : ℕ) :
    ∀ {f g1 g2 : F1PhasePt → ℂ}, AnalyticOnNhd ℂ g1 U → AnalyticOnNhd ℂ g2 U →
      Set.EqOn (h2BidiffPow k f (fun w => g1 w + g2 w))
        (fun w => h2BidiffPow k f g1 w + h2BidiffPow k f g2 w) U := by
  induction k with
  | zero => intro f g1 g2 _ _ q _; simp [h2BidiffPow, mul_add]
  | succ k ih =>
    intro f g1 g2 hg1 hg2 q hq
    simp only [h2BidiffPow, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by
      rw [h2_bidiffPow_congr hOpen k (fun _ _ => rfl) (h2_f1DY_add i hg1 hg2) hq,
        ih (h2_f1DY_ana i hg1) (h2_f1DY_ana i hg2) hq]

private lemma h2_bidiffPow_smul_left {U : Set F1PhasePt} (hOpen : IsOpen U) (c : ℂ) (k : ℕ) :
    ∀ {f g : F1PhasePt → ℂ}, AnalyticOnNhd ℂ f U →
      Set.EqOn (h2BidiffPow k (fun w => c * f w) g) (fun w => c * h2BidiffPow k f g w) U := by
  induction k with
  | zero => intro f g _ q _; simp [h2BidiffPow, mul_assoc]
  | succ k ih =>
    intro f g hf q hq
    simp only [h2BidiffPow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [h2_bidiffPow_congr hOpen k (h2_f1DP_smul i c hf) (fun _ _ => rfl) hq,
        ih (h2_f1DP_ana i hf) hq]

private lemma h2_bidiffPow_smul_right {U : Set F1PhasePt} (hOpen : IsOpen U) (c : ℂ) (k : ℕ) :
    ∀ {f g : F1PhasePt → ℂ}, AnalyticOnNhd ℂ g U →
      Set.EqOn (h2BidiffPow k f (fun w => c * g w)) (fun w => c * h2BidiffPow k f g w) U := by
  induction k with
  | zero => intro f g _ q _; simp [h2BidiffPow]; ring
  | succ k ih =>
    intro f g hg q hq
    simp only [h2BidiffPow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [h2_bidiffPow_congr hOpen k (fun _ _ => rfl) (h2_f1DY_smul i c hg) hq,
        ih (h2_f1DY_ana i hg) hq]

private lemma h2_lapPow_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (k : ℕ) :
    ∀ {u v : F1PhasePt → ℂ}, Set.EqOn u v U → Set.EqOn (h2LapPow k u) (h2LapPow k v) U := by
  induction k with
  | zero => intro u v huv; exact huv
  | succ k ih =>
    intro u v huv q hq
    simp only [h2LapPow]
    refine Finset.sum_congr rfl fun i _ =>
      ih (h2_f1DP_congr hOpen i (h2_f1DY_congr hOpen i huv)) hq

private lemma h2_lapPow_add {U : Set F1PhasePt} (hOpen : IsOpen U) (k : ℕ) :
    ∀ {u v : F1PhasePt → ℂ}, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
      Set.EqOn (h2LapPow k (fun w => u w + v w)) (fun w => h2LapPow k u w + h2LapPow k v w) U := by
  induction k with
  | zero => intro u v _ _ _ _; rfl
  | succ k ih =>
    intro u v hu hv q hq
    simp only [h2LapPow, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by
      have h1 : Set.EqOn (f1DP i (f1DY i (fun w => u w + v w)))
          (fun w => f1DP i (f1DY i u) w + f1DP i (f1DY i v) w) U := fun w hw =>
        (h2_f1DP_congr hOpen i (h2_f1DY_add i hu hv) hw).trans
          (h2_f1DP_add i (h2_f1DY_ana i hu) (h2_f1DY_ana i hv) hw)
      rw [h2_lapPow_congr hOpen k h1 hq,
        ih (h2_f1DP_ana i (h2_f1DY_ana i hu)) (h2_f1DP_ana i (h2_f1DY_ana i hv)) hq]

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

private lemma h2_contactTransPhase_ana (a : H2ContactPt) (q : F1PhasePt) :
    AnalyticAt ℂ (h2ContactTransPhase a) q := by
  have heq : h2ContactTransPhase a =
      fun w => h2ContactTransPhaseLin a w + (![a.1, a.2.1 0, a.2.1 1], 0) :=
    funext (h2ContactTransPhase_eq_lin_add a)
  rw [heq]; exact ((h2ContactTransPhaseLin a).analyticAt q).add analyticAt_const

private lemma h2_contactTransPhase_bidiff (a : H2ContactPt) {U : Set F1PhasePt} (hOpen : IsOpen U)
    (k : ℕ) :
    ∀ {f g : F1PhasePt → ℂ}, AnalyticOnNhd ℂ f U → AnalyticOnNhd ℂ g U →
      ∀ q ∈ h2ContactTransPhase a ⁻¹' U, h2BidiffPow k (fun w => f (h2ContactTransPhase a w))
          (fun w => g (h2ContactTransPhase a w)) q =
        h2BidiffPow k f g (h2ContactTransPhase a q) := by
  have hOpenV : IsOpen (h2ContactTransPhase a ⁻¹' U) :=
    hOpen.preimage (continuous_iff_continuousAt.mpr fun q =>
      (h2_contactTransPhase_ana a q).continuousAt)
  induction k with
  | zero => intro f g _ _ q _; rfl
  | succ k ih =>
    intro f g hf hg q hq
    simp only [h2BidiffPow, Fin.sum_univ_three]
    set V : Set F1PhasePt := h2ContactTransPhase a ⁻¹' U
    have hcompAna : ∀ {u : F1PhasePt → ℂ}, AnalyticOnNhd ℂ u U →
        AnalyticOnNhd ℂ (fun w => u (h2ContactTransPhase a w)) V := fun {u} hu w hw =>
      AnalyticAt.comp (g := u) (f := h2ContactTransPhase a) (hu _ hw) (h2_contactTransPhase_ana a w)
    have hf0 : Set.EqOn (f1DP 0 (fun w => f (h2ContactTransPhase a w)))
        (fun w => f1DP 0 f (h2ContactTransPhase a w) +
          (a.2.2 0 * f1DP 1 f (h2ContactTransPhase a w) +
           a.2.2 1 * f1DP 2 f (h2ContactTransPhase a w))) V :=
      fun w hw => (h2_contactTransPhase_chain_DP a hf hw).1
    have hf1 : Set.EqOn (f1DP 1 (fun w => f (h2ContactTransPhase a w)))
        (fun w => f1DP 1 f (h2ContactTransPhase a w)) V :=
      fun w hw => (h2_contactTransPhase_chain_DP a hf hw).2.1
    have hf2 : Set.EqOn (f1DP 2 (fun w => f (h2ContactTransPhase a w)))
        (fun w => f1DP 2 f (h2ContactTransPhase a w)) V :=
      fun w hw => (h2_contactTransPhase_chain_DP a hf hw).2.2
    have hg0 : Set.EqOn (f1DY 0 (fun w => g (h2ContactTransPhase a w)))
        (fun w => f1DY 0 g (h2ContactTransPhase a w)) V :=
      fun w hw => (h2_contactTransPhase_chain_DY a hg hw).1
    have hg1 : Set.EqOn (f1DY 1 (fun w => g (h2ContactTransPhase a w)))
        (fun w => f1DY 1 g (h2ContactTransPhase a w) +
          (-a.2.2 0) * f1DY 0 g (h2ContactTransPhase a w)) V :=
      fun w hw => (h2_contactTransPhase_chain_DY a hg hw).2.1
    have hg2 : Set.EqOn (f1DY 2 (fun w => g (h2ContactTransPhase a w)))
        (fun w => f1DY 2 g (h2ContactTransPhase a w) +
          (-a.2.2 1) * f1DY 0 g (h2ContactTransPhase a w)) V :=
      fun w hw => (h2_contactTransPhase_chain_DY a hg hw).2.2
    have hfp0 := h2_f1DP_ana 0 hf
    have hfp1 := h2_f1DP_ana 1 hf
    have hfp2 := h2_f1DP_ana 2 hf
    have hgy0 := h2_f1DY_ana 0 hg
    have hgy1 := h2_f1DY_ana 1 hg
    have hgy2 := h2_f1DY_ana 2 hg
    have ht0 : h2BidiffPow k (f1DP 0 (fun w => f (h2ContactTransPhase a w)))
        (f1DY 0 (fun w => g (h2ContactTransPhase a w))) q =
        h2BidiffPow k (f1DP 0 f) (f1DY 0 g) (h2ContactTransPhase a q) +
          (a.2.2 0 * h2BidiffPow k (f1DP 1 f) (f1DY 0 g) (h2ContactTransPhase a q) +
           a.2.2 1 * h2BidiffPow k (f1DP 2 f) (f1DY 0 g) (h2ContactTransPhase a q)) := by
      have hmul1 : AnalyticOnNhd ℂ (fun w => a.2.2 0 * f1DP 1 f (h2ContactTransPhase a w)) V :=
        analyticOnNhd_const.mul (hcompAna hfp1)
      have hmul2 : AnalyticOnNhd ℂ (fun w => a.2.2 1 * f1DP 2 f (h2ContactTransPhase a w)) V :=
        analyticOnNhd_const.mul (hcompAna hfp2)
      have hsum12 : AnalyticOnNhd ℂ (fun w =>
          a.2.2 0 * f1DP 1 f (h2ContactTransPhase a w) +
          a.2.2 1 * f1DP 2 f (h2ContactTransPhase a w)) V := hmul1.add hmul2
      rw [h2_bidiffPow_congr hOpenV k hf0 hg0 hq,
        h2_bidiffPow_add_left hOpenV k (hcompAna hfp0) hsum12 hq]
      dsimp only
      rw [h2_bidiffPow_add_left hOpenV k hmul1 hmul2 hq]
      dsimp only
      rw [h2_bidiffPow_smul_left hOpenV (a.2.2 0) k (hcompAna hfp1) hq,
        h2_bidiffPow_smul_left hOpenV (a.2.2 1) k (hcompAna hfp2) hq]
      dsimp only
      rw [ih hfp0 hgy0 q hq, ih hfp1 hgy0 q hq, ih hfp2 hgy0 q hq]
    have ht1 : h2BidiffPow k (f1DP 1 (fun w => f (h2ContactTransPhase a w)))
        (f1DY 1 (fun w => g (h2ContactTransPhase a w))) q =
        h2BidiffPow k (f1DP 1 f) (f1DY 1 g) (h2ContactTransPhase a q) +
          (-a.2.2 0) * h2BidiffPow k (f1DP 1 f) (f1DY 0 g) (h2ContactTransPhase a q) := by
      have hmy0 : AnalyticOnNhd ℂ (fun w => (-a.2.2 0) * f1DY 0 g (h2ContactTransPhase a w)) V :=
        analyticOnNhd_const.mul (hcompAna hgy0)
      rw [h2_bidiffPow_congr hOpenV k hf1 hg1 hq,
        h2_bidiffPow_add_right hOpenV k (hcompAna hgy1) hmy0 hq]
      dsimp only
      rw [h2_bidiffPow_smul_right hOpenV (-a.2.2 0) k (hcompAna hgy0) hq]
      dsimp only
      rw [ih hfp1 hgy1 q hq, ih hfp1 hgy0 q hq]
    have ht2 : h2BidiffPow k (f1DP 2 (fun w => f (h2ContactTransPhase a w)))
        (f1DY 2 (fun w => g (h2ContactTransPhase a w))) q =
        h2BidiffPow k (f1DP 2 f) (f1DY 2 g) (h2ContactTransPhase a q) +
          (-a.2.2 1) * h2BidiffPow k (f1DP 2 f) (f1DY 0 g) (h2ContactTransPhase a q) := by
      have hmy1 : AnalyticOnNhd ℂ (fun w => (-a.2.2 1) * f1DY 0 g (h2ContactTransPhase a w)) V :=
        analyticOnNhd_const.mul (hcompAna hgy0)
      rw [h2_bidiffPow_congr hOpenV k hf2 hg2 hq,
        h2_bidiffPow_add_right hOpenV k (hcompAna hgy2) hmy1 hq]
      dsimp only
      rw [h2_bidiffPow_smul_right hOpenV (-a.2.2 1) k (hcompAna hgy0) hq]
      dsimp only
      rw [ih hfp2 hgy2 q hq, ih hfp2 hgy0 q hq]
    rw [ht0, ht1, ht2]; ring

private lemma h2_contactTransPhase_lap (a : H2ContactPt) {U : Set F1PhasePt} (hOpen : IsOpen U)
    (k : ℕ) :
    ∀ {u : F1PhasePt → ℂ}, AnalyticOnNhd ℂ u U →
      ∀ q ∈ h2ContactTransPhase a ⁻¹' U, h2LapPow k (fun w => u (h2ContactTransPhase a w)) q =
        h2LapPow k u (h2ContactTransPhase a q) := by
  have hOpenV : IsOpen (h2ContactTransPhase a ⁻¹' U) :=
    hOpen.preimage (continuous_iff_continuousAt.mpr fun q =>
      (h2_contactTransPhase_ana a q).continuousAt)
  induction k with
  | zero => intro u _ q _; rfl
  | succ k ih =>
    intro u hu q hq
    set V : Set F1PhasePt := h2ContactTransPhase a ⁻¹' U
    have hcompAna : ∀ {v : F1PhasePt → ℂ}, AnalyticOnNhd ℂ v U →
        AnalyticOnNhd ℂ (fun w => v (h2ContactTransPhase a w)) V := fun {v} hv w hw =>
      AnalyticAt.comp (g := v) (f := h2ContactTransPhase a) (hv _ hw) (h2_contactTransPhase_ana a w)
    have hlap1 : Set.EqOn
        (fun w => ∑ i : Fin 3, f1DP i (f1DY i (fun z => u (h2ContactTransPhase a z))) w)
        (fun w => (∑ i : Fin 3, f1DP i (f1DY i u) (h2ContactTransPhase a w))) V := by
      intro w hw
      simp only [Fin.sum_univ_three]
      have hy0 : Set.EqOn (f1DY 0 (fun z => u (h2ContactTransPhase a z)))
          (fun z => f1DY 0 u (h2ContactTransPhase a z)) V :=
        fun z hz => (h2_contactTransPhase_chain_DY a hu hz).1
      have hy1 : Set.EqOn (f1DY 1 (fun z => u (h2ContactTransPhase a z)))
          (fun z => f1DY 1 u (h2ContactTransPhase a z) +
            (-a.2.2 0) * f1DY 0 u (h2ContactTransPhase a z)) V :=
        fun z hz => (h2_contactTransPhase_chain_DY a hu hz).2.1
      have hy2 : Set.EqOn (f1DY 2 (fun z => u (h2ContactTransPhase a z)))
          (fun z => f1DY 2 u (h2ContactTransPhase a z) +
            (-a.2.2 1) * f1DY 0 u (h2ContactTransPhase a z)) V :=
        fun z hz => (h2_contactTransPhase_chain_DY a hu hz).2.2
      have hu0 := h2_f1DY_ana 0 hu
      have hu1 := h2_f1DY_ana 1 hu
      have hu2 := h2_f1DY_ana 2 hu
      have hmu0a : AnalyticOnNhd ℂ (fun w => (-a.2.2 0) * f1DY 0 u (h2ContactTransPhase a w)) V :=
        analyticOnNhd_const.mul (hcompAna hu0)
      have hmu0b : AnalyticOnNhd ℂ (fun w => (-a.2.2 1) * f1DY 0 u (h2ContactTransPhase a w)) V :=
        analyticOnNhd_const.mul (hcompAna hu0)
      rw [h2_f1DP_congr hOpenV 0 hy0 hw,
        h2_f1DP_congr hOpenV 1 hy1 hw,
        h2_f1DP_congr hOpenV 2 hy2 hw,
        h2_f1DP_add 1 (hcompAna hu1) hmu0a hw,
        h2_f1DP_add 2 (hcompAna hu2) hmu0b hw]
      dsimp only
      rw [h2_f1DP_smul 1 (-a.2.2 0) (hcompAna hu0) hw,
        h2_f1DP_smul 2 (-a.2.2 1) (hcompAna hu0) hw]
      dsimp only
      rw [(h2_contactTransPhase_chain_DP a hu0 hw).1,
        (h2_contactTransPhase_chain_DP a hu1 hw).2.1,
        (h2_contactTransPhase_chain_DP a hu0 hw).2.1,
        (h2_contactTransPhase_chain_DP a hu2 hw).2.2,
        (h2_contactTransPhase_chain_DP a hu0 hw).2.2]
      ring
    have hL_sum : ∀ {W : Set F1PhasePt} (hOW : IsOpen W) (v : Fin 3 → F1PhasePt → ℂ),
        (∀ i, AnalyticOnNhd ℂ (v i) W) →
        ∀ w ∈ W, ∑ i : Fin 3, h2LapPow k (v i) w = h2LapPow k (fun z => ∑ i : Fin 3, v i z) w := by
      intro W hOW v hv w hw
      simp only [Fin.sum_univ_three]
      have hv01 : AnalyticOnNhd ℂ (fun z => v 0 z + v 1 z) W := (hv 0).add (hv 1)
      rw [h2_lapPow_add hOW k hv01 (hv 2) hw]
      dsimp only
      rw [h2_lapPow_add hOW k (hv 0) (hv 1) hw]
    have hsum_u : AnalyticOnNhd ℂ (fun z => ∑ i : Fin 3, f1DP i (f1DY i u) z) U := by
      simp only [Fin.sum_univ_three]
      exact ((h2_f1DP_ana 0 (h2_f1DY_ana 0 hu)).add (h2_f1DP_ana 1 (h2_f1DY_ana 1 hu))).add
        (h2_f1DP_ana 2 (h2_f1DY_ana 2 hu))
    simp only [h2LapPow]
    rw [hL_sum hOpenV (fun i => f1DP i (f1DY i (fun z => u (h2ContactTransPhase a z))))
        (fun i => h2_f1DP_ana i (h2_f1DY_ana i (hcompAna hu))) q hq,
      h2_lapPow_congr hOpenV k hlap1 hq,
      ih hsum_u q hq,
      ← hL_sum hOpen (fun i => f1DP i (f1DY i u))
        (fun i => h2_f1DP_ana i (h2_f1DY_ana i hu)) (h2ContactTransPhase a q) hq]

private lemma h2_part1 :
    ∀ a : H2ContactPt,
      let aInv : H2ContactPt :=
        (-a.1 - (a.2.2 0 * a.2.1 0 + a.2.2 1 * a.2.1 1), fun i => -a.2.1 i, fun i => -a.2.2 i)
      h2ContactTrans a 0 = a ∧
      (∀ x : H2ContactPt,
        h2ContactTrans aInv (h2ContactTrans a x) = x ∧
        h2ContactTrans a (h2ContactTrans aInv x) = x) ∧
      (∀ x : H2ContactPt, AnalyticAt ℂ (h2ContactTrans a) x) ∧
      (∀ x v : H2ContactPt,
        h2Alpha (h2ContactTrans a x) (fderiv ℂ (h2ContactTrans a) x v) = h2Alpha x v) ∧
      (∀ q : F1PhasePt,
        h2ContactTransPhase aInv (h2ContactTransPhase a q) = q ∧
        h2ContactTransPhase a (h2ContactTransPhase aInv q) = q ∧
        (h2ContactTransPhase a q).2 0 = q.2 0) ∧
      ∀ U : Set F1PhasePt, IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
        let V : Set F1PhasePt := h2ContactTransPhase a ⁻¹' U
        IsOpen V ∧ f1IsConic V ∧ V ⊆ f1ConicSector ∧
        f1IsLocalOpMap U V (h2ContactTransOpLift a) (fun f q => f (h2ContactTransPhase a q)) ∧
        (∀ m P, f1ZIsAnalytic m U P →
          f1ZEqOn U (h2ContactTransOpLift aInv (h2ContactTransOpLift a P)) P) ∧
        (∀ m P, f1ZIsAnalytic m V P →
          f1ZEqOn V (h2ContactTransOpLift a (h2ContactTransOpLift aInv P)) P) := by
  intro a
  dsimp only
  let aInv : H2ContactPt :=
    (-a.1 - (a.2.2 0 * a.2.1 0 + a.2.2 1 * a.2.1 1), fun i => -a.2.1 i, fun i => -a.2.2 i)
  have hphase_inv : ∀ q : F1PhasePt,
      h2ContactTransPhase aInv (h2ContactTransPhase a q) = q ∧
      h2ContactTransPhase a (h2ContactTransPhase aInv q) = q ∧
      (h2ContactTransPhase a q).2 0 = q.2 0 := by
    intro q
    refine ⟨?_, ?_, by simp [h2ContactTransPhase]⟩
    · apply Prod.ext
      · funext i; fin_cases i
        · simp [h2ContactTransPhase, h2ContactTransBase, aInv]; ring
        · simp [h2ContactTransPhase, h2ContactTransBase, aInv]
        · simp [h2ContactTransPhase, h2ContactTransBase, aInv]
      · funext i; fin_cases i <;> simp [h2ContactTransPhase, aInv]
    · apply Prod.ext
      · funext i; fin_cases i
        · simp [h2ContactTransPhase, h2ContactTransBase, aInv]; ring
        · simp [h2ContactTransPhase, h2ContactTransBase, aInv]
        · simp [h2ContactTransPhase, h2ContactTransBase, aInv]
      · funext i; fin_cases i <;> simp [h2ContactTransPhase, aInv]
  refine ⟨?_, ?_, ?_, ?_, hphase_inv, ?_⟩
  · apply Prod.ext
    · simp [h2ContactTrans]
    · apply Prod.ext <;> (funext i; simp [h2ContactTrans])
  · intro x
    refine ⟨?_, ?_⟩
    · apply Prod.ext
      · change (x.1 + a.1 - (a.2.2 0 * x.2.1 0 + a.2.2 1 * x.2.1 1)) +
          (-a.1 - (a.2.2 0 * a.2.1 0 + a.2.2 1 * a.2.1 1)) -
          ((-a.2.2 0) * (x.2.1 0 + a.2.1 0) + (-a.2.2 1) * (x.2.1 1 + a.2.1 1)) = x.1
        ring
      · apply Prod.ext <;> (funext i; simp [h2ContactTrans])
    · apply Prod.ext
      · change (x.1 + (-a.1 - (a.2.2 0 * a.2.1 0 + a.2.2 1 * a.2.1 1)) -
          ((-a.2.2 0) * x.2.1 0 + (-a.2.2 1) * x.2.1 1)) + a.1 -
          (a.2.2 0 * (x.2.1 0 + -a.2.1 0) + a.2.2 1 * (x.2.1 1 + -a.2.1 1)) = x.1
        ring
      · apply Prod.ext <;> (funext i; simp [h2ContactTrans])
  · intro x
    have heq : h2ContactTrans a = fun y => h2ContactTransLin a y + a :=
      funext (h2ContactTrans_eq_lin_add a)
    rw [heq]; exact ((h2ContactTransLin a).analyticAt x).add analyticAt_const
  · intro x v
    have hfd : fderiv ℂ (h2ContactTrans a) x = h2ContactTransLin a := by
      have heq : h2ContactTrans a = fun y => h2ContactTransLin a y + a :=
        funext (h2ContactTrans_eq_lin_add a)
      rw [heq]; exact ((h2ContactTransLin a).hasFDerivAt.add_const a).fderiv
    rw [hfd]
    change (v.1 - (a.2.2 0 * v.2.1 0 + a.2.2 1 * v.2.1 1)) +
        (x.2.2 0 + a.2.2 0) * v.2.1 0 + (x.2.2 1 + a.2.2 1) * v.2.1 1 =
      v.1 + x.2.2 0 * v.2.1 0 + x.2.2 1 * v.2.1 1
    ring
  · intro U hOpen hConic hSub
    set V : Set F1PhasePt := h2ContactTransPhase a ⁻¹' U
    have hcont : Continuous (h2ContactTransPhase a) :=
      continuous_iff_continuousAt.mpr fun q => (h2_contactTransPhase_ana a q).continuousAt
    have hOpenV : IsOpen V := hOpen.preimage hcont
    have hscale : ∀ (q : F1PhasePt) (c : ℂ),
        h2ContactTransPhase a (q.1, c • q.2) =
          ((h2ContactTransPhase a q).1, c • (h2ContactTransPhase a q).2) := fun q c => by
      apply Prod.ext
      · rfl
      · funext i; fin_cases i <;> simp [h2ContactTransPhase] <;> ring
    have hConicV : f1IsConic V := fun q hq c hc => by
      show h2ContactTransPhase a (q.1, c • q.2) ∈ U
      rw [hscale q c]
      exact hConic (h2ContactTransPhase a q) hq c hc
    have hSubV : V ⊆ f1ConicSector := fun q hq => by
      change q.2 0 ≠ 0
      rw [← (hphase_inv q).2.2]
      exact hSub hq
    refine ⟨hOpenV, hConicV, hSubV, ?_, ?_, ?_⟩
    · refine ⟨fun P Q hPQ d q hq => hPQ d _ hq,
        fun d q _ => by simp [h2ContactTransOpLift, f1ZOne, f1OfDrop, f1DropOne],
        fun P Q d q _ => rfl,
        fun c P d q _ => rfl,
        fun m P hP => ⟨?_, fun q _ => rfl⟩,
        fun m n P Q hP hQ d q hq => ?_,
        fun m P hP d q hq => ?_⟩
      · refine ⟨fun d hd q hq => hP.1 d hd _ hq, hOpenV, hConicV, fun r => ⟨?_, ?_⟩,
          fun K hK hKV => ?_⟩
        · intro q hq
          change AnalyticAt ℂ (f1Piece (f1ToDrop m P) r ∘ h2ContactTransPhase a) q
          exact AnalyticAt.comp (g := f1Piece (f1ToDrop m P) r) (f := h2ContactTransPhase a)
            ((hP.2.2.2.1 r).1 _ hq) (h2_contactTransPhase_ana a q)
        · intro q hq c hc
          have h1 := (hP.2.2.2.1 r).2 (h2ContactTransPhase a q) hq c hc
          simp only [f1Piece, f1ToDrop, h2ContactTransOpLift] at h1 ⊢
          have hs := hscale q c
          rw [hs]; exact h1
        · have hK' : IsCompact (h2ContactTransPhase a '' K) := hK.image hcont
          have hK'U : h2ContactTransPhase a '' K ⊆ U := Set.image_subset_iff.mpr hKV
          obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 _ hK' hK'U
          exact ⟨M, A, hM, hA, fun r q hq => hG r _ ⟨q, hq, rfl⟩⟩
      · simp only [h2ContactTransOpLift, f1ZProd, f1OfDrop]
        split_ifs with hd
        · simp only [f1DropProd]
          refine Finset.sum_congr rfl fun r _ => ?_
          refine Finset.sum_congr rfl fun s _ => ?_
          set k : ℕ := (m + n - d).toNat - r - s
          have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          apply mul_left_cancel₀ hkf
          have hfp : AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P) r) U := (hP.2.2.2.1 r).1
          have hgq : AnalyticOnNhd ℂ (f1Piece (f1ToDrop n Q) s) U := (hQ.2.2.2.1 s).1
          have hfpV : AnalyticOnNhd ℂ (fun w => f1Piece (f1ToDrop m P) r (h2ContactTransPhase a w)) V :=
            fun w hw => AnalyticAt.comp (g := f1Piece (f1ToDrop m P) r) (f := h2ContactTransPhase a)
              (hfp _ hw) (h2_contactTransPhase_ana a w)
          have hgqV : AnalyticOnNhd ℂ (fun w => f1Piece (f1ToDrop n Q) s (h2ContactTransPhase a w)) V :=
            fun w hw => AnalyticAt.comp (g := f1Piece (f1ToDrop n Q) s) (f := h2ContactTransPhase a)
              (hgq _ hw) (h2_contactTransPhase_ana a w)
          have hpP : f1Piece (f1ToDrop m (h2ContactTransOpLift a P)) r =
              fun w => f1Piece (f1ToDrop m P) r (h2ContactTransPhase a w) := rfl
          have hqQ : f1Piece (f1ToDrop n (h2ContactTransOpLift a Q)) s =
              fun w => f1Piece (f1ToDrop n Q) s (h2ContactTransPhase a w) := rfl
          rw [hpP, hqQ, Prod.mk.eta,
            ← h2_bidiffPow_eq_fact_multiSum hOpen k hfp hgq _ hq,
            ← h2_bidiffPow_eq_fact_multiSum hOpenV k hfpV hgqV q hq,
            h2_contactTransPhase_bidiff a hOpen k hfp hgq q hq]
        · rfl
      · simp only [h2ContactTransOpLift, f1ZAdjoint, f1OfDrop]
        split_ifs with hd
        · simp only [f1DropAdjoint]
          refine Finset.sum_congr rfl fun r _ => ?_
          set k : ℕ := (m - d).toNat - r
          have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          apply mul_left_cancel₀ hkf
          have hu : AnalyticOnNhd ℂ (f1NegMom (f1Piece (f1ToDrop m P) r)) U :=
            h2_f1NegMom_ana hConic (hP.2.2.2.1 r).1
          have hneg : f1NegMom (f1Piece (f1ToDrop m (h2ContactTransOpLift a P)) r) =
              fun w => f1NegMom (f1Piece (f1ToDrop m P) r) (h2ContactTransPhase a w) := by
            funext w
            have hsw := hscale w (-1)
            have hsw' : h2ContactTransPhase a (w.1, -w.2) =
                ((h2ContactTransPhase a w).1, -(h2ContactTransPhase a w).2) := by
              simpa using hsw
            simp only [f1NegMom, f1Piece, f1ToDrop, h2ContactTransOpLift, hsw']
          have huV : AnalyticOnNhd ℂ (fun w => f1NegMom (f1Piece (f1ToDrop m P) r)
              (h2ContactTransPhase a w)) V := fun w hw =>
            AnalyticAt.comp (g := f1NegMom (f1Piece (f1ToDrop m P) r))
              (f := h2ContactTransPhase a) (hu _ hw) (h2_contactTransPhase_ana a w)
          rw [hneg, Prod.mk.eta, ← h2_lapPow_eq_fact_multiSum hOpen k hu _ hq,
            ← h2_lapPow_eq_fact_multiSum hOpenV k huV q hq,
            h2_contactTransPhase_lap a hOpen k hu q hq]
        · rfl
    · intro m P _ d ⟨y, p⟩ _
      simp only [h2ContactTransOpLift, Prod.mk.eta]
      rw [(hphase_inv (y, p)).2.1]
    · intro m P _ d ⟨y, p⟩ _
      simp only [h2ContactTransOpLift, Prod.mk.eta]
      rw [(hphase_inv (y, p)).1]

/-! ### Part 2a & 2b: Weighted Leading Map `S` and Exact Factorization `Φ = T_a ∘ S ∘ R` -/

private lemma h2_J4_sq : h2J4 * h2J4 = -(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [h2J4, Matrix.mul_apply, Fin.sum_univ_four]

private lemma h2_J4_det : h2J4.det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [h2J4, Matrix.det_fin_three, Fin.succAbove]

private lemma h2_J4_transpose : h2J4.transpose = -h2J4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h2J4]

private lemma h2_fromSymp_toSymp (qp : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    h2FromSymp (h2ToSymp qp) = qp := by
  apply Prod.ext <;> (funext i; fin_cases i <;> rfl)

private lemma h2_toSymp_fromSymp (u : Fin 4 → ℂ) :
    h2ToSymp (h2FromSymp u) = u := by
  funext i; fin_cases i <;> rfl

private lemma h2_csp4_symp_form {lam : ℂ} {L : Matrix (Fin 4) (Fin 4) ℂ}
    (hL : h2IsCSp4 lam L) (u v : Fin 4 → ℂ) :
    ((L.mulVec u) 2 * (L.mulVec v) 0 + (L.mulVec u) 3 * (L.mulVec v) 1) -
      ((L.mulVec v) 2 * (L.mulVec u) 0 + (L.mulVec v) 3 * (L.mulVec u) 1) =
    lam * ((u 2 * v 0 + u 3 * v 1) - (v 2 * u 0 + v 3 * u 1)) := by
  have hJvec : ∀ w : Fin 4 → ℂ, h2J4.mulVec w = ![-w 2, -w 3, w 0, w 1] := fun w => by
    funext i; fin_cases i <;> simp [h2J4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h1 : dotProduct u ((L.transpose * h2J4 * L).mulVec v) =
      dotProduct u ((lam • h2J4).mulVec v) := by rw [hL.2]
  have hLhs : dotProduct u ((L.transpose * h2J4 * L).mulVec v) =
      dotProduct (L.mulVec u) (h2J4.mulVec (L.mulVec v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hRhs : (lam • h2J4).mulVec v = lam • (h2J4.mulVec v) := by
    funext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  rw [hLhs, hRhs, dotProduct_smul, smul_eq_mul, hJvec, hJvec] at h1
  simp only [dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h1
  linear_combination h1

private lemma h2_leadingQuad_hasFDeriv {lam : ℂ} {L : Matrix (Fin 4) (Fin 4) ℂ}
    (hL : h2IsCSp4 lam L) (u : Fin 4 → ℂ) :
    HasFDerivAt (h2LeadingQuad lam L)
      ({ toFun := fun v =>
           lam * (u 2 * v 0 + u 3 * v 1) -
             ((L.mulVec u) 2 * (L.mulVec v) 0 + (L.mulVec u) 3 * (L.mulVec v) 1)
         map_add' := fun v w => by
           simp only [Pi.add_apply, Matrix.mulVec_add]; ring
         map_smul' := fun c v => by
           simp only [Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul, RingHom.id_apply]; ring } :
        (Fin 4 → ℂ) →ₗ[ℂ] ℂ).toContinuousLinearMap u := by
  have hcoord : ∀ i : Fin 4, HasFDerivAt (fun x : Fin 4 → ℂ => x i)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i) u := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).hasFDerivAt
  have hLcoord : ∀ i : Fin 4, HasFDerivAt (fun x : Fin 4 → ℂ => (L.mulVec x) i)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).comp
        (Matrix.toLin' L).toContinuousLinearMap) u := fun i => by
    let Li : (Fin 4 → ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).comp
        (Matrix.toLin' L).toContinuousLinearMap
    have hLi : (⇑Li) = fun x : Fin 4 → ℂ => (L.mulVec x) i := by
      funext x; simp [Li]
    simpa only [hLi] using Li.hasFDerivAt (x := u)
  have hraw := ((((hcoord 2).mul (hcoord 0)).add ((hcoord 3).mul (hcoord 1))).const_mul lam).sub
    (((hLcoord 2).mul (hLcoord 0)).add ((hLcoord 3).mul (hLcoord 1))) |>.const_mul (1 / 2 : ℂ)
  refine hraw.congr_fderiv ?_
  ext v
  simp only [_root_.smul_apply, _root_.sub_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_mul]
  have hsym := h2_csp4_symp_form hL u v
  linear_combination (1 / 2 : ℂ) * hsym

private lemma h2_part2a :
    ∀ (lam : ℂ) (L : Matrix (Fin 4) (Fin 4) ℂ), h2IsCSp4 lam L →
      h2LeadingQuad lam L 0 = 0 ∧
      (∀ u v : Fin 4 → ℂ,
        fderiv ℂ (h2LeadingQuad lam L) u v =
          lam * (u 2 * v 0 + u 3 * v 1) -
            ((L.mulVec u) 2 * (L.mulVec v) 0 + (L.mulVec u) 3 * (L.mulVec v) 1)) ∧
      (∀ Q : (Fin 4 → ℂ) → ℂ, Differentiable ℂ Q → Q 0 = 0 →
        (∀ u v : Fin 4 → ℂ,
          fderiv ℂ Q u v =
            lam * (u 2 * v 0 + u 3 * v 1) -
              ((L.mulVec u) 2 * (L.mulVec v) 0 + (L.mulVec u) 3 * (L.mulVec v) 1)) →
        ∀ u : Fin 4 → ℂ, Q u = h2LeadingQuad lam L u) ∧
      h2WeightedLeading lam L 0 = 0 ∧
      (∀ x v : H2ContactPt,
        h2Alpha (h2WeightedLeading lam L x) (fderiv ℂ (h2WeightedLeading lam L) x v) =
          lam * h2Alpha x v) ∧
      IsUnit L.det ∧
      h2IsCSp4 lam⁻¹ L⁻¹ ∧
      ∀ x : H2ContactPt,
        h2WeightedLeading lam⁻¹ L⁻¹ (h2WeightedLeading lam L x) = x ∧
        h2WeightedLeading lam L (h2WeightedLeading lam⁻¹ L⁻¹ x) = x := by
  intro lam L hL
  have hQ0 : h2LeadingQuad lam L 0 = 0 := by simp [h2LeadingQuad]
  have hQfd : ∀ u v : Fin 4 → ℂ,
      fderiv ℂ (h2LeadingQuad lam L) u v =
        lam * (u 2 * v 0 + u 3 * v 1) -
          ((L.mulVec u) 2 * (L.mulVec v) 0 + (L.mulVec u) 3 * (L.mulVec v) 1) := fun u v => by
    rw [(h2_leadingQuad_hasFDeriv hL u).fderiv]; rfl
  have hLdet : IsUnit L.det := by
    have hd := congrArg Matrix.det hL.2
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin,
      h2_J4_det, mul_one, mul_one] at hd
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, zero_mul] at hd
    exact pow_ne_zero 4 hL.1 hd.symm
  have hLinv : h2IsCSp4 lam⁻¹ L⁻¹ := by
    refine ⟨inv_ne_zero hL.1, ?_⟩
    have hmul : L⁻¹.transpose * (L.transpose * h2J4 * L) * L⁻¹ =
        L⁻¹.transpose * (lam • h2J4) * L⁻¹ := by rw [hL.2]
    have hLtr : L⁻¹.transpose * L.transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv L hLdet, Matrix.transpose_one]
    have h1 : h2J4 = lam • (L⁻¹.transpose * h2J4 * L⁻¹) := by
      calc
        h2J4 = (1 : Matrix (Fin 4) (Fin 4) ℂ) * h2J4 * 1 := by simp
        _ = (L⁻¹.transpose * L.transpose) * h2J4 * (L * L⁻¹) := by
            rw [hLtr, Matrix.mul_nonsing_inv L hLdet]
        _ = L⁻¹.transpose * (L.transpose * h2J4 * L) * L⁻¹ := by simp only [Matrix.mul_assoc]
        _ = L⁻¹.transpose * (lam • h2J4) * L⁻¹ := hmul
        _ = lam • (L⁻¹.transpose * h2J4 * L⁻¹) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul]
    calc
      L⁻¹.transpose * h2J4 * L⁻¹ = lam⁻¹ • (lam • (L⁻¹.transpose * h2J4 * L⁻¹)) := by
        rw [smul_smul, inv_mul_cancel₀ hL.1, one_smul]
      _ = lam⁻¹ • h2J4 := by rw [← h1]
  refine ⟨hQ0, hQfd, ?_, ?_, ?_, hLdet, hLinv, ?_⟩
  · -- Uniqueness of Q via FTC on t ↦ Q(t u) - h2LeadingQuad(t u)
    intro Q hQdiff hQzero hQderiv u
    let D : (Fin 4 → ℂ) → ℂ := fun x => Q x - h2LeadingQuad lam L x
    have hDderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => D ((s : ℂ) • u)) 0 t := by
      intro t _
      have hDf : HasFDerivAt D (0 : (Fin 4 → ℂ) →L[ℂ] ℂ) ((t : ℂ) • u) := by
        have h1 := (hQdiff ((t : ℂ) • u)).hasFDerivAt.sub
          (h2_leadingQuad_hasFDeriv hL ((t : ℂ) • u))
        refine h1.congr_fderiv ?_
        ext v
        simp only [_root_.sub_apply, _root_.zero_apply,
          hQderiv ((t : ℂ) • u) v, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, sub_self]
      have hline : HasDerivAt (fun s : ℝ => (s : ℂ) • u) u t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const u
      have hcomp := (hDf.restrictScalars ℝ).comp_hasDerivAt t hline
      have hval : ((0 : (Fin 4 → ℂ) →L[ℂ] ℂ).restrictScalars ℝ) u = 0 := rfl
      rw [hval] at hcomp
      exact hcomp
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℝ => D ((s : ℂ) • u)) (s := Set.Icc (0 : ℝ) 1)
      (f' := fun _ => (0 : ℂ)) (C := 0)
      (fun t ht => (hDderiv t ht).hasDerivWithinAt)
      (fun _ _ => by simp) (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, Complex.ofReal_one, one_smul,
      Complex.ofReal_zero, zero_smul] at hmvt
    have hD0 : D 0 = 0 := by simp [D, hQzero, hQ0]
    have hDu : D u = 0 := hmvt.trans hD0
    exact sub_eq_zero.mp hDu
  · apply Prod.ext
    · have h0 : h2ToSymp (0 : (Fin 2 → ℂ) × (Fin 2 → ℂ)) = 0 := by
        funext i; fin_cases i <;> rfl
      simp only [h2WeightedLeading, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add, h0, hQ0]
    · apply Prod.ext <;> (funext i; fin_cases i <;>
        simp [h2WeightedLeading, h2FromSymp, h2ToSymp, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
  · intro x v
    let toSympCLM : H2ContactPt →L[ℂ] (Fin 4 → ℂ) :=
      ({ toFun := fun y => h2ToSymp y.2
         map_add' := fun y z => by funext i; fin_cases i <;> rfl
         map_smul' := fun c y => by funext i; fin_cases i <;> rfl } :
        H2ContactPt →ₗ[ℂ] (Fin 4 → ℂ)).toContinuousLinearMap
    let fromSympCLM : (Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
      ({ toFun := h2FromSymp
         map_add' := fun a b => by apply Prod.ext <;> (funext i; fin_cases i <;> rfl)
         map_smul' := fun c a => by apply Prod.ext <;> (funext i; fin_cases i <;> rfl) } :
        (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ)).toContinuousLinearMap
    have htoSymp_eq : (⇑toSympCLM) = fun y : H2ContactPt => h2ToSymp y.2 := by
      funext y; simp [toSympCLM]
    have hfromSymp_eq : (⇑fromSympCLM) = h2FromSymp := by
      funext u; simp [fromSympCLM]
    have hfd1 : HasFDerivAt (fun y : H2ContactPt => (h2WeightedLeading lam L y).1)
        ((lam • ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))) +
          (fderiv ℂ (h2LeadingQuad lam L) (h2ToSymp x.2)).comp toSympCLM) x := by
      have ha : HasFDerivAt (fun y : H2ContactPt => lam * y.1)
          (lam • ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))) x :=
        hasFDerivAt_fst.const_mul lam
      have hb : HasFDerivAt (fun y : H2ContactPt => h2LeadingQuad lam L (h2ToSymp y.2))
          ((fderiv ℂ (h2LeadingQuad lam L) (h2ToSymp x.2)).comp toSympCLM) x := by
        have h1 := (h2_leadingQuad_hasFDeriv hL (toSympCLM x)).differentiableAt.hasFDerivAt.comp x
          toSympCLM.hasFDerivAt
        simpa only [Function.comp_def, htoSymp_eq] using h1
      exact ha.add hb
    have hfd2 : HasFDerivAt (fun y : H2ContactPt => (h2WeightedLeading lam L y).2)
        ((fromSympCLM.comp (Matrix.toLin' L).toContinuousLinearMap).comp toSympCLM) x := by
      have h1 := ((fromSympCLM.comp (Matrix.toLin' L).toContinuousLinearMap).comp toSympCLM).hasFDerivAt
        (x := x)
      have hfun : ⇑((fromSympCLM.comp (Matrix.toLin' L).toContinuousLinearMap).comp toSympCLM) =
          fun y : H2ContactPt => (h2WeightedLeading lam L y).2 := by
        funext y
        simp only [ContinuousLinearMap.comp_apply, htoSymp_eq, hfromSymp_eq,
          LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, h2WeightedLeading]
      rwa [hfun] at h1
    have hfd := hfd1.prodMk hfd2
    have hfd_eq : fderiv ℂ (h2WeightedLeading lam L) x = _ := hfd.fderiv
    rw [hfd_eq]
    simp only [h2Alpha, h2WeightedLeading, ContinuousLinearMap.prod_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      htoSymp_eq, hfromSymp_eq, smul_eq_mul, hQfd]
    simp only [h2FromSymp, h2ToSymp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · intro x
    have hquad_cancel : ∀ (u : Fin 4 → ℂ),
        lam⁻¹ * h2LeadingQuad lam L u + h2LeadingQuad lam⁻¹ L⁻¹ (L.mulVec u) = 0 := fun u => by
      simp only [h2LeadingQuad, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hLdet,
        Matrix.one_mulVec]
      field_simp [hL.1]
      ring
    have hquad_cancel' : ∀ (u : Fin 4 → ℂ),
        lam * h2LeadingQuad lam⁻¹ L⁻¹ u + h2LeadingQuad lam L (L⁻¹.mulVec u) = 0 := fun u => by
      simp only [h2LeadingQuad, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hLdet,
        Matrix.one_mulVec]
      field_simp [hL.1]
      ring
    refine ⟨?_, ?_⟩
    · apply Prod.ext
      · simp only [h2WeightedLeading, h2_toSymp_fromSymp]
        have hc := hquad_cancel (h2ToSymp x.2)
        have hli : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hL.1
        linear_combination x.1 * hli + hc
      · simp only [h2WeightedLeading, h2_toSymp_fromSymp, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul L hLdet, Matrix.one_mulVec, h2_fromSymp_toSymp]
    · apply Prod.ext
      · simp only [h2WeightedLeading, h2_toSymp_fromSymp]
        have hc := hquad_cancel' (h2ToSymp x.2)
        have hli : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hL.1
        linear_combination x.1 * hli + hc
      · simp only [h2WeightedLeading, h2_toSymp_fromSymp, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv L hLdet, Matrix.one_mulVec, h2_fromSymp_toSymp]

private lemma h2_part2b :
    ∀ (Phi : H2ContactPt → H2ContactPt) (mu : H2ContactPt → ℂ),
      AnalyticAt ℂ Phi 0 → AnalyticAt ℂ mu 0 → mu 0 ≠ 0 →
      (∀ᶠ x in 𝓝 (0 : H2ContactPt), ∀ v : H2ContactPt,
        h2Alpha (Phi x) (fderiv ℂ Phi x v) = mu x * h2Alpha x v) →
      ∃ (L : Matrix (Fin 4) (Fin 4) ℂ) (R : H2ContactPt → H2ContactPt),
        h2IsCSp4 (mu 0) L ∧
        h2HasWeightedLeadingId R ∧
        (∀ᶠ x in 𝓝 (0 : H2ContactPt),
          Phi x = h2ContactTrans (Phi 0) (h2WeightedLeading (mu 0) L (R x))) ∧
        (∀ᶠ x in 𝓝 (0 : H2ContactPt), ∀ v : H2ContactPt,
          h2Alpha (R x) (fderiv ℂ R x v) = ((mu 0)⁻¹ * mu x) * h2Alpha x v) := by
  intro Phi mu hPhi hmu hmu0 hcont
  let a : H2ContactPt := Phi 0
  let aInv : H2ContactPt :=
    (-a.1 - (a.2.2 0 * a.2.1 0 + a.2.2 1 * a.2.1 1), fun i => -a.2.1 i, fun i => -a.2.2 i)
  have hTa := h2_part1 a
  let Psi : H2ContactPt → H2ContactPt := fun x => h2ContactTrans aInv (Phi x)
  have hPsi0 : Psi 0 = 0 := by
    have h1 := (hTa.2.1 0).1
    simpa only [Psi, a, hTa.1] using h1
  have hTaInv_ana : ∀ y : H2ContactPt, AnalyticAt ℂ (h2ContactTrans aInv) y :=
    (h2_part1 aInv).2.2.1
  have hPsi_ana : AnalyticAt ℂ Psi 0 :=
    AnalyticAt.comp (g := h2ContactTrans aInv) (f := Phi) (hTaInv_ana a) hPhi
  have hPsi_cont : ∀ᶠ x in 𝓝 (0 : H2ContactPt), ∀ v : H2ContactPt,
      h2Alpha (Psi x) (fderiv ℂ Psi x v) = mu x * h2Alpha x v := by
    filter_upwards [hcont, hPhi.eventually_analyticAt] with x hx hPhix v
    have hfd : fderiv ℂ Psi x = (fderiv ℂ (h2ContactTrans aInv) (Phi x)).comp (fderiv ℂ Phi x) :=
      ((hTaInv_ana (Phi x)).differentiableAt.hasFDerivAt.comp x
        hPhix.differentiableAt.hasFDerivAt).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, (h2_part1 aInv).2.2.2.1 (Phi x) (fderiv ℂ Phi x v), hx v]
  let f : H2ContactPt → ℂ := fun x => (Psi x).1
  let g : H2ContactPt → (Fin 2 → ℂ) × (Fin 2 → ℂ) := fun x => (Psi x).2
  have hf_ana : AnalyticAt ℂ f 0 :=
    ((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).analyticAt (Psi 0)).comp hPsi_ana
  have hg_ana : AnalyticAt ℂ g 0 :=
    ((ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).analyticAt (Psi 0)).comp hPsi_ana
  have hg0 : g 0 = 0 := congrArg Prod.snd hPsi0
  -- First jet of f at 0
  have hf_fd0 : ∀ v : H2ContactPt, fderiv ℂ f 0 v = mu 0 * v.1 := fun v => by
    have h0 := hPsi_cont.self_of_nhds v
    have hfd_fst : (fderiv ℂ Psi 0 v).1 = fderiv ℂ f 0 v := by
      have := (hasFDerivAt_fst.comp 0 hPsi_ana.differentiableAt.hasFDerivAt).fderiv
      change ((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).comp (fderiv ℂ Psi 0)) v = _
      rw [← this]; rfl
    simp only [hPsi0, h2Alpha, Prod.snd_zero, Pi.zero_apply, zero_mul, add_zero] at h0
    rw [← hfd_fst, h0]
  -- Define L from the (q, p)-block of Dg(0)
  let L : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j => h2ToSymp (fderiv ℂ g 0 (0, h2FromSymp (Pi.single j 1))) i
  have hL_mulVec : ∀ u : Fin 4 → ℂ,
      L.mulVec u = h2ToSymp (fderiv ℂ g 0 (0, h2FromSymp u)) := fun u => by
    have hu_sum : (0, h2FromSymp u) =
        ∑ j : Fin 4, u j • ((0 : ℂ), h2FromSymp (Pi.single j (1 : ℂ))) := by
      apply Prod.ext
      · simp [Fin.sum_univ_four]
      · apply Prod.ext <;> (funext i; fin_cases i <;>
          simp [h2FromSymp, Fin.sum_univ_four])
    ext i
    rw [hu_sum, map_sum]
    simp only [map_smul, Matrix.mulVec, dotProduct, L, Matrix.of_apply, Fin.sum_univ_four]
    fin_cases i <;> simp [h2ToSymp] <;> ring
  -- Second-jet identity from differentiating Psi^* α = mu * α in direction w = (0, u2) at 0
  have h2jet : ∀ (u1 u2 : Fin 4 → ℂ),
      fderiv ℂ (fun x => fderiv ℂ f x (0, h2FromSymp u1)) 0 (0, h2FromSymp u2) +
        ((L.mulVec u2) 2 * (L.mulVec u1) 0 + (L.mulVec u2) 3 * (L.mulVec u1) 1) =
      mu 0 * (u2 2 * u1 0 + u2 3 * u1 1) := by
    intro u1 u2
    let v1 : H2ContactPt := (0, h2FromSymp u1)
    let v2 : H2ContactPt := (0, h2FromSymp u2)
    have hEq : (fun x => h2Alpha (Psi x) (fderiv ℂ Psi x v1)) =ᶠ[𝓝 (0 : H2ContactPt)]
        (fun x => mu x * h2Alpha x v1) :=
      hPsi_cont.mono fun x hx => hx v1
    have hfd_eq := congrArg (fun T : H2ContactPt →L[ℂ] ℂ => T v2) hEq.fderiv_eq
    -- Compute RHS derivative at 0 along v2
    let Lα : H2ContactPt →L[ℂ] ℂ :=
      ({ toFun := fun w => w.2.2 0 * v1.2.1 0 + w.2.2 1 * v1.2.1 1
         map_add' := fun a b => by simp only [Prod.snd_add, Pi.add_apply]; ring
         map_smul' := fun c a => by
           simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
        H2ContactPt →ₗ[ℂ] ℂ).toContinuousLinearMap
    have halpha_fd : HasFDerivAt (fun x : H2ContactPt => h2Alpha x v1) Lα 0 := by
      have hα_eq : (fun x : H2ContactPt => h2Alpha x v1) = fun x => Lα x + v1.1 := by
        funext x; simp [h2Alpha, Lα]; ring
      rw [hα_eq]; exact Lα.hasFDerivAt.add_const v1.1
    have hrhs_fd := hmu.differentiableAt.hasFDerivAt.mul halpha_fd
    have hrhs : fderiv ℂ (fun x => mu x * h2Alpha x v1) 0 v2 =
        mu 0 * (u2 2 * u1 0 + u2 3 * u1 1) := by
      have hfd_r : fderiv ℂ (fun x => mu x * h2Alpha x v1) 0 =
          mu 0 • Lα + h2Alpha 0 v1 • fderiv ℂ mu 0 := hrhs_fd.fderiv
      rw [hfd_r]
      simp only [_root_.add_apply, _root_.smul_apply, Lα,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
        h2Alpha, v1, v2, h2FromSymp, Prod.snd_zero, Pi.zero_apply, zero_mul,
        add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    -- Compute LHS derivative at 0 along v2
    have hPsi_split : (fun x => h2Alpha (Psi x) (fderiv ℂ Psi x v1)) =ᶠ[𝓝 (0 : H2ContactPt)]
        (fun x => fderiv ℂ f x v1 +
          (g x).2 0 * (fderiv ℂ g x v1).1 0 + (g x).2 1 * (fderiv ℂ g x v1).1 1) := by
      filter_upwards [hPsi_ana.eventually_analyticAt] with x hPsix
      have h1 : (fderiv ℂ Psi x v1).1 = fderiv ℂ f x v1 := by
        have := (hasFDerivAt_fst.comp x hPsix.differentiableAt.hasFDerivAt).fderiv
        change ((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).comp (fderiv ℂ Psi x)) v1 = _
        rw [← this]; rfl
      have h2 : (fderiv ℂ Psi x v1).2 = fderiv ℂ g x v1 := by
        have := (hasFDerivAt_snd.comp x hPsix.differentiableAt.hasFDerivAt).fderiv
        change ((ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).comp (fderiv ℂ Psi x)) v1 = _
        rw [← this]; rfl
      simp only [h2Alpha, h1, h2, g]
    have hfg1 : AnalyticAt ℂ (fun x => fderiv ℂ f x v1) 0 :=
      DirectionalDerivatives.analyticAt_directional hf_ana v1
    have hg_proj : ∀ (k : Fin 2), AnalyticAt ℂ (fun x => (g x).2 k) 0 ∧
        AnalyticAt ℂ (fun x => (fderiv ℂ g x v1).1 k) 0 := fun k => by
      refine ⟨?_, ?_⟩
      · exact (((ContinuousLinearMap.proj (R := ℂ) k).comp
          (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).analyticAt (g 0)).comp hg_ana
      · obtain ⟨p, r, hp⟩ := hg_ana
        exact ((((ContinuousLinearMap.proj (R := ℂ) k).comp
          (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
            (ContinuousLinearMap.apply ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)) v1)).comp_hasFPowerSeriesOnBall
              hp.fderiv).analyticAt
    have hfd_g2 : ∀ k : Fin 2, fderiv ℂ (fun x => (g x).2 k) 0 v2 = (fderiv ℂ g 0 v2).2 k :=
      fun k => by
        let P := (ContinuousLinearMap.proj (R := ℂ) k).comp
          (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))
        have h := (P.hasFDerivAt.comp 0 hg_ana.differentiableAt.hasFDerivAt).fderiv
        change fderiv ℂ (P ∘ g) 0 v2 = P (fderiv ℂ g 0 v2)
        rw [h]; rfl
    have hlhs : fderiv ℂ (fun x => h2Alpha (Psi x) (fderiv ℂ Psi x v1)) 0 v2 =
        fderiv ℂ (fun x => fderiv ℂ f x v1) 0 v2 +
          ((L.mulVec u2) 2 * (L.mulVec u1) 0 + (L.mulVec u2) 3 * (L.mulVec u1) 1) := by
      rw [hPsi_split.fderiv_eq]
      have hd0 := ((hg_proj 0).1.differentiableAt.hasFDerivAt.mul
        (hg_proj 0).2.differentiableAt.hasFDerivAt)
      have hd1 := ((hg_proj 1).1.differentiableAt.hasFDerivAt.mul
        (hg_proj 1).2.differentiableAt.hasFDerivAt)
      have htot := (hfg1.differentiableAt.hasFDerivAt.add hd0).add hd1
      have htot_eq : fderiv ℂ (fun x => fderiv ℂ f x v1 +
          (g x).2 0 * (fderiv ℂ g x v1).1 0 + (g x).2 1 * (fderiv ℂ g x v1).1 1) 0 = _ := htot.fderiv
      rw [htot_eq]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
        hg0, Prod.snd_zero, Pi.zero_apply, zero_mul, zero_add, hfd_g2]
      have hLu1 := hL_mulVec u1
      have hLu2 := hL_mulVec u2
      have h10 : (L.mulVec u1) 0 = (fderiv ℂ g 0 v1).1 0 := by rw [hLu1]; rfl
      have h11 : (L.mulVec u1) 1 = (fderiv ℂ g 0 v1).1 1 := by rw [hLu1]; rfl
      have h22 : (L.mulVec u2) 2 = (fderiv ℂ g 0 v2).2 0 := by rw [hLu2]; rfl
      have h23 : (L.mulVec u2) 3 = (fderiv ℂ g 0 v2).2 1 := by rw [hLu2]; rfl
      rw [h10, h11, h22, h23]; ring
    rw [← hlhs, hfd_eq, hrhs]
  -- Deduce h2IsCSp4 (mu 0) L by antisymmetrizing h2jet
  have hCSp4 : h2IsCSp4 (mu 0) L := by
    refine ⟨hmu0, ?_⟩
    ext i j
    let ei : Fin 4 → ℂ := Pi.single i (1 : ℂ)
    let ej : Fin 4 → ℂ := Pi.single j (1 : ℂ)
    have h1 := h2jet ej ei
    have h2 := h2jet ei ej
    have hsym : fderiv ℂ (fun x => fderiv ℂ f x (0, h2FromSymp ej)) 0 (0, h2FromSymp ei) =
        fderiv ℂ (fun x => fderiv ℂ f x (0, h2FromSymp ei)) 0 (0, h2FromSymp ej) :=
      DirectionalDerivatives.directional_commute hf_ana (0, h2FromSymp ei) (0, h2FromSymp ej)
    have hdiff : ((L.mulVec ei) 2 * (L.mulVec ej) 0 + (L.mulVec ei) 3 * (L.mulVec ej) 1) -
        ((L.mulVec ej) 2 * (L.mulVec ei) 0 + (L.mulVec ej) 3 * (L.mulVec ei) 1) =
        mu 0 * ((ei 2 * ej 0 + ei 3 * ej 1) - (ej 2 * ei 0 + ej 3 * ei 1)) := by
      linear_combination h1 - h2 - hsym
    have hLij : (L.transpose * h2J4 * L) i j =
        ((L.mulVec ei) 2 * (L.mulVec ej) 0 + (L.mulVec ei) 3 * (L.mulVec ej) 1) -
        ((L.mulVec ej) 2 * (L.mulVec ei) 0 + (L.mulVec ej) 3 * (L.mulVec ei) 1) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, h2J4, ei, ej, Pi.single_apply]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [hLij, hdiff]
    fin_cases i <;> fin_cases j <;> simp [h2J4, ei, ej]
  have h2a := h2_part2a (mu 0) L hCSp4
  let R : H2ContactPt → H2ContactPt := fun x => h2WeightedLeading (mu 0)⁻¹ L⁻¹ (Psi x)
  have hSinv_ana : ∀ y : H2ContactPt, AnalyticAt ℂ (h2WeightedLeading (mu 0)⁻¹ L⁻¹) y := fun y => by
    have h1 : AnalyticAt ℂ (fun z : H2ContactPt => (h2WeightedLeading (mu 0)⁻¹ L⁻¹ z).1) y := by
      have ha : AnalyticAt ℂ (fun z : H2ContactPt => (mu 0)⁻¹ * z.1) y :=
        analyticAt_const.mul analyticAt_fst
      have hcoord : ∀ k : Fin 4, AnalyticAt ℂ (fun z : H2ContactPt => h2ToSymp z.2 k) y := fun k => by
        fin_cases k
        · exact ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).comp
            ((ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).comp
              (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))))).analyticAt y
        · exact ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).comp
            ((ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).comp
              (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))))).analyticAt y
        · exact ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).comp
            ((ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).comp
              (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))))).analyticAt y
        · exact ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).comp
            ((ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).comp
              (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))))).analyticAt y
      have hLc : ∀ k : Fin 4,
          AnalyticAt ℂ (fun z : H2ContactPt => (L⁻¹.mulVec (h2ToSymp z.2)) k) y := fun k => by
        have : (fun z : H2ContactPt => (L⁻¹.mulVec (h2ToSymp z.2)) k) =
            fun z => ∑ j : Fin 4, L⁻¹ k j * h2ToSymp z.2 j := by
          funext z; simp [Matrix.mulVec, dotProduct]
        rw [this]
        exact h2_analyticAt_sum _ _ _ fun j _ => analyticAt_const.mul (hcoord j)
      have hb : AnalyticAt ℂ (fun z : H2ContactPt => h2LeadingQuad (mu 0)⁻¹ L⁻¹ (h2ToSymp z.2)) y :=
        analyticAt_const.mul
          ((analyticAt_const.mul (((hcoord 2).mul (hcoord 0)).add ((hcoord 3).mul (hcoord 1)))).sub
            (((hLc 2).mul (hLc 0)).add ((hLc 3).mul (hLc 1))))
      exact ha.add hb
    have h2 : AnalyticAt ℂ (fun z : H2ContactPt => (h2WeightedLeading (mu 0)⁻¹ L⁻¹ z).2) y := by
      let T : H2ContactPt →L[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
        ({ toFun := fun z => h2FromSymp (L⁻¹.mulVec (h2ToSymp z.2))
           map_add' := fun z1 z2 => by
             have hts : h2ToSymp (z1 + z2).2 = h2ToSymp z1.2 + h2ToSymp z2.2 := by
               funext i; fin_cases i <;> rfl
             rw [hts, Matrix.mulVec_add]
             apply Prod.ext <;> (funext i; fin_cases i <;> rfl)
           map_smul' := fun c z => by
             have hts : h2ToSymp (c • z).2 = c • h2ToSymp z.2 := by
               funext i; fin_cases i <;> rfl
             rw [hts, Matrix.mulVec_smul]
             apply Prod.ext <;> (funext i; fin_cases i <;> rfl) } :
          H2ContactPt →ₗ[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ)).toContinuousLinearMap
      have hTeq : (⇑T) = fun z : H2ContactPt => (h2WeightedLeading (mu 0)⁻¹ L⁻¹ z).2 := by
        funext z; simp [T, h2WeightedLeading]
      rw [← hTeq]
      exact T.analyticAt y
    exact h2_analyticAt_prod h1 h2
  have hR_ana : AnalyticAt ℂ R 0 :=
    AnalyticAt.comp (g := h2WeightedLeading (mu 0)⁻¹ L⁻¹) (f := Psi) (hSinv_ana (Psi 0)) hPsi_ana
  have hR0 : R 0 = 0 := by simp [R, hPsi0, (h2_part2a (mu 0)⁻¹ L⁻¹ h2a.2.2.2.2.2.2.1).2.2.2.1]
  have hR_fd1 : ∀ v : H2ContactPt, fderiv ℂ (fun x => (R x).1) 0 v = v.1 := by
    intro v
    let toS : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
      ({ toFun := h2ToSymp
         map_add' := fun a b => by funext i; fin_cases i <;> rfl
         map_smul' := fun c a => by funext i; fin_cases i <;> rfl } :
        (Fin 2 → ℂ) × (Fin 2 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)).toContinuousLinearMap
    have htoS : (⇑toS) = h2ToSymp := by funext y; simp [toS]
    have h0g : h2ToSymp (g 0) = 0 := by rw [hg0]; funext i; fin_cases i <;> rfl
    have hfdQ : HasFDerivAt (h2LeadingQuad (mu 0)⁻¹ L⁻¹)
        (0 : (Fin 4 → ℂ) →L[ℂ] ℂ) (toS (g 0)) := by
      rw [htoS]
      refine (h2_leadingQuad_hasFDeriv h2a.2.2.2.2.2.2.1 (h2ToSymp (g 0))).congr_fderiv ?_
      ext w
      simp [h0g]
    have hQinv_fd : HasFDerivAt (fun x => h2LeadingQuad (mu 0)⁻¹ L⁻¹ (h2ToSymp (g x)))
        (0 : H2ContactPt →L[ℂ] ℂ) 0 := by
      have h1 := hfdQ.comp 0 (toS.hasFDerivAt.comp 0 hg_ana.differentiableAt.hasFDerivAt)
      simpa only [Function.comp_def, htoS, ContinuousLinearMap.zero_comp] using h1
    have hR1 : (fun x => (R x).1) =
        fun x => (mu 0)⁻¹ * f x + h2LeadingQuad (mu 0)⁻¹ L⁻¹ (h2ToSymp (g x)) := rfl
    have hfd_tot := (hf_ana.differentiableAt.hasFDerivAt.const_mul (mu 0)⁻¹).add hQinv_fd
    have hfd_eq : fderiv ℂ (fun x => (mu 0)⁻¹ * f x + h2LeadingQuad (mu 0)⁻¹ L⁻¹ (h2ToSymp (g x))) 0 =
        (mu 0)⁻¹ • fderiv ℂ f 0 + 0 := hfd_tot.fderiv
    rw [hR1, hfd_eq]
    simp only [add_zero, _root_.smul_apply, smul_eq_mul, hf_fd0 v, ← mul_assoc,
      inv_mul_cancel₀ hmu0, one_mul]
  refine ⟨L, R, hCSp4, ⟨hR_ana, hR0, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- fderiv (R ·).2 0 (0, u) = u
    intro u
    let T : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
      ({ toFun := fun y => h2FromSymp (L⁻¹.mulVec (h2ToSymp y))
         map_add' := fun a b => by
           have hts : h2ToSymp (a + b) = h2ToSymp a + h2ToSymp b := by
             funext i; fin_cases i <;> rfl
           rw [hts, Matrix.mulVec_add]; apply Prod.ext <;> (funext i; fin_cases i <;> rfl)
         map_smul' := fun c a => by
           have hts : h2ToSymp (c • a) = c • h2ToSymp a := by
             funext i; fin_cases i <;> rfl
           rw [hts, Matrix.mulVec_smul]; apply Prod.ext <;> (funext i; fin_cases i <;> rfl) } :
        (Fin 2 → ℂ) × (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ)).toContinuousLinearMap
    have hT : ∀ y, T y = h2FromSymp (L⁻¹.mulVec (h2ToSymp y)) := fun y => by simp [T]
    have hfd : fderiv ℂ (fun x => (R x).2) 0 = T.comp (fderiv ℂ g 0) := by
      have hfun : (⇑T ∘ g) = fun x => (R x).2 := by
        funext x; exact hT (g x)
      have h1 := (T.hasFDerivAt.comp 0 hg_ana.differentiableAt.hasFDerivAt).fderiv
      rwa [hfun] at h1
    rw [hfd, ContinuousLinearMap.comp_apply, hT]
    have hu : ((0 : ℂ), u) = ((0 : ℂ), h2FromSymp (h2ToSymp u)) := by rw [h2_fromSymp_toSymp]
    rw [hu, ← hL_mulVec (h2ToSymp u), Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul L h2a.2.2.2.2.2.1, Matrix.one_mulVec, h2_fromSymp_toSymp]
  · simpa using hR_fd1 (1, 0, 0)
  · intro u; simpa using hR_fd1 (0, u)
  · -- iteratedDeriv 2 (fun s => (R (0, s • u)).1) 0 = 0
    intro u
    let u4 : Fin 4 → ℂ := h2ToSymp u
    let v : H2ContactPt := (0, u)
    have hline : ∀ s : ℂ, ((0 : ℂ), (fun i => s * u.1 i), (fun i => s * u.2 i)) = s • v := fun s => by
      apply Prod.ext
      · simp [v]
      · rfl
    simp_rw [hline]
    have hiter_f : iteratedDeriv 2 (fun s : ℂ => f (s • v)) 0 =
        fderiv ℂ (fun x => fderiv ℂ f x v) 0 v := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun s : ℂ => f (s • v)) =ᶠ[𝓝 (0 : ℂ)]
          (fun s : ℂ => fderiv ℂ f (s • v) v) := by
        have hev : ∀ᶠ s in 𝓝 (0 : ℂ), AnalyticAt ℂ f (s • v) := by
          have hc : ContinuousAt (fun s : ℂ => s • v) 0 := (continuous_id.smul continuous_const).continuousAt
          have hf0 : ∀ᶠ y in 𝓝 ((0 : ℂ) • v), AnalyticAt ℂ f y := by
            rw [zero_smul]; exact hf_ana.eventually_analyticAt
          exact hc.eventually hf0
        filter_upwards [hev] with s hs
        have hlin : HasDerivAt (fun t : ℂ => t • v) v s := by
          simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const v
        exact (hs.differentiableAt.hasFDerivAt.comp_hasDerivAt s hlin).deriv
      rw [hd1.deriv_eq]
      have hlin0 : HasDerivAt (fun t : ℂ => t • v) v 0 := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℂ)).smul_const v
      have hda : HasFDerivAt (fun x => fderiv ℂ f x v)
          (fderiv ℂ (fun x => fderiv ℂ f x v) 0) ((0 : ℂ) • v) := by
        rw [zero_smul]
        exact (DirectionalDerivatives.analyticAt_directional hf_ana v).differentiableAt.hasFDerivAt
      exact (hda.comp_hasDerivAt 0 hlin0).deriv
    have hiter_q : iteratedDeriv 2 (fun s : ℂ => h2LeadingQuad (mu 0)⁻¹ L⁻¹ (h2ToSymp (g (s • v)))) 0 =
        2 * h2LeadingQuad (mu 0)⁻¹ L⁻¹ (L.mulVec u4) := by
      let Qinv : (Fin 4 → ℂ) → ℂ := h2LeadingQuad (mu 0)⁻¹ L⁻¹
      let h : ℂ → Fin 4 → ℂ := fun s => h2ToSymp (g (s • v))
      have hh0 : h 0 = 0 := by funext i; fin_cases i <;> simp [h, hg0, h2ToSymp]
      let toS : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
        ({ toFun := h2ToSymp
           map_add' := fun a b => by funext i; fin_cases i <;> rfl
           map_smul' := fun c a => by funext i; fin_cases i <;> rfl } :
          (Fin 2 → ℂ) × (Fin 2 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)).toContinuousLinearMap
      have htoS : (⇑toS) = h2ToSymp := by funext y; simp [toS]
      have hh_ana : AnalyticAt ℂ h 0 := by
        have hlin : AnalyticAt ℂ (fun s : ℂ => s • v) 0 := analyticAt_id.smul analyticAt_const
        have hg0' : AnalyticAt ℂ g ((0 : ℂ) • v) := by rw [zero_smul]; exact hg_ana
        have hg_s : AnalyticAt ℂ (fun s : ℂ => g (s • v)) 0 :=
          AnalyticAt.comp (g := g) (f := fun s : ℂ => s • v) hg0' hlin
        simpa only [Function.comp_def, htoS] using (toS.analyticAt _).comp hg_s
      have hhd0 : deriv h 0 = L.mulVec u4 := by
        have hlin0 : HasDerivAt (fun t : ℂ => t • v) v 0 := by
          simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℂ)).smul_const v
        have hdg : HasFDerivAt (fun x => toS (g x)) (toS.comp (fderiv ℂ g 0)) ((0 : ℂ) • v) := by
          rw [zero_smul]
          exact toS.hasFDerivAt.comp 0 hg_ana.differentiableAt.hasFDerivAt
        have h1 : HasDerivAt h (toS (fderiv ℂ g 0 v)) 0 := by
          have := hdg.comp_hasDerivAt 0 hlin0
          simpa only [Function.comp_def, htoS, ContinuousLinearMap.comp_apply] using this
        rw [h1.deriv, htoS]
        have hv' : v = (0, h2FromSymp u4) := by
          simp [v, u4, h2_fromSymp_toSymp]
        rw [hv', ← hL_mulVec u4]
      -- Compute iteratedDeriv 2 of quadratic Qinv ∘ h at 0 via product rule
      have hprod2 : ∀ (p q : ℂ → ℂ), AnalyticAt ℂ p 0 → AnalyticAt ℂ q 0 → p 0 = 0 → q 0 = 0 →
          iteratedDeriv 2 (fun s => p s * q s) 0 = 2 * deriv p 0 * deriv q 0 := by
        intro p q hp hq hp0 hq0
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hd : deriv (fun s => p s * q s) =ᶠ[𝓝 (0 : ℂ)]
            (fun s => deriv p s * q s + p s * deriv q s) := by
          filter_upwards [hp.eventually_analyticAt, hq.eventually_analyticAt] with s hps hqs
          exact (hps.differentiableAt.hasDerivAt.mul hqs.differentiableAt.hasDerivAt).deriv
        rw [hd.deriv_eq]
        have hp' : AnalyticAt ℂ (deriv p) 0 := hp.deriv
        have hq' : AnalyticAt ℂ (deriv q) 0 := hq.deriv
        have hd2 := (hp'.differentiableAt.hasDerivAt.mul hq.differentiableAt.hasDerivAt).add
          (hp.differentiableAt.hasDerivAt.mul hq'.differentiableAt.hasDerivAt)
        have hd2_eq : deriv (fun s => deriv p s * q s + p s * deriv q s) 0 = _ := hd2.deriv
        rw [hd2_eq, hp0, hq0]; ring
      have hc_ana : ∀ k : Fin 4, AnalyticAt ℂ (fun s => h s k) 0 := fun k =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).analyticAt (h 0)).comp hh_ana
      have hc_zero : ∀ k : Fin 4, h 0 k = 0 := fun k => by rw [hh0]; rfl
      have hc_deriv : ∀ k : Fin 4, deriv (fun s => h s k) 0 = (L.mulVec u4) k := fun k => by
        have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).hasFDerivAt.comp_hasDerivAt 0
          hh_ana.differentiableAt.hasDerivAt).deriv
        rw [hhd0] at h1; exact h1
      have hLc_ana : ∀ k : Fin 4, AnalyticAt ℂ (fun s => (L⁻¹.mulVec (h s)) k) 0 := fun k => by
        let Lk : (Fin 4 → ℂ) →L[ℂ] ℂ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).comp
            (Matrix.toLin' L⁻¹).toContinuousLinearMap
        have hLk : (⇑Lk) = fun x : Fin 4 → ℂ => (L⁻¹.mulVec x) k := by funext x; simp [Lk]
        simpa only [Function.comp_def, hLk] using (Lk.analyticAt (h 0)).comp hh_ana
      have hLc_zero : ∀ k : Fin 4, (L⁻¹.mulVec (h 0)) k = 0 := fun k => by
        rw [hh0, Matrix.mulVec_zero]; rfl
      have hLc_deriv : ∀ k : Fin 4, deriv (fun s => (L⁻¹.mulVec (h s)) k) 0 =
          (L⁻¹.mulVec (L.mulVec u4)) k := fun k => by
        let Lk : (Fin 4 → ℂ) →L[ℂ] ℂ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).comp
            (Matrix.toLin' L⁻¹).toContinuousLinearMap
        have hLk : (⇑Lk) = fun x : Fin 4 → ℂ => (L⁻¹.mulVec x) k := by funext x; simp [Lk]
        have h1 := (Lk.hasFDerivAt.comp_hasDerivAt 0 hh_ana.differentiableAt.hasDerivAt).deriv
        simpa only [Function.comp_def, hLk, hhd0] using h1
      have hlin2 : ∀ (c : ℂ) (F : ℂ → ℂ), AnalyticAt ℂ F 0 →
          iteratedDeriv 2 (fun s => c * F s) 0 = c * iteratedDeriv 2 F 0 := fun c F hF => by
        rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
        have h1 : deriv (fun s => c * F s) =ᶠ[𝓝 (0 : ℂ)] fun s => c * deriv F s :=
          hF.eventually_analyticAt.mono fun s hs =>
            (hs.differentiableAt.hasDerivAt.const_mul c).deriv
        rw [h1.deriv_eq]
        exact (hF.deriv.differentiableAt.hasDerivAt.const_mul c).deriv
      have hadd2 : ∀ (F G : ℂ → ℂ), AnalyticAt ℂ F 0 → AnalyticAt ℂ G 0 →
          iteratedDeriv 2 (fun s => F s + G s) 0 = iteratedDeriv 2 F 0 + iteratedDeriv 2 G 0 :=
        fun F G hF hG => by
          rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
            iteratedDeriv_succ, iteratedDeriv_one]
          have h1 : deriv (fun s => F s + G s) =ᶠ[𝓝 (0 : ℂ)] fun s => deriv F s + deriv G s :=
            (hF.eventually_analyticAt.and hG.eventually_analyticAt).mono fun s hs =>
              (hs.1.differentiableAt.hasDerivAt.add hs.2.differentiableAt.hasDerivAt).deriv
          rw [h1.deriv_eq]
          exact (hF.deriv.differentiableAt.hasDerivAt.add hG.deriv.differentiableAt.hasDerivAt).deriv
      have hsub2 : ∀ (F G : ℂ → ℂ), AnalyticAt ℂ F 0 → AnalyticAt ℂ G 0 →
          iteratedDeriv 2 (fun s => F s - G s) 0 = iteratedDeriv 2 F 0 - iteratedDeriv 2 G 0 :=
        fun F G hF hG => by
          rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
            iteratedDeriv_succ, iteratedDeriv_one]
          have h1 : deriv (fun s => F s - G s) =ᶠ[𝓝 (0 : ℂ)] fun s => deriv F s - deriv G s :=
            (hF.eventually_analyticAt.and hG.eventually_analyticAt).mono fun s hs =>
              (hs.1.differentiableAt.hasDerivAt.sub hs.2.differentiableAt.hasDerivAt).deriv
          rw [h1.deriv_eq]
          exact (hF.deriv.differentiableAt.hasDerivAt.sub hG.deriv.differentiableAt.hasDerivAt).deriv
      have ha20 : AnalyticAt ℂ (fun s => h s 2 * h s 0) 0 := (hc_ana 2).mul (hc_ana 0)
      have ha31 : AnalyticAt ℂ (fun s => h s 3 * h s 1) 0 := (hc_ana 3).mul (hc_ana 1)
      have hLa20 : AnalyticAt ℂ (fun s => (L⁻¹.mulVec (h s)) 2 * (L⁻¹.mulVec (h s)) 0) 0 :=
        (hLc_ana 2).mul (hLc_ana 0)
      have hLa31 : AnalyticAt ℂ (fun s => (L⁻¹.mulVec (h s)) 3 * (L⁻¹.mulVec (h s)) 1) 0 :=
        (hLc_ana 3).mul (hLc_ana 1)
      have hsumA : AnalyticAt ℂ (fun s => h s 2 * h s 0 + h s 3 * h s 1) 0 := ha20.add ha31
      have hsumL : AnalyticAt ℂ (fun s => (L⁻¹.mulVec (h s)) 2 * (L⁻¹.mulVec (h s)) 0 +
          (L⁻¹.mulVec (h s)) 3 * (L⁻¹.mulVec (h s)) 1) 0 := hLa20.add hLa31
      have hmulA : AnalyticAt ℂ (fun s => (mu 0)⁻¹ * (h s 2 * h s 0 + h s 3 * h s 1)) 0 :=
        analyticAt_const.mul hsumA
      have hdiffAL : AnalyticAt ℂ (fun s => (mu 0)⁻¹ * (h s 2 * h s 0 + h s 3 * h s 1) -
          ((L⁻¹.mulVec (h s)) 2 * (L⁻¹.mulVec (h s)) 0 +
           (L⁻¹.mulVec (h s)) 3 * (L⁻¹.mulVec (h s)) 1)) 0 := hmulA.sub hsumL
      change iteratedDeriv 2 (fun s => (1 / 2 : ℂ) *
        ((mu 0)⁻¹ * (h s 2 * h s 0 + h s 3 * h s 1) -
          ((L⁻¹.mulVec (h s)) 2 * (L⁻¹.mulVec (h s)) 0 +
           (L⁻¹.mulVec (h s)) 3 * (L⁻¹.mulVec (h s)) 1))) 0 = _
      rw [hlin2 _ _ hdiffAL, hsub2 _ _ hmulA hsumL, hlin2 _ _ hsumA,
        hadd2 _ _ ha20 ha31, hadd2 _ _ hLa20 hLa31,
        hprod2 _ _ (hc_ana 2) (hc_ana 0) (hc_zero 2) (hc_zero 0),
        hprod2 _ _ (hc_ana 3) (hc_ana 1) (hc_zero 3) (hc_zero 1),
        hprod2 _ _ (hLc_ana 2) (hLc_ana 0) (hLc_zero 2) (hLc_zero 0),
        hprod2 _ _ (hLc_ana 3) (hLc_ana 1) (hLc_zero 3) (hLc_zero 1),
        hc_deriv 0, hc_deriv 1, hc_deriv 2, hc_deriv 3,
        hLc_deriv 0, hLc_deriv 1, hLc_deriv 2, hLc_deriv 3]
      simp only [h2LeadingQuad]; ring
    -- Combine the two terms of (R (s • v)).1
    have hR1_add : iteratedDeriv 2 (fun s : ℂ => (R (s • v)).1) 0 =
        (mu 0)⁻¹ * iteratedDeriv 2 (fun s : ℂ => f (s • v)) 0 +
          iteratedDeriv 2 (fun s : ℂ => h2LeadingQuad (mu 0)⁻¹ L⁻¹ (h2ToSymp (g (s • v)))) 0 := by
      have hfa : AnalyticAt ℂ (fun s : ℂ => f (s • v)) 0 := by
        have hf0' : AnalyticAt ℂ f ((0 : ℂ) • v) := by rw [zero_smul]; exact hf_ana
        exact AnalyticAt.comp (g := f) (f := fun s : ℂ => s • v) hf0'
          (analyticAt_id.smul analyticAt_const)
      have hqa : AnalyticAt ℂ (fun s : ℂ => h2LeadingQuad (mu 0)⁻¹ L⁻¹ (h2ToSymp (g (s • v)))) 0 := by
        have hRs : AnalyticAt ℂ (fun s : ℂ => R (s • v)) 0 := by
          have hR0' : AnalyticAt ℂ R ((0 : ℂ) • v) := by rw [zero_smul]; exact hR_ana
          exact AnalyticAt.comp (g := R) (f := fun s : ℂ => s • v) hR0'
            (analyticAt_id.smul analyticAt_const)
        have hR1a : AnalyticAt ℂ (fun s : ℂ => (R (s • v)).1) 0 :=
          ((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).analyticAt _).comp hRs
        have heq : (fun s : ℂ => h2LeadingQuad (mu 0)⁻¹ L⁻¹ (h2ToSymp (g (s • v)))) =
            fun s => (R (s • v)).1 - (mu 0)⁻¹ * f (s • v) := by
          funext s; simp [R, h2WeightedLeading, f, g]
        rw [heq]; exact hR1a.sub (analyticAt_const.mul hfa)
      have hsplit : (fun s : ℂ => (R (s • v)).1) =
          fun s => (mu 0)⁻¹ * f (s • v) + h2LeadingQuad (mu 0)⁻¹ L⁻¹ (h2ToSymp (g (s • v))) := rfl
      rw [hsplit]
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
        iteratedDeriv_succ, iteratedDeriv_one]
      have hd : deriv (fun s => (mu 0)⁻¹ * f (s • v) +
            h2LeadingQuad (mu 0)⁻¹ L⁻¹ (h2ToSymp (g (s • v)))) =ᶠ[𝓝 (0 : ℂ)]
          fun s => (mu 0)⁻¹ * deriv (fun t => f (t • v)) s +
            deriv (fun t => h2LeadingQuad (mu 0)⁻¹ L⁻¹ (h2ToSymp (g (t • v)))) s :=
        (hfa.eventually_analyticAt.and hqa.eventually_analyticAt).mono fun s hs =>
          ((hs.1.differentiableAt.hasDerivAt.const_mul (mu 0)⁻¹).add
            hs.2.differentiableAt.hasDerivAt).deriv
      rw [hd.deriv_eq]
      exact ((hfa.deriv.differentiableAt.hasDerivAt.const_mul (mu 0)⁻¹).add
        hqa.deriv.differentiableAt.hasDerivAt).deriv
    rw [hR1_add, hiter_f, hiter_q]
    have hdiag := h2jet u4 u4
    have hv' : (0, h2FromSymp u4) = v := by simp [v, u4, h2_fromSymp_toSymp]
    rw [hv'] at hdiag
    have hQinv_val : h2LeadingQuad (mu 0)⁻¹ L⁻¹ (L.mulVec u4) =
        (1 / 2 : ℂ) * ((mu 0)⁻¹ * ((L.mulVec u4) 2 * (L.mulVec u4) 0 + (L.mulVec u4) 3 * (L.mulVec u4) 1) -
          (u4 2 * u4 0 + u4 3 * u4 1)) := by
      simp only [h2LeadingQuad, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L h2a.2.2.2.2.2.1,
        Matrix.one_mulVec]
    rw [hQinv_val]
    have hf2 : fderiv ℂ (fun x => fderiv ℂ f x v) 0 v =
        mu 0 * (u4 2 * u4 0 + u4 3 * u4 1) -
          ((L.mulVec u4) 2 * (L.mulVec u4) 0 + (L.mulVec u4) 3 * (L.mulVec u4) 1) := by
      linear_combination hdiag
    rw [hf2]
    field_simp [hmu0]
    ring
  · -- Phi x = T_{Phi 0} (S (R x))
    filter_upwards with x
    simp only [R, (h2a.2.2.2.2.2.2.2 (Psi x)).2, Psi]
    exact ((hTa.2.1 (Phi x)).2).symm
  · -- R^* α = ((mu 0)⁻¹ * mu x) α
    filter_upwards [hPsi_cont, hPsi_ana.eventually_analyticAt] with x hx hPsix v
    have hfd : fderiv ℂ R x =
        (fderiv ℂ (h2WeightedLeading (mu 0)⁻¹ L⁻¹) (Psi x)).comp (fderiv ℂ Psi x) :=
      ((hSinv_ana (Psi x)).differentiableAt.hasFDerivAt.comp x
        hPsix.differentiableAt.hasFDerivAt).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply,
      (h2_part2a (mu 0)⁻¹ L⁻¹ h2a.2.2.2.2.2.2.1).2.2.2.2.1 (Psi x) (fderiv ℂ Psi x v),
      hx v, mul_assoc]

/-! ### Part 2c: Symplectic Transvection Generation of `Sp_4(ℂ)` and `CSp_4(ℂ)` Path-Connectedness -/

private def h2Omega (x y : Fin 4 → ℂ) : ℂ :=
  x 2 * y 0 + x 3 * y 1 - x 0 * y 2 - x 1 * y 3

private lemma h2Omega_eq_dot (x y : Fin 4 → ℂ) :
    h2Omega x y = dotProduct (h2J4.mulVec y) x := by
  simp [h2Omega, dotProduct, Matrix.mulVec, Fin.sum_univ_four, h2J4]
  ring

private lemma h2Omega_skew (x y : Fin 4 → ℂ) : h2Omega x y = -h2Omega y x := by
  simp only [h2Omega]; ring

private lemma h2Omega_self (x : Fin 4 → ℂ) : h2Omega x x = 0 := by
  simp only [h2Omega]; ring

private lemma h2Omega_add_left (x1 x2 y : Fin 4 → ℂ) :
    h2Omega (x1 + x2) y = h2Omega x1 y + h2Omega x2 y := by
  simp only [h2Omega, Pi.add_apply]; ring

private lemma h2Omega_add_right (x y1 y2 : Fin 4 → ℂ) :
    h2Omega x (y1 + y2) = h2Omega x y1 + h2Omega x y2 := by
  simp only [h2Omega, Pi.add_apply]; ring

private lemma h2Omega_sub_right (x y1 y2 : Fin 4 → ℂ) :
    h2Omega x (y1 - y2) = h2Omega x y1 - h2Omega x y2 := by
  simp only [h2Omega, Pi.sub_apply]; ring

private lemma h2Omega_smul_left (c : ℂ) (x y : Fin 4 → ℂ) :
    h2Omega (c • x) y = c * h2Omega x y := by
  simp only [h2Omega, Pi.smul_apply, smul_eq_mul]; ring

private lemma h2Omega_pres {L : Matrix (Fin 4) (Fin 4) ℂ} (hL : h2IsSp4 L) (x y : Fin 4 → ℂ) :
    h2Omega (L.mulVec x) (L.mulVec y) = h2Omega x y := by
  have h1 := h2_csp4_symp_form (lam := 1) ⟨one_ne_zero, by simpa [h2IsSp4] using hL⟩ x y
  simp only [h2Omega, one_mul] at h1 ⊢
  linear_combination h1

private lemma h2SympTransv_mulVec (c : ℂ) (v x : Fin 4 → ℂ) :
    (h2SympTransv c v).mulVec x = x + (c * h2Omega x v) • v := by
  ext i
  fin_cases i <;>
    (simp [h2SympTransv, h2SympTransvGen, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      h2J4, h2Omega]; ring)

private lemma h2SympTransv_gen_sq (v : Fin 4 → ℂ) :
    h2SympTransvGen v * h2SympTransvGen v = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [h2SympTransvGen, Matrix.mul_apply, Fin.sum_univ_four, Matrix.mulVec, dotProduct, h2J4];
      ring)

private lemma h2SympTransv_isSp4 (c : ℂ) (v : Fin 4 → ℂ) :
    h2IsSp4 (h2SympTransv c v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [h2SympTransv, h2SympTransvGen, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, h2J4]; ring)

private lemma h2SympTransv_inv (c : ℂ) (v : Fin 4 → ℂ) :
    h2SympTransv (-c) v * h2SympTransv c v = 1 := by
  simp only [h2SympTransv, add_mul, mul_add, one_mul, mul_one]
  rw [Matrix.smul_mul, Matrix.mul_smul, h2SympTransv_gen_sq, smul_zero, smul_zero, add_zero,
    neg_smul]
  abel

private lemma h2IsSp4_mul {A B : Matrix (Fin 4) (Fin 4) ℂ} (hA : h2IsSp4 A) (hB : h2IsSp4 B) :
    h2IsSp4 (A * B) := by
  unfold h2IsSp4 at hA hB ⊢
  calc
    (A * B).transpose * h2J4 * (A * B) = B.transpose * (A.transpose * h2J4 * A) * B := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = B.transpose * h2J4 * B := by rw [hA]
    _ = h2J4 := hB

private lemma h2IsSp4_prod_transv (ts : List (ℂ × (Fin 4 → ℂ))) :
    h2IsSp4 (ts.map fun p => h2SympTransv p.1 p.2).prod := by
  induction ts with
  | nil => simp [h2IsSp4]
  | cons p ts ih =>
    simp only [List.map_cons, List.prod_cons]
    exact h2IsSp4_mul (h2SympTransv_isSp4 p.1 p.2) ih

private lemma h2_transv_prod_inv (ts : List (ℂ × (Fin 4 → ℂ))) :
    ((ts.reverse.map fun p => h2SympTransv (-p.1) p.2).prod) *
      (ts.map fun p => h2SympTransv p.1 p.2).prod = 1 := by
  induction ts with
  | nil => simp
  | cons p ts ih =>
    simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    calc
      ((ts.reverse.map fun q => h2SympTransv (-q.1) q.2).prod * h2SympTransv (-p.1) p.2) *
          (h2SympTransv p.1 p.2 * (ts.map fun q => h2SympTransv q.1 q.2).prod)
        = (ts.reverse.map fun q => h2SympTransv (-q.1) q.2).prod *
            ((h2SympTransv (-p.1) p.2 * h2SympTransv p.1 p.2) *
              (ts.map fun q => h2SympTransv q.1 q.2).prod) := by simp only [Matrix.mul_assoc]
      _ = (ts.reverse.map fun q => h2SympTransv (-q.1) q.2).prod *
            (ts.map fun q => h2SympTransv q.1 q.2).prod := by rw [h2SympTransv_inv, one_mul]
      _ = 1 := ih

private lemma h2_transv_move_nonzero (a b : Fin 4 → ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ ts : List (ℂ × (Fin 4 → ℂ)),
      ((ts.map fun p => h2SympTransv p.1 p.2).prod).mulVec a = b := by
  by_cases hab : a = b
  · exact ⟨[], by simp [hab]⟩
  · by_cases hw : h2Omega a b ≠ 0
    · refine ⟨[((h2Omega a b)⁻¹, b - a)], ?_⟩
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        h2SympTransv_mulVec, h2Omega_sub_right, h2Omega_self, sub_zero, inv_mul_cancel₀ hw, one_smul]
      abel
    · have hw0 : h2Omega a b = 0 := not_ne_iff.mp hw
      have hex1 : ∃ x1 : Fin 4 → ℂ, h2Omega a x1 ≠ 0 := by
        by_contra hall
        have hall0 : ∀ x1 : Fin 4 → ℂ, h2Omega a x1 = 0 := fun x1 =>
          not_ne_iff.mp fun h => hall ⟨x1, h⟩
        apply ha; funext i; fin_cases i
        · have := hall0 (Pi.single 2 1); simp [h2Omega] at this; exact this
        · have := hall0 (Pi.single 3 1); simp [h2Omega] at this; exact this
        · have := hall0 (Pi.single 0 1); simp [h2Omega] at this; exact this
        · have := hall0 (Pi.single 1 1); simp [h2Omega] at this; exact this
      have hex2 : ∃ x2 : Fin 4 → ℂ, h2Omega x2 b ≠ 0 := by
        by_contra hall
        have hall0 : ∀ x2 : Fin 4 → ℂ, h2Omega x2 b = 0 := fun x2 =>
          not_ne_iff.mp fun h => hall ⟨x2, h⟩
        apply hb; funext i; fin_cases i
        · have := hall0 (Pi.single 2 1); simp [h2Omega] at this; exact this
        · have := hall0 (Pi.single 3 1); simp [h2Omega] at this; exact this
        · have := hall0 (Pi.single 0 1); simp [h2Omega] at this; exact this
        · have := hall0 (Pi.single 1 1); simp [h2Omega] at this; exact this
      obtain ⟨x1, hx1⟩ := hex1
      obtain ⟨x2, hx2⟩ := hex2
      have hexw : ∃ w : Fin 4 → ℂ, h2Omega a w ≠ 0 ∧ h2Omega w b ≠ 0 := by
        by_cases h1 : h2Omega x1 b ≠ 0
        · exact ⟨x1, hx1, h1⟩
        · by_cases h2 : h2Omega a x2 ≠ 0
          · exact ⟨x2, h2, hx2⟩
          · have h10 : h2Omega x1 b = 0 := not_ne_iff.mp h1
            have h20 : h2Omega a x2 = 0 := not_ne_iff.mp h2
            refine ⟨x1 + x2, ?_, ?_⟩
            · rw [h2Omega_add_right, h20, add_zero]; exact hx1
            · rw [h2Omega_add_left, h10, zero_add]; exact hx2
      obtain ⟨w, haw, hwb⟩ := hexw
      refine ⟨[((h2Omega w b)⁻¹, b - w), ((h2Omega a w)⁻¹, w - a)], ?_⟩
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        ← Matrix.mulVec_mulVec, h2SympTransv_mulVec, h2Omega_sub_right, h2Omega_self, sub_zero,
        inv_mul_cancel₀ haw, one_smul]
      have hwa : a + (w - a) = w := by abel
      rw [hwa, h2Omega_self, sub_zero, inv_mul_cancel₀ hwb, one_smul]
      abel

private lemma h2_sp4_transv_gen (L : Matrix (Fin 4) (Fin 4) ℂ) (hL : h2IsSp4 L) :
    ∃ ts : List (ℂ × (Fin 4 → ℂ)), L = (ts.map fun p => h2SympTransv p.1 p.2).prod := by
  let e0 : Fin 4 → ℂ := Pi.single 0 1
  let e1 : Fin 4 → ℂ := Pi.single 1 1
  let e2 : Fin 4 → ℂ := Pi.single 2 1
  let e3 : Fin 4 → ℂ := Pi.single 3 1
  -- Step 1: map L e0 to e0
  have ha0 : L.mulVec e0 ≠ 0 := by
    intro h0
    have := h2Omega_pres hL e0 e2
    rw [h0] at this
    simp [e0, e2, h2Omega] at this
  obtain ⟨ts1, hts1⟩ := h2_transv_move_nonzero (L.mulVec e0) e0 ha0 (by
    intro h; have := congrFun h 0; simp [e0] at this)
  let M1 := (ts1.map fun p => h2SympTransv p.1 p.2).prod
  let L1 := M1 * L
  have hL1 : h2IsSp4 L1 := h2IsSp4_mul (h2IsSp4_prod_transv ts1) hL
  have hL1_e0 : L1.mulVec e0 = e0 := by
    simp only [L1, ← Matrix.mulVec_mulVec]; exact hts1
  -- Step 2: fix e0 and map L1 e2 to e2
  let b := L1.mulVec e2
  have hb_om : h2Omega e0 b = -1 := by
    have := h2Omega_pres hL1 e0 e2
    rw [hL1_e0] at this
    simpa [e0, e2, h2Omega, b] using this
  have hstep2 : ∃ ts2 : List (ℂ × (Fin 4 → ℂ)),
      ((ts2.map fun p => h2SympTransv p.1 p.2).prod).mulVec e0 = e0 ∧
      ((ts2.map fun p => h2SympTransv p.1 p.2).prod).mulVec b = e2 := by
    by_cases hbe2 : h2Omega b e2 ≠ 0
    · refine ⟨[((h2Omega b e2)⁻¹, e2 - b)], ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          h2SympTransv_mulVec, h2Omega_sub_right, hb_om]
        have he02 : h2Omega e0 e2 = -1 := by simp [e0, e2, h2Omega]
        rw [he02]; simp
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          h2SympTransv_mulVec, h2Omega_sub_right, h2Omega_self, sub_zero, inv_mul_cancel₀ hbe2,
          one_smul]
        abel
    · have hbe2_0 : h2Omega b e2 = 0 := not_ne_iff.mp hbe2
      let b' := b + e0
      have hbe0 : h2Omega b e0 = 1 := by rw [h2Omega_skew, hb_om]; ring
      have hb'_om : h2Omega e0 b' = -1 := by
        rw [h2Omega_add_right, hb_om, h2Omega_self, add_zero]
      have hb'e2 : h2Omega b' e2 = -1 := by
        have he02 : h2Omega e0 e2 = -1 := by simp [e0, e2, h2Omega]
        rw [h2Omega_add_left, hbe2_0, he02, zero_add]
      refine ⟨[(-1, e2 - b'), (1, e0)], ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          ← Matrix.mulVec_mulVec, h2SympTransv_mulVec, h2Omega_self, mul_zero, zero_smul, add_zero,
          h2Omega_sub_right, hb'_om]
        have he02 : h2Omega e0 e2 = -1 := by simp [e0, e2, h2Omega]
        rw [he02]; simp
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          ← Matrix.mulVec_mulVec, h2SympTransv_mulVec, hbe0, mul_one, one_smul]
        change b' + (-1 * h2Omega b' (e2 - b')) • (e2 - b') = e2
        rw [h2Omega_sub_right, hb'e2, h2Omega_self, sub_zero]
        simp only [mul_neg, mul_one, neg_neg, one_smul]
        abel
  obtain ⟨ts2, hts2_0, hts2_2⟩ := hstep2
  let M2 := (ts2.map fun p => h2SympTransv p.1 p.2).prod
  let L2 := M2 * L1
  have hL2 : h2IsSp4 L2 := h2IsSp4_mul (h2IsSp4_prod_transv ts2) hL1
  have hL2_e0 : L2.mulVec e0 = e0 := by
    simp only [L2, ← Matrix.mulVec_mulVec, hL1_e0]; exact hts2_0
  have hL2_e2 : L2.mulVec e2 = e2 := by
    simp only [L2, ← Matrix.mulVec_mulVec]; exact hts2_2
  -- Step 3: L2 preserves span{e1, e3}; map L2 e1 to e1 inside span{e1, e3}
  have hperp : ∀ x : Fin 4 → ℂ, x 0 = 0 → x 2 = 0 →
      (L2.mulVec x) 0 = 0 ∧ (L2.mulVec x) 2 = 0 := fun x hx0 hx2 => by
    have h0 := h2Omega_pres hL2 e0 x
    have h2 := h2Omega_pres hL2 e2 x
    rw [hL2_e0] at h0; rw [hL2_e2] at h2
    simp [e0, e2, h2Omega, hx0, hx2] at h0 h2
    exact ⟨h2, h0⟩
  have hfix02 : ∀ (c : ℂ) (v : Fin 4 → ℂ), v 0 = 0 → v 2 = 0 →
      (h2SympTransv c v).mulVec e0 = e0 ∧ (h2SympTransv c v).mulVec e2 = e2 := fun c v hv0 hv2 => by
    refine ⟨?_, ?_⟩
    · rw [h2SympTransv_mulVec]; simp [e0, h2Omega, hv2]
    · rw [h2SympTransv_mulVec]; simp [e2, h2Omega, hv0]
  let a1 := L2.mulVec e1
  have ha1p : a1 0 = 0 ∧ a1 2 = 0 := hperp e1 (by simp [e1]) (by simp [e1])
  have ha1_ne : a1 ≠ 0 := by
    intro h0
    have := h2Omega_pres hL2 e1 e3
    rw [show L2.mulVec e1 = 0 from h0] at this
    simp [e1, e3, h2Omega] at this
  have hstep3a : ∃ ts3a : List (ℂ × (Fin 4 → ℂ)),
      (∀ p ∈ ts3a, p.2 0 = 0 ∧ p.2 2 = 0) ∧
      ((ts3a.map fun p => h2SympTransv p.1 p.2).prod).mulVec a1 = e1 := by
    by_cases ha1e1 : h2Omega a1 e1 ≠ 0
    · refine ⟨[((h2Omega a1 e1)⁻¹, e1 - a1)], ?_, ?_⟩
      · intro p hp; simp only [List.mem_singleton] at hp; subst hp
        simp [e1, ha1p.1, ha1p.2]
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          h2SympTransv_mulVec, h2Omega_sub_right, h2Omega_self, sub_zero, inv_mul_cancel₀ ha1e1,
          one_smul]
        abel
    · have ha1e1_0 : h2Omega a1 e1 = 0 := not_ne_iff.mp ha1e1
      have ha1_3 : a1 3 = 0 := by simpa [e1, h2Omega] using ha1e1_0
      have ha1_1 : a1 1 ≠ 0 := by
        intro h1; apply ha1_ne; funext i; fin_cases i <;> simp [ha1p.1, h1, ha1p.2, ha1_3]
      have ha1e3 : h2Omega a1 e3 ≠ 0 := by
        have : h2Omega a1 e3 = -a1 1 := by simp [e3, h2Omega]
        rw [this]; exact neg_ne_zero.mpr ha1_1
      have he3e1 : h2Omega e3 e1 = 1 := by simp [e3, e1, h2Omega]
      refine ⟨[(1, e1 - e3), ((h2Omega a1 e3)⁻¹, e3 - a1)], ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp [e1, e3, ha1p.1, ha1p.2]
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          ← Matrix.mulVec_mulVec, h2SympTransv_mulVec, h2Omega_sub_right, h2Omega_self, sub_zero,
          inv_mul_cancel₀ ha1e3, one_smul]
        have h1 : a1 + (e3 - a1) = e3 := by abel
        rw [h1, he3e1, h2Omega_self, sub_zero, mul_one, one_smul]
        abel
  obtain ⟨ts3a, hts3a_p, hts3a_1⟩ := hstep3a
  have hprod_fix02 : ∀ (ts : List (ℂ × (Fin 4 → ℂ))), (∀ p ∈ ts, p.2 0 = 0 ∧ p.2 2 = 0) →
      ((ts.map fun p => h2SympTransv p.1 p.2).prod).mulVec e0 = e0 ∧
      ((ts.map fun p => h2SympTransv p.1 p.2).prod).mulVec e2 = e2 := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons p ts ih =>
      have hp := hts p (List.mem_cons_self ..)
      have hrest := ih fun q hq => hts q (List.mem_cons_of_mem p hq)
      simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, hrest.1, hrest.2]
      exact hfix02 p.1 p.2 hp.1 hp.2
  let M3a := (ts3a.map fun p => h2SympTransv p.1 p.2).prod
  let L3 := M3a * L2
  have hL3 : h2IsSp4 L3 := h2IsSp4_mul (h2IsSp4_prod_transv ts3a) hL2
  have hL3_e0 : L3.mulVec e0 = e0 := by
    simp only [L3, ← Matrix.mulVec_mulVec, hL2_e0]; exact (hprod_fix02 ts3a hts3a_p).1
  have hL3_e2 : L3.mulVec e2 = e2 := by
    simp only [L3, ← Matrix.mulVec_mulVec, hL2_e2]; exact (hprod_fix02 ts3a hts3a_p).2
  have hL3_e1 : L3.mulVec e1 = e1 := by
    simp only [L3, ← Matrix.mulVec_mulVec]; exact hts3a_1
  -- Step 4: L3 fixes e0, e1, e2, so L3 e3 = e3 + μ e1; undo with T_{-μ, e1}
  let b1 := L3.mulVec e3
  have hb1_0 : b1 0 = 0 := by
    have := h2Omega_pres hL3 e2 e3; rw [hL3_e2] at this; simpa [e2, e3, h2Omega, b1] using this
  have hb1_2 : b1 2 = 0 := by
    have := h2Omega_pres hL3 e0 e3; rw [hL3_e0] at this; simpa [e0, e3, h2Omega, b1] using this
  have hb1_3 : b1 3 = 1 := by
    have := h2Omega_pres hL3 e1 e3; rw [hL3_e1] at this
    simpa [e1, e3, h2Omega, b1] using this
  let μ : ℂ := b1 1
  let tsTot : List (ℂ × (Fin 4 → ℂ)) := [(-μ, e1)] ++ ts3a ++ ts2 ++ ts1
  let Mtot : Matrix (Fin 4) (Fin 4) ℂ := (tsTot.map fun p => h2SympTransv p.1 p.2).prod
  have hMtot_eq : Mtot = h2SympTransv (-μ) e1 * M3a * M2 * M1 := by
    simp only [Mtot, tsTot, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, M3a, M2, M1]
  have hML : Mtot * L = 1 := by
    have hML_eq : Mtot * L = h2SympTransv (-μ) e1 * L3 := by
      rw [hMtot_eq]; simp only [L3, L2, L1, Matrix.mul_assoc]
    rw [hML_eq]
    have hcol : ∀ j : Fin 4, (h2SympTransv (-μ) e1 * L3).mulVec (Pi.single j 1) = Pi.single j 1 := by
      intro j; fin_cases j
      · change (h2SympTransv (-μ) e1 * L3).mulVec e0 = e0
        rw [← Matrix.mulVec_mulVec, hL3_e0]
        exact (hfix02 (-μ) e1 (by simp [e1]) (by simp [e1])).1
      · change (h2SympTransv (-μ) e1 * L3).mulVec e1 = e1
        rw [← Matrix.mulVec_mulVec, hL3_e1, h2SympTransv_mulVec, h2Omega_self]
        simp
      · change (h2SympTransv (-μ) e1 * L3).mulVec e2 = e2
        rw [← Matrix.mulVec_mulVec, hL3_e2]
        exact (hfix02 (-μ) e1 (by simp [e1]) (by simp [e1])).2
      · change (h2SympTransv (-μ) e1 * L3).mulVec e3 = e3
        rw [← Matrix.mulVec_mulVec]
        change (h2SympTransv (-μ) e1).mulVec b1 = e3
        rw [h2SympTransv_mulVec]
        funext i; fin_cases i <;> simp [e1, e3, h2Omega, hb1_0, hb1_2, hb1_3, μ]
    ext i j
    have hj := congrFun (hcol j) i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
    simpa [Matrix.one_apply, eq_comm] using hj
  refine ⟨tsTot.reverse.map fun p => (-p.1, p.2), ?_⟩
  have hinv : ((tsTot.reverse.map fun p => (-p.1, p.2)).map fun p => h2SympTransv p.1 p.2).prod *
      Mtot = 1 := by
    have hmap : ((tsTot.reverse.map fun p => (-p.1, p.2)).map fun p => h2SympTransv p.1 p.2) =
        tsTot.reverse.map fun p => h2SympTransv (-p.1) p.2 := by
      rw [List.map_map]; rfl
    rw [hmap]; exact h2_transv_prod_inv tsTot
  calc
    L = (1 : Matrix (Fin 4) (Fin 4) ℂ) * L := (Matrix.one_mul L).symm
    _ = (((tsTot.reverse.map fun p => (-p.1, p.2)).map fun p => h2SympTransv p.1 p.2).prod * Mtot) * L := by
        rw [hinv]
    _ = ((tsTot.reverse.map fun p => (-p.1, p.2)).map fun p => h2SympTransv p.1 p.2).prod * (Mtot * L) :=
        Matrix.mul_assoc _ _ _
    _ = ((tsTot.reverse.map fun p => (-p.1, p.2)).map fun p => h2SympTransv p.1 p.2).prod := by
        rw [hML, Matrix.mul_one]

private lemma h2_part2c :
    ((∀ (c : ℂ) (v : Fin 4 → ℂ),
        h2SympTransvGen v * h2SympTransvGen v = 0 ∧
        h2IsSp4 (h2SympTransv c v) ∧
        h2SympTransv (-c) v * h2SympTransv c v = 1) ∧
     (∀ L : Matrix (Fin 4) (Fin 4) ℂ, h2IsSp4 L →
        ∃ ts : List (ℂ × (Fin 4 → ℂ)), L = (ts.map fun p => h2SympTransv p.1 p.2).prod) ∧
     (∀ (lam : ℂ) (L : Matrix (Fin 4) (Fin 4) ℂ), h2IsCSp4 lam L →
        ∃ (gam : ℂ → Matrix (Fin 4) (Fin 4) ℂ) (lamPath : ℂ → ℂ),
          (∀ i j : Fin 4, AnalyticOnNhd ℂ (fun t => gam t i j) Set.univ) ∧
          AnalyticOnNhd ℂ lamPath Set.univ ∧
          gam 0 = 1 ∧ gam 1 = L ∧ lamPath 0 = 1 ∧ lamPath 1 = lam ∧
          ∀ t : ℂ, h2IsCSp4 (lamPath t) (gam t))) := by
  refine ⟨fun c v => ⟨h2SympTransv_gen_sq v, h2SympTransv_isSp4 c v, h2SympTransv_inv c v⟩,
    h2_sp4_transv_gen, ?_⟩
  intro lam L hL
  have hdil_csp : ∀ μ : ℂ, μ ≠ 0 → h2IsCSp4 μ (h2SympDil μ) := fun μ hμ => by
    refine ⟨hμ, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [h2SympDil, h2J4, Matrix.mul_apply, Fin.sum_univ_four]
  have hdil_inv : h2SympDil lam * h2SympDil lam⁻¹ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [h2SympDil, Matrix.mul_apply, Fin.sum_univ_four, mul_inv_cancel₀ hL.1]
  have hdil_inv' : h2SympDil lam⁻¹ * h2SympDil lam = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [h2SympDil, Matrix.mul_apply, Fin.sum_univ_four, inv_mul_cancel₀ hL.1]
  let S : Matrix (Fin 4) (Fin 4) ℂ := h2SympDil lam⁻¹ * L
  have hS : h2IsSp4 S := by
    unfold h2IsSp4
    have hdinv : (h2SympDil lam⁻¹).transpose * h2J4 * h2SympDil lam⁻¹ = lam⁻¹ • h2J4 :=
      (hdil_csp lam⁻¹ (inv_ne_zero hL.1)).2
    have hmul_sym : (h2SympDil lam⁻¹ * L).transpose * h2J4 * (h2SympDil lam⁻¹ * L) =
        L.transpose * ((h2SympDil lam⁻¹).transpose * h2J4 * h2SympDil lam⁻¹) * L := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hmul_sym, hdinv, Matrix.mul_smul, Matrix.smul_mul, hL.2, smul_smul,
      inv_mul_cancel₀ hL.1, one_smul]
  obtain ⟨ts, hts⟩ := h2_sp4_transv_gen S hS
  let lamPath : ℂ → ℂ := fun t => Complex.exp (t * Complex.log lam)
  let spPath : ℂ → Matrix (Fin 4) (Fin 4) ℂ :=
    fun t => (ts.map fun p => h2SympTransv (t * p.1) p.2).prod
  let gam : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t => h2SympDil (lamPath t) * spPath t
  have hlam_ana : AnalyticOnNhd ℂ lamPath Set.univ := fun t _ =>
    (analyticAt_id.mul analyticAt_const).cexp'
  have hmat_mul_ana : ∀ (A B : ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      (∀ i j, AnalyticOnNhd ℂ (fun t => A t i j) Set.univ) →
      (∀ i j, AnalyticOnNhd ℂ (fun t => B t i j) Set.univ) →
      ∀ i j, AnalyticOnNhd ℂ (fun t => (A t * B t) i j) Set.univ := fun A B hA hB i j t ht => by
    have : (fun s => (A s * B s) i j) = fun s => ∑ k : Fin 4, A s i k * B s k j := by
      funext s; simp [Matrix.mul_apply]
    rw [this]
    exact h2_analyticAt_sum _ _ _ fun k _ => (hA i k t ht).mul (hB k j t ht)
  have hsp_ana_all : ∀ (ls : List (ℂ × (Fin 4 → ℂ))) (i j : Fin 4),
      AnalyticOnNhd ℂ (fun t => (ls.map fun p => h2SympTransv (t * p.1) p.2).prod i j) Set.univ := by
    intro ls
    induction ls with
    | nil => intro i j; exact analyticOnNhd_const
    | cons p rest ih =>
      have h1 : ∀ i j : Fin 4,
          AnalyticOnNhd ℂ (fun t => h2SympTransv (t * p.1) p.2 i j) Set.univ := fun i j t _ => by
        have : (fun s => h2SympTransv (s * p.1) p.2 i j) =
            fun s => (1 : Matrix (Fin 4) (Fin 4) ℂ) i j + (s * p.1) * h2SympTransvGen p.2 i j := by
          funext s; simp [h2SympTransv]
        rw [this]
        exact analyticAt_const.add ((analyticAt_id.mul analyticAt_const).mul analyticAt_const)
      intro i j
      exact hmat_mul_ana _ _ h1 ih i j
  have hsp_ana : ∀ i j : Fin 4, AnalyticOnNhd ℂ (fun t => spPath t i j) Set.univ := hsp_ana_all ts
  have hdil_ana : ∀ i j : Fin 4, AnalyticOnNhd ℂ (fun t => h2SympDil (lamPath t) i j) Set.univ := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h2SympDil] <;>
      first | exact hlam_ana | exact analyticOnNhd_const
  refine ⟨gam, lamPath, hmat_mul_ana _ _ hdil_ana hsp_ana, hlam_ana, ?_, ?_, ?_, ?_, ?_⟩
  · have hsp0_all : ∀ (ls : List (ℂ × (Fin 4 → ℂ))),
        (ls.map fun p => h2SympTransv (0 * p.1) p.2).prod = 1 := fun ls => by
      induction ls with
      | nil => rfl
      | cons p rest ih =>
        rw [List.map_cons, List.prod_cons, ih]
        simp [h2SympTransv]
    have hsp0 : spPath 0 = 1 := hsp0_all ts
    have hdil1 : h2SympDil 1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h2SympDil]
    simp [gam, lamPath, hsp0, hdil1]
  · have hsp1 : spPath 1 = S := by
      simp only [spPath, one_mul]; exact hts.symm
    have hlam1 : lamPath 1 = lam := by simp [lamPath, Complex.exp_log hL.1]
    simp only [gam, hlam1, hsp1, S, ← Matrix.mul_assoc, hdil_inv, Matrix.one_mul]
  · simp [lamPath]
  · simp [lamPath, Complex.exp_log hL.1]
  · intro t
    have hsp_t : h2IsSp4 (spPath t) := by
      have : spPath t = ((ts.map fun p => (t * p.1, p.2)).map fun p => h2SympTransv p.1 p.2).prod := by
        dsimp only [spPath]; rw [List.map_map]; rfl
      rw [this]; exact h2IsSp4_prod_transv _
    have hdil_t := hdil_csp (lamPath t) (Complex.exp_ne_zero _)
    refine ⟨hdil_t.1, ?_⟩
    calc
      (gam t).transpose * h2J4 * gam t
        = (spPath t).transpose * ((h2SympDil (lamPath t)).transpose * h2J4 * h2SympDil (lamPath t)) *
            spPath t := by
          simp only [gam, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (spPath t).transpose * (lamPath t • h2J4) * spPath t := by rw [hdil_t.2]
      _ = lamPath t • ((spPath t).transpose * h2J4 * spPath t) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = lamPath t • h2J4 := by rw [hsp_t]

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

private lemma h2_cayley_sp4 {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : h2IsSp4 M)
    (hdet1 : (M + 1).det ≠ 0) :
    let K : Matrix (Fin 4) (Fin 4) ℂ := (M - 1) * (M + 1)⁻¹
    (1 + K) * (1 - K)⁻¹ = M ∧
    ∀ t : ℂ, (1 - t • K).det ≠ 0 → h2IsSp4 ((1 + t • K) * (1 - t • K)⁻¹) := by
  intro K
  have hu1 : IsUnit (M + 1).det := isUnit_iff_ne_zero.mpr hdet1
  have hinvR : (M + 1) * (M + 1)⁻¹ = 1 := Matrix.mul_nonsing_inv (M + 1) hu1
  have hinvL : (M + 1)⁻¹ * (M + 1) = 1 := Matrix.nonsing_inv_mul (M + 1) hu1
  have hK_R : K * (M + 1) = M - 1 := by
    dsimp only [K]; rw [Matrix.mul_assoc, hinvL, Matrix.mul_one]
  have hK_lie : K.transpose * h2J4 + h2J4 * K = 0 := by
    have hprod : (M + 1).transpose * (K.transpose * h2J4 + h2J4 * K) * (M + 1) = 0 := by
      have h1 : (M + 1).transpose * (K.transpose * h2J4 + h2J4 * K) * (M + 1) =
          (K * (M + 1)).transpose * h2J4 * (M + 1) +
            (M + 1).transpose * h2J4 * (K * (M + 1)) := by
        calc
          (M + 1).transpose * (K.transpose * h2J4 + h2J4 * K) * (M + 1)
            = ((M + 1).transpose * (K.transpose * h2J4) + (M + 1).transpose * (h2J4 * K)) * (M + 1) := by
                rw [Matrix.mul_add (M + 1).transpose]
          _ = (M + 1).transpose * (K.transpose * h2J4) * (M + 1) +
                (M + 1).transpose * (h2J4 * K) * (M + 1) := Matrix.add_mul _ _ _
          _ = (K * (M + 1)).transpose * h2J4 * (M + 1) +
                (M + 1).transpose * h2J4 * (K * (M + 1)) := by
                rw [Matrix.transpose_mul K (M + 1)]; simp only [Matrix.mul_assoc]
      rw [h1, hK_R]
      have h2 : (M - 1).transpose * h2J4 * (M + 1) + (M + 1).transpose * h2J4 * (M - 1) =
          (2 : ℂ) • (M.transpose * h2J4 * M - h2J4) := by
        simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one,
          Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one, two_smul]
        abel
      rw [h2, hM, sub_self, smul_zero]
    have hdetT : IsUnit (M + 1).transpose.det := by rw [Matrix.det_transpose]; exact hu1
    have hL := congrArg (fun X => ((M + 1).transpose)⁻¹ * X * (M + 1)⁻¹) hprod
    simp only [Matrix.mul_zero, Matrix.zero_mul] at hL
    have hsimp : ((M + 1).transpose)⁻¹ *
          ((M + 1).transpose * (K.transpose * h2J4 + h2J4 * K) * (M + 1)) * (M + 1)⁻¹ =
        K.transpose * h2J4 + h2J4 * K := by
      calc
        ((M + 1).transpose)⁻¹ *
            ((M + 1).transpose * (K.transpose * h2J4 + h2J4 * K) * (M + 1)) * (M + 1)⁻¹
          = (((M + 1).transpose)⁻¹ * (M + 1).transpose) * (K.transpose * h2J4 + h2J4 * K) *
              ((M + 1) * (M + 1)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = K.transpose * h2J4 + h2J4 * K := by
            rw [Matrix.nonsing_inv_mul _ hdetT, hinvR, Matrix.one_mul, Matrix.mul_one]
    exact hsimp.symm.trans hL
  refine ⟨?_, ?_⟩
  · have h1pK : (1 : Matrix (Fin 4) (Fin 4) ℂ) + K = ((2 : ℂ) • M) * (M + 1)⁻¹ := by
      calc
        (1 : Matrix (Fin 4) (Fin 4) ℂ) + K
          = (M + 1) * (M + 1)⁻¹ + (M - 1) * (M + 1)⁻¹ := by rw [hinvR]
        _ = ((M + 1) + (M - 1)) * (M + 1)⁻¹ := (Matrix.add_mul _ _ _).symm
        _ = ((2 : ℂ) • M) * (M + 1)⁻¹ := by congr 1; rw [two_smul]; abel
    have h1mK : (1 : Matrix (Fin 4) (Fin 4) ℂ) - K = ((2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * (M + 1)⁻¹ := by
      calc
        (1 : Matrix (Fin 4) (Fin 4) ℂ) - K
          = (M + 1) * (M + 1)⁻¹ - (M - 1) * (M + 1)⁻¹ := by rw [hinvR]
        _ = ((M + 1) - (M - 1)) * (M + 1)⁻¹ := (Matrix.sub_mul _ _ _).symm
        _ = ((2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * (M + 1)⁻¹ := by
            congr 1; rw [two_smul]; abel
    have h1mK_inv : (1 - K)⁻¹ = (1 / 2 : ℂ) • (M + 1) := by
      apply Matrix.inv_eq_right_inv
      rw [h1mK, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, hinvL,
        Matrix.mul_one, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
    rw [h1pK, h1mK_inv, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, hinvL,
      Matrix.mul_one, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  · intro t hdt
    let C : Matrix (Fin 4) (Fin 4) ℂ := (1 + t • K) * (1 - t • K)⁻¹
    have hut : IsUnit (1 - t • K).det := isUnit_iff_ne_zero.mpr hdt
    have htR : (1 - t • K) * (1 - t • K)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hut
    have htL : (1 - t • K)⁻¹ * (1 - t • K) = 1 := Matrix.nonsing_inv_mul _ hut
    have hC_R : C * (1 - t • K) = 1 + t • K := by
      dsimp only [C]; rw [Matrix.mul_assoc, htL, Matrix.mul_one]
    have hprod : (1 - t • K).transpose * (C.transpose * h2J4 * C - h2J4) * (1 - t • K) = 0 := by
      have h1 : (1 - t • K).transpose * (C.transpose * h2J4 * C - h2J4) * (1 - t • K) =
          (C * (1 - t • K)).transpose * h2J4 * (C * (1 - t • K)) -
            (1 - t • K).transpose * h2J4 * (1 - t • K) := by
        calc
          (1 - t • K).transpose * (C.transpose * h2J4 * C - h2J4) * (1 - t • K)
            = ((1 - t • K).transpose * (C.transpose * h2J4 * C) -
                (1 - t • K).transpose * h2J4) * (1 - t • K) := by rw [Matrix.mul_sub (1 - t • K).transpose]
          _ = (1 - t • K).transpose * (C.transpose * h2J4 * C) * (1 - t • K) -
                (1 - t • K).transpose * h2J4 * (1 - t • K) := Matrix.sub_mul _ _ _
          _ = (C * (1 - t • K)).transpose * h2J4 * (C * (1 - t • K)) -
                (1 - t • K).transpose * h2J4 * (1 - t • K) := by
                rw [Matrix.transpose_mul C (1 - t • K)]; simp only [Matrix.mul_assoc]
      rw [h1, hC_R]
      have h2 : (1 + t • K).transpose * h2J4 * (1 + t • K) -
            (1 - t • K).transpose * h2J4 * (1 - t • K) =
          (2 * t) • (K.transpose * h2J4 + h2J4 * K) := by
        simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
          Matrix.transpose_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub,
          smul_smul, two_mul, add_smul]
        abel
      rw [h2, hK_lie, smul_zero]
    have hdetT : IsUnit (1 - t • K).transpose.det := by rw [Matrix.det_transpose]; exact hut
    have hL := congrArg (fun X => ((1 - t • K).transpose)⁻¹ * X * (1 - t • K)⁻¹) hprod
    simp only [Matrix.mul_zero, Matrix.zero_mul] at hL
    have hsimp : ((1 - t • K).transpose)⁻¹ *
          ((1 - t • K).transpose * (C.transpose * h2J4 * C - h2J4) * (1 - t • K)) * (1 - t • K)⁻¹ =
        C.transpose * h2J4 * C - h2J4 := by
      calc
        ((1 - t • K).transpose)⁻¹ *
            ((1 - t • K).transpose * (C.transpose * h2J4 * C - h2J4) * (1 - t • K)) * (1 - t • K)⁻¹
          = (((1 - t • K).transpose)⁻¹ * (1 - t • K).transpose) * (C.transpose * h2J4 * C - h2J4) *
              ((1 - t • K) * (1 - t • K)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = C.transpose * h2J4 * C - h2J4 := by
            rw [Matrix.nonsing_inv_mul _ hdetT, htR, Matrix.one_mul, Matrix.mul_one]
    exact sub_eq_zero.mp (hsimp.symm.trans hL)

private lemma h2_tube_lemma {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} {y0 : Y} {W : Set (X × Y)} (hK : IsCompact K) (hOW : IsOpen W)
    (hsub : ∀ x ∈ K, (x, y0) ∈ W) :
    ∃ U : Set Y, IsOpen U ∧ y0 ∈ U ∧ ∀ x ∈ K, ∀ y ∈ U, (x, y) ∈ W := by
  have hpt : ∀ x ∈ K, ∃ (Wx : Set X) (Vx : Set Y),
      IsOpen Wx ∧ x ∈ Wx ∧ IsOpen Vx ∧ y0 ∈ Vx ∧ Wx ×ˢ Vx ⊆ W := fun x hx => by
    obtain ⟨Wx, Vx, hOWx, hOVx, hxWx, hy0Vx, hWV⟩ := isOpen_prod_iff.mp hOW x y0 (hsub x hx)
    exact ⟨Wx, Vx, hOWx, hxWx, hOVx, hy0Vx, hWV⟩
  choose Wx Vx hOWx hxWx hOVx hy0Vx hWV using hpt
  obtain ⟨sfin, hsfin⟩ := hK.elim_finite_subcover (fun x : K => Wx x.1 x.2)
    (fun x => hOWx x.1 x.2) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxWx x hx⟩)
  refine ⟨⋂ x ∈ sfin, Vx x.1 x.2, isOpen_biInter_finset fun x _ => hOVx x.1 x.2,
    Set.mem_iInter₂.mpr fun x _ => hy0Vx x.1 x.2, fun x hx y hy => ?_⟩
  have hmem := hsfin hx; simp only [Set.mem_iUnion] at hmem
  obtain ⟨x0, hx0s, hxWx0⟩ := hmem
  exact hWV x0.1 x0.2 ⟨hxWx0, Set.mem_iInter₂.mp hy x0 hx0s⟩

private lemma h2_part2c_compact :
    ∀ K : Set (ℂ × (Fin 4 → Fin 4 → ℂ)), IsCompact K →
      (∀ p ∈ K, h2IsCSp4 p.1 (Matrix.of p.2)) →
      ∃ (n : ℕ) (ref : Fin n → ℂ × (Fin 4 → Fin 4 → ℂ))
        (U : Fin n → Set (ℂ × (Fin 4 → Fin 4 → ℂ)))
        (lamRel : Fin n → ℂ → ℂ × (Fin 4 → Fin 4 → ℂ) → ℂ)
        (LRel : Fin n → ℂ → ℂ × (Fin 4 → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
        (∀ k, h2IsCSp4 (ref k).1 (Matrix.of (ref k).2) ∧ IsOpen (U k)) ∧
        K ⊆ ⋃ k, U k ∧
        ∀ k,
          AnalyticOnNhd ℂ (fun p : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) => lamRel k p.1 p.2)
            (Metric.ball (1 / 2 : ℂ) 1 ×ˢ U k) ∧
          (∀ i j : Fin 4,
            AnalyticOnNhd ℂ (fun p : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) => LRel k p.1 p.2 i j)
              (Metric.ball (1 / 2 : ℂ) 1 ×ˢ U k)) ∧
          ∀ p ∈ U k, h2IsCSp4 p.1 (Matrix.of p.2) →
            lamRel k 0 p = 1 ∧ lamRel k 1 p = (ref k).1⁻¹ * p.1 ∧
            LRel k 0 p = 1 ∧ LRel k 1 p = (Matrix.of (ref k).2)⁻¹ * Matrix.of p.2 ∧
            ∀ t ∈ Metric.ball (1 / 2 : ℂ) 1, h2IsCSp4 (lamRel k t p) (LRel k t p) := by
  intro K hK hK_csp
  have hdil_csp : ∀ μ : ℂ, μ ≠ 0 → h2IsCSp4 μ (h2SympDil μ) := fun μ hμ => by
    refine ⟨hμ, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [h2SympDil, h2J4, Matrix.mul_apply, Fin.sum_univ_four]
  have hdil_mul_inv : ∀ μ : ℂ, μ ≠ 0 → h2SympDil μ * h2SympDil μ⁻¹ = 1 := fun μ hμ => by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [h2SympDil, Matrix.mul_apply, Fin.sum_univ_four, mul_inv_cancel₀ hμ]
  -- Local Cayley chart around each p0 ∈ K
  have hlocal : ∀ p0 : ℂ × (Fin 4 → Fin 4 → ℂ), h2IsCSp4 p0.1 (Matrix.of p0.2) →
      ∃ (U : Set (ℂ × (Fin 4 → Fin 4 → ℂ)))
        (lamRel : ℂ → ℂ × (Fin 4 → Fin 4 → ℂ) → ℂ)
        (LRel : ℂ → ℂ × (Fin 4 → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
        IsOpen U ∧ p0 ∈ U ∧
        AnalyticOnNhd ℂ (fun q : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) => lamRel q.1 q.2)
          (Metric.ball (1 / 2 : ℂ) 1 ×ˢ U) ∧
        (∀ i j : Fin 4,
          AnalyticOnNhd ℂ (fun q : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) => LRel q.1 q.2 i j)
            (Metric.ball (1 / 2 : ℂ) 1 ×ˢ U)) ∧
        ∀ p ∈ U, h2IsCSp4 p.1 (Matrix.of p.2) →
          lamRel 0 p = 1 ∧ lamRel 1 p = p0.1⁻¹ * p.1 ∧
          LRel 0 p = 1 ∧ LRel 1 p = (Matrix.of p0.2)⁻¹ * Matrix.of p.2 ∧
          ∀ t ∈ Metric.ball (1 / 2 : ℂ) 1, h2IsCSp4 (lamRel t p) (LRel t p) := by
    intro p0 hp0
    let L0 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of p0.2
    have hL0_unit : IsUnit L0.det := (h2_part2a p0.1 L0 hp0).2.2.2.2.2.1
    have hL0_inv_csp : h2IsCSp4 p0.1⁻¹ L0⁻¹ := (h2_part2a p0.1 L0 hp0).2.2.2.2.2.2.1
    let lamRel : ℂ → ℂ × (Fin 4 → Fin 4 → ℂ) → ℂ := fun t p => 1 + t * (p0.1⁻¹ * p.1 - 1)
    let Msp : ℂ × (Fin 4 → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ :=
      fun p => h2SympDil (p0.1⁻¹ * p.1)⁻¹ * (L0⁻¹ * Matrix.of p.2)
    let Kmat : ℂ × (Fin 4 → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ :=
      fun p => (Msp p - 1) * (Msp p + 1)⁻¹
    let LRel : ℂ → ℂ × (Fin 4 → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ :=
      fun t p => h2SympDil (lamRel t p) * ((1 + t • Kmat p) * (1 - t • Kmat p)⁻¹)
    have hMsp0 : Msp p0 = 1 := by
      have h1 : p0.1⁻¹ * p0.1 = 1 := inv_mul_cancel₀ hp0.1
      have h2 : L0⁻¹ * Matrix.of p0.2 = 1 := Matrix.nonsing_inv_mul L0 hL0_unit
      have h3 : h2SympDil (1 : ℂ) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [h2SympDil]
      simp [Msp, h1, h2, h3]
    have hMsp0_det : (Msp p0 + 1).det ≠ 0 := by
      rw [hMsp0]
      have h2 : ((1 : Matrix (Fin 4) (Fin 4) ℂ) + 1).det = (2 : ℂ) ^ 4 := by
        have heq : (1 : Matrix (Fin 4) (Fin 4) ℂ) + 1 = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
          rw [two_smul]
        rw [heq, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
      rw [h2]; norm_num
    have hK0 : Kmat p0 = 0 := by simp [Kmat, hMsp0]
    let U0 : Set (ℂ × (Fin 4 → Fin 4 → ℂ)) :=
      {p | p.1 ≠ 0 ∧ ‖p0.1⁻¹ * p.1 - 1‖ < 1 / 2 ∧ (Msp p + 1).det ≠ 0}
    have hMsp_ana : ∀ i j : Fin 4, AnalyticOnNhd ℂ (fun p => Msp p i j) {p | p.1 ≠ 0} := by
      intro i j p hp
      have hmul : AnalyticAt ℂ (fun q : ℂ × (Fin 4 → Fin 4 → ℂ) => q.1⁻¹ * p0.1) p :=
        (analyticAt_fst.inv hp).mul analyticAt_const
      have hEntry : ∀ r c : Fin 4, AnalyticAt ℂ (fun q : ℂ × (Fin 4 → Fin 4 → ℂ) => q.2 r c) p :=
        fun r c => (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) c).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Fin 4 → ℂ) r)).analyticAt p.2).comp
            analyticAt_snd
      have hL0M : ∀ r c : Fin 4,
          AnalyticAt ℂ (fun q : ℂ × (Fin 4 → Fin 4 → ℂ) => (L0⁻¹ * Matrix.of q.2) r c) p := by
        intro r c
        have : (fun q : ℂ × (Fin 4 → Fin 4 → ℂ) => (L0⁻¹ * Matrix.of q.2) r c) =
            fun q => ∑ k : Fin 4, L0⁻¹ r k * q.2 k c := by
          funext q; simp [Matrix.mul_apply]
        rw [this]
        exact h2_analyticAt_sum _ _ _ fun k _ => analyticAt_const.mul (hEntry k c)
      have hdil : ∀ r c : Fin 4,
          AnalyticAt ℂ (fun q : ℂ × (Fin 4 → Fin 4 → ℂ) => h2SympDil (p0.1⁻¹ * q.1)⁻¹ r c) p := by
        intro r c; fin_cases r <;> fin_cases c <;> simp [h2SympDil] <;>
          first | exact hmul | exact analyticAt_const
      have : (fun q => Msp q i j) =
          fun q => ∑ k : Fin 4, h2SympDil (p0.1⁻¹ * q.1)⁻¹ i k * (L0⁻¹ * Matrix.of q.2) k j := by
        funext q; simp [Msp, Matrix.mul_apply]
      rw [this]
      exact h2_analyticAt_sum _ _ _ fun k _ => (hdil i k).mul (hL0M k j)
    have hU0_open : IsOpen U0 := by
      have h1 : IsOpen {p : ℂ × (Fin 4 → Fin 4 → ℂ) | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
      have h2 : IsOpen {p : ℂ × (Fin 4 → Fin 4 → ℂ) | ‖p0.1⁻¹ * p.1 - 1‖ < 1 / 2} :=
        isOpen_Iio.preimage (continuous_norm.comp ((continuous_const.mul continuous_fst).sub continuous_const))
      have hdet_cont : ContinuousOn (fun p => (Msp p + 1).det) {p | p.1 ≠ 0} :=
        fun p hp => (h2_mat_det_analytic fun i j =>
          (hMsp_ana i j p hp).add analyticAt_const).continuousAt.continuousWithinAt
      have h3 : IsOpen ({p | p.1 ≠ 0} ∩ {p | (Msp p + 1).det ≠ 0}) :=
        hdet_cont.isOpen_inter_preimage h1 isOpen_ne
      have heq' : U0 = ({p | p.1 ≠ 0} ∩ {p | ‖p0.1⁻¹ * p.1 - 1‖ < 1 / 2}) ∩
          ({p | p.1 ≠ 0} ∩ {p | (Msp p + 1).det ≠ 0}) := by
        ext p; simp only [U0, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [heq']; exact (h1.inter h2).inter h3
    have hp0_U0 : p0 ∈ U0 := by
      refine ⟨hp0.1, ?_, hMsp0_det⟩
      rw [inv_mul_cancel₀ hp0.1, sub_self, norm_zero]; norm_num
    have hK_ana : ∀ i j : Fin 4, AnalyticOnNhd ℂ (fun p => Kmat p i j) U0 := by
      intro i j p hp
      have hinv := h2_mat_inv_analytic (fun r c => (hMsp_ana r c p hp.1).add analyticAt_const) hp.2.2
      have : (fun q => Kmat q i j) =
          fun q => ∑ k : Fin 4, (Msp q i k - (1 : Matrix (Fin 4) (Fin 4) ℂ) i k) * (Msp q + 1)⁻¹ k j := by
        funext q; simp [Kmat, Matrix.mul_apply]
      rw [this]
      exact h2_analyticAt_sum _ _ _ fun k _ => ((hMsp_ana i k p hp.1).sub analyticAt_const).mul (hinv k j)
    -- Open tube neighborhood U ⊆ U0 of p0 where det(1 - t • Kmat p) ≠ 0 on closedBall (1/2) 1
    have hdetK_open : IsOpen {q : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) |
        q.2 ∈ U0 ∧ (1 - q.1 • Kmat q.2).det ≠ 0} := by
      have hcont : ContinuousOn (fun q : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) => (1 - q.1 • Kmat q.2).det)
          (Set.univ ×ˢ U0) := by
        intro q hq
        refine (h2_mat_det_analytic fun i j => ?_).continuousAt.continuousWithinAt
        have : (fun x : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) => (1 - x.1 • Kmat x.2) i j) =
            fun x => (1 : Matrix (Fin 4) (Fin 4) ℂ) i j - x.1 * Kmat x.2 i j := by
          funext x; simp
        rw [this]
        exact analyticAt_const.sub (analyticAt_fst.mul ((hK_ana i j q.2 hq.2).comp analyticAt_snd))
      have heq : {q : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) | q.2 ∈ U0 ∧ (1 - q.1 • Kmat q.2).det ≠ 0} =
          (Set.univ ×ˢ U0) ∩ (fun q => (1 - q.1 • Kmat q.2).det) ⁻¹' {z : ℂ | z ≠ 0} := by
        ext q; simp
      rw [heq]
      exact hcont.isOpen_inter_preimage (isOpen_univ.prod hU0_open) isOpen_ne
    obtain ⟨U_raw, hOU_raw, hp0U_raw, hdetK_raw⟩ := h2_tube_lemma (isCompact_closedBall (1 / 2 : ℂ) 1) hdetK_open
      (fun t _ => ⟨hp0_U0, by simp [hK0]⟩)
    let U : Set (ℂ × (Fin 4 → Fin 4 → ℂ)) := U_raw ∩ U0
    have hOU : IsOpen U := hOU_raw.inter hU0_open
    have hp0U : p0 ∈ U := ⟨hp0U_raw, hp0_U0⟩
    have hUU0 : U ⊆ U0 := Set.inter_subset_right
    have hdetK : ∀ t ∈ Metric.closedBall (1 / 2 : ℂ) 1, ∀ p ∈ U, (1 - t • Kmat p).det ≠ 0 :=
      fun t ht p hp => (hdetK_raw t ht p hp.1).2
    have hlam_ana : AnalyticOnNhd ℂ (fun q : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) => lamRel q.1 q.2)
        (Metric.ball (1 / 2 : ℂ) 1 ×ˢ U) := fun q _ =>
      analyticAt_const.add (analyticAt_fst.mul
        ((analyticAt_const.mul (analyticAt_fst.comp analyticAt_snd)).sub analyticAt_const))
    have hLRel_ana : ∀ i j : Fin 4,
        AnalyticOnNhd ℂ (fun q : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) => LRel q.1 q.2 i j)
          (Metric.ball (1 / 2 : ℂ) 1 ×ˢ U) := by
      intro i j q hq
      have hdet_q : (1 - q.1 • Kmat q.2).det ≠ 0 :=
        hdetK q.1 (Metric.ball_subset_closedBall hq.1) q.2 hq.2
      have hK_q : ∀ r c : Fin 4, AnalyticAt ℂ (fun x : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) => Kmat x.2 r c) q :=
        fun r c => (hK_ana r c q.2 (hUU0 hq.2)).comp analyticAt_snd
      have hinv_q := h2_mat_inv_analytic (F := fun x : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) => 1 - x.1 • Kmat x.2)
        (fun r c => by
          have : (fun x : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) => (1 - x.1 • Kmat x.2) r c) =
              fun x => (1 : Matrix (Fin 4) (Fin 4) ℂ) r c - x.1 * Kmat x.2 r c := by
            funext x; simp
          rw [this]; exact analyticAt_const.sub (analyticAt_fst.mul (hK_q r c))) hdet_q
      have hplus_q : ∀ r c : Fin 4,
          AnalyticAt ℂ (fun x : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) => (1 + x.1 • Kmat x.2) r c) q := by
        intro r c
        have : (fun x : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) => (1 + x.1 • Kmat x.2) r c) =
            fun x => (1 : Matrix (Fin 4) (Fin 4) ℂ) r c + x.1 * Kmat x.2 r c := by
          funext x; simp
        rw [this]; exact analyticAt_const.add (analyticAt_fst.mul (hK_q r c))
      have hC_q : ∀ r c : Fin 4,
          AnalyticAt ℂ (fun x : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) =>
            ((1 + x.1 • Kmat x.2) * (1 - x.1 • Kmat x.2)⁻¹) r c) q := by
        intro r c
        have : (fun x : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) =>
              ((1 + x.1 • Kmat x.2) * (1 - x.1 • Kmat x.2)⁻¹) r c) =
            fun x => ∑ k : Fin 4, (1 + x.1 • Kmat x.2) r k * (1 - x.1 • Kmat x.2)⁻¹ k c := by
          funext x; simp [Matrix.mul_apply]
        rw [this]
        exact h2_analyticAt_sum _ _ _ fun k _ => (hplus_q r k).mul (hinv_q k c)
      have hdil_q : ∀ r c : Fin 4,
          AnalyticAt ℂ (fun x : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) => h2SympDil (lamRel x.1 x.2) r c) q := by
        intro r c; fin_cases r <;> fin_cases c <;> simp [h2SympDil] <;>
          first | exact hlam_ana q hq | exact analyticAt_const
      have : (fun x : ℂ × (ℂ × (Fin 4 → Fin 4 → ℂ)) => LRel x.1 x.2 i j) =
          fun x => ∑ k : Fin 4, h2SympDil (lamRel x.1 x.2) i k *
            ((1 + x.1 • Kmat x.2) * (1 - x.1 • Kmat x.2)⁻¹) k j := by
        funext x; simp [LRel, Matrix.mul_apply]
      rw [this]
      exact h2_analyticAt_sum _ _ _ fun k _ => (hdil_q i k).mul (hC_q k j)
    refine ⟨U, lamRel, LRel, hOU, hp0U, hlam_ana, hLRel_ana, fun p hpU hpCsp => ?_⟩
    have hpU0 := hUU0 hpU
    have hMsp_sp : h2IsSp4 (Msp p) := by
      have hs_ne : p0.1⁻¹ * p.1 ≠ 0 := mul_ne_zero (inv_ne_zero hp0.1) hpCsp.1
      have hrel : h2IsCSp4 (p0.1⁻¹ * p.1) (L0⁻¹ * Matrix.of p.2) := by
        refine ⟨hs_ne, ?_⟩
        calc
          (L0⁻¹ * Matrix.of p.2).transpose * h2J4 * (L0⁻¹ * Matrix.of p.2)
            = (Matrix.of p.2).transpose * ((L0⁻¹).transpose * h2J4 * L0⁻¹) * Matrix.of p.2 := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (Matrix.of p.2).transpose * (p0.1⁻¹ • h2J4) * Matrix.of p.2 := by rw [hL0_inv_csp.2]
          _ = p0.1⁻¹ • ((Matrix.of p.2).transpose * h2J4 * Matrix.of p.2) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul]
          _ = (p0.1⁻¹ * p.1) • h2J4 := by rw [hpCsp.2, smul_smul]
      unfold h2IsSp4
      calc
        (Msp p).transpose * h2J4 * Msp p
          = (L0⁻¹ * Matrix.of p.2).transpose *
              ((h2SympDil (p0.1⁻¹ * p.1)⁻¹).transpose * h2J4 * h2SympDil (p0.1⁻¹ * p.1)⁻¹) *
              (L0⁻¹ * Matrix.of p.2) := by
            simp only [Msp, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (L0⁻¹ * Matrix.of p.2).transpose * ((p0.1⁻¹ * p.1)⁻¹ • h2J4) *
              (L0⁻¹ * Matrix.of p.2) := by rw [(hdil_csp _ (inv_ne_zero hs_ne)).2]
        _ = (p0.1⁻¹ * p.1)⁻¹ • ((L0⁻¹ * Matrix.of p.2).transpose * h2J4 * (L0⁻¹ * Matrix.of p.2)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul]
        _ = h2J4 := by rw [hrel.2, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
    have hcay := h2_cayley_sp4 hMsp_sp hpU0.2.2
    have hlam0 : lamRel 0 p = 1 := by simp [lamRel]
    have hlam1 : lamRel 1 p = p0.1⁻¹ * p.1 := by simp [lamRel]
    have hdil1 : h2SympDil (1 : ℂ) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [h2SympDil]
    refine ⟨hlam0, hlam1, ?_, ?_, ?_⟩
    · simp [LRel, hlam0, hdil1]
    · dsimp only [LRel]
      rw [hlam1, one_smul, hcay.1]
      dsimp only [Msp]
      rw [← Matrix.mul_assoc, hdil_mul_inv _ (mul_ne_zero (inv_ne_zero hp0.1) hpCsp.1),
        Matrix.one_mul]
    · intro t ht
      have ht_norm : ‖t‖ < 3 / 2 := by
        have h1 : ‖t - (1 / 2 : ℂ)‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using ht
        have h2 : ‖t‖ ≤ ‖t - (1 / 2 : ℂ)‖ + ‖(1 / 2 : ℂ)‖ := by
          have : t = (t - (1 / 2 : ℂ)) + (1 / 2 : ℂ) := by ring
          calc ‖t‖ = ‖(t - (1 / 2 : ℂ)) + (1 / 2 : ℂ)‖ := by rw [← this]
            _ ≤ ‖t - (1 / 2 : ℂ)‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
        have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        linarith
      have hlam_ne : lamRel t p ≠ 0 := by
        intro h0
        have heq : t * (p0.1⁻¹ * p.1 - 1) = -1 := by linear_combination h0
        have hn : ‖t * (p0.1⁻¹ * p.1 - 1)‖ = 1 := by rw [heq]; simp
        rw [norm_mul] at hn
        have hlt : ‖t‖ * ‖p0.1⁻¹ * p.1 - 1‖ < (3 / 2 : ℝ) * (1 / 2) := by
          have hnn : 0 ≤ ‖p0.1⁻¹ * p.1 - 1‖ := norm_nonneg _
          have hlt1 : ‖t‖ * ‖p0.1⁻¹ * p.1 - 1‖ ≤ (3 / 2 : ℝ) * ‖p0.1⁻¹ * p.1 - 1‖ :=
            mul_le_mul_of_nonneg_right (le_of_lt ht_norm) hnn
          have hlt2 : (3 / 2 : ℝ) * ‖p0.1⁻¹ * p.1 - 1‖ < (3 / 2 : ℝ) * (1 / 2) :=
            mul_lt_mul_of_pos_left hpU0.2.1 (by norm_num)
          linarith
        linarith
      have hCsp : h2IsSp4 ((1 + t • Kmat p) * (1 - t • Kmat p)⁻¹) :=
        hcay.2 t (hdetK t (Metric.ball_subset_closedBall ht) p hpU)
      have hdil_t := hdil_csp (lamRel t p) hlam_ne
      refine ⟨hlam_ne, ?_⟩
      calc
        (LRel t p).transpose * h2J4 * LRel t p
          = ((1 + t • Kmat p) * (1 - t • Kmat p)⁻¹).transpose *
              ((h2SympDil (lamRel t p)).transpose * h2J4 * h2SympDil (lamRel t p)) *
              ((1 + t • Kmat p) * (1 - t • Kmat p)⁻¹) := by
            simp only [LRel, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (lamRel t p) • (((1 + t • Kmat p) * (1 - t • Kmat p)⁻¹).transpose * h2J4 *
              ((1 + t • Kmat p) * (1 - t • Kmat p)⁻¹)) := by
            rw [hdil_t.2, Matrix.mul_smul, Matrix.smul_mul]
        _ = (lamRel t p) • h2J4 := by rw [hCsp]
  -- Extract finite subcover of compact K
  choose U_of lam_of L_of hOU_of hp0_of hlam_of hL_of hprop_of using
    fun p0 : K => hlocal p0.1 (hK_csp p0.1 p0.2)
  have hcov : K ⊆ ⋃ p0 : K, U_of p0 := fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hp0_of ⟨p, hp⟩⟩
  obtain ⟨sfin, hsfin⟩ := hK.elim_finite_subcover U_of hOU_of hcov
  let e := sfin.equivFin
  refine ⟨sfin.card, fun k => (e.symm k).1.1, fun k => U_of (e.symm k).1,
    fun k => lam_of (e.symm k).1, fun k => L_of (e.symm k).1,
    fun k => ⟨hK_csp (e.symm k).1.1 (e.symm k).1.2, hOU_of (e.symm k).1⟩, ?_,
    fun k => ⟨hlam_of (e.symm k).1, hL_of (e.symm k).1, hprop_of (e.symm k).1⟩⟩
  intro p hp
  have hmem := hsfin hp
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨p0, hp0s, hpU⟩ := hmem
  exact Set.mem_iUnion.mpr ⟨e ⟨p0, hp0s⟩, by simpa using hpU⟩

/-! ### Part 2d: Weighted Path `R_s = δ_s^{-1} R δ_s` Joint Analyticity, Inversion, and Multiplier Margin -/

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

private lemma h2_analytic_div_s {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {Srad r : ℝ} (hS : 0 < Srad) (_hr : 0 < r)
    {f : ℂ × H2ContactPt → F}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) Srad ×ˢ Metric.ball (0 : H2ContactPt) r))
    (hf0 : ∀ x ∈ Metric.ball (0 : H2ContactPt) r, f (0, x) = 0) :
    let Om : Set (ℂ × H2ContactPt) := Metric.ball (0 : ℂ) Srad ×ˢ Metric.ball (0 : H2ContactPt) r
    ∃ g : ℂ × H2ContactPt → F,
      AnalyticOnNhd ℂ g Om ∧
      (∀ p ∈ Om, f p = p.1 • g p) ∧
      (∀ x ∈ Metric.ball (0 : H2ContactPt) r, g (0, x) = fderiv ℂ f (0, x) (1, 0)) :=
  h2_analytic_div_s_gen hS Metric.isOpen_ball hf hf0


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

private lemma h2_weightedPath_of_leadingId {R : H2ContactPt → H2ContactPt} (hR : h2HasWeightedLeadingId R)
    {Srad : ℝ} (hS : 0 < Srad) {ρ : ℝ} (hρ : 0 < ρ)
    (hRana : AnalyticOnNhd ℂ R (Metric.ball (0 : H2ContactPt) ρ)) :
    let r : ℝ := ρ / (2 * max (Srad ^ 2) Srad)
    let Om : Set (ℂ × H2ContactPt) := Metric.ball (0 : ℂ) Srad ×ˢ Metric.ball (0 : H2ContactPt) r
    0 < r ∧
    (∀ p ∈ Om, h2WeightDil p.1 p.2 ∈ Metric.ball (0 : H2ContactPt) ρ) ∧
    AnalyticOnNhd ℂ (fun p : ℂ × H2ContactPt => h2WeightedPath R p.1 p.2) Om ∧
    ∃ G : ℂ × H2ContactPt → H2ContactPt, AnalyticOnNhd ℂ G Om ∧
      ∀ p ∈ Om, h2WeightedPath R p.1 p.2 - p.2 = p.1 • G p := by
  dsimp only
  have hMpos : 0 < max (Srad ^ 2) Srad := lt_of_lt_of_le hS (le_max_right _ _)
  set r : ℝ := ρ / (2 * max (Srad ^ 2) Srad)
  have hr : 0 < r := div_pos hρ (by positivity)
  set Om : Set (ℂ × H2ContactPt) := Metric.ball (0 : ℂ) Srad ×ˢ Metric.ball (0 : H2ContactPt) r
  have hmaps : ∀ p ∈ Om, h2WeightDil p.1 p.2 ∈ Metric.ball (0 : H2ContactPt) ρ := by
    intro p hp
    simp only [Om, Set.mem_prod, Metric.mem_ball, dist_zero_right] at hp ⊢
    have hsp : max (‖p.1‖ ^ 2) ‖p.1‖ ≤ max (Srad ^ 2) Srad := by
      apply max_le
      · exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hp.1) 2) (le_max_left _ _)
      · exact le_trans (le_of_lt hp.1) (le_max_right _ _)
    have hbd := h2_weightDil_norm_le p.1 p.2
    have h1 : max (‖p.1‖ ^ 2) ‖p.1‖ * ‖p.2‖ ≤ max (Srad ^ 2) Srad * r :=
      mul_le_mul hsp (le_of_lt hp.2) (norm_nonneg _) (le_of_lt hMpos)
    have h2 : max (Srad ^ 2) Srad * r < ρ := by
      have hne : max (Srad ^ 2) Srad ≠ 0 := ne_of_gt hMpos
      have heq : max (Srad ^ 2) Srad * r = ρ / 2 := by
        dsimp only [r]; field_simp [hne]
      rw [heq]; linarith
    exact lt_of_le_of_lt (hbd.trans h1) h2
  have hcomp_ana : AnalyticOnNhd ℂ (fun p : ℂ × H2ContactPt => R (h2WeightDil p.1 p.2)) Om :=
    fun p hp => AnalyticAt.comp (g := R) (f := fun q : ℂ × H2ContactPt => h2WeightDil q.1 q.2)
      (hRana _ (hmaps p hp)) (h2_weightDil_ana p.1 p.2)
  have hdil0 : ∀ x : H2ContactPt, h2WeightDil 0 x = 0 := fun x => by
    apply Prod.ext
    · simp [h2WeightDil]
    · apply Prod.ext <;> (funext i; simp [h2WeightDil])
  -- Component 2: divide (R (δ_s x)).2 by s, check value at s = 0 is x.2, then divide remainder by s
  have hf2_ana : AnalyticOnNhd ℂ (fun p : ℂ × H2ContactPt => (R (h2WeightDil p.1 p.2)).2) Om :=
    fun p hp => ((ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).analyticAt _).comp
      (hcomp_ana p hp)
  have hf2_zero : ∀ x ∈ Metric.ball (0 : H2ContactPt) r, (R (h2WeightDil 0 x)).2 = 0 := fun x _ => by
    rw [hdil0, hR.2.1]; rfl
  obtain ⟨g2, hg2_ana, hg2_mul, hg2_zero⟩ := h2_analytic_div_s hS hr hf2_ana hf2_zero
  have hR2_ana : AnalyticAt ℂ (fun y : H2ContactPt => (R y).2) 0 :=
    ((ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).analyticAt _).comp hR.1
  have hR1_ana : AnalyticAt ℂ (fun y : H2ContactPt => (R y).1) 0 :=
    ((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).analyticAt _).comp hR.1
  have hdil_s_deriv : ∀ x : H2ContactPt,
      HasDerivAt (fun s : ℂ => h2WeightDil s x) (0, x.2) 0 := fun x => by
    have h1 : HasDerivAt (fun s : ℂ => s ^ 2 * x.1) 0 0 := by
      have := ((hasDerivAt_pow 2 (0 : ℂ)).mul_const x.1)
      simpa using this
    have h2a : HasDerivAt (fun s : ℂ => fun i : Fin 2 => s * x.2.1 i) x.2.1 0 :=
      h2_hasDerivAt_fin2
        (by simpa using (hasDerivAt_id (0 : ℂ)).mul_const (x.2.1 0))
        (by simpa using (hasDerivAt_id (0 : ℂ)).mul_const (x.2.1 1))
    have h2b : HasDerivAt (fun s : ℂ => fun i : Fin 2 => s * x.2.2 i) x.2.2 0 :=
      h2_hasDerivAt_fin2
        (by simpa using (hasDerivAt_id (0 : ℂ)).mul_const (x.2.2 0))
        (by simpa using (hasDerivAt_id (0 : ℂ)).mul_const (x.2.2 1))
    exact h1.prodMk (h2a.prodMk h2b)
  have hg2_at0 : ∀ x ∈ Metric.ball (0 : H2ContactPt) r, g2 (0, x) = x.2 := by
    intro x hx
    rw [hg2_zero x hx]
    have h1 : HasDerivAt (fun s : ℂ => (R (h2WeightDil s x)).2)
        (fderiv ℂ (fun q : ℂ × H2ContactPt => (R (h2WeightDil q.1 q.2)).2) (0, x) (1, 0)) 0 := by
      have hline : HasDerivAt (fun s : ℂ => (s, x)) (1, 0) 0 :=
        (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const 0 x)
      exact (hf2_ana (0, x) ⟨by simp [hS], hx⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hline
    have h2 : HasDerivAt (fun s : ℂ => (R (h2WeightDil s x)).2)
        (fderiv ℂ (fun y : H2ContactPt => (R y).2) 0 (0, x.2)) 0 := by
      have hR2_at : HasFDerivAt (fun y : H2ContactPt => (R y).2)
          (fderiv ℂ (fun y : H2ContactPt => (R y).2) 0) (h2WeightDil 0 x) := by
        rw [hdil0]; exact hR2_ana.differentiableAt.hasFDerivAt
      have h := hR2_at.comp_hasDerivAt 0 (hdil_s_deriv x)
      exact h
    rw [h1.unique h2, hR.2.2.1 x.2]
  have hg2_eq_path : ∀ p ∈ Om, g2 p = (h2WeightedPath R p.1 p.2).2 := by
    intro p hp
    by_cases hs : p.1 = 0
    · have hp0 : p = (0, p.2) := Prod.ext hs rfl
      rw [hp0, h2WeightedPath]; simp [hg2_at0 p.2 hp.2]
    · have h1 := hg2_mul p hp
      simp only [h2WeightedPath, hs, ↓reduceIte, h2WeightDil]
      change g2 p = p.1⁻¹ • (R (h2WeightDil p.1 p.2)).2
      rw [h1, inv_smul_smul₀ hs]
  -- Component 1: divide (R (δ_s x)).1 twice by s, check value at s = 0 is x.1
  have hf1_ana : AnalyticOnNhd ℂ (fun p : ℂ × H2ContactPt => (R (h2WeightDil p.1 p.2)).1) Om :=
    fun p hp => ((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).analyticAt _).comp
      (hcomp_ana p hp)
  have hf1_zero : ∀ x ∈ Metric.ball (0 : H2ContactPt) r, (R (h2WeightDil 0 x)).1 = 0 := fun x _ => by
    rw [hdil0, hR.2.1]; rfl
  obtain ⟨h1, hh1_ana, hh1_mul, hh1_zero⟩ := h2_analytic_div_s hS hr hf1_ana hf1_zero
  have hh1_at0 : ∀ x ∈ Metric.ball (0 : H2ContactPt) r, h1 (0, x) = 0 := by
    intro x hx
    rw [hh1_zero x hx]
    have ha : HasDerivAt (fun s : ℂ => (R (h2WeightDil s x)).1)
        (fderiv ℂ (fun q : ℂ × H2ContactPt => (R (h2WeightDil q.1 q.2)).1) (0, x) (1, 0)) 0 := by
      have hline : HasDerivAt (fun s : ℂ => (s, x)) (1, 0) 0 :=
        (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const 0 x)
      exact (hf1_ana (0, x) ⟨by simp [hS], hx⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hline
    have hb : HasDerivAt (fun s : ℂ => (R (h2WeightDil s x)).1)
        (fderiv ℂ (fun y : H2ContactPt => (R y).1) 0 (0, x.2)) 0 := by
      have hR1_at : HasFDerivAt (fun y : H2ContactPt => (R y).1)
          (fderiv ℂ (fun y : H2ContactPt => (R y).1) 0) (h2WeightDil 0 x) := by
        rw [hdil0]; exact hR1_ana.differentiableAt.hasFDerivAt
      have h := hR1_at.comp_hasDerivAt 0 (hdil_s_deriv x)
      exact h
    rw [ha.unique hb, hR.2.2.2.2.1 x.2]
  obtain ⟨g1, hg1_ana, hg1_mul, _⟩ := h2_analytic_div_s hS hr hh1_ana hh1_at0
  have hg1_sq : ∀ p ∈ Om, (R (h2WeightDil p.1 p.2)).1 = p.1 ^ 2 * g1 p := fun p hp => by
    have ha := hh1_mul p hp
    have hb := hg1_mul p hp
    simp only [smul_eq_mul] at ha hb
    rw [ha, hb, sq, mul_assoc]
  have hg1_at0 : ∀ x ∈ Metric.ball (0 : H2ContactPt) r, g1 (0, x) = x.1 := by
    intro x hx
    have hg1_s_ana : AnalyticAt ℂ (fun s : ℂ => g1 (s, x)) 0 :=
      AnalyticAt.comp (g := g1) (f := fun s : ℂ => (s, x))
        (hg1_ana (0, x) ⟨by simp [hS], hx⟩) (h2_analyticAt_prod analyticAt_id analyticAt_const)
    -- Compute iteratedDeriv 2 of s ↦ s^2 * g1 (s, x) at 0 = 2 * g1 (0, x)
    have h2rhs : iteratedDeriv 2 (fun s : ℂ => s ^ 2 * g1 (s, x)) 0 = 2 * g1 (0, x) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun s : ℂ => s ^ 2 * g1 (s, x)) =ᶠ[𝓝 (0 : ℂ)]
          fun s : ℂ => (2 * s) * g1 (s, x) + s ^ 2 * deriv (fun t => g1 (t, x)) s := by
        filter_upwards [hg1_s_ana.eventually_analyticAt] with s hs
        have hsq : HasDerivAt (fun t : ℂ => t ^ 2) (2 * s) s := by
          simpa using hasDerivAt_pow 2 s
        exact (hsq.mul hs.differentiableAt.hasDerivAt).deriv
      rw [hd1.deriv_eq]
      have hd2a : HasDerivAt (fun s : ℂ => (2 * s) * g1 (s, x)) (2 * g1 (0, x)) 0 := by
        have h2s : HasDerivAt (fun s : ℂ => 2 * s) 2 0 :=
          ((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).congr_deriv (mul_one (2 : ℂ))
        exact (h2s.mul hg1_s_ana.differentiableAt.hasDerivAt).congr_deriv (by ring)
      have hd2b : HasDerivAt (fun s : ℂ => s ^ 2 * deriv (fun t => g1 (t, x)) s) 0 0 := by
        have hsq0 : HasDerivAt (fun t : ℂ => t ^ 2) 0 0 :=
          (hasDerivAt_pow 2 (0 : ℂ)).congr_deriv (by norm_num)
        exact (hsq0.mul hg1_s_ana.deriv.differentiableAt.hasDerivAt).congr_deriv (by ring)
      have htot := (hd2a.add hd2b).deriv
      change deriv (fun s : ℂ => (2 * s) * g1 (s, x) + s ^ 2 * deriv (fun t => g1 (t, x)) s) 0 =
        2 * g1 (0, x) + 0 at htot
      rw [htot, add_zero]
    -- Compute iteratedDeriv 2 of s ↦ (R (h2WeightDil s x)).1 at 0 = 2 * x.1
    have h2lhs : iteratedDeriv 2 (fun s : ℂ => (R (h2WeightDil s x)).1) 0 = 2 * x.1 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hgamma_d : ∀ s : ℂ, HasDerivAt (fun t : ℂ => h2WeightDil t x)
          (2 * s * x.1, x.2) s := fun s => by
        have h1 : HasDerivAt (fun t : ℂ => t ^ 2 * x.1) (2 * s * x.1) s := by
          simpa [pow_one] using (hasDerivAt_pow 2 s).mul_const x.1
        have h2a : HasDerivAt (fun t : ℂ => fun i : Fin 2 => t * x.2.1 i) x.2.1 s :=
          h2_hasDerivAt_fin2
            (by simpa using (hasDerivAt_id s).mul_const (x.2.1 0))
            (by simpa using (hasDerivAt_id s).mul_const (x.2.1 1))
        have h2b : HasDerivAt (fun t : ℂ => fun i : Fin 2 => t * x.2.2 i) x.2.2 s :=
          h2_hasDerivAt_fin2
            (by simpa using (hasDerivAt_id s).mul_const (x.2.2 0))
            (by simpa using (hasDerivAt_id s).mul_const (x.2.2 1))
        exact h1.prodMk (h2a.prodMk h2b)
      have hd1 : deriv (fun s : ℂ => (R (h2WeightDil s x)).1) =ᶠ[𝓝 (0 : ℂ)]
          fun s : ℂ => fderiv ℂ (fun y => (R y).1) (h2WeightDil s x) (2 * s * x.1, x.2) := by
        have h0in : ∀ᶠ s in 𝓝 (0 : ℂ), (s, x) ∈ Om :=
          Filter.Eventually.mono
            (Metric.isOpen_ball.mem_nhds (by simp [hS] : (0 : ℂ) ∈ Metric.ball (0 : ℂ) Srad))
            fun s hs => ⟨hs, hx⟩
        filter_upwards [h0in] with s hs
        have hRs : AnalyticAt ℂ (fun y : H2ContactPt => (R y).1) (h2WeightDil s x) :=
          ((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).analyticAt _).comp
            (hRana _ (hmaps (s, x) hs))
        exact (hRs.differentiableAt.hasFDerivAt.comp_hasDerivAt s (hgamma_d s)).deriv
      rw [hd1.deriv_eq]
      -- Split fderiv at (2*s*x.1, x.2) = (2*s*x.1) * fderiv (1, 0) + fderiv (0, x.2)
      have hsplit : (fun s : ℂ => fderiv ℂ (fun y => (R y).1) (h2WeightDil s x) (2 * s * x.1, x.2)) =
          fun s : ℂ => (2 * s * x.1) * fderiv ℂ (fun y => (R y).1) (h2WeightDil s x) (1, 0, 0) +
            fderiv ℂ (fun y => (R y).1) (h2WeightDil s x) (0, x.2) := by
        funext s
        have hv : ((2 * s * x.1 : ℂ), x.2) =
            (2 * s * x.1) • ((1 : ℂ), (0 : Fin 2 → ℂ), (0 : Fin 2 → ℂ)) + (0, x.2) := by
          apply Prod.ext <;> simp
        rw [hv, map_add, map_smul, smul_eq_mul]
      rw [hsplit]
      have hdir1_ana : AnalyticAt ℂ (fun y => fderiv ℂ (fun z => (R z).1) y (1, 0, 0)) 0 :=
        DirectionalDerivatives.analyticAt_directional hR1_ana (1, 0, 0)
      have hdir2_ana : AnalyticAt ℂ (fun y => fderiv ℂ (fun z => (R z).1) y (0, x.2)) 0 :=
        DirectionalDerivatives.analyticAt_directional hR1_ana (0, x.2)
      have hterm1 : HasDerivAt
          (fun s : ℂ => (2 * s * x.1) * fderiv ℂ (fun y => (R y).1) (h2WeightDil s x) (1, 0, 0))
          (2 * x.1) 0 := by
        have ha : HasDerivAt (fun s : ℂ => 2 * s * x.1) (2 * x.1) 0 :=
          (((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).mul_const x.1).congr_deriv (by ring)
        have hb : DifferentiableAt ℂ
            (fun s : ℂ => fderiv ℂ (fun y => (R y).1) (h2WeightDil s x) (1, 0, 0)) 0 := by
          have hd1_at : HasFDerivAt (fun y => fderiv ℂ (fun z => (R z).1) y (1, 0, 0))
              (fderiv ℂ (fun y => fderiv ℂ (fun z => (R z).1) y (1, 0, 0)) 0) (h2WeightDil 0 x) := by
            rw [hdil0]; exact hdir1_ana.differentiableAt.hasFDerivAt
          exact (hd1_at.comp_hasDerivAt 0 (hdil_s_deriv x)).differentiableAt
        exact (ha.mul hb.hasDerivAt).congr_deriv
          (by simp only [mul_zero, zero_mul, add_zero, hdil0, hR.2.2.2.1, mul_one])
      have hterm2 : HasDerivAt
          (fun s : ℂ => fderiv ℂ (fun y => (R y).1) (h2WeightDil s x) (0, x.2)) 0 0 := by
        have hd2_at : HasFDerivAt (fun y => fderiv ℂ (fun z => (R z).1) y (0, x.2))
            (fderiv ℂ (fun y => fderiv ℂ (fun z => (R z).1) y (0, x.2)) 0) (h2WeightDil 0 x) := by
          rw [hdil0]; exact hdir2_ana.differentiableAt.hasFDerivAt
        have hcomp := hd2_at.comp_hasDerivAt 0 (hdil_s_deriv x)
        have h0_eq : fderiv ℂ (fun y => fderiv ℂ (fun z => (R z).1) y (0, x.2)) 0 (0, x.2) = 0 := by
          have hiter := hR.2.2.2.2.2 x.2
          rw [iteratedDeriv_succ, iteratedDeriv_one] at hiter
          have hline_d : ∀ s : ℂ, HasDerivAt
              (fun t : ℂ => ((0 : ℂ), fun i => t * x.2.1 i, fun i => t * x.2.2 i)) (0, x.2) s := by
            intro s
            have h2a : HasDerivAt (fun t : ℂ => fun i : Fin 2 => t * x.2.1 i) x.2.1 s :=
              h2_hasDerivAt_fin2
                (by simpa using (hasDerivAt_id s).mul_const (x.2.1 0))
                (by simpa using (hasDerivAt_id s).mul_const (x.2.1 1))
            have h2b : HasDerivAt (fun t : ℂ => fun i : Fin 2 => t * x.2.2 i) x.2.2 s :=
              h2_hasDerivAt_fin2
                (by simpa using (hasDerivAt_id s).mul_const (x.2.2 0))
                (by simpa using (hasDerivAt_id s).mul_const (x.2.2 1))
            exact (hasDerivAt_const s (0 : ℂ)).prodMk (h2a.prodMk h2b)
          have h0v : ((0 : ℂ), (fun i => (0 : ℂ) * x.2.1 i), (fun i => (0 : ℂ) * x.2.2 i)) = 0 := by
            apply Prod.ext
            · rfl
            · apply Prod.ext <;> (funext i; simp)
          have hd_lin : deriv (fun s : ℂ => (R (0, fun i => s * x.2.1 i, fun i => s * x.2.2 i)).1) =ᶠ[𝓝 (0 : ℂ)]
              fun s : ℂ => fderiv ℂ (fun y => (R y).1) (0, fun i => s * x.2.1 i, fun i => s * x.2.2 i) (0, x.2) := by
            have hc : ContinuousAt (fun s : ℂ => ((0 : ℂ), fun i => s * x.2.1 i, fun i => s * x.2.2 i)) 0 :=
              (hline_d 0).continuousAt
            have hev0 : ∀ᶠ y in 𝓝 ((0 : ℂ), (fun i => (0 : ℂ) * x.2.1 i), (fun i => (0 : ℂ) * x.2.2 i)),
                AnalyticAt ℂ (fun z => (R z).1) y := by
              rw [h0v]; exact hR1_ana.eventually_analyticAt
            filter_upwards [hc.eventually hev0] with s hs
            exact (hs.differentiableAt.hasFDerivAt.comp_hasDerivAt s (hline_d s)).deriv
          rw [hd_lin.deriv_eq] at hiter
          have hd2_0 : HasFDerivAt (fun y => fderiv ℂ (fun z => (R z).1) y (0, x.2))
              (fderiv ℂ (fun y => fderiv ℂ (fun z => (R z).1) y (0, x.2)) 0)
              ((0 : ℂ), (fun i => (0 : ℂ) * x.2.1 i), (fun i => (0 : ℂ) * x.2.2 i)) := by
            rw [h0v]; exact hdir2_ana.differentiableAt.hasFDerivAt
          have hcomp0 := hd2_0.comp_hasDerivAt 0 (hline_d 0)
          have hcd : deriv (fun s : ℂ =>
              fderiv ℂ (fun y => (R y).1) (0, fun i => s * x.2.1 i, fun i => s * x.2.2 i) (0, x.2)) 0 =
              fderiv ℂ (fun y => fderiv ℂ (fun z => (R z).1) y (0, x.2)) 0 (0, x.2) := hcomp0.deriv
          rw [hcd] at hiter
          exact hiter
        exact hcomp.congr_deriv h0_eq
      have htot := (hterm1.add hterm2).deriv
      change deriv (fun s : ℂ => (2 * s * x.1) * fderiv ℂ (fun y => (R y).1) (h2WeightDil s x) (1, 0, 0) +
        fderiv ℂ (fun y => (R y).1) (h2WeightDil s x) (0, x.2)) 0 = 2 * x.1 + 0 at htot
      rw [htot, add_zero]
    have hEq_s : (fun s : ℂ => (R (h2WeightDil s x)).1) =ᶠ[𝓝 (0 : ℂ)]
        fun s : ℂ => s ^ 2 * g1 (s, x) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (by simp [hS] : (0 : ℂ) ∈ Metric.ball 0 Srad)] with s hs
      exact hg1_sq (s, x) ⟨hs, hx⟩
    have h2eq : iteratedDeriv 2 (fun s : ℂ => (R (h2WeightDil s x)).1) 0 =
        iteratedDeriv 2 (fun s : ℂ => s ^ 2 * g1 (s, x)) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
      exact hEq_s.deriv.deriv_eq
    rw [h2lhs, h2rhs] at h2eq
    linear_combination -(1 / 2 : ℂ) * h2eq
  have hg1_eq_path : ∀ p ∈ Om, g1 p = (h2WeightedPath R p.1 p.2).1 := by
    intro p hp
    by_cases hs : p.1 = 0
    · have hp0 : p = (0, p.2) := Prod.ext hs rfl
      rw [hp0, h2WeightedPath]; simp [hg1_at0 p.2 hp.2]
    · have h1 := hg1_sq p hp
      simp only [h2WeightedPath, hs, ↓reduceIte]
      change g1 p = (p.1⁻¹) ^ 2 * (R (h2WeightDil p.1 p.2)).1
      rw [h1, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hs), one_mul]
  have hpath_eq : Set.EqOn (fun p : ℂ × H2ContactPt => h2WeightedPath R p.1 p.2)
      (fun p => (g1 p, g2 p)) Om := fun p hp =>
    Prod.ext (hg1_eq_path p hp).symm (hg2_eq_path p hp).symm
  have hOmOpen : IsOpen Om := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hpath_ana : AnalyticOnNhd ℂ (fun p : ℂ × H2ContactPt => h2WeightedPath R p.1 p.2) Om := by
    intro p hp
    have hev : (fun q : ℂ × H2ContactPt => h2WeightedPath R q.1 q.2) =ᶠ[𝓝 p] fun q => (g1 q, g2 q) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Om, hOmOpen.mem_nhds hp, hpath_eq⟩
    exact (h2_analyticAt_prod (hg1_ana p hp) (hg2_ana p hp)).congr hev.symm
  -- Factor remainder R_s x - x = s • G (s, x) via one more division by s
  have hrem_ana : AnalyticOnNhd ℂ (fun p : ℂ × H2ContactPt => h2WeightedPath R p.1 p.2 - p.2) Om :=
    hpath_ana.sub (fun p _ => analyticAt_snd)
  have hrem_zero : ∀ x ∈ Metric.ball (0 : H2ContactPt) r, h2WeightedPath R 0 x - x = 0 := fun x _ => by
    simp [h2WeightedPath]
  obtain ⟨G, hG_ana, hG_mul, _⟩ := h2_analytic_div_s hS hr hrem_ana hrem_zero
  exact ⟨hr, hmaps, hpath_ana, G, hG_ana, hG_mul⟩

private lemma h2_part2d :
    ∀ (R RInv : H2ContactPt → H2ContactPt) (mu : H2ContactPt → ℂ) (Srad : ℝ),
      1 < Srad →
      h2HasWeightedLeadingId R →
      AnalyticAt ℂ RInv 0 → RInv 0 = 0 →
      (∀ᶠ x in 𝓝 (0 : H2ContactPt), RInv (R x) = x ∧ R (RInv x) = x) →
      AnalyticAt ℂ mu 0 → mu 0 = 1 →
      (∀ᶠ x in 𝓝 (0 : H2ContactPt), ∀ v : H2ContactPt,
        h2Alpha (R x) (fderiv ℂ R x v) = mu x * h2Alpha x v) →
      h2HasWeightedLeadingId RInv ∧
      ∃ r : ℝ, 0 < r ∧
        let Om : Set (ℂ × H2ContactPt) := Metric.ball (0 : ℂ) Srad ×ˢ Metric.ball (0 : H2ContactPt) r
        (∀ x : H2ContactPt, h2WeightedPath R 0 x = x ∧ h2WeightedPath R 1 x = R x) ∧
        AnalyticOnNhd ℂ (fun p : ℂ × H2ContactPt => h2WeightedPath R p.1 p.2) Om ∧
        AnalyticOnNhd ℂ (fun p : ℂ × H2ContactPt => h2WeightedPath RInv p.1 p.2) Om ∧
        (∃ G : ℂ × H2ContactPt → H2ContactPt, AnalyticOnNhd ℂ G Om ∧
          ∀ p ∈ Om, h2WeightedPath R p.1 p.2 - p.2 = p.1 • G p) ∧
        (∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧
          ∀ s ∈ Metric.ball (0 : ℂ) Srad, ∀ x ∈ Metric.ball (0 : H2ContactPt) r',
            h2WeightedPath RInv s (h2WeightedPath R s x) = x ∧
            h2WeightedPath R s (h2WeightedPath RInv s x) = x) ∧
        (∀ s ∈ Metric.ball (0 : ℂ) Srad, ∀ x ∈ Metric.ball (0 : H2ContactPt) r,
          (1 / 2 : ℝ) ≤ ‖mu (h2WeightDil s x)‖ ∧
          ∀ v : H2ContactPt,
            h2Alpha (h2WeightedPath R s x) (fderiv ℂ (fun y => h2WeightedPath R s y) x v) =
              mu (h2WeightDil s x) * h2Alpha x v) := by
  intro R RInv mu Srad hSrad hR hRInv_ana hRInv0 hInv hmu hmu0 hcont
  -- First prove h2HasWeightedLeadingId RInv
  have hcomp_id : (fun x => RInv (R x)) =ᶠ[𝓝 (0 : H2ContactPt)] id := hInv.mono fun x hx => hx.1
  have hfd_comp : (fderiv ℂ RInv 0).comp (fderiv ℂ R 0) = ContinuousLinearMap.id ℂ H2ContactPt := by
    have hRInv_at : HasFDerivAt RInv (fderiv ℂ RInv 0) (R 0) := by
      rw [hR.2.1]; exact hRInv_ana.differentiableAt.hasFDerivAt
    have h1 : fderiv ℂ (fun x => RInv (R x)) 0 = (fderiv ℂ RInv 0).comp (fderiv ℂ R 0) :=
      (hRInv_at.comp 0 hR.1.differentiableAt.hasFDerivAt).fderiv
    have h2 : fderiv ℂ (fun x => RInv (R x)) 0 = ContinuousLinearMap.id ℂ H2ContactPt := by
      rw [hcomp_id.fderiv_eq, fderiv_id]
    rw [← h1, h2]
  have hR_fd_u : ∀ u : (Fin 2 → ℂ) × (Fin 2 → ℂ), fderiv ℂ R 0 (0, u) = (0, u) := fun u => by
    apply Prod.ext
    · have h1 := (hasFDerivAt_fst.comp 0 hR.1.differentiableAt.hasFDerivAt).fderiv
      change ((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).comp (fderiv ℂ R 0)) (0, u) = 0
      rw [← h1]; exact hR.2.2.2.2.1 u
    · have h2 := (hasFDerivAt_snd.comp 0 hR.1.differentiableAt.hasFDerivAt).fderiv
      change ((ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).comp (fderiv ℂ R 0)) (0, u) = u
      rw [← h2]; exact hR.2.2.1 u
  have hRInv_fd_u : ∀ u : (Fin 2 → ℂ) × (Fin 2 → ℂ), fderiv ℂ RInv 0 (0, u) = (0, u) := fun u => by
    have h := congrArg (fun T : H2ContactPt →L[ℂ] H2ContactPt => T (0, u)) hfd_comp
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hR_fd_u] using h
  have hR_fd_e1 : (fderiv ℂ R 0 (1, 0, 0)).1 = 1 := by
    have h1 := (hasFDerivAt_fst.comp 0 hR.1.differentiableAt.hasFDerivAt).fderiv
    change ((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).comp (fderiv ℂ R 0)) (1, 0, 0) = 1
    rw [← h1]; exact hR.2.2.2.1
  have hRInv_fd1 : ∀ v : H2ContactPt, fderiv ℂ (fun x => (RInv x).1) 0 v = v.1 := by
    have hRInv_e1 : (fderiv ℂ RInv 0 (1, 0, 0)).1 = 1 := by
      have h := congrArg (fun T : H2ContactPt →L[ℂ] H2ContactPt => T (1, 0, 0)) hfd_comp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
      have hsplit : fderiv ℂ R 0 (1, 0, 0) = ((1 : ℂ), (0 : Fin 2 → ℂ), (0 : Fin 2 → ℂ)) +
          (0, (fderiv ℂ R 0 (1, 0, 0)).2) := by
        apply Prod.ext
        · simp [hR_fd_e1]
        · simp
      rw [hsplit, map_add, hRInv_fd_u] at h
      have h1 := congrArg Prod.fst h
      simpa using h1
    intro v
    have h1 := (hasFDerivAt_fst.comp 0 hRInv_ana.differentiableAt.hasFDerivAt).fderiv
    change fderiv ℂ (Prod.fst ∘ RInv) 0 v = v.1
    rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
    have hv : v = v.1 • ((1 : ℂ), (0 : Fin 2 → ℂ), (0 : Fin 2 → ℂ)) + (0, v.2) := by
      apply Prod.ext <;> simp
    rw [hv, map_add, map_smul, hRInv_fd_u]
    simp [hRInv_e1]
  have hRInv_id : h2HasWeightedLeadingId RInv := by
    refine ⟨hRInv_ana, hRInv0, ?_, ?_, ?_, ?_⟩
    · intro u
      have h2 := (hasFDerivAt_snd.comp 0 hRInv_ana.differentiableAt.hasFDerivAt).fderiv
      change fderiv ℂ (Prod.snd ∘ RInv) 0 (0, u) = u
      rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', hRInv_fd_u]
    · simpa using hRInv_fd1 (1, 0, 0)
    · intro u; simpa using hRInv_fd1 (0, u)
    · -- iteratedDeriv 2 (fun s => (RInv (0, s • u)).1) 0 = 0 from (RInv (R (0, s • u))).1 = 0
      intro u
      let γ : ℂ → H2ContactPt := fun s => R (0, fun i => s * u.1 i, fun i => s * u.2 i)
      have hline_ana : AnalyticAt ℂ (fun s : ℂ => ((0 : ℂ), fun i => s * u.1 i, fun i => s * u.2 i)) 0 :=
        h2_analyticAt_prod analyticAt_const
          (h2_analyticAt_prod
            (h2_analyticAt_fin2 (analyticAt_id.mul analyticAt_const)
              (analyticAt_id.mul analyticAt_const))
            (h2_analyticAt_fin2 (analyticAt_id.mul analyticAt_const)
              (analyticAt_id.mul analyticAt_const)))
      have h0v : ((0 : ℂ), (fun i => (0 : ℂ) * u.1 i), (fun i => (0 : ℂ) * u.2 i)) = 0 := by
        apply Prod.ext
        · rfl
        · apply Prod.ext <;> (funext i; simp)
      have hγ_ana : AnalyticAt ℂ γ 0 := by
        have hR0' : AnalyticAt ℂ R ((0 : ℂ), (fun i => (0 : ℂ) * u.1 i), (fun i => (0 : ℂ) * u.2 i)) := by
          rw [h0v]; exact hR.1
        exact AnalyticAt.comp (g := R)
          (f := fun s : ℂ => ((0 : ℂ), fun i => s * u.1 i, fun i => s * u.2 i)) hR0' hline_ana
      have hγ0 : γ 0 = 0 := by dsimp only [γ]; rw [h0v, hR.2.1]
      have hline_d : ∀ s : ℂ, HasDerivAt
          (fun t : ℂ => ((0 : ℂ), fun i => t * u.1 i, fun i => t * u.2 i)) (0, u) s := fun s => by
        have h2a : HasDerivAt (fun t : ℂ => fun i : Fin 2 => t * u.1 i) u.1 s :=
          h2_hasDerivAt_fin2
            (by simpa using (hasDerivAt_id s).mul_const (u.1 0))
            (by simpa using (hasDerivAt_id s).mul_const (u.1 1))
        have h2b : HasDerivAt (fun t : ℂ => fun i : Fin 2 => t * u.2 i) u.2 s :=
          h2_hasDerivAt_fin2
            (by simpa using (hasDerivAt_id s).mul_const (u.2 0))
            (by simpa using (hasDerivAt_id s).mul_const (u.2 1))
        exact (hasDerivAt_const s (0 : ℂ)).prodMk (h2a.prodMk h2b)
      have hγ'0 : deriv γ 0 = (0, u) := by
        have hR_at : HasFDerivAt R (fderiv ℂ R 0)
            ((0 : ℂ), (fun i => (0 : ℂ) * u.1 i), (fun i => (0 : ℂ) * u.2 i)) := by
          rw [h0v]; exact hR.1.differentiableAt.hasFDerivAt
        have h1 := hR_at.comp_hasDerivAt 0 (hline_d 0)
        have hd : deriv γ 0 = fderiv ℂ R 0 (0, u) := h1.deriv
        rw [hd, hR_fd_u u]
      have hγ''0_fst : (deriv (deriv γ) 0).1 = 0 := by
        have h1 : (deriv (deriv γ) 0).1 = iteratedDeriv 2 (fun s => (γ s).1) 0 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          have hd1 : deriv (fun s => (γ s).1) =ᶠ[𝓝 (0 : ℂ)] fun s => (deriv γ s).1 :=
            hγ_ana.eventually_analyticAt.mono fun s hs =>
              ((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).hasFDerivAt.comp_hasDerivAt s
                hs.differentiableAt.hasDerivAt).deriv
          rw [hd1.deriv_eq]
          exact ((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).hasFDerivAt.comp_hasDerivAt 0
            hγ_ana.deriv.differentiableAt.hasDerivAt).deriv.symm
        rw [h1]; exact hR.2.2.2.2.2 u
      have hRInv1_ana : AnalyticAt ℂ (fun y : H2ContactPt => (RInv y).1) 0 :=
        ((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).analyticAt _).comp hRInv_ana
      have hcomp0 : (fun s : ℂ => (RInv (γ s)).1) =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ) := by
        have hInv0 : ∀ᶠ x in 𝓝 ((0 : ℂ), (fun i => (0 : ℂ) * u.1 i), (fun i => (0 : ℂ) * u.2 i)),
            RInv (R x) = x := by
          rw [h0v]; exact hInv.mono fun x hx => hx.1
        have hev : ∀ᶠ s in 𝓝 (0 : ℂ), RInv (γ s) = (0, fun i => s * u.1 i, fun i => s * u.2 i) :=
          hline_ana.continuousAt.eventually hInv0
        exact hev.mono fun s hs => by dsimp only; rw [hs]
      have h2zero : iteratedDeriv 2 (fun s : ℂ => (RInv (γ s)).1) 0 = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hcomp0.deriv.deriv_eq]; simp
      have hd1_eq : deriv (fun s : ℂ => (RInv (γ s)).1) =ᶠ[𝓝 (0 : ℂ)]
          fun s : ℂ => fderiv ℂ (fun y => (RInv y).1) (γ s) (deriv γ s) := by
        have hRInv1_g0 : ∀ᶠ y in 𝓝 (γ 0), AnalyticAt ℂ (fun z => (RInv z).1) y := by
          rw [hγ0]; exact hRInv1_ana.eventually_analyticAt
        filter_upwards [hγ_ana.eventually_analyticAt,
          hγ_ana.continuousAt.eventually hRInv1_g0] with s hs hRs
        exact (hRs.differentiableAt.hasFDerivAt.comp_hasDerivAt s hs.differentiableAt.hasDerivAt).deriv
      have h2exp : iteratedDeriv 2 (fun s : ℂ => (RInv (γ s)).1) 0 =
          fderiv ℂ (fun y => fderiv ℂ (fun z => (RInv z).1) y (0, u)) 0 (0, u) +
            fderiv ℂ (fun y => (RInv y).1) 0 (deriv (deriv γ) 0) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_eq.deriv_eq]
        have hfda : DifferentiableAt ℂ (fun s : ℂ => fderiv ℂ (fun y => (RInv y).1) (γ s)) 0 := by
          obtain ⟨p, rad, hp⟩ := hRInv1_ana
          have hfd_ana : AnalyticAt ℂ (fderiv ℂ (fun y : H2ContactPt => (RInv y).1)) (γ 0) := by
            rw [hγ0]; exact hp.fderiv.analyticAt
          exact (hfd_ana.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
            hγ_ana.differentiableAt.hasDerivAt).differentiableAt
        have hclm := hfda.hasDerivAt.clm_apply hγ_ana.deriv.differentiableAt.hasDerivAt
        have hd_clm : deriv (fun s : ℂ => fderiv ℂ (fun y => (RInv y).1) (γ s) (deriv γ s)) 0 =
            deriv (fun s : ℂ => fderiv ℂ (fun y => (RInv y).1) (γ s)) 0 (deriv γ 0) +
              fderiv ℂ (fun y => (RInv y).1) (γ 0) (deriv (deriv γ) 0) := hclm.deriv
        rw [hd_clm, hγ0, hγ'0]
        congr 1
        have h1 : HasDerivAt (fun s : ℂ => fderiv ℂ (fun y => (RInv y).1) (γ s) (0, u))
            (deriv (fun s : ℂ => fderiv ℂ (fun y => (RInv y).1) (γ s)) 0 (0, u)) 0 :=
          hfda.hasDerivAt.clm_apply (hasDerivAt_const 0 (0, u)) |>.congr_deriv (by simp)
        have h2 : HasDerivAt (fun s : ℂ => fderiv ℂ (fun y => (RInv y).1) (γ s) (0, u))
            (fderiv ℂ (fun y => fderiv ℂ (fun z => (RInv z).1) y (0, u)) 0 (0, u)) 0 := by
          have hdir_at : HasFDerivAt
              (fun y => fderiv ℂ (fun z => (RInv z).1) y (0, u))
              (fderiv ℂ (fun y => fderiv ℂ (fun z => (RInv z).1) y (0, u)) 0) (γ 0) := by
            rw [hγ0]
            exact (DirectionalDerivatives.analyticAt_directional hRInv1_ana (0, u)).differentiableAt.hasFDerivAt
          have := hdir_at.comp_hasDerivAt 0 hγ_ana.differentiableAt.hasDerivAt
          simpa only [Function.comp_def, hγ'0] using this
        exact h1.unique h2
      rw [hRInv_fd1, hγ''0_fst, add_zero] at h2exp
      rw [h2exp] at h2zero
      -- Relate iteratedDeriv 2 (fun s => (RInv (0, s • u)).1) 0 to fderiv (fderiv (RInv ·).1 · (0,u)) 0 (0,u)
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd_lin : deriv (fun s : ℂ => (RInv (0, fun i => s * u.1 i, fun i => s * u.2 i)).1) =ᶠ[𝓝 (0 : ℂ)]
          fun s : ℂ => fderiv ℂ (fun y => (RInv y).1) (0, fun i => s * u.1 i, fun i => s * u.2 i) (0, u) := by
        have hRInv1_0 : ∀ᶠ y in 𝓝 ((0 : ℂ), (fun i => (0 : ℂ) * u.1 i), (fun i => (0 : ℂ) * u.2 i)),
            AnalyticAt ℂ (fun z => (RInv z).1) y := by
          rw [h0v]; exact hRInv1_ana.eventually_analyticAt
        filter_upwards [hline_ana.continuousAt.eventually hRInv1_0] with s hs
        exact (hs.differentiableAt.hasFDerivAt.comp_hasDerivAt s (hline_d s)).deriv
      rw [hd_lin.deriv_eq]
      have hdir0 : HasFDerivAt
          (fun y => fderiv ℂ (fun z => (RInv z).1) y (0, u))
          (fderiv ℂ (fun y => fderiv ℂ (fun z => (RInv z).1) y (0, u)) 0)
          ((0 : ℂ), (fun i => (0 : ℂ) * u.1 i), (fun i => (0 : ℂ) * u.2 i)) := by
        rw [h0v]
        exact (DirectionalDerivatives.analyticAt_directional hRInv1_ana (0, u)).differentiableAt.hasFDerivAt
      have hcomp2 := hdir0.comp_hasDerivAt 0 (hline_d 0)
      have hd2 : deriv (fun s : ℂ =>
          fderiv ℂ (fun y => (RInv y).1) (0, fun i => s * u.1 i, fun i => s * u.2 i) (0, u)) 0 =
          fderiv ℂ (fun y => fderiv ℂ (fun z => (RInv z).1) y (0, u)) 0 (0, u) := hcomp2.deriv
      rw [hd2]
      exact h2zero
  -- Choose a single spatial ball radius ρ0 on which R, RInv are analytic, mutually inverse,
  -- contact pullback holds, and ‖mu y‖ ≥ 1/2
  have hmu_half : ∀ᶠ y in 𝓝 (0 : H2ContactPt), (1 / 2 : ℝ) ≤ ‖mu y‖ := by
    have hmem1 : Metric.ball (1 : ℂ) (1 / 2) ∈ 𝓝 (mu 0) := by
      rw [hmu0]; exact Metric.isOpen_ball.mem_nhds (by norm_num)
    have hball : ∀ᶠ y in 𝓝 (0 : H2ContactPt), dist (mu y) 1 < (1 / 2 : ℝ) :=
      hmu.continuousAt.tendsto.eventually hmem1
    filter_upwards [hball] with y hy
    rw [dist_eq_norm] at hy
    have htri : (1 : ℝ) - ‖mu y‖ ≤ ‖1 - mu y‖ := by
      have := norm_sub_norm_le (1 : ℂ) (mu y)
      simpa only [norm_one] using this
    rw [norm_sub_rev] at htri
    linarith
  have hev_all : ∀ᶠ y in 𝓝 (0 : H2ContactPt),
      AnalyticAt ℂ R y ∧ AnalyticAt ℂ RInv y ∧
      (RInv (R y) = y ∧ R (RInv y) = y) ∧
      (1 / 2 : ℝ) ≤ ‖mu y‖ ∧
      (∀ v : H2ContactPt, h2Alpha (R y) (fderiv ℂ R y v) = mu y * h2Alpha y v) :=
    hR.1.eventually_analyticAt.and (hRInv_ana.eventually_analyticAt.and
      (hInv.and (hmu_half.and hcont)))
  obtain ⟨ρ0, hρ0, hball_all⟩ := Metric.eventually_nhds_iff.mp hev_all
  have hR_on : AnalyticOnNhd ℂ R (Metric.ball (0 : H2ContactPt) ρ0) :=
    fun y hy => (hball_all (by simpa [Metric.mem_ball] using hy)).1
  have hRInv_on : AnalyticOnNhd ℂ RInv (Metric.ball (0 : H2ContactPt) ρ0) :=
    fun y hy => (hball_all (by simpa [Metric.mem_ball] using hy)).2.1
  have hSpos : 0 < Srad := by linarith
  obtain ⟨hr, hmaps, hRpath_ana, G, hG_ana, hG_eq⟩ :=
    h2_weightedPath_of_leadingId hR hSpos hρ0 hR_on
  obtain ⟨_, _, hRInvPath_ana, _, _, _⟩ :=
    h2_weightedPath_of_leadingId hRInv_id hSpos hρ0 hRInv_on
  set r : ℝ := ρ0 / (2 * max (Srad ^ 2) Srad)
  refine ⟨hRInv_id, r, hr, ?_, hRpath_ana, hRInvPath_ana, ⟨G, hG_ana, hG_eq⟩,
    ⟨r, hr, le_refl _, ?_⟩, ?_⟩
  · intro x
    refine ⟨by simp [h2WeightedPath], ?_⟩
    have h1 : ∀ y : H2ContactPt, h2WeightDil (1 : ℂ) y = y := fun y => by
      apply Prod.ext
      · simp [h2WeightDil]
      · apply Prod.ext <;> (funext i; simp [h2WeightDil])
    simp [h2WeightedPath, h1]
  · intro s hs x hx
    by_cases hs0 : s = 0
    · simp [hs0, h2WeightedPath]
    · have hdil_mem0 : h2WeightDil s x ∈ Metric.ball (0 : H2ContactPt) ρ0 :=
        hmaps (s, x) ⟨hs, hx⟩
      have hdil_inv : ∀ y : H2ContactPt, h2WeightDil s (h2WeightDil s⁻¹ y) = y ∧
          h2WeightDil s⁻¹ (h2WeightDil s y) = y := fun y => by
        refine ⟨?_, ?_⟩
        · apply Prod.ext
          · simp [h2WeightDil, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs0)]
          · apply Prod.ext <;> (funext i; simp [h2WeightDil, ← mul_assoc, mul_inv_cancel₀ hs0])
        · apply Prod.ext
          · simp [h2WeightDil, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hs0)]
          · apply Prod.ext <;> (funext i; simp [h2WeightDil, ← mul_assoc, inv_mul_cancel₀ hs0])
      have hinv_pt := (hball_all (by simpa [Metric.mem_ball] using hdil_mem0)).2.2.1
      simp only [h2WeightedPath, hs0, ↓reduceIte, (hdil_inv _).1, hinv_pt.1, hinv_pt.2,
        (hdil_inv _).2, and_self]
  · intro s hs x hx
    have hmem : h2WeightDil s x ∈ Metric.ball (0 : H2ContactPt) ρ0 := hmaps (s, x) ⟨hs, hx⟩
    have hall := hball_all (by simpa [Metric.mem_ball] using hmem)
    refine ⟨hall.2.2.2.1, fun v => ?_⟩
    by_cases hs0 : s = 0
    · have hdil0 : h2WeightDil 0 x = 0 := by
        apply Prod.ext
        · simp [h2WeightDil]
        · apply Prod.ext <;> (funext i; simp [h2WeightDil])
      have hfun : (fun y : H2ContactPt => h2WeightedPath R 0 y) = id := by
        funext y; simp [h2WeightedPath]
      rw [hs0, hfun, fderiv_id, ContinuousLinearMap.id_apply, hdil0, hmu0, one_mul]
      simp [h2WeightedPath]
    · obtain ⟨Ds, hDs⟩ := h2_weightDil_lin s
      obtain ⟨Dsi, hDsi⟩ := h2_weightDil_lin s⁻¹
      have hfun : (fun y : H2ContactPt => h2WeightedPath R s y) = fun y => Dsi (R (Ds y)) := by
        funext y; simp [h2WeightedPath, hs0, hDs, hDsi]
      have hfd : fderiv ℂ (fun y : H2ContactPt => h2WeightedPath R s y) x =
          Dsi.comp ((fderiv ℂ R (Ds x)).comp Ds) := by
        rw [hfun]
        exact (Dsi.hasFDerivAt.comp x
          ((hR_on _ (by simpa [hDs] using hmem)).differentiableAt.hasFDerivAt.comp x
            Ds.hasFDerivAt)).fderiv
      rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      have halpha_dil : ∀ (c : ℂ) (y w : H2ContactPt),
          h2Alpha (h2WeightDil c y) (h2WeightDil c w) = c ^ 2 * h2Alpha y w := fun c y w => by
        simp only [h2Alpha, h2WeightDil]; ring
      simp only [h2WeightedPath, hs0, ↓reduceIte, hDs, hDsi]
      rw [halpha_dil s⁻¹ (R (h2WeightDil s x)) (fderiv ℂ R (h2WeightDil s x) (h2WeightDil s v)),
        hall.2.2.2.2 (h2WeightDil s v), halpha_dil s x v, inv_pow]
      have hsq : (s ^ 2)⁻¹ * s ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hs0)
      linear_combination mu (h2WeightDil s x) * h2Alpha x v * hsq


/-! ### Main Theorem -/

/-- Complete proof of `T_h_2_contact_factor_v1` (Lemma H.2 Parts 1 and 2a-2e). -/
theorem S_h_2_contact_factor_v1_v1 : T_h_2_contact_factor_v1 :=
  ⟨h2_part1, h2_part2a, h2_part2b, ⟨h2_part2c.1, h2_part2c.2.1, h2_part2c.2.2, h2_part2c_compact⟩,
    h2_part2d, fun _R _Srad _ρ hR hS hρ hRana => h2_weightedPath_of_leadingId hR hS hρ hRana⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
