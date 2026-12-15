module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_3_moving_modules_and_framing_v1
import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Appendix H.4 Block B2a (`S_h_4b2a_linear_and_sheaf_mod_v1_v1`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Shared Microdifferential & Module Calculus Helpers -/

private lemma h4b2_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  have hle : m - (r : ℤ) ≤ m := by omega
  have hnat : (m - (m - (r : ℤ))).toNat = r := by omega
  simp only [f1ToDrop, f1OfDrop, hle, hnat, ↓reduceIte]

private lemma h4b2_f1DY_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (i : Fin 3)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1DY i u) (f1DY i v) U :=
  fun q hq => by
    have hev : u =ᶠ[𝓝 q] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOpen.mem_nhds hq, huv⟩
    simp only [f1DY, hev.fderiv_eq]

private lemma h4b2_f1DP_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (i : Fin 3)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1DP i u) (f1DP i v) U :=
  fun q hq => by
    have hev : u =ᶠ[𝓝 q] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOpen.mem_nhds hq, huv⟩
    simp only [f1DP, hev.fderiv_eq]

private lemma h4b2_f1DY_ana {U : Set F1PhasePt} (i : Fin 3) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) : AnalyticOnNhd ℂ (f1DY i u) U := fun q hq => by
  obtain ⟨p, r, hp⟩ := hu q hq
  exact ((ContinuousLinearMap.apply ℂ ℂ
    (Pi.single i (1 : ℂ), (0 : F1Coord))).comp_hasFPowerSeriesOnBall hp.fderiv).analyticAt

private lemma h4b2_f1DP_ana {U : Set F1PhasePt} (i : Fin 3) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) : AnalyticOnNhd ℂ (f1DP i u) U := fun q hq => by
  obtain ⟨p, r, hp⟩ := hu q hq
  exact ((ContinuousLinearMap.apply ℂ ℂ
    ((0 : F1Coord), Pi.single i (1 : ℂ))).comp_hasFPowerSeriesOnBall hp.fderiv).analyticAt

private lemma h4b2_f1DY_add {U : Set F1PhasePt} (i : Fin 3) {u v : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) (hv : AnalyticOnNhd ℂ v U) :
    Set.EqOn (f1DY i (fun w => u w + v w)) (fun w => f1DY i u w + f1DY i v w) U := fun q hq => by
  simp only [f1DY]
  rw [fderiv_fun_add (hu q hq).differentiableAt (hv q hq).differentiableAt]
  rfl

private lemma h4b2_f1DP_add {U : Set F1PhasePt} (i : Fin 3) {u v : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) (hv : AnalyticOnNhd ℂ v U) :
    Set.EqOn (f1DP i (fun w => u w + v w)) (fun w => f1DP i u w + f1DP i v w) U := fun q hq => by
  simp only [f1DP]
  rw [fderiv_fun_add (hu q hq).differentiableAt (hv q hq).differentiableAt]
  rfl

private lemma h4b2_f1DY_smul {U : Set F1PhasePt} (i : Fin 3) (c : ℂ) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1DY i (fun w => c * u w)) (fun w => c * f1DY i u w) U := fun q hq => by
  simp only [f1DY]
  rw [((hu q hq).differentiableAt.hasFDerivAt.const_mul c).fderiv]
  rfl

private lemma h4b2_f1DP_smul {U : Set F1PhasePt} (i : Fin 3) (c : ℂ) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1DP i (fun w => c * u w)) (fun w => c * f1DP i u w) U := fun q hq => by
  simp only [f1DP]
  rw [((hu q hq).differentiableAt.hasFDerivAt.const_mul c).fderiv]
  rfl

private lemma h4b2_f1DY_comm {U : Set F1PhasePt} (i j : Fin 3) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) {q : F1PhasePt} (hq : q ∈ U) :
    f1DY i (f1DY j u) q = f1DY j (f1DY i u) q :=
  DirectionalDerivatives.directional_commute (hu q hq) (Pi.single i 1, 0) (Pi.single j 1, 0)

private lemma h4b2_f1DP_comm {U : Set F1PhasePt} (i j : Fin 3) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) {q : F1PhasePt} (hq : q ∈ U) :
    f1DP i (f1DP j u) q = f1DP j (f1DP i u) q :=
  DirectionalDerivatives.directional_commute (hu q hq) (0, Pi.single i 1) (0, Pi.single j 1)

private lemma h4b2_f1DP_f1DY_comm {U : Set F1PhasePt} (i j : Fin 3) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) {q : F1PhasePt} (hq : q ∈ U) :
    f1DP i (f1DY j u) q = f1DY j (f1DP i u) q :=
  DirectionalDerivatives.directional_commute (hu q hq) (0, Pi.single i 1) (Pi.single j 1, 0)

private lemma h4b2_iter_congr {X : Type*} {U : Set X} {D : (X → ℂ) → (X → ℂ)}
    (hD : ∀ u v, Set.EqOn u v U → Set.EqOn (D u) (D v) U) :
    ∀ (n : ℕ) (u v : X → ℂ), Set.EqOn u v U → Set.EqOn (D^[n] u) (D^[n] v) U
  | 0, _, _, huv => huv
  | n + 1, u, v, huv => h4b2_iter_congr hD n (D u) (D v) (hD u v huv)

private lemma h4b2_iter_ana {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {U : Set X} {D : (X → ℂ) → (X → ℂ)}
    (hD : ∀ u, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ (D u) U) :
    ∀ (n : ℕ) (u : X → ℂ), AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ (D^[n] u) U
  | 0, _, hu => hu
  | n + 1, u, hu => h4b2_iter_ana hD n (D u) (hD u hu)

private lemma h4b2_iter_comm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {U : Set X} {D1 D2 : (X → ℂ) → (X → ℂ)}
    (h1c : ∀ u v, Set.EqOn u v U → Set.EqOn (D1 u) (D1 v) U)
    (h1a : ∀ u, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ (D1 u) U)
    (h2c : ∀ u v, Set.EqOn u v U → Set.EqOn (D2 u) (D2 v) U)
    (h2a : ∀ u, AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ (D2 u) U)
    (hcomm : ∀ u, AnalyticOnNhd ℂ u U → Set.EqOn (D1 (D2 u)) (D2 (D1 u)) U) :
    ∀ (n : ℕ) (u : X → ℂ), AnalyticOnNhd ℂ u U →
      Set.EqOn (D1^[n] (D2 u)) (D2 (D1^[n] u)) U
  | 0, _, _ => fun _ _ => rfl
  | n + 1, u, hu => fun q hq => by
      simp only [Function.iterate_succ_apply]
      have hstep := h4b2_iter_congr h1c n _ _ (hcomm u hu) hq
      rw [hstep]
      exact h4b2_iter_comm h1c h1a h2c h2a hcomm n (D1 u) (h1a u hu) hq

private lemma h4b2_f1IterY_ana {U : Set F1PhasePt} (α : Fin 3 → ℕ) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) : AnalyticOnNhd ℂ (f1IterY α u) U :=
  h4b2_iter_ana (fun _ h => h4b2_f1DY_ana 2 h) (α 2) _
    (h4b2_iter_ana (fun _ h => h4b2_f1DY_ana 1 h) (α 1) _
      (h4b2_iter_ana (fun _ h => h4b2_f1DY_ana 0 h) (α 0) u hu))

private lemma h4b2_f1IterP_ana {U : Set F1PhasePt} (α : Fin 3 → ℕ) {u : F1PhasePt → ℂ}
    (hu : AnalyticOnNhd ℂ u U) : AnalyticOnNhd ℂ (f1IterP α u) U :=
  h4b2_iter_ana (fun _ h => h4b2_f1DP_ana 2 h) (α 2) _
    (h4b2_iter_ana (fun _ h => h4b2_f1DP_ana 1 h) (α 1) _
      (h4b2_iter_ana (fun _ h => h4b2_f1DP_ana 0 h) (α 0) u hu))

private lemma h4b2_f1IterY_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1IterY α u) (f1IterY α v) U :=
  h4b2_iter_congr (fun _ _ h => h4b2_f1DY_congr hOpen 2 h) (α 2) _ _
    (h4b2_iter_congr (fun _ _ h => h4b2_f1DY_congr hOpen 1 h) (α 1) _ _
      (h4b2_iter_congr (fun _ _ h => h4b2_f1DY_congr hOpen 0 h) (α 0) u v huv))

private lemma h4b2_f1IterP_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (α : Fin 3 → ℕ)
    {u v : F1PhasePt → ℂ} (huv : Set.EqOn u v U) : Set.EqOn (f1IterP α u) (f1IterP α v) U :=
  h4b2_iter_congr (fun _ _ h => h4b2_f1DP_congr hOpen 2 h) (α 2) _ _
    (h4b2_iter_congr (fun _ _ h => h4b2_f1DP_congr hOpen 1 h) (α 1) _ _
      (h4b2_iter_congr (fun _ _ h => h4b2_f1DP_congr hOpen 0 h) (α 0) u v huv))

private lemma h4b2_f1IterY_succ_single {U : Set F1PhasePt} (hOpen : IsOpen U)
    (α : Fin 3 → ℕ) (i : Fin 3) {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1IterY α (f1DY i u)) (f1IterY (α + Pi.single i 1) u) U := by
  fin_cases i
  · intro q _
    have h0 : ((α + Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ)) 0 = α 0 + 1 := by simp
    have h1 : ((α + Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ)) 1 = α 1 := by simp
    have h2 : ((α + Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ)) 2 = α 2 := by simp
    change f1IterY α (f1DY 0 u) q = f1IterY (α + Pi.single (0 : Fin 3) 1) u q
    simp only [f1IterY, h0, h1, h2, Function.iterate_succ_apply]
  · intro q hq
    have h0 : ((α + Pi.single (1 : Fin 3) 1 : Fin 3 → ℕ)) 0 = α 0 := by simp
    have h1 : ((α + Pi.single (1 : Fin 3) 1 : Fin 3 → ℕ)) 1 = α 1 + 1 := by simp
    have h2 : ((α + Pi.single (1 : Fin 3) 1 : Fin 3 → ℕ)) 2 = α 2 := by simp
    change f1IterY α (f1DY 1 u) q = f1IterY (α + Pi.single (1 : Fin 3) 1) u q
    simp only [f1IterY, h0, h1, h2]
    have hc0 := h4b2_iter_comm (fun _ _ h => h4b2_f1DY_congr hOpen 0 h) (fun _ h => h4b2_f1DY_ana 0 h)
      (fun _ _ h => h4b2_f1DY_congr hOpen 1 h) (fun _ h => h4b2_f1DY_ana 1 h)
      (fun f hf w hw => h4b2_f1DY_comm 0 1 hf hw) (α 0) u hu
    have hc1 := h4b2_iter_congr (fun _ _ h => h4b2_f1DY_congr hOpen 1 h) (α 1) _ _ hc0
    have hc2 := h4b2_iter_congr (fun _ _ h => h4b2_f1DY_congr hOpen 2 h) (α 2) _ _ hc1 hq
    simpa only [Function.iterate_succ_apply] using hc2
  · intro q hq
    have h0 : ((α + Pi.single (2 : Fin 3) 1 : Fin 3 → ℕ)) 0 = α 0 := by simp
    have h1 : ((α + Pi.single (2 : Fin 3) 1 : Fin 3 → ℕ)) 1 = α 1 := by simp
    have h2 : ((α + Pi.single (2 : Fin 3) 1 : Fin 3 → ℕ)) 2 = α 2 + 1 := by simp
    change f1IterY α (f1DY 2 u) q = f1IterY (α + Pi.single (2 : Fin 3) 1) u q
    simp only [f1IterY, h0, h1, h2]
    have hc0 := h4b2_iter_comm (fun _ _ h => h4b2_f1DY_congr hOpen 0 h) (fun _ h => h4b2_f1DY_ana 0 h)
      (fun _ _ h => h4b2_f1DY_congr hOpen 2 h) (fun _ h => h4b2_f1DY_ana 2 h)
      (fun f hf w hw => h4b2_f1DY_comm 0 2 hf hw) (α 0) u hu
    have hu0 := h4b2_iter_ana (fun _ h => h4b2_f1DY_ana 0 h) (α 0) u hu
    have hc1 := h4b2_iter_comm (fun _ _ h => h4b2_f1DY_congr hOpen 1 h) (fun _ h => h4b2_f1DY_ana 1 h)
      (fun _ _ h => h4b2_f1DY_congr hOpen 2 h) (fun _ h => h4b2_f1DY_ana 2 h)
      (fun f hf w hw => h4b2_f1DY_comm 1 2 hf hw) (α 1) _ hu0
    have hcomb : Set.EqOn ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] (f1DY 2 u)))
        (f1DY 2 ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] u))) U := fun w hw =>
      (h4b2_iter_congr (fun _ _ h => h4b2_f1DY_congr hOpen 1 h) (α 1) _ _ hc0 hw).trans (hc1 hw)
    have hc2 := h4b2_iter_congr (fun _ _ h => h4b2_f1DY_congr hOpen 2 h) (α 2) _ _ hcomb hq
    simpa only [Function.iterate_succ_apply] using hc2

private lemma h4b2_f1IterP_succ_single {U : Set F1PhasePt} (hOpen : IsOpen U)
    (α : Fin 3 → ℕ) (i : Fin 3) {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1IterP α (f1DP i u)) (f1IterP (α + Pi.single i 1) u) U := by
  fin_cases i
  · intro q _
    have h0 : ((α + Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ)) 0 = α 0 + 1 := by simp
    have h1 : ((α + Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ)) 1 = α 1 := by simp
    have h2 : ((α + Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ)) 2 = α 2 := by simp
    change f1IterP α (f1DP 0 u) q = f1IterP (α + Pi.single (0 : Fin 3) 1) u q
    simp only [f1IterP, h0, h1, h2, Function.iterate_succ_apply]
  · intro q hq
    have h0 : ((α + Pi.single (1 : Fin 3) 1 : Fin 3 → ℕ)) 0 = α 0 := by simp
    have h1 : ((α + Pi.single (1 : Fin 3) 1 : Fin 3 → ℕ)) 1 = α 1 + 1 := by simp
    have h2 : ((α + Pi.single (1 : Fin 3) 1 : Fin 3 → ℕ)) 2 = α 2 := by simp
    change f1IterP α (f1DP 1 u) q = f1IterP (α + Pi.single (1 : Fin 3) 1) u q
    simp only [f1IterP, h0, h1, h2]
    have hc0 := h4b2_iter_comm (fun _ _ h => h4b2_f1DP_congr hOpen 0 h) (fun _ h => h4b2_f1DP_ana 0 h)
      (fun _ _ h => h4b2_f1DP_congr hOpen 1 h) (fun _ h => h4b2_f1DP_ana 1 h)
      (fun f hf w hw => h4b2_f1DP_comm 0 1 hf hw) (α 0) u hu
    have hc1 := h4b2_iter_congr (fun _ _ h => h4b2_f1DP_congr hOpen 1 h) (α 1) _ _ hc0
    have hc2 := h4b2_iter_congr (fun _ _ h => h4b2_f1DP_congr hOpen 2 h) (α 2) _ _ hc1 hq
    simpa only [Function.iterate_succ_apply] using hc2
  · intro q hq
    have h0 : ((α + Pi.single (2 : Fin 3) 1 : Fin 3 → ℕ)) 0 = α 0 := by simp
    have h1 : ((α + Pi.single (2 : Fin 3) 1 : Fin 3 → ℕ)) 1 = α 1 := by simp
    have h2 : ((α + Pi.single (2 : Fin 3) 1 : Fin 3 → ℕ)) 2 = α 2 + 1 := by simp
    change f1IterP α (f1DP 2 u) q = f1IterP (α + Pi.single (2 : Fin 3) 1) u q
    simp only [f1IterP, h0, h1, h2]
    have hc0 := h4b2_iter_comm (fun _ _ h => h4b2_f1DP_congr hOpen 0 h) (fun _ h => h4b2_f1DP_ana 0 h)
      (fun _ _ h => h4b2_f1DP_congr hOpen 2 h) (fun _ h => h4b2_f1DP_ana 2 h)
      (fun f hf w hw => h4b2_f1DP_comm 0 2 hf hw) (α 0) u hu
    have hu0 := h4b2_iter_ana (fun _ h => h4b2_f1DP_ana 0 h) (α 0) u hu
    have hc1 := h4b2_iter_comm (fun _ _ h => h4b2_f1DP_congr hOpen 1 h) (fun _ h => h4b2_f1DP_ana 1 h)
      (fun _ _ h => h4b2_f1DP_congr hOpen 2 h) (fun _ h => h4b2_f1DP_ana 2 h)
      (fun f hf w hw => h4b2_f1DP_comm 1 2 hf hw) (α 1) _ hu0
    have hcomb : Set.EqOn ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] (f1DP 2 u)))
        (f1DP 2 ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] u))) U := fun w hw =>
      (h4b2_iter_congr (fun _ _ h => h4b2_f1DP_congr hOpen 1 h) (α 1) _ _ hc0 hw).trans (hc1 hw)
    have hc2 := h4b2_iter_congr (fun _ _ h => h4b2_f1DP_congr hOpen 2 h) (α 2) _ _ hcomb hq
    simpa only [Function.iterate_succ_apply] using hc2

private lemma h4b2_f1IterY_f1DP_comm {U : Set F1PhasePt} (hOpen : IsOpen U)
    (α : Fin 3 → ℕ) (i : Fin 3) {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) :
    Set.EqOn (f1IterY α (f1DP i u)) (f1DP i (f1IterY α u)) U := by
  have hc0 := h4b2_iter_comm (fun _ _ h => h4b2_f1DY_congr hOpen 0 h) (fun _ h => h4b2_f1DY_ana 0 h)
    (fun _ _ h => h4b2_f1DP_congr hOpen i h) (fun _ h => h4b2_f1DP_ana i h)
    (fun f hf w hw => (h4b2_f1DP_f1DY_comm i 0 hf hw).symm) (α 0) u hu
  have hu0 := h4b2_iter_ana (fun _ h => h4b2_f1DY_ana 0 h) (α 0) u hu
  have hc1 := h4b2_iter_comm (fun _ _ h => h4b2_f1DY_congr hOpen 1 h) (fun _ h => h4b2_f1DY_ana 1 h)
    (fun _ _ h => h4b2_f1DP_congr hOpen i h) (fun _ h => h4b2_f1DP_ana i h)
    (fun f hf w hw => (h4b2_f1DP_f1DY_comm i 1 hf hw).symm) (α 1) _ hu0
  have hu1 := h4b2_iter_ana (fun _ h => h4b2_f1DY_ana 1 h) (α 1) _ hu0
  have hc2 := h4b2_iter_comm (fun _ _ h => h4b2_f1DY_congr hOpen 2 h) (fun _ h => h4b2_f1DY_ana 2 h)
    (fun _ _ h => h4b2_f1DP_congr hOpen i h) (fun _ h => h4b2_f1DP_ana i h)
    (fun f hf w hw => (h4b2_f1DP_f1DY_comm i 2 hf hw).symm) (α 2) _ hu1
  intro q hq
  simp only [f1IterY]
  have h1 := h4b2_iter_congr (fun _ _ h => h4b2_f1DY_congr hOpen 1 h) (α 1) _ _ hc0
  have h2 := h4b2_iter_congr (fun _ _ h => h4b2_f1DY_congr hOpen 2 h) (α 2) _ _
    (fun w hw => (h1 hw).trans (hc1 hw)) hq
  exact h2.trans (hc2 hq)

private lemma h4b2_f1MultiSum_step (k : ℕ) (F : (Fin 3 → ℕ) → ℂ) :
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
  have hsplit : ((k + 1 : ℕ) : ℂ) * f1MultiSum (k + 1) (fun β => ((f1MultiFact β : ℂ))⁻¹ * F β) =
      (∑ b0 ∈ Finset.range (k + 2), ∑ b1 ∈ Finset.range (k + 2 - b0),
        (b0 : ℂ) * (((f1MultiFact ![b0, b1, k + 1 - b0 - b1] : ℂ))⁻¹ * F ![b0, b1, k + 1 - b0 - b1])) +
      (∑ b0 ∈ Finset.range (k + 2), ∑ b1 ∈ Finset.range (k + 2 - b0),
        (b1 : ℂ) * (((f1MultiFact ![b0, b1, k + 1 - b0 - b1] : ℂ))⁻¹ * F ![b0, b1, k + 1 - b0 - b1])) +
      (∑ b0 ∈ Finset.range (k + 2), ∑ b1 ∈ Finset.range (k + 2 - b0),
        ((k + 1 - b0 - b1 : ℕ) : ℂ) *
          (((f1MultiFact ![b0, b1, k + 1 - b0 - b1] : ℂ))⁻¹ * F ![b0, b1, k + 1 - b0 - b1])) := by
    simp only [f1MultiSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b0 hb0 => Finset.sum_congr rfl fun b1 hb1 => ?_
    have hle : b0 + b1 ≤ k + 1 := by simp only [Finset.mem_range] at hb0 hb1; omega
    have hsum_nat : b0 + b1 + (k + 1 - b0 - b1) = k + 1 := by omega
    have hsum_c : ((k + 1 : ℕ) : ℂ) = (b0 : ℂ) + (b1 : ℂ) + ((k + 1 - b0 - b1 : ℕ) : ℂ) := by
      exact_mod_cast hsum_nat.symm
    rw [hsum_c]; ring
  rw [hsplit]
  congr 1
  · congr 1
    · rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, f1MultiSum]
      refine Finset.sum_congr rfl fun a0 _ => ?_
      have hr : k + 2 - (a0 + 1) = k + 1 - a0 := by omega
      rw [hr]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      have hsub : k + 1 - (a0 + 1) - a1 = k - a0 - a1 := by omega
      rw [hsub, hvec0]
      simp only [f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Nat.cast_mul, mul_inv]
      have hre : ((a0 + 1 : ℕ) : ℂ) *
          ((((a0 + 1).factorial : ℂ))⁻¹ * ((a1.factorial : ℂ))⁻¹ *
            (((k - a0 - a1).factorial : ℂ))⁻¹ * F ![a0 + 1, a1, k - a0 - a1]) =
          (((a0 + 1 : ℕ) : ℂ) * (((a0 + 1).factorial : ℂ))⁻¹) * ((a1.factorial : ℂ))⁻¹ *
            (((k - a0 - a1).factorial : ℂ))⁻¹ * F ![a0 + 1, a1, k - a0 - a1] := by ring
      rw [hre, hfact_inv a0]
    · rw [Finset.sum_range_succ]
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
      simp only [f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Nat.cast_mul, mul_inv]
      have hre : ((a1 + 1 : ℕ) : ℂ) *
          (((a0.factorial : ℂ))⁻¹ * (((a1 + 1).factorial : ℂ))⁻¹ *
            (((k - a0 - a1).factorial : ℂ))⁻¹ * F ![a0, a1 + 1, k - a0 - a1]) =
          ((a0.factorial : ℂ))⁻¹ * (((a1 + 1 : ℕ) : ℂ) * (((a1 + 1).factorial : ℂ))⁻¹) *
            (((k - a0 - a1).factorial : ℂ))⁻¹ * F ![a0, a1 + 1, k - a0 - a1] := by ring
      rw [hre, hfact_inv a1]
  · rw [Finset.sum_range_succ]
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
          F ![a0, k + 1 - a0, k + 1 - a0 - (k + 1 - a0)]) = 0 := by simp
    rw [hlast1, add_zero]
    refine Finset.sum_congr rfl fun a1 ha1 => ?_
    have ha1le : a1 ≤ k - a0 := by have := Finset.mem_range.mp ha1; omega
    have hsub : k + 1 - a0 - a1 = (k - a0 - a1) + 1 := by omega
    rw [hsub, hvec2]
    simp only [f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nat.cast_mul, mul_inv]
    have hre : (((k - a0 - a1) + 1 : ℕ) : ℂ) *
        (((a0.factorial : ℂ))⁻¹ * ((a1.factorial : ℂ))⁻¹ *
          ((((k - a0 - a1) + 1).factorial : ℂ))⁻¹ * F ![a0, a1, k - a0 - a1 + 1]) =
        ((a0.factorial : ℂ))⁻¹ * ((a1.factorial : ℂ))⁻¹ *
          ((((k - a0 - a1) + 1 : ℕ) : ℂ) * ((((k - a0 - a1) + 1).factorial : ℂ))⁻¹) *
          F ![a0, a1, k - a0 - a1 + 1] := by ring
    rw [hre, hfact_inv (k - a0 - a1)]

private def h4b2BidiffPow : ℕ → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) → F1PhasePt → ℂ
  | 0, f, g => fun q => f q * g q
  | k + 1, f, g => fun q => ∑ i : Fin 3, h4b2BidiffPow k (f1DP i f) (f1DY i g) q

private def h4b2LapPow : ℕ → (F1PhasePt → ℂ) → F1PhasePt → ℂ
  | 0, u => u
  | k + 1, u => fun q => ∑ i : Fin 3, h4b2LapPow k (f1DP i (f1DY i u)) q

private lemma h4b2BidiffPow_congr {U : Set F1PhasePt} (hOpen : IsOpen U) :
    ∀ (k : ℕ) {f1 f2 g1 g2 : F1PhasePt → ℂ},
      Set.EqOn f1 f2 U → Set.EqOn g1 g2 U →
      Set.EqOn (h4b2BidiffPow k f1 g1) (h4b2BidiffPow k f2 g2) U
  | 0, _, _, _, _, hf, hg => fun q hq => by simp only [h4b2BidiffPow, hf hq, hg hq]
  | k + 1, f1, f2, g1, g2, hf, hg => fun q hq => by
      simp only [h4b2BidiffPow]
      exact Finset.sum_congr rfl fun i _ =>
        h4b2BidiffPow_congr hOpen k (h4b2_f1DP_congr hOpen i hf) (h4b2_f1DY_congr hOpen i hg) hq

private lemma h4b2BidiffPow_add_left {U : Set F1PhasePt} (hOpen : IsOpen U) :
    ∀ (k : ℕ) {f1 f2 g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ f1 U → AnalyticOnNhd ℂ f2 U → AnalyticOnNhd ℂ g U →
      Set.EqOn (h4b2BidiffPow k (fun w => f1 w + f2 w) g)
        (fun w => h4b2BidiffPow k f1 g w + h4b2BidiffPow k f2 g w) U
  | 0, _, _, _, _, _, _ => fun q _ => by simp only [h4b2BidiffPow]; ring
  | k + 1, f1, f2, g, hf1, hf2, hg => fun q hq => by
      simp only [h4b2BidiffPow, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h4b2BidiffPow_congr hOpen k (h4b2_f1DP_add i hf1 hf2) (fun _ _ => rfl) hq]
      exact h4b2BidiffPow_add_left hOpen k (h4b2_f1DP_ana i hf1) (h4b2_f1DP_ana i hf2)
        (h4b2_f1DY_ana i hg) hq

private lemma h4b2BidiffPow_add_right {U : Set F1PhasePt} (hOpen : IsOpen U) :
    ∀ (k : ℕ) {f g1 g2 : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ f U → AnalyticOnNhd ℂ g1 U → AnalyticOnNhd ℂ g2 U →
      Set.EqOn (h4b2BidiffPow k f (fun w => g1 w + g2 w))
        (fun w => h4b2BidiffPow k f g1 w + h4b2BidiffPow k f g2 w) U
  | 0, _, _, _, _, _, _ => fun q _ => by simp only [h4b2BidiffPow]; ring
  | k + 1, f, g1, g2, hf, hg1, hg2 => fun q hq => by
      simp only [h4b2BidiffPow, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h4b2BidiffPow_congr hOpen k (fun _ _ => rfl) (h4b2_f1DY_add i hg1 hg2) hq]
      exact h4b2BidiffPow_add_right hOpen k (h4b2_f1DP_ana i hf) (h4b2_f1DY_ana i hg1)
        (h4b2_f1DY_ana i hg2) hq

private lemma h4b2BidiffPow_smul_left {U : Set F1PhasePt} (hOpen : IsOpen U) :
    ∀ (k : ℕ) (c : ℂ) {f g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ f U → AnalyticOnNhd ℂ g U →
      Set.EqOn (h4b2BidiffPow k (fun w => c * f w) g) (fun w => c * h4b2BidiffPow k f g w) U
  | 0, c, _, _, _, _ => fun q _ => by simp only [h4b2BidiffPow]; ring
  | k + 1, c, f, g, hf, hg => fun q hq => by
      simp only [h4b2BidiffPow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h4b2BidiffPow_congr hOpen k (h4b2_f1DP_smul i c hf) (fun _ _ => rfl) hq]
      exact h4b2BidiffPow_smul_left hOpen k c (h4b2_f1DP_ana i hf) (h4b2_f1DY_ana i hg) hq

private lemma h4b2BidiffPow_smul_right {U : Set F1PhasePt} (hOpen : IsOpen U) :
    ∀ (k : ℕ) (c : ℂ) {f g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ f U → AnalyticOnNhd ℂ g U →
      Set.EqOn (h4b2BidiffPow k f (fun w => c * g w)) (fun w => c * h4b2BidiffPow k f g w) U
  | 0, c, _, _, _, _ => fun q _ => by simp only [h4b2BidiffPow]; ring
  | k + 1, c, f, g, hf, hg => fun q hq => by
      simp only [h4b2BidiffPow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h4b2BidiffPow_congr hOpen k (fun _ _ => rfl) (h4b2_f1DY_smul i c hg) hq]
      exact h4b2BidiffPow_smul_right hOpen k c (h4b2_f1DP_ana i hf) (h4b2_f1DY_ana i hg) hq

private lemma h4b2BidiffPow_sum_left {U : Set F1PhasePt} (hOpen : IsOpen U)
    {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → F1PhasePt → ℂ) (g : F1PhasePt → ℂ)
    (hf : ∀ j ∈ s, AnalyticOnNhd ℂ (f j) U) (hg : AnalyticOnNhd ℂ g U) :
    Set.EqOn (h4b2BidiffPow k (fun w => ∑ j ∈ s, f j w) g)
      (fun w => ∑ j ∈ s, h4b2BidiffPow k (f j) g w) U := by
  induction s using Finset.induction_on with
  | empty =>
    intro q hq
    simp only [Finset.sum_empty]
    have h0 := h4b2BidiffPow_smul_left hOpen k 0 (f := fun _ => (0 : ℂ))
      (fun _ _ => analyticAt_const) hg hq
    simpa using h0
  | insert a t ha ih =>
    intro q hq
    have hft : AnalyticOnNhd ℂ (fun w => ∑ j ∈ t, f j w) U := fun w hw => by
      simpa using Finset.analyticAt_fun_sum t (fun j hj => hf j (Finset.mem_insert_of_mem hj) w hw)
    have heq : (fun w => ∑ j ∈ insert a t, f j w) = fun w => f a w + ∑ j ∈ t, f j w := by
      funext w; exact Finset.sum_insert ha
    dsimp only
    rw [heq, Finset.sum_insert ha]
    rw [h4b2BidiffPow_add_left hOpen k (hf a (Finset.mem_insert_self a t)) hft hg hq]
    dsimp only
    rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) hq]

private lemma h4b2BidiffPow_sum_right {U : Set F1PhasePt} (hOpen : IsOpen U)
    {ι : Type*} (s : Finset ι) (k : ℕ) (f : F1PhasePt → ℂ) (g : ι → F1PhasePt → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (hg : ∀ j ∈ s, AnalyticOnNhd ℂ (g j) U) :
    Set.EqOn (h4b2BidiffPow k f (fun w => ∑ j ∈ s, g j w))
      (fun w => ∑ j ∈ s, h4b2BidiffPow k f (g j) w) U := by
  induction s using Finset.induction_on with
  | empty =>
    intro q hq
    simp only [Finset.sum_empty]
    have h0 := h4b2BidiffPow_smul_right hOpen k 0 (g := fun _ => (0 : ℂ))
      hf (fun _ _ => analyticAt_const) hq
    simpa using h0
  | insert a t ha ih =>
    intro q hq
    have hgt : AnalyticOnNhd ℂ (fun w => ∑ j ∈ t, g j w) U := fun w hw => by
      simpa using Finset.analyticAt_fun_sum t (fun j hj => hg j (Finset.mem_insert_of_mem hj) w hw)
    have heq : (fun w => ∑ j ∈ insert a t, g j w) = fun w => g a w + ∑ j ∈ t, g j w := by
      funext w; exact Finset.sum_insert ha
    dsimp only
    rw [heq, Finset.sum_insert ha]
    rw [h4b2BidiffPow_add_right hOpen k hf (hg a (Finset.mem_insert_self a t)) hgt hq]
    dsimp only
    rw [ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)) hq]

private lemma h4b2BidiffPow_eq_fact_multiSum {U : Set F1PhasePt} (hOpen : IsOpen U) :
    ∀ (k : ℕ) {f g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ f U → AnalyticOnNhd ℂ g U →
      ∀ q ∈ U, h4b2BidiffPow k f g q =
        (k.factorial : ℂ) *
          f1MultiSum k fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α f q * f1IterY α g q
  | 0, f, g, _, _, q, _ => by
      simp [h4b2BidiffPow, f1MultiSum, f1MultiFact, f1IterP, f1IterY]
  | k + 1, f, g, hf, hg, q, hq => by
      simp only [h4b2BidiffPow]
      have hih : ∀ i : Fin 3,
          h4b2BidiffPow k (f1DP i f) (f1DY i g) q =
            (k.factorial : ℂ) * f1MultiSum k fun α =>
              ((f1MultiFact α : ℂ))⁻¹ *
                (f1IterP (α + Pi.single i 1) f q * f1IterY (α + Pi.single i 1) g q) := fun i => by
        rw [h4b2BidiffPow_eq_fact_multiSum hOpen k (h4b2_f1DP_ana i hf) (h4b2_f1DY_ana i hg) q hq]
        congr 1
        simp only [f1MultiSum]
        refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
        rw [h4b2_f1IterP_succ_single hOpen _ i hf hq, h4b2_f1IterY_succ_single hOpen _ i hg hq]
        ring
      simp_rw [hih, ← Finset.mul_sum]
      rw [← h4b2_f1MultiSum_step k (fun β => f1IterP β f q * f1IterY β g q)]
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hre : ∀ β : Fin 3 → ℕ,
          ((f1MultiFact β : ℂ))⁻¹ * (f1IterP β f q * f1IterY β g q) =
            ((f1MultiFact β : ℂ))⁻¹ * f1IterP β f q * f1IterY β g q := fun _ => by ring
      simp_rw [hre]
      ring

private lemma h4b2LapPow_congr {U : Set F1PhasePt} (hOpen : IsOpen U) :
    ∀ (k : ℕ) {u v : F1PhasePt → ℂ},
      Set.EqOn u v U → Set.EqOn (h4b2LapPow k u) (h4b2LapPow k v) U
  | 0, _, _, huv => huv
  | k + 1, u, v, huv => fun q hq => by
      simp only [h4b2LapPow]
      exact Finset.sum_congr rfl fun i _ =>
        h4b2LapPow_congr hOpen k (h4b2_f1DP_congr hOpen i (h4b2_f1DY_congr hOpen i huv)) hq

private lemma h4b2LapPow_add {U : Set F1PhasePt} (hOpen : IsOpen U) :
    ∀ (k : ℕ) {u v : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
      Set.EqOn (h4b2LapPow k (fun w => u w + v w)) (fun w => h4b2LapPow k u w + h4b2LapPow k v w) U
  | 0, _, _, _, _ => fun _ _ => rfl
  | k + 1, u, v, hu, hv => fun q hq => by
      simp only [h4b2LapPow, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := h4b2_f1DP_congr hOpen i (h4b2_f1DY_add i hu hv)
      have h2 := h4b2_f1DP_add i (h4b2_f1DY_ana i hu) (h4b2_f1DY_ana i hv)
      rw [h4b2LapPow_congr hOpen k (fun w hw => (h1 hw).trans (h2 hw)) hq]
      exact h4b2LapPow_add hOpen k (h4b2_f1DP_ana i (h4b2_f1DY_ana i hu))
        (h4b2_f1DP_ana i (h4b2_f1DY_ana i hv)) hq

private lemma h4b2LapPow_smul {U : Set F1PhasePt} (hOpen : IsOpen U) :
    ∀ (k : ℕ) (c : ℂ) {u : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ u U →
      Set.EqOn (h4b2LapPow k (fun w => c * u w)) (fun w => c * h4b2LapPow k u w) U
  | 0, _, _, _ => fun _ _ => rfl
  | k + 1, c, u, hu => fun q hq => by
      simp only [h4b2LapPow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := h4b2_f1DP_congr hOpen i (h4b2_f1DY_smul i c hu)
      have h2 := h4b2_f1DP_smul i c (h4b2_f1DY_ana i hu)
      rw [h4b2LapPow_congr hOpen k (fun w hw => (h1 hw).trans (h2 hw)) hq]
      exact h4b2LapPow_smul hOpen k c (h4b2_f1DP_ana i (h4b2_f1DY_ana i hu)) hq

private lemma h4b2LapPow_sum {U : Set F1PhasePt} (hOpen : IsOpen U)
    {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → F1PhasePt → ℂ)
    (hf : ∀ j ∈ s, AnalyticOnNhd ℂ (f j) U) :
    Set.EqOn (h4b2LapPow k (fun w => ∑ j ∈ s, f j w)) (fun w => ∑ j ∈ s, h4b2LapPow k (f j) w) U := by
  induction s using Finset.induction_on with
  | empty =>
    intro q hq
    simp only [Finset.sum_empty]
    have h0 := h4b2LapPow_smul hOpen k 0 (u := fun _ => (0 : ℂ)) (fun _ _ => analyticAt_const) hq
    simpa using h0
  | insert a t ha ih =>
    intro q hq
    have hft : AnalyticOnNhd ℂ (fun w => ∑ j ∈ t, f j w) U := fun w hw => by
      simpa using Finset.analyticAt_fun_sum t (fun j hj => hf j (Finset.mem_insert_of_mem hj) w hw)
    have heq : (fun w => ∑ j ∈ insert a t, f j w) = fun w => f a w + ∑ j ∈ t, f j w := by
      funext w; exact Finset.sum_insert ha
    dsimp only
    rw [heq, Finset.sum_insert ha]
    rw [h4b2LapPow_add hOpen k (hf a (Finset.mem_insert_self a t)) hft hq]
    dsimp only
    rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) hq]

private lemma h4b2LapPow_eq_fact_multiSum {U : Set F1PhasePt} (hOpen : IsOpen U) :
    ∀ (k : ℕ) {u : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ u U →
      ∀ q ∈ U, h4b2LapPow k u q =
        (k.factorial : ℂ) *
          f1MultiSum k fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1IterY α u) q
  | 0, u, _, q, _ => by
      simp [h4b2LapPow, f1MultiSum, f1MultiFact, f1IterP, f1IterY]
  | k + 1, u, hu, q, hq => by
      simp only [h4b2LapPow]
      have hih : ∀ i : Fin 3,
          h4b2LapPow k (f1DP i (f1DY i u)) q =
            (k.factorial : ℂ) * f1MultiSum k fun α =>
              ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP (α + Pi.single i 1) (f1IterY (α + Pi.single i 1) u) q := fun i => by
        rw [h4b2LapPow_eq_fact_multiSum hOpen k (h4b2_f1DP_ana i (h4b2_f1DY_ana i hu)) q hq]
        congr 1
        simp only [f1MultiSum]
        refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
        congr 1
        set α : Fin 3 → ℕ := ![a0, a1, k - a0 - a1]
        have h1 := h4b2_f1IterP_congr hOpen α
          (h4b2_f1IterY_f1DP_comm hOpen α i (h4b2_f1DY_ana i hu)) hq
        have h2 := h4b2_f1IterP_succ_single hOpen α i
          (h4b2_f1IterY_ana α (h4b2_f1DY_ana i hu)) hq
        have h3 := h4b2_f1IterP_congr hOpen (α + Pi.single i 1)
          (h4b2_f1IterY_succ_single hOpen α i hu) hq
        exact (h1.trans h2).trans h3
      simp_rw [hih, ← Finset.mul_sum]
      rw [← h4b2_f1MultiSum_step k (fun β => f1IterP β (f1IterY β u) q)]
      rw [Nat.factorial_succ, Nat.cast_mul]
      ring

/-! ### Part 1a: Linear Base-Scaling Operator & Module Pullback -/

private def h4b2LinPhaseCLM (M : Matrix (Fin 3) (Fin 3) ℂ) : F1PhasePt →L[ℂ] F1PhasePt :=
  ({ toFun := h4LinearBasePhase M
     map_add' := fun q r => by
       apply Prod.ext <;> simp [h4LinearBasePhase, Matrix.mulVec_add]
     map_smul' := fun c q => by
       apply Prod.ext <;> simp [h4LinearBasePhase, Matrix.mulVec_smul] } :
    F1PhasePt →ₗ[ℂ] F1PhasePt).toContinuousLinearMap

private lemma h4b2_blockM_det_inv (A : Matrix (Fin 2) (Fin 2) ℂ) (lam0 : ℂ)
    (hA : A.det ≠ 0) (hlam : lam0 ≠ 0) :
    let M : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![lam0⁻¹, 0, 0], ![0, A 0 0, A 0 1], ![0, A 1 0, A 1 1]]
    let Minv : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![lam0, 0, 0], ![0, A⁻¹ 0 0, A⁻¹ 0 1], ![0, A⁻¹ 1 0, A⁻¹ 1 1]]
    IsUnit M.det ∧ M * Minv = 1 ∧ Minv * M = 1 ∧ M⁻¹ = Minv := by
  intro M Minv
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAu
  have hAA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAu
  have hmul1 : M * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_three]
    · exact inv_mul_cancel₀ hlam
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hAA 0) 0
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hAA 0) 1
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hAA 1) 0
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hAA 1) 1
  have hmul2 : Minv * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_three]
    · exact mul_inv_cancel₀ hlam
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hAA' 0) 0
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hAA' 0) 1
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hAA' 1) 0
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hAA' 1) 1
  have hMu : IsUnit M.det := Matrix.isUnit_det_of_right_inverse hmul1
  have hinv : M⁻¹ = Minv := Matrix.inv_eq_right_inv hmul1
  exact ⟨hMu, hmul1, hmul2, hinv⟩

private lemma h4b2_f1DY_comp_lin {M : Matrix (Fin 3) (Fin 3) ℂ}
    {U V : Set F1PhasePt} (hMaps : Set.MapsTo (h4LinearBasePhase M) V U)
    {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) (i : Fin 3) :
    Set.EqOn (f1DY i (fun w => u (h4LinearBasePhase M w)))
      (fun w => ∑ l : Fin 3, M l i * f1DY l u (h4LinearBasePhase M w)) V := by
  intro q hq
  have hLM : HasFDerivAt (h4LinearBasePhase M) (h4b2LinPhaseCLM M) q :=
    (h4b2LinPhaseCLM M).hasFDerivAt
  have hcomp : HasFDerivAt (fun w => u (h4LinearBasePhase M w))
      ((fderiv ℂ u (h4LinearBasePhase M q)).comp (h4b2LinPhaseCLM M)) q :=
    (hu (h4LinearBasePhase M q) (hMaps hq)).differentiableAt.hasFDerivAt.comp q hLM
  have hvec : h4b2LinPhaseCLM M (Pi.single i 1, 0) =
      ∑ l : Fin 3, M l i • ((Pi.single l (1 : ℂ), (0 : F1Coord)) : F1PhasePt) := by
    apply Prod.ext
    · funext k
      fin_cases k <;> simp [h4b2LinPhaseCLM, h4LinearBasePhase, Fin.sum_univ_three]
    · funext k
      simp [h4b2LinPhaseCLM, h4LinearBasePhase, Prod.snd_sum]
  simp only [f1DY, hcomp.fderiv, ContinuousLinearMap.comp_apply, hvec, map_sum, map_smul,
    smul_eq_mul]

private lemma h4b2_f1DP_comp_lin {M : Matrix (Fin 3) (Fin 3) ℂ}
    {U V : Set F1PhasePt} (hMaps : Set.MapsTo (h4LinearBasePhase M) V U)
    {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) (i : Fin 3) :
    Set.EqOn (f1DP i (fun w => u (h4LinearBasePhase M w)))
      (fun w => ∑ j : Fin 3, M⁻¹ i j * f1DP j u (h4LinearBasePhase M w)) V := by
  intro q hq
  have hLM : HasFDerivAt (h4LinearBasePhase M) (h4b2LinPhaseCLM M) q :=
    (h4b2LinPhaseCLM M).hasFDerivAt
  have hcomp : HasFDerivAt (fun w => u (h4LinearBasePhase M w))
      ((fderiv ℂ u (h4LinearBasePhase M q)).comp (h4b2LinPhaseCLM M)) q :=
    (hu (h4LinearBasePhase M q) (hMaps hq)).differentiableAt.hasFDerivAt.comp q hLM
  have hvec : h4b2LinPhaseCLM M (0, Pi.single i 1) =
      ∑ j : Fin 3, M⁻¹ i j • (((0 : F1Coord), Pi.single j (1 : ℂ)) : F1PhasePt) := by
    apply Prod.ext
    · funext k
      simp [h4b2LinPhaseCLM, h4LinearBasePhase, Prod.fst_sum]
    · funext k
      fin_cases k <;> simp [h4b2LinPhaseCLM, h4LinearBasePhase, Fin.sum_univ_three]
  simp only [f1DP, hcomp.fderiv, ContinuousLinearMap.comp_apply, hvec, map_sum, map_smul,
    smul_eq_mul]

private lemma h4b2_analytic_comp_lin {M : Matrix (Fin 3) (Fin 3) ℂ}
    {U V : Set F1PhasePt} (hMaps : Set.MapsTo (h4LinearBasePhase M) V U)
    {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) :
    AnalyticOnNhd ℂ (fun w => u (h4LinearBasePhase M w)) V := fun q hq =>
  AnalyticAt.comp (g := u) (f := h4LinearBasePhase M) (hu _ (hMaps hq))
    ((h4b2LinPhaseCLM M).analyticAt q)

private lemma h4b2BidiffPow_comp_lin {M : Matrix (Fin 3) (Fin 3) ℂ} (hMu : IsUnit M.det)
    {U V : Set F1PhasePt} (hOpenV : IsOpen V) (hMaps : Set.MapsTo (h4LinearBasePhase M) V U) :
    ∀ (k : ℕ) {f g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ f U → AnalyticOnNhd ℂ g U →
      ∀ q ∈ V, h4b2BidiffPow k (fun w => f (h4LinearBasePhase M w))
        (fun w => g (h4LinearBasePhase M w)) q =
        h4b2BidiffPow k f g (h4LinearBasePhase M q)
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, f, g, hf, hg, q, hq => by
      have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMu
      simp only [h4b2BidiffPow]
      have hterm : ∀ i : Fin 3,
          h4b2BidiffPow k (f1DP i (fun w => f (h4LinearBasePhase M w)))
            (f1DY i (fun w => g (h4LinearBasePhase M w))) q =
          ∑ j : Fin 3, ∑ l : Fin 3,
            (M l i * M⁻¹ i j) *
              h4b2BidiffPow k (f1DP j f) (f1DY l g) (h4LinearBasePhase M q) := fun i => by
        rw [h4b2BidiffPow_congr hOpenV k (h4b2_f1DP_comp_lin hMaps hf i)
          (h4b2_f1DY_comp_lin hMaps hg i) hq]
        have hf_ana : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
            AnalyticOnNhd ℂ (fun w => M⁻¹ i j * f1DP j f (h4LinearBasePhase M w)) V := fun j _ =>
          fun w hw => analyticAt_const.mul (h4b2_analytic_comp_lin hMaps (h4b2_f1DP_ana j hf) w hw)
        have hg_ana : ∀ l ∈ (Finset.univ : Finset (Fin 3)),
            AnalyticOnNhd ℂ (fun w => M l i * f1DY l g (h4LinearBasePhase M w)) V := fun l _ =>
          fun w hw => analyticAt_const.mul (h4b2_analytic_comp_lin hMaps (h4b2_f1DY_ana l hg) w hw)
        have hg_sum_ana : AnalyticOnNhd ℂ
            (fun w => ∑ l : Fin 3, M l i * f1DY l g (h4LinearBasePhase M w)) V := fun w hw => by
          simpa using Finset.analyticAt_fun_sum Finset.univ (fun l hl => hg_ana l hl w hw)
        rw [h4b2BidiffPow_sum_left hOpenV Finset.univ k _ _ hf_ana hg_sum_ana hq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h4b2BidiffPow_sum_right hOpenV Finset.univ k _ _ (hf_ana j (Finset.mem_univ j)) hg_ana hq]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [h4b2BidiffPow_smul_left hOpenV k (M⁻¹ i j)
          (h4b2_analytic_comp_lin hMaps (h4b2_f1DP_ana j hf)) (hg_ana l (Finset.mem_univ l)) hq]
        dsimp only
        rw [h4b2BidiffPow_smul_right hOpenV k (M l i)
          (h4b2_analytic_comp_lin hMaps (h4b2_f1DP_ana j hf))
          (h4b2_analytic_comp_lin hMaps (h4b2_f1DY_ana l hg)) hq]
        dsimp only
        rw [h4b2BidiffPow_comp_lin hMu hOpenV hMaps k (h4b2_f1DP_ana j hf) (h4b2_f1DY_ana l hg) q hq]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      trans ∑ j : Fin 3, ∑ l : Fin 3,
          (∑ i : Fin 3, M l i * M⁻¹ i j) *
            h4b2BidiffPow k (f1DP j f) (f1DY l g) (h4LinearBasePhase M q)
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hkr : ∀ l : Fin 3, (∑ i : Fin 3, M l i * M⁻¹ i j) = if l = j then 1 else 0 := fun l => by
          have := congrFun (congrFun hMM l) j
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        simp [hkr]

private lemma h4b2LapPow_comp_lin {M : Matrix (Fin 3) (Fin 3) ℂ} (hMu : IsUnit M.det)
    {U V : Set F1PhasePt} (hOpenV : IsOpen V) (hMaps : Set.MapsTo (h4LinearBasePhase M) V U) :
    ∀ (k : ℕ) {u : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ u U →
      ∀ q ∈ V, h4b2LapPow k (fun w => u (h4LinearBasePhase M w)) q =
        h4b2LapPow k u (h4LinearBasePhase M q)
  | 0, _, _, _, _ => rfl
  | k + 1, u, hu, q, hq => by
      have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMu
      simp only [h4b2LapPow]
      have hterm : ∀ i : Fin 3,
          h4b2LapPow k (f1DP i (f1DY i (fun w => u (h4LinearBasePhase M w)))) q =
          ∑ l : Fin 3, ∑ j : Fin 3,
            (M l i * M⁻¹ i j) * h4b2LapPow k (f1DP j (f1DY l u)) (h4LinearBasePhase M q) := fun i => by
        have hstep1 : Set.EqOn (f1DP i (f1DY i (fun w => u (h4LinearBasePhase M w))))
            (fun w => ∑ l : Fin 3, M l i *
              f1DP i (fun z => f1DY l u (h4LinearBasePhase M z)) w) V := by
          intro w hw
          rw [h4b2_f1DP_congr hOpenV i (h4b2_f1DY_comp_lin hMaps hu i) hw]
          have hterm_ana : ∀ l ∈ (Finset.univ : Finset (Fin 3)),
              AnalyticAt ℂ (fun z => M l i * f1DY l u (h4LinearBasePhase M z)) w := fun l _ =>
            analyticAt_const.mul (h4b2_analytic_comp_lin hMaps (h4b2_f1DY_ana l hu) w hw)
          have hfd : HasFDerivAt
              (fun z => ∑ l : Fin 3, M l i * f1DY l u (h4LinearBasePhase M z))
              (∑ l : Fin 3, M l i • fderiv ℂ (fun z => f1DY l u (h4LinearBasePhase M z)) w) w := by
            have := HasFDerivAt.fun_sum (u := Finset.univ)
              (A := fun l z => M l i * f1DY l u (h4LinearBasePhase M z))
              (A' := fun l => M l i • fderiv ℂ (fun z => f1DY l u (h4LinearBasePhase M z)) w)
              fun l _ =>
                (h4b2_analytic_comp_lin hMaps (h4b2_f1DY_ana l hu) w hw).differentiableAt.hasFDerivAt.const_mul
                  (M l i)
            simpa using this
          simp only [f1DP, hfd.fderiv, sum_apply, smul_apply, smul_eq_mul]
        have hstep2 : Set.EqOn (f1DP i (f1DY i (fun w => u (h4LinearBasePhase M w))))
            (fun w => ∑ l : Fin 3, ∑ j : Fin 3,
              (M l i * M⁻¹ i j) * f1DP j (f1DY l u) (h4LinearBasePhase M w)) V := fun w hw => by
          rw [hstep1 hw]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [h4b2_f1DP_comp_lin hMaps (h4b2_f1DY_ana l hu) i hw, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h4b2LapPow_congr hOpenV k hstep2 hq]
        have hinner_ana : ∀ l ∈ (Finset.univ : Finset (Fin 3)),
            AnalyticOnNhd ℂ (fun w => ∑ j : Fin 3,
              (M l i * M⁻¹ i j) * f1DP j (f1DY l u) (h4LinearBasePhase M w)) V := fun l _ w hw => by
          simpa using Finset.analyticAt_fun_sum Finset.univ fun j _ =>
            analyticAt_const.mul
              (h4b2_analytic_comp_lin hMaps (h4b2_f1DP_ana j (h4b2_f1DY_ana l hu)) w hw)
        rw [h4b2LapPow_sum hOpenV Finset.univ k _ hinner_ana hq]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hterm_ana : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
            AnalyticOnNhd ℂ (fun w =>
              (M l i * M⁻¹ i j) * f1DP j (f1DY l u) (h4LinearBasePhase M w)) V := fun j _ w hw =>
          analyticAt_const.mul
            (h4b2_analytic_comp_lin hMaps (h4b2_f1DP_ana j (h4b2_f1DY_ana l hu)) w hw)
        rw [h4b2LapPow_sum hOpenV Finset.univ k _ hterm_ana hq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h4b2LapPow_smul hOpenV k (M l i * M⁻¹ i j)
          (h4b2_analytic_comp_lin hMaps (h4b2_f1DP_ana j (h4b2_f1DY_ana l hu))) hq]
        dsimp only
        rw [h4b2LapPow_comp_lin hMu hOpenV hMaps k (h4b2_f1DP_ana j (h4b2_f1DY_ana l hu)) q hq]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      trans ∑ l : Fin 3, ∑ j : Fin 3,
          (∑ i : Fin 3, M l i * M⁻¹ i j) *
            h4b2LapPow k (f1DP j (f1DY l u)) (h4LinearBasePhase M q)
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
      · refine Finset.sum_congr rfl fun l _ => ?_
        have hkr : ∀ j : Fin 3, (∑ i : Fin 3, M l i * M⁻¹ i j) = if l = j then 1 else 0 := fun j => by
          have := congrFun (congrFun hMM l) j
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        simp [hkr]

private lemma h4b2_linearBaseOp_sheafLocal (M : Matrix (Fin 3) (Fin 3) ℂ) (hMu : IsUnit M.det) :
    f1IsSheafLocalOpMap f1ConicSector f1ConicSector (h4LinearBaseOp M) (h4LinearBasePhase M) := by
  intro V_src V_tgt hOs hCs _ hOt hCt _ hMaps
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q hPQ d q hq
    exact hPQ d (h4LinearBasePhase M q) (hMaps hq)
  · intro d q _; simp [h4LinearBaseOp, f1ZOne, f1OfDrop, f1DropOne]
  · intro P Q d q _; rfl
  · intro c P d q _; rfl
  · intro m P hP
    refine ⟨⟨fun d hd q hq => hP.1 d hd _ (hMaps hq), hOt, hCt, fun r => ⟨?_, ?_⟩, ?_⟩,
      fun q _ => rfl⟩
    · exact h4b2_analytic_comp_lin hMaps (hP.2.2.2.1 r).1
    · intro q hq c hc
      have hlin : h4LinearBasePhase M (q.1, c • q.2) =
          ((h4LinearBasePhase M q).1, c • (h4LinearBasePhase M q).2) := by
        apply Prod.ext
        · rfl
        · exact Matrix.mulVec_smul M⁻¹.transpose c q.2
      change f1Piece (f1ToDrop m P) r (h4LinearBasePhase M (q.1, c • q.2)) =
        c ^ (m - (r : ℤ)) * f1Piece (f1ToDrop m P) r (h4LinearBasePhase M q)
      rw [hlin]
      exact (hP.2.2.2.1 r).2 _ (hMaps hq) c hc
    · intro K hK hKV
      have hKimg : IsCompact ((h4LinearBasePhase M) '' K) :=
        hK.image (h4b2LinPhaseCLM M).continuous
      have hKsub : (h4LinearBasePhase M) '' K ⊆ V_src := by
        rintro _ ⟨q, hq, rfl⟩; exact hMaps (hKV hq)
      obtain ⟨C, A, hC, hA, hbd⟩ := hP.2.2.2.2 _ hKimg hKsub
      exact ⟨C, A, hC, hA, fun r q hq => hbd r _ ⟨q, hq, rfl⟩⟩
  · intro m n P Q hP hQ d q hq
    simp only [h4LinearBaseOp, f1ZProd, f1OfDrop]
    by_cases hd : d ≤ m + n
    · simp only [hd, ↓reduceIte, f1DropProd]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      set k := (m + n - d).toNat - r - s
      have hfact : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hP_ana : AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P) r) V_src := (hP.2.2.2.1 r).1
      have hQ_ana : AnalyticOnNhd ℂ (f1Piece (f1ToDrop n Q) s) V_src := (hQ.2.2.2.1 s).1
      have hPM_ana : AnalyticOnNhd ℂ (f1Piece (f1ToDrop m (h4LinearBaseOp M P)) r) V_tgt :=
        h4b2_analytic_comp_lin hMaps hP_ana
      have hQM_ana : AnalyticOnNhd ℂ (f1Piece (f1ToDrop n (h4LinearBaseOp M Q)) s) V_tgt :=
        h4b2_analytic_comp_lin hMaps hQ_ana
      have h1 := h4b2BidiffPow_eq_fact_multiSum hOs k hP_ana hQ_ana _ (hMaps hq)
      have h2 := h4b2BidiffPow_eq_fact_multiSum hOt k hPM_ana hQM_ana q hq
      have h3 := h4b2BidiffPow_comp_lin hMu hOt hMaps k hP_ana hQ_ana q hq
      change f1MultiSum k (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1Piece (f1ToDrop m P) r) (h4LinearBasePhase M q) *
          f1IterY α (f1Piece (f1ToDrop n Q) s) (h4LinearBasePhase M q)) =
        f1MultiSum k (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1Piece (f1ToDrop m (h4LinearBaseOp M P)) r) q *
          f1IterY α (f1Piece (f1ToDrop n (h4LinearBaseOp M Q)) s) q)
      apply mul_left_cancel₀ hfact
      rw [← h1, ← h2]
      exact h3.symm
    · simp only [hd, ↓reduceIte]
  · intro m P hP d q hq
    simp only [h4LinearBaseOp, f1ZAdjoint, f1OfDrop]
    by_cases hd : d ≤ m
    · simp only [hd, ↓reduceIte, f1DropAdjoint]
      refine Finset.sum_congr rfl fun r _ => ?_
      set k := (m - d).toNat - r
      have hfact : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hP_ana : AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P) r) V_src := (hP.2.2.2.1 r).1
      have hneg_ana : AnalyticOnNhd ℂ (f1NegMom (f1Piece (f1ToDrop m P) r)) V_src := fun w hw => by
        have hw' : (w.1, -w.2) ∈ V_src := by simpa using hCs w hw (-1) (by norm_num)
        have hlin : AnalyticAt ℂ (fun z : F1PhasePt => (z.1, -z.2)) w :=
          ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod
            (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))).analyticAt w
        exact AnalyticAt.comp (g := f1Piece (f1ToDrop m P) r)
          (f := fun z : F1PhasePt => (z.1, -z.2)) (hP_ana _ hw') hlin
      have hneg_eq : f1NegMom (f1Piece (f1ToDrop m (h4LinearBaseOp M P)) r) =
          fun w => f1NegMom (f1Piece (f1ToDrop m P) r) (h4LinearBasePhase M w) := by
        funext w
        simp [f1NegMom, f1Piece, f1ToDrop, h4LinearBaseOp, h4LinearBasePhase, Matrix.mulVec_neg]
      have hnegM_ana : AnalyticOnNhd ℂ
          (f1NegMom (f1Piece (f1ToDrop m (h4LinearBaseOp M P)) r)) V_tgt := by
        rw [hneg_eq]; exact h4b2_analytic_comp_lin hMaps hneg_ana
      have h1 := h4b2LapPow_eq_fact_multiSum hOs k hneg_ana _ (hMaps hq)
      have h2 := h4b2LapPow_eq_fact_multiSum hOt k hnegM_ana q hq
      have h3 := h4b2LapPow_comp_lin hMu hOt hMaps k hneg_ana q hq
      change f1MultiSum k (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop m P) r))) (h4LinearBasePhase M q)) =
        f1MultiSum k (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop m (h4LinearBaseOp M P)) r))) q)
      apply mul_left_cancel₀ hfact
      rw [← h1, ← h2, hneg_eq]
      exact h3.symm
    · simp only [hd, ↓reduceIte]

/-! ### Module Derivative Helpers & 2D Invariant Bidifferential for `h4LinearModPull` -/

private lemma h4b2_h3ModDq_congr {W : Set H3ModPt} (hOpen : IsOpen W) (i : Fin 2)
    {u v : H3ModPt → ℂ} (huv : Set.EqOn u v W) : Set.EqOn (h3ModDq i u) (h3ModDq i v) W :=
  fun qt hqt => by
    have hev : u =ᶠ[𝓝 qt] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, hOpen.mem_nhds hqt, huv⟩
    simp only [h3ModDq, hev.fderiv_eq]

private lemma h4b2_h3ModDt_congr {W : Set H3ModPt} (hOpen : IsOpen W)
    {u v : H3ModPt → ℂ} (huv : Set.EqOn u v W) : Set.EqOn (h3ModDt u) (h3ModDt v) W :=
  fun qt hqt => by
    have hev : u =ᶠ[𝓝 qt] v := Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, hOpen.mem_nhds hqt, huv⟩
    simp only [h3ModDt, hev.fderiv_eq]

private lemma h4b2_h3WeylZ_congr {W : Set H3ModPt} (hOpen : IsOpen W)
    {u v : H3ModPt → ℂ} (huv : Set.EqOn u v W) : Set.EqOn (h3WeylZ u) (h3WeylZ v) W :=
  fun qt hqt => by
    simp only [h3WeylZ, h4b2_h3ModDt_congr hOpen huv hqt, huv hqt]

private lemma h4b2_h3ModDq_ana {W : Set H3ModPt} (i : Fin 2) {u : H3ModPt → ℂ}
    (hu : AnalyticOnNhd ℂ u W) : AnalyticOnNhd ℂ (h3ModDq i u) W := fun qt hqt => by
  obtain ⟨p, r, hp⟩ := hu qt hqt
  exact ((ContinuousLinearMap.apply ℂ ℂ
    (Pi.single i (1 : ℂ), (0 : ℂ))).comp_hasFPowerSeriesOnBall hp.fderiv).analyticAt

private lemma h4b2_h3ModDt_ana {W : Set H3ModPt} {u : H3ModPt → ℂ}
    (hu : AnalyticOnNhd ℂ u W) : AnalyticOnNhd ℂ (h3ModDt u) W := fun qt hqt => by
  obtain ⟨p, r, hp⟩ := hu qt hqt
  exact ((ContinuousLinearMap.apply ℂ ℂ
    ((0 : H3ModQ), (1 : ℂ))).comp_hasFPowerSeriesOnBall hp.fderiv).analyticAt

private lemma h4b2_h3WeylZ_ana {W : Set H3ModPt} (ht : ∀ qt ∈ W, qt.2 ≠ 0)
    {u : H3ModPt → ℂ} (hu : AnalyticOnNhd ℂ u W) : AnalyticOnNhd ℂ (h3WeylZ u) W := fun qt hqt => by
  have h1 : AnalyticAt ℂ (fun x : H3ModPt => 2 * x.2) qt :=
    analyticAt_const.mul ((ContinuousLinearMap.snd ℂ H3ModQ ℂ).analyticAt qt)
  have h2 : 2 * qt.2 ≠ 0 := mul_ne_zero (by norm_num) (ht qt hqt)
  exact (h4b2_h3ModDt_ana hu qt hqt).neg.add
    ((analyticAt_const.div h1 h2).mul (hu qt hqt))

private lemma h4b2_h3ModDq_add {W : Set H3ModPt} (i : Fin 2) {u v : H3ModPt → ℂ}
    (hu : AnalyticOnNhd ℂ u W) (hv : AnalyticOnNhd ℂ v W) :
    Set.EqOn (h3ModDq i (fun x => u x + v x)) (fun x => h3ModDq i u x + h3ModDq i v x) W :=
  fun qt hqt => by
    simp only [h3ModDq]
    rw [fderiv_fun_add (hu qt hqt).differentiableAt (hv qt hqt).differentiableAt]
    rfl

private lemma h4b2_h3ModDq_smul {W : Set H3ModPt} (i : Fin 2) (c : ℂ) {u : H3ModPt → ℂ}
    (hu : AnalyticOnNhd ℂ u W) :
    Set.EqOn (h3ModDq i (fun x => c * u x)) (fun x => c * h3ModDq i u x) W :=
  fun qt hqt => by
    simp only [h3ModDq]
    rw [((hu qt hqt).differentiableAt.hasFDerivAt.const_mul c).fderiv]
    rfl

private lemma h4b2_h3ModDq_comm {W : Set H3ModPt} (i j : Fin 2) {u : H3ModPt → ℂ}
    (hu : AnalyticOnNhd ℂ u W) {qt : H3ModPt} (hqt : qt ∈ W) :
    h3ModDq i (h3ModDq j u) qt = h3ModDq j (h3ModDq i u) qt :=
  DirectionalDerivatives.directional_commute (hu qt hqt) (Pi.single i 1, 0) (Pi.single j 1, 0)

private lemma h4b2_h3ModIterQ_ana {W : Set H3ModPt} (β : Fin 2 → ℕ) {u : H3ModPt → ℂ}
    (hu : AnalyticOnNhd ℂ u W) : AnalyticOnNhd ℂ (h3ModIterQ β u) W :=
  h4b2_iter_ana (fun _ h => h4b2_h3ModDq_ana 1 h) (β 1) _
    (h4b2_iter_ana (fun _ h => h4b2_h3ModDq_ana 0 h) (β 0) u hu)

private lemma h4b2_h3ModIterQ_congr {W : Set H3ModPt} (hOpen : IsOpen W) (β : Fin 2 → ℕ)
    {u v : H3ModPt → ℂ} (huv : Set.EqOn u v W) : Set.EqOn (h3ModIterQ β u) (h3ModIterQ β v) W :=
  h4b2_iter_congr (fun _ _ h => h4b2_h3ModDq_congr hOpen 1 h) (β 1) _ _
    (h4b2_iter_congr (fun _ _ h => h4b2_h3ModDq_congr hOpen 0 h) (β 0) u v huv)

private lemma h4b2_h3ModIterQ_succ_single {W : Set H3ModPt} (hOpen : IsOpen W)
    (β : Fin 2 → ℕ) (k : Fin 2) {u : H3ModPt → ℂ} (hu : AnalyticOnNhd ℂ u W) :
    Set.EqOn (h3ModIterQ β (h3ModDq k u)) (h3ModIterQ (β + Pi.single k 1) u) W := by
  fin_cases k
  · intro qt _
    have h0 : ((β + Pi.single (0 : Fin 2) 1 : Fin 2 → ℕ)) 0 = β 0 + 1 := by simp
    have h1 : ((β + Pi.single (0 : Fin 2) 1 : Fin 2 → ℕ)) 1 = β 1 := by simp
    change h3ModIterQ β (h3ModDq 0 u) qt = h3ModIterQ (β + Pi.single (0 : Fin 2) 1) u qt
    simp only [h3ModIterQ, h0, h1, Function.iterate_succ_apply]
  · intro qt hqt
    have h0 : ((β + Pi.single (1 : Fin 2) 1 : Fin 2 → ℕ)) 0 = β 0 := by simp
    have h1 : ((β + Pi.single (1 : Fin 2) 1 : Fin 2 → ℕ)) 1 = β 1 + 1 := by simp
    change h3ModIterQ β (h3ModDq 1 u) qt = h3ModIterQ (β + Pi.single (1 : Fin 2) 1) u qt
    simp only [h3ModIterQ, h0, h1]
    have hc0 := h4b2_iter_comm (fun _ _ h => h4b2_h3ModDq_congr hOpen 0 h)
      (fun _ h => h4b2_h3ModDq_ana 0 h)
      (fun _ _ h => h4b2_h3ModDq_congr hOpen 1 h) (fun _ h => h4b2_h3ModDq_ana 1 h)
      (fun f hf w hw => h4b2_h3ModDq_comm 0 1 hf hw) (β 0) u hu
    have hc1 := h4b2_iter_congr (fun _ _ h => h4b2_h3ModDq_congr hOpen 1 h) (β 1) _ _ hc0 hqt
    simpa only [Function.iterate_succ_apply] using hc1

private lemma h4b2_h3WeylZ_h3ModDq_comm {W : Set H3ModPt} (_hOpen : IsOpen W)
    (ht : ∀ qt ∈ W, qt.2 ≠ 0) (k : Fin 2) {u : H3ModPt → ℂ} (hu : AnalyticOnNhd ℂ u W) :
    Set.EqOn (h3WeylZ (h3ModDq k u)) (h3ModDq k (h3WeylZ u)) W := fun qt hqt => by
  have hcomm : h3ModDt (h3ModDq k u) qt = h3ModDq k (h3ModDt u) qt :=
    DirectionalDerivatives.directional_commute (hu qt hqt) (0, 1) (Pi.single k 1, 0)
  have hc_const : HasFDerivAt (fun x : H3ModPt => 1 / (2 * x.2))
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(2 * qt.2)⁻¹ ^ 2 * 2)).comp
        (ContinuousLinearMap.snd ℂ H3ModQ ℂ)) qt := by
    have h2 : HasDerivAt (fun t : ℂ => (2 * t)⁻¹) (-(2 * qt.2)⁻¹ ^ 2 * 2) qt.2 := by
      have hlin : HasDerivAt (fun t : ℂ => 2 * t) 2 qt.2 := by
        simpa using (hasDerivAt_id qt.2).const_mul (2 : ℂ)
      have hinv := hlin.inv (mul_ne_zero (by norm_num) (ht qt hqt))
      convert hinv using 1
      field_simp [ht qt hqt]
    have hcomp := h2.hasFDerivAt.comp qt (ContinuousLinearMap.snd ℂ H3ModQ ℂ).hasFDerivAt
    convert hcomp using 1
    funext x; simp [one_div]
  have hmul : HasFDerivAt (fun x : H3ModPt => (1 / (2 * x.2)) * u x)
      ((1 / (2 * qt.2)) • fderiv ℂ u qt +
        u qt • ((ContinuousLinearMap.toSpanSingleton ℂ (-(2 * qt.2)⁻¹ ^ 2 * 2)).comp
          (ContinuousLinearMap.snd ℂ H3ModQ ℂ))) qt :=
    hc_const.mul (hu qt hqt).differentiableAt.hasFDerivAt
  have hsub : HasFDerivAt (fun x : H3ModPt => -h3ModDt u x + 1 / (2 * x.2) * u x)
      (-(fderiv ℂ (h3ModDt u) qt) +
        ((1 / (2 * qt.2)) • fderiv ℂ u qt +
          u qt • ((ContinuousLinearMap.toSpanSingleton ℂ (-(2 * qt.2)⁻¹ ^ 2 * 2)).comp
            (ContinuousLinearMap.snd ℂ H3ModQ ℂ)))) qt :=
    (h4b2_h3ModDt_ana hu qt hqt).differentiableAt.hasFDerivAt.neg.add hmul
  have hderiv : h3ModDq k (h3WeylZ u) qt =
      -h3ModDq k (h3ModDt u) qt + (1 / (2 * qt.2)) * h3ModDq k u qt := by
    change fderiv ℂ (fun x => -h3ModDt u x + 1 / (2 * x.2) * u x) qt (Pi.single k 1, 0) = _
    rw [hsub.fderiv]
    simp [h3ModDq]
  rw [hderiv, h3WeylZ, hcomm]

private lemma h4b2_h3WeylZ_iter_tpow_h3ModIterQ {W : Set H3ModPt} (hOpen : IsOpen W)
    (ht : ∀ qt ∈ W, qt.2 ≠ 0) (h : ℕ) (s : ℤ) (β : Fin 2 → ℕ)
    {u : H3ModPt → ℂ} (hu : AnalyticOnNhd ℂ u W) :
    Set.EqOn (h3WeylZ^[h] (fun qt => qt.2 ^ s * h3ModIterQ β u qt))
      (h3ModIterQ β (h3WeylZ^[h] (fun qt => qt.2 ^ s * u qt))) W := by
  have hstep : ∀ k : Fin 2, ∀ f : H3ModPt → ℂ, AnalyticOnNhd ℂ f W →
      Set.EqOn (h3WeylZ^[h] (fun qt => qt.2 ^ s * h3ModDq k f qt))
        (h3ModDq k (h3WeylZ^[h] (fun qt => qt.2 ^ s * f qt))) W := fun k f hf => by
    have hpow_comm : Set.EqOn (fun qt : H3ModPt => qt.2 ^ s * h3ModDq k f qt)
        (h3ModDq k (fun qt : H3ModPt => qt.2 ^ s * f qt)) W := fun qt hqt => by
      have htz : HasFDerivAt (fun x : H3ModPt => x.2 ^ s)
          ((ContinuousLinearMap.toSpanSingleton ℂ ((s : ℂ) * qt.2 ^ (s - 1))).comp
            (ContinuousLinearMap.snd ℂ H3ModQ ℂ)) qt :=
        (hasDerivAt_zpow s qt.2 (Or.inl (ht qt hqt))).hasFDerivAt.comp qt
          (ContinuousLinearMap.snd ℂ H3ModQ ℂ).hasFDerivAt
      have hmul : HasFDerivAt (fun x : H3ModPt => x.2 ^ s * f x)
          (qt.2 ^ s • fderiv ℂ f qt +
            f qt • ((ContinuousLinearMap.toSpanSingleton ℂ ((s : ℂ) * qt.2 ^ (s - 1))).comp
              (ContinuousLinearMap.snd ℂ H3ModQ ℂ))) qt :=
        htz.mul (hf qt hqt).differentiableAt.hasFDerivAt
      change qt.2 ^ s * fderiv ℂ f qt (Pi.single k 1, 0) =
        fderiv ℂ (fun x : H3ModPt => x.2 ^ s * f x) qt (Pi.single k 1, 0)
      rw [hmul.fderiv]
      simp
    have hpow_ana : AnalyticOnNhd ℂ (fun qt : H3ModPt => qt.2 ^ s * f qt) W := fun qt hqt =>
      ((ContinuousLinearMap.snd ℂ H3ModQ ℂ).analyticAt qt).zpow (ht qt hqt) |>.mul (hf qt hqt)
    intro qt hqt
    rw [h4b2_iter_congr (fun _ _ e => h4b2_h3WeylZ_congr hOpen e) h _ _ hpow_comm hqt]
    exact h4b2_iter_comm (fun _ _ e => h4b2_h3WeylZ_congr hOpen e) (fun _ ha => h4b2_h3WeylZ_ana ht ha)
      (fun _ _ e => h4b2_h3ModDq_congr hOpen k e) (fun _ ha => h4b2_h3ModDq_ana k ha)
      (fun _ ha => h4b2_h3WeylZ_h3ModDq_comm hOpen ht k ha) h _ hpow_ana hqt
  have hiter_k : ∀ k : Fin 2, ∀ n : ℕ, ∀ f : H3ModPt → ℂ, AnalyticOnNhd ℂ f W →
      Set.EqOn (h3WeylZ^[h] (fun qt => qt.2 ^ s * (h3ModDq k)^[n] f qt))
        ((h3ModDq k)^[n] (h3WeylZ^[h] (fun qt => qt.2 ^ s * f qt))) W := fun k n => by
    induction n with
    | zero => intro f _ _ _; rfl
    | succ n ih =>
      intro f hf qt hqt
      simp only [Function.iterate_succ_apply']
      have hfn := h4b2_iter_ana (fun _ ha => h4b2_h3ModDq_ana k ha) n f hf
      rw [hstep k _ hfn hqt]
      exact h4b2_h3ModDq_congr hOpen k (ih f hf) hqt
  intro qt hqt
  have hu0 := h4b2_iter_ana (fun _ ha => h4b2_h3ModDq_ana 0 ha) (β 0) u hu
  rw [h3ModIterQ, hiter_k 1 (β 1) _ hu0 hqt]
  exact h4b2_iter_congr (fun _ _ e => h4b2_h3ModDq_congr hOpen 1 e) (β 1) _ _
    (hiter_k 0 (β 0) u hu) hqt

private lemma h4b2_sum2_step (b : ℕ) (F : ℕ → ℕ → ℂ) :
    ((b + 1 : ℕ) : ℂ) * ∑ b0 ∈ Finset.range (b + 2),
        ((b0.factorial * (b + 1 - b0).factorial : ℂ))⁻¹ * F b0 (b + 1 - b0) =
      (∑ b0 ∈ Finset.range (b + 1),
        ((b0.factorial * (b - b0).factorial : ℂ))⁻¹ * F (b0 + 1) (b - b0)) +
      (∑ b0 ∈ Finset.range (b + 1),
        ((b0.factorial * (b - b0).factorial : ℂ))⁻¹ * F b0 (b - b0 + 1)) := by
  have hfact_inv : ∀ n : ℕ, ((n + 1 : ℕ) : ℂ) * (((n + 1).factorial : ℂ))⁻¹ =
      ((n.factorial : ℂ))⁻¹ := fun n => by
    have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    field_simp [h1, h2]
  have hsplit : ((b + 1 : ℕ) : ℂ) * ∑ b0 ∈ Finset.range (b + 2),
        ((b0.factorial * (b + 1 - b0).factorial : ℂ))⁻¹ * F b0 (b + 1 - b0) =
      (∑ b0 ∈ Finset.range (b + 2),
        (b0 : ℂ) * (((b0.factorial * (b + 1 - b0).factorial : ℂ))⁻¹ * F b0 (b + 1 - b0))) +
      (∑ b0 ∈ Finset.range (b + 2),
        ((b + 1 - b0 : ℕ) : ℂ) *
          (((b0.factorial * (b + 1 - b0).factorial : ℂ))⁻¹ * F b0 (b + 1 - b0))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b0 hb0 => ?_
    have hle : b0 ≤ b + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb0)
    have hnat : b0 + (b + 1 - b0) = b + 1 := by omega
    have hc : ((b + 1 : ℕ) : ℂ) = (b0 : ℂ) + ((b + 1 - b0 : ℕ) : ℂ) := by exact_mod_cast hnat.symm
    rw [hc]; ring
  rw [hsplit]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsub : b + 1 - (a + 1) = b - a := by omega
    rw [hsub, mul_inv]
    have hre : ((a + 1 : ℕ) : ℂ) *
        ((((a + 1).factorial : ℂ))⁻¹ * (((b - a).factorial : ℂ))⁻¹ * F (a + 1) (b - a)) =
        (((a + 1 : ℕ) : ℂ) * (((a + 1).factorial : ℂ))⁻¹) * (((b - a).factorial : ℂ))⁻¹ *
          F (a + 1) (b - a) := by ring
    rw [hre, hfact_inv a, mul_inv]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hale : a ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hsub : b + 1 - a = (b - a) + 1 := by omega
    rw [hsub, mul_inv]
    have hre : (((b - a) + 1 : ℕ) : ℂ) *
        (((a.factorial : ℂ))⁻¹ * ((((b - a) + 1).factorial : ℂ))⁻¹ * F a (b - a + 1)) =
        ((a.factorial : ℂ))⁻¹ *
          ((((b - a) + 1 : ℕ) : ℂ) * ((((b - a) + 1).factorial : ℂ))⁻¹) * F a (b - a + 1) := by ring
    rw [hre, hfact_inv (b - a), mul_inv]

private def h4b2ModBidiffPow :
    ℕ → (F1PhasePt → ℂ) → (H3ModPt → ℂ) → F1PhasePt → H3ModPt → ℂ
  | 0, u, g => fun w qt => u w * g qt
  | b + 1, u, g => fun w qt =>
      ∑ k : Fin 2, h4b2ModBidiffPow b (f1DP k.succ u) (h3ModDq k g) w qt

private lemma h4b2ModBidiffPow_congr {U : Set F1PhasePt} {W : Set H3ModPt}
    (hOU : IsOpen U) (hOW : IsOpen W) :
    ∀ (b : ℕ) {u1 u2 : F1PhasePt → ℂ} {g1 g2 : H3ModPt → ℂ},
      Set.EqOn u1 u2 U → Set.EqOn g1 g2 W →
      ∀ w ∈ U, ∀ qt ∈ W, h4b2ModBidiffPow b u1 g1 w qt = h4b2ModBidiffPow b u2 g2 w qt
  | 0, _, _, _, _, hu, hg, w, hw, qt, hqt => by simp only [h4b2ModBidiffPow, hu hw, hg hqt]
  | b + 1, _, _, _, _, hu, hg, w, hw, qt, hqt => by
      simp only [h4b2ModBidiffPow]
      exact Finset.sum_congr rfl fun k _ =>
        h4b2ModBidiffPow_congr hOU hOW b (h4b2_f1DP_congr hOU k.succ hu)
          (h4b2_h3ModDq_congr hOW k hg) w hw qt hqt

private lemma h4b2ModBidiffPow_add_left {U : Set F1PhasePt} {W : Set H3ModPt}
    (hOU : IsOpen U) (hOW : IsOpen W) :
    ∀ (b : ℕ) {u1 u2 : F1PhasePt → ℂ} {g : H3ModPt → ℂ},
      AnalyticOnNhd ℂ u1 U → AnalyticOnNhd ℂ u2 U → AnalyticOnNhd ℂ g W →
      ∀ w ∈ U, ∀ qt ∈ W,
        h4b2ModBidiffPow b (fun z => u1 z + u2 z) g w qt =
          h4b2ModBidiffPow b u1 g w qt + h4b2ModBidiffPow b u2 g w qt
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp only [h4b2ModBidiffPow]; ring
  | b + 1, u1, u2, g, hu1, hu2, hg, w, hw, qt, hqt => by
      simp only [h4b2ModBidiffPow, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h4b2ModBidiffPow_congr hOU hOW b (h4b2_f1DP_add k.succ hu1 hu2) (fun _ _ => rfl) w hw qt hqt]
      exact h4b2ModBidiffPow_add_left hOU hOW b (h4b2_f1DP_ana k.succ hu1)
        (h4b2_f1DP_ana k.succ hu2) (h4b2_h3ModDq_ana k hg) w hw qt hqt

private lemma h4b2ModBidiffPow_add_right {U : Set F1PhasePt} {W : Set H3ModPt}
    (hOU : IsOpen U) (hOW : IsOpen W) :
    ∀ (b : ℕ) {u : F1PhasePt → ℂ} {g1 g2 : H3ModPt → ℂ},
      AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ g1 W → AnalyticOnNhd ℂ g2 W →
      ∀ w ∈ U, ∀ qt ∈ W,
        h4b2ModBidiffPow b u (fun z => g1 z + g2 z) w qt =
          h4b2ModBidiffPow b u g1 w qt + h4b2ModBidiffPow b u g2 w qt
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp only [h4b2ModBidiffPow]; ring
  | b + 1, u, g1, g2, hu, hg1, hg2, w, hw, qt, hqt => by
      simp only [h4b2ModBidiffPow, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h4b2ModBidiffPow_congr hOU hOW b (fun _ _ => rfl) (h4b2_h3ModDq_add k hg1 hg2) w hw qt hqt]
      exact h4b2ModBidiffPow_add_right hOU hOW b (h4b2_f1DP_ana k.succ hu)
        (h4b2_h3ModDq_ana k hg1) (h4b2_h3ModDq_ana k hg2) w hw qt hqt

private lemma h4b2ModBidiffPow_smul_left {U : Set F1PhasePt} {W : Set H3ModPt}
    (hOU : IsOpen U) (hOW : IsOpen W) :
    ∀ (b : ℕ) (c : ℂ) {u : F1PhasePt → ℂ} {g : H3ModPt → ℂ},
      AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ g W →
      ∀ w ∈ U, ∀ qt ∈ W,
        h4b2ModBidiffPow b (fun z => c * u z) g w qt = c * h4b2ModBidiffPow b u g w qt
  | 0, _, _, _, _, _, _, _, _, _ => by simp only [h4b2ModBidiffPow]; ring
  | b + 1, c, u, g, hu, hg, w, hw, qt, hqt => by
      simp only [h4b2ModBidiffPow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h4b2ModBidiffPow_congr hOU hOW b (h4b2_f1DP_smul k.succ c hu) (fun _ _ => rfl) w hw qt hqt]
      exact h4b2ModBidiffPow_smul_left hOU hOW b c (h4b2_f1DP_ana k.succ hu)
        (h4b2_h3ModDq_ana k hg) w hw qt hqt

private lemma h4b2ModBidiffPow_smul_right {U : Set F1PhasePt} {W : Set H3ModPt}
    (hOU : IsOpen U) (hOW : IsOpen W) :
    ∀ (b : ℕ) (c : ℂ) {u : F1PhasePt → ℂ} {g : H3ModPt → ℂ},
      AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ g W →
      ∀ w ∈ U, ∀ qt ∈ W,
        h4b2ModBidiffPow b u (fun z => c * g z) w qt = c * h4b2ModBidiffPow b u g w qt
  | 0, _, _, _, _, _, _, _, _, _ => by simp only [h4b2ModBidiffPow]; ring
  | b + 1, c, u, g, hu, hg, w, hw, qt, hqt => by
      simp only [h4b2ModBidiffPow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h4b2ModBidiffPow_congr hOU hOW b (fun _ _ => rfl) (h4b2_h3ModDq_smul k c hg) w hw qt hqt]
      exact h4b2ModBidiffPow_smul_right hOU hOW b c (h4b2_f1DP_ana k.succ hu)
        (h4b2_h3ModDq_ana k hg) w hw qt hqt

private lemma h4b2ModBidiffPow_eq_fact_sum {U : Set F1PhasePt} {W : Set H3ModPt}
    (hOU : IsOpen U) (hOW : IsOpen W) :
    ∀ (b : ℕ) {u : F1PhasePt → ℂ} {g : H3ModPt → ℂ},
      AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ g W →
      ∀ w ∈ U, ∀ qt ∈ W,
        h4b2ModBidiffPow b u g w qt =
          (b.factorial : ℂ) *
            ∑ b0 ∈ Finset.range (b + 1),
              ((b0.factorial * (b - b0).factorial : ℂ))⁻¹ *
                ((f1DP 1)^[b0] ((f1DP 2)^[b - b0] u) w * h3ModIterQ ![b0, b - b0] g qt)
  | 0, u, g, _, _, w, _, qt, _ => by
      simp [h4b2ModBidiffPow, h3ModIterQ]
  | b + 1, u, g, hu, hg, w, hw, qt, hqt => by
      simp only [h4b2ModBidiffPow, Fin.sum_univ_two]
      have h0 : h4b2ModBidiffPow b (f1DP 1 u) (h3ModDq 0 g) w qt =
          (b.factorial : ℂ) * ∑ b0 ∈ Finset.range (b + 1),
            ((b0.factorial * (b - b0).factorial : ℂ))⁻¹ *
              ((f1DP 1)^[b0 + 1] ((f1DP 2)^[b - b0] u) w * h3ModIterQ ![b0 + 1, b - b0] g qt) := by
        rw [h4b2ModBidiffPow_eq_fact_sum hOU hOW b (h4b2_f1DP_ana 1 hu) (h4b2_h3ModDq_ana 0 hg) w hw qt hqt]
        congr 1
        refine Finset.sum_congr rfl fun b0 _ => ?_
        congr 1
        have hdp : (f1DP 1)^[b0] ((f1DP 2)^[b - b0] (f1DP 1 u)) w =
            (f1DP 1)^[b0 + 1] ((f1DP 2)^[b - b0] u) w := by
          have hc := h4b2_iter_comm (fun _ _ e => h4b2_f1DP_congr hOU 2 e)
            (fun _ ha => h4b2_f1DP_ana 2 ha)
            (fun _ _ e => h4b2_f1DP_congr hOU 1 e) (fun _ ha => h4b2_f1DP_ana 1 ha)
            (fun f hf z hz => h4b2_f1DP_comm 2 1 hf hz) (b - b0) u hu
          have hiter := h4b2_iter_congr (fun _ _ e => h4b2_f1DP_congr hOU 1 e) b0 _ _ hc hw
          simpa only [Function.iterate_succ_apply] using hiter
        have hdq : h3ModIterQ ![b0, b - b0] (h3ModDq 0 g) qt =
            h3ModIterQ ![b0 + 1, b - b0] g qt := by
          have hv : (![b0, b - b0] : Fin 2 → ℕ) + Pi.single 0 1 = ![b0 + 1, b - b0] := by
            funext i; fin_cases i <;> simp
          rw [h4b2_h3ModIterQ_succ_single hOW _ 0 hg hqt, hv]
        rw [hdp, hdq]
      have h1 : h4b2ModBidiffPow b (f1DP 2 u) (h3ModDq 1 g) w qt =
          (b.factorial : ℂ) * ∑ b0 ∈ Finset.range (b + 1),
            ((b0.factorial * (b - b0).factorial : ℂ))⁻¹ *
              ((f1DP 1)^[b0] ((f1DP 2)^[b - b0 + 1] u) w * h3ModIterQ ![b0, b - b0 + 1] g qt) := by
        rw [h4b2ModBidiffPow_eq_fact_sum hOU hOW b (h4b2_f1DP_ana 2 hu) (h4b2_h3ModDq_ana 1 hg) w hw qt hqt]
        congr 1
        refine Finset.sum_congr rfl fun b0 _ => ?_
        congr 1
        have hdp : (f1DP 1)^[b0] ((f1DP 2)^[b - b0] (f1DP 2 u)) w =
            (f1DP 1)^[b0] ((f1DP 2)^[b - b0 + 1] u) w := by
          simp only [Function.iterate_succ_apply]
        have hdq : h3ModIterQ ![b0, b - b0] (h3ModDq 1 g) qt =
            h3ModIterQ ![b0, b - b0 + 1] g qt := by
          have hv : (![b0, b - b0] : Fin 2 → ℕ) + Pi.single 1 1 = ![b0, b - b0 + 1] := by
            funext i; fin_cases i <;> simp
          rw [h4b2_h3ModIterQ_succ_single hOW _ 1 hg hqt, hv]
        rw [hdp, hdq]
      change h4b2ModBidiffPow b (f1DP 1 u) (h3ModDq 0 g) w qt +
        h4b2ModBidiffPow b (f1DP 2 u) (h3ModDq 1 g) w qt = _
      rw [h0, h1, ← mul_add, ← h4b2_sum2_step b
        (fun a0 a1 => (f1DP 1)^[a0] ((f1DP 2)^[a1] u) w * h3ModIterQ ![a0, a1] g qt)]
      rw [Nat.factorial_succ, Nat.cast_mul]; ring

private def h4b2LinModCLM (A : Matrix (Fin 2) (Fin 2) ℂ) (lam0 : ℂ) : H3ModPt →L[ℂ] H3ModPt :=
  ({ toFun := fun qt => (A.mulVec qt.1, lam0 * qt.2)
     map_add' := fun x y => by
       apply Prod.ext
       · exact Matrix.mulVec_add A x.1 y.1
       · simp only [Prod.snd_add]; ring
     map_smul' := fun c x => by
       apply Prod.ext
       · exact Matrix.mulVec_smul A c x.1
       · simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring } :
    H3ModPt →ₗ[ℂ] H3ModPt).toContinuousLinearMap

private lemma h4b2_h3ModDq_comp_lin {A : Matrix (Fin 2) (Fin 2) ℂ} {lam0 : ℂ}
    {W_src W_tgt : Set H3ModPt}
    (hMaps : Set.MapsTo (fun qt : H3ModPt => (A.mulVec qt.1, lam0 * qt.2)) W_tgt W_src)
    {g : H3ModPt → ℂ} (hg : AnalyticOnNhd ℂ g W_src) (k : Fin 2) :
    Set.EqOn (h3ModDq k (fun qt => g (A.mulVec qt.1, lam0 * qt.2)))
      (fun qt => ∑ j : Fin 2, A j k * h3ModDq j g (A.mulVec qt.1, lam0 * qt.2)) W_tgt := by
  intro qt hqt
  have hcomp : HasFDerivAt (fun x : H3ModPt => g (A.mulVec x.1, lam0 * x.2))
      ((fderiv ℂ g (A.mulVec qt.1, lam0 * qt.2)).comp (h4b2LinModCLM A lam0)) qt :=
    (hg _ (hMaps hqt)).differentiableAt.hasFDerivAt.comp qt (h4b2LinModCLM A lam0).hasFDerivAt
  have hvec : h4b2LinModCLM A lam0 (Pi.single k 1, 0) =
      ∑ j : Fin 2, A j k • ((Pi.single j (1 : ℂ), (0 : ℂ)) : H3ModPt) := by
    apply Prod.ext
    · funext i
      fin_cases i <;> simp [h4b2LinModCLM, Fin.sum_univ_two]
    · simp [h4b2LinModCLM]
  simp only [h3ModDq, hcomp.fderiv, ContinuousLinearMap.comp_apply, hvec, map_sum, map_smul,
    smul_eq_mul]

private lemma h4b2_f1DP_succ_comp_blockM {A : Matrix (Fin 2) (Fin 2) ℂ} {lam0 : ℂ}
    (hA : A.det ≠ 0) (hlam : lam0 ≠ 0)
    {U_src U_tgt : Set F1PhasePt}
    (hMaps : Set.MapsTo (h4LinearBasePhase
      (Matrix.of ![![lam0⁻¹, 0, 0], ![0, A 0 0, A 0 1], ![0, A 1 0, A 1 1]])) U_tgt U_src)
    {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U_src) (k : Fin 2) :
    let M : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![lam0⁻¹, 0, 0], ![0, A 0 0, A 0 1], ![0, A 1 0, A 1 1]]
    Set.EqOn (f1DP k.succ (fun w => u (h4LinearBasePhase M w)))
      (fun w => ∑ j : Fin 2, A⁻¹ k j * f1DP j.succ u (h4LinearBasePhase M w)) U_tgt := by
  intro M q hq
  rw [h4b2_f1DP_comp_lin hMaps hu k.succ hq]
  have hMinv := (h4b2_blockM_det_inv A lam0 hA hlam).2.2.2
  dsimp only
  rw [hMinv, Fin.sum_univ_three, Fin.sum_univ_two]
  fin_cases k <;> simp [M]

private lemma h4b2ModBidiffPow_comp_blockM {A : Matrix (Fin 2) (Fin 2) ℂ} {lam0 : ℂ}
    (hA : A.det ≠ 0) (hlam : lam0 ≠ 0)
    {U_src U_tgt : Set F1PhasePt} {W_src W_tgt : Set H3ModPt}
    (hOUt : IsOpen U_tgt) (hOWt : IsOpen W_tgt)
    (hMapsU : Set.MapsTo (h4LinearBasePhase
      (Matrix.of ![![lam0⁻¹, 0, 0], ![0, A 0 0, A 0 1], ![0, A 1 0, A 1 1]])) U_tgt U_src)
    (hMapsW : Set.MapsTo (fun qt : H3ModPt => (A.mulVec qt.1, lam0 * qt.2)) W_tgt W_src) :
    let M : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![lam0⁻¹, 0, 0], ![0, A 0 0, A 0 1], ![0, A 1 0, A 1 1]]
    ∀ (b : ℕ) {u : F1PhasePt → ℂ} {g : H3ModPt → ℂ},
      AnalyticOnNhd ℂ u U_src → AnalyticOnNhd ℂ g W_src →
      ∀ w ∈ U_tgt, ∀ qt ∈ W_tgt,
        h4b2ModBidiffPow b (fun z => u (h4LinearBasePhase M z))
          (fun x => g (A.mulVec x.1, lam0 * x.2)) w qt =
          h4b2ModBidiffPow b u g (h4LinearBasePhase M w) (A.mulVec qt.1, lam0 * qt.2) := by
  intro M b
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)
  induction b with
  | zero => intro _ _ _ _ _ _ _ _; rfl
  | succ b ih =>
    intro u g hu hg w hw qt hqt
    simp only [h4b2ModBidiffPow]
    have hterm : ∀ k : Fin 2,
        h4b2ModBidiffPow b (f1DP k.succ (fun z => u (h4LinearBasePhase M z)))
          (h3ModDq k (fun x => g (A.mulVec x.1, lam0 * x.2))) w qt =
        ∑ j : Fin 2, ∑ l : Fin 2, (A l k * A⁻¹ k j) *
          h4b2ModBidiffPow b (f1DP j.succ u) (h3ModDq l g)
            (h4LinearBasePhase M w) (A.mulVec qt.1, lam0 * qt.2) := fun k => by
      rw [h4b2ModBidiffPow_congr hOUt hOWt b (h4b2_f1DP_succ_comp_blockM hA hlam hMapsU hu k)
        (h4b2_h3ModDq_comp_lin hMapsW hg k) w hw qt hqt]
      have hu_j : ∀ j : Fin 2, AnalyticOnNhd ℂ
          (fun z => A⁻¹ k j * f1DP j.succ u (h4LinearBasePhase M z)) U_tgt := fun j z hz =>
        analyticAt_const.mul (h4b2_analytic_comp_lin hMapsU (h4b2_f1DP_ana j.succ hu) z hz)
      have hg_l : ∀ l : Fin 2, AnalyticOnNhd ℂ
          (fun x => A l k * h3ModDq l g (A.mulVec x.1, lam0 * x.2)) W_tgt := fun l x hx =>
        analyticAt_const.mul
          (AnalyticAt.comp (g := h3ModDq l g) (f := fun y : H3ModPt => (A.mulVec y.1, lam0 * y.2))
            (h4b2_h3ModDq_ana l hg _ (hMapsW hx)) ((h4b2LinModCLM A lam0).analyticAt x))
      have hg_sum : AnalyticOnNhd ℂ
          (fun x => ∑ l : Fin 2, A l k * h3ModDq l g (A.mulVec x.1, lam0 * x.2)) W_tgt :=
        fun x hx => by
          simpa using Finset.analyticAt_fun_sum Finset.univ (fun l _ => hg_l l x hx)
      have hsumL : (fun z => ∑ j : Fin 2, A⁻¹ k j * f1DP j.succ u (h4LinearBasePhase M z)) =
          fun z => (A⁻¹ k 0 * f1DP (0 : Fin 2).succ u (h4LinearBasePhase M z)) +
            (A⁻¹ k 1 * f1DP (1 : Fin 2).succ u (h4LinearBasePhase M z)) := by
        funext z; exact Fin.sum_univ_two _
      have hsumR : (fun x : H3ModPt => ∑ l : Fin 2, A l k * h3ModDq l g (A.mulVec x.1, lam0 * x.2)) =
          fun x : H3ModPt => (A 0 k * h3ModDq 0 g (A.mulVec x.1, lam0 * x.2)) +
            (A 1 k * h3ModDq 1 g (A.mulVec x.1, lam0 * x.2)) := by
        funext x; exact Fin.sum_univ_two _
      rw [hsumL, h4b2ModBidiffPow_add_left hOUt hOWt b (hu_j 0) (hu_j 1) hg_sum w hw qt hqt]
      rw [hsumR,
        h4b2ModBidiffPow_add_right hOUt hOWt b (hu_j 0) (hg_l 0) (hg_l 1) w hw qt hqt,
        h4b2ModBidiffPow_add_right hOUt hOWt b (hu_j 1) (hg_l 0) (hg_l 1) w hw qt hqt]
      have hcell : ∀ j l : Fin 2,
          h4b2ModBidiffPow b (fun z => A⁻¹ k j * f1DP j.succ u (h4LinearBasePhase M z))
            (fun x => A l k * h3ModDq l g (A.mulVec x.1, lam0 * x.2)) w qt =
          (A l k * A⁻¹ k j) *
            h4b2ModBidiffPow b (f1DP j.succ u) (h3ModDq l g)
              (h4LinearBasePhase M w) (A.mulVec qt.1, lam0 * qt.2) := fun j l => by
        have hgl_ana : AnalyticOnNhd ℂ
            (fun x : H3ModPt => h3ModDq l g (A.mulVec x.1, lam0 * x.2)) W_tgt := fun x hx =>
          AnalyticAt.comp (g := h3ModDq l g) (f := fun y : H3ModPt => (A.mulVec y.1, lam0 * y.2))
            (h4b2_h3ModDq_ana l hg _ (hMapsW hx)) ((h4b2LinModCLM A lam0).analyticAt x)
        rw [h4b2ModBidiffPow_smul_left hOUt hOWt b (A⁻¹ k j)
          (h4b2_analytic_comp_lin hMapsU (h4b2_f1DP_ana j.succ hu)) (hg_l l) w hw qt hqt]
        rw [h4b2ModBidiffPow_smul_right hOUt hOWt b (A l k)
          (h4b2_analytic_comp_lin hMapsU (h4b2_f1DP_ana j.succ hu)) hgl_ana w hw qt hqt]
        rw [ih (h4b2_f1DP_ana j.succ hu) (h4b2_h3ModDq_ana l hg) w hw qt hqt]
        ring
      simp only [Fin.sum_univ_two, hcell]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    trans ∑ j : Fin 2, ∑ l : Fin 2, (∑ k : Fin 2, A l k * A⁻¹ k j) *
        h4b2ModBidiffPow b (f1DP j.succ u) (h3ModDq l g)
          (h4LinearBasePhase M w) (A.mulVec qt.1, lam0 * qt.2)
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hkr : ∀ l : Fin 2, (∑ k : Fin 2, A l k * A⁻¹ k j) = if l = j then 1 else 0 := fun l => by
        have := congrFun (congrFun hAA l) j
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      simp [hkr]

private lemma h4b2_f1DY0_iter_comp_blockM {A : Matrix (Fin 2) (Fin 2) ℂ} {lam0 : ℂ}
    {U_src U_tgt : Set F1PhasePt} (hOUt : IsOpen U_tgt)
    (hMapsU : Set.MapsTo (h4LinearBasePhase
      (Matrix.of ![![lam0⁻¹, 0, 0], ![0, A 0 0, A 0 1], ![0, A 1 0, A 1 1]])) U_tgt U_src) :
    let M : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![lam0⁻¹, 0, 0], ![0, A 0 0, A 0 1], ![0, A 1 0, A 1 1]]
    ∀ (h : ℕ) {u : F1PhasePt → ℂ}, AnalyticOnNhd ℂ u U_src →
      Set.EqOn ((f1DY 0)^[h] (fun w => u (h4LinearBasePhase M w)))
        (fun w => (lam0⁻¹) ^ h * ((f1DY 0)^[h] u) (h4LinearBasePhase M w)) U_tgt := by
  intro M h
  induction h with
  | zero => intro _ _ _ _; simp
  | succ h ih =>
    intro u hu q hq
    have hstep : Set.EqOn (f1DY 0 (fun w => u (h4LinearBasePhase M w)))
        (fun w => lam0⁻¹ * f1DY 0 u (h4LinearBasePhase M w)) U_tgt := fun w hw => by
      rw [h4b2_f1DY_comp_lin hMapsU hu 0 hw]
      dsimp only
      rw [Fin.sum_univ_three]
      simp [M]
    simp only [Function.iterate_succ_apply]
    rw [h4b2_iter_congr (fun _ _ e => h4b2_f1DY_congr hOUt 0 e) h _ _ hstep hq]
    have hsmul : ∀ n : ℕ, ∀ f : F1PhasePt → ℂ, AnalyticOnNhd ℂ f U_tgt →
        Set.EqOn ((f1DY 0)^[n] (fun w => lam0⁻¹ * f w))
          (fun w => lam0⁻¹ * (f1DY 0)^[n] f w) U_tgt := fun n => by
      induction n with
      | zero => intro _ _ _ _; rfl
      | succ n ihn =>
        intro f hf z hz
        simp only [Function.iterate_succ_apply]
        rw [h4b2_iter_congr (fun _ _ e => h4b2_f1DY_congr hOUt 0 e) n _ _ (h4b2_f1DY_smul 0 lam0⁻¹ hf) hz]
        exact ihn _ (h4b2_f1DY_ana 0 hf) hz
    rw [hsmul h _ (h4b2_analytic_comp_lin hMapsU (h4b2_f1DY_ana 0 hu)) hq]
    dsimp only
    rw [ih (h4b2_f1DY_ana 0 hu) hq]
    ring

private lemma h4b2_h3WeylZ_iter_comp_lin {A : Matrix (Fin 2) (Fin 2) ℂ} {lam0 : ℂ}
    (hlam : lam0 ≠ 0) {W_src W_tgt : Set H3ModPt} (hOWt : IsOpen W_tgt)
    (ht_src : ∀ qt ∈ W_src, qt.2 ≠ 0) (ht_tgt : ∀ qt ∈ W_tgt, qt.2 ≠ 0)
    (hMapsW : Set.MapsTo (fun qt : H3ModPt => (A.mulVec qt.1, lam0 * qt.2)) W_tgt W_src) :
    ∀ (h : ℕ) {g : H3ModPt → ℂ}, AnalyticOnNhd ℂ g W_src →
      Set.EqOn (h3WeylZ^[h] (fun qt => g (A.mulVec qt.1, lam0 * qt.2)))
        (fun qt => lam0 ^ h * (h3WeylZ^[h] g) (A.mulVec qt.1, lam0 * qt.2)) W_tgt := by
  have h1 : ∀ g : H3ModPt → ℂ, AnalyticOnNhd ℂ g W_src →
      Set.EqOn (h3WeylZ (fun qt => g (A.mulVec qt.1, lam0 * qt.2)))
        (fun qt => lam0 * h3WeylZ g (A.mulVec qt.1, lam0 * qt.2)) W_tgt := fun g hg qt hqt => by
    have hcomp : HasFDerivAt (fun x : H3ModPt => g (A.mulVec x.1, lam0 * x.2))
        ((fderiv ℂ g (A.mulVec qt.1, lam0 * qt.2)).comp (h4b2LinModCLM A lam0)) qt :=
      (hg _ (hMapsW hqt)).differentiableAt.hasFDerivAt.comp qt (h4b2LinModCLM A lam0).hasFDerivAt
    have hvec : h4b2LinModCLM A lam0 (0, 1) = lam0 • ((0 : H3ModQ), (1 : ℂ)) := by
      apply Prod.ext <;> simp [h4b2LinModCLM]
    have hdt : h3ModDt (fun x => g (A.mulVec x.1, lam0 * x.2)) qt =
        lam0 * h3ModDt g (A.mulVec qt.1, lam0 * qt.2) := by
      simp only [h3ModDt, hcomp.fderiv, ContinuousLinearMap.comp_apply, hvec, map_smul, smul_eq_mul]
    simp only [h3WeylZ, hdt]
    field_simp [hlam, ht_tgt qt hqt]
  have hsmul : ∀ n : ℕ, ∀ c : ℂ, ∀ f : H3ModPt → ℂ, AnalyticOnNhd ℂ f W_tgt →
      Set.EqOn (h3WeylZ^[n] (fun qt => c * f qt)) (fun qt => c * h3WeylZ^[n] f qt) W_tgt := by
    intro n c
    induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ihn =>
      intro f hf qt hqt
      simp only [Function.iterate_succ_apply]
      have hstep : Set.EqOn (h3WeylZ (fun x => c * f x)) (fun x => c * h3WeylZ f x) W_tgt :=
        fun x hx => by
          have hdt : h3ModDt (fun y => c * f y) x = c * h3ModDt f x := by
            simp only [h3ModDt]
            rw [((hf x hx).differentiableAt.hasFDerivAt.const_mul c).fderiv]
            rfl
          simp only [h3WeylZ, hdt]; ring
      rw [h4b2_iter_congr (fun _ _ e => h4b2_h3WeylZ_congr hOWt e) n _ _ hstep hqt]
      exact ihn _ (h4b2_h3WeylZ_ana ht_tgt hf) hqt
  intro h
  induction h with
  | zero => intro _ _ _ _; simp
  | succ h ih =>
    intro g hg qt hqt
    simp only [Function.iterate_succ_apply]
    rw [h4b2_iter_congr (fun _ _ e => h4b2_h3WeylZ_congr hOWt e) h _ _ (h1 g hg) hqt]
    have hg1 : AnalyticOnNhd ℂ (h3WeylZ g) W_src := h4b2_h3WeylZ_ana ht_src hg
    have hg1_comp : AnalyticOnNhd ℂ (fun x : H3ModPt => h3WeylZ g (A.mulVec x.1, lam0 * x.2)) W_tgt :=
      fun x hx => AnalyticAt.comp (g := h3WeylZ g) (f := fun y : H3ModPt => (A.mulVec y.1, lam0 * y.2))
        (hg1 _ (hMapsW hx)) ((h4b2LinModCLM A lam0).analyticAt x)
    rw [hsmul h lam0 _ hg1_comp hqt]
    dsimp only
    rw [ih hg1 hqt]
    ring

private lemma h4b2_f1DY_homog {U : Set F1PhasePt} (hOpen : IsOpen U) (hConic : f1IsConic U)
    (i : Fin 3) (d : ℤ) {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) (hh : f1IsHomog d U u) :
    f1IsHomog d U (f1DY i u) := by
  intro q hq c hc
  let Sc : F1PhasePt →L[ℂ] F1PhasePt :=
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod
      (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  have hEq : (fun w => u (Sc w)) =ᶠ[𝓝 q] (fun w => c ^ d * u w) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOpen.mem_nhds hq, fun w hw => hh w hw c hc⟩
  have h1 : HasFDerivAt (fun w => u (Sc w)) ((fderiv ℂ u (Sc q)).comp Sc) q :=
    (hu (Sc q) (hConic q hq c hc)).differentiableAt.hasFDerivAt.comp q Sc.hasFDerivAt
  have h2 : HasFDerivAt (fun w => c ^ d * u w) (c ^ d • fderiv ℂ u q) q :=
    (hu q hq).differentiableAt.hasFDerivAt.const_mul (c ^ d)
  have hfd : (fderiv ℂ u (Sc q)).comp Sc = c ^ d • fderiv ℂ u q := by
    rw [← h1.fderiv, hEq.fderiv_eq, h2.fderiv]
  have hvec : Sc (Pi.single i 1, 0) = (Pi.single i 1, 0) := by
    apply Prod.ext <;> simp [Sc]
  have hap := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (Pi.single i 1, 0)) hfd
  simpa [f1DY, Sc, hvec] using hap

private lemma h4b2_f1DP_homog {U : Set F1PhasePt} (hOpen : IsOpen U) (hConic : f1IsConic U)
    (i : Fin 3) (d : ℤ) {u : F1PhasePt → ℂ} (hu : AnalyticOnNhd ℂ u U) (hh : f1IsHomog d U u) :
    f1IsHomog (d - 1) U (f1DP i u) := by
  intro q hq c hc
  let Sc : F1PhasePt →L[ℂ] F1PhasePt :=
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod
      (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  have hEq : (fun w => u (Sc w)) =ᶠ[𝓝 q] (fun w => c ^ d * u w) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOpen.mem_nhds hq, fun w hw => hh w hw c hc⟩
  have h1 : HasFDerivAt (fun w => u (Sc w)) ((fderiv ℂ u (Sc q)).comp Sc) q :=
    (hu (Sc q) (hConic q hq c hc)).differentiableAt.hasFDerivAt.comp q Sc.hasFDerivAt
  have h2 : HasFDerivAt (fun w => c ^ d * u w) (c ^ d • fderiv ℂ u q) q :=
    (hu q hq).differentiableAt.hasFDerivAt.const_mul (c ^ d)
  have hfd : (fderiv ℂ u (Sc q)).comp Sc = c ^ d • fderiv ℂ u q := by
    rw [← h1.fderiv, hEq.fderiv_eq, h2.fderiv]
  have hvec : Sc (0, Pi.single i 1) = c • ((0 : F1Coord), Pi.single i (1 : ℂ)) := by
    apply Prod.ext <;> simp [Sc]
  have hap := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (0, Pi.single i 1)) hfd
  simp only [ContinuousLinearMap.comp_apply, hvec, map_smul, smul_apply, smul_eq_mul] at hap
  change fderiv ℂ u (q.1, c • q.2) (0, Pi.single i 1) = c ^ (d - 1) * fderiv ℂ u q (0, Pi.single i 1)
  apply mul_left_cancel₀ hc
  calc c * fderiv ℂ u (q.1, c • q.2) (0, Pi.single i 1)
      = c ^ d * fderiv ℂ u q (0, Pi.single i 1) := hap
    _ = c * (c ^ (d - 1) * fderiv ℂ u q (0, Pi.single i 1)) := by
        rw [← mul_assoc, ← zpow_one_add₀ hc, add_sub_cancel]

private lemma h4b2_f1DY_iter_homog {U : Set F1PhasePt} (hOpen : IsOpen U) (hConic : f1IsConic U)
    (i : Fin 3) (d : ℤ) : ∀ (n : ℕ) {u : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ u U → f1IsHomog d U u → f1IsHomog d U ((f1DY i)^[n] u)
  | 0, _, _, hh => hh
  | n + 1, u, hu, hh => by
      simp only [Function.iterate_succ_apply]
      exact h4b2_f1DY_iter_homog hOpen hConic i d n (h4b2_f1DY_ana i hu)
        (h4b2_f1DY_homog hOpen hConic i d hu hh)

private lemma h4b2_f1DP_iter_homog {U : Set F1PhasePt} (hOpen : IsOpen U) (hConic : f1IsConic U)
    (i : Fin 3) : ∀ (n : ℕ) (d : ℤ) {u : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ u U → f1IsHomog d U u → f1IsHomog (d - (n : ℤ)) U ((f1DP i)^[n] u)
  | 0, d, _, _, hh => by simpa using hh
  | n + 1, d, u, hu, hh => by
      simp only [Function.iterate_succ_apply]
      have h1 := h4b2_f1DP_iter_homog hOpen hConic i n (d - 1) (h4b2_f1DP_ana i hu)
        (h4b2_f1DP_homog hOpen hConic i d hu hh)
      have hsub : d - 1 - (n : ℤ) = d - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [hsub] at h1

private lemma h4b2_h3WeylZ_iter_smul {W : Set H3ModPt} (hOW : IsOpen W)
    (ht : ∀ qt ∈ W, qt.2 ≠ 0) (c : ℂ) :
    ∀ (n : ℕ) {f : H3ModPt → ℂ}, AnalyticOnNhd ℂ f W →
      Set.EqOn (h3WeylZ^[n] (fun qt => c * f qt)) (fun qt => c * h3WeylZ^[n] f qt) W
  | 0, _, _ => fun _ _ => rfl
  | n + 1, f, hf => fun qt hqt => by
      simp only [Function.iterate_succ_apply]
      have hstep : Set.EqOn (h3WeylZ (fun x => c * f x)) (fun x => c * h3WeylZ f x) W :=
        fun x hx => by
          have hdt : h3ModDt (fun y => c * f y) x = c * h3ModDt f x := by
            simp only [h3ModDt]
            rw [((hf x hx).differentiableAt.hasFDerivAt.const_mul c).fderiv]
            rfl
          simp only [h3WeylZ, hdt]; ring
      rw [h4b2_iter_congr (fun _ _ e => h4b2_h3WeylZ_congr hOW e) n _ _ hstep hqt]
      exact h4b2_h3WeylZ_iter_smul hOW ht c n (h4b2_h3WeylZ_ana ht hf) hqt

private lemma h4b2_h3Tube_open_conic {V : Set H3ModQ} {rZ rTheta : ℝ} (hOV : IsOpen V) :
    IsOpen (h3Tube V rZ rTheta) ∧ f1IsConic (h3Tube V rZ rTheta) := by
  constructor
  · have hc_q : Continuous h3BaseQ := continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
    have h1 : IsOpen {z : F1PhasePt | z.2 0 ≠ 0} :=
      isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
    have h2 : IsOpen {z : F1PhasePt | h3BaseQ z ∈ V} := hOV.preimage hc_q
    have h3 : IsOpen {z : F1PhasePt | ‖z.1 0‖ < rZ} :=
      isOpen_lt ((continuous_apply 0).comp continuous_fst).norm continuous_const
    have h4 : IsOpen {z : F1PhasePt | z.2 0 ≠ 0 ∧ ‖z.2 1 / z.2 0‖ < rTheta} :=
      isOpen_iff_mem_nhds.mpr fun z ⟨hz0, hz1⟩ => by
        have hc : ContinuousAt (fun w : F1PhasePt => ‖w.2 1 / w.2 0‖) z :=
          (((continuous_apply 1).comp continuous_snd).continuousAt.div
            ((continuous_apply 0).comp continuous_snd).continuousAt hz0).norm
        exact Filter.inter_mem (h1.mem_nhds hz0) (hc.eventually (gt_mem_nhds hz1))
    have h5 : IsOpen {z : F1PhasePt | z.2 0 ≠ 0 ∧ ‖z.2 2 / z.2 0‖ < rTheta} :=
      isOpen_iff_mem_nhds.mpr fun z ⟨hz0, hz2⟩ => by
        have hc : ContinuousAt (fun w : F1PhasePt => ‖w.2 2 / w.2 0‖) z :=
          (((continuous_apply 2).comp continuous_snd).continuousAt.div
            ((continuous_apply 0).comp continuous_snd).continuousAt hz0).norm
        exact Filter.inter_mem (h1.mem_nhds hz0) (hc.eventually (gt_mem_nhds hz2))
    have heq : h3Tube V rZ rTheta =
        {z | z.2 0 ≠ 0} ∩ {z | h3BaseQ z ∈ V} ∩ {z | ‖z.1 0‖ < rZ} ∩
          {z | z.2 0 ≠ 0 ∧ ‖z.2 1 / z.2 0‖ < rTheta} ∩
          {z | z.2 0 ≠ 0 ∧ ‖z.2 2 / z.2 0‖ < rTheta} := by
      ext z; simp only [h3Tube, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [heq]; exact (((h1.inter h2).inter h3).inter h4).inter h5
  · intro z hz c hc
    refine ⟨mul_ne_zero hc hz.1, hz.2.1, hz.2.2.1, ?_, ?_⟩
    · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hz.2.2.2.1
    · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hz.2.2.2.2

private lemma h4b2_part1a :
    ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (lam0 J0 : ℂ),
      A.det ≠ 0 → lam0 ≠ 0 → J0 ≠ 0 →
      let M : Matrix (Fin 3) (Fin 3) ℂ :=
        Matrix.of ![![lam0⁻¹, 0, 0], ![0, A 0 0, A 0 1], ![0, A 1 0, A 1 1]]
      f1IsSheafLocalOpMap f1ConicSector f1ConicSector (h4LinearBaseOp M) (h4LinearBasePhase M) ∧
      ∀ (V_src V_tgt : Set H3ModQ) (rZ rTheta rZ' rTheta' : ℝ),
        IsOpen V_src → IsOpen V_tgt → 0 < rZ → 0 < rTheta → 0 < rZ' → 0 < rTheta' →
        Set.MapsTo (fun q : H3ModQ => A.mulVec q) V_tgt V_src →
        Set.MapsTo (h4LinearBasePhase M) (h3Tube V_tgt rZ rTheta) (h3Tube V_src rZ' rTheta') →
        (∀ d f, h3ModIsAnalytic d (h3ConeDom V_src) f →
          h3ModIsAnalytic d (h3ConeDom V_tgt) (h4LinearModPull A lam0 J0 f)) ∧
        (∀ m d P f, f1ZIsAnalytic m (h3Tube V_src rZ' rTheta') P →
          h3ModIsAnalytic d (h3ConeDom V_src) f →
          h3ModEqOn (h3ConeDom V_tgt)
            (h4LinearModPull A lam0 J0 (h3Act m P f))
            (h3Act m (h4LinearBaseOp M P) (h4LinearModPull A lam0 J0 f))) := by
  intro A lam0 J0 hA hlam _ M
  have hMu := (h4b2_blockM_det_inv A lam0 hA hlam).1
  refine ⟨h4b2_linearBaseOp_sheafLocal M hMu, ?_⟩
  intro V_src V_tgt rZ rTheta rZ' rTheta' hOVs hOVt hrZ hrTh hrZ' hrTh' hMapsQ hMapsU
  have hOWs : IsOpen (h3ConeDom V_src) :=
    (hOVs.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hOWt : IsOpen (h3ConeDom V_tgt) :=
    (hOVt.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hMapsW : Set.MapsTo (fun qt : H3ModPt => (A.mulVec qt.1, lam0 * qt.2))
      (h3ConeDom V_tgt) (h3ConeDom V_src) := fun qt hqt => ⟨hMapsQ hqt.1, mul_ne_zero hlam hqt.2⟩
  have hPullAna : ∀ d f, h3ModIsAnalytic d (h3ConeDom V_src) f →
      h3ModIsAnalytic d (h3ConeDom V_tgt) (h4LinearModPull A lam0 J0 f) := by
    intro d f hf
    refine ⟨hOWt, fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩, fun qt hqt => hqt.2,
      fun r => ⟨?_, ?_⟩, ?_⟩
    · intro qt hqt
      exact analyticAt_const.mul
        (AnalyticAt.comp (g := h3ModPiece f r) (f := fun x : H3ModPt => (A.mulVec x.1, lam0 * x.2))
          ((hf.2.2.2.1 r).1 _ (hMapsW hqt)) ((h4b2LinModCLM A lam0).analyticAt qt))
    · intro qt hqt c hc
      change J0 * h3ModPiece f r (A.mulVec qt.1, lam0 * (c * qt.2)) =
        c ^ (d - (r : ℤ)) * (J0 * h3ModPiece f r (A.mulVec qt.1, lam0 * qt.2))
      have hcomm : lam0 * (c * qt.2) = c * (lam0 * qt.2) := by ring
      rw [hcomm, (hf.2.2.2.1 r).2 _ (hMapsW hqt) c hc]
      ring
    · intro K hK hKsub
      have hKimg : IsCompact ((fun x : H3ModPt => (A.mulVec x.1, lam0 * x.2)) '' K) :=
        hK.image (h4b2LinModCLM A lam0).continuous
      have hKimg_sub : (fun x : H3ModPt => (A.mulVec x.1, lam0 * x.2)) '' K ⊆ h3ConeDom V_src := by
        rintro _ ⟨qt, hqt, rfl⟩; exact hMapsW (hKsub hqt)
      obtain ⟨C, B, hC, hB, hbd⟩ := hf.2.2.2.2 _ hKimg hKimg_sub
      refine ⟨‖J0‖ * C, B, mul_nonneg (norm_nonneg J0) hC, hB, fun r qt hqt => ?_⟩
      change ‖J0 * f r (A.mulVec qt.1) (lam0 * qt.2)‖ ≤ _
      rw [norm_mul, mul_assoc, mul_assoc]
      have hqt_bd := hbd r (A.mulVec qt.1, lam0 * qt.2) ⟨qt, hqt, rfl⟩
      rw [mul_assoc] at hqt_bd
      exact mul_le_mul_of_nonneg_left hqt_bd (norm_nonneg J0)
  refine ⟨hPullAna, ?_⟩
  intro m d P f hP hf r qt hqt
  have hOUs : IsOpen (h3Tube V_src rZ' rTheta') := (h4b2_h3Tube_open_conic hOVs).1
  have hCUs : f1IsConic (h3Tube V_src rZ' rTheta') := (h4b2_h3Tube_open_conic hOVs).2
  have hOUt : IsOpen (h3Tube V_tgt rZ rTheta) := (h4b2_h3Tube_open_conic hOVt).1
  simp only [h4LinearModPull, h3Act, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r0 hr0 => Finset.sum_congr rfl fun l hl =>
    Finset.sum_congr rfl fun h hh => ?_
  set b : ℕ := r - r0 - l - h
  set s : ℤ := m - (l : ℤ) - (b : ℤ)
  have hrange : r + 1 - r0 - l - h = b + 1 := by
    have hr0' := Finset.mem_range.mp hr0
    have hl' := Finset.mem_range.mp hl
    have hh' := Finset.mem_range.mp hh
    omega
  rw [hrange]
  have hs_eq : ∀ b0 ∈ Finset.range (b + 1),
      m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ) = s := fun b0 hb0 => by
    have hb0' := Finset.mem_range.mp hb0
    have : b0 + (r - r0 - l - h - b0) = b := by omega
    rw [this]
  have hu_ana : AnalyticOnNhd ℂ ((f1DY 0)^[h] (f1ZPiece P (m - (l : ℤ)))) (h3Tube V_src rZ' rTheta') :=
    h4b2_iter_ana (fun _ ha => h4b2_f1DY_ana 0 ha) h _ (hP.2.2.2.1 l).1
  have hu_hom : f1IsHomog (m - (l : ℤ)) (h3Tube V_src rZ' rTheta')
      ((f1DY 0)^[h] (f1ZPiece P (m - (l : ℤ)))) :=
    h4b2_f1DY_iter_homog hOUs hCUs 0 (m - (l : ℤ)) h (hP.2.2.2.1 l).1 (hP.2.2.2.1 l).2
  have hfr0_ana : AnalyticOnNhd ℂ (h3ModPiece f r0) (h3ConeDom V_src) := (hf.2.2.2.1 r0).1
  have hfpull_ana : AnalyticOnNhd ℂ (h3ModPiece (h4LinearModPull A lam0 J0 f) r0) (h3ConeDom V_tgt) :=
    ((hPullAna d f hf).2.2.2.1 r0).1
  have hg_src_ana : AnalyticOnNhd ℂ
      (h3WeylZ^[h] (fun x : H3ModPt => x.2 ^ s * h3ModPiece f r0 x)) (h3ConeDom V_src) :=
    h4b2_iter_ana (fun _ ha => h4b2_h3WeylZ_ana (fun x hx => hx.2) ha) h _
      (fun x hx => (((ContinuousLinearMap.snd ℂ H3ModQ ℂ).analyticAt x).zpow hx.2).mul (hfr0_ana x hx))
  have hg_tgt_ana : AnalyticOnNhd ℂ
      (h3WeylZ^[h] (fun x : H3ModPt => x.2 ^ s * h3ModPiece (h4LinearModPull A lam0 J0 f) r0 x))
      (h3ConeDom V_tgt) :=
    h4b2_iter_ana (fun _ ha => h4b2_h3WeylZ_ana (fun x hx => hx.2) ha) h _
      (fun x hx => (((ContinuousLinearMap.snd ℂ H3ModQ ℂ).analyticAt x).zpow hx.2).mul (hfpull_ana x hx))
  have hw_tgt : (![0, qt.1 0, qt.1 1], ![1, 0, 0]) ∈ h3Tube V_tgt rZ rTheta := by
    refine ⟨one_ne_zero, ?_, by simp [hrZ], by simp [hrTh], by simp [hrTh]⟩
    have : h3BaseQ (![0, qt.1 0, qt.1 1], ![1, 0, 0]) = qt.1 := by funext i; fin_cases i <;> rfl
    rw [this]; exact hqt.1
  have hw_src_lam : h4LinearBasePhase M (![0, qt.1 0, qt.1 1], ![1, 0, 0]) =
      (![0, (A.mulVec qt.1) 0, (A.mulVec qt.1) 1], lam0 • (![1, 0, 0] : F1Coord)) := by
    have hMinv : M⁻¹ = Matrix.of ![![lam0, 0, 0], ![0, A⁻¹ 0 0, A⁻¹ 0 1], ![0, A⁻¹ 1 0, A⁻¹ 1 1]] :=
      (h4b2_blockM_det_inv A lam0 hA hlam).2.2.2
    apply Prod.ext
    · funext i; fin_cases i <;>
        (simp [h4LinearBasePhase, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; try ring)
    · funext i; fin_cases i <;>
        simp [h4LinearBasePhase, hMinv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hw_src : (![0, (A.mulVec qt.1) 0, (A.mulVec qt.1) 1], ![1, 0, 0]) ∈
      h3Tube V_src rZ' rTheta' := by
    refine ⟨one_ne_zero, ?_, by simp [hrZ'], by simp [hrTh'], by simp [hrTh']⟩
    have : h3BaseQ (![0, (A.mulVec qt.1) 0, (A.mulVec qt.1) 1], ![1, 0, 0]) = A.mulVec qt.1 := by
      funext i; fin_cases i <;> rfl
    rw [this]; exact hMapsQ hqt.1
  -- Rewrite LHS using h4b2ModBidiffPow at (hw_src, (A.mulVec qt.1, lam0 * qt.2))
  have hLHS : J0 * ∑ b0 ∈ Finset.range (b + 1),
      h3SymTaylorCoeff m P l h ![b0, r - r0 - l - h - b0] (A.mulVec qt.1) *
        (h3WeylZ^[h] (fun x => x.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
          h3ModIterQ ![b0, r - r0 - l - h - b0] (h3ModPiece f r0) x)) (A.mulVec qt.1, lam0 * qt.2) =
      J0 * ((h.factorial : ℂ))⁻¹ * ((b.factorial : ℂ))⁻¹ *
        h4b2ModBidiffPow b ((f1DY 0)^[h] (f1ZPiece P (m - (l : ℤ))))
          (h3WeylZ^[h] (fun x => x.2 ^ s * h3ModPiece f r0 x))
          (![0, (A.mulVec qt.1) 0, (A.mulVec qt.1) 1], ![1, 0, 0])
          (A.mulVec qt.1, lam0 * qt.2) := by
    rw [h4b2ModBidiffPow_eq_fact_sum hOUs hOWs b hu_ana hg_src_ana _ hw_src _ (hMapsW hqt)]
    have hb_ne : (b.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hinv_cancel : J0 * ((h.factorial : ℂ))⁻¹ * ((b.factorial : ℂ))⁻¹ * ((b.factorial : ℂ) *
        ∑ b0 ∈ Finset.range (b + 1), ((b0.factorial * (b - b0).factorial : ℂ))⁻¹ *
          ((f1DP 1)^[b0] ((f1DP 2)^[b - b0] ((f1DY 0)^[h] (f1ZPiece P (m - (l : ℤ)))))
            (![0, (A.mulVec qt.1) 0, (A.mulVec qt.1) 1], ![1, 0, 0]) *
            h3ModIterQ ![b0, b - b0] (h3WeylZ^[h] (fun x => x.2 ^ s * h3ModPiece f r0 x))
              (A.mulVec qt.1, lam0 * qt.2))) =
      J0 * ∑ b0 ∈ Finset.range (b + 1),
        ((h.factorial : ℂ))⁻¹ * ((b0.factorial * (b - b0).factorial : ℂ))⁻¹ *
          ((f1DP 1)^[b0] ((f1DP 2)^[b - b0] ((f1DY 0)^[h] (f1ZPiece P (m - (l : ℤ)))))
            (![0, (A.mulVec qt.1) 0, (A.mulVec qt.1) 1], ![1, 0, 0]) *
            h3ModIterQ ![b0, b - b0] (h3WeylZ^[h] (fun x => x.2 ^ s * h3ModPiece f r0 x))
              (A.mulVec qt.1, lam0 * qt.2)) := by
      rw [← mul_assoc, mul_assoc (J0 * ((h.factorial : ℂ))⁻¹), inv_mul_cancel₀ hb_ne, mul_one,
        mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hinv_cancel]
    congr 1
    refine Finset.sum_congr rfl fun b0 hb0 => ?_
    rw [hs_eq b0 hb0, h4b2_h3WeylZ_iter_tpow_h3ModIterQ hOWs (fun x hx => hx.2) h s _ hfr0_ana
      (hMapsW hqt)]
    have hcomm_dp : (f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b - b0] (f1ZPiece P (m - (l : ℤ)))))
        (![0, (A.mulVec qt.1) 0, (A.mulVec qt.1) 1], ![1, 0, 0]) =
      (f1DP 1)^[b0] ((f1DP 2)^[b - b0] ((f1DY 0)^[h] (f1ZPiece P (m - (l : ℤ)))))
        (![0, (A.mulVec qt.1) 0, (A.mulVec qt.1) 1], ![1, 0, 0]) := by
      have hc2 := h4b2_iter_comm (fun _ _ e => h4b2_f1DY_congr hOUs 0 e) (fun _ ha => h4b2_f1DY_ana 0 ha)
        (fun _ _ e => h4b2_iter_congr (fun _ _ e' => h4b2_f1DP_congr hOUs 2 e') (b - b0) _ _ e)
        (fun _ ha => h4b2_iter_ana (fun _ ha' => h4b2_f1DP_ana 2 ha') (b - b0) _ ha)
        (fun f hf => h4b2_iter_comm (fun _ _ e => h4b2_f1DP_congr hOUs 2 e)
          (fun _ ha => h4b2_f1DP_ana 2 ha)
          (fun _ _ e => h4b2_f1DY_congr hOUs 0 e) (fun _ ha => h4b2_f1DY_ana 0 ha)
          (fun g hg z hz => h4b2_f1DP_f1DY_comm 2 0 hg hz) (b - b0) f hf |>.symm)
        h (f1ZPiece P (m - (l : ℤ))) (hP.2.2.2.1 l).1
      have hu2 := h4b2_iter_ana (fun _ ha => h4b2_f1DP_ana 2 ha) (b - b0) _ (hP.2.2.2.1 l).1
      have hc1 := h4b2_iter_comm (fun _ _ e => h4b2_f1DY_congr hOUs 0 e) (fun _ ha => h4b2_f1DY_ana 0 ha)
        (fun _ _ e => h4b2_iter_congr (fun _ _ e' => h4b2_f1DP_congr hOUs 1 e') b0 _ _ e)
        (fun _ ha => h4b2_iter_ana (fun _ ha' => h4b2_f1DP_ana 1 ha') b0 _ ha)
        (fun f hf => h4b2_iter_comm (fun _ _ e => h4b2_f1DP_congr hOUs 1 e)
          (fun _ ha => h4b2_f1DP_ana 1 ha)
          (fun _ _ e => h4b2_f1DY_congr hOUs 0 e) (fun _ ha => h4b2_f1DY_ana 0 ha)
          (fun g hg z hz => h4b2_f1DP_f1DY_comm 1 0 hg hz) b0 f hf |>.symm)
        h _ hu2
      exact (hc1 hw_src).trans (h4b2_iter_congr (fun _ _ e => h4b2_f1DP_congr hOUs 1 e) b0 _ _ hc2 hw_src)
    simp only [h3SymTaylorCoeff, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (((h.factorial : ℂ) * (b0.factorial : ℂ) * ((b - b0).factorial : ℂ))⁻¹ * _) * _ = _
    rw [hcomm_dp]; ring
  -- Rewrite RHS using h4b2ModBidiffPow at (hw_tgt, qt)
  have hP_M_ana : AnalyticOnNhd ℂ
      ((f1DY 0)^[h] (f1ZPiece (h4LinearBaseOp M P) (m - (l : ℤ)))) (h3Tube V_tgt rZ rTheta) :=
    h4b2_iter_ana (fun _ ha => h4b2_f1DY_ana 0 ha) h _
      (h4b2_analytic_comp_lin hMapsU (hP.2.2.2.1 l).1)
  have hRHS : ∑ b0 ∈ Finset.range (b + 1),
      h3SymTaylorCoeff m (h4LinearBaseOp M P) l h ![b0, r - r0 - l - h - b0] qt.1 *
        (h3WeylZ^[h] (fun x => x.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
          h3ModIterQ ![b0, r - r0 - l - h - b0]
            (h3ModPiece (h4LinearModPull A lam0 J0 f) r0) x)) qt =
      ((h.factorial : ℂ))⁻¹ * ((b.factorial : ℂ))⁻¹ *
        h4b2ModBidiffPow b ((f1DY 0)^[h] (f1ZPiece (h4LinearBaseOp M P) (m - (l : ℤ))))
          (h3WeylZ^[h] (fun x => x.2 ^ s * h3ModPiece (h4LinearModPull A lam0 J0 f) r0 x))
          (![0, qt.1 0, qt.1 1], ![1, 0, 0]) qt := by
    rw [h4b2ModBidiffPow_eq_fact_sum hOUt hOWt b hP_M_ana hg_tgt_ana _ hw_tgt _ hqt]
    have hb_ne : (b.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hinv_cancel : ((h.factorial : ℂ))⁻¹ * ((b.factorial : ℂ))⁻¹ * ((b.factorial : ℂ) *
        ∑ b0 ∈ Finset.range (b + 1), ((b0.factorial * (b - b0).factorial : ℂ))⁻¹ *
          ((f1DP 1)^[b0] ((f1DP 2)^[b - b0] ((f1DY 0)^[h] (f1ZPiece (h4LinearBaseOp M P) (m - (l : ℤ)))))
            (![0, qt.1 0, qt.1 1], ![1, 0, 0]) *
            h3ModIterQ ![b0, b - b0]
              (h3WeylZ^[h] (fun x => x.2 ^ s * h3ModPiece (h4LinearModPull A lam0 J0 f) r0 x)) qt)) =
      ∑ b0 ∈ Finset.range (b + 1),
        ((h.factorial : ℂ))⁻¹ * ((b0.factorial * (b - b0).factorial : ℂ))⁻¹ *
          ((f1DP 1)^[b0] ((f1DP 2)^[b - b0] ((f1DY 0)^[h] (f1ZPiece (h4LinearBaseOp M P) (m - (l : ℤ)))))
            (![0, qt.1 0, qt.1 1], ![1, 0, 0]) *
            h3ModIterQ ![b0, b - b0]
              (h3WeylZ^[h] (fun x => x.2 ^ s * h3ModPiece (h4LinearModPull A lam0 J0 f) r0 x)) qt) := by
      rw [mul_assoc ((h.factorial : ℂ))⁻¹, ← mul_assoc ((b.factorial : ℂ))⁻¹,
        inv_mul_cancel₀ hb_ne, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hinv_cancel]
    refine Finset.sum_congr rfl fun b0 hb0 => ?_
    rw [hs_eq b0 hb0, h4b2_h3WeylZ_iter_tpow_h3ModIterQ hOWt (fun x hx => hx.2) h s _ hfpull_ana hqt]
    have hPM_base : AnalyticOnNhd ℂ (f1ZPiece (h4LinearBaseOp M P) (m - (l : ℤ)))
        (h3Tube V_tgt rZ rTheta) := h4b2_analytic_comp_lin hMapsU (hP.2.2.2.1 l).1
    have hcomm_dp : (f1DY 0)^[h] ((f1DP 1)^[b0] ((f1DP 2)^[b - b0]
          (f1ZPiece (h4LinearBaseOp M P) (m - (l : ℤ))))) (![0, qt.1 0, qt.1 1], ![1, 0, 0]) =
      (f1DP 1)^[b0] ((f1DP 2)^[b - b0] ((f1DY 0)^[h]
          (f1ZPiece (h4LinearBaseOp M P) (m - (l : ℤ))))) (![0, qt.1 0, qt.1 1], ![1, 0, 0]) := by
      have hc2 := h4b2_iter_comm (fun _ _ e => h4b2_f1DY_congr hOUt 0 e) (fun _ ha => h4b2_f1DY_ana 0 ha)
        (fun _ _ e => h4b2_iter_congr (fun _ _ e' => h4b2_f1DP_congr hOUt 2 e') (b - b0) _ _ e)
        (fun _ ha => h4b2_iter_ana (fun _ ha' => h4b2_f1DP_ana 2 ha') (b - b0) _ ha)
        (fun f hf => h4b2_iter_comm (fun _ _ e => h4b2_f1DP_congr hOUt 2 e)
          (fun _ ha => h4b2_f1DP_ana 2 ha)
          (fun _ _ e => h4b2_f1DY_congr hOUt 0 e) (fun _ ha => h4b2_f1DY_ana 0 ha)
          (fun g hg z hz => h4b2_f1DP_f1DY_comm 2 0 hg hz) (b - b0) f hf |>.symm)
        h _ hPM_base
      have hu2 := h4b2_iter_ana (fun _ ha => h4b2_f1DP_ana 2 ha) (b - b0) _ hPM_base
      have hc1 := h4b2_iter_comm (fun _ _ e => h4b2_f1DY_congr hOUt 0 e) (fun _ ha => h4b2_f1DY_ana 0 ha)
        (fun _ _ e => h4b2_iter_congr (fun _ _ e' => h4b2_f1DP_congr hOUt 1 e') b0 _ _ e)
        (fun _ ha => h4b2_iter_ana (fun _ ha' => h4b2_f1DP_ana 1 ha') b0 _ ha)
        (fun f hf => h4b2_iter_comm (fun _ _ e => h4b2_f1DP_congr hOUt 1 e)
          (fun _ ha => h4b2_f1DP_ana 1 ha)
          (fun _ _ e => h4b2_f1DY_congr hOUt 0 e) (fun _ ha => h4b2_f1DY_ana 0 ha)
          (fun g hg z hz => h4b2_f1DP_f1DY_comm 1 0 hg hz) b0 f hf |>.symm)
        h _ hu2
      exact (hc1 hw_tgt).trans (h4b2_iter_congr (fun _ _ e => h4b2_f1DP_congr hOUt 1 e) b0 _ _ hc2 hw_tgt)
    simp only [h3SymTaylorCoeff, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (((h.factorial : ℂ) * (b0.factorial : ℂ) * ((b - b0).factorial : ℂ))⁻¹ * _) * _ = _
    rw [hcomm_dp]; ring
  -- Now compare the two h4b2ModBidiffPow expressions using h4b2ModBidiffPow_comp_blockM + homogeneity!
  have hEq_u : Set.EqOn ((f1DY 0)^[h] (f1ZPiece (h4LinearBaseOp M P) (m - (l : ℤ))))
      (fun w => (lam0⁻¹) ^ h * ((f1DY 0)^[h] (f1ZPiece P (m - (l : ℤ)))) (h4LinearBasePhase M w))
      (h3Tube V_tgt rZ rTheta) :=
    h4b2_f1DY0_iter_comp_blockM hOUt hMapsU h (hP.2.2.2.1 l).1
  have hEq_g : Set.EqOn
      (h3WeylZ^[h] (fun x : H3ModPt => x.2 ^ s * h3ModPiece (h4LinearModPull A lam0 J0 f) r0 x))
      (fun x => (J0 * lam0 ^ (-s) * lam0 ^ h) *
        (h3WeylZ^[h] (fun y : H3ModPt => y.2 ^ s * h3ModPiece f r0 y))
          (A.mulVec x.1, lam0 * x.2)) (h3ConeDom V_tgt) := by
    have hbase : Set.EqOn
        (fun x : H3ModPt => x.2 ^ s * h3ModPiece (h4LinearModPull A lam0 J0 f) r0 x)
        (fun x : H3ModPt => (J0 * lam0 ^ (-s)) *
          ((lam0 * x.2) ^ s * h3ModPiece f r0 (A.mulVec x.1, lam0 * x.2))) (h3ConeDom V_tgt) := by
      intro x hx
      simp only [h3ModPiece, h4LinearModPull]
      have hl : lam0 ^ (-s) * lam0 ^ s = 1 := by rw [← zpow_add₀ hlam, neg_add_cancel, zpow_zero]
      rw [mul_zpow]
      calc x.2 ^ s * (J0 * f r0 (A.mulVec x.1) (lam0 * x.2))
          = J0 * (lam0 ^ (-s) * lam0 ^ s) * (x.2 ^ s * f r0 (A.mulVec x.1) (lam0 * x.2)) := by
              rw [hl]; ring
        _ = J0 * lam0 ^ (-s) * (lam0 ^ s * x.2 ^ s * f r0 (A.mulVec x.1) (lam0 * x.2)) := by ring
    have hinner_ana : AnalyticOnNhd ℂ
        (fun y : H3ModPt => y.2 ^ s * h3ModPiece f r0 y) (h3ConeDom V_src) := fun y hy =>
      (((ContinuousLinearMap.snd ℂ H3ModQ ℂ).analyticAt y).zpow hy.2).mul (hfr0_ana y hy)
    have hcomp_ana : AnalyticOnNhd ℂ
        (fun x : H3ModPt => (lam0 * x.2) ^ s * h3ModPiece f r0 (A.mulVec x.1, lam0 * x.2))
        (h3ConeDom V_tgt) := fun x hx =>
      AnalyticAt.comp (g := fun y : H3ModPt => y.2 ^ s * h3ModPiece f r0 y)
        (f := fun z : H3ModPt => (A.mulVec z.1, lam0 * z.2))
        (hinner_ana _ (hMapsW hx)) ((h4b2LinModCLM A lam0).analyticAt x)
    intro x hx
    rw [h4b2_iter_congr (fun _ _ e => h4b2_h3WeylZ_congr hOWt e) h _ _ hbase hx]
    rw [h4b2_h3WeylZ_iter_smul hOWt (fun y hy => hy.2) (J0 * lam0 ^ (-s)) h hcomp_ana hx]
    dsimp only
    have hcl := h4b2_h3WeylZ_iter_comp_lin hlam hOWt (fun y hy => hy.2) (fun y hy => hy.2) hMapsW h
      hinner_ana hx
    dsimp only at hcl
    rw [hcl]
    ring
  have hStep : h4b2ModBidiffPow b ((f1DY 0)^[h] (f1ZPiece (h4LinearBaseOp M P) (m - (l : ℤ))))
        (h3WeylZ^[h] (fun x => x.2 ^ s * h3ModPiece (h4LinearModPull A lam0 J0 f) r0 x))
        (![0, qt.1 0, qt.1 1], ![1, 0, 0]) qt =
      J0 * h4b2ModBidiffPow b ((f1DY 0)^[h] (f1ZPiece P (m - (l : ℤ))))
        (h3WeylZ^[h] (fun x => x.2 ^ s * h3ModPiece f r0 x))
        (![0, (A.mulVec qt.1) 0, (A.mulVec qt.1) 1], ![1, 0, 0])
        (A.mulVec qt.1, lam0 * qt.2) := by
    rw [h4b2ModBidiffPow_congr hOUt hOWt b hEq_u hEq_g _ hw_tgt _ hqt]
    have hu_comp : AnalyticOnNhd ℂ
        (fun w => ((f1DY 0)^[h] (f1ZPiece P (m - (l : ℤ)))) (h4LinearBasePhase M w))
        (h3Tube V_tgt rZ rTheta) := h4b2_analytic_comp_lin hMapsU hu_ana
    have hg_comp : AnalyticOnNhd ℂ
        (fun x : H3ModPt => (h3WeylZ^[h] (fun y : H3ModPt => y.2 ^ s * h3ModPiece f r0 y))
          (A.mulVec x.1, lam0 * x.2)) (h3ConeDom V_tgt) := fun x hx =>
      AnalyticAt.comp (g := h3WeylZ^[h] (fun y : H3ModPt => y.2 ^ s * h3ModPiece f r0 y))
        (f := fun z : H3ModPt => (A.mulVec z.1, lam0 * z.2))
        (hg_src_ana _ (hMapsW hx)) ((h4b2LinModCLM A lam0).analyticAt x)
    have hsmul_g_ana : AnalyticOnNhd ℂ
        (fun x : H3ModPt => (J0 * lam0 ^ (-s) * lam0 ^ h) *
          (h3WeylZ^[h] (fun y : H3ModPt => y.2 ^ s * h3ModPiece f r0 y))
            (A.mulVec x.1, lam0 * x.2)) (h3ConeDom V_tgt) := fun x hx =>
      analyticAt_const.mul (hg_comp x hx)
    rw [h4b2ModBidiffPow_smul_left hOUt hOWt b ((lam0⁻¹) ^ h) hu_comp hsmul_g_ana _ hw_tgt _ hqt]
    rw [h4b2ModBidiffPow_smul_right hOUt hOWt b (J0 * lam0 ^ (-s) * lam0 ^ h) hu_comp hg_comp _ hw_tgt _ hqt]
    rw [h4b2ModBidiffPow_comp_blockM hA hlam hOUt hOWt hMapsU hMapsW b hu_ana hg_src_ana _ hw_tgt _ hqt]
    rw [hw_src_lam]
    -- Apply degree-s homogeneity of (f1DP 1)^[b0] (f1DP 2)^[b-b0] u at (hw_src, lam0)
    have hHom_bidiff :
        h4b2ModBidiffPow b ((f1DY 0)^[h] (f1ZPiece P (m - (l : ℤ))))
          (h3WeylZ^[h] (fun x => x.2 ^ s * h3ModPiece f r0 x))
          (![0, (A.mulVec qt.1) 0, (A.mulVec qt.1) 1], lam0 • ![1, 0, 0])
          (A.mulVec qt.1, lam0 * qt.2) =
        lam0 ^ s * h4b2ModBidiffPow b ((f1DY 0)^[h] (f1ZPiece P (m - (l : ℤ))))
          (h3WeylZ^[h] (fun x => x.2 ^ s * h3ModPiece f r0 x))
          (![0, (A.mulVec qt.1) 0, (A.mulVec qt.1) 1], ![1, 0, 0])
          (A.mulVec qt.1, lam0 * qt.2) := by
      have hw_src_lam_mem : (![0, (A.mulVec qt.1) 0, (A.mulVec qt.1) 1], lam0 • ![1, 0, 0]) ∈
          h3Tube V_src rZ' rTheta' := hCUs _ hw_src lam0 hlam
      rw [h4b2ModBidiffPow_eq_fact_sum hOUs hOWs b hu_ana hg_src_ana _ hw_src_lam_mem _ (hMapsW hqt),
        h4b2ModBidiffPow_eq_fact_sum hOUs hOWs b hu_ana hg_src_ana _ hw_src _ (hMapsW hqt)]
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b0 hb0 => ?_
      have hb0le : b0 ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb0)
      have hhom2 := h4b2_f1DP_iter_homog hOUs hCUs 2 (b - b0) (m - (l : ℤ)) hu_ana hu_hom
      have hana2 := h4b2_iter_ana (fun _ ha => h4b2_f1DP_ana 2 ha) (b - b0) _ hu_ana
      have hhom1 := h4b2_f1DP_iter_homog hOUs hCUs 1 b0 (m - (l : ℤ) - ((b - b0 : ℕ) : ℤ)) hana2 hhom2
      have hdeg : m - (l : ℤ) - ((b - b0 : ℕ) : ℤ) - (b0 : ℤ) = s := by
        have : (b - b0 : ℕ) + b0 = b := Nat.sub_add_cancel hb0le
        omega
      rw [hdeg] at hhom1
      rw [hhom1 _ hw_src lam0 hlam]
      ring
    rw [hHom_bidiff]
    have hlam_pow : (lam0⁻¹) ^ h * (J0 * lam0 ^ (-s) * lam0 ^ h * lam0 ^ s) = J0 := by
      have h1 : (lam0⁻¹) ^ h * lam0 ^ h = 1 := by rw [← mul_pow, inv_mul_cancel₀ hlam, one_pow]
      have h2 : lam0 ^ (-s) * lam0 ^ s = 1 := by rw [← zpow_add₀ hlam, neg_add_cancel, zpow_zero]
      calc (lam0⁻¹) ^ h * (J0 * lam0 ^ (-s) * lam0 ^ h * lam0 ^ s)
          = J0 * ((lam0⁻¹) ^ h * lam0 ^ h) * (lam0 ^ (-s) * lam0 ^ s) := by ring
        _ = J0 := by rw [h1, h2]; ring
    calc (lam0⁻¹) ^ h * (J0 * lam0 ^ (-s) * lam0 ^ h * (lam0 ^ s *
          h4b2ModBidiffPow b ((f1DY 0)^[h] (f1ZPiece P (m - (l : ℤ))))
            (h3WeylZ^[h] (fun x => x.2 ^ s * h3ModPiece f r0 x))
            (![0, (A.mulVec qt.1) 0, (A.mulVec qt.1) 1], ![1, 0, 0])
            (A.mulVec qt.1, lam0 * qt.2)))
        = ((lam0⁻¹) ^ h * (J0 * lam0 ^ (-s) * lam0 ^ h * lam0 ^ s)) *
          h4b2ModBidiffPow b ((f1DY 0)^[h] (f1ZPiece P (m - (l : ℤ))))
            (h3WeylZ^[h] (fun x => x.2 ^ s * h3ModPiece f r0 x))
            (![0, (A.mulVec qt.1) 0, (A.mulVec qt.1) 1], ![1, 0, 0])
            (A.mulVec qt.1, lam0 * qt.2) := by ring
      _ = J0 * _ := by rw [hlam_pow]
  rw [← Finset.mul_sum]
  change J0 * ∑ b0 ∈ Finset.range (b + 1),
      h3SymTaylorCoeff m P l h ![b0, r - r0 - l - h - b0] (A.mulVec qt.1) *
        (h3WeylZ^[h] (fun x => x.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
          h3ModIterQ ![b0, r - r0 - l - h - b0] (h3ModPiece f r0) x)) (A.mulVec qt.1, lam0 * qt.2) =
    ∑ b0 ∈ Finset.range (b + 1),
      h3SymTaylorCoeff m (h4LinearBaseOp M P) l h ![b0, r - r0 - l - h - b0] qt.1 *
        (h3WeylZ^[h] (fun x => x.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
          h3ModIterQ ![b0, r - r0 - l - h - b0]
            (h3ModPiece (h4LinearModPull A lam0 J0 f) r0) x)) qt
  rw [hLHS, hRHS, hStep]
  ring

/-! ### Part 1b: Translation Module Pullback `h4TransModPull` -/

private lemma h4b2_part1b :
    ∀ (q0 : H3ModQ) (V_src V_tgt : Set H3ModQ) (rZ rTheta : ℝ),
      IsOpen V_src → IsOpen V_tgt → 0 < rZ → 0 < rTheta →
      Set.MapsTo (fun q : H3ModQ => q + q0) V_tgt V_src →
      let a0 : H2ContactPt := (0, q0, fun _ => 0)
      (∀ d f, h3ModIsAnalytic d (h3ConeDom V_src) f →
        h3ModIsAnalytic d (h3ConeDom V_tgt) (h4TransModPull q0 f)) ∧
      (∀ m d P f, f1ZIsAnalytic m (h3Tube V_src rZ rTheta) P →
        h3ModIsAnalytic d (h3ConeDom V_src) f →
        h3ModEqOn (h3ConeDom V_tgt)
          (h4TransModPull q0 (h3Act m P f))
          (h3Act m (h2ContactTransOpLift a0 P) (h4TransModPull q0 f))) := by
  intro q0 V_src V_tgt rZ rTheta hOVs hOVt hrZ hrTh hMapsQ a0
  have hOWt : IsOpen (h3ConeDom V_tgt) :=
    (hOVt.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hOUt : IsOpen (h3Tube V_tgt rZ rTheta) := (h4b2_h3Tube_open_conic hOVt).1
  let transW : H3ModPt → H3ModPt := fun qt => (qt.1 + q0, qt.2)
  have hTransW_ana : ∀ qt : H3ModPt, AnalyticAt ℂ transW qt := fun qt => by
    have h1 : transW = fun x => x + (q0, 0) := by
      funext x; apply Prod.ext <;> simp [transW]
    rw [h1]
    exact (analyticAt_id (𝕜 := ℂ)).add analyticAt_const
  have hTransW_fderiv : ∀ qt : H3ModPt,
      HasFDerivAt transW (ContinuousLinearMap.id ℂ H3ModPt) qt := fun qt => by
    have h1 : transW = fun x => x + (q0, 0) := by
      funext x; apply Prod.ext <;> simp [transW]
    rw [h1]
    exact (hasFDerivAt_id qt).add_const (q0, 0)
  have hMapsW : Set.MapsTo transW (h3ConeDom V_tgt) (h3ConeDom V_src) := fun qt hqt =>
    ⟨hMapsQ hqt.1, hqt.2⟩
  let transU : F1PhasePt → F1PhasePt := h2ContactTransPhase a0
  have hTransU_eq : ∀ q : F1PhasePt, transU q = q + (![0, q0 0, q0 1], 0) := fun q => by
    apply Prod.ext
    · funext i; fin_cases i <;> simp [transU, h2ContactTransPhase, h2ContactTransBase, a0]
    · funext i; fin_cases i <;> simp [transU, h2ContactTransPhase, a0]
  have hTransU_fderiv : ∀ q : F1PhasePt,
      HasFDerivAt transU (ContinuousLinearMap.id ℂ F1PhasePt) q := fun q => by
    have : transU = fun w => w + (![0, q0 0, q0 1], 0) := funext hTransU_eq
    rw [this]; exact (hasFDerivAt_id q).add_const _
  have hTransU_ana : ∀ q : F1PhasePt, AnalyticAt ℂ transU q := fun q => by
    have : transU = fun w => w + (![0, q0 0, q0 1], 0) := funext hTransU_eq
    rw [this]; exact (analyticAt_id (𝕜 := ℂ)).add analyticAt_const
  have hMapsU : Set.MapsTo transU (h3Tube V_tgt rZ rTheta) (h3Tube V_src rZ rTheta) := by
    intro w hw
    have hq : h3BaseQ (transU w) = h3BaseQ w + q0 := by
      funext i; fin_cases i <;> simp [h3BaseQ, hTransU_eq]
    refine ⟨by simpa [hTransU_eq] using hw.1, ?_, by simpa [hTransU_eq] using hw.2.2.1,
      by simpa [hTransU_eq] using hw.2.2.2.1, by simpa [hTransU_eq] using hw.2.2.2.2⟩
    rw [hq]; exact hMapsQ hw.2.1
  have hPullAna : ∀ d f, h3ModIsAnalytic d (h3ConeDom V_src) f →
      h3ModIsAnalytic d (h3ConeDom V_tgt) (h4TransModPull q0 f) := by
    intro d f hf
    refine ⟨hOWt, fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩, fun qt hqt => hqt.2,
      fun r => ⟨?_, ?_⟩, ?_⟩
    · intro qt hqt
      exact AnalyticAt.comp (g := h3ModPiece f r) (f := transW)
        ((hf.2.2.2.1 r).1 _ (hMapsW hqt)) (hTransW_ana qt)
    · intro qt hqt c hc
      exact (hf.2.2.2.1 r).2 _ (hMapsW hqt) c hc
    · intro K hK hKsub
      have hKimg : IsCompact (transW '' K) :=
        hK.image (continuous_iff_continuousAt.mpr fun x => (hTransW_ana x).continuousAt)
      have hKimg_sub : transW '' K ⊆ h3ConeDom V_src := by
        rintro _ ⟨qt, hqt, rfl⟩; exact hMapsW (hKsub hqt)
      obtain ⟨C, B, hC, hB, hbd⟩ := hf.2.2.2.2 _ hKimg hKimg_sub
      exact ⟨C, B, hC, hB, fun r qt hqt => hbd r _ ⟨qt, hqt, rfl⟩⟩
  refine ⟨hPullAna, ?_⟩
  -- Commutation of derivatives with transU and transW
  have hDY_trans : ∀ (i : Fin 3) (n : ℕ) (u : F1PhasePt → ℂ),
      AnalyticOnNhd ℂ u (h3Tube V_src rZ rTheta) →
      Set.EqOn ((f1DY i)^[n] (fun w => u (transU w))) (fun w => ((f1DY i)^[n] u) (transU w))
        (h3Tube V_tgt rZ rTheta) := fun i n => by
    induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ih =>
      intro u hu w hw
      have h1 : Set.EqOn (f1DY i (fun z => u (transU z))) (fun z => f1DY i u (transU z))
          (h3Tube V_tgt rZ rTheta) := fun z hz => by
        have hc : HasFDerivAt (fun w => u (transU w))
            ((fderiv ℂ u (transU z)).comp (ContinuousLinearMap.id ℂ F1PhasePt)) z :=
          (hu _ (hMapsU hz)).differentiableAt.hasFDerivAt.comp z (hTransU_fderiv z)
        simp [f1DY, hc.fderiv]
      simp only [Function.iterate_succ_apply]
      rw [h4b2_iter_congr (fun _ _ e => h4b2_f1DY_congr hOUt i e) n _ _ h1 hw]
      exact ih (f1DY i u) (h4b2_f1DY_ana i hu) hw
  have hDP_trans : ∀ (i : Fin 3) (n : ℕ) (u : F1PhasePt → ℂ),
      AnalyticOnNhd ℂ u (h3Tube V_src rZ rTheta) →
      Set.EqOn ((f1DP i)^[n] (fun w => u (transU w))) (fun w => ((f1DP i)^[n] u) (transU w))
        (h3Tube V_tgt rZ rTheta) := fun i n => by
    induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ih =>
      intro u hu w hw
      have h1 : Set.EqOn (f1DP i (fun z => u (transU z))) (fun z => f1DP i u (transU z))
          (h3Tube V_tgt rZ rTheta) := fun z hz => by
        have hc : HasFDerivAt (fun w => u (transU w))
            ((fderiv ℂ u (transU z)).comp (ContinuousLinearMap.id ℂ F1PhasePt)) z :=
          (hu _ (hMapsU hz)).differentiableAt.hasFDerivAt.comp z (hTransU_fderiv z)
        simp [f1DP, hc.fderiv]
      simp only [Function.iterate_succ_apply]
      rw [h4b2_iter_congr (fun _ _ e => h4b2_f1DP_congr hOUt i e) n _ _ h1 hw]
      exact ih (f1DP i u) (h4b2_f1DP_ana i hu) hw
  have hDq_trans : ∀ (k : Fin 2) (n : ℕ) (g : H3ModPt → ℂ),
      AnalyticOnNhd ℂ g (h3ConeDom V_src) →
      Set.EqOn ((h3ModDq k)^[n] (fun x => g (transW x))) (fun x => ((h3ModDq k)^[n] g) (transW x))
        (h3ConeDom V_tgt) := fun k n => by
    induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ih =>
      intro g hg x hx
      have h1 : Set.EqOn (h3ModDq k (fun y => g (transW y))) (fun y => h3ModDq k g (transW y))
          (h3ConeDom V_tgt) := fun y hy => by
        have hc : HasFDerivAt (fun z => g (transW z))
            ((fderiv ℂ g (transW y)).comp (ContinuousLinearMap.id ℂ H3ModPt)) y :=
          (hg _ (hMapsW hy)).differentiableAt.hasFDerivAt.comp y (hTransW_fderiv y)
        simp [h3ModDq, hc.fderiv]
      simp only [Function.iterate_succ_apply]
      rw [h4b2_iter_congr (fun _ _ e => h4b2_h3ModDq_congr hOWt k e) n _ _ h1 hx]
      exact ih (h3ModDq k g) (h4b2_h3ModDq_ana k hg) hx
  have hZ_trans : ∀ (n : ℕ) (g : H3ModPt → ℂ),
      AnalyticOnNhd ℂ g (h3ConeDom V_src) →
      Set.EqOn (h3WeylZ^[n] (fun x => g (transW x))) (fun x => (h3WeylZ^[n] g) (transW x))
        (h3ConeDom V_tgt) := fun n => by
    induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ih =>
      intro g hg x hx
      have h1 : Set.EqOn (h3WeylZ (fun y => g (transW y))) (fun y => h3WeylZ g (transW y))
          (h3ConeDom V_tgt) := fun y hy => by
        have hc : HasFDerivAt (fun z => g (transW z))
            ((fderiv ℂ g (transW y)).comp (ContinuousLinearMap.id ℂ H3ModPt)) y :=
          (hg _ (hMapsW hy)).differentiableAt.hasFDerivAt.comp y (hTransW_fderiv y)
        simp only [h3WeylZ, h3ModDt, hc.fderiv, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, transW]
      simp only [Function.iterate_succ_apply]
      rw [h4b2_iter_congr (fun _ _ e => h4b2_h3WeylZ_congr hOWt e) n _ _ h1 hx]
      exact ih (h3WeylZ g) (h4b2_h3WeylZ_ana (fun y hy => hy.2) hg) hx
  intro m d P f hP hf r qt hqt
  simp only [h4TransModPull, h3Act]
  refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
  set b1 := r - r0 - l - h - b0
  set β : Fin 2 → ℕ := ![b0, b1]
  set s : ℤ := m - (l : ℤ) - ((b0 + b1 : ℕ) : ℤ)
  have hw_tgt : (![0, qt.1 0, qt.1 1], ![1, 0, 0]) ∈ h3Tube V_tgt rZ rTheta := by
    refine ⟨one_ne_zero, ?_, by simp [hrZ], by simp [hrTh], by simp [hrTh]⟩
    have : h3BaseQ (![0, qt.1 0, qt.1 1], ![1, 0, 0]) = qt.1 := by funext i; fin_cases i <;> rfl
    rw [this]; exact hqt.1
  have htw : transU (![0, qt.1 0, qt.1 1], ![1, 0, 0]) =
      (![0, (qt.1 + q0) 0, (qt.1 + q0) 1], ![1, 0, 0]) := by
    apply Prod.ext
    · funext i; fin_cases i <;> simp [hTransU_eq]
    · funext i; fin_cases i <;> simp [hTransU_eq]
  have hcoeff : h3SymTaylorCoeff m P l h β (qt.1 + q0) =
      h3SymTaylorCoeff m (h2ContactTransOpLift a0 P) l h β qt.1 := by
    simp only [h3SymTaylorCoeff]
    congr 1
    have hP_ana : AnalyticOnNhd ℂ (f1ZPiece P (m - (l : ℤ))) (h3Tube V_src rZ rTheta) := (hP.2.2.2.1 l).1
    have h1 := hDP_trans 2 (β 1) _ hP_ana
    have h1a := h4b2_iter_ana (fun _ ha => h4b2_f1DP_ana 2 ha) (β 1) _ hP_ana
    have h2 : Set.EqOn ((f1DP 1)^[β 0] ((f1DP 2)^[β 1] (fun w => f1ZPiece P (m - (l : ℤ)) (transU w))))
        (fun w => ((f1DP 1)^[β 0] ((f1DP 2)^[β 1] (f1ZPiece P (m - (l : ℤ))))) (transU w))
        (h3Tube V_tgt rZ rTheta) := fun w hw =>
      (h4b2_iter_congr (fun _ _ e => h4b2_f1DP_congr hOUt 1 e) (β 0) _ _ h1 hw).trans (hDP_trans 1 (β 0) _ h1a hw)
    have h2a := h4b2_iter_ana (fun _ ha => h4b2_f1DP_ana 1 ha) (β 0) _ h1a
    have h3 : ((f1DY 0)^[h] ((f1DP 1)^[β 0] ((f1DP 2)^[β 1]
          (fun w => f1ZPiece P (m - (l : ℤ)) (transU w))))) (![0, qt.1 0, qt.1 1], ![1, 0, 0]) =
        ((f1DY 0)^[h] ((f1DP 1)^[β 0] ((f1DP 2)^[β 1] (f1ZPiece P (m - (l : ℤ))))))
          (transU (![0, qt.1 0, qt.1 1], ![1, 0, 0])) :=
      (h4b2_iter_congr (fun _ _ e => h4b2_f1DY_congr hOUt 0 e) h _ _ h2 hw_tgt).trans
        (hDY_trans 0 h _ h2a hw_tgt)
    rw [htw] at h3
    exact h3.symm
  have hmod : (h3WeylZ^[h] (fun x => x.2 ^ s * h3ModIterQ β (h3ModPiece f r0) x)) (qt.1 + q0, qt.2) =
      (h3WeylZ^[h] (fun x => x.2 ^ s * h3ModIterQ β (h3ModPiece (h4TransModPull q0 f) r0) x)) qt := by
    have hfr0 : AnalyticOnNhd ℂ (h3ModPiece f r0) (h3ConeDom V_src) := (hf.2.2.2.1 r0).1
    have hq0 := hDq_trans 0 (β 0) _ hfr0
    have hq0a := h4b2_iter_ana (fun _ ha => h4b2_h3ModDq_ana 0 ha) (β 0) _ hfr0
    have hq1 : Set.EqOn (h3ModIterQ β (h3ModPiece (h4TransModPull q0 f) r0))
        (fun x => h3ModIterQ β (h3ModPiece f r0) (transW x)) (h3ConeDom V_tgt) := fun x hx =>
      (h4b2_iter_congr (fun _ _ e => h4b2_h3ModDq_congr hOWt 1 e) (β 1) _ _ hq0 hx).trans
        (hDq_trans 1 (β 1) _ hq0a hx)
    have hmul : Set.EqOn
        (fun x : H3ModPt => x.2 ^ s * h3ModIterQ β (h3ModPiece (h4TransModPull q0 f) r0) x)
        (fun x : H3ModPt => (fun y : H3ModPt => y.2 ^ s * h3ModIterQ β (h3ModPiece f r0) y) (transW x))
        (h3ConeDom V_tgt) := fun x hx => by simp [transW, hq1 hx]
    have hsrc_ana : AnalyticOnNhd ℂ
        (fun y : H3ModPt => y.2 ^ s * h3ModIterQ β (h3ModPiece f r0) y) (h3ConeDom V_src) :=
      fun y hy => (((ContinuousLinearMap.snd ℂ H3ModQ ℂ).analyticAt y).zpow hy.2).mul
        (h4b2_h3ModIterQ_ana β hfr0 y hy)
    have hz := (h4b2_iter_congr (fun _ _ e => h4b2_h3WeylZ_congr hOWt e) h _ _ hmul hqt).trans
      (hZ_trans h _ hsrc_ana hqt)
    exact hz.symm
  rw [hcoeff, hmod]

/-! ### Part 1c: Order-Shift Invariance of `h4GermStdModAct` -/

private lemma h4b2_h3Act_shift_d {V : Set H3ModQ} {_rZ _rTheta : ℝ} (hOV : IsOpen V)
    (m : ℤ) (P : F1ZSym) (f : H3ModForm) (s : ℕ)
    (hvan : ∀ r0 < s, ∀ qt ∈ h3ConeDom V, f r0 qt.1 qt.2 = 0) :
    (∀ r < s, ∀ qt ∈ h3ConeDom V, h3Act m P f r qt.1 qt.2 = 0) ∧
    (∀ r : ℕ, ∀ qt ∈ h3ConeDom V,
      h3Act m P f (r + s) qt.1 qt.2 = h3Act m P (fun r0 => f (r0 + s)) r qt.1 qt.2) := by
  have hOW : IsOpen (h3ConeDom V) :=
    (hOV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hzero_term : ∀ (r0 : ℕ) (h : ℕ) (e : ℤ) (β : Fin 2 → ℕ), r0 < s →
      ∀ qt ∈ h3ConeDom V,
        (h3WeylZ^[h] (fun x => x.2 ^ e * h3ModIterQ β (h3ModPiece f r0) x)) qt = 0 := by
    intro r0 h e β hr0 qt hqt
    have hf0 : Set.EqOn (h3ModPiece f r0) (fun _ => (0 : ℂ)) (h3ConeDom V) :=
      fun x hx => hvan r0 hr0 x hx
    have hiter0 : Set.EqOn (h3ModIterQ β (h3ModPiece f r0)) (fun _ => (0 : ℂ)) (h3ConeDom V) := by
      have h0 : ∀ (k : Fin 2) (n : ℕ), Set.EqOn ((h3ModDq k)^[n] (fun _ : H3ModPt => (0 : ℂ)))
          (fun _ => (0 : ℂ)) (h3ConeDom V) := fun k n => by
        induction n with
        | zero => intro _ _; rfl
        | succ n ihn =>
          intro x hx
          simp only [Function.iterate_succ_apply]
          have hd0 : Set.EqOn (h3ModDq k (fun _ : H3ModPt => (0 : ℂ))) (fun _ => 0) (h3ConeDom V) :=
            fun _ _ => by simp [h3ModDq]
          exact (h4b2_iter_congr (fun _ _ eq => h4b2_h3ModDq_congr hOW k eq) n _ _ hd0 hx).trans (ihn hx)
      intro x hx
      rw [h4b2_h3ModIterQ_congr hOW β hf0 hx]
      simp only [h3ModIterQ]
      exact (h4b2_iter_congr (fun _ _ eq => h4b2_h3ModDq_congr hOW 1 eq) (β 1) _ _ (h0 0 (β 0)) hx).trans
        (h0 1 (β 1) hx)
    have hmul0 : Set.EqOn (fun x : H3ModPt => x.2 ^ e * h3ModIterQ β (h3ModPiece f r0) x)
        (fun _ => (0 : ℂ)) (h3ConeDom V) := fun x hx => by
      dsimp only
      rw [hiter0 hx, mul_zero]
    have hz0 : ∀ n : ℕ, Set.EqOn (h3WeylZ^[n] (fun _ : H3ModPt => (0 : ℂ)))
        (fun _ => (0 : ℂ)) (h3ConeDom V) := fun n => by
      induction n with
      | zero => intro _ _; rfl
      | succ n ihn =>
        intro x hx
        simp only [Function.iterate_succ_apply]
        have hd0 : Set.EqOn (h3WeylZ (fun _ : H3ModPt => (0 : ℂ))) (fun _ => 0) (h3ConeDom V) :=
          fun _ _ => by simp [h3WeylZ, h3ModDt]
        exact (h4b2_iter_congr (fun _ _ eq => h4b2_h3WeylZ_congr hOW eq) n _ _ hd0 hx).trans (ihn hx)
    exact (h4b2_iter_congr (fun _ _ eq => h4b2_h3WeylZ_congr hOW eq) h _ _ hmul0 hqt).trans (hz0 h hqt)
  constructor
  · intro r hr qt hqt
    simp only [h3Act]
    refine Finset.sum_eq_zero fun r0 hr0 => Finset.sum_eq_zero fun l _ =>
      Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun b0 _ => ?_
    have hr0_lt : r0 < s := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr0)) hr
    rw [hzero_term r0 h _ _ hr0_lt qt hqt, mul_zero]
  · intro r qt hqt
    simp only [h3Act]
    have hsplit : Finset.range (r + s + 1) = Finset.range s ∪
        (Finset.range (r + 1)).image (· + s) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hk
        by_cases hks : k < s
        · exact Or.inl hks
        · exact Or.inr ⟨k - s, by omega, by omega⟩
      · rintro (hks | ⟨a, ha, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range s) ((Finset.range (r + 1)).image (· + s)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_image] at hk1 hk2
      obtain ⟨a, _, rfl⟩ := hk2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hfirst : ∑ r0 ∈ Finset.range s, ∑ l ∈ Finset.range (r + s + 1 - r0),
        ∑ h ∈ Finset.range (r + s + 1 - r0 - l),
          ∑ b0 ∈ Finset.range (r + s + 1 - r0 - l - h),
            h3SymTaylorCoeff m P l h ![b0, r + s - r0 - l - h - b0] qt.1 *
              (h3WeylZ^[h] (fun x => x.2 ^ (m - (l : ℤ) - ((b0 + (r + s - r0 - l - h - b0) : ℕ) : ℤ)) *
                h3ModIterQ ![b0, r + s - r0 - l - h - b0] (h3ModPiece f r0) x)) qt = 0 := by
      refine Finset.sum_eq_zero fun r0 hr0 => Finset.sum_eq_zero fun l _ =>
        Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun b0 _ => ?_
      rw [hzero_term r0 h _ _ (Finset.mem_range.mp hr0) qt hqt, mul_zero]
    rw [hfirst, zero_add, Finset.sum_image (fun a _ b _ h => by omega)]
    refine Finset.sum_congr rfl fun r0 _ => ?_
    have hsub1 : r + s + 1 - (r0 + s) = r + 1 - r0 := by omega
    have hsub2 : r + s - (r0 + s) = r - r0 := by omega
    simp only [hsub1, hsub2]
    rfl

private lemma h4b2_opStdModAct_indep (hG1 : T_g_1_local_model_v1)
    {V : Set H3ModQ} {rZ rTheta : ℝ} (hOV : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTheta)
    {m m' d d' : ℤ} {P : F1ZSym} {v : OpModSec}
    (hPm : f1ZIsAnalytic m (h3Tube V rZ rTheta) P)
    (hPm' : f1ZIsAnalytic m' (h3Tube V rZ rTheta) P)
    (hvd : opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} v)
    (hvd' : opModIsAnalytic d' {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} v) :
    ∀ k : ℤ, ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 →
      opStdModAct m' d' P v k (q 0, q 1) t = opStdModAct m d P v k (q 0, q 1) t := by
  let W : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0}
  have hToH3 : opModToH3Set W = h3ConeDom V := by
    ext ⟨q, t⟩
    simp only [opModToH3Set, W, h3ConeDom, Set.mem_ofPred_eq]
    have hq : (![q 0, q 1] : H3ModQ) = q := by funext i; fin_cases i <;> rfl
    rw [hq]
  have hStepM : ∀ {a b c : ℤ}, a ≤ b →
      f1ZIsAnalytic a (h3Tube V rZ rTheta) P → opModIsAnalytic c W v →
      ∀ k : ℤ, ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 →
        opStdModAct b c P v k (q 0, q 1) t = opStdModAct a c P v k (q 0, q 1) t := by
    intro a b c hab hPa hvc k q hq t ht
    have hvc' : g1ModIsAnalytic c (g1ConeDom V) (opModToH3Form c v) := by
      change h3ModIsAnalytic c (h3ConeDom V) (opModToH3Form c v)
      rw [← hToH3]; exact hvc.2
    have hsh := (hG1.2.2.2.1 V rZ rTheta hOV hrZ hrTh).2.2.2.2.2.2.2.2 a b c P (opModToH3Form c v)
      hab hPa hvc'
    have hq2 : (![q 0, q 1] : H3ModQ) = q := by funext i; fin_cases i <;> rfl
    simp only [opStdModAct, opModOfH3Form, hq2]
    by_cases hka : k ≤ a + c
    · have hkb : k ≤ b + c := by omega
      simp only [hka, hkb, ↓reduceIte]
      have hnat : (b + c - k).toNat = (a + c - k).toNat + (b - a).toNat := by omega
      rw [hnat]
      exact hsh.2 (a + c - k).toNat (q, t) ⟨hq, ht⟩
    · by_cases hkb : k ≤ b + c
      · simp only [hka, hkb, ↓reduceIte]
        have hlt : (b + c - k).toNat < (b - a).toNat := by omega
        exact hsh.1 _ hlt (q, t) ⟨hq, ht⟩
      · simp only [hka, hkb, ↓reduceIte]
  have hStepD : ∀ {a b c : ℤ}, b ≤ c →
      opModIsAnalytic b W v →
      ∀ k : ℤ, ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 →
        opStdModAct a c P v k (q 0, q 1) t = opStdModAct a b P v k (q 0, q 1) t := by
    intro a b c hbc hvb k q hq t ht
    set s := (c - b).toNat
    have hvan : ∀ r0 < s, ∀ qt ∈ h3ConeDom V, opModToH3Form c v r0 qt.1 qt.2 = 0 := by
      intro r0 hr0 qt hqt
      have hgt : b < c - (r0 : ℤ) := by omega
      have hmem : ((qt.1 0, qt.1 1), qt.2) ∈ W := by
        have hq' : (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 := by funext i; fin_cases i <;> rfl
        exact ⟨by rw [hq']; exact hqt.1, hqt.2⟩
      exact hvb.1 _ hgt _ hmem
    have hsh := h4b2_h3Act_shift_d (_rZ := rZ) (_rTheta := rTheta) hOV a P (opModToH3Form c v) s hvan
    have hshift_eq : (fun r0 => opModToH3Form c v (r0 + s)) = opModToH3Form b v := by
      funext r0 q' t'
      have hsub : c - ((r0 + s : ℕ) : ℤ) = b - (r0 : ℤ) := by omega
      simp only [opModToH3Form, hsub]
    have hq2 : (![q 0, q 1] : H3ModQ) = q := by funext i; fin_cases i <;> rfl
    simp only [opStdModAct, opModOfH3Form, hq2]
    by_cases hkb : k ≤ a + b
    · have hkc : k ≤ a + c := by omega
      simp only [hkb, hkc, ↓reduceIte]
      have hnat : (a + c - k).toNat = (a + b - k).toNat + s := by omega
      rw [hnat, hsh.2 (a + b - k).toNat (q, t) ⟨hq, ht⟩, hshift_eq]
    · by_cases hkc : k ≤ a + c
      · simp only [hkb, hkc, ↓reduceIte]
        have hlt : (a + c - k).toNat < s := by omega
        exact hsh.1 _ hlt (q, t) ⟨hq, ht⟩
      · simp only [hkb, hkc, ↓reduceIte]
  intro k q hq t ht
  set M := max m m'
  set D := max d d'
  have h1 := hStepM (le_max_right m m') hPm' hvd' k q hq t ht
  have h2 := hStepD (a := M) (le_max_right d d') hvd' k q hq t ht
  have h3 := hStepD (a := M) (le_max_left d d') hvd k q hq t ht
  have h4 := hStepM (le_max_left m m') hPm hvd k q hq t ht
  exact h1.symm.trans (h2.symm.trans (h3.trans h4))

private lemma h4b2_part1c (hG1 : T_g_1_local_model_v1) :
    ∀ (V : Set H3ModQ) (rZ rTheta : ℝ) (W : Set ((ℂ × ℂ) × ℂ)) (m d : ℤ)
      (P : F1ZSym) (v : OpModSec),
      IsOpen V → 0 < rZ → 0 < rTheta →
      IsOpen W → (∀ pt ∈ W, pt.2 ≠ 0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V) →
      f1ZIsAnalytic m (h3Tube V rZ rTheta) P → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct P v) (opStdModAct m d P v) := by
  intro V rZ rTheta W m d P v hOV hrZ hrTh _ hWsub hP hv k pt hpt
  have hPex : ∃ m0 : ℤ, ∃ (V0 : Set H3ModQ) (rZ0 rTh0 : ℝ),
      0 < rZ0 ∧ 0 < rTh0 ∧ IsOpen V0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V0 ∧
      f1ZIsAnalytic m0 (h3Tube V0 rZ0 rTh0) P :=
    ⟨m, V, rZ, rTheta, hrZ, hrTh, hOV, (hWsub pt hpt).2, hP⟩
  have hvex : ∃ d0 : ℤ, ∃ W0 : Set ((ℂ × ℂ) × ℂ), pt ∈ W0 ∧ opModIsAnalytic d0 W0 v :=
    ⟨d, W, hpt, hv⟩
  simp only [h4GermStdModAct, hPex, hvex, ↓reduceDIte]
  -- Extract chosen witnesses
  set m' := hPex.choose
  obtain ⟨V', rZ', rTh', hrZ', hrTh', hOV', hqV', hP'⟩ := hPex.choose_spec
  set d' := hvex.choose
  obtain ⟨W', hptW', hv'⟩ := hvex.choose_spec
  -- Build an open V_loc ⊆ V ∩ V' around q = ![pt.1.1, pt.1.2] such that h3ConeDom V_loc ⊆ opModToH3Set (W ∩ W')
  set q0 : H3ModQ := ![pt.1.1, pt.1.2]
  have hOW_H3 : IsOpen (opModToH3Set W) := hv.2.1
  have hOW'_H3 : IsOpen (opModToH3Set W') := hv'.2.1
  have hpt_H3 : (q0, pt.2) ∈ opModToH3Set W ∩ opModToH3Set W' := ⟨hpt, hptW'⟩
  obtain ⟨U1, U2, hOU1, hOU2, hq0U1, hpt2U2, hprod_sub⟩ :=
    isOpen_prod_iff.mp (hOW_H3.inter hOW'_H3) q0 pt.2 hpt_H3
  let V_loc : Set H3ModQ := V ∩ V' ∩ U1
  have hOVloc : IsOpen V_loc := (hOV.inter hOV').inter hOU1
  have hq0_loc : q0 ∈ V_loc := ⟨⟨(hWsub pt hpt).2, hqV'⟩, hq0U1⟩
  let rZ0 : ℝ := min rZ rZ'
  let rTh0 : ℝ := min rTheta rTh'
  have hrZ0 : 0 < rZ0 := lt_min hrZ hrZ'
  have hrTh0 : 0 < rTh0 := lt_min hrTh hrTh'
  have hCone_subW : h3ConeDom V_loc ⊆ opModToH3Set W := fun qt hqt => by
    have hmem : (qt.1, pt.2) ∈ opModToH3Set W := (hprod_sub (show (qt.1, pt.2) ∈ U1 ×ˢ U2 from ⟨hqt.1.2, hpt2U2⟩)).1
    have hc : qt.2 / pt.2 ≠ 0 := div_ne_zero hqt.2 (hWsub pt hpt).1
    have hsc := hv.2.2.1 _ hmem (qt.2 / pt.2) hc
    simpa [div_mul_cancel₀ _ (hWsub pt hpt).1] using hsc
  have hCone_subW' : h3ConeDom V_loc ⊆ opModToH3Set W' := fun qt hqt => by
    have hmem : (qt.1, pt.2) ∈ opModToH3Set W' := (hprod_sub (show (qt.1, pt.2) ∈ U1 ×ˢ U2 from ⟨hqt.1.2, hpt2U2⟩)).2
    have hc : qt.2 / pt.2 ≠ 0 := div_ne_zero hqt.2 (hWsub pt hpt).1
    have hsc := hv'.2.2.1 _ hmem (qt.2 / pt.2) hc
    simpa [div_mul_cancel₀ _ (hWsub pt hpt).1] using hsc
  have hRestrictP : ∀ {m0 : ℤ} {V0 : Set H3ModQ} {rZ1 rTh1 : ℝ},
      V_loc ⊆ V0 → rZ0 ≤ rZ1 → rTh0 ≤ rTh1 →
      f1ZIsAnalytic m0 (h3Tube V0 rZ1 rTh1) P →
      f1ZIsAnalytic m0 (h3Tube V_loc rZ0 rTh0) P := by
    intro m0 V0 rZ1 rTh1 hVs hr1 hr2 hP0
    have hsub : h3Tube V_loc rZ0 rTh0 ⊆ h3Tube V0 rZ1 rTh1 := fun z hz =>
      ⟨hz.1, hVs hz.2.1, lt_of_lt_of_le hz.2.2.1 hr1,
        lt_of_lt_of_le hz.2.2.2.1 hr2, lt_of_lt_of_le hz.2.2.2.2 hr2⟩
    exact ⟨fun deg hdeg z hz => hP0.1 deg hdeg z (hsub hz),
      (h4b2_h3Tube_open_conic hOVloc).1, (h4b2_h3Tube_open_conic hOVloc).2,
      fun r => ⟨(hP0.2.2.2.1 r).1.mono hsub, fun z hz c hc => (hP0.2.2.2.1 r).2 z (hsub hz) c hc⟩,
      fun K hK hKsub => hP0.2.2.2.2 K hK (hKsub.trans hsub)⟩
  let W_loc : Set ((ℂ × ℂ) × ℂ) := {x | (![x.1.1, x.1.2] : H3ModQ) ∈ V_loc ∧ x.2 ≠ 0}
  have hWloc_toH3 : opModToH3Set W_loc = h3ConeDom V_loc := by
    ext ⟨q, t⟩
    simp only [opModToH3Set, W_loc, h3ConeDom, Set.mem_ofPred_eq]
    have hq : (![q 0, q 1] : H3ModQ) = q := by funext i; fin_cases i <;> rfl
    rw [hq]
  have hRestrictV : ∀ {d0 : ℤ} {W0 : Set ((ℂ × ℂ) × ℂ)},
      h3ConeDom V_loc ⊆ opModToH3Set W0 → opModIsAnalytic d0 W0 v →
      opModIsAnalytic d0 W_loc v := by
    intro d0 W0 hsub hv0
    have hsubH : opModToH3Set W_loc ⊆ opModToH3Set W0 := by rwa [hWloc_toH3]
    refine ⟨fun deg hdeg x hx => hv0.1 deg hdeg x ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hsub (show (![x.1.1, x.1.2], x.2) ∈ h3ConeDom V_loc from ⟨hx.1, hx.2⟩)
    · rw [hWloc_toH3]
      exact (hOVloc.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
    · rw [hWloc_toH3]; exact fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩
    · exact fun qt hqt => hv0.2.2.2.1 qt (hsubH hqt)
    · intro r
      exact ⟨(hv0.2.2.2.2.1 r).1.mono hsubH, fun qt hqt c hc => (hv0.2.2.2.2.1 r).2 qt (hsubH hqt) c hc⟩
    · exact fun K hK hKsub => hv0.2.2.2.2.2 K hK (hKsub.trans hsubH)
  have hPm_loc := hRestrictP (fun _ hx => hx.1.1) (min_le_left _ _) (min_le_left _ _) hP
  have hPm'_loc := hRestrictP (fun _ hx => hx.1.2) (min_le_right _ _) (min_le_right _ _) hP'
  have hvd_loc := hRestrictV hCone_subW hv
  have hvd'_loc := hRestrictV hCone_subW' hv'
  exact h4b2_opStdModAct_indep hG1 hOVloc hrZ0 hrTh0 hPm_loc hPm'_loc hvd_loc hvd'_loc
    k q0 hq0_loc pt.2 (hWsub pt hpt).1

/-! ### Part 2b: Uniqueness of Semilinear Module Intertwiners -/

private lemma h4b2_part2b_uniqueness
    (hG1 : T_g_1_local_model_v1)
    (hG3 : T_g_3_moving_modules_and_framing_v1)
    (h1c : ∀ (V : Set H3ModQ) (rZ rTheta : ℝ) (W : Set ((ℂ × ℂ) × ℂ)) (m d : ℤ)
      (P : F1ZSym) (v : OpModSec),
      IsOpen V → 0 < rZ → 0 < rTheta →
      IsOpen W → (∀ pt ∈ W, pt.2 ≠ 0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V) →
      f1ZIsAnalytic m (h3Tube V rZ rTheta) P → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct P v) (opStdModAct m d P v)) :
    ∀ (V_s V_t : Set H3ModQ) (rZ rTheta : ℝ) (ψ : F1ZSym → F1ZSym)
      (F1 F2 F1Inv : OpModSec → OpModSec),
      IsOpen V_s → IsPreconnected V_s → V_s.Nonempty →
      IsOpen V_t → 0 < rZ → 0 < rTheta →
      let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
      let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
      h4IsOpModSemiOn (h3Tube V_s rZ rTheta) W_s W_t h4GermStdModAct h4GermStdModAct ψ F1 →
      h4IsOpModSemiOn (h3Tube V_s rZ rTheta) W_s W_t h4GermStdModAct h4GermStdModAct ψ F2 →
      (∀ d v, opModIsAnalytic d W_s v → opModEqOn W_s (F1Inv (F1 v)) v) →
      (∀ d w, opModIsAnalytic d W_t w →
        opModIsAnalytic d W_s (F1Inv w) ∧ opModEqOn W_t (F1 (F1Inv w)) w) →
      (∀ d m1 m2, opModIsAnalytic d W_t m1 → opModIsAnalytic d W_t m2 →
        opModEqOn W_t m1 m2 → opModEqOn W_s (F1Inv m1) (F1Inv m2)) →
      (∀ d (c : ℂ) w, opModIsAnalytic d W_t w →
        opModEqOn W_s (F1Inv (opModSmul c w)) (opModSmul c (F1Inv w))) →
      (∃ pt0 ∈ W_t, opModPrincipal 0 (F1 opModGen0) pt0.1 pt0.2 ≠ 0 ∧
        opModPrincipal 0 (F2 opModGen0) pt0.1 pt0.2 = opModPrincipal 0 (F1 opModGen0) pt0.1 pt0.2) →
      ∀ d v, opModIsAnalytic d W_s v → opModEqOn W_t (F2 v) (F1 v) := by
  intro V_s V_t rZ rTheta ψ F1 F2 F1Inv hOVs hPVs hNEVs hOVt hrZ hrTh W_s W_t
    hSemi1 hSemi2 hInvL hInvR hInvCongr _ hpt0
  have hOWs : IsOpen W_s := by
    have hc1 : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
    exact (hOVs.preimage hc1).inter (isOpen_ne.preimage continuous_snd)
  have hOWt : IsOpen W_t := by
    have hc1 : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
    exact (hOVt.preimage hc1).inter (isOpen_ne.preimage continuous_snd)
  have hToH3_Ws : opModToH3Set W_s = h3ConeDom V_s := by
    ext ⟨q, t⟩
    simp only [opModToH3Set, W_s, h3ConeDom, Set.mem_ofPred_eq]
    have hq : (![q 0, q 1] : H3ModQ) = q := by funext i; fin_cases i <;> rfl
    rw [hq]
  have hToH3_Wt : opModToH3Set W_t = h3ConeDom V_t := by
    ext ⟨q, t⟩
    simp only [opModToH3Set, W_t, h3ConeDom, Set.mem_ofPred_eq]
    have hq : (![q 0, q 1] : H3ModQ) = q := by funext i; fin_cases i <;> rfl
    rw [hq]
  -- Helper: h4GermStdModAct Q preserves opModEqOn W_t for analytic sections of order d, for ANY Q.
  have hGerm_congr_Wt : ∀ (Q : F1ZSym) (d : ℤ) (m1 m2 : OpModSec),
      opModIsAnalytic d W_t m1 → opModIsAnalytic d W_t m2 → opModEqOn W_t m1 m2 →
      opModEqOn W_t (h4GermStdModAct Q m1) (h4GermStdModAct Q m2) := by
    intro Q d m1 m2 hm1 hm2 hm12 k pt hpt
    by_cases hQ : ∃ m : ℤ, ∃ (V : Set H3ModQ) (rZ rTheta : ℝ),
        0 < rZ ∧ 0 < rTheta ∧ IsOpen V ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧
        f1ZIsAnalytic m (h3Tube V rZ rTheta) Q
    · obtain ⟨mQ, VQ, rZQ, rThQ, hrZQ, hrThQ, hOVQ, hqVQ, hQana⟩ := hQ
      let V_loc : Set H3ModQ := VQ ∩ V_t
      let W_loc : Set ((ℂ × ℂ) × ℂ) := {x ∈ W_t | (![x.1.1, x.1.2] : H3ModQ) ∈ VQ}
      have hOVloc : IsOpen V_loc := hOVQ.inter hOVt
      have hOWloc : IsOpen W_loc := hOWt.inter (hOVQ.preimage (continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst.comp continuous_fst
        · exact continuous_snd.comp continuous_fst))
      have hpt_loc : pt ∈ W_loc := ⟨hpt, hqVQ⟩
      have hQloc : f1ZIsAnalytic mQ (h3Tube V_loc rZQ rThQ) Q := by
        have hsub : h3Tube V_loc rZQ rThQ ⊆ h3Tube VQ rZQ rThQ :=
          fun z hz => ⟨hz.1, hz.2.1.1, hz.2.2⟩
        have hOt : IsOpen (h3Tube V_loc rZQ rThQ) := by
          have hc_q : Continuous h3BaseQ := continuous_pi fun i => by
            fin_cases i
            · exact (continuous_apply 1).comp continuous_fst
            · exact (continuous_apply 2).comp continuous_fst
          have h1 : IsOpen {z : F1PhasePt | z.2 0 ≠ 0} :=
            isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
          have h2 : IsOpen {z : F1PhasePt | h3BaseQ z ∈ V_loc} := hOVloc.preimage hc_q
          have h3 : IsOpen {z : F1PhasePt | ‖z.1 0‖ < rZQ} :=
            isOpen_lt ((continuous_apply 0).comp continuous_fst).norm continuous_const
          have h4 : IsOpen {z : F1PhasePt | z.2 0 ≠ 0 ∧ ‖z.2 1 / z.2 0‖ < rThQ} := by
            refine isOpen_iff_mem_nhds.mpr fun z ⟨hz0, hz1⟩ => ?_
            have hc : ContinuousAt (fun w : F1PhasePt => ‖w.2 1 / w.2 0‖) z :=
              (((continuous_apply 1).comp continuous_snd).continuousAt.div
                ((continuous_apply 0).comp continuous_snd).continuousAt hz0).norm
            exact Filter.inter_mem (h1.mem_nhds hz0) (hc.eventually (gt_mem_nhds hz1))
          have h5 : IsOpen {z : F1PhasePt | z.2 0 ≠ 0 ∧ ‖z.2 2 / z.2 0‖ < rThQ} := by
            refine isOpen_iff_mem_nhds.mpr fun z ⟨hz0, hz2⟩ => ?_
            have hc : ContinuousAt (fun w : F1PhasePt => ‖w.2 2 / w.2 0‖) z :=
              (((continuous_apply 2).comp continuous_snd).continuousAt.div
                ((continuous_apply 0).comp continuous_snd).continuousAt hz0).norm
            exact Filter.inter_mem (h1.mem_nhds hz0) (hc.eventually (gt_mem_nhds hz2))
          have heq : h3Tube V_loc rZQ rThQ =
              {z | z.2 0 ≠ 0} ∩ {z | h3BaseQ z ∈ V_loc} ∩ {z | ‖z.1 0‖ < rZQ} ∩
                {z | z.2 0 ≠ 0 ∧ ‖z.2 1 / z.2 0‖ < rThQ} ∩
                {z | z.2 0 ≠ 0 ∧ ‖z.2 2 / z.2 0‖ < rThQ} := by
            ext z; simp only [h3Tube, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
          rw [heq]; exact (((h1.inter h2).inter h3).inter h4).inter h5
        have hCt : f1IsConic (h3Tube V_loc rZQ rThQ) := fun z hz c hc => by
          refine ⟨mul_ne_zero hc hz.1, hz.2.1, hz.2.2.1, ?_, ?_⟩
          · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hz.2.2.2.1
          · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hz.2.2.2.2
        exact ⟨fun deg hdeg z hz => hQana.1 deg hdeg z (hsub hz), hOt, hCt,
          fun r => ⟨(hQana.2.2.2.1 r).1.mono hsub, fun z hz c hc => (hQana.2.2.2.1 r).2 z (hsub hz) c hc⟩,
          fun K hK hKsub => hQana.2.2.2.2 K hK (hKsub.trans hsub)⟩
      have hWloc_toH3 : opModToH3Set W_loc = h3ConeDom V_loc := by
        ext ⟨q, t⟩
        simp only [opModToH3Set, W_loc, W_t, h3ConeDom, V_loc, Set.mem_inter_iff, Set.mem_ofPred_eq]
        have hq : (![q 0, q 1] : H3ModQ) = q := by funext i; fin_cases i <;> rfl
        rw [hq]; tauto
      have hm_loc : ∀ m, opModIsAnalytic d W_t m → opModIsAnalytic d W_loc m := fun m hm => by
        have hsubW : W_loc ⊆ W_t := fun x hx => hx.1
        have hsubH : opModToH3Set W_loc ⊆ opModToH3Set W_t := fun x hx => hsubW hx
        refine ⟨fun deg hdeg x hx => hm.1 deg hdeg x (hsubW hx), ?_, ?_, ?_, ?_, ?_⟩
        · rw [hWloc_toH3]
          exact (hOVloc.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
        · rw [hWloc_toH3]; exact fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩
        · exact fun qt hqt => hm.2.2.2.1 qt (hsubH hqt)
        · intro r
          exact ⟨(hm.2.2.2.2.1 r).1.mono hsubH, fun qt hqt c hc => (hm.2.2.2.2.1 r).2 qt (hsubH hqt) c hc⟩
        · exact fun K hK hKsub => hm.2.2.2.2.2 K hK (hKsub.trans hsubH)
      have h1 := h1c V_loc rZQ rThQ W_loc mQ d Q m1 hOVloc hrZQ hrThQ hOWloc
        (fun x hx => ⟨hx.1.2, hx.2, hx.1.1⟩) hQloc (hm_loc m1 hm1) k pt hpt_loc
      have h2 := h1c V_loc rZQ rThQ W_loc mQ d Q m2 hOVloc hrZQ hrThQ hOWloc
        (fun x hx => ⟨hx.1.2, hx.2, hx.1.1⟩) hQloc (hm_loc m2 hm2) k pt hpt_loc
      have hAct_eq : opStdModAct mQ d Q m1 k pt.1 pt.2 = opStdModAct mQ d Q m2 k pt.1 pt.2 := by
        simp only [opStdModAct, opModOfH3Form]
        split_ifs with hkd
        · have hActC := (hG1.2.2.2.1 V_loc rZQ rThQ hOVloc hrZQ hrThQ).2.1 mQ Q Q
            (opModToH3Form d m1) (opModToH3Form d m2) (fun _ _ _ => rfl)
            (fun r qt hqt => by
              have hqt' : ((qt.1 0, qt.1 1), qt.2) ∈ W_t := by
                have hq : (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 := by funext i; fin_cases i <;> rfl
                exact ⟨by rw [hq]; exact hqt.1.2, hqt.2⟩
              exact hm12 (d - (r : ℤ)) ((qt.1 0, qt.1 1), qt.2) hqt')
          exact hActC (mQ + d - k).toNat (![pt.1.1, pt.1.2], pt.2) ⟨⟨hqVQ, hpt.1⟩, hpt.2⟩
        · rfl
      exact h1.trans (hAct_eq.trans h2.symm)
    · simp only [h4GermStdModAct, hQ, ↓reduceDIte]
  -- Step 1: opModGen0 is analytic of order 0 on W_s.
  have hGen_ana : opModIsAnalytic 0 W_s opModGen0 := by
    refine ⟨fun k hk _ _ => by simp [opModGen0, ne_of_gt hk], ?_⟩
    rw [hToH3_Ws]
    have hEqGen : opModToH3Form 0 opModGen0 = g1ModGen := by
      funext r q t
      simp only [opModToH3Form, opModGen0, g1ModGen]
      by_cases hr : r = 0
      · subst hr; simp
      · simp [hr]
    rw [hEqGen]
    exact (hG1.1.2.1 V_s hOVs).1
  have hF2Gen_ana : opModIsAnalytic 0 W_t (F2 opModGen0) := hSemi2.2.2.2.1 0 opModGen0 hGen_ana
  have hF1Gen_ana : opModIsAnalytic 0 W_t (F1 opModGen0) := hSemi1.2.2.2.1 0 opModGen0 hGen_ana
  let h_op : OpModSec := F1Inv (F2 opModGen0)
  have hh_ana : opModIsAnalytic 0 W_s h_op := (hInvR 0 _ hF2Gen_ana).1
  have hF1h_eq : opModEqOn W_t (F1 h_op) (F2 opModGen0) := (hInvR 0 _ hF2Gen_ana).2
  have hZero_ana : ∀ d : ℤ, opModIsAnalytic d W_s (fun _ _ _ => (0 : ℂ)) := fun d => by
    refine ⟨fun _ _ _ _ => rfl, ?_⟩
    rw [hToH3_Ws]
    refine ⟨(hOVs.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd),
      fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩, fun qt hqt => hqt.2,
      fun r => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp [h3ModPiece, opModToH3Form]⟩,
      fun _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => by simp [opModToH3Form]⟩⟩
  have hZero_ana_t : ∀ d : ℤ, opModIsAnalytic d W_t (fun _ _ _ => (0 : ℂ)) := fun d => by
    refine ⟨fun _ _ _ _ => rfl, ?_⟩
    rw [hToH3_Wt]
    refine ⟨(hOVt.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd),
      fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩, fun qt hqt => hqt.2,
      fun r => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp [h3ModPiece, opModToH3Form]⟩,
      fun _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => by simp [opModToH3Form]⟩⟩
  have hF_zero : ∀ (F : OpModSec → OpModSec),
      h4IsOpModSemiOn (h3Tube V_s rZ rTheta) W_s W_t h4GermStdModAct h4GermStdModAct ψ F →
      ∀ d : ℤ, opModEqOn W_t (F (fun _ _ _ => 0)) (fun _ _ _ => 0) := fun F hSF d k pt hpt => by
    have hsm := hSF.2.2.1 d 0 (fun _ _ _ => 0) (hZero_ana d) k pt hpt
    have heq0 : opModSmul (0 : ℂ) (fun _ _ _ => (0 : ℂ)) = (fun _ _ _ => (0 : ℂ)) := by
      funext a b c; simp [opModSmul]
    rw [heq0] at hsm
    simpa [opModSmul] using hsm
  have hTube_sub : h3Tube V_s rZ rTheta ⊆ f1ConicSector := fun q hq => hq.1
  have hTube_ana : ∀ (P : F1ZSym), f1ZIsAnalytic 1 f1ConicSector P →
      f1ZIsAnalytic 1 (h3Tube V_s rZ rTheta) P := fun P hP => by
    have hOt : IsOpen (h3Tube V_s rZ rTheta) := by
      have hc_q : Continuous h3BaseQ := continuous_pi fun i => by
        fin_cases i
        · exact (continuous_apply 1).comp continuous_fst
        · exact (continuous_apply 2).comp continuous_fst
      have h1 : IsOpen {z : F1PhasePt | z.2 0 ≠ 0} :=
        isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
      have h2 : IsOpen {z : F1PhasePt | h3BaseQ z ∈ V_s} := hOVs.preimage hc_q
      have h3 : IsOpen {z : F1PhasePt | ‖z.1 0‖ < rZ} :=
        isOpen_lt ((continuous_apply 0).comp continuous_fst).norm continuous_const
      have h4 : IsOpen {z : F1PhasePt | z.2 0 ≠ 0 ∧ ‖z.2 1 / z.2 0‖ < rTheta} :=
        isOpen_iff_mem_nhds.mpr fun z ⟨hz0, hz1⟩ => by
          have hc : ContinuousAt (fun w : F1PhasePt => ‖w.2 1 / w.2 0‖) z :=
            (((continuous_apply 1).comp continuous_snd).continuousAt.div
              ((continuous_apply 0).comp continuous_snd).continuousAt hz0).norm
          exact Filter.inter_mem (h1.mem_nhds hz0) (hc.eventually (gt_mem_nhds hz1))
      have h5 : IsOpen {z : F1PhasePt | z.2 0 ≠ 0 ∧ ‖z.2 2 / z.2 0‖ < rTheta} :=
        isOpen_iff_mem_nhds.mpr fun z ⟨hz0, hz2⟩ => by
          have hc : ContinuousAt (fun w : F1PhasePt => ‖w.2 2 / w.2 0‖) z :=
            (((continuous_apply 2).comp continuous_snd).continuousAt.div
              ((continuous_apply 0).comp continuous_snd).continuousAt hz0).norm
          exact Filter.inter_mem (h1.mem_nhds hz0) (hc.eventually (gt_mem_nhds hz2))
      have heq : h3Tube V_s rZ rTheta =
          {z | z.2 0 ≠ 0} ∩ {z | h3BaseQ z ∈ V_s} ∩ {z | ‖z.1 0‖ < rZ} ∩
            {z | z.2 0 ≠ 0 ∧ ‖z.2 1 / z.2 0‖ < rTheta} ∩
            {z | z.2 0 ≠ 0 ∧ ‖z.2 2 / z.2 0‖ < rTheta} := by
        ext z; simp only [h3Tube, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [heq]; exact (((h1.inter h2).inter h3).inter h4).inter h5
    have hCt : f1IsConic (h3Tube V_s rZ rTheta) := fun z hz c hc => by
      refine ⟨mul_ne_zero hc hz.1, hz.2.1, hz.2.2.1, ?_, ?_⟩
      · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hz.2.2.2.1
      · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hz.2.2.2.2
    exact ⟨fun d hd q hq => hP.1 d hd q (hTube_sub hq), hOt, hCt,
      fun r => ⟨(hP.2.2.2.1 r).1.mono hTube_sub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hTube_sub hq) c hc⟩,
      fun K hK hKsub => hP.2.2.2.2 K hK (hKsub.trans hTube_sub)⟩
  -- Step 2: h_op is annihilated by g1OpP0, g1OpDq 0, g1OpDq 1.
  have hAnnih : ∀ (P : F1ZSym), f1ZIsAnalytic 1 f1ConicSector P →
      g1ModEqOn (g1ConeDom V_s) (g1Act 1 P g1ModGen) g1ModZero →
      g1ModEqOn (g1ConeDom V_s) (g1Act 1 P (opModToH3Form 0 h_op)) g1ModZero := by
    intro P hP hPgen
    have hPt : f1ZIsAnalytic 1 (h3Tube V_s rZ rTheta) P := hTube_ana P hP
    have hEqGen : opModToH3Form 0 opModGen0 = g1ModGen := by
      funext r q t
      simp only [opModToH3Form, opModGen0, g1ModGen]
      by_cases hr : r = 0
      · subst hr; simp
      · simp [hr]
    have hPGen_zero : opModEqOn W_s (h4GermStdModAct P opModGen0) (fun _ _ _ => 0) := by
      intro k pt hpt
      rw [h1c V_s rZ rTheta W_s 1 0 P opModGen0 hOVs hrZ hrTh hOWs (fun x hx => ⟨hx.2, hx.1⟩) hPt hGen_ana k pt hpt]
      simp only [opStdModAct, opModOfH3Form, hEqGen]
      split_ifs with hk
      · exact hPgen _ (![pt.1.1, pt.1.2], pt.2) ⟨hpt.1, hpt.2⟩
      · rfl
    have hPGen_ana : opModIsAnalytic 1 W_s (h4GermStdModAct P opModGen0) := by
      have hstd_ana : opModIsAnalytic 1 W_s (opStdModAct 1 0 P opModGen0) := by
        refine ⟨fun k hk x hx => by simp [opStdModAct, opModOfH3Form, not_le.mpr hk], ?_⟩
        rw [hToH3_Ws]
        have hGen_g1 : g1ModIsAnalytic 0 (g1ConeDom V_s) (opModToH3Form 0 opModGen0) := by
          change h3ModIsAnalytic 0 (h3ConeDom V_s) (opModToH3Form 0 opModGen0)
          rw [← hToH3_Ws]; exact hGen_ana.2
        have hact := (hG1.2.2.2.1 V_s rZ rTheta hOVs hrZ hrTh).1 1 0 P (opModToH3Form 0 opModGen0)
          hPt hGen_g1
        have heq : opModToH3Form 1 (opStdModAct 1 0 P opModGen0) =
            g1Act 1 P (opModToH3Form 0 opModGen0) := by
          funext r q t
          have hle : (1 : ℤ) - (r : ℤ) ≤ 1 + 0 := by omega
          have hnat : (1 + 0 - (1 - (r : ℤ))).toNat = r := by omega
          have hq : (![q 0, q 1] : H3ModQ) = q := by funext i; fin_cases i <;> rfl
          simp only [opModToH3Form, opStdModAct, opModOfH3Form, hle, hnat, hq, ↓reduceIte]
          rfl
        rw [heq]; exact hact
      have heq := h1c V_s rZ rTheta W_s 1 0 P opModGen0 hOVs hrZ hrTh hOWs
        (fun x hx => ⟨hx.2, hx.1⟩) hPt hGen_ana
      refine ⟨fun k hk x hx => (heq k x hx).trans (hstd_ana.1 k hk x hx),
        hstd_ana.2.1, hstd_ana.2.2.1, hstd_ana.2.2.2.1, fun r => ⟨?_, ?_⟩, ?_⟩
      · exact (hstd_ana.2.2.2.2.1 r).1.congr hstd_ana.2.1 (fun x hx => (heq _ _ hx).symm)
      · intro qt hqt c hc
        have hqt' : (qt.1, c * qt.2) ∈ opModToH3Set W_s := hstd_ana.2.2.1 qt hqt c hc
        change h4GermStdModAct P opModGen0 (1 - r) (qt.1 0, qt.1 1) (c * qt.2) =
          c ^ (1 - (r : ℤ)) * h4GermStdModAct P opModGen0 (1 - r) (qt.1 0, qt.1 1) qt.2
        rw [heq _ _ hqt', heq _ _ hqt]
        exact (hstd_ana.2.2.2.2.1 r).2 qt hqt c hc
      · intro K hK hKsub
        obtain ⟨M, A, hM, hA, hbd⟩ := hstd_ana.2.2.2.2.2 K hK hKsub
        exact ⟨M, A, hM, hA, fun r qt hqt => by
          change ‖h4GermStdModAct P opModGen0 (1 - r) (qt.1 0, qt.1 1) qt.2‖ ≤ _
          rw [heq _ _ (hKsub hqt)]
          exact hbd r qt hqt⟩
    have hPh_ana : opModIsAnalytic 1 W_s (h4GermStdModAct P h_op) := by
      have hstd_ana : opModIsAnalytic 1 W_s (opStdModAct 1 0 P h_op) := by
        refine ⟨fun k hk x hx => by simp [opStdModAct, opModOfH3Form, not_le.mpr hk], ?_⟩
        rw [hToH3_Ws]
        have hh_g1 : g1ModIsAnalytic 0 (g1ConeDom V_s) (opModToH3Form 0 h_op) := by
          change h3ModIsAnalytic 0 (h3ConeDom V_s) (opModToH3Form 0 h_op)
          rw [← hToH3_Ws]; exact hh_ana.2
        have hact := (hG1.2.2.2.1 V_s rZ rTheta hOVs hrZ hrTh).1 1 0 P (opModToH3Form 0 h_op)
          hPt hh_g1
        have heq : opModToH3Form 1 (opStdModAct 1 0 P h_op) =
            g1Act 1 P (opModToH3Form 0 h_op) := by
          funext r q t
          have hle : (1 : ℤ) - (r : ℤ) ≤ 1 + 0 := by omega
          have hnat : (1 + 0 - (1 - (r : ℤ))).toNat = r := by omega
          have hq : (![q 0, q 1] : H3ModQ) = q := by funext i; fin_cases i <;> rfl
          simp only [opModToH3Form, opStdModAct, opModOfH3Form, hle, hnat, hq, ↓reduceIte]
          rfl
        rw [heq]; exact hact
      have heq := h1c V_s rZ rTheta W_s 1 0 P h_op hOVs hrZ hrTh hOWs
        (fun x hx => ⟨hx.2, hx.1⟩) hPt hh_ana
      refine ⟨fun k hk x hx => (heq k x hx).trans (hstd_ana.1 k hk x hx),
        hstd_ana.2.1, hstd_ana.2.2.1, hstd_ana.2.2.2.1, fun r => ⟨?_, ?_⟩, ?_⟩
      · exact (hstd_ana.2.2.2.2.1 r).1.congr hstd_ana.2.1 (fun x hx => (heq _ _ hx).symm)
      · intro qt hqt c hc
        have hqt' : (qt.1, c * qt.2) ∈ opModToH3Set W_s := hstd_ana.2.2.1 qt hqt c hc
        change h4GermStdModAct P h_op (1 - r) (qt.1 0, qt.1 1) (c * qt.2) =
          c ^ (1 - (r : ℤ)) * h4GermStdModAct P h_op (1 - r) (qt.1 0, qt.1 1) qt.2
        rw [heq _ _ hqt', heq _ _ hqt]
        exact (hstd_ana.2.2.2.2.1 r).2 qt hqt c hc
      · intro K hK hKsub
        obtain ⟨M, A, hM, hA, hbd⟩ := hstd_ana.2.2.2.2.2 K hK hKsub
        exact ⟨M, A, hM, hA, fun r qt hqt => by
          change ‖h4GermStdModAct P h_op (1 - r) (qt.1 0, qt.1 1) qt.2‖ ≤ _
          rw [heq _ _ (hKsub hqt)]
          exact hbd r qt hqt⟩
    have hF1_Ph_zero : opModEqOn W_t (F1 (h4GermStdModAct P h_op)) (fun _ _ _ => 0) := by
      intro k pt hpt
      have h1 := hSemi1.2.2.2.2 1 0 P h_op hPt hh_ana k pt hpt
      have h2 := hGerm_congr_Wt (ψ P) 0 (F1 h_op) (F2 opModGen0)
        (hSemi1.2.2.2.1 0 h_op hh_ana) hF2Gen_ana hF1h_eq k pt hpt
      have h3 := (hSemi2.2.2.2.2 1 0 P opModGen0 hPt hGen_ana k pt hpt).symm
      have h4 := hSemi2.1 1 _ _ hPGen_ana (hZero_ana 1) hPGen_zero k pt hpt
      have h5 := hF_zero F2 hSemi2 1 k pt hpt
      exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
    have hPh_zero : opModEqOn W_s (h4GermStdModAct P h_op) (fun _ _ _ => 0) := by
      intro k pt hpt
      have h1 := (hInvL 1 _ hPh_ana k pt hpt).symm
      have h2 := hInvCongr 1 _ _ (hSemi1.2.2.2.1 1 _ hPh_ana) (hZero_ana_t 1) hF1_Ph_zero k pt hpt
      have h3 : F1Inv (fun _ _ _ => 0) k pt.1 pt.2 = 0 := by
        have h0 := (hInvL 1 (fun _ _ _ => 0) (hZero_ana 1) k pt hpt).symm
        have h0' := hInvCongr 1 _ _ (hSemi1.2.2.2.1 1 _ (hZero_ana 1)) (hZero_ana_t 1)
          (hF_zero F1 hSemi1 1) k pt hpt
        exact h0'.symm.trans h0.symm
      exact h1.trans (h2.trans h3)
    intro r qt hqt
    have hpt : ((qt.1 0, qt.1 1), qt.2) ∈ W_s := by
      have hq : (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 := by funext i; fin_cases i <;> rfl
      exact ⟨by rw [hq]; exact hqt.1, hqt.2⟩
    have h1 := h1c V_s rZ rTheta W_s 1 0 P h_op hOVs hrZ hrTh hOWs
      (fun x hx => ⟨hx.2, hx.1⟩) hPt hh_ana (1 - (r : ℤ)) _ hpt
    have h2 := hPh_zero (1 - (r : ℤ)) _ hpt
    have hstd := h1.symm.trans h2
    have hle : (1 : ℤ) - (r : ℤ) ≤ 1 + 0 := by omega
    have hnat : (1 + 0 - (1 - (r : ℤ))).toNat = r := by omega
    have hq : (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 := by funext i; fin_cases i <;> rfl
    simp only [opStdModAct, opModOfH3Form, hle, hnat, hq, ↓reduceIte] at hstd
    exact hstd
  -- Step 3: Schur's lemma (T_g_3 Clause 3d) forces h_op = c • opModGen0 on W_s.
  have hP0_ann := hAnnih g1OpP0 hG1.1.2.2.1 (hG1.1.2.1 V_s hOVs).2.1
  have hDq_ann : ∀ i : Fin 2, g1ModEqOn (g1ConeDom V_s)
      (g1Act 1 (g1OpDq i) (opModToH3Form 0 h_op)) g1ModZero := fun i =>
    hAnnih (g1OpDq i) (hG1.1.2.2.2.1 i) ((hG1.1.2.1 V_s hOVs).2.2.1 i)
  have hh_g1_all : g1ModIsAnalytic 0 (g1ConeDom V_s) (opModToH3Form 0 h_op) := by
    change h3ModIsAnalytic 0 (h3ConeDom V_s) (opModToH3Form 0 h_op)
    rw [← hToH3_Ws]; exact hh_ana.2
  obtain ⟨c, hc⟩ := hG3.2.2.1.2.2.2.1 V_s (opModToH3Form 0 h_op) hOVs hPVs hNEVs
    hh_g1_all hP0_ann hDq_ann
  have hh_smul : opModEqOn W_s h_op (opModSmul c opModGen0) := by
    intro k pt hpt
    by_cases hk : k ≤ 0
    · set r := (0 - k).toNat
      have hr : (0 : ℤ) - (r : ℤ) = k := by omega
      have hqt : (![pt.1.1, pt.1.2], pt.2) ∈ g1ConeDom V_s := ⟨hpt.1, hpt.2⟩
      have hcr := hc r _ hqt
      simp only [opModToH3Form, g1ModSmul, g1ModGen, hr, opModSmul, opModGen0] at hcr ⊢
      by_cases hk0 : k = 0
      · subst hk0; simp [r] at hcr ⊢; exact hcr
      · have hr0 : r ≠ 0 := by omega
        simp [hk0, hr0] at hcr ⊢; exact hcr
    · push Not at hk
      rw [hh_ana.1 k hk pt hpt]
      simp [opModSmul, opModGen0, ne_of_gt hk]
  have hSmulGen_ana : opModIsAnalytic 0 W_s (opModSmul c opModGen0) := by
    refine ⟨fun k hk pt hpt => by simp [opModSmul, opModGen0, ne_of_gt hk], ?_⟩
    rw [hToH3_Ws]
    have hsm : opModToH3Form 0 (opModSmul c opModGen0) = g1ModSmul c g1ModGen := by
      funext r q t
      simp only [opModToH3Form, opModSmul, opModGen0, g1ModSmul, g1ModGen]
      by_cases hr : r = 0
      · subst hr; simp
      · simp [hr]
    rw [hsm]
    have hg0 := (hG1.1.2.1 V_s hOVs).1
    refine ⟨hg0.1, hg0.2.1, hg0.2.2.1, fun r => ⟨fun qt hqt => analyticAt_const.mul ((hg0.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change c * g1ModPiece g1ModGen r (qt.1, s * qt.2) = s ^ (0 - (r : ℤ)) * (c * g1ModPiece g1ModGen r qt)
        rw [(hg0.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
      fun K hK hKsub => by
        obtain ⟨M, A, hM, hA, hbd⟩ := hg0.2.2.2.2 K hK hKsub
        exact ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => by
          change ‖c * g1ModGen r qt.1 qt.2‖ ≤ _
          rw [norm_mul, mul_assoc, mul_assoc]
          have hbd' := hbd r qt hqt
          rw [mul_assoc] at hbd'
          exact mul_le_mul_of_nonneg_left hbd' (norm_nonneg c)⟩⟩
  -- Step 4: Match principal symbol at pt0 to conclude c = 1.
  have hF2_eq_cF1 : opModEqOn W_t (F2 opModGen0) (opModSmul c (F1 opModGen0)) := by
    intro k pt hpt
    have h1 := (hF1h_eq k pt hpt).symm
    have h2 := hSemi1.1 0 h_op (opModSmul c opModGen0) hh_ana hSmulGen_ana hh_smul k pt hpt
    have h3 := hSemi1.2.2.1 0 c opModGen0 hGen_ana k pt hpt
    exact h1.trans (h2.trans h3)
  obtain ⟨pt0, hpt0_mem, hF1_ne, hEq0⟩ := hpt0
  have hc1 : c = 1 := by
    have hev := hF2_eq_cF1 0 pt0 hpt0_mem
    simp only [opModPrincipal, opModSmul] at hF1_ne hEq0 hev
    rw [hEq0] at hev
    exact mul_right_cancel₀ hF1_ne (by simpa using hev.symm)
  have hF2Gen_eq_F1Gen : opModEqOn W_t (F2 opModGen0) (F1 opModGen0) := fun k pt hpt => by
    have := hF2_eq_cF1 k pt hpt
    simpa [hc1, opModSmul] using this
  -- Step 5: Extend from opModGen0 to all analytic sections v of any order d via g1FormToSym.
  intro d v hv
  let Pv : F1ZSym := g1FormToSym d (opModToH3Form d v)
  have hv_g1 : g1ModIsAnalytic d (g1ConeDom V_s) (opModToH3Form d v) := by
    change h3ModIsAnalytic d (h3ConeDom V_s) (opModToH3Form d v)
    rw [← hToH3_Ws]; exact hv.2
  have hZ0_ana : f1ZIsAnalytic d (g1Tube V_s rZ rTheta) f1ZZero := by
    have hOt := (hTube_ana g1OpP0 hG1.1.2.2.1).2.1
    have hCt := (hTube_ana g1OpP0 hG1.1.2.2.1).2.2.1
    exact ⟨fun _ _ _ _ => rfl, hOt, hCt,
      fun r => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩,
      fun _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩
  have hDiv := (hG1.2.2.1 V_s rZ rTheta d f1ZZero hOVs hrZ hrTh hZ0_ana).2.2.2.2.2.2.1
    (opModToH3Form d v) hv_g1
  have hPv_ana : f1ZIsAnalytic d (h3Tube V_s rZ rTheta) Pv := hDiv.1
  have hPv_act : opModEqOn W_s (h4GermStdModAct Pv opModGen0) v := by
    intro k pt hpt
    rw [h1c V_s rZ rTheta W_s d 0 Pv opModGen0 hOVs hrZ hrTh hOWs
      (fun x hx => ⟨hx.2, hx.1⟩) hPv_ana hGen_ana k pt hpt]
    have hEqGen : opModToH3Form 0 opModGen0 = g1ModGen := by
      funext r q t
      simp only [opModToH3Form, opModGen0, g1ModGen]
      by_cases hr : r = 0
      · subst hr; simp
      · simp [hr]
    simp only [opStdModAct, opModOfH3Form, hEqGen, add_zero]
    by_cases hkd : k ≤ d
    · simp only [hkd, ↓reduceIte]
      have hqt : (![pt.1.1, pt.1.2], pt.2) ∈ g1ConeDom V_s := ⟨hpt.1, hpt.2⟩
      have heq := hDiv.2 (d - k).toNat _ hqt
      have hsub : d - ((d - k).toNat : ℤ) = k := by omega
      simp only [opModToH3Form, hsub, Matrix.cons_val_zero, Matrix.cons_val_one] at heq
      exact heq
    · simp only [hkd, ↓reduceIte]
      exact (hv.1 k (lt_of_not_ge hkd) pt hpt).symm
  have hPv_act_ana : opModIsAnalytic d W_s (h4GermStdModAct Pv opModGen0) := by
    refine ⟨fun k hk pt hpt => (hPv_act k pt hpt).trans (hv.1 k hk pt hpt),
      hv.2.1, hv.2.2.1, hv.2.2.2.1, fun r => ⟨?_, ?_⟩, ?_⟩
    · exact (hv.2.2.2.2.1 r).1.congr hv.2.1 (fun qt hqt => (hPv_act _ _ hqt).symm)
    · intro qt hqt s hs
      have hqt' : (qt.1, s * qt.2) ∈ opModToH3Set W_s := hv.2.2.1 qt hqt s hs
      change h4GermStdModAct Pv opModGen0 (d - r) (qt.1 0, qt.1 1) (s * qt.2) =
        s ^ (d - (r : ℤ)) * h4GermStdModAct Pv opModGen0 (d - r) (qt.1 0, qt.1 1) qt.2
      rw [hPv_act _ _ hqt', hPv_act _ _ hqt]
      exact (hv.2.2.2.2.1 r).2 qt hqt s hs
    · intro K hK hKsub
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hK hKsub
      exact ⟨M, A, hM, hA, fun r qt hqt => by
        change ‖h4GermStdModAct Pv opModGen0 (d - r) (qt.1 0, qt.1 1) qt.2‖ ≤ _
        rw [hPv_act _ _ (hKsub hqt)]
        exact hbd r qt hqt⟩
  intro k pt hpt
  have h1 := (hSemi2.1 d _ _ hPv_act_ana hv hPv_act k pt hpt).symm
  have h2 := hSemi2.2.2.2.2 d 0 Pv opModGen0 hPv_ana hGen_ana k pt hpt
  have h3 := hGerm_congr_Wt (ψ Pv) 0 (F2 opModGen0) (F1 opModGen0)
    hF2Gen_ana hF1Gen_ana hF2Gen_eq_F1Gen k pt hpt
  have h4 := (hSemi1.2.2.2.2 d 0 Pv opModGen0 hPv_ana hGen_ana k pt hpt).symm
  have h5 := hSemi1.1 d _ _ hPv_act_ana hv hPv_act k pt hpt
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-! ### Block 3.0: Shared Sheaf-Local Transport, Gluing, and `T_f_8` Rigidity Helpers -/

private lemma h4b2_f1ZIsAnalytic_mono_set {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVopen : IsOpen V) (hVcon : f1IsConic V) (hVU : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hVU hq), hVopen, hVcon, fun r => ?_, fun K hK hKV => ?_⟩
  · refine ⟨(hP.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hP.2.2.2.1 r).2 q (hVU hq) c hc⟩
  · exact hP.2.2.2.2 K hK (hKV.trans hVU)

private lemma h4b2_f1ZIsAnalytic_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hEq : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q := by
  refine ⟨fun d hd q hq => by rw [← hEq d q hq]; exact hP.1 d hd q hq,
    hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · refine ⟨(hP.2.2.2.1 r).1.congr hP.2.1 (fun q hq => hEq (m - r) q hq),
      fun q hq c hc => by
        change Q (m - r) q.1 (c • q.2) = c ^ (m - (r : ℤ)) * Q (m - r) q.1 q.2
        rw [← hEq (m - r) (q.1, c • q.2) (hP.2.2.1 q hq c hc), ← hEq (m - r) q hq]
        exact (hP.2.2.2.1 r).2 q hq c hc⟩
  · obtain ⟨M, A, hM, hA, hbd⟩ := hP.2.2.2.2 K hK hKU
    exact ⟨M, A, hM, hA, fun r q hq => by
      change ‖Q (m - r) q.1 q.2‖ ≤ _
      rw [← hEq (m - r) q (hKU hq)]
      exact hbd r q hq⟩

private lemma h4b2_f1ZIsAnalytic_mono_order {m m' : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hle : m ≤ m') (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m' U P := by
  set k : ℕ := (m' - m).toNat
  have hk : m' - (k : ℤ) = m := by omega
  refine ⟨fun d hd q hq => hP.1 d (by omega) q hq, hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · by_cases hr : r < k
    · have hgt : m < m' - (r : ℤ) := by omega
      have hzero : Set.EqOn (f1Piece (f1ToDrop m' P) r) (fun _ => (0 : ℂ)) U :=
        fun q hq => hP.1 (m' - r) hgt q hq
      exact ⟨(analyticOnNhd_const (v := (0 : ℂ))).congr hP.2.1 (fun q hq => (hzero hq).symm),
        fun q hq c hc => by
          rw [hzero (hP.2.2.1 q hq c hc), hzero hq, mul_zero]⟩
    · have hge : k ≤ r := Nat.le_of_not_lt hr
      have hsub : m' - (r : ℤ) = m - ((r - k : ℕ) : ℤ) := by omega
      have heq : f1Piece (f1ToDrop m' P) r = f1Piece (f1ToDrop m P) (r - k) := by
        funext q; simp only [f1Piece, f1ToDrop, hsub]
      rw [heq, hsub]
      exact hP.2.2.2.1 (r - k)
  · obtain ⟨M, A, hM, hA, hbd⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨M * max 1 A⁻¹ ^ k, max 1 A, by positivity, by positivity, fun r q hq => ?_⟩
    by_cases hr : r < k
    · have hgt : m < m' - (r : ℤ) := by omega
      change ‖P (m' - r) q.1 q.2‖ ≤ _
      rw [hP.1 (m' - r) hgt q (hKU hq), norm_zero]
      positivity
    · have hge : k ≤ r := Nat.le_of_not_lt hr
      have hsub : m' - (r : ℤ) = m - ((r - k : ℕ) : ℤ) := by omega
      change ‖P (m' - r) q.1 q.2‖ ≤ _
      rw [hsub]
      have h1 := hbd (r - k) q hq
      have hfact : ((r - k).factorial : ℝ) ≤ (r.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.sub_le r k)
      have hA1 : A ≤ max 1 A := le_max_right 1 A
      have hA_pow : A ^ (r - k) ≤ (max 1 A) ^ (r - k) :=
        pow_le_pow_left₀ (le_of_lt hA) hA1 _
      have h1le : (1 : ℝ) ≤ max 1 A := le_max_left 1 A
      have hA_pow2 : (max 1 A) ^ (r - k) ≤ (max 1 A) ^ r :=
        pow_le_pow_right₀ h1le (Nat.sub_le r k)
      have h1le_inv : (1 : ℝ) ≤ max 1 A⁻¹ ^ k := one_le_pow₀ (le_max_left 1 A⁻¹)
      calc ‖P (m - ((r - k : ℕ) : ℤ)) q.1 q.2‖
          ≤ M * A ^ (r - k) * ((r - k).factorial : ℝ) := h1
        _ ≤ M * (max 1 A) ^ r * (r.factorial : ℝ) := by
            gcongr; exact hA_pow.trans hA_pow2
        _ = M * 1 * (max 1 A) ^ r * (r.factorial : ℝ) := by ring
        _ ≤ M * max 1 A⁻¹ ^ k * (max 1 A) ^ r * (r.factorial : ℝ) := by gcongr

private lemma h4b2_f1ZIsAnalytic_zero (m : ℤ) {U : Set F1PhasePt}
    (hOpen : IsOpen U) (hCon : f1IsConic U) : f1ZIsAnalytic m U f1ZZero :=
  ⟨fun _ _ _ _ => rfl, hOpen, hCon,
    fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩,
    fun _ _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩

private lemma h4b2_f1ZIsAnalytic_one {U : Set F1PhasePt}
    (hOpen : IsOpen U) (hCon : f1IsConic U) : f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd _ _ => by
      have hnot : ¬ d ≤ 0 := by omega
      simp [f1ZOne, f1OfDrop, hnot],
    hOpen, hCon, fun r => ?_, fun _ _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩⟩
  · cases r with
    | zero =>
        refine ⟨(analyticOnNhd_const (v := (1 : ℂ))).congr hOpen
            (fun _ _ => by simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]),
          fun _ _ c hc => by simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]⟩
    | succ r =>
        have hzero : ∀ q : F1PhasePt, f1Piece (f1ToDrop 0 f1ZOne) (r + 1) q = 0 := fun q => by
          simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
        refine ⟨(analyticOnNhd_const (v := (0 : ℂ))).congr hOpen (fun q _ => (hzero q).symm),
          fun q _ _ _ => by simp [hzero]⟩
  · cases r with
    | zero => simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    | succ r =>
        have h0 : f1ToDrop 0 f1ZOne (r + 1) q.1 q.2 = 0 := by
          simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
        rw [h0, norm_zero]
        positivity

private lemma h4b2_f1ZIsAnalytic_add {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZAdd P Q) := by
  refine ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · refine ⟨(hP.2.2.2.1 r).1.add (hQ.2.2.2.1 r).1, fun q hq c hc => by
      have h1 := (hP.2.2.2.1 r).2 q hq c hc
      have h2 := (hQ.2.2.2.1 r).2 q hq c hc
      simp only [f1Piece, f1ToDrop] at h1 h2
      change P (m - r) q.1 (c • q.2) + Q (m - r) q.1 (c • q.2) =
        c ^ (m - (r : ℤ)) * (P (m - r) q.1 q.2 + Q (m - r) q.1 q.2)
      rw [h1, h2]; ring⟩
  · obtain ⟨M1, A1, hM1, hA1, hb1⟩ := hP.2.2.2.2 K hK hKU
    obtain ⟨M2, A2, hM2, hA2, hb2⟩ := hQ.2.2.2.2 K hK hKU
    refine ⟨M1 + M2, max A1 A2, by linarith, lt_max_of_lt_left hA1, fun r q hq => ?_⟩
    have h1 := hb1 r q hq
    have h2 := hb2 r q hq
    have hA1' : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r
    have hA2' : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r
    calc ‖f1ToDrop m (f1ZAdd P Q) r q.1 q.2‖
        ≤ ‖f1ToDrop m P r q.1 q.2‖ + ‖f1ToDrop m Q r q.1 q.2‖ := norm_add_le _ _
      _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add h1 h2
      _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by gcongr
      _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring

private lemma h4b2_f1ZIsAnalytic_smul {m : ℤ} {U : Set F1PhasePt} (c : ℂ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m U (f1ZSmul c P) := by
  refine ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · refine ⟨analyticOnNhd_const.mul (hP.2.2.2.1 r).1, fun q hq s hs => by
      have h1 := (hP.2.2.2.1 r).2 q hq s hs
      simp only [f1Piece, f1ToDrop] at h1
      change c * P (m - r) q.1 (s • q.2) = s ^ (m - (r : ℤ)) * (c * P (m - r) q.1 q.2)
      rw [h1]; ring⟩
  · obtain ⟨M, A, hM, hA, hb⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨‖c‖ * M, A, by positivity, hA, fun r q hq => ?_⟩
    calc ‖f1ToDrop m (f1ZSmul c P) r q.1 q.2‖
        = ‖c‖ * ‖f1ToDrop m P r q.1 q.2‖ := norm_mul _ _
      _ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hb r q hq) (norm_nonneg c)
      _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring

private lemma h4b2_f1ZIsAnalytic_q0 (m : ℤ) {U : Set F1PhasePt}
    (hOpen : IsOpen U) (hCon : f1IsConic U) {H : F1PhasePt → ℂ}
    (hAna : AnalyticOnNhd ℂ H U) (hHom : f1IsHomog m U H) :
    f1ZIsAnalytic m U (f1OfDrop m (f1DropQ0 H)) := by
  refine ⟨fun d hd _ _ => by simp [f1OfDrop, show ¬ d ≤ m by omega],
    hOpen, hCon, fun r => ?_, fun K hK hKU => ?_⟩
  · cases r with
    | zero =>
        have heq : f1Piece (f1ToDrop m (f1OfDrop m (f1DropQ0 H))) 0 = H := by
          funext q; simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
        rw [heq]; simpa using ⟨hAna, hHom⟩
    | succ r =>
        have hzero : f1Piece (f1ToDrop m (f1OfDrop m (f1DropQ0 H))) (r + 1) = fun _ => 0 := by
          funext q
          simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
        rw [hzero]
        exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · have hcont : ContinuousOn (fun q => ‖H q‖) K :=
      continuous_norm.comp_continuousOn (hAna.continuousOn.mono hKU)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨max 0 M, 1, le_max_left _ _, zero_lt_one, fun r q hq => ?_⟩
    cases r with
    | zero =>
        have hval : f1ToDrop m (f1OfDrop m (f1DropQ0 H)) 0 q.1 q.2 = H q := by
          simp [f1ToDrop, f1OfDrop, f1DropQ0]
        rw [hval]
        simpa using (hM q hq).trans (le_max_right 0 M)
    | succ r =>
        have hval : f1ToDrop m (f1OfDrop m (f1DropQ0 H)) (r + 1) q.1 q.2 = 0 := by
          simp [f1ToDrop, f1OfDrop, f1DropQ0]
        rw [hval, norm_zero]
        positivity

private lemma h4b2_f1ZIsAnalytic_coordY {U : Set F1PhasePt}
    (hOpen : IsOpen U) (hCon : f1IsConic U) (i : Fin 3) :
    f1ZIsAnalytic 0 U (f1ZCoordY i) :=
  h4b2_f1ZIsAnalytic_q0 0 hOpen hCon
    (fun q _ => ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q)
    (fun _ _ _ _ => by simp)

private lemma h4b2_f1ZIsAnalytic_coordP {U : Set F1PhasePt}
    (hOpen : IsOpen U) (hCon : f1IsConic U) (i : Fin 3) :
    f1ZIsAnalytic 1 U (f1ZCoordP i) :=
  h4b2_f1ZIsAnalytic_q0 1 hOpen hCon
    (fun q _ => ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q)
    (fun _ _ _ _ => by simp)

private lemma h4b2_f1DropProd_congr {U : Set F1PhasePt} (hOpen : IsOpen U)
    {P1 P2 Q1 Q2 : F1DropSym}
    (hP : ∀ r, Set.EqOn (f1Piece P1 r) (f1Piece P2 r) U)
    (hQ : ∀ s, Set.EqOn (f1Piece Q1 s) (f1Piece Q2 s) U) :
    ∀ k, Set.EqOn (f1Piece (f1DropProd P1 Q1) k) (f1Piece (f1DropProd P2 Q2) k) U := by
  intro k q hq
  simp only [f1Piece, f1DropProd, f1MultiSum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
  rw [h4b2_f1IterP_congr hOpen _ (hP r) hq, h4b2_f1IterY_congr hOpen _ (hQ s) hq]

private lemma h4b2_f1ZProd_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (m n : ℤ)
    {P1 P2 Q1 Q2 : F1ZSym} (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop]
  split_ifs with hle
  · exact h4b2_f1DropProd_congr hOpen
      (fun r w hw => hP (m - r) w hw) (fun s w hw => hQ (n - s) w hw) (m + n - d).toNat hq
  · rfl

private lemma h4b2_f1ZAdjoint_congr {U : Set F1PhasePt} (hOpen : IsOpen U) (hCon : f1IsConic U)
    (m : ℤ) {P1 P2 : F1ZSym} (hP : f1ZEqOn U P1 P2) :
    f1ZEqOn U (f1ZAdjoint m P1) (f1ZAdjoint m P2) := by
  intro d q hq
  simp only [f1ZAdjoint, f1OfDrop]
  split_ifs with hle
  · simp only [f1DropAdjoint, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a0 _ =>
      Finset.sum_congr rfl fun a1 _ => ?_
    have hneg : Set.EqOn (f1NegMom (f1Piece (f1ToDrop m P1) r))
        (f1NegMom (f1Piece (f1ToDrop m P2) r)) U := fun w hw => by
      have hw' : (w.1, (-1 : ℂ) • w.2) ∈ U := hCon w hw (-1) (by norm_num)
      simpa [f1NegMom, f1Piece, f1ToDrop] using hP (m - r) (w.1, -w.2) (by simpa using hw')
    rw [h4b2_f1IterP_congr hOpen _ (h4b2_f1IterY_congr hOpen _ hneg) hq]
  · rfl

private lemma h4b2_f1IterP_const_zero_of_ne (α : Fin 3 → ℕ) (hα : α ≠ 0) (c : ℂ) :
    ∀ q, f1IterP α (fun _ => c) q = 0 := by
  have hzero : ∀ (i : Fin 3) (v : ℂ), f1DP i (fun _ => v) = fun _ => 0 := fun i v => by
    funext q; simp [f1DP]
  have hiter0 : ∀ (i : Fin 3) (n : ℕ), (f1DP i)^[n] (fun _ => (0 : ℂ)) = fun _ => 0 := by
    intro i n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, hzero, ih]
  have hiter_c : ∀ (i : Fin 3) (n : ℕ) (v : ℂ),
      (f1DP i)^[n] (fun _ => v) = if n = 0 then (fun _ => v) else (fun _ => 0) := by
    intro i n v; cases n with
    | zero => simp
    | succ n => simp [Function.iterate_succ_apply, hzero, hiter0]
  have hne : α 0 ≠ 0 ∨ α 1 ≠ 0 ∨ α 2 ≠ 0 := by
    by_contra h; push Not at h
    apply hα; funext i; fin_cases i <;> simp [h]
  intro q
  simp only [f1IterP]
  by_cases h0 : α 0 = 0
  · by_cases h1 : α 1 = 0
    · have h2 : α 2 ≠ 0 := by rcases hne with h | h | h; exact (h h0).elim; exact (h h1).elim; exact h
      simp [h0, h1, hiter_c, h2]
    · simp [h0, hiter_c, h1]
  · simp [hiter_c, h0]

private lemma h4b2_f1IterY_const_zero_of_ne (α : Fin 3 → ℕ) (hα : α ≠ 0) (c : ℂ) :
    ∀ q, f1IterY α (fun _ => c) q = 0 := by
  have hzero : ∀ (i : Fin 3) (v : ℂ), f1DY i (fun _ => v) = fun _ => 0 := fun i v => by
    funext q; simp [f1DY]
  have hiter0 : ∀ (i : Fin 3) (n : ℕ), (f1DY i)^[n] (fun _ => (0 : ℂ)) = fun _ => 0 := by
    intro i n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, hzero, ih]
  have hiter_c : ∀ (i : Fin 3) (n : ℕ) (v : ℂ),
      (f1DY i)^[n] (fun _ => v) = if n = 0 then (fun _ => v) else (fun _ => 0) := by
    intro i n v; cases n with
    | zero => simp
    | succ n => simp [Function.iterate_succ_apply, hzero, hiter0]
  have hne : α 0 ≠ 0 ∨ α 1 ≠ 0 ∨ α 2 ≠ 0 := by
    by_contra h; push Not at h
    apply hα; funext i; fin_cases i <;> simp [h]
  intro q
  simp only [f1IterY]
  by_cases h0 : α 0 = 0
  · by_cases h1 : α 1 = 0
    · have h2 : α 2 ≠ 0 := by rcases hne with h | h | h; exact (h h0).elim; exact (h h1).elim; exact h
      simp [h0, h1, hiter_c, h2]
    · simp [h0, hiter_c, h1]
  · simp [hiter_c, h0]

private lemma h4b2_f1ZAdjoint_one : f1ZAdjoint 0 f1ZOne = f1ZOne := by
  have hpiece : ∀ r : ℕ, f1NegMom (f1Piece (f1ToDrop 0 (f1OfDrop 0 f1DropOne)) r) =
      fun _ => if r = 0 then (1 : ℂ) else 0 := fun r => by
    funext q
    simp [f1NegMom, f1Piece, f1ToDrop, f1OfDrop, f1DropOne]
  funext d y p
  simp only [f1ZAdjoint, f1ZOne, f1OfDrop]
  split_ifs with hle
  · simp only [f1DropAdjoint, f1DropOne]
    cases hk : (0 - d).toNat with
    | zero =>
        simp [f1MultiSum, f1MultiFact, hpiece, f1IterP, f1IterY]
    | succ k =>
        simp only [f1MultiSum, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        apply Finset.sum_eq_zero; intro r _
        apply Finset.sum_eq_zero; intro a0 _
        apply Finset.sum_eq_zero; intro a1 _
        rw [hpiece]
        by_cases hr0 : r = 0
        · subst hr0
          simp only [↓reduceIte, Nat.sub_zero]
          have hne : (![a0, a1, k + 1 - a0 - a1] : Fin 3 → ℕ) ≠ 0 := by
            intro h
            have h0 : a0 = 0 := by simpa using congrArg (fun f => f 0) h
            have h1 : a1 = 0 := by simpa using congrArg (fun f => f 1) h
            have h2 : k + 1 - a0 - a1 = 0 := by simpa using congrArg (fun f => f 2) h
            omega
          have hfun : f1IterY ![a0, a1, k + 1 - a0 - a1] (fun _ => (1 : ℂ)) = fun _ => 0 :=
            funext fun q => h4b2_f1IterY_const_zero_of_ne _ hne 1 q
          have hP0 := h4b2_f1IterP_const_zero_of_ne _ hne (0 : ℂ) (y, p)
          rw [hfun, hP0, mul_zero]
        · simp only [hr0, ↓reduceIte]
          have hfunY : ∀ α, f1IterY α (fun _ => (0 : ℂ)) = fun _ => 0 := fun α => by
            by_cases hα : α = 0
            · subst hα; funext q; simp [f1IterY]
            · funext q; exact h4b2_f1IterY_const_zero_of_ne α hα 0 q
          have hfunP : ∀ α, f1IterP α (fun _ => (0 : ℂ)) = fun _ => 0 := fun α => by
            by_cases hα : α = 0
            · subst hα; funext q; simp [f1IterP]
            · funext q; exact h4b2_f1IterP_const_zero_of_ne α hα 0 q
          simp [hfunY, hfunP]
  · rfl

private lemma h4b2_f1ZProd_one_left {U : Set F1PhasePt} (m : ℤ) {P : F1ZSym}
    (hFil : f1InFiltration m U P) : f1ZEqOn U (f1ZProd 0 m f1ZOne P) P := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop, zero_add]
  split_ifs with hle
  · simp only [f1DropProd, f1MultiSum]
    have h1piece : ∀ r : ℕ, f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => if r = 0 then 1 else 0 :=
      fun r => by
        funext w
        simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    have hsum : ∀ r ∈ Finset.range ((m - d).toNat + 1),
        (∑ s ∈ Finset.range ((m - d).toNat + 1 - r),
          ∑ a0 ∈ Finset.range ((m - d).toNat - r - s + 1),
            ∑ a1 ∈ Finset.range ((m - d).toNat - r - s + 1 - a0),
              ((f1MultiFact ![a0, a1, (m - d).toNat - r - s - a0 - a1] : ℂ))⁻¹ *
                f1IterP ![a0, a1, (m - d).toNat - r - s - a0 - a1]
                  (f1Piece (f1ToDrop 0 f1ZOne) r) (q.1, q.2) *
                f1IterY ![a0, a1, (m - d).toNat - r - s - a0 - a1]
                  (f1Piece (f1ToDrop m P) s) (q.1, q.2)) =
        if r = 0 then f1Piece (f1ToDrop m P) (m - d).toNat q else 0 := by
      intro r hr
      rw [h1piece]
      by_cases hr0 : r = 0
      · subst hr0
        simp only [↓reduceIte, Nat.sub_zero]
        rw [Finset.sum_eq_single (m - d).toNat]
        · simp [f1MultiFact, f1IterP, f1IterY]
        · intro s hs hne
          have hlt : s < (m - d).toNat := by
            have := Finset.mem_range.mp hs; omega
          rw [Finset.sum_eq_zero]; intro a0 _
          rw [Finset.sum_eq_zero]; intro a1 _
          have hα : (![a0, a1, (m - d).toNat - s - a0 - a1] : Fin 3 → ℕ) ≠ 0 := by
            intro h
            have h0 : a0 = 0 := by simpa using congrArg (fun f => f 0) h
            have h1 : a1 = 0 := by simpa using congrArg (fun f => f 1) h
            have h2 : (m - d).toNat - s - a0 - a1 = 0 := by simpa using congrArg (fun f => f 2) h
            omega
          rw [h4b2_f1IterP_const_zero_of_ne _ hα]; simp
        · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.lt_succ_self _))
      · simp only [hr0, ↓reduceIte]
        rw [Finset.sum_eq_zero]; intro s _
        rw [Finset.sum_eq_zero]; intro a0 _
        rw [Finset.sum_eq_zero]; intro a1 _
        have hP0 : ∀ α, f1IterP α (fun _ => (0 : ℂ)) (q.1, q.2) = 0 := fun α => by
          by_cases hα : α = 0
          · subst hα; simp [f1IterP]
          · exact h4b2_f1IterP_const_zero_of_ne α hα 0 _
        rw [hP0]; simp
    rw [Finset.sum_congr rfl hsum, Finset.sum_ite_eq']
    have h0mem : 0 ∈ Finset.range ((m - d).toNat + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    simp only [h0mem, ↓reduceIte, f1Piece, f1ToDrop]
    have hd : m - ((m - d).toNat : ℤ) = d := by omega
    rw [hd]
  · exact (hFil d (by omega) q hq).symm

private lemma h4b2_f1ZProd_one_right {U : Set F1PhasePt} (m : ℤ) {P : F1ZSym}
    (hFil : f1InFiltration m U P) : f1ZEqOn U (f1ZProd m 0 P f1ZOne) P := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop, add_zero]
  split_ifs with hle
  · simp only [f1DropProd, f1MultiSum]
    have h1piece : ∀ s : ℕ, f1Piece (f1ToDrop 0 f1ZOne) s = fun _ => if s = 0 then 1 else 0 :=
      fun s => by
        funext w
        simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    rw [Finset.sum_eq_single (m - d).toNat]
    · rw [show (m - d).toNat + 1 - (m - d).toNat = 1 by omega]
      simp [Finset.range_one, Finset.sum_singleton, h1piece, f1MultiFact, f1IterP, f1IterY,
        f1Piece, f1ToDrop, max_eq_left (sub_nonneg.mpr hle)]
    · intro r hr hne
      have hlt : r < (m - d).toNat := by have := Finset.mem_range.mp hr; omega
      rw [Finset.sum_eq_zero]; intro s hs
      rw [h1piece]
      by_cases hs0 : s = 0
      · subst hs0
        simp only [↓reduceIte, Nat.sub_zero]
        rw [Finset.sum_eq_zero]; intro a0 _
        rw [Finset.sum_eq_zero]; intro a1 _
        have hα : (![a0, a1, (m - d).toNat - r - a0 - a1] : Fin 3 → ℕ) ≠ 0 := by
          intro h
          have h0 : a0 = 0 := by simpa using congrArg (fun f => f 0) h
          have h1 : a1 = 0 := by simpa using congrArg (fun f => f 1) h
          have h2 : (m - d).toNat - r - a0 - a1 = 0 := by simpa using congrArg (fun f => f 2) h
          omega
        rw [h4b2_f1IterY_const_zero_of_ne _ hα]; simp
      · simp only [hs0, ↓reduceIte]
        rw [Finset.sum_eq_zero]; intro a0 _
        rw [Finset.sum_eq_zero]; intro a1 _
        have hY0 : ∀ α, f1IterY α (fun _ => (0 : ℂ)) (q.1, q.2) = 0 := fun α => by
          by_cases hα : α = 0
          · subst hα; simp [f1IterY]
          · exact h4b2_f1IterY_const_zero_of_ne α hα 0 _
        rw [hY0]; simp
    · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.lt_succ_self _))
  · exact (hFil d (by omega) q hq).symm

private lemma h4b2_f1NormUnitInv_one : f1NormUnitInv f1ZOne = f1ZOne := by
  have hpre : ∀ k : ℕ, f1NormUnitInvPrefix (f1ToDrop 0 f1ZOne) k = f1DropOne := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
        funext r y p
        simp only [f1NormUnitInvPrefix, ih]
        by_cases hr : r ≤ k
        · simp [hr, f1DropOne]
        · by_cases hr' : r = k + 1
          · subst hr'
            have hval : f1DropProd (f1ToDrop 0 f1ZOne) f1DropOne (k + 1) y p = 0 := by
              have h1 : f1ZProd 0 0 f1ZOne f1ZOne (0 - ((k + 1 : ℕ) : ℤ)) y p =
                  f1ZOne (0 - ((k + 1 : ℕ) : ℤ)) y p :=
                h4b2_f1ZProd_one_left (U := Set.univ) 0 (fun d hd _ _ => by
                  simp [f1ZOne, f1OfDrop, show ¬ d ≤ 0 by omega]) _ (y, p) trivial
              have h2 : f1ToDrop 0 f1ZOne = f1DropOne := by
                funext j y' p'
                simp [f1ToDrop, f1ZOne, f1OfDrop]
              have hle : (0 : ℤ) - ((k + 1 : ℕ) : ℤ) ≤ 0 := by omega
              have hnat : ((0 : ℤ) - ((0 : ℤ) - ((k + 1 : ℕ) : ℤ))).toNat = k + 1 := by omega
              have h3 : f1ZOne (0 - ((k + 1 : ℕ) : ℤ)) y p = 0 := by
                simp [f1ZOne, f1OfDrop, f1DropOne]
              simpa [f1ZProd, f1OfDrop, hle, hnat, h2] using h1.trans h3
            simp [hr, hval, f1DropOne]
          · have hr0 : r ≠ 0 := by omega
            simp [hr, hr', hr0, f1DropOne]
  funext d y p
  simp only [f1NormUnitInv, f1NormUnitInvDrop, f1OfDrop, hpre]
  rfl

/-- Composition of two sheaf-local microdifferential algebra maps along continuous conic classical
maps `Φ1, Φ2`. -/
private lemma h4b2_sheafLocal_comp
    {D1 D2 D3 : Set F1PhasePt} {φ1 φ2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (hD2open : IsOpen D2) (hD2con : f1IsConic D2)
    (hΦ1cont : ContinuousOn Φ1 D2)
    (hΦ1hom : ∀ q ∈ D2, ∀ c : ℂ, c ≠ 0 → Φ1 (q.1, c • q.2) = ((Φ1 q).1, c • (Φ1 q).2))
    (hΦ2maps : Set.MapsTo Φ2 D3 D2)
    (hφ1 : f1IsSheafLocalOpMap D1 D2 φ1 Φ1)
    (hφ2 : f1IsSheafLocalOpMap D2 D3 φ2 Φ2) :
    f1IsSheafLocalOpMap D1 D3 (fun P => φ2 (φ1 P)) (fun q => Φ1 (Φ2 q)) := by
  intro V1 V3 hV1o hV1c hV1s hV3o hV3c hV3s hMaps
  set V2 : Set F1PhasePt := D2 ∩ Φ1 ⁻¹' V1
  have hV2o : IsOpen V2 := hΦ1cont.isOpen_inter_preimage hD2open hV1o
  have hV2c : f1IsConic V2 := fun q hq c hc => by
    refine ⟨hD2con q hq.1 c hc, ?_⟩
    change Φ1 (q.1, c • q.2) ∈ V1
    rw [hΦ1hom q hq.1 c hc]
    exact hV1c (Φ1 q) hq.2 c hc
  have hV2s : V2 ⊆ D2 := Set.inter_subset_left
  have hM1 : Set.MapsTo Φ1 V2 V1 := fun _ hq => hq.2
  have hM2 : Set.MapsTo Φ2 V3 V2 := fun q hq => ⟨hΦ2maps (hV3s hq), hMaps hq⟩
  have h1 := hφ1 V1 V2 hV1o hV1c hV1s hV2o hV2c hV2s hM1
  have h2 := hφ2 V2 V3 hV2o hV2c hV2s hV3o hV3c hV3s hM2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q hPQ; exact h2.1 _ _ (h1.1 P Q hPQ)
  · intro d q hq
    have h_eq := h2.1 (φ1 f1ZOne) f1ZOne h1.2.1 d q hq
    exact h_eq.trans (h2.2.1 d q hq)
  · intro P Q d q hq
    exact (h2.1 _ _ (h1.2.2.1 P Q) d q hq).trans (h2.2.2.1 (φ1 P) (φ1 Q) d q hq)
  · intro c P d q hq
    exact (h2.1 _ _ (h1.2.2.2.1 c P) d q hq).trans (h2.2.2.2.1 c (φ1 P) d q hq)
  · intro m P hP
    have hP1 := h1.2.2.2.2.1 m P hP
    have hP2 := h2.2.2.2.2.1 m (φ1 P) hP1.1
    refine ⟨hP2.1, fun q hq => ?_⟩
    simpa using (hP2.2 q hq).trans (hP1.2 (Φ2 q) (hM2 hq))
  · intro m n P Q hP hQ d q hq
    have hP1 := (h1.2.2.2.2.1 m P hP).1
    have hQ1 := (h1.2.2.2.2.1 n Q hQ).1
    exact (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
      (h2.2.2.2.2.2.1 m n (φ1 P) (φ1 Q) hP1 hQ1 d q hq)
  · intro m P hP d q hq
    have hP1 := (h1.2.2.2.2.1 m P hP).1
    exact (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP) d q hq).trans
      (h2.2.2.2.2.2.2 m (φ1 P) hP1 d q hq)

/-- `T_f_8` Clause (7) rigidity: any sheaf-local operator automorphism lifting `id` on a conic open
`U ⊆ f1ConicSector` that fixes `f1ZCoordY 0, 1, 2` fixes EVERY analytic symbol on `U`. -/
private lemma h4b2_sheafLocal_id_of_fix_Y
    (hF8 : T_f_8_relative_normalized_inner_v1)
    {U : Set F1PhasePt} (hOpen : IsOpen U) (hCon : f1IsConic U) (hSub : U ⊆ f1ConicSector)
    {ψ : F1ZSym → F1ZSym}
    (hψ : f1IsSheafLocalOpMap U U ψ id)
    (hY : ∀ i : Fin 3, f1ZEqOn U (ψ (f1ZCoordY i)) (f1ZCoordY i)) :
    ∀ (m : ℤ) (A : F1ZSym), f1ZIsAnalytic m U A → f1ZEqOn U (ψ A) A := by
  have hDiffZero : ∀ i : Fin 3, f1ZEqOn U (f4CoordDiff (fun _ : ℂ => ψ) 0 i) f1ZZero := by
    intro i d q hq
    simp [f4CoordDiff, f1ZSub, f1ZZero, hY i d q hq]
  have hDiffFam : ∀ i : Fin 3,
      f4FamilyIsAnalytic 0 (Set.univ : Set ℂ) U (fun μ => f4CoordDiff (fun _ : ℂ => ψ) μ i) := by
    intro i
    refine ⟨⟨isOpen_univ, hOpen, hCon, fun _ _ d hd q hq => hDiffZero i d q hq, fun r => ?_⟩,
      fun S K _ _ _ hKU => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ => ⟨le_rfl, zero_lt_one,
        fun r q hq => by
          change ‖f4CoordDiff (fun _ : ℂ => ψ) 0 i (0 - r) q.1 q.2‖ ≤ _
          rw [hDiffZero i (0 - r) q (hKU hq)]; simp [f1ZZero]⟩⟩⟩
    refine ⟨(analyticOnNhd_const (v := (0 : ℂ))).congr (isOpen_univ.prod hOpen)
        (fun x hx => (hDiffZero i (0 - r) x.2 hx.2).symm),
      fun _ _ q hq c hc => by
        change f4CoordDiff (fun _ : ℂ => ψ) 0 i (0 - r) q.1 (c • q.2) =
          c ^ (0 - (r : ℤ)) * f4CoordDiff (fun _ : ℂ => ψ) 0 i (0 - r) q.1 q.2
        rw [hDiffZero i (0 - r) (q.1, c • q.2) (hCon q hq c hc),
          hDiffZero i (0 - r) q hq]; simp [f1ZZero]⟩
  have hCl7 := hF8.2.2.2.2.2.2 ℂ Set.univ U (fun _ => ψ)
    isOpen_univ hOpen hCon hSub
    (fun _ _ V hVU hVo hVc => hψ V V hVo hVc hVU hVo hVc hVU (Set.mapsTo_id V))
    hDiffFam
  set P : F1ZSym := f1EulerInnerUnit (f4CoordDiff (fun _ : ℂ => ψ) 0)
  have hP0 := hCl7.2.2.1 (0 : ℂ) trivial
  dsimp only at hP0
  have hOne_ana : f1ZIsAnalytic 0 U f1ZOne := h4b2_f1ZIsAnalytic_one hOpen hCon
  have hOne_unit : f1FirstUnitClass U f1ZOne :=
    ⟨hOne_ana.1, fun _ _ => by simp [f1ZOne, f1OfDrop, f1DropOne]⟩
  have hOne_eq_P : f1ZEqOn U f1ZOne P := hP0.2.2.2.2.2 f1ZOne hOne_ana hOne_unit (fun i d q hq => by
    have hYi := h4b2_f1ZIsAnalytic_coordY hOpen hCon i
    have hL : f1ZEqOn U (f1ZProd 0 0 f1ZOne (f1ZCoordY i)) (f1ZCoordY i) :=
      h4b2_f1ZProd_one_left 0 hYi.1
    rw [h4b2_f1NormUnitInv_one]
    have hR : f1ZEqOn U (f1ZProd 0 0 (f1ZProd 0 0 f1ZOne (f1ZCoordY i)) f1ZOne)
        (f1ZProd 0 0 (f1ZCoordY i) f1ZOne) :=
      h4b2_f1ZProd_congr hOpen 0 0 hL (fun _ _ _ => rfl)
    have hR2 : f1ZEqOn U (f1ZProd 0 0 (f1ZCoordY i) f1ZOne) (f1ZCoordY i) :=
      h4b2_f1ZProd_one_right 0 hYi.1
    exact (hY i d q hq).trans ((hR d q hq).trans (hR2 d q hq)).symm)
  have hP_eq_One : f1ZEqOn U P f1ZOne := fun d q hq => (hOne_eq_P d q hq).symm
  have hPadj_eq_One : f1ZEqOn U (f1ZAdjoint 0 P) f1ZOne := fun d q hq => by
    rw [h4b2_f1ZAdjoint_congr hOpen hCon 0 hP_eq_One d q hq, h4b2_f1ZAdjoint_one]
  intro m A hA d q hq
  rw [hP0.2.2.2.2.1 m A hA d q hq]
  have h1 : f1ZEqOn U (f1ZProd 0 m P A) (f1ZProd 0 m f1ZOne A) :=
    h4b2_f1ZProd_congr hOpen 0 m hP_eq_One (fun _ _ _ => rfl)
  have h2 := h4b2_f1ZProd_one_left m hA.1
  have h12 : f1ZEqOn U (f1ZProd 0 m P A) A := fun d' w hw => (h1 d' w hw).trans (h2 d' w hw)
  have h3 := h4b2_f1ZProd_congr hOpen m 0 h12 hPadj_eq_One d q hq
  exact h3.trans (h4b2_f1ZProd_one_right m hA.1 d q hq)

private lemma h4b2_f1ZIsAnalytic_ofDrop {m : ℤ} {U : Set F1PhasePt} {P : F1DropSym}
    (hP : f1DropIsAnalytic m U P) : f1ZIsAnalytic m U (f1OfDrop m P) := by
  refine ⟨fun d hd _ _ => by simp [f1OfDrop, show ¬ d ≤ m by omega], ?_⟩
  simpa only [h4b2_f1ToDrop_ofDrop] using hP

private lemma h4b2_f1ZIsAnalytic_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m n : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  have h1 := (h4b2_f1ZIsAnalytic_one hP.2.1 hP.2.2.1).2
  exact h4b2_f1ZIsAnalytic_ofDrop (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q)
    (f1ToDrop 0 f1ZOne) hP.2 hQ.2 h1).2.2.2

private lemma h4b2_f1ZIsAnalytic_adjoint (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  have h1 := (h4b2_f1ZIsAnalytic_one hP.2.1 hP.2.2.1).2
  exact h4b2_f1ZIsAnalytic_ofDrop (hF1.2.2.1 U m 0 (f1ToDrop m P) (f1ToDrop 0 f1ZOne) hP.2 h1).1

/-! ### Block 3.2A: Master Sheaf-Local Module Intertwiner & Order-0 Principal Symbol Law -/

private lemma h4b2_conicModDom_eq {W : Set ((ℂ × ℂ) × ℂ)}
    (hOpen : IsOpen W)
    (hCon : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    let V : Set H3ModQ := {q | ((q 0, q 1), (1 : ℂ)) ∈ W}
    IsOpen V ∧ opModToH3Set W = h3ConeDom V ∧
    W = {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} := by
  intro V
  have hVo : IsOpen V := by
    have hc : Continuous (fun q : H3ModQ => ((q 0, q 1), (1 : ℂ))) :=
      (((continuous_apply (0 : Fin 2)).prodMk (continuous_apply (1 : Fin 2))).prodMk continuous_const)
    exact hOpen.preimage hc
  have hW_eq : W = {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} := by
    ext ⟨q, t⟩
    simp only [V, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro hmem
      have ht : t ≠ 0 := (hCon (q, t) hmem).1
      have h1 := (hCon (q, t) hmem).2 t⁻¹ (inv_ne_zero ht)
      rw [inv_mul_cancel₀ ht] at h1
      exact ⟨h1, ht⟩
    · rintro ⟨h1, ht⟩
      simpa [mul_one] using (hCon (q, 1) h1).2 t ht
  refine ⟨hVo, ?_, hW_eq⟩
  ext ⟨q, t⟩
  have hq : (![q 0, q 1] : H3ModQ) = q := by funext i; fin_cases i <;> rfl
  simp only [opModToH3Set, h3ConeDom, Set.mem_ofPred_eq]
  rw [hW_eq]
  simp only [Set.mem_ofPred_eq, hq]

private lemma h4b2_exists_h3Tube_subset {U : Set F1PhasePt} (hOpen : IsOpen U) (hCon : f1IsConic U)
    {q0 : H3ModQ} (hMem : (![0, q0 0, q0 1], ![1, 0, 0]) ∈ U) :
    ∃ δ rZ rTh : ℝ, 0 < δ ∧ 0 < rZ ∧ 0 < rTh ∧ h3Tube (Metric.ball q0 δ) rZ rTh ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOpen _ hMem
  refine ⟨ε, ε, ε, hε, hε, hε, fun q hq => ?_⟩
  have hp0 : q.2 0 ≠ 0 := hq.1
  have hscale : ((q.2 0)⁻¹ • q.2) = ![1, q.2 1 / q.2 0, q.2 2 / q.2 0] := by
    ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, hp0]
  have hmem1 : (q.1, (q.2 0)⁻¹ • q.2) ∈ Metric.ball ((![0, q0 0, q0 1], ![1, 0, 0]) : F1PhasePt) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_pi_lt_iff hε]
      intro i; fin_cases i
      · simpa [dist_zero_right] using hq.2.2.1
      · have hq0 := Metric.mem_ball.mp hq.2.1
        rw [dist_pi_lt_iff hε] at hq0
        simpa [h3BaseQ] using hq0 0
      · have hq0 := Metric.mem_ball.mp hq.2.1
        rw [dist_pi_lt_iff hε] at hq0
        simpa [h3BaseQ] using hq0 1
    · rw [hscale, dist_pi_lt_iff hε]
      intro i; fin_cases i
      · simpa using hε
      · simpa [dist_zero_right] using hq.2.2.2.1
      · simpa [dist_zero_right] using hq.2.2.2.2
  have hU1 : (q.1, (q.2 0)⁻¹ • q.2) ∈ U := hball hmem1
  have hU2 := hCon _ hU1 (q.2 0) hp0
  simpa [smul_smul, mul_inv_cancel₀ hp0, one_smul] using hU2

private lemma h4b2_opModIsAnalytic_mono {d : ℤ} {W W' : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hv : opModIsAnalytic d W v) (hOpen' : IsOpen W')
    (hCon' : ∀ pt ∈ W', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W') (hSub : W' ⊆ W) :
    opModIsAnalytic d W' v := by
  have hSubH : opModToH3Set W' ⊆ opModToH3Set W := fun _ h => hSub h
  have hO' : IsOpen (opModToH3Set W') := by
    have hc : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
      (((continuous_apply (0 : Fin 2)).comp continuous_fst).prodMk
        ((continuous_apply (1 : Fin 2)).comp continuous_fst)).prodMk continuous_snd
    exact hOpen'.preimage hc
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hSub hpt),
    hO', fun qt hqt c hc => (hCon' _ hqt).2 c hc, fun qt hqt => (hCon' _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSubH, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSubH hqt) c hc⟩,
    fun K hK hKsub => hv.2.2.2.2.2 K hK (hKsub.trans hSubH)⟩

private lemma h4b2_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v w : OpModSec}
    (hv : opModIsAnalytic d W v) (hEq : opModEqOn W v w) :
    opModIsAnalytic d W w := by
  have hEqH : ∀ r, Set.EqOn (h3ModPiece (opModToH3Form d v) r) (h3ModPiece (opModToH3Form d w) r)
      (opModToH3Set W) := fun r qt hqt => hEq (d - r) _ hqt
  refine ⟨fun k hk pt hpt => by rw [← hEq k pt hpt]; exact hv.1 k hk pt hpt,
    hv.2.1, hv.2.2.1, hv.2.2.2.1, fun r => ⟨(hv.2.2.2.2.1 r).1.congr hv.2.1 (fun qt hqt => hEqH r hqt),
      fun qt hqt c hc => by
        rw [← hEqH r (hv.2.2.1 qt hqt c hc), ← hEqH r hqt]
        exact (hv.2.2.2.2.1 r).2 qt hqt c hc⟩,
    fun K hK hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hK hKW
      refine ⟨M, A, hM, hA, fun r qt hqt => ?_⟩
      change ‖h3ModPiece (opModToH3Form d w) r qt‖ ≤ _
      rw [← hEqH r (hKW hqt)]
      exact hbd r qt hqt⟩

private lemma h4b2_opModIsAnalytic_of_local {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hOpen : IsOpen W) (hCon : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hLoc : ∀ pt ∈ W, ∃ W_pt : Set ((ℂ × ℂ) × ℂ), pt ∈ W_pt ∧ W_pt ⊆ W ∧ opModIsAnalytic d W_pt v) :
    opModIsAnalytic d W v := by
  have hO_H3 : IsOpen (opModToH3Set W) := by
    have hc : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
      (((continuous_apply (0 : Fin 2)).comp continuous_fst).prodMk
        ((continuous_apply (1 : Fin 2)).comp continuous_fst)).prodMk continuous_snd
    exact hOpen.preimage hc
  refine ⟨fun k hk pt hpt => ?_, hO_H3, fun qt hqt c hc => (hCon _ hqt).2 c hc,
    fun qt hqt => (hCon _ hqt).1, fun r => ⟨fun qt hqt => ?_, fun qt hqt c hc => ?_⟩,
    fun K hK hKW => ?_⟩
  · obtain ⟨W_pt, hpt', _, hv'⟩ := hLoc pt hpt
    exact hv'.1 k hk pt hpt'
  · obtain ⟨W_pt, hpt', _, hv'⟩ := hLoc ((qt.1 0, qt.1 1), qt.2) hqt
    exact (hv'.2.2.2.2.1 r).1 qt hpt'
  · obtain ⟨W_pt, hpt', _, hv'⟩ := hLoc ((qt.1 0, qt.1 1), qt.2) hqt
    exact (hv'.2.2.2.2.1 r).2 qt hpt' c hc
  · by_cases hKne : K.Nonempty
    · have hCov : ∀ qt ∈ K, ∃ δ : ℝ, 0 < δ ∧
          ∃ W_pt : Set ((ℂ × ℂ) × ℂ), Metric.closedBall qt δ ⊆ opModToH3Set W_pt ∧
            opModIsAnalytic d W_pt v := by
        intro qt hqt
        obtain ⟨W_pt, hmem, _, hv'⟩ := hLoc _ (hKW hqt)
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hv'.2.1 qt hmem
        refine ⟨δ / 2, half_pos hδ, W_pt, ?_, hv'⟩
        exact (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
      choose δOf hδOf WOf hSubOf hAnaOf using hCov
      have hOpenCov : K ⊆ ⋃ qt : K, Metric.ball qt.1 (δOf qt.1 qt.2) := fun qt hqt =>
        Set.mem_iUnion.mpr ⟨⟨qt, hqt⟩, Metric.mem_ball_self (hδOf qt hqt)⟩
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun qt : K => Metric.ball qt.1 (δOf qt.1 qt.2))
        (fun _ => Metric.isOpen_ball) hOpenCov
      have hGev : ∀ qt : K, ∃ M A : ℝ,
          h3ModHasGevrey (Metric.closedBall qt.1 (δOf qt.1 qt.2)) (opModToH3Form d v) M A :=
        fun qt => (hAnaOf qt.1 qt.2).2.2.2.2.2 _ (isCompact_closedBall _ _) (hSubOf qt.1 qt.2)
      choose MOf AOf hGevOf using hGev
      obtain ⟨q0, hq0⟩ := hKne
      have htne : t.Nonempty := by
        have hmem := ht hq0
        simp only [Set.mem_iUnion] at hmem
        obtain ⟨qa, hqa, _⟩ := hmem
        exact ⟨qa, hqa⟩
      obtain ⟨q1, hq1⟩ := htne
      let M : ℝ := t.sup' ⟨q1, hq1⟩ MOf
      let A : ℝ := t.sup' ⟨q1, hq1⟩ AOf
      refine ⟨M, A, le_trans (hGevOf q1).1 (Finset.le_sup' MOf hq1),
        lt_of_lt_of_le (hGevOf q1).2.1 (Finset.le_sup' AOf hq1), fun r qt hqt => ?_⟩
      have hmem := ht hqt
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨qa, hqa_t, hqa_ball⟩ := hmem
      have hbd := (hGevOf qa).2.2 r qt (Metric.ball_subset_closedBall hqa_ball)
      have hMle : MOf qa ≤ M := Finset.le_sup' MOf hqa_t
      have hAle : AOf qa ≤ A := Finset.le_sup' AOf hqa_t
      have hM0 : 0 ≤ M := le_trans (hGevOf qa).1 hMle
      have hApos : 0 ≤ AOf qa := le_of_lt (hGevOf qa).2.1
      calc ‖opModToH3Form d v r qt.1 qt.2‖
          ≤ MOf qa * (AOf qa) ^ r * (r.factorial : ℝ) := hbd
        _ ≤ M * A ^ r * (r.factorial : ℝ) := by gcongr
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨0, 1, le_rfl, zero_lt_one, fun _ _ hq => by rw [hKne] at hq; exact hq.elim⟩

private def opModZero : OpModSec :=
  fun _ _ _ => 0

private def opModOfZeroDrop (f : ℂ × ℂ → ℂ) : OpModSec :=
  fun d q _ => if d = 0 then f q else 0

private lemma h4b2_opModIsAnalytic_zeroDrop {W : Set ((ℂ × ℂ) × ℂ)} {f : ℂ × ℂ → ℂ}
    (hOpen : IsOpen W)
    (hCon : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hf : ∀ pt ∈ W, AnalyticAt ℂ f pt.1) :
    opModIsAnalytic 0 W (opModOfZeroDrop f) := by
  have hO_H3 : IsOpen (opModToH3Set W) := by
    have hc : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
      (((continuous_apply (0 : Fin 2)).comp continuous_fst).prodMk
        ((continuous_apply (1 : Fin 2)).comp continuous_fst)).prodMk continuous_snd
    exact hOpen.preimage hc
  have hana0 : AnalyticOnNhd ℂ (fun qt : H3ModPt => f (qt.1 0, qt.1 1)) (opModToH3Set W) := by
    intro qt hqt
    have hmap : AnalyticAt ℂ (fun x : H3ModPt => (x.1 0, x.1 1)) qt :=
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).comp
        (ContinuousLinearMap.fst ℂ H3ModQ ℂ)).analyticAt qt).prod
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).comp
          (ContinuousLinearMap.fst ℂ H3ModQ ℂ)).analyticAt qt)
    have hf0 : AnalyticAt ℂ f (qt.1 0, qt.1 1) := hf ((qt.1 0, qt.1 1), qt.2) hqt
    exact AnalyticAt.comp (g := f) (f := fun x : H3ModPt => (x.1 0, x.1 1)) hf0 hmap
  refine ⟨fun k hk _ _ => by simp [opModOfZeroDrop, show k ≠ 0 by omega],
    hO_H3, fun qt hqt c hc => (hCon _ hqt).2 c hc, fun qt hqt => (hCon _ hqt).1,
    fun r => ?_, fun K hK hKW => ?_⟩
  · cases r with
    | zero =>
        refine ⟨hana0.congr hO_H3 (fun qt _ => by simp [h3ModPiece, opModToH3Form, opModOfZeroDrop]),
          fun qt _ c _ => by simp [h3ModPiece, opModToH3Form, opModOfZeroDrop]⟩
    | succ r =>
        have hz : ∀ qt, h3ModPiece (opModToH3Form 0 (opModOfZeroDrop f)) (r + 1) qt = 0 := fun qt => by
          simp only [h3ModPiece, opModToH3Form, opModOfZeroDrop]
          exact ite_eq_right (by omega)
        refine ⟨(analyticOnNhd_const (v := (0 : ℂ))).congr hO_H3 (fun qt _ => (hz qt).symm),
          fun qt _ c _ => by simp [hz]⟩
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hana0.continuousOn.mono hKW)
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r qt hqt => ?_⟩
    cases r with
    | zero =>
        have hbd := hM qt hqt
        simpa [opModToH3Form, opModOfZeroDrop] using le_trans hbd (le_max_left M 0)
    | succ r =>
        have h0 : opModToH3Form 0 (opModOfZeroDrop f) (r + 1) qt.1 qt.2 = 0 := by
          simp only [opModToH3Form, opModOfZeroDrop]
          exact ite_eq_right (by omega)
        rw [h0, norm_zero]; positivity

private lemma h4b2_opModIsAnalytic_gen0 {W : Set ((ℂ × ℂ) × ℂ)}
    (hOpen : IsOpen W)
    (hCon : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  have heq : opModGen0 = opModOfZeroDrop (fun _ => 1) := by
    funext d q t; simp [opModGen0, opModOfZeroDrop]
  rw [heq]
  exact h4b2_opModIsAnalytic_zeroDrop hOpen hCon (fun _ _ => analyticAt_const)

private lemma h4b2_g1Act_eq_h3Act (m : ℤ) (P : F1ZSym) (f : H3ModForm) :
    g1Act m P f = h3Act m P f := by
  funext r q t
  unfold g1Act h3Act
  refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
  rfl

/-- Order-0 principal symbol of `opStdModAct 0 0 P v` is `P 0 (![0, q.1, q.2], ![t, 0, 0]) * v 0 q t`. -/
private lemma h4b2_opStdModAct_principal0
    {V : Set H3ModQ} {rZ rTheta : ℝ} (_hOV : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTheta)
    {P : F1ZSym} (hP : f1ZIsAnalytic 0 (h3Tube V rZ rTheta) P)
    (v : OpModSec) {q : ℂ × ℂ} {t : ℂ} (hq : (![q.1, q.2] : H3ModQ) ∈ V) (ht : t ≠ 0) :
    opModPrincipal 0 (opStdModAct 0 0 P v) q t =
      f1Principal 0 P (![0, q.1, q.2], ![t, 0, 0]) * opModPrincipal 0 v q t := by
  have hmem : ((![0, q.1, q.2], ![1, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTheta := by
    refine ⟨one_ne_zero, ?_, ?_, ?_, ?_⟩
    · simpa [h3BaseQ] using hq
    · simpa using hrZ
    · simpa using hrTh
    · simpa using hrTh
  have hhom := (hP.2.2.2.1 0).2 (![0, q.1, q.2], ![1, 0, 0]) hmem t ht
  have hsc : (t • (![1, 0, 0] : F1Coord)) = ![t, 0, 0] := by ext i; fin_cases i <;> simp
  rw [hsc] at hhom
  have hPeq : P 0 ![0, q.1, q.2] ![1, 0, 0] = P 0 ![0, q.1, q.2] ![t, 0, 0] := by
    simpa [f1Piece, f1ToDrop] using hhom.symm
  simp only [opModPrincipal, f1Principal, opStdModAct, opModOfH3Form, add_zero, zero_add, le_refl,
    ↓reduceIte, sub_self, Int.toNat_zero, h3Act, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, h3SymTaylorCoeff, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, one_mul,
    Function.iterate_zero, id_eq, f1ZPiece, h3ModIterQ, h3ModPiece, opModToH3Form,
    Matrix.cons_val_zero, Matrix.cons_val_one, zpow_zero, Nat.cast_zero, zero_sub,
    neg_zero]
  rw [hPeq]

/-- Complete suite of local module laws for `h4GermStdModAct` on ANY conic open `(U, W)` with
`Λ_0 ∩ W ⊆ U` (including order-0 principal symbol action law). -/
private lemma h4b2_h4GermStdModAct_laws
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hUo : IsOpen U) (hUc : f1IsConic U)
    (hWo : IsOpen W) (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hLift : ∀ pt ∈ W, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ U) :
    (∀ m d P1 P2 m1 m2, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 →
      opModIsAnalytic d W m1 → opModIsAnalytic d W m2 →
      f1ZEqOn U P1 P2 → opModEqOn W m1 m2 →
      opModEqOn W (h4GermStdModAct P1 m1) (h4GermStdModAct P2 m2)) ∧
    (∀ m d P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModIsAnalytic (m + d) W (h4GermStdModAct P v)) ∧
    (∀ d v, opModIsAnalytic d W v → opModEqOn W (h4GermStdModAct f1ZOne v) v) ∧
    (∀ m1 m2 d P Q v, f1ZIsAnalytic m1 U P → f1ZIsAnalytic m2 U Q → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct (f1ZProd m1 m2 P Q) v)
        (h4GermStdModAct P (h4GermStdModAct Q v))) ∧
    (∀ m d P1 P2 v, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct (f1ZAdd P1 P2) v)
        (opModAdd (h4GermStdModAct P1 v) (h4GermStdModAct P2 v))) ∧
    (∀ m d (c : ℂ) P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct (f1ZSmul c P) v) (opModSmul c (h4GermStdModAct P v))) ∧
    (∀ m d P m1 m2, f1ZIsAnalytic m U P → opModIsAnalytic d W m1 → opModIsAnalytic d W m2 →
      opModEqOn W (h4GermStdModAct P (opModAdd m1 m2))
        (opModAdd (h4GermStdModAct P m1) (h4GermStdModAct P m2))) ∧
    (∀ m d (c : ℂ) P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct P (opModSmul c v)) (opModSmul c (h4GermStdModAct P v))) ∧
    (∀ P v, f1ZIsAnalytic 0 U P → opModIsAnalytic 0 W v →
      ∀ pt ∈ W, opModPrincipal 0 (h4GermStdModAct P v) pt.1 pt.2 =
        f1Principal 0 P (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) * opModPrincipal 0 v pt.1 pt.2) := by
  have hLocPair : ∀ pt ∈ W, ∃ (V : Set H3ModQ) (rZ rTh : ℝ) (W0 : Set ((ℂ × ℂ) × ℂ)),
      IsOpen V ∧ 0 < rZ ∧ 0 < rTh ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧
      h3Tube V rZ rTh ⊆ U ∧
      W0 = {x | (![x.1.1, x.1.2] : H3ModQ) ∈ V ∧ x.2 ≠ 0} ∧
      IsOpen W0 ∧ (∀ x ∈ W0, x.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (x.1, c * x.2) ∈ W0) ∧
      pt ∈ W0 ∧ W0 ⊆ W ∧ opModToH3Set W0 = h3ConeDom V := by
    intro pt hpt
    have hV := h4b2_conicModDom_eq hWo hWc
    set V_all : Set H3ModQ := {q | ((q 0, q 1), (1 : ℂ)) ∈ W}
    have hq_all : (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_all := by
      have hmem := hV.2.2 ▸ hpt; exact hmem.1
    have h1_mem : ((![0, pt.1.1, pt.1.2], ![1, 0, 0]) : F1PhasePt) ∈ U := by
      have ht := (hWc pt hpt).1
      have hsc := hUc _ (hLift pt hpt) pt.2⁻¹ (inv_ne_zero ht)
      have hvec : (pt.2⁻¹ • (![pt.2, 0, 0] : F1Coord)) = ![1, 0, 0] := by
        ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, ht]
      rwa [hvec] at hsc
    obtain ⟨δ, rZ, rTh, hδ, hrZ, hrTh, htube⟩ :=
      h4b2_exists_h3Tube_subset (q0 := ![pt.1.1, pt.1.2]) hUo hUc h1_mem
    set V : Set H3ModQ := V_all ∩ Metric.ball (![pt.1.1, pt.1.2] : H3ModQ) δ
    have hVo : IsOpen V := hV.1.inter Metric.isOpen_ball
    have hqV : (![pt.1.1, pt.1.2] : H3ModQ) ∈ V := ⟨hq_all, Metric.mem_ball_self hδ⟩
    have htubeV : h3Tube V rZ rTh ⊆ U := fun z hz => htube ⟨hz.1, hz.2.1.2, hz.2.2⟩
    let W0 : Set ((ℂ × ℂ) × ℂ) := {x | (![x.1.1, x.1.2] : H3ModQ) ∈ V ∧ x.2 ≠ 0}
    have hc1 : Continuous (fun x : (ℂ × ℂ) × ℂ => (![x.1.1, x.1.2] : H3ModQ)) :=
      continuous_pi fun i => by fin_cases i; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst
    have hW0o : IsOpen W0 := (hVo.preimage hc1).inter (isOpen_ne.preimage continuous_snd)
    have hW0c : ∀ x ∈ W0, x.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (x.1, c * x.2) ∈ W0 :=
      fun x hx => ⟨hx.2, fun c hc => ⟨hx.1, mul_ne_zero hc hx.2⟩⟩
    have hW0sub : W0 ⊆ W := fun x hx => by rw [hV.2.2]; exact ⟨hx.1.1, hx.2⟩
    have hW0H3 : opModToH3Set W0 = h3ConeDom V := by
      ext ⟨q, t⟩
      have hq : (![q 0, q 1] : H3ModQ) = q := by funext i; fin_cases i <;> rfl
      simp only [opModToH3Set, W0, h3ConeDom, Set.mem_ofPred_eq, hq]
    exact ⟨V, rZ, rTh, W0, hVo, hrZ, hrTh, hqV, htubeV, rfl, hW0o, hW0c, ⟨hqV, (hWc pt hpt).1⟩, hW0sub, hW0H3⟩
  have hResP : ∀ {m : ℤ} {V : Set H3ModQ} {rZ rTh : ℝ} {P : F1ZSym},
      IsOpen V → h3Tube V rZ rTh ⊆ U → f1ZIsAnalytic m U P → f1ZIsAnalytic m (h3Tube V rZ rTh) P :=
    fun hVo hsub hP => ⟨fun k hk z hz => hP.1 k hk z (hsub hz),
      (h4b2_h3Tube_open_conic hVo).1, (h4b2_h3Tube_open_conic hVo).2,
      fun r => ⟨(hP.2.2.2.1 r).1.mono hsub, fun z hz c hc => (hP.2.2.2.1 r).2 z (hsub hz) c hc⟩,
      fun K hK hKs => hP.2.2.2.2 K hK (hKs.trans hsub)⟩
  have hStdAna : ∀ {V : Set H3ModQ} {rZ rTh : ℝ} {W0 : Set ((ℂ × ℂ) × ℂ)} {m d : ℤ}
      {P : F1ZSym} {v : OpModSec},
      IsOpen V → 0 < rZ → 0 < rTh → opModToH3Set W0 = h3ConeDom V →
      f1ZIsAnalytic m (h3Tube V rZ rTh) P → opModIsAnalytic d W0 v →
      opModIsAnalytic (m + d) W0 (opStdModAct m d P v) := by
    intro V rZ rTh W0 m d P v hVo hrZ hrTh hH3 hP hv
    have hAct := (hG1.2.2.2.1 V rZ rTh hVo hrZ hrTh).1 m d P (opModToH3Form d v) hP
      (by change h3ModIsAnalytic d (h3ConeDom V) _; rw [← hH3]; exact hv.2)
    refine ⟨fun k hk pt _ => by simp [opStdModAct, opModOfH3Form, show ¬ k ≤ m + d by omega], ?_⟩
    rw [hH3]
    have hform : opModToH3Form (m + d) (opStdModAct m d P v) = h3Act m P (opModToH3Form d v) := by
      funext r q t
      have hle : m + d - (r : ℤ) ≤ m + d := by omega
      have hnat : (m + d - (m + d - (r : ℤ))).toNat = r := by omega
      have hq : (![q 0, q 1] : H3ModQ) = q := by funext i; fin_cases i <;> rfl
      simp [opModToH3Form, opStdModAct, opModOfH3Form, hle, hq]
    rw [hform, ← h4b2_g1Act_eq_h3Act]; exact hAct
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m d P1 P2 m1 m2 hP1 hP2 hm1 hm2 hPEq hmEq k pt hpt
    obtain ⟨V, rZ, rTh, W0, hVo, hrZ, hrTh, _, htube, hW0eq, hW0o, hW0c, hpt0, hW0sub, hW0H3⟩ :=
      hLocPair pt hpt
    have h1 := h4b2_part1c hG1 V rZ rTh W0 m d P1 m1 hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩)
      (hResP hVo htube hP1) (h4b2_opModIsAnalytic_mono hm1 hW0o hW0c hW0sub) k pt hpt0
    have h2 := h4b2_part1c hG1 V rZ rTh W0 m d P2 m2 hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩)
      (hResP hVo htube hP2) (h4b2_opModIsAnalytic_mono hm2 hW0o hW0c hW0sub) k pt hpt0
    rw [h1, h2]
    simp only [opStdModAct, opModOfH3Form]
    split_ifs with hle
    · have hG := (hG1.2.2.2.1 V rZ rTh hVo hrZ hrTh).2.1 m P1 P2 (opModToH3Form d m1) (opModToH3Form d m2)
        (fun deg z hz => hPEq deg z (htube hz))
        (fun r qt hqt => by
          change qt ∈ h3ConeDom V at hqt
          have hmem : ((qt.1 0, qt.1 1), qt.2) ∈ W0 := by rw [← hW0H3] at hqt; exact hqt
          exact hmEq (d - r) _ (hW0sub hmem))
      have hqt : ((![pt.1.1, pt.1.2] : H3ModQ), pt.2) ∈ g1ConeDom V := by
        rw [hW0eq] at hpt0; exact ⟨hpt0.1, hpt0.2⟩
      rw [← h4b2_g1Act_eq_h3Act, ← h4b2_g1Act_eq_h3Act]
      exact hG (m + d - k).toNat ((![pt.1.1, pt.1.2] : H3ModQ), pt.2) hqt
    · rfl
  · intro m d P v hP hv
    refine h4b2_opModIsAnalytic_of_local hWo hWc fun pt hpt => ?_
    obtain ⟨V, rZ, rTh, W0, hVo, hrZ, hrTh, _, htube, hW0eq, hW0o, hW0c, hpt0, hW0sub, hW0H3⟩ :=
      hLocPair pt hpt
    have hP0 := hResP hVo htube hP
    have hv0 := h4b2_opModIsAnalytic_mono hv hW0o hW0c hW0sub
    have hEq := h4b2_part1c hG1 V rZ rTh W0 m d P v hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩) hP0 hv0
    exact ⟨W0, hpt0, hW0sub, h4b2_opModIsAnalytic_congr
      (hStdAna hVo hrZ hrTh hW0H3 hP0 hv0) (fun k x hx => (hEq k x hx).symm)⟩
  · intro d v hv k pt hpt
    obtain ⟨V, rZ, rTh, W0, hVo, hrZ, hrTh, _, htube, hW0eq, hW0o, hW0c, hpt0, hW0sub, hW0H3⟩ :=
      hLocPair pt hpt
    have h1 := h4b2_part1c hG1 V rZ rTh W0 0 d f1ZOne v hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩)
      (h4b2_f1ZIsAnalytic_one (h4b2_h3Tube_open_conic hVo).1 (h4b2_h3Tube_open_conic hVo).2)
      (h4b2_opModIsAnalytic_mono hv hW0o hW0c hW0sub) k pt hpt0
    rw [h1]
    have hG := (hG1.2.2.2.1 V rZ rTh hVo hrZ hrTh).2.2.1 d (opModToH3Form d v)
      (by change h3ModIsAnalytic d (h3ConeDom V) _; rw [← hW0H3]; exact (h4b2_opModIsAnalytic_mono hv hW0o hW0c hW0sub).2)
    simp only [opStdModAct, opModOfH3Form, zero_add]
    split_ifs with hle
    · have hqt : ((![pt.1.1, pt.1.2] : H3ModQ), pt.2) ∈ g1ConeDom V := by
        rw [hW0eq] at hpt0; exact ⟨hpt0.1, hpt0.2⟩
      have heq := hG (d - k).toNat ((![pt.1.1, pt.1.2] : H3ModQ), pt.2) hqt
      have hd : d - ((d - k).toNat : ℤ) = k := by omega
      rw [← h4b2_g1Act_eq_h3Act]
      simpa only [opModToH3Form, Matrix.cons_val_zero, Matrix.cons_val_one, hd] using heq
    · exact (hv.1 k (by omega) pt hpt).symm
  · intro m1 m2 d P Q v hP hQ hv k pt hpt
    obtain ⟨V, rZ, rTh, W0, hVo, hrZ, hrTh, _, htube, hW0eq, hW0o, hW0c, hpt0, hW0sub, hW0H3⟩ :=
      hLocPair pt hpt
    have hP0 := hResP hVo htube hP
    have hQ0 := hResP hVo htube hQ
    have hv0 := h4b2_opModIsAnalytic_mono hv hW0o hW0c hW0sub
    have hPQ0 : f1ZIsAnalytic (m1 + m2) (h3Tube V rZ rTh) (f1ZProd m1 m2 P Q) :=
      h4b2_f1ZIsAnalytic_prod hF1 hP0 hQ0
    have hEqQ := h4b2_part1c hG1 V rZ rTh W0 m2 d Q v hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩) hQ0 hv0
    have hQv0 : opModIsAnalytic (m2 + d) W0 (h4GermStdModAct Q v) :=
      h4b2_opModIsAnalytic_congr (hStdAna hVo hrZ hrTh hW0H3 hQ0 hv0)
        (fun deg x hx => (hEqQ deg x hx).symm)
    have h1 := h4b2_part1c hG1 V rZ rTh W0 (m1 + m2) d (f1ZProd m1 m2 P Q) v hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩) hPQ0 hv0 k pt hpt0
    have h2 := h4b2_part1c hG1 V rZ rTh W0 m1 (m2 + d) P (h4GermStdModAct Q v) hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩) hP0 hQv0 k pt hpt0
    rw [h1, h2]
    have hsum : m1 + m2 + d = m1 + (m2 + d) := add_assoc m1 m2 d
    simp only [opStdModAct, opModOfH3Form, hsum]
    split_ifs with hle
    · have hG_assoc := (hG1.2.2.2.1 V rZ rTh hVo hrZ hrTh).2.2.2.2.2.2.2.1 m1 m2 d P Q
        (opModToH3Form d v) hP0 hQ0 (by change h3ModIsAnalytic d (h3ConeDom V) _; rw [← hW0H3]; exact hv0.2)
      have hG_congr := (hG1.2.2.2.1 V rZ rTh hVo hrZ hrTh).2.1 m1 P P
        (g1Act m2 Q (opModToH3Form d v)) (opModToH3Form (m2 + d) (h4GermStdModAct Q v))
        (fun _ _ _ => rfl) (fun r qt hqt => by
          change qt ∈ h3ConeDom V at hqt
          have hmem : ((qt.1 0, qt.1 1), qt.2) ∈ W0 := by rw [← hW0H3] at hqt; exact hqt
          have hqeq : (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 := by funext i; fin_cases i <;> rfl
          have hEqPt := hEqQ (m2 + d - (r : ℤ)) _ hmem
          have hle2 : m2 + d - (r : ℤ) ≤ m2 + d := by omega
          rw [h4b2_g1Act_eq_h3Act]
          simpa [opModToH3Form, opStdModAct, opModOfH3Form, hle2, hqeq] using hEqPt.symm)
      have hqt : ((![pt.1.1, pt.1.2] : H3ModQ), pt.2) ∈ g1ConeDom V := by
        rw [hW0eq] at hpt0; exact ⟨hpt0.1, hpt0.2⟩
      rw [← h4b2_g1Act_eq_h3Act, ← h4b2_g1Act_eq_h3Act]
      exact (hG_assoc (m1 + (m2 + d) - k).toNat ((![pt.1.1, pt.1.2] : H3ModQ), pt.2) hqt).trans
        (hG_congr (m1 + (m2 + d) - k).toNat ((![pt.1.1, pt.1.2] : H3ModQ), pt.2) hqt)
    · rfl
  · intro m d P1 P2 v hP1 hP2 hv k pt hpt
    obtain ⟨V, rZ, rTh, W0, hVo, hrZ, hrTh, _, htube, hW0eq, hW0o, hW0c, hpt0, hW0sub, hW0H3⟩ :=
      hLocPair pt hpt
    have hP10 := hResP hVo htube hP1
    have hP20 := hResP hVo htube hP2
    have hv0 := h4b2_opModIsAnalytic_mono hv hW0o hW0c hW0sub
    have h1 := h4b2_part1c hG1 V rZ rTh W0 m d (f1ZAdd P1 P2) v hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩)
      (h4b2_f1ZIsAnalytic_add hP10 hP20) hv0 k pt hpt0
    have h2 := h4b2_part1c hG1 V rZ rTh W0 m d P1 v hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩) hP10 hv0 k pt hpt0
    have h3 := h4b2_part1c hG1 V rZ rTh W0 m d P2 v hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩) hP20 hv0 k pt hpt0
    rw [h1, opModAdd, h2, h3]
    simp only [opStdModAct, opModOfH3Form]
    split_ifs with hle
    · have hG := (hG1.2.2.2.1 V rZ rTh hVo hrZ hrTh).2.2.2.1 m d P1 P2 (opModToH3Form d v)
        hP10 hP20 (by change h3ModIsAnalytic d (h3ConeDom V) _; rw [← hW0H3]; exact hv0.2)
      have hqt : ((![pt.1.1, pt.1.2] : H3ModQ), pt.2) ∈ g1ConeDom V := by
        rw [hW0eq] at hpt0; exact ⟨hpt0.1, hpt0.2⟩
      rw [← h4b2_g1Act_eq_h3Act, ← h4b2_g1Act_eq_h3Act, ← h4b2_g1Act_eq_h3Act]
      exact hG (m + d - k).toNat ((![pt.1.1, pt.1.2] : H3ModQ), pt.2) hqt
    · simp
  · intro m d c P v hP hv k pt hpt
    obtain ⟨V, rZ, rTh, W0, hVo, hrZ, hrTh, _, htube, hW0eq, hW0o, hW0c, hpt0, hW0sub, hW0H3⟩ :=
      hLocPair pt hpt
    have hP0 := hResP hVo htube hP
    have hv0 := h4b2_opModIsAnalytic_mono hv hW0o hW0c hW0sub
    have h1 := h4b2_part1c hG1 V rZ rTh W0 m d (f1ZSmul c P) v hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩)
      (h4b2_f1ZIsAnalytic_smul c hP0) hv0 k pt hpt0
    have h2 := h4b2_part1c hG1 V rZ rTh W0 m d P v hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩) hP0 hv0 k pt hpt0
    rw [h1, opModSmul, h2]
    simp only [opStdModAct, opModOfH3Form]
    split_ifs with hle
    · have hG := (hG1.2.2.2.1 V rZ rTh hVo hrZ hrTh).2.2.2.2.1 m d c P (opModToH3Form d v)
        hP0 (by change h3ModIsAnalytic d (h3ConeDom V) _; rw [← hW0H3]; exact hv0.2)
      have hqt : ((![pt.1.1, pt.1.2] : H3ModQ), pt.2) ∈ g1ConeDom V := by
        rw [hW0eq] at hpt0; exact ⟨hpt0.1, hpt0.2⟩
      rw [← h4b2_g1Act_eq_h3Act, ← h4b2_g1Act_eq_h3Act]
      exact hG (m + d - k).toNat ((![pt.1.1, pt.1.2] : H3ModQ), pt.2) hqt
    · simp
  · intro m d P m1 m2 hP hm1 hm2 k pt hpt
    obtain ⟨V, rZ, rTh, W0, hVo, hrZ, hrTh, _, htube, hW0eq, hW0o, hW0c, hpt0, hW0sub, hW0H3⟩ :=
      hLocPair pt hpt
    have hP0 := hResP hVo htube hP
    have hm10 := h4b2_opModIsAnalytic_mono hm1 hW0o hW0c hW0sub
    have hm20 := h4b2_opModIsAnalytic_mono hm2 hW0o hW0c hW0sub
    have hadd_ana : opModIsAnalytic d W0 (opModAdd m1 m2) := by
      refine ⟨fun deg hdeg x hx => by simp [opModAdd, hm10.1 deg hdeg x hx, hm20.1 deg hdeg x hx],
        hm10.2.1, hm10.2.2.1, hm10.2.2.2.1, fun r => ⟨((hm10.2.2.2.2.1 r).1.add (hm20.2.2.2.2.1 r).1),
          fun qt hqt c hc => by
            change h3ModPiece (opModToH3Form d m1) r (qt.1, c * qt.2) +
              h3ModPiece (opModToH3Form d m2) r (qt.1, c * qt.2) = _
            rw [(hm10.2.2.2.2.1 r).2 qt hqt c hc, (hm20.2.2.2.2.1 r).2 qt hqt c hc]
            change _ = c ^ (d - ↑r) * (h3ModPiece (opModToH3Form d m1) r qt +
              h3ModPiece (opModToH3Form d m2) r qt)
            ring⟩,
        fun K hK hKW => by
          obtain ⟨M1, A1, hM1, hA1, hbd1⟩ := hm10.2.2.2.2.2 K hK hKW
          obtain ⟨M2, A2, hM2, hA2, hbd2⟩ := hm20.2.2.2.2.2 K hK hKW
          refine ⟨M1 + M2, max A1 A2, by linarith, lt_of_lt_of_le hA1 (le_max_left _ _), fun r qt hqt => ?_⟩
          have h1 := hbd1 r qt hqt
          have h2 := hbd2 r qt hqt
          have hA1le : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r
          have hA2le : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r
          calc ‖opModToH3Form d (opModAdd m1 m2) r qt.1 qt.2‖
              ≤ ‖opModToH3Form d m1 r qt.1 qt.2‖ + ‖opModToH3Form d m2 r qt.1 qt.2‖ := norm_add_le _ _
            _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add h1 h2
            _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by
                gcongr
            _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring⟩
    have h1 := h4b2_part1c hG1 V rZ rTh W0 m d P (opModAdd m1 m2) hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩) hP0 hadd_ana k pt hpt0
    have h2 := h4b2_part1c hG1 V rZ rTh W0 m d P m1 hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩) hP0 hm10 k pt hpt0
    have h3 := h4b2_part1c hG1 V rZ rTh W0 m d P m2 hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩) hP0 hm20 k pt hpt0
    rw [h1, opModAdd, h2, h3]
    simp only [opStdModAct, opModOfH3Form]
    split_ifs with hle
    · have hG := (hG1.2.2.2.1 V rZ rTh hVo hrZ hrTh).2.2.2.2.2.1 m d P
        (opModToH3Form d m1) (opModToH3Form d m2) hP0
        (by change h3ModIsAnalytic d (h3ConeDom V) _; rw [← hW0H3]; exact hm10.2)
        (by change h3ModIsAnalytic d (h3ConeDom V) _; rw [← hW0H3]; exact hm20.2)
      have hqt : ((![pt.1.1, pt.1.2] : H3ModQ), pt.2) ∈ g1ConeDom V := by
        rw [hW0eq] at hpt0; exact ⟨hpt0.1, hpt0.2⟩
      rw [← h4b2_g1Act_eq_h3Act, ← h4b2_g1Act_eq_h3Act, ← h4b2_g1Act_eq_h3Act]
      exact hG (m + d - k).toNat ((![pt.1.1, pt.1.2] : H3ModQ), pt.2) hqt
    · simp
  · intro m d c P v hP hv k pt hpt
    obtain ⟨V, rZ, rTh, W0, hVo, hrZ, hrTh, _, htube, hW0eq, hW0o, hW0c, hpt0, hW0sub, hW0H3⟩ :=
      hLocPair pt hpt
    have hP0 := hResP hVo htube hP
    have hv0 := h4b2_opModIsAnalytic_mono hv hW0o hW0c hW0sub
    have hsm_ana : opModIsAnalytic d W0 (opModSmul c v) := by
      refine ⟨fun deg hdeg x hx => by simp [opModSmul, hv0.1 deg hdeg x hx],
        hv0.2.1, hv0.2.2.1, hv0.2.2.2.1, fun r => ⟨analyticOnNhd_const.mul (hv0.2.2.2.2.1 r).1,
          fun qt hqt a ha => by
            change c * h3ModPiece (opModToH3Form d v) r (qt.1, a * qt.2) = _
            rw [(hv0.2.2.2.2.1 r).2 qt hqt a ha]
            change _ = a ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt)
            ring⟩,
        fun K hK hKW => by
          obtain ⟨M, A, hM, hA, hbd⟩ := hv0.2.2.2.2.2 K hK hKW
          refine ⟨‖c‖ * M, A, by positivity, hA, fun r qt hqt => ?_⟩
          change ‖c * opModToH3Form d v r qt.1 qt.2‖ ≤ _
          rw [norm_mul, mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hbd r qt hqt) (norm_nonneg c)⟩
    have h1 := h4b2_part1c hG1 V rZ rTh W0 m d P (opModSmul c v) hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩) hP0 hsm_ana k pt hpt0
    have h2 := h4b2_part1c hG1 V rZ rTh W0 m d P v hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩) hP0 hv0 k pt hpt0
    rw [h1, opModSmul, h2]
    simp only [opStdModAct, opModOfH3Form]
    split_ifs with hle
    · have hG := (hG1.2.2.2.1 V rZ rTh hVo hrZ hrTh).2.2.2.2.2.2.1 m d c P
        (opModToH3Form d v) hP0
        (by change h3ModIsAnalytic d (h3ConeDom V) _; rw [← hW0H3]; exact hv0.2)
      have hqt : ((![pt.1.1, pt.1.2] : H3ModQ), pt.2) ∈ g1ConeDom V := by
        rw [hW0eq] at hpt0; exact ⟨hpt0.1, hpt0.2⟩
      rw [← h4b2_g1Act_eq_h3Act, ← h4b2_g1Act_eq_h3Act]
      exact hG (m + d - k).toNat ((![pt.1.1, pt.1.2] : H3ModQ), pt.2) hqt
    · simp
  · intro P v hP hv pt hpt
    obtain ⟨V, rZ, rTh, W0, hVo, hrZ, hrTh, hqV, htube, hW0eq, hW0o, hW0c, hpt0, hW0sub, _⟩ :=
      hLocPair pt hpt
    have hP0 := hResP hVo htube hP
    have hv0 := h4b2_opModIsAnalytic_mono hv hW0o hW0c hW0sub
    have h1 := h4b2_part1c hG1 V rZ rTh W0 0 0 P v hVo hrZ hrTh hW0o
      (fun x hx => ⟨(hW0c x hx).1, by rw [hW0eq] at hx; exact hx.1⟩) hP0 hv0 0 pt hpt0
    change h4GermStdModAct P v 0 pt.1 pt.2 = _
    rw [h1]
    exact h4b2_opStdModAct_principal0 hVo hrZ hrTh hP0 v hqV (hWc pt hpt).1

private lemma h4b2_opModIsAnalytic_zero {W : Set ((ℂ × ℂ) × ℂ)}
    (hOpen : IsOpen W)
    (hCon : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) (d : ℤ) :
    opModIsAnalytic d W opModZero := by
  have hV := h4b2_conicModDom_eq hOpen hCon
  have hH3o : IsOpen (opModToH3Set W) := by
    rw [hV.2.1]; exact (hV.1.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  refine ⟨fun _ _ _ _ => rfl, hH3o,
    fun qt hqt c hc => (hCon ((qt.1 0, qt.1 1), qt.2) hqt).2 c hc,
    fun qt hqt => (hCon ((qt.1 0, qt.1 1), qt.2) hqt).1,
    fun r => ⟨analyticOnNhd_const (v := (0 : ℂ)), fun _ _ _ _ => by
      change (0 : ℂ) = _ * 0; ring⟩,
    fun K _ _ => ⟨0, 1, le_rfl, zero_lt_one, fun r qt _ => by
      change ‖(0 : ℂ)‖ ≤ _; simp⟩⟩

private lemma h4b2_h4GermStdModAct_zero_right
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hUo : IsOpen U) (hUc : f1IsConic U)
    (hWo : IsOpen W) (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hLift : ∀ pt ∈ W, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ U)
    {m d : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    opModEqOn W (h4GermStdModAct P opModZero) opModZero := by
  have hLaws := h4b2_h4GermStdModAct_laws hF1 hG1 hUo hUc hWo hWc hLift
  have hz : opModIsAnalytic d W opModZero := h4b2_opModIsAnalytic_zero hWo hWc d
  have hsm : opModEqOn W (opModSmul 0 opModZero) opModZero := fun _ _ _ => by
    simp [opModSmul, opModZero]
  have hz0 : opModIsAnalytic d W (opModSmul 0 opModZero) :=
    h4b2_opModIsAnalytic_congr hz (fun deg x hx => (hsm deg x hx).symm)
  intro k pt hpt
  have h1 := hLaws.1 m d P P opModZero (opModSmul 0 opModZero) hP hP hz hz0
    (fun _ _ _ => rfl) (fun deg x hx => (hsm deg x hx).symm) k pt hpt
  have h2 := hLaws.2.2.2.2.2.2.2.1 m d 0 P opModZero hP hz k pt hpt
  rw [h1, h2]; simp [opModSmul, opModZero]

/-- Continuous linear projection `(y, p) ↦ (![y 1, y 2], p 0)` from `F1PhasePt` to `H3ModPt`. -/
private def opModProjCLM : F1PhasePt →L[ℂ] H3ModPt :=
  (ContinuousLinearMap.pi fun i : Fin 2 =>
    (ContinuousLinearMap.proj (R := ℂ) i.succ).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
  ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))

/-- Order-independent linear embedding `OpModSec → F1ZSym`, `(d, y, p) ↦ v d (y 1, y 2) (p 0)`. -/
private def opModToSym (v : OpModSec) : F1ZSym :=
  fun d y p => v d (y 1, y 2) (p 0)

private lemma h4b2_opModToSym_gen0 : opModToSym opModGen0 = f1ZOne := by
  funext d y p
  simp only [opModToSym, opModGen0, f1ZOne, f1OfDrop, f1DropOne]
  split_ifs <;> first | rfl | omega

private lemma h4b2_opModToSym_isAnalytic
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {d : ℤ} {v : OpModSec}
    (hUo : IsOpen U) (hUc : f1IsConic U)
    (hProj : ∀ q ∈ U, ((q.1 1, q.1 2), q.2 0) ∈ W)
    (hv : opModIsAnalytic d W v) :
    f1ZIsAnalytic d U (opModToSym v) := by
  have hProjH3 : ∀ q ∈ U, opModProjCLM q ∈ opModToH3Set W := fun q hq => hProj q hq
  refine ⟨fun deg hdeg q hq => hv.1 deg hdeg _ (hProj q hq), hUo, hUc, fun r => ?_, fun K hK hKU => ?_⟩
  · refine ⟨fun q hq => ?_, fun q hq c hc => ?_⟩
    · have hfun : f1Piece (f1ToDrop d (opModToSym v)) r =
          (fun qt => opModToH3Form d v r qt.1 qt.2) ∘ opModProjCLM := by
        funext z; rfl
      rw [hfun]
      exact ((hv.2.2.2.2.1 r).1 (opModProjCLM q) (hProjH3 q hq)).comp (opModProjCLM.analyticAt q)
    · have hhom := (hv.2.2.2.2.1 r).2 (opModProjCLM q) (hProjH3 q hq) c hc
      simpa [f1Piece, f1ToDrop, opModToSym, h3ModPiece, opModToH3Form, opModProjCLM,
        Pi.smul_apply, smul_eq_mul] using hhom
  · obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 (opModProjCLM '' K)
      (hK.image opModProjCLM.continuous)
      (Set.image_subset_iff.mpr fun q hq => hProjH3 q (hKU hq))
    exact ⟨M, A, hM, hA, fun r q hq => hbd r (opModProjCLM q) ⟨q, hq, rfl⟩⟩

private lemma h4b2_opModToSym_eq_g1FormToSym
    {V : Set H3ModQ} {rZ rTh : ℝ} {W : Set ((ℂ × ℂ) × ℂ)} {d : ℤ} {v : OpModSec}
    (hWeq : W = {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0})
    (hv : opModIsAnalytic d W v) :
    f1ZEqOn (h3Tube V rZ rTh) (opModToSym v) (g1FormToSym d (opModToH3Form d v)) := by
  intro deg q hq
  have hmem : ((q.1 1, q.1 2), q.2 0) ∈ W := by
    rw [hWeq]; exact ⟨hq.2.1, hq.1⟩
  simp only [opModToSym, g1FormToSym, f1OfDrop, opModToH3Form]
  split_ifs with hle
  · have hdeg : d - ((d - deg).toNat : ℤ) = deg := by omega
    rw [hdeg]; rfl
  · exact hv.1 deg (by omega) _ hmem

private lemma h4b2_opModToSym_act_gen0 (hG1 : T_g_1_local_model_v1)
    {W : Set ((ℂ × ℂ) × ℂ)} {d : ℤ} {v : OpModSec}
    (hWo : IsOpen W) (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hv : opModIsAnalytic d W v) :
    opModEqOn W (h4GermStdModAct (opModToSym v) opModGen0) v := by
  have hV := h4b2_conicModDom_eq hWo hWc
  set V : Set H3ModQ := {q | ((q 0, q 1), (1 : ℂ)) ∈ W}
  have hUo := (h4b2_h3Tube_open_conic hV.1 (rZ := 1) (rTheta := 1)).1
  have hUc := (h4b2_h3Tube_open_conic hV.1 (rZ := 1) (rTheta := 1)).2
  have hSv : f1ZIsAnalytic d (h3Tube V 1 1) (opModToSym v) :=
    h4b2_opModToSym_isAnalytic hUo hUc (fun q hq => by rw [hV.2.2]; exact ⟨hq.2.1, hq.1⟩) hv
  have h1 := h4b2_part1c hG1 V 1 1 W d 0 (opModToSym v) opModGen0 hV.1 zero_lt_one zero_lt_one hWo
    (fun x hx => ⟨(hWc x hx).1, (hV.2.2 ▸ hx).1⟩) hSv (h4b2_opModIsAnalytic_gen0 hWo hWc)
  have hEqSym := h4b2_opModToSym_eq_g1FormToSym (rZ := 1) (rTh := 1) hV.2.2 hv
  have hDiv := hG1.2.2.1 V 1 1 d f1ZZero hV.1 zero_lt_one zero_lt_one
    (h4b2_f1ZIsAnalytic_zero d hUo hUc)
  have hGform := hDiv.2.2.2.2.2.2.1 (opModToH3Form d v)
    (by change h3ModIsAnalytic d (h3ConeDom V) _; rw [← hV.2.1]; exact hv.2)
  have hGcongr := (hG1.2.2.2.1 V 1 1 hV.1 zero_lt_one zero_lt_one).2.1 d
    (opModToSym v) (g1FormToSym d (opModToH3Form d v)) g1ModGen g1ModGen hEqSym (fun _ _ _ => rfl)
  intro k pt hpt
  rw [h1 k pt hpt]
  have hgen : opModToH3Form 0 opModGen0 = g1ModGen := by
    funext r q t
    simp only [opModToH3Form, opModGen0, g1ModGen, zero_sub, neg_eq_zero, Nat.cast_eq_zero]
  simp only [opStdModAct, opModOfH3Form, add_zero, hgen]
  split_ifs with hle
  · have hqt : ((![pt.1.1, pt.1.2] : H3ModQ), pt.2) ∈ g1ConeDom V :=
      ⟨(hV.2.2 ▸ hpt).1, (hWc pt hpt).1⟩
    have hact := (hGcongr (d - k).toNat _ hqt).trans (hGform.2 (d - k).toNat _ hqt)
    have hk : d - ((d - k).toNat : ℤ) = k := by omega
    rw [← h4b2_g1Act_eq_h3Act]
    simpa only [opModToH3Form, Matrix.cons_val_zero, Matrix.cons_val_one, hk] using hact
  · exact (hv.1 k (by omega) pt hpt).symm

/-- Master sheaf-local module intertwiner theorem: given any sheaf-local quantization `ψ` lifting
a `Λ_0`-preserving continuous conic map `Φ : U_tgt → U_src` and any analytic order-0 section `u`
on `W_tgt` annihilated by `ψ P_0, ψ D_{q¹}, ψ D_{q²}`, the explicit formula
`τ v := h4GermStdModAct (ψ (opModToSym v)) u` is a filtered `ℂ`-linear `ψ`-semilinear intertwiner
mapping `opModGen0` to `u`! -/
private lemma h4b2_master_sheaf_intertwiner
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    {U_src U_tgt : Set F1PhasePt} {W_src W_tgt : Set ((ℂ × ℂ) × ℂ)}
    {Φ : F1PhasePt → F1PhasePt} {ψ : F1ZSym → F1ZSym} {u : OpModSec}
    (hUsrc_o : IsOpen U_src) (hUsrc_c : f1IsConic U_src) (hUsrc_sub : U_src ⊆ f1ConicSector)
    (hUtgt_o : IsOpen U_tgt) (hUtgt_c : f1IsConic U_tgt)
    (hWsrc_o : IsOpen W_src)
    (hWsrc_c : ∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src)
    (hWtgt_o : IsOpen W_tgt)
    (hWtgt_c : ∀ pt ∈ W_tgt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_tgt)
    (hΦ_cont : ContinuousOn Φ U_tgt)
    (hΦ_hom : ∀ q ∈ U_tgt, ∀ c : ℂ, c ≠ 0 → Φ (q.1, c • q.2) = ((Φ q).1, c • (Φ q).2))
    (_hΦ_maps : Set.MapsTo Φ U_tgt U_src)
    (hψ : f1IsSheafLocalOpMap U_src U_tgt ψ Φ)
    (hLift_src : ∀ pt ∈ W_src, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ U_src)
    (hLift_tgt : ∀ pt ∈ W_tgt, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ U_tgt)
    (hLambda0 : ∀ pt ∈ W_tgt, ∃ q' : ℂ × ℂ, ∃ t' : ℂ,
      (q', t') ∈ W_src ∧ Φ (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) = (![0, q'.1, q'.2], ![t', 0, 0]))
    (hu : opModIsAnalytic 0 W_tgt u)
    (hAnnP0 : opModEqOn W_tgt (h4GermStdModAct (ψ g1OpP0) u) opModZero)
    (hAnnDq : ∀ i : Fin 2, opModEqOn W_tgt (h4GermStdModAct (ψ (g1OpDq i)) u) opModZero) :
    h4IsOpModSemiOn U_src W_src W_tgt h4GermStdModAct h4GermStdModAct ψ
      (fun v => h4GermStdModAct (ψ (opModToSym v)) u) ∧
    opModEqOn W_tgt (h4GermStdModAct (ψ (opModToSym opModGen0)) u) u := by
  have hLocPair : ∀ pt ∈ W_tgt, ∃ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ)
      (W1 W2 : Set ((ℂ × ℂ) × ℂ)),
      IsOpen V1 ∧ 0 < rZ1 ∧ 0 < rTh1 ∧ h3Tube V1 rZ1 rTh1 ⊆ U_src ∧
      W1 = {x | (![x.1.1, x.1.2] : H3ModQ) ∈ V1 ∧ x.2 ≠ 0} ∧
      IsOpen W1 ∧ (∀ x ∈ W1, x.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (x.1, c * x.2) ∈ W1) ∧
      W1 ⊆ W_src ∧ opModToH3Set W1 = h3ConeDom V1 ∧
      IsOpen V2 ∧ 0 < rZ2 ∧ 0 < rTh2 ∧ h3Tube V2 rZ2 rTh2 ⊆ U_tgt ∧
      Set.MapsTo Φ (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) ∧
      W2 = {x | (![x.1.1, x.1.2] : H3ModQ) ∈ V2 ∧ x.2 ≠ 0} ∧
      IsOpen W2 ∧ (∀ x ∈ W2, x.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (x.1, c * x.2) ∈ W2) ∧
      pt ∈ W2 ∧ W2 ⊆ W_tgt := by
    intro pt hpt
    obtain ⟨q', t', hq't', hΦpt⟩ := hLambda0 pt hpt
    have hVsrc := h4b2_conicModDom_eq hWsrc_o hWsrc_c
    have hVtgt := h4b2_conicModDom_eq hWtgt_o hWtgt_c
    set V_src_all : Set H3ModQ := {q | ((q 0, q 1), (1 : ℂ)) ∈ W_src}
    set V_tgt_all : Set H3ModQ := {q | ((q 0, q 1), (1 : ℂ)) ∈ W_tgt}
    have ht' : t' ≠ 0 := (hWsrc_c (q', t') hq't').1
    have hq'_all : (![q'.1, q'.2] : H3ModQ) ∈ V_src_all := (hVsrc.2.2 ▸ hq't').1
    have h1'_mem : ((![0, q'.1, q'.2], ![1, 0, 0]) : F1PhasePt) ∈ U_src := by
      have hsc := hUsrc_c _ (hLift_src (q', t') hq't') t'⁻¹ (inv_ne_zero ht')
      have hvec : (t'⁻¹ • (![t', 0, 0] : F1Coord)) = ![1, 0, 0] := by
        ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, ht']
      rwa [hvec] at hsc
    obtain ⟨δ1, rZ1, rTh1, hδ1, hrZ1, hrTh1, htube1⟩ :=
      h4b2_exists_h3Tube_subset (q0 := ![q'.1, q'.2]) hUsrc_o hUsrc_c h1'_mem
    set V1 : Set H3ModQ := V_src_all ∩ Metric.ball (![q'.1, q'.2] : H3ModQ) δ1
    have hV1o : IsOpen V1 := hVsrc.1.inter Metric.isOpen_ball
    have hU1s : h3Tube V1 rZ1 rTh1 ⊆ U_src := fun z hz => htube1 ⟨hz.1, hz.2.1.2, hz.2.2⟩
    have hU1o : IsOpen (h3Tube V1 rZ1 rTh1) := (h4b2_h3Tube_open_conic hV1o).1
    have hU1c : f1IsConic (h3Tube V1 rZ1 rTh1) := (h4b2_h3Tube_open_conic hV1o).2
    let W1 : Set ((ℂ × ℂ) × ℂ) := {x | (![x.1.1, x.1.2] : H3ModQ) ∈ V1 ∧ x.2 ≠ 0}
    have hc1 : Continuous (fun x : (ℂ × ℂ) × ℂ => (![x.1.1, x.1.2] : H3ModQ)) :=
      continuous_pi fun i => by fin_cases i; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst
    have hW1o : IsOpen W1 := (hV1o.preimage hc1).inter (isOpen_ne.preimage continuous_snd)
    have hW1c : ∀ x ∈ W1, x.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (x.1, c * x.2) ∈ W1 :=
      fun x hx => ⟨hx.2, fun c hc => ⟨hx.1, mul_ne_zero hc hx.2⟩⟩
    have hW1sub : W1 ⊆ W_src := fun x hx => by rw [hVsrc.2.2]; exact ⟨hx.1.1, hx.2⟩
    have hW1H3 : opModToH3Set W1 = h3ConeDom V1 := by
      ext ⟨q, t⟩
      have hq : (![q 0, q 1] : H3ModQ) = q := by funext i; fin_cases i <;> rfl
      simp only [opModToH3Set, W1, h3ConeDom, Set.mem_ofPred_eq, hq]
    set U2_pre : Set F1PhasePt := U_tgt ∩ Φ ⁻¹' (h3Tube V1 rZ1 rTh1)
    have hU2pre_o : IsOpen U2_pre := hΦ_cont.isOpen_inter_preimage hUtgt_o hU1o
    have hU2pre_c : f1IsConic U2_pre := fun z hz c hc => by
      refine ⟨hUtgt_c z hz.1 c hc, ?_⟩
      change Φ (z.1, c • z.2) ∈ h3Tube V1 rZ1 rTh1
      rw [hΦ_hom z hz.1 c hc]; exact hU1c _ hz.2 c hc
    have hpt_pre : ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ U2_pre := by
      refine ⟨hLift_tgt pt hpt, ?_⟩
      change Φ (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) ∈ h3Tube V1 rZ1 rTh1
      rw [hΦpt]
      refine ⟨ht', ⟨hq'_all, Metric.mem_ball_self hδ1⟩, by simpa using hrZ1,
        by simpa using hrTh1, by simpa using hrTh1⟩
    have h1_pre : ((![0, pt.1.1, pt.1.2], ![1, 0, 0]) : F1PhasePt) ∈ U2_pre := by
      have ht := (hWtgt_c pt hpt).1
      have hsc := hU2pre_c _ hpt_pre pt.2⁻¹ (inv_ne_zero ht)
      have hvec : (pt.2⁻¹ • (![pt.2, 0, 0] : F1Coord)) = ![1, 0, 0] := by
        ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, ht]
      rwa [hvec] at hsc
    obtain ⟨δ2, rZ2, rTh2, hδ2, hrZ2, hrTh2, htube2⟩ :=
      h4b2_exists_h3Tube_subset (q0 := ![pt.1.1, pt.1.2]) hU2pre_o hU2pre_c h1_pre
    set V2 : Set H3ModQ := V_tgt_all ∩ Metric.ball (![pt.1.1, pt.1.2] : H3ModQ) δ2
    have hV2o : IsOpen V2 := hVtgt.1.inter Metric.isOpen_ball
    have hU2sub_pre : h3Tube V2 rZ2 rTh2 ⊆ U2_pre := fun z hz => htube2 ⟨hz.1, hz.2.1.2, hz.2.2⟩
    let W2 : Set ((ℂ × ℂ) × ℂ) := {x | (![x.1.1, x.1.2] : H3ModQ) ∈ V2 ∧ x.2 ≠ 0}
    have hW2o : IsOpen W2 := (hV2o.preimage hc1).inter (isOpen_ne.preimage continuous_snd)
    have hW2c : ∀ x ∈ W2, x.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (x.1, c * x.2) ∈ W2 :=
      fun x hx => ⟨hx.2, fun c hc => ⟨hx.1, mul_ne_zero hc hx.2⟩⟩
    have hW2sub : W2 ⊆ W_tgt := fun x hx => by rw [hVtgt.2.2]; exact ⟨hx.1.1, hx.2⟩
    have hpt2 : pt ∈ W2 := ⟨⟨(hVtgt.2.2 ▸ hpt).1, Metric.mem_ball_self hδ2⟩, (hWtgt_c pt hpt).1⟩
    exact ⟨V1, V2, rZ1, rTh1, rZ2, rTh2, W1, W2, hV1o, hrZ1, hrTh1, hU1s, rfl, hW1o, hW1c, hW1sub,
      hW1H3, hV2o, hrZ2, hrTh2, fun z hz => (hU2sub_pre hz).1, fun z hz => (hU2sub_pre hz).2,
      rfl, hW2o, hW2c, hpt2, hW2sub⟩
  have hResP : ∀ {m : ℤ} {U1 : Set F1PhasePt} {P : F1ZSym},
      IsOpen U1 → f1IsConic U1 → U1 ⊆ U_src → f1ZIsAnalytic m U_src P → f1ZIsAnalytic m U1 P :=
    fun hUo hUc hsub hP => ⟨fun k hk z hz => hP.1 k hk z (hsub hz), hUo, hUc,
      fun r => ⟨(hP.2.2.2.1 r).1.mono hsub, fun z hz c hc => (hP.2.2.2.1 r).2 z (hsub hz) c hc⟩,
      fun K hK hKs => hP.2.2.2.2 K hK (hKs.trans hsub)⟩
  have hResSec : ∀ {m : ℤ} {U1 : Set F1PhasePt} {P : F1ZSym},
      IsOpen U1 → f1IsConic U1 → U1 ⊆ f1ConicSector → f1ZIsAnalytic m f1ConicSector P → f1ZIsAnalytic m U1 P :=
    fun hUo hUc hsub hP => ⟨fun k hk z hz => hP.1 k hk z (hsub hz), hUo, hUc,
      fun r => ⟨(hP.2.2.2.1 r).1.mono hsub, fun z hz c hc => (hP.2.2.2.1 r).2 z (hsub hz) c hc⟩,
      fun K hK hKs => hP.2.2.2.2 K hK (hKs.trans hsub)⟩
  have hLiftW : ∀ {V : Set H3ModQ} {rZ rTh : ℝ} {W0 : Set ((ℂ × ℂ) × ℂ)},
      0 < rZ → 0 < rTh → W0 = {x | (![x.1.1, x.1.2] : H3ModQ) ∈ V ∧ x.2 ≠ 0} →
      ∀ x ∈ W0, ((![0, x.1.1, x.1.2], ![x.2, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh := by
    intro V rZ rTh W0 hrZ hrTh hWeq x hx
    rw [hWeq] at hx
    exact ⟨hx.2, hx.1, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- (1) Congruence
    intro d m1 m2 hm1 hm2 hEq k pt hpt
    obtain ⟨V1, V2, rZ1, rTh1, rZ2, rTh2, W1, W2, hV1o, hrZ1, hrTh1, hU1s, hW1eq, hW1o, hW1c,
      hW1sub, _, hV2o, hrZ2, hrTh2, hU2s, hMaps12, hW2eq, hW2o, hW2c, hpt2, hW2sub⟩ := hLocPair pt hpt
    have hU1oc := h4b2_h3Tube_open_conic hV1o (rZ := rZ1) (rTheta := rTh1)
    have hU2oc := h4b2_h3Tube_open_conic hV2o (rZ := rZ2) (rTheta := rTh2)
    have hψ12 := hψ _ _ hU1oc.1 hU1oc.2 hU1s hU2oc.1 hU2oc.2 hU2s hMaps12
    have hProj1 : ∀ q ∈ h3Tube V1 rZ1 rTh1, ((q.1 1, q.1 2), q.2 0) ∈ W1 :=
      fun q hq => by rw [hW1eq]; exact ⟨hq.2.1, hq.1⟩
    have hS1 := h4b2_opModToSym_isAnalytic hU1oc.1 hU1oc.2 hProj1
      (h4b2_opModIsAnalytic_mono hm1 hW1o hW1c hW1sub)
    have hS2 := h4b2_opModToSym_isAnalytic hU1oc.1 hU1oc.2 hProj1
      (h4b2_opModIsAnalytic_mono hm2 hW1o hW1c hW1sub)
    have hSEq : f1ZEqOn (h3Tube V1 rZ1 rTh1) (opModToSym m1) (opModToSym m2) :=
      fun deg q hq => hEq deg _ (hW1sub (hProj1 q hq))
    have hLaws2 := h4b2_h4GermStdModAct_laws hF1 hG1 hU2oc.1 hU2oc.2 hW2o hW2c
      (hLiftW hrZ2 hrTh2 hW2eq)
    exact hLaws2.1 d 0 _ _ u u (hψ12.2.2.2.2.1 d _ hS1).1 (hψ12.2.2.2.2.1 d _ hS2).1
      (h4b2_opModIsAnalytic_mono hu hW2o hW2c hW2sub)
      (h4b2_opModIsAnalytic_mono hu hW2o hW2c hW2sub)
      (hψ12.1 _ _ hSEq) (fun _ _ _ => rfl) k pt hpt2
  · -- (2) Additivity
    intro d m1 m2 hm1 hm2 k pt hpt
    obtain ⟨V1, V2, rZ1, rTh1, rZ2, rTh2, W1, W2, hV1o, hrZ1, hrTh1, hU1s, hW1eq, hW1o, hW1c,
      hW1sub, _, hV2o, hrZ2, hrTh2, hU2s, hMaps12, hW2eq, hW2o, hW2c, hpt2, hW2sub⟩ := hLocPair pt hpt
    have hU1oc := h4b2_h3Tube_open_conic hV1o (rZ := rZ1) (rTheta := rTh1)
    have hU2oc := h4b2_h3Tube_open_conic hV2o (rZ := rZ2) (rTheta := rTh2)
    have hψ12 := hψ _ _ hU1oc.1 hU1oc.2 hU1s hU2oc.1 hU2oc.2 hU2s hMaps12
    have hProj1 : ∀ q ∈ h3Tube V1 rZ1 rTh1, ((q.1 1, q.1 2), q.2 0) ∈ W1 :=
      fun q hq => by rw [hW1eq]; exact ⟨hq.2.1, hq.1⟩
    have hS1 := h4b2_opModToSym_isAnalytic hU1oc.1 hU1oc.2 hProj1
      (h4b2_opModIsAnalytic_mono hm1 hW1o hW1c hW1sub)
    have hS2 := h4b2_opModToSym_isAnalytic hU1oc.1 hU1oc.2 hProj1
      (h4b2_opModIsAnalytic_mono hm2 hW1o hW1c hW1sub)
    have hP1 := (hψ12.2.2.2.2.1 d _ hS1).1
    have hP2 := (hψ12.2.2.2.2.1 d _ hS2).1
    have hP12 := (hψ12.2.2.2.2.1 d _ (h4b2_f1ZIsAnalytic_add hS1 hS2)).1
    have hLaws2 := h4b2_h4GermStdModAct_laws hF1 hG1 hU2oc.1 hU2oc.2 hW2o hW2c
      (hLiftW hrZ2 hrTh2 hW2eq)
    have hu2 := h4b2_opModIsAnalytic_mono hu hW2o hW2c hW2sub
    have h1 := hLaws2.1 d 0 _ _ u u hP12 (h4b2_f1ZIsAnalytic_add hP1 hP2) hu2 hu2
      (hψ12.2.2.1 (opModToSym m1) (opModToSym m2)) (fun _ _ _ => rfl) k pt hpt2
    exact h1.trans (hLaws2.2.2.2.2.1 d 0 _ _ u hP1 hP2 hu2 k pt hpt2)
  · -- (3) Scalar linearity
    intro d c v hv k pt hpt
    obtain ⟨V1, V2, rZ1, rTh1, rZ2, rTh2, W1, W2, hV1o, hrZ1, hrTh1, hU1s, hW1eq, hW1o, hW1c,
      hW1sub, _, hV2o, hrZ2, hrTh2, hU2s, hMaps12, hW2eq, hW2o, hW2c, hpt2, hW2sub⟩ := hLocPair pt hpt
    have hU1oc := h4b2_h3Tube_open_conic hV1o (rZ := rZ1) (rTheta := rTh1)
    have hU2oc := h4b2_h3Tube_open_conic hV2o (rZ := rZ2) (rTheta := rTh2)
    have hψ12 := hψ _ _ hU1oc.1 hU1oc.2 hU1s hU2oc.1 hU2oc.2 hU2s hMaps12
    have hProj1 : ∀ q ∈ h3Tube V1 rZ1 rTh1, ((q.1 1, q.1 2), q.2 0) ∈ W1 :=
      fun q hq => by rw [hW1eq]; exact ⟨hq.2.1, hq.1⟩
    have hS := h4b2_opModToSym_isAnalytic hU1oc.1 hU1oc.2 hProj1
      (h4b2_opModIsAnalytic_mono hv hW1o hW1c hW1sub)
    have hP := (hψ12.2.2.2.2.1 d _ hS).1
    have hPc := (hψ12.2.2.2.2.1 d _ (h4b2_f1ZIsAnalytic_smul c hS)).1
    have hLaws2 := h4b2_h4GermStdModAct_laws hF1 hG1 hU2oc.1 hU2oc.2 hW2o hW2c
      (hLiftW hrZ2 hrTh2 hW2eq)
    have hu2 := h4b2_opModIsAnalytic_mono hu hW2o hW2c hW2sub
    have h1 := hLaws2.1 d 0 _ _ u u hPc (h4b2_f1ZIsAnalytic_smul c hP) hu2 hu2
      (hψ12.2.2.2.1 c (opModToSym v)) (fun _ _ _ => rfl) k pt hpt2
    exact h1.trans (hLaws2.2.2.2.2.2.1 d 0 c _ u hP hu2 k pt hpt2)
  · -- (4) Filtered analyticity
    intro d v hv
    refine h4b2_opModIsAnalytic_of_local hWtgt_o hWtgt_c fun pt hpt => ?_
    obtain ⟨V1, V2, rZ1, rTh1, rZ2, rTh2, W1, W2, hV1o, hrZ1, hrTh1, hU1s, hW1eq, hW1o, hW1c,
      hW1sub, _, hV2o, hrZ2, hrTh2, hU2s, hMaps12, hW2eq, hW2o, hW2c, hpt2, hW2sub⟩ := hLocPair pt hpt
    have hU1oc := h4b2_h3Tube_open_conic hV1o (rZ := rZ1) (rTheta := rTh1)
    have hU2oc := h4b2_h3Tube_open_conic hV2o (rZ := rZ2) (rTheta := rTh2)
    have hψ12 := hψ _ _ hU1oc.1 hU1oc.2 hU1s hU2oc.1 hU2oc.2 hU2s hMaps12
    have hProj1 : ∀ q ∈ h3Tube V1 rZ1 rTh1, ((q.1 1, q.1 2), q.2 0) ∈ W1 :=
      fun q hq => by rw [hW1eq]; exact ⟨hq.2.1, hq.1⟩
    have hS := h4b2_opModToSym_isAnalytic hU1oc.1 hU1oc.2 hProj1
      (h4b2_opModIsAnalytic_mono hv hW1o hW1c hW1sub)
    have hLaws2 := h4b2_h4GermStdModAct_laws hF1 hG1 hU2oc.1 hU2oc.2 hW2o hW2c
      (hLiftW hrZ2 hrTh2 hW2eq)
    have hana := hLaws2.2.1 d 0 _ u (hψ12.2.2.2.2.1 d _ hS).1
      (h4b2_opModIsAnalytic_mono hu hW2o hW2c hW2sub)
    rw [add_zero] at hana
    exact ⟨W2, hpt2, hW2sub, hana⟩
  · -- (5) Semilinearity
    intro m d P v hP hv k pt hpt
    obtain ⟨V1, V2, rZ1, rTh1, rZ2, rTh2, W1, W2, hV1o, hrZ1, hrTh1, hU1s, hW1eq, hW1o, hW1c,
      hW1sub, hW1H3, hV2o, hrZ2, hrTh2, hU2s, hMaps12, hW2eq, hW2o, hW2c, hpt2, hW2sub⟩ := hLocPair pt hpt
    set U1 : Set F1PhasePt := h3Tube V1 rZ1 rTh1
    set U2 : Set F1PhasePt := h3Tube V2 rZ2 rTh2
    have hU1oc := h4b2_h3Tube_open_conic hV1o (rZ := rZ1) (rTheta := rTh1)
    have hU2oc := h4b2_h3Tube_open_conic hV2o (rZ := rZ2) (rTheta := rTh2)
    have hψ12 := hψ U1 U2 hU1oc.1 hU1oc.2 hU1s hU2oc.1 hU2oc.2 hU2s hMaps12
    have hProj1 : ∀ q ∈ U1, ((q.1 1, q.1 2), q.2 0) ∈ W1 :=
      fun q hq => by rw [hW1eq]; exact ⟨hq.2.1, hq.1⟩
    have hP1 := hResP hU1oc.1 hU1oc.2 hU1s hP
    have hv1 := h4b2_opModIsAnalytic_mono hv hW1o hW1c hW1sub
    have hSv1 := h4b2_opModToSym_isAnalytic hU1oc.1 hU1oc.2 hProj1 hv1
    have hP0 := h4b2_f1ZIsAnalytic_prod hF1 hP1 hSv1
    set P0 : F1ZSym := f1ZProd m d P (opModToSym v)
    have hDiv := hG1.2.2.1 V1 rZ1 rTh1 (m + d) P0 hV1o hrZ1 hrTh1 hP0
    set Q0 := g1DivQP0 (m + d) P0
    set Q1 := g1DivQTheta (m + d) P0 0
    set Q2 := g1DivQTheta (m + d) P0 1
    set rem := g1DivRemForm (m + d) P0
    have hLaws1 := h4b2_h4GermStdModAct_laws hF1 hG1 hU1oc.1 hU1oc.2 hW1o hW1c
      (hLiftW hrZ1 hrTh1 hW1eq)
    have hPv1 : opModIsAnalytic (m + d) W1 (h4GermStdModAct P v) := hLaws1.2.1 m d P v hP1 hv1
    have hP0Gen : opModEqOn W1 (h4GermStdModAct P0 opModGen0) (h4GermStdModAct P v) := by
      have hgen1 := h4b2_opModIsAnalytic_gen0 hW1o hW1c
      have hassoc := hLaws1.2.2.2.1 m d 0 P (opModToSym v) opModGen0 hP1 hSv1 hgen1
      have hact := h4b2_opModToSym_act_gen0 hG1 hW1o hW1c hv1
      have hcongr := hLaws1.1 m d P P (h4GermStdModAct (opModToSym v) opModGen0) v
        hP1 hP1 (by simpa using hLaws1.2.1 d 0 _ _ hSv1 hgen1) hv1 (fun _ _ _ => rfl) hact
      intro deg x hx; exact (hassoc deg x hx).trans (hcongr deg x hx)
    have hRemEq : f1ZEqOn U1 (g1FormToSym (m + d) rem) (opModToSym (h4GermStdModAct P v)) := by
      have hpart1c := h4b2_part1c hG1 V1 rZ1 rTh1 W1 (m + d) 0 P0 opModGen0 hV1o hrZ1 hrTh1 hW1o
        (fun x hx => ⟨(hW1c x hx).1, (hW1eq ▸ hx).1⟩) hP0 (h4b2_opModIsAnalytic_gen0 hW1o hW1c)
      have hgen : opModToH3Form 0 opModGen0 = g1ModGen := by
        funext r q t; simp [opModToH3Form, opModGen0, g1ModGen]
      intro deg q hq
      simp only [g1FormToSym, f1OfDrop, opModToSym]
      split_ifs with hle
      · have hqt : ((![q.1 1, q.1 2] : H3ModQ), q.2 0) ∈ h3ConeDom V1 := ⟨hq.2.1, hq.1⟩
        have h1 : rem (m + d - deg).toNat ![q.1 1, q.1 2] (q.2 0) =
            g1Act (m + d) P0 g1ModGen (m + d - deg).toNat ![q.1 1, q.1 2] (q.2 0) :=
          (hDiv.2.2.2.2.2.1 (m + d - deg).toNat _ hqt).symm
        have h2 : opStdModAct (m + d) 0 P0 opModGen0 deg (q.1 1, q.1 2) (q.2 0) =
            g1Act (m + d) P0 g1ModGen (m + d - deg).toNat ![q.1 1, q.1 2] (q.2 0) := by
          simp [opStdModAct, opModOfH3Form, add_zero, hle, hgen]; rfl
        have h3 := hpart1c deg _ (hProj1 q hq)
        have h4 := hP0Gen deg _ (hProj1 q hq)
        exact h1.trans (h2.symm.trans (h3.symm.trans h4))
      · exact (hPv1.1 deg (by omega) _ (hProj1 q hq)).symm
    have hP0_ana : f1ZIsAnalytic 1 U1 g1OpP0 :=
      hResSec hU1oc.1 hU1oc.2 (hU1s.trans hUsrc_sub) hG1.1.2.2.1
    have hDq0_ana : f1ZIsAnalytic 1 U1 (g1OpDq 0) :=
      hResSec hU1oc.1 hU1oc.2 (hU1s.trans hUsrc_sub) (hG1.1.2.2.2.1 0)
    have hDq1_ana : f1ZIsAnalytic 1 U1 (g1OpDq 1) :=
      hResSec hU1oc.1 hU1oc.2 (hU1s.trans hUsrc_sub) (hG1.1.2.2.2.1 1)
    have hSRem := h4b2_opModToSym_isAnalytic hU1oc.1 hU1oc.2 hProj1 hPv1
    -- Push the division identity forward by ψ to U2
    have hDivU1 : f1ZEqOn U1 P0
        (f1ZAdd (f1ZAdd (f1ZProd (m + d - 1) 1 Q0 g1OpP0)
          (f1ZAdd (f1ZProd (m + d - 1) 1 Q1 (g1OpDq 0)) (f1ZProd (m + d - 1) 1 Q2 (g1OpDq 1))))
          (opModToSym (h4GermStdModAct P v))) := fun deg q hq => by
      have h1 := hDiv.2.2.2.2.1 deg q hq
      have h2 := hRemEq deg q hq
      simp only [f1ZAdd] at h1 ⊢; rw [h1, h2]
    have hψP0_eq : f1ZEqOn U2 (f1ZProd m d (ψ P) (ψ (opModToSym v)))
        (f1ZAdd (f1ZAdd (f1ZProd (m + d - 1) 1 (ψ Q0) (ψ g1OpP0))
          (f1ZAdd (f1ZProd (m + d - 1) 1 (ψ Q1) (ψ (g1OpDq 0)))
            (f1ZProd (m + d - 1) 1 (ψ Q2) (ψ (g1OpDq 1)))))
          (ψ (opModToSym (h4GermStdModAct P v)))) := by
      have hL := hψ12.2.2.2.2.2.1 m d P (opModToSym v) hP1 hSv1
      have hMid := hψ12.1 _ _ hDivU1
      have hA1 := hψ12.2.2.1
        (f1ZAdd (f1ZProd (m + d - 1) 1 Q0 g1OpP0)
          (f1ZAdd (f1ZProd (m + d - 1) 1 Q1 (g1OpDq 0)) (f1ZProd (m + d - 1) 1 Q2 (g1OpDq 1))))
        (opModToSym (h4GermStdModAct P v))
      have hA2 := hψ12.2.2.1 (f1ZProd (m + d - 1) 1 Q0 g1OpP0)
        (f1ZAdd (f1ZProd (m + d - 1) 1 Q1 (g1OpDq 0)) (f1ZProd (m + d - 1) 1 Q2 (g1OpDq 1)))
      have hA3 := hψ12.2.2.1 (f1ZProd (m + d - 1) 1 Q1 (g1OpDq 0)) (f1ZProd (m + d - 1) 1 Q2 (g1OpDq 1))
      have hM0 := hψ12.2.2.2.2.2.1 (m + d - 1) 1 Q0 g1OpP0 hDiv.1 hP0_ana
      have hM1 := hψ12.2.2.2.2.2.1 (m + d - 1) 1 Q1 (g1OpDq 0) hDiv.2.1 hDq0_ana
      have hM2 := hψ12.2.2.2.2.2.1 (m + d - 1) 1 Q2 (g1OpDq 1) hDiv.2.2.1 hDq1_ana
      intro deg q hq
      have h1 := (hL deg q hq).symm.trans ((hMid deg q hq).trans (hA1 deg q hq))
      have h2 := hA2 deg q hq
      have h3 := hA3 deg q hq
      simp only [f1ZAdd] at h1 h2 h3 ⊢
      rw [h1, h2, h3, hM0 deg q hq, hM1 deg q hq, hM2 deg q hq]
    -- Act on u on (U2, W2)
    have hLaws2 := h4b2_h4GermStdModAct_laws hF1 hG1 hU2oc.1 hU2oc.2 hW2o hW2c
      (hLiftW hrZ2 hrTh2 hW2eq)
    have hu2 := h4b2_opModIsAnalytic_mono hu hW2o hW2c hW2sub
    have hψP_a := (hψ12.2.2.2.2.1 m P hP1).1
    have hψSv_a := (hψ12.2.2.2.2.1 d _ hSv1).1
    have hψQ0_a := (hψ12.2.2.2.2.1 (m + d - 1) Q0 hDiv.1).1
    have hψQ1_a := (hψ12.2.2.2.2.1 (m + d - 1) Q1 hDiv.2.1).1
    have hψQ2_a := (hψ12.2.2.2.2.1 (m + d - 1) Q2 hDiv.2.2.1).1
    have hψP0_a := (hψ12.2.2.2.2.1 1 g1OpP0 hP0_ana).1
    have hψD0_a := (hψ12.2.2.2.2.1 1 (g1OpDq 0) hDq0_ana).1
    have hψD1_a := (hψ12.2.2.2.2.1 1 (g1OpDq 1) hDq1_ana).1
    have hψRem_a := (hψ12.2.2.2.2.1 (m + d) _ hSRem).1
    have hAnnTerm : ∀ (Q L : F1ZSym), f1ZIsAnalytic (m + d - 1) U2 Q → f1ZIsAnalytic 1 U2 L →
        opModEqOn W2 (h4GermStdModAct L u) opModZero →
        opModEqOn W2 (h4GermStdModAct (f1ZProd (m + d - 1) 1 Q L) u) opModZero := by
      intro Q L hQa hLa hLann deg x hx
      have h1 := hLaws2.2.2.2.1 (m + d - 1) 1 0 Q L u hQa hLa hu2 deg x hx
      have hLu_a : opModIsAnalytic 1 W2 (h4GermStdModAct L u) := by
        simpa using hLaws2.2.1 1 0 L u hLa hu2
      have h2 := hLaws2.1 (m + d - 1) 1 Q Q (h4GermStdModAct L u) opModZero hQa hQa hLu_a
        (h4b2_opModIsAnalytic_zero hW2o hW2c 1) (fun _ _ _ => rfl) hLann deg x hx
      have h3 := h4b2_h4GermStdModAct_zero_right hF1 hG1 hU2oc.1 hU2oc.2 hW2o hW2c
        (hLiftW hrZ2 hrTh2 hW2eq) (d := 1) hQa deg x hx
      exact h1.trans (h2.trans h3)
    have hZ0 := hAnnTerm _ _ hψQ0_a hψP0_a (fun deg x hx => hAnnP0 deg x (hW2sub hx))
    have hZ1 := hAnnTerm _ _ hψQ1_a hψD0_a (fun deg x hx => hAnnDq 0 deg x (hW2sub hx))
    have hZ2 := hAnnTerm _ _ hψQ2_a hψD1_a (fun deg x hx => hAnnDq 1 deg x (hW2sub hx))
    have hT0_a : f1ZIsAnalytic (m + d) U2 (f1ZProd (m + d - 1) 1 (ψ Q0) (ψ g1OpP0)) := by
      simpa [sub_add_cancel] using h4b2_f1ZIsAnalytic_prod hF1 hψQ0_a hψP0_a
    have hT1_a : f1ZIsAnalytic (m + d) U2 (f1ZProd (m + d - 1) 1 (ψ Q1) (ψ (g1OpDq 0))) := by
      simpa [sub_add_cancel] using h4b2_f1ZIsAnalytic_prod hF1 hψQ1_a hψD0_a
    have hT2_a : f1ZIsAnalytic (m + d) U2 (f1ZProd (m + d - 1) 1 (ψ Q2) (ψ (g1OpDq 1))) := by
      simpa [sub_add_cancel] using h4b2_f1ZIsAnalytic_prod hF1 hψQ2_a hψD1_a
    have hRHS_a := h4b2_f1ZIsAnalytic_add (h4b2_f1ZIsAnalytic_add hT0_a (h4b2_f1ZIsAnalytic_add hT1_a hT2_a)) hψRem_a
    have hLHS_act := hLaws2.2.2.2.1 m d 0 (ψ P) (ψ (opModToSym v)) u hψP_a hψSv_a hu2 k pt hpt2
    have hCongr_act := hLaws2.1 (m + d) 0 _ _ u u (h4b2_f1ZIsAnalytic_prod hF1 hψP_a hψSv_a) hRHS_a
      hu2 hu2 hψP0_eq (fun _ _ _ => rfl) k pt hpt2
    have hS1 := hLaws2.2.2.2.2.1 (m + d) 0 _ _ u
      (h4b2_f1ZIsAnalytic_add hT0_a (h4b2_f1ZIsAnalytic_add hT1_a hT2_a)) hψRem_a hu2 k pt hpt2
    have hS2 := hLaws2.2.2.2.2.1 (m + d) 0 _ _ u hT0_a (h4b2_f1ZIsAnalytic_add hT1_a hT2_a) hu2 k pt hpt2
    have hS3 := hLaws2.2.2.2.2.1 (m + d) 0 _ _ u hT1_a hT2_a hu2 k pt hpt2
    have hAll : h4GermStdModAct (ψ P) (h4GermStdModAct (ψ (opModToSym v)) u) k pt.1 pt.2 =
        h4GermStdModAct (ψ (opModToSym (h4GermStdModAct P v))) u k pt.1 pt.2 := by
      rw [← hLHS_act, hCongr_act, hS1]
      change h4GermStdModAct _ u k pt.1 pt.2 + _ = _
      rw [hS2]
      change (h4GermStdModAct _ u k pt.1 pt.2 + h4GermStdModAct _ u k pt.1 pt.2) + _ = _
      rw [hS3]
      change (h4GermStdModAct _ u k pt.1 pt.2 + (h4GermStdModAct _ u k pt.1 pt.2 +
        h4GermStdModAct _ u k pt.1 pt.2)) + _ = _
      rw [hZ0 k pt hpt2, hZ1 k pt hpt2, hZ2 k pt hpt2]
      simp [opModZero]
    exact hAll.symm
  · -- Value on opModGen0
    intro k pt hpt
    obtain ⟨V1, V2, rZ1, rTh1, rZ2, rTh2, W1, W2, hV1o, hrZ1, hrTh1, hU1s, _, _, _, _, _,
      hV2o, hrZ2, hrTh2, hU2s, hMaps12, hW2eq, hW2o, hW2c, hpt2, hW2sub⟩ := hLocPair pt hpt
    have hU1oc := h4b2_h3Tube_open_conic hV1o (rZ := rZ1) (rTheta := rTh1)
    have hU2oc := h4b2_h3Tube_open_conic hV2o (rZ := rZ2) (rTheta := rTh2)
    have hψ12 := hψ _ _ hU1oc.1 hU1oc.2 hU1s hU2oc.1 hU2oc.2 hU2s hMaps12
    have hLaws2 := h4b2_h4GermStdModAct_laws hF1 hG1 hU2oc.1 hU2oc.2 hW2o hW2c
      (hLiftW hrZ2 hrTh2 hW2eq)
    have hu2 := h4b2_opModIsAnalytic_mono hu hW2o hW2c hW2sub
    rw [h4b2_opModToSym_gen0]
    have h1 := hLaws2.1 0 0 (ψ f1ZOne) f1ZOne u u
      (hψ12.2.2.2.2.1 0 f1ZOne (h4b2_f1ZIsAnalytic_one hU1oc.1 hU1oc.2)).1
      (h4b2_f1ZIsAnalytic_one hU2oc.1 hU2oc.2) hu2 hu2 hψ12.2.1 (fun _ _ _ => rfl) k pt hpt2
    exact h1.trans (hLaws2.2.2.1 0 u hu2 k pt hpt2)

/-- Local endomorphism rigidity: any sheaf-local `id`-semilinear endomorphism `T` of `ℳ_0` on a
conic open `W` (possibly disconnected!) with `opModPrincipal 0 (T opModGen0) = 1` equals `id`
on every analytic section on `W`. -/
private lemma h4b2_modEnd_eq_id_of_principal1
    (hG1 : T_g_1_local_model_v1) (hG3 : T_g_3_moving_modules_and_framing_v1)
    {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W) (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    {T : OpModSec → OpModSec}
    (hSemi : ∀ (V : Set H3ModQ) (rZ rTh : ℝ),
      IsOpen V → 0 < rZ → 0 < rTh →
      let W0 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0}
      W0 ⊆ W →
      h4IsOpModSemiOn (h3Tube V rZ rTh) W0 W0 h4GermStdModAct h4GermStdModAct id T)
    (hPrin : ∀ pt ∈ W, opModPrincipal 0 (T opModGen0) pt.1 pt.2 = 1) :
    ∀ d v, opModIsAnalytic d W v → opModEqOn W (T v) v := by
  intro d v hv k pt hpt
  have hV := h4b2_conicModDom_eq hWo hWc
  set V_all : Set H3ModQ := {q | ((q 0, q 1), (1 : ℂ)) ∈ W}
  have hq0 : (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_all := (hV.2.2 ▸ hpt).1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV.1 (![pt.1.1, pt.1.2] : H3ModQ) hq0
  set V : Set H3ModQ := Metric.ball (![pt.1.1, pt.1.2] : H3ModQ) δ
  set W0 : Set ((ℂ × ℂ) × ℂ) := {x | (![x.1.1, x.1.2] : H3ModQ) ∈ V ∧ x.2 ≠ 0}
  have hc1 : Continuous (fun x : (ℂ × ℂ) × ℂ => (![x.1.1, x.1.2] : H3ModQ)) :=
    continuous_pi fun i => by fin_cases i; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst
  have hW0o : IsOpen W0 := (Metric.isOpen_ball.preimage hc1).inter (isOpen_ne.preimage continuous_snd)
  have hW0c : ∀ x ∈ W0, x.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (x.1, c * x.2) ∈ W0 :=
    fun x hx => ⟨hx.2, fun c hc => ⟨hx.1, mul_ne_zero hc hx.2⟩⟩
  have hW0sub : W0 ⊆ W := fun x hx => by rw [hV.2.2]; exact ⟨hball hx.1, hx.2⟩
  have hpt0 : pt ∈ W0 := ⟨Metric.mem_ball_self hδ, (hWc pt hpt).1⟩
  have hIdSemi : h4IsOpModSemiOn (h3Tube V 1 1) W0 W0 h4GermStdModAct h4GermStdModAct id id :=
    ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
     fun _ _ h => h, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  have hEq := h4b2_part2b_uniqueness hG1 hG3 (h4b2_part1c hG1) V V 1 1 id id T id
    Metric.isOpen_ball (convex_ball _ _).isPreconnected ⟨_, Metric.mem_ball_self hδ⟩
    Metric.isOpen_ball zero_lt_one zero_lt_one hIdSemi (hSemi V 1 1 Metric.isOpen_ball zero_lt_one zero_lt_one hW0sub)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ hw => ⟨hw, fun _ _ _ => rfl⟩)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => rfl)
    ⟨pt, hpt0, by simp [opModPrincipal, opModGen0], by rw [hPrin pt hpt]; simp [opModPrincipal, opModGen0]⟩
    d v (h4b2_opModIsAnalytic_mono hv hW0o hW0c hW0sub)
  exact hEq k pt hpt0

/-! ### Block 3.2B.2: Antilinear Conjugation `f1ZConj` Analyticity and Sheaf-Local Conjugation -/

private def conjPhasePt (q : F1PhasePt) : F1PhasePt :=
  (conjVec q.1, conjVec q.2)

private lemma h4b2_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  ext i; simp [conjVec]

private lemma h4b2_conjPhasePt_invol (q : F1PhasePt) : conjPhasePt (conjPhasePt q) = q := by
  ext i <;> simp [conjPhasePt, conjVec]

private lemma h4b2_conjPhasePt_add (q1 q2 : F1PhasePt) :
    conjPhasePt (q1 + q2) = conjPhasePt q1 + conjPhasePt q2 := by
  ext i <;> simp [conjPhasePt, conjVec]

private lemma h4b2_conjPhasePt_smul (c : ℂ) (q : F1PhasePt) :
    conjPhasePt (c • q) = star c • conjPhasePt q := by
  ext i <;> simp [conjPhasePt, conjVec]

private lemma h4b2_conjPhasePt_norm (q : F1PhasePt) : ‖conjPhasePt q‖ = ‖q‖ := by
  have hv : ∀ v : F1Coord, ‖conjVec v‖ = ‖v‖ := fun v => by
    simp only [Pi.norm_def, conjVec, nnnorm_star]
  simp only [Prod.norm_def, conjPhasePt, hv]

private lemma h4b2_conjPhasePt_continuous : Continuous conjPhasePt := by
  have hc : Continuous (conjVec (N := 3)) :=
    continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)
  exact (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)

private def h4b2_conjPhaseCMM {n : ℕ}
    (M : ContinuousMultilinearMap ℂ (fun _ : Fin n => F1PhasePt) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => F1PhasePt) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun v => star (M (fun i => conjPhasePt (v i)))
      map_update_add' := fun v i x y => by
        have h : (fun k => conjPhasePt (Function.update v i (x + y) k)) =
            Function.update (fun k => conjPhasePt (v k)) i (conjPhasePt x + conjPhasePt y) := by
          funext k; by_cases hk : k = i <;> simp [hk, h4b2_conjPhasePt_add]
        have hx : (fun k => conjPhasePt (Function.update v i x k)) =
            Function.update (fun k => conjPhasePt (v k)) i (conjPhasePt x) := by
          funext k; by_cases hk : k = i <;> simp [hk]
        have hy : (fun k => conjPhasePt (Function.update v i y k)) =
            Function.update (fun k => conjPhasePt (v k)) i (conjPhasePt y) := by
          funext k; by_cases hk : k = i <;> simp [hk]
        rw [h, hx, hy, M.map_update_add, star_add]
      map_update_smul' := fun v i c x => by
        have h : (fun k => conjPhasePt (Function.update v i (c • x) k)) =
            Function.update (fun k => conjPhasePt (v k)) i (star c • conjPhasePt x) := by
          funext k; by_cases hk : k = i <;> simp [hk, h4b2_conjPhasePt_smul]
        have hx : (fun k => conjPhasePt (Function.update v i x k)) =
            Function.update (fun k => conjPhasePt (v k)) i (conjPhasePt x) := by
          funext k; by_cases hk : k = i <;> simp [hk]
        rw [h, hx, M.map_update_smul, smul_eq_mul, star_mul', star_star, smul_eq_mul] }
    ‖M‖
    (fun v => by
      simp only [MultilinearMap.coe_mk, norm_star]
      simpa only [h4b2_conjPhasePt_norm] using M.le_opNorm (fun i => conjPhasePt (v i)))

private lemma h4b2_analyticAt_conjPhase {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f (conjPhasePt q)) :
    AnalyticAt ℂ (fun w => star (f (conjPhasePt w))) q := by
  rcases hf with ⟨p, r, hp⟩
  let pbar : FormalMultilinearSeries ℂ F1PhasePt ℂ := fun n => h4b2_conjPhaseCMM (p n)
  refine ⟨pbar, r, ?_⟩
  refine ⟨hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le fun n =>
      MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _),
    hp.r_pos, fun {y} hy => ?_⟩
  have hy' : conjPhasePt y ∈ Metric.eball (0 : F1PhasePt) r := by
    have he : ‖conjPhasePt y‖ₑ = ‖y‖ₑ := by
      rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
      exact congrArg ENNReal.ofNNReal (Subtype.ext (h4b2_conjPhasePt_norm y))
    simpa [Metric.mem_eball, edist_zero_right, he] using hy
  have hsum := hp.hasSum hy'
  have hstar := hsum.map (starAddEquiv : ℂ ≃+ ℂ) Complex.continuous_conj
  have hadd : conjPhasePt (q + y) = conjPhasePt q + conjPhasePt y := h4b2_conjPhasePt_add q y
  rw [hadd]
  exact hstar

private lemma h4b2_f1DY_conj {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f (conjPhasePt q)) (i : Fin 3) :
    f1DY i (fun w => star (f (conjPhasePt w))) q = star (f1DY i f (conjPhasePt q)) := by
  have hd : HasFDerivAt (fun w => star (f (conjPhasePt w)))
      (LinearMap.mkContinuous
        { toFun := fun v => star (fderiv ℂ f (conjPhasePt q) (conjPhasePt v))
          map_add' := fun v1 v2 => by rw [h4b2_conjPhasePt_add, map_add, star_add]
          map_smul' := fun c v => by
            rw [h4b2_conjPhasePt_smul, map_smul, smul_eq_mul, star_mul', star_star]; rfl }
        ‖fderiv ℂ f (conjPhasePt q)‖
        (fun v => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_star]
          simpa [h4b2_conjPhasePt_norm] using (fderiv ℂ f (conjPhasePt q)).le_opNorm (conjPhasePt v))) q := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h0 := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt)
    rw [Asymptotics.isLittleO_iff] at h0 ⊢
    intro c hc
    have h0t : Tendsto conjPhasePt (𝓝 (0 : F1PhasePt)) (𝓝 (0 : F1PhasePt)) := by
      have hzero : conjPhasePt (0 : F1PhasePt) = 0 := by ext k <;> simp [conjPhasePt, conjVec]
      simpa [hzero] using h4b2_conjPhasePt_continuous.continuousAt (x := (0 : F1PhasePt)).tendsto
    filter_upwards [h0t.eventually (h0 hc)] with v hv
    have heq : star (f (conjPhasePt (q + v))) - star (f (conjPhasePt q)) -
        star (fderiv ℂ f (conjPhasePt q) (conjPhasePt v)) =
        star (f (conjPhasePt q + conjPhasePt v) - f (conjPhasePt q) -
          fderiv ℂ f (conjPhasePt q) (conjPhasePt v)) := by
      rw [h4b2_conjPhasePt_add, star_sub, star_sub]
    simpa only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, heq,
      norm_star, h4b2_conjPhasePt_norm] using hv
  have hpi : conjPhasePt (Pi.single i (1 : ℂ), (0 : F1Coord)) = (Pi.single i 1, 0) := by
    ext k <;> simp [conjPhasePt, conjVec, Pi.single_apply]
  rw [f1DY, f1DY, hd.fderiv]
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, hpi]

private lemma h4b2_f1DP_conj {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f (conjPhasePt q)) (i : Fin 3) :
    f1DP i (fun w => star (f (conjPhasePt w))) q = star (f1DP i f (conjPhasePt q)) := by
  have hd : HasFDerivAt (fun w => star (f (conjPhasePt w)))
      (LinearMap.mkContinuous
        { toFun := fun v => star (fderiv ℂ f (conjPhasePt q) (conjPhasePt v))
          map_add' := fun v1 v2 => by rw [h4b2_conjPhasePt_add, map_add, star_add]
          map_smul' := fun c v => by
            rw [h4b2_conjPhasePt_smul, map_smul, smul_eq_mul, star_mul', star_star]; rfl }
        ‖fderiv ℂ f (conjPhasePt q)‖
        (fun v => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_star]
          simpa [h4b2_conjPhasePt_norm] using (fderiv ℂ f (conjPhasePt q)).le_opNorm (conjPhasePt v))) q := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h0 := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt)
    rw [Asymptotics.isLittleO_iff] at h0 ⊢
    intro c hc
    have h0t : Tendsto conjPhasePt (𝓝 (0 : F1PhasePt)) (𝓝 (0 : F1PhasePt)) := by
      have hzero : conjPhasePt (0 : F1PhasePt) = 0 := by ext k <;> simp [conjPhasePt, conjVec]
      simpa [hzero] using h4b2_conjPhasePt_continuous.continuousAt (x := (0 : F1PhasePt)).tendsto
    filter_upwards [h0t.eventually (h0 hc)] with v hv
    have heq : star (f (conjPhasePt (q + v))) - star (f (conjPhasePt q)) -
        star (fderiv ℂ f (conjPhasePt q) (conjPhasePt v)) =
        star (f (conjPhasePt q + conjPhasePt v) - f (conjPhasePt q) -
          fderiv ℂ f (conjPhasePt q) (conjPhasePt v)) := by
      rw [h4b2_conjPhasePt_add, star_sub, star_sub]
    simpa only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, heq,
      norm_star, h4b2_conjPhasePt_norm] using hv
  have hpi : conjPhasePt ((0 : F1Coord), Pi.single i (1 : ℂ)) = (0, Pi.single i 1) := by
    ext k <;> simp [conjPhasePt, conjVec, Pi.single_apply]
  rw [f1DP, f1DP, hd.fderiv]
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, hpi]

private lemma h4b2_f1IterY_conj {U : Set F1PhasePt} (hUo : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (α : Fin 3 → ℕ) :
    ∀ q ∈ f1ConjPhaseSet U,
      f1IterY α (fun w => star (f (conjPhasePt w))) q = star (f1IterY α f (conjPhasePt q)) := by
  have hana_iter : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U →
      AnalyticOnNhd ℂ ((f1DY i)^[n] g) U := by
    intro i n g hg; induction n with
    | zero => exact hg
    | succ m ihm => rw [Function.iterate_succ']; exact h4b2_f1DY_ana i ihm
  have hstep : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U →
      ∀ q ∈ f1ConjPhaseSet U,
        (f1DY i)^[n] (fun w => star (g (conjPhasePt w))) q = star ((f1DY i)^[n] g (conjPhasePt q)) := by
    intro i n
    induction n with
    | zero => intro g _ q _; rfl
    | succ n ih =>
        intro g hg q hq
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hOpenC : IsOpen (f1ConjPhaseSet U) := hUo.preimage h4b2_conjPhasePt_continuous
        rw [h4b2_f1DY_congr hOpenC i (fun w hw => ih g hg w hw) hq]
        exact h4b2_f1DY_conj (hana_iter i n g hg (conjPhasePt q) hq).differentiableAt i
  have hOpenC : IsOpen (f1ConjPhaseSet U) := hUo.preimage h4b2_conjPhasePt_continuous
  intro q hq
  have h0 : Set.EqOn ((f1DY 0)^[α 0] (fun w => star (f (conjPhasePt w))))
      (fun w => star ((f1DY 0)^[α 0] f (conjPhasePt w))) (f1ConjPhaseSet U) := hstep 0 (α 0) f hf
  have h1 : Set.EqOn ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] (fun w => star (f (conjPhasePt w)))))
      (fun w => star ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] f) (conjPhasePt w))) (f1ConjPhaseSet U) :=
    fun w hw => (h4b2_f1IterY_congr hOpenC ![0, α 1, 0] h0 hw).trans
      (hstep 1 (α 1) _ (hana_iter 0 (α 0) f hf) w hw)
  exact (h4b2_f1IterY_congr hOpenC ![0, 0, α 2] h1 hq).trans
    (hstep 2 (α 2) _ (hana_iter 1 (α 1) _ (hana_iter 0 (α 0) f hf)) q hq)

private lemma h4b2_f1IterP_conj {U : Set F1PhasePt} (hUo : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (α : Fin 3 → ℕ) :
    ∀ q ∈ f1ConjPhaseSet U,
      f1IterP α (fun w => star (f (conjPhasePt w))) q = star (f1IterP α f (conjPhasePt q)) := by
  have hana_iter : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U →
      AnalyticOnNhd ℂ ((f1DP i)^[n] g) U := by
    intro i n g hg; induction n with
    | zero => exact hg
    | succ m ihm => rw [Function.iterate_succ']; exact h4b2_f1DP_ana i ihm
  have hstep : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U →
      ∀ q ∈ f1ConjPhaseSet U,
        (f1DP i)^[n] (fun w => star (g (conjPhasePt w))) q = star ((f1DP i)^[n] g (conjPhasePt q)) := by
    intro i n; induction n with
    | zero => intro g _ q _; rfl
    | succ n ih =>
        intro g hg q hq
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hOpenC : IsOpen (f1ConjPhaseSet U) := hUo.preimage h4b2_conjPhasePt_continuous
        rw [h4b2_f1DP_congr hOpenC i (fun w hw => ih g hg w hw) hq]
        exact h4b2_f1DP_conj (hana_iter i n g hg (conjPhasePt q) hq).differentiableAt i
  have hOpenC : IsOpen (f1ConjPhaseSet U) := hUo.preimage h4b2_conjPhasePt_continuous
  intro q hq
  have h0 : Set.EqOn ((f1DP 0)^[α 0] (fun w => star (f (conjPhasePt w))))
      (fun w => star ((f1DP 0)^[α 0] f (conjPhasePt w))) (f1ConjPhaseSet U) := hstep 0 (α 0) f hf
  have h1 : Set.EqOn ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] (fun w => star (f (conjPhasePt w)))))
      (fun w => star ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] f) (conjPhasePt w))) (f1ConjPhaseSet U) :=
    fun w hw => (h4b2_f1IterP_congr hOpenC ![0, α 1, 0] h0 hw).trans
      (hstep 1 (α 1) _ (hana_iter 0 (α 0) f hf) w hw)
  exact (h4b2_f1IterP_congr hOpenC ![0, 0, α 2] h1 hq).trans
    (hstep 2 (α 2) _ (hana_iter 1 (α 1) _ (hana_iter 0 (α 0) f hf)) q hq)

private lemma h4b2_f1ZConj_isAnalytic {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m (f1ConjPhaseSet U) (f1ZConj P) := by
  have hOpenC : IsOpen (f1ConjPhaseSet U) := hP.2.1.preimage h4b2_conjPhasePt_continuous
  have hConC : f1IsConic (f1ConjPhaseSet U) := fun q hq c hc => by
    have h1 := hP.2.2.1 (conjPhasePt q) hq (star c) (star_ne_zero.mpr hc)
    have h2 : conjPhasePt (q.1, c • q.2) = ((conjPhasePt q).1, star c • (conjPhasePt q).2) := by
      ext i <;> simp [conjPhasePt, conjVec]
    change conjPhasePt (q.1, c • q.2) ∈ U; rw [h2]; exact h1
  refine ⟨fun d hd q hq => by
      change star (P d (conjPhasePt q).1 (conjPhasePt q).2) = 0
      rw [hP.1 d hd (conjPhasePt q) hq, star_zero],
    hOpenC, hConC,
    fun r => ⟨fun q hq => h4b2_analyticAt_conjPhase ((hP.2.2.2.1 r).1 (conjPhasePt q) hq),
      fun q hq c hc => by
        have hhom := (hP.2.2.2.1 r).2 (conjPhasePt q) hq (star c) (star_ne_zero.mpr hc)
        have h2 : conjVec (c • q.2) = star c • conjVec q.2 := by ext i; simp [conjVec]
        simp only [f1Piece, f1ToDrop, f1ZConj, h2]
        rw [show P (m - ↑r) (conjVec q.1) (star c • conjVec q.2) =
            (star c) ^ (m - (r : ℤ)) * P (m - ↑r) (conjVec q.1) (conjVec q.2) from hhom]
        rw [star_mul', star_zpow₀, star_star]⟩,
    fun K hK hKU => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hP.2.2.2.2 (conjPhasePt '' K)
        (hK.image h4b2_conjPhasePt_continuous)
        (Set.image_subset_iff.mpr fun q hq => hKU hq)
      exact ⟨M, A, hM, hA, fun r q hq => by
        change ‖star (P (m - ↑r) (conjPhasePt q).1 (conjPhasePt q).2)‖ ≤ _
        rw [norm_star]; exact hbd r (conjPhasePt q) ⟨q, hq, rfl⟩⟩⟩

private lemma h4b2_f1ZConj_prod {m n : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (f1ZProd m n P Q))
      (f1ZProd m n (f1ZConj P) (f1ZConj Q)) := by
  intro d q hq
  simp only [f1ZConj, f1ZProd, f1OfDrop]
  split_ifs with hle
  · simp only [f1DropProd, f1MultiSum, Complex.star_def, map_sum, map_mul, map_inv₀]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    simp only [← Complex.star_def]
    have hP_c := h4b2_f1IterP_conj hP.2.1 (hP.2.2.2.1 r).1 ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] q hq
    have hQ_c := h4b2_f1IterY_conj hQ.2.1 (hQ.2.2.2.1 s).1 ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] q hq
    have hfac : star ((f1MultiFact ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] : ℂ)) =
        (f1MultiFact ![a0, a1, (m + n - d).toNat - r - s - a0 - a1] : ℂ) := by simp
    dsimp only [conjPhasePt] at hP_c hQ_c
    rw [hfac, ← hP_c, ← hQ_c]; rfl
  · simp

private lemma h4b2_f1ZConj_adjoint {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (f1ZAdjoint m P)) (f1ZAdjoint m (f1ZConj P)) := by
  intro d q hq
  simp only [f1ZConj, f1ZAdjoint, f1OfDrop]
  split_ifs with hle
  · simp only [f1DropAdjoint, f1MultiSum, Complex.star_def, map_sum, map_mul, map_inv₀]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a0 _ =>
      Finset.sum_congr rfl fun a1 _ => ?_
    simp only [← Complex.star_def]
    set α : Fin 3 → ℕ := ![a0, a1, (m - d).toNat - r - a0 - a1]
    have hNegAna : AnalyticOnNhd ℂ (f1NegMom (f1Piece (f1ToDrop m P) r)) U := by
      intro z hz
      have hneg_mem : (z.1, -z.2) ∈ U := by
        simpa [neg_one_smul] using hP.2.2.1 z hz (-1) (by norm_num)
      have hmap : AnalyticAt ℂ (fun w : F1PhasePt => (w.1, -w.2)) z :=
        analyticAt_fst.prod analyticAt_snd.neg
      exact AnalyticAt.comp (g := f1Piece (f1ToDrop m P) r)
        (f := fun w : F1PhasePt => (w.1, -w.2))
        ((hP.2.2.2.1 r).1 (z.1, -z.2) hneg_mem) hmap
    have hY_ana : AnalyticOnNhd ℂ (f1IterY α (f1NegMom (f1Piece (f1ToDrop m P) r))) U := by
      have h1 : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U →
          AnalyticOnNhd ℂ ((f1DY i)^[n] g) U := fun i n g hg => by
        induction n with
        | zero => exact hg
        | succ k ih => rw [Function.iterate_succ']; exact h4b2_f1DY_ana i ih
      exact h1 2 (α 2) _ (h1 1 (α 1) _ (h1 0 (α 0) _ hNegAna))
    have hOpenC : IsOpen (f1ConjPhaseSet U) := hP.2.1.preimage h4b2_conjPhasePt_continuous
    have hY_c : Set.EqOn (f1IterY α (f1NegMom (f1Piece (f1ToDrop m (f1ZConj P)) r)))
        (fun w => star (f1IterY α (f1NegMom (f1Piece (f1ToDrop m P) r)) (conjPhasePt w)))
        (f1ConjPhaseSet U) := by
      intro w hw
      have heq : f1NegMom (f1Piece (f1ToDrop m (f1ZConj P)) r) =
          fun z => star (f1NegMom (f1Piece (f1ToDrop m P) r) (conjPhasePt z)) := by
        funext z
        have hneg : conjVec (-z.2) = -conjVec z.2 := by ext i; simp [conjVec]
        simp only [f1NegMom, f1Piece, f1ToDrop, f1ZConj, conjPhasePt, hneg]
      rw [heq]
      exact h4b2_f1IterY_conj hP.2.1 hNegAna α w hw
    have hP_c := (h4b2_f1IterP_congr hOpenC α hY_c hq).trans
      (h4b2_f1IterP_conj hP.2.1 hY_ana α q hq)
    have hfac : star ((f1MultiFact α : ℂ)) = (f1MultiFact α : ℂ) := by simp
    dsimp only [conjPhasePt] at hP_c
    rw [hfac, hP_c]
  · simp

private lemma h4b2_f1ZConj_invol (P : F1ZSym) : f1ZConj (f1ZConj P) = P := by
  funext d y p; simp [f1ZConj, h4b2_conjVec_invol]

private lemma h4b2_f1ConjPhaseSet_invol (S : Set F1PhasePt) :
    f1ConjPhaseSet (f1ConjPhaseSet S) = S := by
  ext q; change conjPhasePt (conjPhasePt q) ∈ S ↔ q ∈ S; rw [h4b2_conjPhasePt_invol]

private lemma h4b2_sheafLocal_conj {D_src D_tgt : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hφ : f1IsSheafLocalOpMap D_src D_tgt φ Φ) :
    f1IsSheafLocalOpMap (f1ConjPhaseSet D_src) (f1ConjPhaseSet D_tgt)
      (fun P => f1ZConj (φ (f1ZConj P))) (fun q => conjPhasePt (Φ (conjPhasePt q))) := by
  intro V1 V2 hV1o hV1c hV1s hV2o hV2c hV2s hMaps
  set V1c := f1ConjPhaseSet V1
  set V2c := f1ConjPhaseSet V2
  have hV1co : IsOpen V1c := hV1o.preimage h4b2_conjPhasePt_continuous
  have hV2co : IsOpen V2c := hV2o.preimage h4b2_conjPhasePt_continuous
  have hConC : ∀ {V : Set F1PhasePt}, f1IsConic V → f1IsConic (f1ConjPhaseSet V) :=
    fun {V} hV q hq c hc => by
      have h1 := hV (conjPhasePt q) hq (star c) (star_ne_zero.mpr hc)
      have h2 : conjPhasePt (q.1, c • q.2) = ((conjPhasePt q).1, star c • (conjPhasePt q).2) := by
        ext i <;> simp [conjPhasePt, conjVec]
      change conjPhasePt (q.1, c • q.2) ∈ V; rw [h2]; exact h1
  have hV1cs : V1c ⊆ D_src := fun q hq => by
    have := hV1s hq; change conjPhasePt (conjPhasePt q) ∈ D_src at this
    rwa [h4b2_conjPhasePt_invol] at this
  have hV2cs : V2c ⊆ D_tgt := fun q hq => by
    have := hV2s hq; change conjPhasePt (conjPhasePt q) ∈ D_tgt at this
    rwa [h4b2_conjPhasePt_invol] at this
  have hMc : Set.MapsTo Φ V2c V1c := fun q hq => by
    have h1 := hMaps hq
    change conjPhasePt (Φ (conjPhasePt (conjPhasePt q))) ∈ V1 at h1
    rwa [h4b2_conjPhasePt_invol] at h1
  have hLoc := hφ V1c V2c hV1co (hConC hV1c) hV1cs hV2co (hConC hV2c) hV2cs hMc
  have hmem2 : ∀ {q : F1PhasePt}, q ∈ V2 → conjPhasePt q ∈ V2c := fun {q} hq => by
    change conjPhasePt (conjPhasePt q) ∈ V2; rwa [h4b2_conjPhasePt_invol]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q hPQ d q hq
    have hPQc : f1ZEqOn V1c (f1ZConj P) (f1ZConj Q) := fun deg z hz =>
      congrArg star (hPQ deg (conjPhasePt z) hz)
    exact congrArg star (hLoc.1 _ _ hPQc d (conjPhasePt q) (hmem2 hq))
  · intro d q hq
    have h1 : f1ZConj f1ZOne = f1ZOne := by
      funext deg y p; simp only [f1ZConj, f1ZOne, f1OfDrop, f1DropOne]; split_ifs <;> simp
    dsimp only; rw [h1]
    have h2 := hLoc.2.1 d (conjPhasePt q) (hmem2 hq)
    have h3 : star (f1ZOne d (conjPhasePt q).1 (conjPhasePt q).2) = f1ZOne d q.1 q.2 := by
      simp only [f1ZOne, f1OfDrop, f1DropOne]; split_ifs <;> simp
    exact (congrArg star h2).trans h3
  · intro P Q d q hq
    have hadd : f1ZConj (f1ZAdd P Q) = f1ZAdd (f1ZConj P) (f1ZConj Q) := by
      funext deg y p; simp [f1ZConj, f1ZAdd]
    dsimp only; rw [hadd]
    simpa [f1ZConj, f1ZAdd, conjPhasePt] using congrArg star (hLoc.2.2.1 (f1ZConj P) (f1ZConj Q) d (conjPhasePt q) (hmem2 hq))
  · intro c P d q hq
    have hsm : f1ZConj (f1ZSmul c P) = f1ZSmul (star c) (f1ZConj P) := by
      funext deg y p; simp [f1ZConj, f1ZSmul]
    dsimp only; rw [hsm]
    simpa [f1ZConj, f1ZSmul, conjPhasePt] using congrArg star (hLoc.2.2.2.1 (star c) (f1ZConj P) d (conjPhasePt q) (hmem2 hq))
  · intro m P hP
    have hPc := h4b2_f1ZConj_isAnalytic hP
    have hφPc := hLoc.2.2.2.2.1 m (f1ZConj P) hPc
    have hV2eq : f1ConjPhaseSet V2c = V2 := h4b2_f1ConjPhaseSet_invol V2
    refine ⟨hV2eq ▸ h4b2_f1ZConj_isAnalytic hφPc.1, fun q hq => ?_⟩
    have hprin := hφPc.2 (conjPhasePt q) (hmem2 hq)
    change star (φ (f1ZConj P) m (conjPhasePt q).1 (conjPhasePt q).2) =
      P m (conjPhasePt (Φ (conjPhasePt q))).1 (conjPhasePt (Φ (conjPhasePt q))).2
    have h1 := congrArg star hprin
    simpa [f1Principal, f1ZConj, conjPhasePt, h4b2_conjVec_invol] using h1
  · intro m n P Q hP hQ d q hq
    have hPc := h4b2_f1ZConj_isAnalytic hP
    have hQc := h4b2_f1ZConj_isAnalytic hQ
    have hφP := (hLoc.2.2.2.2.1 m _ hPc).1
    have hφQ := (hLoc.2.2.2.2.1 n _ hQc).1
    have h1 := hLoc.1 _ _ (h4b2_f1ZConj_prod hP hQ) d (conjPhasePt q) (hmem2 hq)
    have h2 := hLoc.2.2.2.2.2.1 m n _ _ hPc hQc d (conjPhasePt q) (hmem2 hq)
    have h3 := h4b2_f1ZConj_prod hφP hφQ d q (by simpa [V2c, h4b2_f1ConjPhaseSet_invol] using hq)
    exact (congrArg star (h1.trans h2)).trans h3
  · intro m P hP d q hq
    have hPc := h4b2_f1ZConj_isAnalytic hP
    have hφP := (hLoc.2.2.2.2.1 m _ hPc).1
    have h1 := hLoc.1 _ _ (h4b2_f1ZConj_adjoint hP) d (conjPhasePt q) (hmem2 hq)
    have h2 := hLoc.2.2.2.2.2.2 m _ hPc d (conjPhasePt q) (hmem2 hq)
    have h3 := h4b2_f1ZConj_adjoint hφP d q (by simpa [V2c, h4b2_f1ConjPhaseSet_invol] using hq)
    exact (congrArg star (h1.trans h2)).trans h3


/-- Proof of Appendix H.4 Block B2a (`T_h_4b2a_linear_and_sheaf_mod_v1`). -/
theorem S_h_4b2a_linear_and_sheaf_mod_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hG1 : T_g_1_local_model_v1)
    (hG3 : T_g_3_moving_modules_and_framing_v1) :
    T_h_4b2a_linear_and_sheaf_mod_v1 := by
  refine ⟨⟨h4b2_part1a, h4b2_part1b, h4b2_part1c hG1⟩,
    h4b2_part2b_uniqueness hG1 hG3 (h4b2_part1c hG1),
    fun U W hUo hUc hWo hWc hLift => h4b2_h4GermStdModAct_laws hF1 hG1 hUo hUc hWo hWc hLift,
    ⟨fun U_src U_tgt W_src W_tgt Φ ψ u h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 =>
        h4b2_master_sheaf_intertwiner hF1 hG1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19,
     fun W T hWo hWc hSemi hPrin => h4b2_modEnd_eq_id_of_principal1 hG1 hG3 hWo hWc hSemi hPrin⟩,
    ⟨fun _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 => h4b2_sheafLocal_comp h1 h2 h3 h4 h5 h6 h7,
     fun _ _ h1 h2 h3 h4 h5 => h4b2_sheafLocal_id_of_fix_Y hF8 h1 h2 h3 h4 h5,
     fun _ _ _ _ h => h4b2_sheafLocal_conj h,
     fun _ _ _ h => h4b2_f1ZConj_isAnalytic h,
     fun _ _ _ _ _ h1 h2 => h4b2_f1ZConj_prod h1 h2,
     fun _ _ _ h => h4b2_f1ZConj_adjoint h,
     fun _ _ _ _ h1 h2 h3 h4 => h4b2_f1ZIsAnalytic_mono_set h1 h2 h3 h4,
     fun _ _ _ _ h1 h2 => h4b2_f1ZIsAnalytic_congr h1 h2,
     fun _ h1 h2 => ⟨h4b2_f1ZIsAnalytic_one h1 h2, fun i => h4b2_f1ZIsAnalytic_coordY h1 h2 i,
       fun i => h4b2_f1ZIsAnalytic_coordP h1 h2 i⟩,
     fun _ _ _ _ _ h1 h2 => h4b2_f1ZIsAnalytic_prod hF1 h1 h2,
     fun _ _ _ h => h4b2_f1ZIsAnalytic_adjoint hF1 h,
     fun _ m n _ _ _ _ h1 h2 h3 => h4b2_f1ZProd_congr h1 m n h2 h3,
     fun _ m _ h => ⟨h4b2_f1ZProd_one_left m h, h4b2_f1ZProd_one_right m h⟩,
     h4b2_f1ZAdjoint_one,
     fun _ _ h1 h2 h3 => h4b2_opModIsAnalytic_zeroDrop h1 h2 h3,
     fun _ h1 h2 => h4b2_opModIsAnalytic_gen0 h1 h2⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
