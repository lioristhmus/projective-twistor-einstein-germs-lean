module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2c3_flat_straight_group_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Appendix H.4 Block B2c3 (`S_h_4b2c3_flat_straight_group_v1_v1`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical


private abbrev f1Proj (k : Fin 3) : F1Coord →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k

/-! ### Section 0: Convenience Accessors for `T_h_4b2a` -/

private lemma h4b2c_sheafLocal_comp (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {D1 D2 D3 : Set F1PhasePt} {φ1 φ2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (hD2o : IsOpen D2) (hD2c : f1IsConic D2)
    (hΦ1_cont : ContinuousOn Φ1 D2)
    (hΦ1_hom : ∀ q ∈ D2, ∀ c : ℂ, c ≠ 0 → Φ1 (q.1, c • q.2) = ((Φ1 q).1, c • (Φ1 q).2))
    (hΦ2_maps : Set.MapsTo Φ2 D3 D2)
    (hφ1 : f1IsSheafLocalOpMap D1 D2 φ1 Φ1)
    (hφ2 : f1IsSheafLocalOpMap D2 D3 φ2 Φ2) :
    f1IsSheafLocalOpMap D1 D3 (fun P => φ2 (φ1 P)) (fun q => Φ1 (Φ2 q)) :=
  hA.2.2.2.2.1 D1 D2 D3 φ1 φ2 Φ1 Φ2 hD2o hD2c hΦ1_cont hΦ1_hom hΦ2_maps hφ1 hφ2

private lemma h4b2c_sheafLocal_id_of_fix_Y (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} {ψ : F1ZSym → F1ZSym}
    (hUo : IsOpen U) (hUc : f1IsConic U) (hUsub : U ⊆ f1ConicSector)
    (hψ : f1IsSheafLocalOpMap U U ψ id)
    (hFixY : ∀ i : Fin 3, f1ZEqOn U (ψ (f1ZCoordY i)) (f1ZCoordY i))
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (ψ P) P :=
  hA.2.2.2.2.2.1 U ψ hUo hUc hUsub hψ hFixY m P hP

private lemma h4b2c_f1ZIsAnalytic_mono_set (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  hA.2.2.2.2.2.2.2.2.2.2.1 m U V P hVo hVc hVU hP

private lemma h4b2c_f1ZIsAnalytic_congr (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hEq : f1ZEqOn U P Q) :
    f1ZIsAnalytic m U Q :=
  hA.2.2.2.2.2.2.2.2.2.2.2.1 m U P Q hP hEq

private lemma h4b2c_f1ZIsAnalytic_one (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) : f1ZIsAnalytic 0 U f1ZOne :=
  (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 U hUo hUc).1

private lemma h4b2c_f1ZIsAnalytic_coordY (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) (i : Fin 3) :
    f1ZIsAnalytic 0 U (f1ZCoordY i) :=
  (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 U hUo hUc).2.1 i

private lemma h4b2c_f1ZIsAnalytic_prod (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {m n : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m n U P Q hP hQ


private lemma h4b2c_f1ZProd_congr (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} (hUo : IsOpen U) (m n : ℤ) {P1 P2 Q1 Q2 : F1ZSym}
    (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m n P1 P2 Q1 Q2 hUo hP hQ

private lemma h4b2c_f1ZProd_one_left (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} (m : ℤ) {P : F1ZSym} (hP : f1InFiltration m U P) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P :=
  (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m P hP).1

private lemma h4b2c_f1ZProd_one_right (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U : Set F1PhasePt} (m : ℤ) {P : F1ZSym} (hP : f1InFiltration m U P) :
    f1ZEqOn U (f1ZProd m 0 P f1ZOne) P :=
  (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m P hP).2

/-! ### Section 1: Minimal Symbol Helpers, Transport, and Gluing -/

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


private lemma h4b2_iter_congr {X : Type*} {U : Set X} {D : (X → ℂ) → (X → ℂ)}
    (hD : ∀ u v, Set.EqOn u v U → Set.EqOn (D u) (D v) U) :
    ∀ (n : ℕ) (u v : X → ℂ), Set.EqOn u v U → Set.EqOn (D^[n] u) (D^[n] v) U
  | 0, _, _, huv => huv
  | n + 1, u, v, huv => h4b2_iter_congr hD n (D u) (D v) (hD u v huv)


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



private def coordDY (i : Fin 3) (g : F1Coord → ℂ) : F1Coord → ℂ :=
  fun y => fderiv ℂ g y (Pi.single i 1)

private def coordIterY (α : Fin 3 → ℕ) (g : F1Coord → ℂ) : F1Coord → ℂ :=
  (coordDY 2)^[α 2] ((coordDY 1)^[α 1] ((coordDY 0)^[α 0] g))

private lemma h4b2_coordDY_analyticOnNhd {U_Y : Set F1Coord} {g : F1Coord → ℂ}
    (hg : AnalyticOnNhd ℂ g U_Y) (i : Fin 3) :
    AnalyticOnNhd ℂ (coordDY i g) U_Y := fun y hy => by
  obtain ⟨p, r, hp⟩ := hg y hy
  exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).comp_hasFPowerSeriesOnBall hp.fderiv).analyticAt

private lemma h4b2_coordDY_iter_analyticOnNhd {U_Y : Set F1Coord} {g : F1Coord → ℂ}
    (hg : AnalyticOnNhd ℂ g U_Y) (i : Fin 3) (n : ℕ) :
    AnalyticOnNhd ℂ ((coordDY i)^[n] g) U_Y := by
  induction n with
  | zero => exact hg
  | succ n ih =>
      rw [Function.iterate_succ']
      exact h4b2_coordDY_analyticOnNhd ih i

private lemma h4b2_coordIterY_analyticOnNhd {U_Y : Set F1Coord} {g : F1Coord → ℂ}
    (hg : AnalyticOnNhd ℂ g U_Y) (α : Fin 3 → ℕ) :
    AnalyticOnNhd ℂ (coordIterY α g) U_Y :=
  h4b2_coordDY_iter_analyticOnNhd
    (h4b2_coordDY_iter_analyticOnNhd (h4b2_coordDY_iter_analyticOnNhd hg 0 (α 0)) 1 (α 1)) 2 (α 2)

private lemma h4b2_f1DY_of_coord {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {f : F1PhasePt → ℂ} {g : F1Coord → ℂ}
    (hUo : IsOpen U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (hg : AnalyticOnNhd ℂ g U_Y) (hEq : Set.EqOn f (fun q => g q.1) U) (i : Fin 3) :
    Set.EqOn (f1DY i f) (fun q => coordDY i g q.1) U := by
  intro q hq
  rw [h4b2_f1DY_congr hUo i hEq hq]
  have hd : HasFDerivAt (fun w : F1PhasePt => g w.1)
      ((fderiv ℂ g q.1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
    (hg q.1 (hSub q hq)).differentiableAt.hasFDerivAt.comp q
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord).hasFDerivAt
  simp [f1DY, coordDY, hd.fderiv]

private lemma h4b2_f1DP_of_coord {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {f : F1PhasePt → ℂ} {g : F1Coord → ℂ}
    (hUo : IsOpen U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (hg : AnalyticOnNhd ℂ g U_Y) (hEq : Set.EqOn f (fun q => g q.1) U) (i : Fin 3) :
    Set.EqOn (f1DP i f) (fun _ => 0) U := by
  intro q hq
  rw [h4b2_f1DP_congr hUo i hEq hq]
  have hd : HasFDerivAt (fun w : F1PhasePt => g w.1)
      ((fderiv ℂ g q.1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
    (hg q.1 (hSub q hq)).differentiableAt.hasFDerivAt.comp q
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord).hasFDerivAt
  simp [f1DP, hd.fderiv]

private lemma h4b2_f1IterY_of_coord {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {f : F1PhasePt → ℂ} {g : F1Coord → ℂ}
    (hUo : IsOpen U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (hg : AnalyticOnNhd ℂ g U_Y) (hEq : Set.EqOn f (fun q => g q.1) U) (α : Fin 3 → ℕ) :
    Set.EqOn (f1IterY α f) (fun q => coordIterY α g q.1) U := by
  have hstep : ∀ (i : Fin 3) (n : ℕ) (f0 : F1PhasePt → ℂ) (g0 : F1Coord → ℂ),
      AnalyticOnNhd ℂ g0 U_Y → Set.EqOn f0 (fun q => g0 q.1) U →
      Set.EqOn ((f1DY i)^[n] f0) (fun q => (coordDY i)^[n] g0 q.1) U := by
    intro i n
    induction n with
    | zero => intro f0 g0 _ h; exact h
    | succ n ih =>
        intro f0 g0 hg0 hf0
        rw [Function.iterate_succ', Function.iterate_succ']
        exact h4b2_f1DY_of_coord hUo hSub (h4b2_coordDY_iter_analyticOnNhd hg0 i n)
          (ih f0 g0 hg0 hf0) i
  exact hstep 2 (α 2) _ _ (h4b2_coordDY_iter_analyticOnNhd (h4b2_coordDY_iter_analyticOnNhd hg 0 (α 0)) 1 (α 1))
    (hstep 1 (α 1) _ _ (h4b2_coordDY_iter_analyticOnNhd hg 0 (α 0)) (hstep 0 (α 0) f g hg hEq))

private lemma h4b2_f1IterP_of_coord_zero {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {f : F1PhasePt → ℂ} {g : F1Coord → ℂ}
    (hUo : IsOpen U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (hg : AnalyticOnNhd ℂ g U_Y) (hEq : Set.EqOn f (fun q => g q.1) U)
    {α : Fin 3 → ℕ} (hα : α ≠ 0) :
    Set.EqOn (f1IterP α f) (fun _ => 0) U := by
  have hzero_iter : ∀ (i : Fin 3) (n : ℕ) (h : F1PhasePt → ℂ),
      Set.EqOn h (fun _ => 0) U → Set.EqOn ((f1DP i)^[n] h) (fun _ => 0) U := by
    intro i n
    induction n with
    | zero => intro h hh; exact hh
    | succ n ih =>
        intro h hh q hq
        rw [Function.iterate_succ_apply', h4b2_f1DP_congr hUo i (ih h hh) hq]
        simp [f1DP]
  have hne : α 0 ≠ 0 ∨ α 1 ≠ 0 ∨ α 2 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hα; ext i; fin_cases i <;> [exact hall.1; exact hall.2.1; exact hall.2.2]
  rcases hne with h0 | h1 | h2
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hkill : Set.EqOn ((f1DP 0)^[α 0] f) (fun _ => 0) U := by
      rw [hk, Function.iterate_succ]
      exact hzero_iter 0 k _ (h4b2_f1DP_of_coord hUo hSub hg hEq 0)
    exact hzero_iter 2 (α 2) _ (hzero_iter 1 (α 1) _ hkill)
  · by_cases h0 : α 0 = 0
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
      have hkill : Set.EqOn ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] f)) (fun _ => 0) U := by
        rw [h0, Function.iterate_zero, id_eq, hk, Function.iterate_succ]
        exact hzero_iter 1 k _ (h4b2_f1DP_of_coord hUo hSub hg hEq 1)
      exact hzero_iter 2 (α 2) _ hkill
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hkill : Set.EqOn ((f1DP 0)^[α 0] f) (fun _ => 0) U := by
        rw [hk, Function.iterate_succ]
        exact hzero_iter 0 k _ (h4b2_f1DP_of_coord hUo hSub hg hEq 0)
      exact hzero_iter 2 (α 2) _ (hzero_iter 1 (α 1) _ hkill)
  · by_cases h0 : α 0 = 0
    · by_cases h1 : α 1 = 0
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h2
        rw [f1IterP, h0, h1, Function.iterate_zero, Function.iterate_zero, id_eq, id_eq,
          hk, Function.iterate_succ]
        exact hzero_iter 2 k _ (h4b2_f1DP_of_coord hUo hSub hg hEq 2)
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
        have hkill : Set.EqOn ((f1DP 1)^[α 1] ((f1DP 0)^[α 0] f)) (fun _ => 0) U := by
          rw [h0, Function.iterate_zero, id_eq, hk, Function.iterate_succ]
          exact hzero_iter 1 k _ (h4b2_f1DP_of_coord hUo hSub hg hEq 1)
        exact hzero_iter 2 (α 2) _ hkill
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hkill : Set.EqOn ((f1DP 0)^[α 0] f) (fun _ => 0) U := by
        rw [hk, Function.iterate_succ]
        exact hzero_iter 0 k _ (h4b2_f1DP_of_coord hUo hSub hg hEq 0)
      exact hzero_iter 2 (α 2) _ (hzero_iter 1 (α 1) _ hkill)


private lemma h4b2_coordIterY_zero (α : Fin 3 → ℕ) :
    coordIterY α (fun _ => (0 : ℂ)) = fun _ => 0 := by
  have h1 : ∀ (i : Fin 3) (n : ℕ), (coordDY i)^[n] (fun _ => (0 : ℂ)) = fun _ => 0 := by
    intro i n; induction n with
    | zero => rfl
    | succ n ih => funext _; rw [Function.iterate_succ_apply', ih]; simp [coordDY]
  simp [coordIterY, h1]


private lemma h4b2_f1MultiSum_zero_of_all {k : ℕ} {g : (Fin 3 → ℕ) → ℂ}
    (h0 : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 = k → g α = 0) :
    f1MultiSum k g = 0 := by
  simp only [f1MultiSum]
  refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
  have hle0 : a0 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
  have hle1 : a1 ≤ k - a0 := by have := Finset.mem_range.mp ha1; omega
  exact h0 ![a0, a1, k - a0 - a1] (by simp; omega)

/-- Two-term first-order differential symbol `∑_j a_j(y) p_j + b(y)`. -/

private lemma h4b2_f1ZProd_coord_coord {U : Set F1PhasePt} {U_Y : Set F1Coord}
    {f g : F1Coord → ℂ} (hUo : IsOpen U) (hSub : ∀ q ∈ U, q.1 ∈ U_Y)
    (hf : AnalyticOnNhd ℂ f U_Y) :
    f1ZEqOn U (f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun q => f q.1)) (f1OfDrop 0 (f1DropQ0 fun q => g q.1)))
      (f1OfDrop 0 (f1DropQ0 fun q => f q.1 * g q.1)) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop, add_zero]
  split_ifs with hle
  · by_cases hd0 : d = 0
    · subst hd0
      simp [f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
    · have hne0 : (0 - d).toNat ≠ 0 := by omega
      simp only [f1DropQ0, hne0, ↓reduceIte, f1DropProd]
      refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
      have hrs : r + s ≤ (0 - d).toNat := by have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs; omega
      by_cases hr0 : r = 0
      · subst hr0
        by_cases hs0 : s = 0
        · subst hs0
          refine h4b2_f1MultiSum_zero_of_all fun α hα => ?_
          have hαne : α ≠ 0 := by intro h; simp [h] at hα; omega
          rw [h4b2_f1IterP_of_coord_zero hUo hSub hf
            (fun w _ => by simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]) hαne hq]; simp
        · refine h4b2_f1MultiSum_zero_of_all fun α _ => ?_
          have hEq0 : Set.EqOn (f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun w => g w.1))) s) (fun _ => 0) U :=
            fun w _ => by simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]; split_ifs <;> first | omega | rfl
          rw [h4b2_f1IterY_of_coord (U_Y := Set.univ) hUo (fun _ _ => trivial)
            (analyticOnNhd_const (v := (0 : ℂ))) hEq0 α hq, h4b2_coordIterY_zero]; simp
      · refine h4b2_f1MultiSum_zero_of_all fun α _ => ?_
        have hEq0 : Set.EqOn (f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun w => f w.1))) r) (fun _ => 0) U :=
          fun w _ => by simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]; split_ifs <;> first | omega | rfl
        have hP0' : f1IterP α (f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun w => f w.1))) r) q = 0 := by
          by_cases hα0 : α = 0
          · subst hα0; simpa [f1IterP] using hEq0 hq
          · exact h4b2_f1IterP_of_coord_zero (U_Y := Set.univ) hUo (fun _ _ => trivial)
              (analyticOnNhd_const (v := (0 : ℂ))) hEq0 hα0 hq
        rw [hP0']; simp
  · rfl

/-- Exact skew-adjointness of `f1TwoTermSym a b` iff `2 b = ∑_i ∂_{y_i} a_i`. -/

private def flatPhi1 (y : P9Pt) : P9Pt :=
  ![(y 1)⁻¹ * y 0, (y 1)⁻¹, -(y 0) - y 1 * y 2, (y 1)⁻¹ * y 3, y 4]

private def flatPhi2 (y : P9Pt) : P9Pt :=
  ![(y 4)⁻¹ * y 0, y 1, (y 4)⁻¹ * y 2, -(y 0) - y 4 * y 3, (y 4)⁻¹]

/-- Exact classical phase-space lift of `flatPhi1`. -/
private def flatPhi1Phase (q : F1PhasePt) : F1PhasePt :=
  (![q.1 0 / q.1 1, (q.1 1)⁻¹, q.1 2],
   ![q.1 1 * q.2 0, -q.1 0 * q.1 1 * q.2 0 - (q.1 1) ^ 2 * q.2 1, q.2 2])

/-- Exact classical phase-space lift of `flatPhi2`. -/
private def flatPhi2Phase (q : F1PhasePt) : F1PhasePt :=
  (![q.1 0 / q.1 2, q.1 1, (q.1 2)⁻¹],
   ![q.1 2 * q.2 0, q.2 1, -q.1 0 * q.1 2 * q.2 0 - (q.1 2) ^ 2 * q.2 2])

private lemma flatPhi1Phase_eq_symplect {q : F1PhasePt} (hp0 : q.2 0 ≠ 0) (hy1 : q.1 1 ≠ 0) :
    f1ContactSymplect flatPhi1 (fun y => (y 1)⁻¹) q = flatPhi1Phase q := by
  ext i <;> fin_cases i <;>
    simp [f1ContactSymplect, f1ContactToPhase, f1PhaseToContact, flatPhi1, flatPhi1Phase] <;>
    field_simp [hp0, hy1]

private lemma flatPhi2Phase_eq_symplect {q : F1PhasePt} (hp0 : q.2 0 ≠ 0) (hy2 : q.1 2 ≠ 0) :
    f1ContactSymplect flatPhi2 (fun y => (y 4)⁻¹) q = flatPhi2Phase q := by
  ext i <;> fin_cases i <;>
    simp [f1ContactSymplect, f1ContactToPhase, f1PhaseToContact, flatPhi2, flatPhi2Phase] <;>
    field_simp [hp0, hy2]

private lemma flatPhi1Phase_invol {q : F1PhasePt} (hy1 : q.1 1 ≠ 0) :
    flatPhi1Phase (flatPhi1Phase q) = q := by
  ext i <;> fin_cases i
  · simp [flatPhi1Phase]; field_simp [hy1]
  · simp [flatPhi1Phase]
  · rfl
  · simp [flatPhi1Phase, hy1]
  · simp [flatPhi1Phase]; field_simp [hy1]; ring
  · rfl


private def flatAnn1 : Set F1PhasePt :=
  {q ∈ f1ConicSector | (1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2}

private def flatAnn2 : Set F1PhasePt :=
  {q ∈ f1ConicSector | (1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2}


private lemma h4b2c_f1ZIsAnalytic_coord0 {U : Set F1PhasePt} {g : F1Coord → ℂ}
    (hUo : IsOpen U) (hUc : f1IsConic U) (hg : ∀ q ∈ U, AnalyticAt ℂ g q.1) :
    f1ZIsAnalytic 0 U (f1OfDrop 0 (f1DropQ0 fun q => g q.1)) := by
  have hana : AnalyticOnNhd ℂ (fun q : F1PhasePt => g q.1) U := fun q hq =>
    (hg q hq).comp ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).analyticAt q)
  refine ⟨fun deg hdeg _ _ => by simp [f1OfDrop, show ¬ deg ≤ 0 by omega], hUo, hUc,
    fun r => match r with
      | 0 => ⟨by
          have heq : f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => g q.1))) 0 =
              fun q : F1PhasePt => g q.1 := by
            funext q; simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
          rw [heq]; exact hana,
          fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]⟩
      | r + 1 =>
          have hz : ∀ w, f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => g q.1))) (r + 1) w = 0 :=
            fun w => by simp only [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]; split_ifs <;> first | omega | rfl
          ⟨(analyticOnNhd_const (v := (0 : ℂ))).congr hUo (fun w _ => (hz w).symm),
           fun _ _ _ _ => by simp [hz]⟩,
    fun K hK hKs => by
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hana.continuousOn.mono hKs)
      refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r z hz => ?_⟩
      cases r with
      | zero => simpa [f1ToDrop, f1OfDrop, f1DropQ0] using le_trans (hM z hz) (le_max_left M 0)
      | succ r =>
          have h0 : f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => g q.1)) (r + 1) z.1 z.2 = 0 := by
            simp only [f1ToDrop, f1OfDrop, f1DropQ0]; split_ifs <;> first | omega | rfl
          rw [h0, norm_zero]; positivity⟩

private lemma h4b2c_sheafLocal_inv_coord
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {V_src V_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    {g : F1Coord → ℂ} (a : Fin 3)
    (hVso : IsOpen V_src) (hVsc : f1IsConic V_src)
    (hVto : IsOpen V_tgt) (hVtc : f1IsConic V_tgt)
    (hMaps : Set.MapsTo Φ V_tgt V_src)
    (hφ : f1IsSheafLocalOpMap V_src V_tgt φ Φ)
    (hne_src : ∀ q ∈ V_src, q.1 a ≠ 0)
    (hg_ana : ∀ q ∈ V_tgt, AnalyticAt ℂ g q.1)
    (hg_ne : ∀ q ∈ V_tgt, g q.1 ≠ 0)
    (hImgA : f1ZEqOn V_tgt (φ (f1ZCoordY a)) (f1OfDrop 0 (f1DropQ0 fun q => g q.1))) :
    f1ZEqOn V_tgt (φ (f1OfDrop 0 (f1DropQ0 fun q => (q.1 a)⁻¹)))
      (f1OfDrop 0 (f1DropQ0 fun q => (g q.1)⁻¹)) := by
  have hLoc := hφ V_src V_tgt hVso hVsc Set.Subset.rfl hVto hVtc Set.Subset.rfl hMaps
  have hYa_src : f1ZIsAnalytic 0 V_src (f1ZCoordY a) := h4b2c_f1ZIsAnalytic_coordY hA hVso hVsc a
  have hYinv_src : f1ZIsAnalytic 0 V_src (f1OfDrop 0 (f1DropQ0 fun q => (q.1 a)⁻¹)) :=
    h4b2c_f1ZIsAnalytic_coord0 hVso hVsc fun q hq =>
      ((ContinuousLinearMap.proj (R := ℂ) a).analyticAt q.1).inv (hne_src q hq)
  set Qinv := φ (f1OfDrop 0 (f1DropQ0 fun q => (q.1 a)⁻¹))
  have hQinv_a : f1ZIsAnalytic 0 V_tgt Qinv := (hLoc.2.2.2.2.1 0 _ hYinv_src).1
  have hProdSrc : f1ZEqOn V_src
      (f1ZProd 0 0 (f1ZCoordY a) (f1OfDrop 0 (f1DropQ0 fun q => (q.1 a)⁻¹))) f1ZOne := by
    intro d q hq
    have h1 := h4b2_f1ZProd_coord_coord (U_Y := Set.univ) (f := fun y : F1Coord => y a)
      hVso (fun _ _ => trivial) (fun z _ => (f1Proj a).analyticAt z) (g := fun y => (y a)⁻¹) d q hq
    refine h1.trans ?_
    simp only [f1OfDrop, f1DropQ0, f1ZOne, f1DropOne, mul_inv_cancel₀ (hne_src q hq)]
  have hMul1 : f1ZEqOn V_tgt (f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun q => g q.1)) Qinv) f1ZOne := by
    intro d q hq
    have h1 := h4b2c_f1ZProd_congr hA hVto 0 0 (Q1 := Qinv) (Q2 := Qinv)
      (fun deg w hw => (hImgA deg w hw).symm) (fun _ _ _ => rfl) d q hq
    have h2 := hLoc.2.2.2.2.2.1 0 0 (f1ZCoordY a) _ hYa_src hYinv_src d q hq
    have h3 := hLoc.1 _ _ hProdSrc d q hq
    have h4 := hLoc.2.1 d q hq
    exact h1.trans (h2.symm.trans (h3.trans h4))
  have hg_sym := h4b2c_f1ZIsAnalytic_coord0 hVto hVtc hg_ana
  have hginv_sym : f1ZIsAnalytic 0 V_tgt (f1OfDrop 0 (f1DropQ0 fun q => (g q.1)⁻¹)) :=
    h4b2c_f1ZIsAnalytic_coord0 (g := fun y => (g y)⁻¹) hVto hVtc fun q hq => (hg_ana q hq).inv (hg_ne q hq)
  have hAssoc := (hF1.1 V_tgt 0 0 0 (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => (g q.1)⁻¹)))
    (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => g q.1))) (f1ToDrop 0 Qinv)
    hginv_sym.2 hg_sym.2 hQinv_a.2).2.2.1
  have hGinvG : f1ZEqOn V_tgt
      (f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun q => (g q.1)⁻¹)) (f1OfDrop 0 (f1DropQ0 fun q => g q.1)))
      f1ZOne := by
    intro d q hq
    have hU_Y : AnalyticOnNhd ℂ (fun y => (g y)⁻¹) {y | AnalyticAt ℂ g y ∧ g y ≠ 0} :=
      fun y hy => hy.1.inv hy.2
    have h1 := h4b2_f1ZProd_coord_coord hVto (U_Y := {y | AnalyticAt ℂ g y ∧ g y ≠ 0})
      (fun w hw => ⟨hg_ana w hw, hg_ne w hw⟩) hU_Y (g := g) d q hq
    refine h1.trans ?_
    simp only [f1OfDrop, f1DropQ0, f1ZOne, f1DropOne, inv_mul_cancel₀ (hg_ne q hq)]
  intro d q hq
  have hL1 := h4b2c_f1ZProd_one_left hA 0 hQinv_a.1 d q hq
  have hL2 := h4b2c_f1ZProd_congr hA hVto 0 0 (Q1 := Qinv) (Q2 := Qinv) hGinvG (fun _ _ _ => rfl) d q hq
  have hR1 := h4b2c_f1ZProd_congr hA hVto 0 0
    (P1 := f1OfDrop 0 (f1DropQ0 fun w => (g w.1)⁻¹))
    (P2 := f1OfDrop 0 (f1DropQ0 fun w => (g w.1)⁻¹)) (fun _ _ _ => rfl) hMul1 d q hq
  have hR2 := h4b2c_f1ZProd_one_right hA 0 hginv_sym.1 d q hq
  have hAss : f1ZProd 0 0 (f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun w => (g w.1)⁻¹))
      (f1OfDrop 0 (f1DropQ0 fun w => g w.1))) Qinv d q.1 q.2 =
      f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun w => (g w.1)⁻¹))
        (f1ZProd 0 0 (f1OfDrop 0 (f1DropQ0 fun w => g w.1)) Qinv) d q.1 q.2 := by
    simp only [f1ZProd, f1OfDrop, add_zero]
    split_ifs with hle
    · have h1 := hAssoc (0 - d).toNat q hq
      simpa only [h4b2_f1ToDrop_ofDrop] using h1
    · rfl
  exact hL1.symm.trans (hL2.symm.trans (hAss.trans (hR1.trans hR2)))

private lemma flatConicSector_open_conic : IsOpen f1ConicSector ∧ f1IsConic f1ConicSector :=
  ⟨isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd),
   fun _ hq _ hc => mul_ne_zero hc hq⟩

private lemma flatPhi1Phase_props :
    ContinuousOn flatPhi1Phase flatAnn1 ∧
    (∀ q ∈ flatAnn1, ∀ c : ℂ, c ≠ 0 →
      flatPhi1Phase (q.1, c • q.2) = ((flatPhi1Phase q).1, c • (flatPhi1Phase q).2)) ∧
    Set.MapsTo flatPhi1Phase flatAnn1 flatAnn1 ∧
    (∀ q, q ∈ flatAnn2 → q.1 1 ≠ 0 → flatPhi1Phase q ∈ flatAnn2) ∧
    (∀ q, (conjVec (flatPhi1Phase (conjVec q.1, conjVec q.2)).1,
      conjVec (flatPhi1Phase (conjVec q.1, conjVec q.2)).2) = flatPhi1Phase q) := by
  have h1 : ∀ q ∈ flatAnn1, q.1 1 ≠ 0 := fun q hq h => by
    have := hq.2.1; rw [h, norm_zero] at this; linarith
  refine ⟨?_, fun q _ c _ => by ext i <;> fin_cases i <;> simp [flatPhi1Phase] <;> ring,
    fun q hq => ?_, fun q hq hy1 => ⟨mul_ne_zero hy1 hq.1, hq.2⟩, fun q => ?_⟩
  · refine (continuousOn_pi.mpr fun i => ?_).prodMk (continuousOn_pi.mpr fun i => ?_)
    · fin_cases i
      · exact ((continuous_apply (0 : Fin 3)).comp continuous_fst).continuousOn.div
          ((continuous_apply (1 : Fin 3)).comp continuous_fst).continuousOn h1
      · exact ((continuous_apply (1 : Fin 3)).comp continuous_fst).continuousOn.inv₀ h1
      · exact ((continuous_apply (2 : Fin 3)).comp continuous_fst).continuousOn
    · fin_cases i
      · exact (((continuous_apply (1 : Fin 3)).comp continuous_fst).mul
          ((continuous_apply (0 : Fin 3)).comp continuous_snd)).continuousOn
      · exact (((((continuous_apply (0 : Fin 3)).comp continuous_fst).neg.mul
          ((continuous_apply (1 : Fin 3)).comp continuous_fst)).mul
          ((continuous_apply (0 : Fin 3)).comp continuous_snd)).sub
          ((((continuous_apply (1 : Fin 3)).comp continuous_fst).pow 2).mul
          ((continuous_apply (1 : Fin 3)).comp continuous_snd))).continuousOn
      · exact ((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousOn
  · have hy1 := h1 q hq
    refine ⟨mul_ne_zero hy1 hq.1, ?_, ?_⟩
    · change (1 / 2 : ℝ) < ‖(q.1 1)⁻¹‖
      rw [norm_inv, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by linarith [hq.2.1]) hq.2.2
    · change ‖(q.1 1)⁻¹‖ < 2
      rw [norm_inv, show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) hq.2.1
  · ext i <;> fin_cases i <;> simp [flatPhi1Phase, conjVec]


private lemma flatPhi2Phase_props :
    ContinuousOn flatPhi2Phase flatAnn2 ∧
    (∀ q ∈ flatAnn2, ∀ c : ℂ, c ≠ 0 →
      flatPhi2Phase (q.1, c • q.2) = ((flatPhi2Phase q).1, c • (flatPhi2Phase q).2)) ∧
    Set.MapsTo flatPhi2Phase flatAnn2 flatAnn2 ∧
    (∀ q, q ∈ flatAnn1 → q.1 2 ≠ 0 → flatPhi2Phase q ∈ flatAnn1) ∧
    (∀ {q : F1PhasePt}, q.1 2 ≠ 0 → flatPhi2Phase (flatPhi2Phase q) = q) ∧
    (∀ {q : F1PhasePt}, q.1 1 ≠ 0 → q.1 2 ≠ 0 →
      flatPhi1Phase (flatPhi2Phase q) = flatPhi2Phase (flatPhi1Phase q)) ∧
    (∀ q, (conjVec (flatPhi2Phase (conjVec q.1, conjVec q.2)).1,
      conjVec (flatPhi2Phase (conjVec q.1, conjVec q.2)).2) = flatPhi2Phase q) := by
  have h2 : ∀ q ∈ flatAnn2, q.1 2 ≠ 0 := fun q hq h => by
    have := hq.2.1; rw [h, norm_zero] at this; linarith
  refine ⟨?_, fun q _ c _ => by ext i <;> fin_cases i <;> simp [flatPhi2Phase] <;> ring,
    fun q hq => ?_, fun q hq hy2 => ⟨mul_ne_zero hy2 hq.1, hq.2⟩,
    fun {q} hy2 => by
      ext i <;> fin_cases i
      · simp [flatPhi2Phase]; field_simp [hy2]
      · rfl
      · simp [flatPhi2Phase]
      · simp [flatPhi2Phase]; field_simp [hy2]
      · rfl
      · simp [flatPhi2Phase]; field_simp [hy2]; ring,
    fun {q} hy1 hy2 => by
      ext i <;> fin_cases i <;> simp [flatPhi1Phase, flatPhi2Phase] <;> field_simp [hy1, hy2],
    fun q => by ext i <;> fin_cases i <;> simp [flatPhi2Phase, conjVec]⟩
  · refine (continuousOn_pi.mpr fun i => ?_).prodMk (continuousOn_pi.mpr fun i => ?_)
    · fin_cases i
      · exact ((continuous_apply (0 : Fin 3)).comp continuous_fst).continuousOn.div
          ((continuous_apply (2 : Fin 3)).comp continuous_fst).continuousOn h2
      · exact ((continuous_apply (1 : Fin 3)).comp continuous_fst).continuousOn
      · exact ((continuous_apply (2 : Fin 3)).comp continuous_fst).continuousOn.inv₀ h2
    · fin_cases i
      · exact (((continuous_apply (2 : Fin 3)).comp continuous_fst).mul
          ((continuous_apply (0 : Fin 3)).comp continuous_snd)).continuousOn
      · exact ((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousOn
      · exact (((((continuous_apply (0 : Fin 3)).comp continuous_fst).neg.mul
          ((continuous_apply (2 : Fin 3)).comp continuous_fst)).mul
          ((continuous_apply (0 : Fin 3)).comp continuous_snd)).sub
          ((((continuous_apply (2 : Fin 3)).comp continuous_fst).pow 2).mul
          ((continuous_apply (2 : Fin 3)).comp continuous_snd))).continuousOn
  · have hy2 := h2 q hq
    refine ⟨mul_ne_zero hy2 hq.1, ?_, ?_⟩
    · change (1 / 2 : ℝ) < ‖(q.1 2)⁻¹‖
      rw [norm_inv, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by linarith [hq.2.1]) hq.2.2
    · change ‖(q.1 2)⁻¹‖ < 2
      rw [norm_inv, show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) hq.2.1

/-! ### Section 5: Global Graph Flattener `flatStraightOp` and Proof of `T_h_4b2c` -/

private def flatPhiY (σ τ : P1P1Chart) (y : P9Pt) : P9Pt :=
  (if σ.2 = τ.2 then id else flatPhi2) ((if σ.1 = τ.1 then id else flatPhi1) y)

private def flatCY (σ τ : P1P1Chart) (y : P9Pt) : ℂ :=
  (if σ.1 = τ.1 then 1 else (y 1)⁻¹) * (if σ.2 = τ.2 then 1 else (y 4)⁻¹)

private def flatPhiPhase (σ τ : P1P1Chart) : F1PhasePt → F1PhasePt :=
  f1ContactSymplect (flatPhiY σ τ) (flatCY σ τ)

private def flatPhaseDom (σ τ : P1P1Chart) : Set F1PhasePt :=
  {q ∈ f1ConicSector |
    (σ.1 = τ.1 ∨ ((1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2)) ∧
    (σ.2 = τ.2 ∨ ((1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2))}

private def flatSpin (a : Bool) (z : ℂ) : Fin 2 → ℂ :=
  if a then ![z, 1] else ![1, z]

private def flatSpinDeriv (a : Bool) : Fin 2 → ℂ :=
  if a then ![1, 0] else ![0, 1]

private def flatSpinConst (a : Bool) : Fin 2 → ℂ :=
  if a then ![0, 1] else ![1, 0]

private def flatSkyF (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (flatSpin σ.1 q.1) (flatSpin σ.2 q.2) x

private def flatSkyD1 (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (flatSpinDeriv σ.1) (flatSpin σ.2 q.2) x

private def flatSkyD2 (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (flatSpin σ.1 q.1) (flatSpinDeriv σ.2) x

private def flatStraightFlow (x : MPt) (σ : P1P1Chart) (s : ℂ) (q : F1PhasePt) : F1PhasePt :=
  (![q.1 0 + s * flatSkyF x σ (q.1 1, q.1 2), q.1 1, q.1 2],
   ![q.2 0, q.2 1 - s * flatSkyD1 x σ (q.1 1, q.1 2) * q.2 0,
     q.2 2 - s * flatSkyD2 x σ (q.1 1, q.1 2) * q.2 0])

private def flatStraightPhase (x : MPt) (σ : P1P1Chart) (q : F1PhasePt) : F1PhasePt :=
  (![q.1 0 + flatSkyF x σ (q.1 1, q.1 2), q.1 1, q.1 2],
   ![q.2 0, q.2 1 - flatSkyD1 x σ (q.1 1, q.1 2) * q.2 0,
     q.2 2 - flatSkyD2 x σ (q.1 1, q.1 2) * q.2 0])


private lemma flatSky_poly (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) :
    flatSkyF x σ q =
      rayKodModel (flatSpinConst σ.1) (flatSpinConst σ.2) x +
      rayKodModel (flatSpinDeriv σ.1) (flatSpinConst σ.2) x * q.1 +
      rayKodModel (flatSpinConst σ.1) (flatSpinDeriv σ.2) x * q.2 +
      rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x * (q.1 * q.2) ∧
    flatSkyD1 x σ q =
      rayKodModel (flatSpinDeriv σ.1) (flatSpinConst σ.2) x +
      rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x * q.2 ∧
    flatSkyD2 x σ q =
      rayKodModel (flatSpinConst σ.1) (flatSpinDeriv σ.2) x +
      rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x * q.1 := by
  have hsp : ∀ (a : Bool) (z : ℂ) (k : Fin 2),
      flatSpin a z k = flatSpinConst a k + flatSpinDeriv a k * z := by
    intro a z k; cases a <;> fin_cases k <;> simp [flatSpin, flatSpinConst, flatSpinDeriv]
  refine ⟨?_, ?_, ?_⟩
  · simp only [flatSkyF, rayKodModel, hsp]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
  · simp only [flatSkyD1, rayKodModel, hsp]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
  · simp only [flatSkyD2, rayKodModel, hsp]
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring

private lemma flatSky_linear_x (x y : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) :
    flatSkyF 0 σ q = 0 ∧ flatSkyD1 0 σ q = 0 ∧ flatSkyD2 0 σ q = 0 ∧
    flatSkyF (x + y) σ q = flatSkyF x σ q + flatSkyF y σ q ∧
    flatSkyD1 (x + y) σ q = flatSkyD1 x σ q + flatSkyD1 y σ q ∧
    flatSkyD2 (x + y) σ q = flatSkyD2 x σ q + flatSkyD2 y σ q ∧
    flatSkyF (-x) σ q = -flatSkyF x σ q ∧
    flatSkyD1 (-x) σ q = -flatSkyD1 x σ q ∧
    flatSkyD2 (-x) σ q = -flatSkyD2 x σ q := by
  have h0 : ∀ l π, rayKodModel l π 0 = 0 := fun l π => by simp [rayKodModel]
  have hadd : ∀ l π, rayKodModel l π (x + y) = rayKodModel l π x + rayKodModel l π y := fun l π => by
    simp only [rayKodModel, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hneg : ∀ l π, rayKodModel l π (-x) = -rayKodModel l π x := fun l π => by
    simp only [rayKodModel, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  exact ⟨h0 _ _, h0 _ _, h0 _ _, hadd _ _, hadd _ _, hadd _ _, hneg _ _, hneg _ _, hneg _ _⟩


private lemma flatSky_analyticOnNhd (x : MPt) (σ : P1P1Chart) :
    AnalyticOnNhd ℂ (fun y : F1Coord => flatSkyF x σ (y 1, y 2)) Set.univ := by
  intro y _
  have hfun : (fun w : F1Coord => flatSkyF x σ (w 1, w 2)) = fun w =>
      rayKodModel (flatSpinConst σ.1) (flatSpinConst σ.2) x +
      rayKodModel (flatSpinDeriv σ.1) (flatSpinConst σ.2) x * w 1 +
      rayKodModel (flatSpinConst σ.1) (flatSpinDeriv σ.2) x * w 2 +
      rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x * (w 1 * w 2) :=
    funext fun w => (flatSky_poly x σ (w 1, w 2)).1
  rw [hfun]
  exact (((analyticAt_const.add (analyticAt_const.mul ((f1Proj 1).analyticAt y))).add
    (analyticAt_const.mul ((f1Proj 2).analyticAt y))).add
    (analyticAt_const.mul (((f1Proj 1).analyticAt y).mul ((f1Proj 2).analyticAt y))))

private lemma flatStraightPhase_props (x y : MPt) (σ : P1P1Chart) :
    Continuous (flatStraightPhase x σ) ∧
    (∀ (q : F1PhasePt) (c : ℂ),
      flatStraightPhase x σ (q.1, c • q.2) =
        ((flatStraightPhase x σ q).1, c • (flatStraightPhase x σ q).2)) ∧
    (∀ q : F1PhasePt, flatStraightPhase 0 σ q = q) ∧
    (∀ q : F1PhasePt, flatStraightPhase x σ (flatStraightPhase y σ q) = flatStraightPhase (x + y) σ q) ∧
    (∀ q : F1PhasePt, flatStraightPhase (-x) σ (flatStraightPhase x σ q) = q) ∧
    (∀ q : F1PhasePt, flatStraightPhase x σ q ∈ f1ConicSector ↔ q ∈ f1ConicSector) := by
  have hFcont : Continuous (fun q : F1PhasePt => flatSkyF x σ (q.1 1, q.1 2)) :=
    (continuousOn_univ.mp (flatSky_analyticOnNhd x σ).continuousOn).comp continuous_fst
  have hD1cont : Continuous (fun q : F1PhasePt => flatSkyD1 x σ (q.1 1, q.1 2)) := by
    have hfun : (fun q : F1PhasePt => flatSkyD1 x σ (q.1 1, q.1 2)) = fun q =>
        rayKodModel (flatSpinDeriv σ.1) (flatSpinConst σ.2) x +
        rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x * q.1 2 :=
      funext fun q => (flatSky_poly x σ (q.1 1, q.1 2)).2.1
    rw [hfun]
    exact continuous_const.add (continuous_const.mul ((continuous_apply (2 : Fin 3)).comp continuous_fst))
  have hD2cont : Continuous (fun q : F1PhasePt => flatSkyD2 x σ (q.1 1, q.1 2)) := by
    have hfun : (fun q : F1PhasePt => flatSkyD2 x σ (q.1 1, q.1 2)) = fun q =>
        rayKodModel (flatSpinConst σ.1) (flatSpinDeriv σ.2) x +
        rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x * q.1 1 :=
      funext fun q => (flatSky_poly x σ (q.1 1, q.1 2)).2.2
    rw [hfun]
    exact continuous_const.add (continuous_const.mul ((continuous_apply (1 : Fin 3)).comp continuous_fst))
  refine ⟨?_, fun q c => by ext i <;> fin_cases i <;> simp [flatStraightPhase] <;> ring,
    fun q => by ext i <;> fin_cases i <;> simp [flatStraightPhase, (flatSky_linear_x x y σ (q.1 1, q.1 2)).1,
      (flatSky_linear_x x y σ (q.1 1, q.1 2)).2.1, (flatSky_linear_x x y σ (q.1 1, q.1 2)).2.2.1],
    fun q => by
      have hl := flatSky_linear_x x y σ (q.1 1, q.1 2)
      ext i <;> fin_cases i <;> simp [flatStraightPhase, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1] <;> ring,
    fun q => by
      have hl := flatSky_linear_x x y σ (q.1 1, q.1 2)
      ext i <;> fin_cases i <;> simp [flatStraightPhase, hl.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.2],
    fun q => by simp [flatStraightPhase, f1ConicSector]⟩
  · refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_)
    · fin_cases i
      · change Continuous fun q : F1PhasePt => q.1 0 + flatSkyF x σ (q.1 1, q.1 2)
        exact ((continuous_apply (0 : Fin 3)).comp continuous_fst).add hFcont
      · change Continuous fun q : F1PhasePt => q.1 1
        exact (continuous_apply (1 : Fin 3)).comp continuous_fst
      · change Continuous fun q : F1PhasePt => q.1 2
        exact (continuous_apply (2 : Fin 3)).comp continuous_fst
    · fin_cases i
      · change Continuous fun q : F1PhasePt => q.2 0
        exact (continuous_apply (0 : Fin 3)).comp continuous_snd
      · change Continuous fun q : F1PhasePt => q.2 1 - flatSkyD1 x σ (q.1 1, q.1 2) * q.2 0
        exact ((continuous_apply (1 : Fin 3)).comp continuous_snd).sub
          (hD1cont.mul ((continuous_apply (0 : Fin 3)).comp continuous_snd))
      · change Continuous fun q : F1PhasePt => q.2 2 - flatSkyD2 x σ (q.1 1, q.1 2) * q.2 0
        exact ((continuous_apply (2 : Fin 3)).comp continuous_snd).sub
          (hD2cont.mul ((continuous_apply (0 : Fin 3)).comp continuous_snd))

private lemma flatSky_flip_rel (x : MPt) (a b : Bool) (z1 z2 : ℂ) :
    (z1 ≠ 0 → flatSkyF x (!a, b) (z1⁻¹, z2) = z1⁻¹ * flatSkyF x (a, b) (z1, z2) ∧
      flatSkyD1 x (!a, b) (z1⁻¹, z2) = flatSkyF x (a, b) (z1, z2) - z1 * flatSkyD1 x (a, b) (z1, z2) ∧
      flatSkyD2 x (!a, b) (z1⁻¹, z2) = z1⁻¹ * flatSkyD2 x (a, b) (z1, z2)) ∧
    (z2 ≠ 0 → flatSkyF x (a, !b) (z1, z2⁻¹) = z2⁻¹ * flatSkyF x (a, b) (z1, z2) ∧
      flatSkyD1 x (a, !b) (z1, z2⁻¹) = z2⁻¹ * flatSkyD1 x (a, b) (z1, z2) ∧
      flatSkyD2 x (a, !b) (z1, z2⁻¹) = flatSkyF x (a, b) (z1, z2) - z2 * flatSkyD2 x (a, b) (z1, z2)) := by
  have hfl : ∀ c : Bool, flatSpinConst (!c) = flatSpinDeriv c ∧ flatSpinDeriv (!c) = flatSpinConst c :=
    fun c => by cases c <;> constructor <;> rfl
  constructor
  · intro hz1
    have hp1 := flatSky_poly x (!a, b) (z1⁻¹, z2)
    have hp0 := flatSky_poly x (a, b) (z1, z2)
    rw [(hfl a).1, (hfl a).2] at hp1
    refine ⟨?_, ?_, ?_⟩
    · rw [hp1.1, hp0.1]; field_simp [hz1]; ring
    · rw [hp1.2.1, hp0.1, hp0.2.1]; ring
    · rw [hp1.2.2, hp0.2.2]; field_simp [hz1]; ring
  · intro hz2
    have hp1 := flatSky_poly x (a, !b) (z1, z2⁻¹)
    have hp0 := flatSky_poly x (a, b) (z1, z2)
    rw [(hfl b).1, (hfl b).2] at hp1
    refine ⟨?_, ?_, ?_⟩
    · rw [hp1.1, hp0.1]; field_simp [hz2]; ring
    · rw [hp1.2.1, hp0.2.1]; field_simp [hz2]; ring
    · rw [hp1.2.2, hp0.1, hp0.2.2]; ring

private lemma flatPhiPhase_eq (σ τ : P1P1Chart) {q : F1PhasePt} (hq : q ∈ flatPhaseDom σ τ) :
    flatPhiPhase σ τ q =
      (if σ.2 = τ.2 then id else flatPhi2Phase) ((if σ.1 = τ.1 then id else flatPhi1Phase) q) := by
  have hp0 : q.2 0 ≠ 0 := hq.1
  by_cases h1 : σ.1 = τ.1 <;> by_cases h2 : σ.2 = τ.2
  · ext i <;> fin_cases i <;>
      simp [flatPhiPhase, f1ContactSymplect, f1ContactToPhase, f1PhaseToContact, flatPhiY, flatCY, h1, h2] <;>
      field_simp [hp0]
  · have hy2 : q.1 2 ≠ 0 := by
      rcases hq.2.2 with heq | hlt
      · exact (h2 heq).elim
      · intro h; rw [h, norm_zero] at hlt; linarith
    have hPhi : flatPhiY σ τ = flatPhi2 := funext fun y => by simp [flatPhiY, h1, h2]
    have hC : flatCY σ τ = fun y => (y 4)⁻¹ := funext fun y => by simp [flatCY, h1, h2]
    dsimp only [flatPhiPhase]; rw [hPhi, hC]
    simpa [h1, h2] using flatPhi2Phase_eq_symplect hp0 hy2
  · have hy1 : q.1 1 ≠ 0 := by
      rcases hq.2.1 with heq | hlt
      · exact (h1 heq).elim
      · intro h; rw [h, norm_zero] at hlt; linarith
    have hPhi : flatPhiY σ τ = flatPhi1 := funext fun y => by simp [flatPhiY, h1, h2]
    have hC : flatCY σ τ = fun y => (y 1)⁻¹ := funext fun y => by simp [flatCY, h1, h2]
    dsimp only [flatPhiPhase]; rw [hPhi, hC]
    simpa [h1, h2] using flatPhi1Phase_eq_symplect hp0 hy1
  · have hy1 : q.1 1 ≠ 0 := by
      rcases hq.2.1 with heq | hlt
      · exact (h1 heq).elim
      · intro h; rw [h, norm_zero] at hlt; linarith
    have hy2 : q.1 2 ≠ 0 := by
      rcases hq.2.2 with heq | hlt
      · exact (h2 heq).elim
      · intro h; rw [h, norm_zero] at hlt; linarith
    ext i <;> fin_cases i <;>
      simp [flatPhiPhase, f1ContactSymplect, f1ContactToPhase, f1PhaseToContact,
        flatPhiY, flatCY, flatPhi1, flatPhi2, flatPhi1Phase, flatPhi2Phase, h1, h2] <;>
      field_simp [hp0, hy1, hy2]

private lemma flatPhaseDom_open_conic (σ τ : P1P1Chart) :
    IsOpen (flatPhaseDom σ τ) ∧ f1IsConic (flatPhaseDom σ τ) := by
  have h1 : IsOpen {q : F1PhasePt | σ.1 = τ.1 ∨ ((1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2)} := by
    by_cases h : σ.1 = τ.1
    · simp [h]
    · simp only [h, false_or]
      exact (isOpen_lt continuous_const ((continuous_apply (1 : Fin 3)).comp continuous_fst).norm).inter
        (isOpen_lt ((continuous_apply (1 : Fin 3)).comp continuous_fst).norm continuous_const)
  have h2 : IsOpen {q : F1PhasePt | σ.2 = τ.2 ∨ ((1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2)} := by
    by_cases h : σ.2 = τ.2
    · simp [h]
    · simp only [h, false_or]
      exact (isOpen_lt continuous_const ((continuous_apply (2 : Fin 3)).comp continuous_fst).norm).inter
        (isOpen_lt ((continuous_apply (2 : Fin 3)).comp continuous_fst).norm continuous_const)
  refine ⟨flatConicSector_open_conic.1.inter (h1.inter h2),
    fun q hq c hc => ⟨mul_ne_zero hc hq.1, hq.2⟩⟩



private lemma flatStraightOp_zero
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym)
    (hStSh : ∀ (x : MPt) (σ : P1P1Chart),
      f1IsSheafLocalOpMap f1ConicSector f1ConicSector (flatStraightOp x σ) (flatStraightPhase x σ))
    (hStY : ∀ (x : MPt) (σ : P1P1Chart) (i : Fin 3),
      f1ZEqOn f1ConicSector (flatStraightOp x σ (f1ZCoordY i))
        (f1OfDrop 0 (f1DropQ0 fun q => (flatStraightPhase x σ q).1 i))) :
    ∀ (σ : P1P1Chart) (V : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V → f1IsConic V → V ⊆ f1ConicSector → f1ZIsAnalytic m V P →
      f1ZEqOn V (flatStraightOp 0 σ P) P := by
  intro σ V m P hVo hVc hVs hP
  have hSt0 : f1IsSheafLocalOpMap f1ConicSector f1ConicSector (flatStraightOp 0 σ) (flatStraightPhase 0 σ) ∧ (∀ i : Fin 3, f1ZEqOn f1ConicSector (flatStraightOp 0 σ (f1ZCoordY i)) (f1OfDrop 0 (f1DropQ0 fun q => (flatStraightPhase 0 σ q).1 i))) := ⟨hStSh 0 σ, hStY 0 σ⟩
  have hPr0 := flatStraightPhase_props 0 0 σ
  have hShId : f1IsSheafLocalOpMap V V (flatStraightOp 0 σ) id := by
    intro U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM
    have hM' : Set.MapsTo (flatStraightPhase 0 σ) U2 U1 := fun q hq => by
      rw [hPr0.2.2.1]; exact hM hq
    have hL := hSt0.1 U1 U2 hU1o hU1c (hU1s.trans hVs) hU2o hU2c (hU2s.trans hVs) hM'
    refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m' Q hQ => ⟨(hL.2.2.2.2.1 m' Q hQ).1,
      fun q hq => by simpa [hPr0.2.2.1] using (hL.2.2.2.2.1 m' Q hQ).2 q hq⟩,
      hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  refine h4b2c_sheafLocal_id_of_fix_Y hA hVo hVc hVs hShId (fun i d q hq => ?_) hP
  exact (hSt0.2 i d q (hVs hq)).trans (by simp [hPr0.2.2.1, f1ZCoordY])

private lemma flatStraightOp_fix_sky
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym)
    (hStSh : ∀ (x : MPt) (σ : P1P1Chart),
      f1IsSheafLocalOpMap f1ConicSector f1ConicSector (flatStraightOp x σ) (flatStraightPhase x σ))
    (hStY : ∀ (x : MPt) (σ : P1P1Chart) (i : Fin 3),
      f1ZEqOn f1ConicSector (flatStraightOp x σ (f1ZCoordY i))
        (f1OfDrop 0 (f1DropQ0 fun q => (flatStraightPhase x σ q).1 i)))
    (z w : MPt) (σ : P1P1Chart) :
    f1ZEqOn f1ConicSector (flatStraightOp z σ (f1OfDrop 0 (f1DropQ0 fun q => flatSkyF w σ (q.1 1, q.1 2))))
      (f1OfDrop 0 (f1DropQ0 fun q => flatSkyF w σ (q.1 1, q.1 2))) := by
  have hSz := And.intro (hStSh z σ) (hStY z σ)
  have hPz := flatStraightPhase_props z w σ
  have hLocz := hSz.1 f1ConicSector f1ConicSector flatConicSector_open_conic.1 flatConicSector_open_conic.2
    Set.Subset.rfl flatConicSector_open_conic.1 flatConicSector_open_conic.2 Set.Subset.rfl
    (fun q hq => (hPz.2.2.2.2.2 q).mpr hq)
  set c00 := rayKodModel (flatSpinConst σ.1) (flatSpinConst σ.2) w
  set c10 := rayKodModel (flatSpinDeriv σ.1) (flatSpinConst σ.2) w
  set c01 := rayKodModel (flatSpinConst σ.1) (flatSpinDeriv σ.2) w
  set c11 := rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) w
  set Poly : F1ZSym := f1ZAdd (f1ZAdd (f1ZAdd (f1ZSmul c00 f1ZOne) (f1ZSmul c10 (f1ZCoordY 1)))
    (f1ZSmul c01 (f1ZCoordY 2))) (f1ZSmul c11 (f1ZProd 0 0 (f1ZCoordY 1) (f1ZCoordY 2)))
  have hPolyEq : f1ZEqOn f1ConicSector (f1OfDrop 0 (f1DropQ0 fun q => flatSkyF w σ (q.1 1, q.1 2))) Poly := by
    intro d q hq
    have hp := (flatSky_poly w σ (q.1 1, q.1 2)).1
    have h12 := h4b2_f1ZProd_coord_coord (U_Y := Set.univ) (f := fun u : F1Coord => u 1)
      flatConicSector_open_conic.1 (fun _ _ => trivial)
      (fun u _ => (f1Proj 1).analyticAt u) (g := fun u => u 2) d q hq
    dsimp only [Poly, f1ZAdd, f1ZSmul, f1ZCoordY]; rw [h12]
    simp only [f1OfDrop, f1DropQ0, f1ZOne, f1DropOne, hp]; split_ifs <;> simp [c00, c10, c01, c11]
  have hY1a := h4b2c_f1ZIsAnalytic_coordY hA flatConicSector_open_conic.1 flatConicSector_open_conic.2 1
  have hY2a := h4b2c_f1ZIsAnalytic_coordY hA flatConicSector_open_conic.1 flatConicSector_open_conic.2 2
  intro d q hq
  rw [hLocz.1 _ _ hPolyEq d q hq, hLocz.2.2.1 _ _ d q hq]; simp only [f1ZAdd]
  rw [hLocz.2.2.1 _ _ d q hq]; simp only [f1ZAdd]
  rw [hLocz.2.2.1 _ _ d q hq]; simp only [f1ZAdd]
  rw [hLocz.2.2.2.1 c00 _ d q hq, hLocz.2.2.2.1 c10 _ d q hq, hLocz.2.2.2.1 c01 _ d q hq,
    hLocz.2.2.2.1 c11 _ d q hq]
  simp only [f1ZSmul]
  have hY1_fix : flatStraightOp z σ (f1ZCoordY 1) d q.1 q.2 = f1ZCoordY 1 d q.1 q.2 := by
    simpa [flatStraightPhase, f1ZCoordY] using hSz.2 1 d q hq
  have hY2_fix : flatStraightOp z σ (f1ZCoordY 2) d q.1 q.2 = f1ZCoordY 2 d q.1 q.2 := by
    simpa [flatStraightPhase, f1ZCoordY] using hSz.2 2 d q hq
  rw [hLocz.2.1 d q hq, hY1_fix, hY2_fix, hLocz.2.2.2.2.2.1 0 0 _ _ hY1a hY2a d q hq]
  have hP12 := h4b2c_f1ZProd_congr hA flatConicSector_open_conic.1 0 0
    (P1 := flatStraightOp z σ (f1ZCoordY 1)) (P2 := f1ZCoordY 1)
    (Q1 := flatStraightOp z σ (f1ZCoordY 2)) (Q2 := f1ZCoordY 2)
    (fun deg u hu => by simpa [flatStraightPhase, f1ZCoordY] using hSz.2 1 deg u hu)
    (fun deg u hu => by simpa [flatStraightPhase, f1ZCoordY] using hSz.2 2 deg u hu) d q hq
  rw [hP12]; exact (hPolyEq d q hq).symm

private lemma flatStraightOp_neg_cancel
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym)
    (hStSh : ∀ (x : MPt) (σ : P1P1Chart),
      f1IsSheafLocalOpMap f1ConicSector f1ConicSector (flatStraightOp x σ) (flatStraightPhase x σ))
    (hStY : ∀ (x : MPt) (σ : P1P1Chart) (i : Fin 3),
      f1ZEqOn f1ConicSector (flatStraightOp x σ (f1ZCoordY i))
        (f1OfDrop 0 (f1DropQ0 fun q => (flatStraightPhase x σ q).1 i)))
    (z : MPt) (σ : P1P1Chart) (W : Set F1PhasePt) (m' : ℤ) (Q : F1ZSym)
    (hWo : IsOpen W) (hWc : f1IsConic W) (hWs : W ⊆ f1ConicSector) (hQ : f1ZIsAnalytic m' W Q) :
    f1ZEqOn W (flatStraightOp (-z) σ (flatStraightOp z σ Q)) Q := by
  have hSz := And.intro (hStSh z σ) (hStY z σ)
  have hSmz := And.intro (hStSh (-z) σ) (hStY (-z) σ)
  have hPz := flatStraightPhase_props z (-z) σ
  have hPmz := flatStraightPhase_props (-z) z σ
  have hComp := h4b2c_sheafLocal_comp hA flatConicSector_open_conic.1 flatConicSector_open_conic.2
    hPz.1.continuousOn (fun q _ c _ => hPz.2.1 q c) (fun q hq => (hPmz.2.2.2.2.2 q).mpr hq)
    hSz.1 hSmz.1
  have hCompId : f1IsSheafLocalOpMap W W (fun R => flatStraightOp (-z) σ (flatStraightOp z σ R)) id := by
    intro U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM
    have hM' : Set.MapsTo (fun q => flatStraightPhase z σ (flatStraightPhase (-z) σ q)) U2 U1 :=
      fun q hq => by
        have heq : flatStraightPhase z σ (flatStraightPhase (-z) σ q) = q := by
          rw [hPz.2.2.2.1, add_neg_cancel, hPz.2.2.1]
        dsimp only; rw [heq]; exact hM hq
    have hL := hComp U1 U2 hU1o hU1c (hU1s.trans hWs) hU2o hU2c (hU2s.trans hWs) hM'
    refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m'' R hR => ⟨(hL.2.2.2.2.1 m'' R hR).1,
      fun q hq => by
        have heq : flatStraightPhase z σ (flatStraightPhase (-z) σ q) = q := by
          rw [hPz.2.2.2.1, add_neg_cancel, hPz.2.2.1]
        simpa [heq] using (hL.2.2.2.2.1 m'' R hR).2 q hq⟩,
      hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  refine h4b2c_sheafLocal_id_of_fix_Y hA hWo hWc hWs hCompId (fun i => ?_) hQ
  have hLoc := hSmz.1 f1ConicSector W flatConicSector_open_conic.1 flatConicSector_open_conic.2
    Set.Subset.rfl hWo hWc hWs (fun q hq => (hPmz.2.2.2.2.2 q).mpr (hWs hq))
  fin_cases i
  · have hFz_eq : f1ZEqOn f1ConicSector (flatStraightOp z σ (f1ZCoordY 0))
        (f1ZAdd (f1ZCoordY 0) (f1OfDrop 0 (f1DropQ0 fun q => flatSkyF z σ (q.1 1, q.1 2)))) :=
      fun d q hq => (hSz.2 0 d q hq).trans (by
        simp only [f1ZAdd, f1ZCoordY, f1OfDrop, f1DropQ0, flatStraightPhase]
        split_ifs <;> simp)
    intro d q hq
    change flatStraightOp (-z) σ (flatStraightOp z σ (f1ZCoordY 0)) d q.1 q.2 = f1ZCoordY 0 d q.1 q.2
    rw [hLoc.1 _ _ hFz_eq d q hq, hLoc.2.2.1 _ _ d q hq]
    simp only [f1ZAdd]
    rw [hSmz.2 0 d q (hWs hq), flatStraightOp_fix_sky hA flatStraightOp hStSh hStY (-z) z σ d q (hWs hq)]
    have hnegF := (flatSky_linear_x z z σ (q.1 1, q.1 2)).2.2.2.2.2.2.1
    simp only [f1ZCoordY, f1OfDrop, f1DropQ0, flatStraightPhase, Matrix.cons_val_zero, hnegF]
    split_ifs <;> ring
  · intro d q hq
    exact (hLoc.1 _ _ (fun deg w hw => by simpa [flatStraightPhase, f1ZCoordY] using hSz.2 1 deg w hw) d q hq).trans
      (by simpa [flatStraightPhase, f1ZCoordY] using hSmz.2 1 d q (hWs hq))
  · intro d q hq
    exact (hLoc.1 _ _ (fun deg w hw => by simpa [flatStraightPhase, f1ZCoordY] using hSz.2 2 deg w hw) d q hq).trans
      (by simpa [flatStraightPhase, f1ZCoordY] using hSmz.2 2 d q (hWs hq))

private lemma flatStraightOp_add
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym)
    (hStSh : ∀ (x : MPt) (σ : P1P1Chart),
      f1IsSheafLocalOpMap f1ConicSector f1ConicSector (flatStraightOp x σ) (flatStraightPhase x σ))
    (hStY : ∀ (x : MPt) (σ : P1P1Chart) (i : Fin 3),
      f1ZEqOn f1ConicSector (flatStraightOp x σ (f1ZCoordY i))
        (f1OfDrop 0 (f1DropQ0 fun q => (flatStraightPhase x σ q).1 i))) :
    ∀ (x y : MPt) (σ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ f1ConicSector →
      Set.MapsTo (flatStraightPhase (x + y) σ) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatStraightOp x σ (flatStraightOp y σ P)) (flatStraightOp (x + y) σ P) := by
  intro x y σ V_src V_tgt m P h1o h1c h1s h2o h2c h2s hMaps hP
  have hSx := And.intro (hStSh x σ) (hStY x σ)
  have hSy := And.intro (hStSh y σ) (hStY y σ)
  have hSxy := And.intro (hStSh (x + y) σ) (hStY (x + y) σ)
  have hSmxy := And.intro (hStSh (-(x + y)) σ) (hStY (-(x + y)) σ)
  have hPx := flatStraightPhase_props x y σ
  have hPy := flatStraightPhase_props y x σ
  have hPxy := flatStraightPhase_props (x + y) (-(x + y)) σ
  have hPmxy := flatStraightPhase_props (-(x + y)) (x + y) σ
  set V_img : Set F1PhasePt := flatStraightPhase (-(x + y)) σ ⁻¹' V_tgt
  have hImgo : IsOpen V_img := h2o.preimage hPmxy.1
  have hImgc : f1IsConic V_img := fun q hq c hc => by
    change flatStraightPhase (-(x + y)) σ (q.1, c • q.2) ∈ V_tgt
    rw [hPmxy.2.1]; exact h2c _ hq c hc
  have hImg_sub_src : V_img ⊆ V_src := fun q hq => by
    have h1 := hMaps hq
    have heq : flatStraightPhase (x + y) σ (flatStraightPhase (-(x + y)) σ q) = q := by
      rw [hPxy.2.2.2.1, add_neg_cancel, hPxy.2.2.1]
    rwa [heq] at h1
  have hImg_conic : V_img ⊆ f1ConicSector := hImg_sub_src.trans h1s
  have hMaps_t2i : Set.MapsTo (flatStraightPhase (x + y) σ) V_tgt V_img := fun q hq => by
    change flatStraightPhase (-(x + y)) σ (flatStraightPhase (x + y) σ q) ∈ V_tgt
    rw [hPxy.2.2.2.2.1]; exact hq
  have hComp1 := h4b2c_sheafLocal_comp hA flatConicSector_open_conic.1 flatConicSector_open_conic.2
    hPy.1.continuousOn (fun q _ c _ => hPy.2.1 q c) (fun q hq => (hPx.2.2.2.2.2 q).mpr hq) hSy.1 hSx.1
  have hComp2 := h4b2c_sheafLocal_comp hA flatConicSector_open_conic.1 flatConicSector_open_conic.2
    (hPy.1.comp hPx.1).continuousOn
    (fun q _ c _ => by dsimp only [Function.comp_apply]; rw [hPx.2.1, hPy.2.1])
    (fun q hq => (hPmxy.2.2.2.2.2 q).mpr hq) hComp1 hSmxy.1
  have hCompId : f1IsSheafLocalOpMap V_img V_img
      (fun Q => flatStraightOp (-(x + y)) σ (flatStraightOp x σ (flatStraightOp y σ Q))) id := by
    intro U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM
    have hEqPh : ∀ q, flatStraightPhase y σ (flatStraightPhase x σ (flatStraightPhase (-(x + y)) σ q)) = q := by
      intro q
      rw [(flatStraightPhase_props x (-(x + y)) σ).2.2.2.1,
        (flatStraightPhase_props y (x + -(x + y)) σ).2.2.2.1]
      have h0 : y + (x + -(x + y)) = 0 := by abel
      rw [h0, hPxy.2.2.1]
    have hM' : Set.MapsTo (fun q => flatStraightPhase y σ (flatStraightPhase x σ (flatStraightPhase (-(x + y)) σ q))) U2 U1 :=
      fun q hq => by dsimp only; rw [hEqPh]; exact hM hq
    have hL := hComp2 U1 U2 hU1o hU1c (hU1s.trans hImg_conic) hU2o hU2c (hU2s.trans hImg_conic) hM'
    refine ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m' Q hQ => ⟨(hL.2.2.2.2.1 m' Q hQ).1,
      fun q hq => by
        have h := (hL.2.2.2.2.1 m' Q hQ).2 q hq
        dsimp only [Function.comp_apply] at h
        rwa [hEqPh q] at h⟩,
      hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  have hStep : f1ZEqOn V_img (flatStraightOp (-(x + y)) σ (flatStraightOp x σ (flatStraightOp y σ P))) P := by
    refine h4b2c_sheafLocal_id_of_fix_Y hA hImgo hImgc hImg_conic hCompId (fun i => ?_)
      (h4b2c_f1ZIsAnalytic_mono_set hA hImgo hImgc hImg_sub_src hP)
    have hLocx := hSx.1 f1ConicSector f1ConicSector flatConicSector_open_conic.1 flatConicSector_open_conic.2
      Set.Subset.rfl flatConicSector_open_conic.1 flatConicSector_open_conic.2 Set.Subset.rfl
      (fun q hq => (hPx.2.2.2.2.2 q).mpr hq)
    have hLocm := hSmxy.1 f1ConicSector V_img flatConicSector_open_conic.1 flatConicSector_open_conic.2
      Set.Subset.rfl hImgo hImgc hImg_conic (fun q hq => (hPmxy.2.2.2.2.2 q).mpr (hImg_conic hq))
    fin_cases i
    · have hFy : f1ZEqOn f1ConicSector (flatStraightOp y σ (f1ZCoordY 0))
          (f1ZAdd (f1ZCoordY 0) (f1OfDrop 0 (f1DropQ0 fun q => flatSkyF y σ (q.1 1, q.1 2)))) :=
        fun d q hq => (hSy.2 0 d q hq).trans (by
          simp only [f1ZAdd, f1ZCoordY, f1OfDrop, f1DropQ0, flatStraightPhase]; split_ifs <;> simp)
      have hFxy : f1ZEqOn f1ConicSector (flatStraightOp x σ (flatStraightOp y σ (f1ZCoordY 0)))
          (f1ZAdd (f1ZCoordY 0) (f1OfDrop 0 (f1DropQ0 fun q => flatSkyF (x + y) σ (q.1 1, q.1 2)))) := by
        intro d q hq
        rw [hLocx.1 _ _ hFy d q hq, hLocx.2.2.1 _ _ d q hq]
        simp only [f1ZAdd]
        rw [hSx.2 0 d q hq, flatStraightOp_fix_sky hA flatStraightOp hStSh hStY x y σ d q hq]
        have haddF := (flatSky_linear_x x y σ (q.1 1, q.1 2)).2.2.2.1
        simp only [f1ZCoordY, f1OfDrop, f1DropQ0, flatStraightPhase, Matrix.cons_val_zero, haddF]
        split_ifs <;> ring
      intro d q hq
      change flatStraightOp (-(x + y)) σ (flatStraightOp x σ (flatStraightOp y σ (f1ZCoordY 0))) d q.1 q.2 =
        f1ZCoordY 0 d q.1 q.2
      rw [hLocm.1 _ _ hFxy d q hq, hLocm.2.2.1 _ _ d q hq]
      simp only [f1ZAdd]
      rw [hSmxy.2 0 d q (hImg_conic hq), flatStraightOp_fix_sky hA flatStraightOp hStSh hStY (-(x + y)) (x + y) σ d q (hImg_conic hq)]
      have hnegF := (flatSky_linear_x (x + y) (x + y) σ (q.1 1, q.1 2)).2.2.2.2.2.2.1
      simp only [f1ZCoordY, f1OfDrop, f1DropQ0, flatStraightPhase, Matrix.cons_val_zero, hnegF]
      split_ifs <;> ring
    · intro d q hq
      have h1' : f1ZEqOn f1ConicSector (flatStraightOp x σ (flatStraightOp y σ (f1ZCoordY 1))) (f1ZCoordY 1) :=
        fun deg u hu => (hLocx.1 _ _ (fun deg' v hv => by simpa [flatStraightPhase, f1ZCoordY] using hSy.2 1 deg' v hv) deg u hu).trans
          (by simpa [flatStraightPhase, f1ZCoordY] using hSx.2 1 deg u hu)
      exact (hLocm.1 _ _ h1' d q hq).trans (by simpa [flatStraightPhase, f1ZCoordY] using hSmxy.2 1 d q (hImg_conic hq))
    · intro d q hq
      have h1' : f1ZEqOn f1ConicSector (flatStraightOp x σ (flatStraightOp y σ (f1ZCoordY 2))) (f1ZCoordY 2) :=
        fun deg u hu => (hLocx.1 _ _ (fun deg' v hv => by simpa [flatStraightPhase, f1ZCoordY] using hSy.2 2 deg' v hv) deg u hu).trans
          (by simpa [flatStraightPhase, f1ZCoordY] using hSx.2 2 deg u hu)
      exact (hLocm.1 _ _ h1' d q hq).trans (by simpa [flatStraightPhase, f1ZCoordY] using hSmxy.2 2 d q (hImg_conic hq))
  have hLHS_ana : f1ZIsAnalytic m V_tgt (flatStraightOp x σ (flatStraightOp y σ P)) := by
    have hCompLoc := hComp1 V_src V_tgt h1o h1c h1s h2o h2c h2s (fun q hq => by
      have h0 := hMaps hq; dsimp only; rwa [hPy.2.2.2.1, add_comm])
    exact (hCompLoc.2.2.2.2.1 m P hP).1
  have hLocOut := hSxy.1 V_img V_tgt hImgo hImgc hImg_conic h2o h2c h2s hMaps_t2i
  have hInvOut := flatStraightOp_neg_cancel hA flatStraightOp hStSh hStY (-(x + y)) σ V_tgt m
    (flatStraightOp x σ (flatStraightOp y σ P)) h2o h2c h2s hLHS_ana
  have hnegneg : -(-(x + y)) = x + y := neg_neg (x + y)
  rw [hnegneg] at hInvOut
  intro d q hq
  exact (hInvOut d q hq).symm.trans (hLocOut.1 _ _ hStep d q hq)

private lemma flatStraightPhase_comm_flatPhiPhase (x : MPt) (σ τ : P1P1Chart) :
    ∀ q ∈ flatPhaseDom σ τ,
      flatPhiPhase σ τ (flatStraightPhase x σ q) = flatStraightPhase x τ (flatPhiPhase σ τ q) := by
  intro q hq
  have hStDom : flatStraightPhase x σ q ∈ flatPhaseDom σ τ := by
    simpa [flatPhaseDom, flatStraightPhase, f1ConicSector] using hq
  rw [flatPhiPhase_eq σ τ hStDom, flatPhiPhase_eq σ τ hq]
  have hStep1 : ∀ (a b : Bool) (r : F1PhasePt), r.1 1 ≠ 0 →
      flatPhi1Phase (flatStraightPhase x (a, b) r) = flatStraightPhase x (!a, b) (flatPhi1Phase r) := by
    intro a b r hr1
    have hf := (flatSky_flip_rel x a b (r.1 1) (r.1 2)).1 hr1
    ext i <;> fin_cases i
    · simp [flatPhi1Phase, flatStraightPhase, hf.1]; ring
    · rfl
    · rfl
    · rfl
    · simp [flatPhi1Phase, flatStraightPhase, hf.2.1]; ring
    · simp [flatPhi1Phase, flatStraightPhase, hf.2.2]
      linear_combination -(flatSkyD2 x (a, b) (r.1 1, r.1 2) * r.2 0) * (inv_mul_cancel₀ hr1)
  have hStep2 : ∀ (a b : Bool) (r : F1PhasePt), r.1 2 ≠ 0 →
      flatPhi2Phase (flatStraightPhase x (a, b) r) = flatStraightPhase x (a, !b) (flatPhi2Phase r) := by
    intro a b r hr2
    have hf := (flatSky_flip_rel x a b (r.1 1) (r.1 2)).2 hr2
    ext i <;> fin_cases i
    · simp [flatPhi2Phase, flatStraightPhase, hf.1]; ring
    · rfl
    · rfl
    · rfl
    · simp [flatPhi2Phase, flatStraightPhase, hf.2.1]
      linear_combination -(flatSkyD1 x (a, b) (r.1 1, r.1 2) * r.2 0) * (inv_mul_cancel₀ hr2)
    · simp [flatPhi2Phase, flatStraightPhase, hf.2.2]; ring
  rcases σ with ⟨s1, s2⟩; rcases τ with ⟨t1, t2⟩
  by_cases h1' : s1 = t1 <;> by_cases h2' : s2 = t2
  · subst h1' h2'; simp only [↓reduceIte, id_eq]
  · subst h1'; have ht2 : t2 = !s2 := by cases s2 <;> cases t2 <;> first | rfl | exact (h2' rfl).elim
    subst ht2
    have hy2 : q.1 2 ≠ 0 := by
      rcases hq.2.2 with heq | hlt; exact (h2' heq).elim
      intro h; rw [h, norm_zero] at hlt; linarith
    simpa [h2'] using hStep2 s1 s2 q hy2
  · subst h2'; have ht1 : t1 = !s1 := by cases s1 <;> cases t1 <;> first | rfl | exact (h1' rfl).elim
    subst ht1
    have hy1 : q.1 1 ≠ 0 := by
      rcases hq.2.1 with heq | hlt; exact (h1' heq).elim
      intro h; rw [h, norm_zero] at hlt; linarith
    simpa [h1'] using hStep1 s1 s2 q hy1
  · have ht1 : t1 = !s1 := by cases s1 <;> cases t1 <;> first | rfl | exact (h1' rfl).elim
    have ht2 : t2 = !s2 := by cases s2 <;> cases t2 <;> first | rfl | exact (h2' rfl).elim
    subst ht1 ht2
    have hy1 : q.1 1 ≠ 0 := by
      rcases hq.2.1 with heq | hlt; exact (h1' heq).elim
      intro h; rw [h, norm_zero] at hlt; linarith
    have hy2 : q.1 2 ≠ 0 := by
      rcases hq.2.2 with heq | hlt; exact (h2' heq).elim
      intro h; rw [h, norm_zero] at hlt; linarith
    simp only [h1', h2', ↓reduceIte]
    rw [hStep1 s1 s2 q hy1, hStep2 (!s1) s2 (flatPhi1Phase q) (by simpa [flatPhi1Phase] using hy2)]

private lemma flatPhaseDom_props (σ τ : P1P1Chart) :
    flatPhaseDom τ σ = flatPhaseDom σ τ ∧
    ContinuousOn (flatPhiPhase σ τ) (flatPhaseDom σ τ) ∧
    (∀ q ∈ flatPhaseDom σ τ, ∀ c : ℂ, c ≠ 0 →
      flatPhiPhase σ τ (q.1, c • q.2) = ((flatPhiPhase σ τ q).1, c • (flatPhiPhase σ τ q).2)) ∧
    Set.MapsTo (flatPhiPhase σ τ) (flatPhaseDom σ τ) (flatPhaseDom σ τ) ∧
    (∀ q ∈ flatPhaseDom σ τ, flatPhiPhase τ σ q = flatPhiPhase σ τ q) ∧
    (∀ q ∈ flatPhaseDom σ τ, flatPhiPhase τ σ (flatPhiPhase σ τ q) = q) := by
  have hPhiDom_oc := flatPhaseDom_open_conic σ τ
  have hPhiDom_sym : flatPhaseDom τ σ = flatPhaseDom σ τ := by
    ext q
    exact ⟨fun ⟨h0, h1, h2⟩ => ⟨h0, h1.imp Eq.symm id, h2.imp Eq.symm id⟩,
      fun ⟨h0, h1, h2⟩ => ⟨h0, h1.imp Eq.symm id, h2.imp Eq.symm id⟩⟩
  have hPhiPhase_cont : ContinuousOn (flatPhiPhase σ τ) (flatPhaseDom σ τ) := by
    have hEq : Set.EqOn (flatPhiPhase σ τ)
        (fun q => (if σ.2 = τ.2 then id else flatPhi2Phase) ((if σ.1 = τ.1 then id else flatPhi1Phase) q))
        (flatPhaseDom σ τ) := fun q hq => flatPhiPhase_eq σ τ hq
    refine ContinuousOn.congr ?_ hEq
    by_cases h1' : σ.1 = τ.1 <;> by_cases h2' : σ.2 = τ.2
    · simp only [h1', h2', ↓reduceIte, id_eq]; exact continuousOn_id
    · simp only [h1', h2', ↓reduceIte, id_eq]
      exact flatPhi2Phase_props.1.mono fun q hq => ⟨hq.1, hq.2.2.resolve_left h2'⟩
    · simp only [h1', h2', ↓reduceIte, id_eq]
      exact flatPhi1Phase_props.1.mono fun q hq => ⟨hq.1, hq.2.1.resolve_left h1'⟩
    · simp only [h1', h2', ↓reduceIte]
      exact flatPhi2Phase_props.1.comp (flatPhi1Phase_props.1.mono fun q hq => ⟨hq.1, hq.2.1.resolve_left h1'⟩)
        (fun q hq => flatPhi1Phase_props.2.2.2.1 q ⟨hq.1, hq.2.2.resolve_left h2'⟩
          (by intro h; have := (hq.2.1.resolve_left h1').1; rw [h, norm_zero] at this; linarith))
  have hPhiPhase_hom : ∀ q ∈ flatPhaseDom σ τ, ∀ c : ℂ, c ≠ 0 →
      flatPhiPhase σ τ (q.1, c • q.2) = ((flatPhiPhase σ τ q).1, c • (flatPhiPhase σ τ q).2) := by
    intro q hq c hc
    rw [flatPhiPhase_eq σ τ (hPhiDom_oc.2 q hq c hc), flatPhiPhase_eq σ τ hq]
    by_cases h1' : σ.1 = τ.1 <;> by_cases h2' : σ.2 = τ.2
    · simp [h1', h2']
    · simp only [h1', h2', ↓reduceIte, id_eq]
      exact flatPhi2Phase_props.2.1 q ⟨hq.1, hq.2.2.resolve_left h2'⟩ c hc
    · simp only [h1', h2', ↓reduceIte, id_eq]
      exact flatPhi1Phase_props.2.1 q ⟨hq.1, hq.2.1.resolve_left h1'⟩ c hc
    · simp only [h1', h2', ↓reduceIte]
      rw [flatPhi1Phase_props.2.1 q ⟨hq.1, hq.2.1.resolve_left h1'⟩ c hc]
      exact flatPhi2Phase_props.2.1 _ (flatPhi1Phase_props.2.2.2.1 q ⟨hq.1, hq.2.2.resolve_left h2'⟩
        (by intro h; have := (hq.2.1.resolve_left h1').1; rw [h, norm_zero] at this; linarith)) c hc
  have hPhiPhase_maps : Set.MapsTo (flatPhiPhase σ τ) (flatPhaseDom σ τ) (flatPhaseDom σ τ) := by
    intro q hq; rw [flatPhiPhase_eq σ τ hq]
    by_cases h1' : σ.1 = τ.1 <;> by_cases h2' : σ.2 = τ.2
    · simpa [h1', h2'] using hq
    · simp only [h1', h2', ↓reduceIte, id_eq]
      have h2q := flatPhi2Phase_props.2.2.1 ⟨hq.1, hq.2.2.resolve_left h2'⟩
      exact ⟨h2q.1, Or.inl h1', Or.inr h2q.2⟩
    · simp only [h1', h2', ↓reduceIte, id_eq]
      have h1q := flatPhi1Phase_props.2.2.1 ⟨hq.1, hq.2.1.resolve_left h1'⟩
      exact ⟨h1q.1, Or.inr h1q.2, Or.inl h2'⟩
    · simp only [h1', h2', ↓reduceIte]
      have hy1 : q.1 1 ≠ 0 := by intro h; have := (hq.2.1.resolve_left h1').1; rw [h, norm_zero] at this; linarith
      have hy2 : q.1 2 ≠ 0 := by intro h; have := (hq.2.2.resolve_left h2').1; rw [h, norm_zero] at this; linarith
      have h1q := flatPhi1Phase_props.2.2.1 ⟨hq.1, hq.2.1.resolve_left h1'⟩
      have h2q := flatPhi2Phase_props.2.2.1 (flatPhi1Phase_props.2.2.2.1 q ⟨hq.1, hq.2.2.resolve_left h2'⟩ hy1)
      have h1q' := flatPhi2Phase_props.2.2.2.1 (flatPhi1Phase q) h1q (by simpa [flatPhi1Phase] using hy2)
      exact ⟨h2q.1, Or.inr h1q'.2, Or.inr h2q.2⟩
  have hPhiPhase_sym : ∀ q ∈ flatPhaseDom σ τ, flatPhiPhase τ σ q = flatPhiPhase σ τ q := by
    intro q hq
    rw [flatPhiPhase_eq τ σ (hPhiDom_sym.symm ▸ hq), flatPhiPhase_eq σ τ hq]
    rcases σ with ⟨s1, s2⟩; rcases τ with ⟨t1, t2⟩
    by_cases h1' : s1 = t1 <;> by_cases h2' : s2 = t2
    · subst h1' h2'; rfl
    · subst h1'; simp [h2', Ne.symm h2']
    · subst h2'; simp [h1', Ne.symm h1']
    · simp [h1', h2', Ne.symm h1', Ne.symm h2']
  have hPhiPhase_invol : ∀ q ∈ flatPhaseDom σ τ, flatPhiPhase τ σ (flatPhiPhase σ τ q) = q := by
    intro q hq
    rw [hPhiPhase_sym _ (hPhiPhase_maps hq), flatPhiPhase_eq σ τ (hPhiPhase_maps hq), flatPhiPhase_eq σ τ hq]
    by_cases h1' : σ.1 = τ.1 <;> by_cases h2' : σ.2 = τ.2
    · simp [h1', h2']
    · simp only [h1', h2', ↓reduceIte, id_eq]
      exact flatPhi2Phase_props.2.2.2.2.1 (by intro h; have := (hq.2.2.resolve_left h2').1; rw [h, norm_zero] at this; linarith)
    · simp only [h1', h2', ↓reduceIte, id_eq]
      exact flatPhi1Phase_invol (by intro h; have := (hq.2.1.resolve_left h1').1; rw [h, norm_zero] at this; linarith)
    · have hy1 : q.1 1 ≠ 0 := by intro h; have := (hq.2.1.resolve_left h1').1; rw [h, norm_zero] at this; linarith
      have hy2 : q.1 2 ≠ 0 := by intro h; have := (hq.2.2.resolve_left h2').1; rw [h, norm_zero] at this; linarith
      simp only [h1', h2', ↓reduceIte]
      have hy1' : (flatPhi1Phase q).1 1 ≠ 0 := by simpa [flatPhi1Phase] using hy1
      have hy2' : (flatPhi1Phase q).1 2 ≠ 0 := by simpa [flatPhi1Phase] using hy2
      rw [flatPhi2Phase_props.2.2.2.2.2.1 hy1' hy2', flatPhi1Phase_invol hy1,
        flatPhi2Phase_props.2.2.2.2.1 hy2]
  exact ⟨hPhiDom_sym, hPhiPhase_cont, hPhiPhase_hom, hPhiPhase_maps, hPhiPhase_sym, hPhiPhase_invol⟩

private lemma flatPhiOp_sky
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym)
    (hPhiShAll : ∀ σ τ : P1P1Chart,
      f1IsSheafLocalOpMap f1ConicSector (flatPhaseDom σ τ) (flatPhiOp σ τ) (flatPhiPhase σ τ))
    (hPhiYAll : ∀ (σ τ : P1P1Chart) (i : Fin 3),
      f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ (f1ZCoordY i))
        (f1OfDrop 0 (f1DropQ0 fun q => (flatPhiPhase σ τ q).1 i)))
    (x : MPt) (σ τ : P1P1Chart) :
    f1ZEqOn (flatPhaseDom σ τ)
      (flatPhiOp σ τ (f1OfDrop 0 (f1DropQ0 fun q => flatSkyF x τ (q.1 1, q.1 2))))
      (f1OfDrop 0 (f1DropQ0 fun q => flatSkyF x τ ((flatPhiPhase σ τ q).1 1, (flatPhiPhase σ τ q).1 2))) := by
  have hPhiDom_oc := flatPhaseDom_open_conic σ τ
  have hP := flatPhaseDom_props σ τ
  have hPhi_Y := hPhiYAll σ τ
  have hLocPhi := hPhiShAll σ τ f1ConicSector (flatPhaseDom σ τ) flatConicSector_open_conic.1
    flatConicSector_open_conic.2 Set.Subset.rfl hPhiDom_oc.1 hPhiDom_oc.2 Set.Subset.rfl
    (fun q hq => (hP.2.2.2.1 hq).1)
  set c00 := rayKodModel (flatSpinConst τ.1) (flatSpinConst τ.2) x
  set c10 := rayKodModel (flatSpinDeriv τ.1) (flatSpinConst τ.2) x
  set c01 := rayKodModel (flatSpinConst τ.1) (flatSpinDeriv τ.2) x
  set c11 := rayKodModel (flatSpinDeriv τ.1) (flatSpinDeriv τ.2) x
  set Poly : F1ZSym := f1ZAdd (f1ZAdd (f1ZAdd (f1ZSmul c00 f1ZOne) (f1ZSmul c10 (f1ZCoordY 1)))
    (f1ZSmul c01 (f1ZCoordY 2))) (f1ZSmul c11 (f1ZProd 0 0 (f1ZCoordY 1) (f1ZCoordY 2)))
  have hPolyEq : f1ZEqOn f1ConicSector (f1OfDrop 0 (f1DropQ0 fun q => flatSkyF x τ (q.1 1, q.1 2))) Poly := by
    intro d q hq
    have hp := (flatSky_poly x τ (q.1 1, q.1 2)).1
    have h12 := h4b2_f1ZProd_coord_coord (U_Y := Set.univ) (f := fun u : F1Coord => u 1)
      flatConicSector_open_conic.1 (fun _ _ => trivial)
      (fun u _ => (f1Proj 1).analyticAt u) (g := fun u => u 2) d q hq
    dsimp only [Poly, f1ZAdd, f1ZSmul, f1ZCoordY]; rw [h12]
    simp only [f1OfDrop, f1DropQ0, f1ZOne, f1DropOne, hp]; split_ifs <;> simp [c00, c10, c01, c11]
  have hY1a := h4b2c_f1ZIsAnalytic_coordY hA flatConicSector_open_conic.1 flatConicSector_open_conic.2 1
  have hY2a := h4b2c_f1ZIsAnalytic_coordY hA flatConicSector_open_conic.1 flatConicSector_open_conic.2 2
  have hG1_eq : ∀ q ∈ flatPhaseDom σ τ, (flatPhiPhase σ τ q).1 1 = if σ.1 = τ.1 then q.1 1 else (q.1 1)⁻¹ := by
    intro q hq; rw [flatPhiPhase_eq σ τ hq]
    by_cases hs1 : σ.1 = τ.1 <;> by_cases hs2 : σ.2 = τ.2 <;>
      simp [hs1, hs2, flatPhi1Phase, flatPhi2Phase]
  have hG2_eq : ∀ q ∈ flatPhaseDom σ τ, (flatPhiPhase σ τ q).1 2 = if σ.2 = τ.2 then q.1 2 else (q.1 2)⁻¹ := by
    intro q hq; rw [flatPhiPhase_eq σ τ hq]
    by_cases hs1 : σ.1 = τ.1 <;> by_cases hs2 : σ.2 = τ.2 <;>
      simp [hs1, hs2, flatPhi1Phase, flatPhi2Phase]
  intro d q hq
  rw [hLocPhi.1 _ _ hPolyEq d q hq, hLocPhi.2.2.1 _ _ d q hq]; simp only [f1ZAdd]
  rw [hLocPhi.2.2.1 _ _ d q hq]; simp only [f1ZAdd]
  rw [hLocPhi.2.2.1 _ _ d q hq]; simp only [f1ZAdd]
  rw [hLocPhi.2.2.2.1 c00 _ d q hq, hLocPhi.2.2.2.1 c10 _ d q hq, hLocPhi.2.2.2.1 c01 _ d q hq,
    hLocPhi.2.2.2.1 c11 _ d q hq]
  simp only [f1ZSmul]
  rw [hLocPhi.2.1 d q hq, hPhi_Y 1 d q hq, hPhi_Y 2 d q hq, hLocPhi.2.2.2.2.2.1 0 0 _ _ hY1a hY2a d q hq]
  have hP12 := h4b2c_f1ZProd_congr hA hPhiDom_oc.1 0 0
    (P2 := f1OfDrop 0 (f1DropQ0 fun w => if σ.1 = τ.1 then w.1 1 else (w.1 1)⁻¹))
    (Q2 := f1OfDrop 0 (f1DropQ0 fun w => if σ.2 = τ.2 then w.1 2 else (w.1 2)⁻¹))
    (fun deg w hw => (hPhi_Y 1 deg w hw).trans (by simp only [f1OfDrop, f1DropQ0, hG1_eq w hw]))
    (fun deg w hw => (hPhi_Y 2 deg w hw).trans (by simp only [f1OfDrop, f1DropQ0, hG2_eq w hw])) d q hq
  rw [hP12]
  have hCC := h4b2_f1ZProd_coord_coord hPhiDom_oc.1
    (U_Y := {y : F1Coord | σ.1 = τ.1 ∨ y 1 ≠ 0})
    (f := fun y : F1Coord => if σ.1 = τ.1 then y 1 else (y 1)⁻¹)
    (fun w hw => hw.2.1.imp id (fun h h0 => by rw [h0, norm_zero] at h; linarith))
    (fun y hy => by
      by_cases hs1 : σ.1 = τ.1
      · simp only [hs1, ↓reduceIte]; exact (f1Proj 1).analyticAt y
      · simp only [hs1, ↓reduceIte]
        exact ((f1Proj 1).analyticAt y).inv (hy.resolve_left hs1))
    (g := fun y => if σ.2 = τ.2 then y 2 else (y 2)⁻¹) d q hq
  rw [hCC]
  have hp := (flatSky_poly x τ ((flatPhiPhase σ τ q).1 1, (flatPhiPhase σ τ q).1 2)).1
  simp only [f1OfDrop, f1DropQ0, f1ZOne, f1DropOne]
  rw [hp]
  simp only [hG1_eq q hq, hG2_eq q hq]
  split_ifs <;> simp [c00, c10, c01, c11]

private lemma flatStraightOp_inv_coord
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym)
    (hStSh : ∀ (x : MPt) (σ : P1P1Chart),
      f1IsSheafLocalOpMap f1ConicSector f1ConicSector (flatStraightOp x σ) (flatStraightPhase x σ))
    (hStY : ∀ (x : MPt) (σ : P1P1Chart) (i : Fin 3),
      f1ZEqOn f1ConicSector (flatStraightOp x σ (f1ZCoordY i))
        (f1OfDrop 0 (f1DropQ0 fun q => (flatStraightPhase x σ q).1 i)))
    (x : MPt) (σ τ : P1P1Chart)
    (a : Fin 3) (ha : a = 1 ∨ a = 2) (hnea : ∀ q ∈ flatPhaseDom σ τ, q.1 a ≠ 0) :
    f1ZEqOn (flatPhaseDom σ τ) (flatStraightOp x σ (f1OfDrop 0 (f1DropQ0 fun q => (q.1 a)⁻¹)))
      (f1OfDrop 0 (f1DropQ0 fun q => (q.1 a)⁻¹)) := by
  have hPhiDom_oc := flatPhaseDom_open_conic σ τ
  have hSt_s := And.intro (hStSh x σ) (hStY x σ)
  have hShSt : f1IsSheafLocalOpMap (flatPhaseDom σ τ) (flatPhaseDom σ τ)
      (flatStraightOp x σ) (flatStraightPhase x σ) :=
    fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hM =>
      hSt_s.1 U1 U2 hU1o hU1c (hU1s.trans fun _ h => h.1) hU2o hU2c (hU2s.trans fun _ h => h.1) hM
  exact h4b2c_sheafLocal_inv_coord hA hF1 (g := fun y => y a) a hPhiDom_oc.1 hPhiDom_oc.2
    hPhiDom_oc.1 hPhiDom_oc.2
    (fun q hq => by simpa [flatPhaseDom, flatStraightPhase, f1ConicSector] using hq) hShSt hnea
    (fun q _ => (f1Proj a).analyticAt q.1) hnea
    (fun d q hq => (hSt_s.2 a d q hq.1).trans (by
      rcases ha with rfl | rfl <;> simp [flatStraightPhase]))

private lemma flatStraightOp_comm_flatPhiOp_coordY
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym)
    (hStSh : ∀ (x : MPt) (σ : P1P1Chart),
      f1IsSheafLocalOpMap f1ConicSector f1ConicSector (flatStraightOp x σ) (flatStraightPhase x σ))
    (hStY : ∀ (x : MPt) (σ : P1P1Chart) (i : Fin 3),
      f1ZEqOn f1ConicSector (flatStraightOp x σ (f1ZCoordY i))
        (f1OfDrop 0 (f1DropQ0 fun q => (flatStraightPhase x σ q).1 i)))
    (flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym)
    (hPhiShAll : ∀ σ τ : P1P1Chart,
      f1IsSheafLocalOpMap f1ConicSector (flatPhaseDom σ τ) (flatPhiOp σ τ) (flatPhiPhase σ τ))
    (hPhiYAll : ∀ (σ τ : P1P1Chart) (i : Fin 3),
      f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ (f1ZCoordY i))
        (f1OfDrop 0 (f1DropQ0 fun q => (flatPhiPhase σ τ q).1 i)))
    (x : MPt) (σ τ : P1P1Chart) :
    ∀ i : Fin 3, f1ZEqOn (flatPhaseDom σ τ)
      (flatStraightOp x σ (flatPhiOp σ τ (f1ZCoordY i)))
      (flatPhiOp σ τ (flatStraightOp x τ (f1ZCoordY i))) := by
  have hPhiDom_oc := flatPhaseDom_open_conic σ τ
  have hP := flatPhaseDom_props σ τ
  have hPhComm := flatStraightPhase_comm_flatPhiPhase x σ τ
  have hSt_s := And.intro (hStSh x σ) (hStY x σ)
  have hSt_t := And.intro (hStSh x τ) (hStY x τ)
  have hPhi_Y := hPhiYAll σ τ
  have hLocSt_s := hSt_s.1 (flatPhaseDom σ τ) (flatPhaseDom σ τ) hPhiDom_oc.1 hPhiDom_oc.2
    (fun _ h => h.1) hPhiDom_oc.1 hPhiDom_oc.2 (fun _ h => h.1)
    (fun q hq => by simpa [flatPhaseDom, flatStraightPhase, f1ConicSector] using hq)
  have hLocPhi := hPhiShAll σ τ f1ConicSector (flatPhaseDom σ τ) flatConicSector_open_conic.1
    flatConicSector_open_conic.2 Set.Subset.rfl hPhiDom_oc.1 hPhiDom_oc.2 Set.Subset.rfl
    (fun q hq => (hP.2.2.2.1 hq).1)
  have hPhi_Sky := flatPhiOp_sky hA flatPhiOp hPhiShAll hPhiYAll x σ τ
  intro i
  fin_cases i
  · have hRHS : f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ (flatStraightOp x τ (f1ZCoordY 0)))
        (f1OfDrop 0 (f1DropQ0 fun q => (flatStraightPhase x τ (flatPhiPhase σ τ q)).1 0)) := by
      have hSt_t0 : f1ZEqOn f1ConicSector (flatStraightOp x τ (f1ZCoordY 0))
          (f1ZAdd (f1ZCoordY 0) (f1OfDrop 0 (f1DropQ0 fun q => flatSkyF x τ (q.1 1, q.1 2)))) :=
        fun d q hq => (hSt_t.2 0 d q hq).trans (by
          simp only [f1ZAdd, f1ZCoordY, f1OfDrop, f1DropQ0, flatStraightPhase]; split_ifs <;> simp)
      intro d q hq
      rw [hLocPhi.1 _ _ hSt_t0 d q hq, hLocPhi.2.2.1 _ _ d q hq]
      simp only [f1ZAdd]
      rw [hPhi_Y 0 d q hq, hPhi_Sky d q hq]
      simp only [f1OfDrop, f1DropQ0, flatStraightPhase]
      split_ifs <;> simp
    have hLHS : f1ZEqOn (flatPhaseDom σ τ) (flatStraightOp x σ (flatPhiOp σ τ (f1ZCoordY 0)))
        (f1OfDrop 0 (f1DropQ0 fun q => (flatPhiPhase σ τ (flatStraightPhase x σ q)).1 0)) := by
      set c1 : F1Coord → ℂ := fun y => if σ.1 = τ.1 then 1 else (y 1)⁻¹
      set c2 : F1Coord → ℂ := fun y => if σ.2 = τ.2 then 1 else (y 2)⁻¹
      have hc1_ana : ∀ q ∈ flatPhaseDom σ τ, AnalyticAt ℂ c1 q.1 := fun q hq => by
        by_cases hs1 : σ.1 = τ.1
        · simp only [c1, hs1, ↓reduceIte]; exact analyticAt_const
        · simp only [c1, hs1, ↓reduceIte]
          exact ((f1Proj 1).analyticAt q.1).inv (fun h => by
            dsimp only [f1Proj, ContinuousLinearMap.proj_apply] at h
            have := (hq.2.1.resolve_left hs1).1; rw [h, norm_zero] at this; linarith)
      have hc2_ana : ∀ q ∈ flatPhaseDom σ τ, AnalyticAt ℂ c2 q.1 := fun q hq => by
        by_cases hs2 : σ.2 = τ.2
        · simp only [c2, hs2, ↓reduceIte]; exact analyticAt_const
        · simp only [c2, hs2, ↓reduceIte]
          exact ((f1Proj 2).analyticAt q.1).inv (fun h => by
            dsimp only [f1Proj, ContinuousLinearMap.proj_apply] at h
            have := (hq.2.2.resolve_left hs2).1; rw [h, norm_zero] at this; linarith)
      have hC1_sym := h4b2c_f1ZIsAnalytic_coord0 hPhiDom_oc.1 hPhiDom_oc.2 hc1_ana
      have hC2_sym := h4b2c_f1ZIsAnalytic_coord0 hPhiDom_oc.1 hPhiDom_oc.2 hc2_ana
      have hY0_sym := h4b2c_f1ZIsAnalytic_coordY hA hPhiDom_oc.1 hPhiDom_oc.2 0
      have hSt_c1 : f1ZEqOn (flatPhaseDom σ τ)
          (flatStraightOp x σ (f1OfDrop 0 (f1DropQ0 fun q => c1 q.1)))
          (f1OfDrop 0 (f1DropQ0 fun q => c1 q.1)) := by
        by_cases hs1 : σ.1 = τ.1
        · intro d q hq
          have h1' : (f1OfDrop 0 (f1DropQ0 fun w => c1 w.1)) = f1ZOne := by
            funext deg y p; simp only [c1, hs1, ↓reduceIte, f1OfDrop, f1DropQ0, f1ZOne, f1DropOne]
          rw [h1']; exact hLocSt_s.2.1 d q hq
        · simpa [c1, hs1] using flatStraightOp_inv_coord hA hF1 flatStraightOp hStSh hStY x σ τ 1 (Or.inl rfl) (fun q hq h => by
            have := (hq.2.1.resolve_left hs1).1; rw [h, norm_zero] at this; linarith)
      have hSt_c2 : f1ZEqOn (flatPhaseDom σ τ)
          (flatStraightOp x σ (f1OfDrop 0 (f1DropQ0 fun q => c2 q.1)))
          (f1OfDrop 0 (f1DropQ0 fun q => c2 q.1)) := by
        by_cases hs2 : σ.2 = τ.2
        · intro d q hq
          have h1' : (f1OfDrop 0 (f1DropQ0 fun w => c2 w.1)) = f1ZOne := by
            funext deg y p; simp only [c2, hs2, ↓reduceIte, f1OfDrop, f1DropQ0, f1ZOne, f1DropOne]
          rw [h1']; exact hLocSt_s.2.1 d q hq
        · simpa [c2, hs2] using flatStraightOp_inv_coord hA hF1 flatStraightOp hStSh hStY x σ τ 2 (Or.inr rfl) (fun q hq h => by
            have := (hq.2.2.resolve_left hs2).1; rw [h, norm_zero] at this; linarith)
      have hPhi0_prod : f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ (f1ZCoordY 0))
          (f1ZProd 0 0 (f1ZProd 0 0 (f1ZCoordY 0) (f1OfDrop 0 (f1DropQ0 fun q => c1 q.1)))
            (f1OfDrop 0 (f1DropQ0 fun q => c2 q.1))) := by
        intro d q hq
        have h1' := h4b2_f1ZProd_coord_coord (U_Y := Set.univ) (f := fun y : F1Coord => y 0)
          hPhiDom_oc.1 (fun _ _ => trivial) (fun z _ => (f1Proj 0).analyticAt z) (g := c1)
        have h2' := h4b2c_f1ZProd_congr hA hPhiDom_oc.1 0 0
          (Q1 := f1OfDrop 0 (f1DropQ0 fun q => c2 q.1))
          (Q2 := f1OfDrop 0 (f1DropQ0 fun q => c2 q.1)) h1' (fun _ _ _ => rfl) d q hq
        have h3' := h4b2_f1ZProd_coord_coord hPhiDom_oc.1
          (U_Y := {y | AnalyticAt ℂ c1 y}) (f := fun y : F1Coord => y 0 * c1 y)
          (fun w hw => hc1_ana w hw)
          (fun y hy => ((f1Proj 0).analyticAt y).mul hy) (g := c2) d q hq
        refine (hPhi_Y 0 d q hq).trans (Eq.trans ?_ (h2'.trans h3').symm)
        simp only [f1OfDrop, f1DropQ0]
        split_ifs
        · rw [flatPhiPhase_eq σ τ hq]
          by_cases hs1 : σ.1 = τ.1 <;> by_cases hs2 : σ.2 = τ.2 <;>
            simp [hs1, hs2, c1, c2, flatPhi1Phase, flatPhi2Phase, div_eq_mul_inv]
        · rfl
        · rfl
      intro d q hq
      have hP01_a : f1ZIsAnalytic 0 (flatPhaseDom σ τ)
          (f1ZProd 0 0 (f1ZCoordY 0) (f1OfDrop 0 (f1DropQ0 fun w => c1 w.1))) :=
        h4b2c_f1ZIsAnalytic_prod hA hY0_sym hC1_sym
      rw [hLocSt_s.1 _ _ hPhi0_prod d q hq, hLocSt_s.2.2.2.2.2.1 0 0 _ _ hP01_a hC2_sym d q hq]
      have hInner : f1ZEqOn (flatPhaseDom σ τ)
          (flatStraightOp x σ (f1ZProd 0 0 (f1ZCoordY 0) (f1OfDrop 0 (f1DropQ0 fun w => c1 w.1))))
          (f1OfDrop 0 (f1DropQ0 fun w => (w.1 0 + flatSkyF x σ (w.1 1, w.1 2)) * c1 w.1)) := by
        intro deg w hw
        rw [hLocSt_s.2.2.2.2.2.1 0 0 _ _ hY0_sym hC1_sym deg w hw]
        have h1' := h4b2c_f1ZProd_congr hA hPhiDom_oc.1 0 0
          (fun deg' u hu => hSt_s.2 0 deg' u hu.1) hSt_c1 deg w hw
        rw [h1']
        have h2' := h4b2_f1ZProd_coord_coord (U_Y := Set.univ)
          (f := fun y : F1Coord => y 0 + flatSkyF x σ (y 1, y 2))
          hPhiDom_oc.1 (fun _ _ => trivial)
          (fun z _ => ((f1Proj 0).analyticAt z).add (flatSky_analyticOnNhd x σ z trivial)) (g := c1) deg w hw
        simpa only [flatStraightPhase, Matrix.cons_val_zero] using h2'
      rw [h4b2c_f1ZProd_congr hA hPhiDom_oc.1 0 0 hInner hSt_c2 d q hq]
      have hOuter := h4b2_f1ZProd_coord_coord hPhiDom_oc.1 (U_Y := {y | AnalyticAt ℂ c1 y})
        (f := fun y : F1Coord => (y 0 + flatSkyF x σ (y 1, y 2)) * c1 y)
        (fun w hw => hc1_ana w hw)
        (fun z hz => (((f1Proj 0).analyticAt z).add
          (flatSky_analyticOnNhd x σ z trivial)).mul hz) (g := c2) d q hq
      rw [hOuter]
      have hStDom : flatStraightPhase x σ q ∈ flatPhaseDom σ τ := by
        simpa [flatPhaseDom, flatStraightPhase, f1ConicSector] using hq
      simp only [f1OfDrop, f1DropQ0]
      split_ifs
      · rw [flatPhiPhase_eq σ τ hStDom]
        by_cases hs1 : σ.1 = τ.1 <;> by_cases hs2 : σ.2 = τ.2 <;>
          simp [hs1, hs2, c1, c2, flatPhi1Phase, flatPhi2Phase, flatStraightPhase, div_eq_mul_inv]
      · rfl
      · rfl
    intro d q hq
    change flatStraightOp x σ (flatPhiOp σ τ (f1ZCoordY 0)) d q.1 q.2 =
      flatPhiOp σ τ (flatStraightOp x τ (f1ZCoordY 0)) d q.1 q.2
    rw [hLHS d q hq, hRHS d q hq]
    simp only [f1OfDrop, f1DropQ0, hPhComm q hq]
  · intro d q hq
    have hR := (hLocPhi.1 _ _ (fun deg w hw => by simpa [flatStraightPhase, f1ZCoordY] using hSt_t.2 1 deg w hw)
      d q hq).trans (hPhi_Y 1 d q hq)
    have hL : flatStraightOp x σ (flatPhiOp σ τ (f1ZCoordY 1)) d q.1 q.2 =
        (f1OfDrop 0 (f1DropQ0 fun w => (flatPhiPhase σ τ w).1 1)) d q.1 q.2 := by
      by_cases hs1 : σ.1 = τ.1
      · have hE : f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ (f1ZCoordY 1)) (f1ZCoordY 1) := fun deg w hw =>
          (hPhi_Y 1 deg w hw).trans (by
            simp only [f1OfDrop, f1DropQ0, f1ZCoordY]; rw [flatPhiPhase_eq σ τ hw]
            by_cases hs2 : σ.2 = τ.2 <;> simp [hs1, hs2, flatPhi2Phase])
        exact (hLocSt_s.1 _ _ hE d q hq).trans ((hSt_s.2 1 d q hq.1).trans (by
          simp only [f1OfDrop, f1DropQ0]; rw [flatPhiPhase_eq σ τ hq]
          by_cases hs2 : σ.2 = τ.2 <;> simp [hs1, hs2, flatPhi2Phase, flatStraightPhase]))
      · have hE : f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ (f1ZCoordY 1))
            (f1OfDrop 0 (f1DropQ0 fun w => (w.1 1)⁻¹)) := fun deg w hw =>
          (hPhi_Y 1 deg w hw).trans (by
            simp only [f1OfDrop, f1DropQ0]; rw [flatPhiPhase_eq σ τ hw]
            by_cases hs2 : σ.2 = τ.2 <;> simp [hs1, hs2, flatPhi1Phase, flatPhi2Phase])
        exact (hLocSt_s.1 _ _ hE d q hq).trans ((flatStraightOp_inv_coord hA hF1 flatStraightOp hStSh hStY x σ τ 1 (Or.inl rfl)
          (fun w hw h => by have := (hw.2.1.resolve_left hs1).1; rw [h, norm_zero] at this; linarith) d q hq).trans (by
          simp only [f1OfDrop, f1DropQ0]; rw [flatPhiPhase_eq σ τ hq]
          by_cases hs2 : σ.2 = τ.2 <;> simp [hs1, hs2, flatPhi1Phase, flatPhi2Phase]))
    exact hL.trans hR.symm
  · intro d q hq
    have hR := (hLocPhi.1 _ _ (fun deg w hw => by simpa [flatStraightPhase, f1ZCoordY] using hSt_t.2 2 deg w hw)
      d q hq).trans (hPhi_Y 2 d q hq)
    have hL : flatStraightOp x σ (flatPhiOp σ τ (f1ZCoordY 2)) d q.1 q.2 =
        (f1OfDrop 0 (f1DropQ0 fun w => (flatPhiPhase σ τ w).1 2)) d q.1 q.2 := by
      by_cases hs2 : σ.2 = τ.2
      · have hE : f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ (f1ZCoordY 2)) (f1ZCoordY 2) := fun deg w hw =>
          (hPhi_Y 2 deg w hw).trans (by
            simp only [f1OfDrop, f1DropQ0, f1ZCoordY]; rw [flatPhiPhase_eq σ τ hw]
            by_cases hs1 : σ.1 = τ.1 <;> simp [hs1, hs2, flatPhi1Phase])
        exact (hLocSt_s.1 _ _ hE d q hq).trans ((hSt_s.2 2 d q hq.1).trans (by
          simp only [f1OfDrop, f1DropQ0]; rw [flatPhiPhase_eq σ τ hq]
          by_cases hs1 : σ.1 = τ.1 <;> simp [hs1, hs2, flatPhi1Phase, flatStraightPhase]))
      · have hE : f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ (f1ZCoordY 2))
            (f1OfDrop 0 (f1DropQ0 fun w => (w.1 2)⁻¹)) := fun deg w hw =>
          (hPhi_Y 2 deg w hw).trans (by
            simp only [f1OfDrop, f1DropQ0]; rw [flatPhiPhase_eq σ τ hw]
            by_cases hs1 : σ.1 = τ.1 <;> simp [hs1, hs2, flatPhi1Phase, flatPhi2Phase])
        exact (hLocSt_s.1 _ _ hE d q hq).trans ((flatStraightOp_inv_coord hA hF1 flatStraightOp hStSh hStY x σ τ 2 (Or.inr rfl)
          (fun w hw h => by have := (hw.2.2.resolve_left hs2).1; rw [h, norm_zero] at this; linarith) d q hq).trans (by
          simp only [f1OfDrop, f1DropQ0]; rw [flatPhiPhase_eq σ τ hq]
          by_cases hs1 : σ.1 = τ.1 <;> simp [hs1, hs2, flatPhi1Phase, flatPhi2Phase]))
    exact hL.trans hR.symm

private lemma flatPhiPhase_self (σ : P1P1Chart) {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    flatPhiPhase σ σ q = q := by
  rw [flatPhiPhase_eq σ σ ⟨hq, Or.inl rfl, Or.inl rfl⟩]
  simp only [↓reduceIte, id_eq]

private lemma flatStraightPhase_mem_flatPhaseDom (x : MPt) (σ τ υ : P1P1Chart) {q : F1PhasePt}
    (hq : q ∈ flatPhaseDom τ υ) : flatStraightPhase x σ q ∈ flatPhaseDom τ υ := by
  simpa [flatPhaseDom, flatStraightPhase, f1ConicSector] using hq

/-- Proof of Appendix H.4 Block B2c3 (`T_h_4b2c3_flat_straight_group_v1`). -/
theorem S_h_4b2c3_flat_straight_group_v1_v1
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1) :
    T_h_4b2c3_flat_straight_group_v1 := by
  refine ⟨flatConicSector_open_conic, flatPhaseDom_open_conic,
    fun σ τ => ?_,
    fun x y σ => ?_,
    fun x σ τ q hq => flatStraightPhase_comm_flatPhiPhase x σ τ q hq,
    fun flatStraightOp hStSh hStY =>
      ⟨flatStraightOp_zero hA flatStraightOp hStSh hStY,
       flatStraightOp_neg_cancel hA flatStraightOp hStSh hStY,
       flatStraightOp_add hA flatStraightOp hStSh hStY⟩,
    fun flatStraightOp hStSh hStY flatPhiOp hPhiShAll hPhiYAll x σ τ =>
      flatStraightOp_comm_flatPhiOp_coordY hA hF1 flatStraightOp hStSh hStY flatPhiOp hPhiShAll hPhiYAll x σ τ⟩
  · rcases flatPhaseDom_props σ τ with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6, fun q hq => flatPhiPhase_self σ hq⟩
  · rcases flatStraightPhase_props x y σ with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6, fun τ υ q hq => flatStraightPhase_mem_flatPhaseDom x σ τ υ hq⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
