module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normal_ideal_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_flat_normal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_jet_vanishing_factor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Proof of Block I-D Helper Card (`T_5_9_normal_ideal_jet_calculus_v1`)

Proves all 7 clauses of the multivariable normal-ideal and jet-calculus toolkit:
1. `k5LocIdeal` ↔ vanishing of iterated `S`-partial derivatives via complex 1D division
   (`T_6_2_jet_vanishing_factor` at `N = 0`), Schwarz symmetry (`isSymmSndFDerivAt_of_omega`),
   and induction on `(m, T ⊆ S)`.
2. Locally uniform holomorphic series preservation via `T_holo_series_differentiable`,
   `T_holo_osgood`, and `T_holo_series_fderiv` combined with (1).
3. General `ft13NormalPart` vanishing for `m < d` via radial scaling `t ↦ ft13FlatPt υ q' (t • y)`
   and elementary power-series vanishing.
4. Homogeneous polynomial evaluation via monomial expansion over `Finsupp.finite_of_degree_eq`.
5. Exponent monotonicity by induction on `n - m`.
6. Multilinear basis evaluation of `iteratedFDeriv` via `iteratedFDeriv_succ_apply_left`.
7. Vanishing of full `iteratedFDeriv ℂ m f x` (`m ≤ k`) on `{x_S = 0}` from (6) and multilinear
   basis expansion.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Amplitude Metric Set Filter
open scoped Topology BigOperators

/-! ## Basic ideal helpers and monotonicity -/

private theorem p59_ideal_mono (hId : T_5_ideal_calculus)
    {d : ℕ} {S : Finset (Fin d)} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {m n : ℕ} (hmn : m ≤ n) {f : (Fin d → ℂ) → ℂ} (hf : f ∈ k5LocIdeal S U n) :
    f ∈ k5LocIdeal S U m := by
  obtain ⟨_, down, _⟩ := hId d S U hU
  induction hmn with
  | refl => exact hf
  | step _ ih => exact ih (down _ f hf)

private theorem p59_ideal_analytic (hId : T_5_ideal_calculus)
    {d : ℕ} {S : Finset (Fin d)} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {m : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : f ∈ k5LocIdeal S U m) :
    AnalyticOnNhd ℂ f U :=
  ((hId d S U hU).1 f).1 (p59_ideal_mono hId hU (Nat.zero_le m) hf)

private theorem p59_ideal_zero
    {d : ℕ} {S : Finset (Fin d)} {U : Set (Fin d → ℂ)} (hU : IsOpen U) (m : ℕ) :
    (fun _ : Fin d → ℂ => (0 : ℂ)) ∈ k5LocIdeal S U m := by
  intro x hx
  refine ⟨U, hU, hx, Subset.rfl, ?_⟩
  induction m with
  | zero => exact analyticOnNhd_const
  | succ k ih =>
    exact ⟨fun _ _ => 0, fun _ _ => ih, fun _ _ => by simp⟩

/-! ## Coordinate partial derivative calculus on analytic functions -/

private theorem p59_k5PD_analytic (hId : T_5_ideal_calculus)
    {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) (j : Fin d) :
    AnalyticOnNhd ℂ (k5PD j f) U :=
  (hId d ∅ U hU).2.2.2.2.2.2.1 f j hf

private theorem p59_foldr_k5PD_analytic (hId : T_5_ideal_calculus)
    {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) (l : List (Fin d)) :
    AnalyticOnNhd ℂ (l.foldr k5PD f) U := by
  induction l with
  | nil => exact hf
  | cons j rest ih => exact p59_k5PD_analytic hId hU ih j

private theorem p59_k5PD_congr {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {f g : (Fin d → ℂ) → ℂ} (hfg : EqOn f g U) (j : Fin d) :
    EqOn (k5PD j f) (k5PD j g) U := by
  intro x hx
  unfold k5PD
  rw [(hfg.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]

private theorem p59_foldr_k5PD_congr {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {f g : (Fin d → ℂ) → ℂ} (hfg : EqOn f g U) (l : List (Fin d)) :
    EqOn (l.foldr k5PD f) (l.foldr k5PD g) U := by
  induction l with
  | nil => exact hfg
  | cons j rest ih => exact p59_k5PD_congr hU ih j

private theorem p59_k5PD_add {d : ℕ} {U : Set (Fin d → ℂ)}
    {f g : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (j : Fin d) {x : Fin d → ℂ} (hx : x ∈ U) :
    k5PD j (fun y => f y + g y) x = k5PD j f x + k5PD j g x := by
  unfold k5PD
  rw [fderiv_fun_add (hf x hx).differentiableAt (hg x hx).differentiableAt]
  rfl

private theorem p59_k5PD_sub {d : ℕ} {U : Set (Fin d → ℂ)}
    {f g : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (j : Fin d) {x : Fin d → ℂ} (hx : x ∈ U) :
    k5PD j (fun y => f y - g y) x = k5PD j f x - k5PD j g x := by
  unfold k5PD
  rw [fderiv_fun_sub (hf x hx).differentiableAt (hg x hx).differentiableAt]
  rfl

private theorem p59_foldr_k5PD_sub (hId : T_5_ideal_calculus)
    {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {f g : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (l : List (Fin d)) :
    EqOn (l.foldr k5PD (fun y => f y - g y)) (fun y => l.foldr k5PD f y - l.foldr k5PD g y) U := by
  induction l with
  | nil => intro x _; rfl
  | cons j rest ih =>
    intro x hx
    change k5PD j (rest.foldr k5PD (fun y => f y - g y)) x =
      k5PD j (rest.foldr k5PD f) x - k5PD j (rest.foldr k5PD g) x
    rw [p59_k5PD_congr hU ih j hx]
    exact p59_k5PD_sub (p59_foldr_k5PD_analytic hId hU hf rest)
      (p59_foldr_k5PD_analytic hId hU hg rest) j hx

private theorem p59_k5PD_comm {d : ℕ} {U : Set (Fin d → ℂ)}
    {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) (a b : Fin d)
    {x : Fin d → ℂ} (hx : x ∈ U) :
    k5PD a (k5PD b f) x = k5PD b (k5PD a f) x := by
  have h1 : ∀ (p q : Fin d), k5PD p (k5PD q f) x =
      fderiv ℂ (fderiv ℂ f) x (Pi.single p 1) (Pi.single q 1) := by
    intro p q
    have hfd : DifferentiableAt ℂ (fderiv ℂ f) x :=
      (hf x hx).fderiv.differentiableAt
    have hcomp := (ContinuousLinearMap.apply ℂ ℂ (Pi.single q (1 : ℂ))).hasFDerivAt.comp x
      hfd.hasFDerivAt
    exact congrArg (fun L : (Fin d → ℂ) →L[ℂ] ℂ => L (Pi.single p 1)) hcomp.fderiv
  rw [h1 a b, h1 b a]
  exact (hf x hx).contDiffAt.isSymmSndFDerivAt_of_omega (Pi.single a 1) (Pi.single b 1)

private theorem p59_k5PD_mul_coord {d : ℕ} {U : Set (Fin d → ℂ)}
    {q : (Fin d → ℂ) → ℂ} (hq : AnalyticOnNhd ℂ q U) (i j : Fin d)
    {x : Fin d → ℂ} (hx : x ∈ U) :
    k5PD j (fun y => y i * q y) x =
      (if j = i then q x else 0) + x i * k5PD j q x := by
  unfold k5PD
  have hxi : HasFDerivAt (fun y : Fin d → ℂ => y i)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i) x :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).hasFDerivAt
  have hprod := hxi.fun_mul (hq x hx).differentiableAt.hasFDerivAt
  have hv := congrArg (fun L : (Fin d → ℂ) →L[ℂ] ℂ => L (Pi.single (M := fun _ : Fin d => ℂ) j 1))
    hprod.fderiv
  have hv' : fderiv ℂ (fun y => y i * q y) x (Pi.single (M := fun _ : Fin d => ℂ) j 1) =
      x i * fderiv ℂ q x (Pi.single (M := fun _ : Fin d => ℂ) j 1) +
        q x * (Pi.single (M := fun _ : Fin d => ℂ) j (1 : ℂ) i) := by
    simpa only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] using hv
  rw [hv', add_comm]
  congr 1
  by_cases hji : j = i
  · subst hji; simp [Pi.single_eq_same]
  · simp [hji]

private theorem p59_k5PD_const_mul {d : ℕ} {U : Set (Fin d → ℂ)}
    {q : (Fin d → ℂ) → ℂ} (hq : AnalyticOnNhd ℂ q U) (c : ℂ) (j : Fin d)
    {x : Fin d → ℂ} (hx : x ∈ U) :
    k5PD j (fun y => c * q y) x = c * k5PD j q x := by
  unfold k5PD
  rw [fderiv_const_mul (hq x hx).differentiableAt]
  rfl

private theorem p59_k5PD_foldr_erase (hId : T_5_ideal_calculus)
    {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {q : (Fin d → ℂ) → ℂ} (hq : AnalyticOnNhd ℂ q U) (i : Fin d)
    (l : List (Fin d)) (hi : i ∈ l) :
    EqOn (k5PD i ((l.erase i).foldr k5PD q)) (l.foldr k5PD q) U := by
  induction l with
  | nil => simp at hi
  | cons a rest ih =>
    by_cases hai : a = i
    · subst hai
      intro x _
      simp [List.erase_cons_head]
    · have hi' : i ∈ rest := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
      have her : (a :: rest).erase i = a :: rest.erase i :=
        List.erase_cons_tail (by simp [hai])
      rw [her]
      intro x hx
      change k5PD i (k5PD a ((rest.erase i).foldr k5PD q)) x = k5PD a (rest.foldr k5PD q) x
      rw [p59_k5PD_comm (p59_foldr_k5PD_analytic hId hU hq (rest.erase i)) i a hx]
      exact p59_k5PD_congr hU (ih hi') a hx

private theorem p59_foldr_k5PD_mul_coord (hId : T_5_ideal_calculus)
    {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {q : (Fin d → ℂ) → ℂ} (hq : AnalyticOnNhd ℂ q U) (i : Fin d) (l : List (Fin d)) :
    EqOn (l.foldr k5PD (fun y => y i * q y))
      (fun y => y i * l.foldr k5PD q y + (l.count i : ℂ) * (l.erase i).foldr k5PD q y) U := by
  induction l with
  | nil =>
    intro x _
    simp
  | cons j rest ih =>
    intro x hx
    change k5PD j (rest.foldr k5PD (fun y => y i * q y)) x = _
    rw [p59_k5PD_congr hU ih j hx]
    have hq1 : AnalyticOnNhd ℂ (rest.foldr k5PD q) U :=
      p59_foldr_k5PD_analytic hId hU hq rest
    have hq2 : AnalyticOnNhd ℂ ((rest.erase i).foldr k5PD q) U :=
      p59_foldr_k5PD_analytic hId hU hq (rest.erase i)
    have hmulA : AnalyticOnNhd ℂ (fun y => y i * rest.foldr k5PD q y) U :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).analyticOnNhd U).mul hq1
    have hcmul : AnalyticOnNhd ℂ (fun y => (rest.count i : ℂ) * (rest.erase i).foldr k5PD q y) U :=
      analyticOnNhd_const.mul hq2
    rw [p59_k5PD_add hmulA hcmul j hx, p59_k5PD_mul_coord hq1 i j hx,
      p59_k5PD_const_mul hq2 _ j hx]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, List.count_cons_self, Nat.cast_add, Nat.cast_one,
        List.erase_cons_head]
      by_cases hir : j ∈ rest
      · rw [p59_k5PD_foldr_erase hId hU hq j rest hir hx]
        change rest.foldr k5PD q x + x j * k5PD j (rest.foldr k5PD q) x +
            (rest.count j : ℂ) * rest.foldr k5PD q x =
          x j * k5PD j (rest.foldr k5PD q) x + ((rest.count j : ℂ) + 1) * rest.foldr k5PD q x
        ring
      · have hc0 : rest.count j = 0 := List.count_eq_zero.mpr hir
        rw [hc0]
        change rest.foldr k5PD q x + x j * k5PD j (rest.foldr k5PD q) x +
            ((0 : ℕ) : ℂ) * _ =
          x j * k5PD j (rest.foldr k5PD q) x + (((0 : ℕ) : ℂ) + 1) * rest.foldr k5PD q x
        simp [add_comm]
    · have hcnt : (j :: rest).count i = rest.count i := by
        rw [List.count_cons]; simp [hji]
      have her : (j :: rest).erase i = j :: rest.erase i :=
        List.erase_cons_tail (by simp [hji])
      simp only [hji, ↓reduceIte, zero_add, hcnt, her]
      rfl

/-! ## Coordinate slice `Function.update · i 0` and its partial derivatives -/

private theorem p59_update_zero_clm {d : ℕ} (i : Fin d) :
    ∃ L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), ∀ y : Fin d → ℂ, L y = Function.update y i 0 := by
  let e : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun y => Function.update y i 0
      map_add' := fun x y => by
        funext k; by_cases hk : k = i <;> simp [Function.update, hk]
      map_smul' := fun c x => by
        funext k; by_cases hk : k = i <;> simp [Function.update, hk] }
  exact ⟨e.toContinuousLinearMap, fun _ => rfl⟩

private theorem p59_k5PD_update_zero {d : ℕ} {U : Set (Fin d → ℂ)}
    {g : (Fin d → ℂ) → ℂ} (hg : AnalyticOnNhd ℂ g U) (i j : Fin d)
    {x : Fin d → ℂ} (hx : Function.update x i 0 ∈ U) :
    k5PD j (fun y => g (Function.update y i 0)) x =
      if j = i then 0 else k5PD j g (Function.update x i 0) := by
  obtain ⟨L, hL⟩ := p59_update_zero_clm i
  have hcomp : HasFDerivAt (fun y => g (L y)) ((fderiv ℂ g (L x)).comp L) x :=
    (hg (L x) (by simpa [hL] using hx)).differentiableAt.hasFDerivAt.comp x L.hasFDerivAt
  have heq : (fun y => g (Function.update y i 0)) = fun y => g (L y) := funext fun y => by rw [hL]
  rw [heq]
  unfold k5PD
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hL x, hL (Pi.single (M := fun _ : Fin d => ℂ) j 1)]
  by_cases hji : j = i
  · subst hji
    have h0 : Function.update (Pi.single (M := fun _ : Fin d => ℂ) j (1 : ℂ)) j 0 = 0 := by
      funext k; by_cases hk : k = j <;> simp [Function.update, hk, Pi.single_eq_of_ne]
    rw [h0, map_zero, ite_eq_left rfl]
  · have h1 : Function.update (Pi.single (M := fun _ : Fin d => ℂ) j (1 : ℂ)) i 0 =
        Pi.single (M := fun _ : Fin d => ℂ) j 1 := by
      funext k
      by_cases hki : k = i
      · subst hki; simp [Function.update, Pi.single_eq_of_ne (Ne.symm hji)]
      · simp [Function.update, hki]
    rw [h1, ite_eq_right hji]

private theorem p59_foldr_k5PD_update_zero (hId : T_5_ideal_calculus)
    {d : ℕ} {U W : Set (Fin d → ℂ)} (hU : IsOpen U) (hW : IsOpen W)
    {i : Fin d} (hmap : MapsTo (fun y : Fin d → ℂ => Function.update y i 0) W U)
    {g : (Fin d → ℂ) → ℂ} (hg : AnalyticOnNhd ℂ g U) (l : List (Fin d)) :
    EqOn (l.foldr k5PD (fun y => g (Function.update y i 0)))
      (fun y => if i ∈ l then 0 else l.foldr k5PD g (Function.update y i 0)) W := by
  induction l with
  | nil => intro x _; simp
  | cons j rest ih =>
    intro x hx
    change k5PD j (rest.foldr k5PD (fun y => g (Function.update y i 0))) x = _
    rw [p59_k5PD_congr hW ih j hx]
    by_cases hir : i ∈ rest
    · have hc0 : EqOn (fun y => if i ∈ rest then (0 : ℂ) else rest.foldr k5PD g (Function.update y i 0))
          (fun _ => 0) W := fun _ _ => ite_eq_left hir
      rw [p59_k5PD_congr hW hc0 j hx]
      simp [k5PD, hir]
    · have hc1 : EqOn (fun y => if i ∈ rest then (0 : ℂ) else rest.foldr k5PD g (Function.update y i 0))
          (fun y => rest.foldr k5PD g (Function.update y i 0)) W := fun _ _ => ite_eq_right hir
      rw [p59_k5PD_congr hW hc1 j hx,
        p59_k5PD_update_zero (p59_foldr_k5PD_analytic hId hU hg rest) i j (hmap hx)]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, hir, Ne.symm hji]

/-! ## Clause (1): Hadamard characterization of `k5LocIdeal` -/

private theorem p59_ideal_foldr_mem (hId : T_5_ideal_calculus)
    {d : ℕ} {S : Finset (Fin d)} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    (l : List (Fin d)) :
    ∀ (m : ℕ) (f : (Fin d → ℂ) → ℂ),
      f ∈ k5LocIdeal S U (m + l.length) → l.foldr k5PD f ∈ k5LocIdeal S U m := by
  obtain ⟨_, _, _, _, _, _, _, diffN, _⟩ := hId d S U hU
  induction l with
  | nil => intro m f hf; simpa using hf
  | cons j rest ih =>
    intro m f hf
    have hf' : f ∈ k5LocIdeal S U ((m + 1) + rest.length) := by
      have : (m + 1) + rest.length = m + (j :: rest).length := by simp; omega
      rwa [this]
    exact diffN m (rest.foldr k5PD f) j (ih (m + 1) f hf')

private theorem p59_ideal_to_vanish (hId : T_5_ideal_calculus)
    {d : ℕ} {S : Finset (Fin d)} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {m : ℕ} {f : (Fin d → ℂ) → ℂ} (hf : f ∈ k5LocIdeal S U m)
    {x : Fin d → ℂ} (hx : x ∈ U) (hxS : ∀ i ∈ S, x i = 0)
    (l : List (Fin d)) (hl : l.length < m) :
    l.foldr k5PD f x = 0 := by
  have hm : (m - l.length) + l.length = m := Nat.sub_add_cancel hl.le
  have h1 : l.foldr k5PD f ∈ k5LocIdeal S U (m - l.length) :=
    p59_ideal_foldr_mem hId hU l (m - l.length) f (hm.symm ▸ hf)
  have h2 : l.foldr k5PD f ∈ k5LocIdeal S U 1 :=
    p59_ideal_mono hId hU (by omega : 1 ≤ m - l.length) h1
  exact (hId d S U hU).2.2.2.2.2.1 0 (l.foldr k5PD f) h2 x hx hxS

/-- 1D complex division along coordinate `i` around a point `x₀` with `x₀ i = 0`, using
`T_6_2_jet_vanishing_factor` at `N = 0`. -/
private theorem p59_coord_divide (hVan : T_6_2_jet_vanishing_factor)
    (hJTrunc : T_6_jet_coeff_trunc_formula) (hJBasic : T_5_jet_coeff_basic)
    {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {x₀ : Fin d → ℂ} (hx₀ : x₀ ∈ U) {i : Fin d} (hxi : x₀ i = 0) :
    ∃ (r : ℝ) (q : (Fin d → ℂ) → ℂ),
      0 < r ∧ ball x₀ r ⊆ U ∧ AnalyticOnNhd ℂ q (ball x₀ r) ∧
      ∀ y ∈ ball x₀ r, f y - f (Function.update y i 0) = y i * q y := by
  obtain ⟨L, hL⟩ := p59_update_zero_clm i
  let F : ℂ × (Fin d → ℂ) → ℂ := fun p =>
    f (Function.update (x₀ + p.2) i p.1) - f (Function.update (x₀ + p.2) i 0)
  have hmapA : AnalyticAt ℂ (fun p : ℂ × (Fin d → ℂ) => Function.update (x₀ + p.2) i p.1) (0, 0) := by
    have heq : (fun p : ℂ × (Fin d → ℂ) => Function.update (x₀ + p.2) i p.1) =
        fun p => L (x₀ + p.2) + p.1 • Pi.single (M := fun _ : Fin d => ℂ) i (1 : ℂ) := by
      funext p; funext k
      rw [Pi.add_apply, Pi.smul_apply, hL]
      by_cases hk : k = i
      · subst hk; simp [Function.update, Pi.single_eq_same]
      · simp [Function.update, hk]
    rw [heq]
    exact (L.analyticAt _ |>.comp (analyticAt_const.add analyticAt_snd)).add
      (analyticAt_fst.smul analyticAt_const)
  have hmap0 : AnalyticAt ℂ (fun p : ℂ × (Fin d → ℂ) => Function.update (x₀ + p.2) i 0) (0, 0) := by
    have heq : (fun p : ℂ × (Fin d → ℂ) => Function.update (x₀ + p.2) i 0) =
        fun p => L (x₀ + p.2) := funext fun p => (hL _).symm
    rw [heq]
    exact L.analyticAt _ |>.comp (analyticAt_const.add analyticAt_snd)
  have hval0 : Function.update x₀ i 0 = x₀ := Function.update_eq_self_iff.mpr hxi.symm
  have hFA : AnalyticAt ℂ F (0, 0) := by
    have h1 : AnalyticAt ℂ (fun p : ℂ × (Fin d → ℂ) => f (Function.update (x₀ + p.2) i p.1)) (0, 0) :=
      AnalyticAt.comp (g := f) (f := fun p : ℂ × (Fin d → ℂ) => Function.update (x₀ + p.2) i p.1)
        (by simpa [hval0] using hf x₀ hx₀) hmapA
    have h2 : AnalyticAt ℂ (fun p : ℂ × (Fin d → ℂ) => f (Function.update (x₀ + p.2) i 0)) (0, 0) :=
      AnalyticAt.comp (g := f) (f := fun p : ℂ × (Fin d → ℂ) => Function.update (x₀ + p.2) i 0)
        (by simpa [hval0] using hf x₀ hx₀) hmap0
    exact h1.sub h2
  have hF0 : ∀ᶠ y in 𝓝 (0 : Fin d → ℂ), jetTrunc 0 (fun ε => F (ε, y)) = 0 := by
    refine Filter.Eventually.of_forall fun y => ?_
    apply (hJBasic 0).2.2.2.2.2
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rw [hJTrunc 0 _ 0, ite_eq_left (le_refl 0),
      show (0 : JetAlgebra 0) = algebraMap ℂ (JetAlgebra 0) 0 from (map_zero _).symm,
      (hJBasic 0).2.2.2.1 0 0]
    simp [F, ampTaylorCoeff]
  obtain ⟨Q, hQA, hQeq⟩ := hVan (E := Fin d → ℂ) 0 F hFA hF0
  have hQopen : ∀ᶠ p : ℂ × (Fin d → ℂ) in 𝓝 (0, 0), AnalyticAt ℂ Q p := hQA.eventually_analyticAt
  have hboth := hQopen.and hQeq
  obtain ⟨r₁, hr₁, hball1⟩ := Metric.eventually_nhds_iff_ball.mp hboth
  obtain ⟨r₂, hr₂, hball2⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let q : (Fin d → ℂ) → ℂ := fun y => Q (y i, y - x₀)
  refine ⟨r, q, hr, (Metric.ball_subset_ball (min_le_right _ _)).trans hball2, ?_, ?_⟩
  · intro y hy
    have hy1 : dist y x₀ < r₁ := (Metric.mem_ball.mp hy).trans_le (min_le_left _ _)
    have hyi : ‖y i‖ < r₁ := by
      have h1 : ‖y i - x₀ i‖ ≤ ‖y - x₀‖ := norm_le_pi_norm (y - x₀) i
      rw [hxi, sub_zero] at h1
      exact h1.trans_lt (by simpa [dist_eq_norm] using hy1)
    have hmem : (y i, y - x₀) ∈ ball ((0 : ℂ), (0 : Fin d → ℂ)) r₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt hyi (by simpa [dist_eq_norm] using hy1)
    have hmap : AnalyticAt ℂ (fun w : Fin d → ℂ => (w i, w - x₀)) y :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).analyticAt y).prod
        (analyticAt_id.sub analyticAt_const)
    exact AnalyticAt.comp (g := Q) (f := fun w : Fin d → ℂ => (w i, w - x₀)) (hball1 _ hmem).1 hmap
  · intro y hy
    have hy1 : dist y x₀ < r₁ := (Metric.mem_ball.mp hy).trans_le (min_le_left _ _)
    have hyi : ‖y i‖ < r₁ := by
      have h1 : ‖y i - x₀ i‖ ≤ ‖y - x₀‖ := norm_le_pi_norm (y - x₀) i
      rw [hxi, sub_zero] at h1
      exact h1.trans_lt (by simpa [dist_eq_norm] using hy1)
    have hmem : (y i, y - x₀) ∈ ball ((0 : ℂ), (0 : Fin d → ℂ)) r₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt hyi (by simpa [dist_eq_norm] using hy1)
    have heq := (hball1 _ hmem).2
    simp only [F, add_sub_cancel, Function.update_eq_self, zero_add, pow_one] at heq
    exact heq

private theorem p59_ball_update_mapsTo {d : ℕ} {x₀ : Fin d → ℂ} {i : Fin d} (hxi : x₀ i = 0)
    {r : ℝ} : MapsTo (fun y : Fin d → ℂ => Function.update y i 0) (ball x₀ r) (ball x₀ r) := by
  intro y hy
  have hr : 0 < r := pos_of_mem_ball hy
  rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
  refine (pi_norm_lt_iff hr).mpr fun k => ?_
  by_cases hki : k = i
  · subst hki; simp [Function.update, hxi, hr]
  · simp only [Pi.sub_apply, Function.update, hki, ↓reduceDIte]
    exact (norm_le_pi_norm (y - x₀) k).trans_lt hy

private theorem p59_vanish_to_ideal_ball (hId : T_5_ideal_calculus)
    (hVan : T_6_2_jet_vanishing_factor) (hJTrunc : T_6_jet_coeff_trunc_formula)
    (hJBasic : T_5_jet_coeff_basic)
    {d : ℕ} (S : Finset (Fin d)) :
    ∀ (m : ℕ) (x₀ : Fin d → ℂ), (∀ i ∈ S, x₀ i = 0) →
      ∀ (r : ℝ), 0 < r → ∀ (f : (Fin d → ℂ) → ℂ),
        AnalyticOnNhd ℂ f (ball x₀ r) →
        (∀ x ∈ ball x₀ r, (∀ i ∈ S, x i = 0) → ∀ l : List (Fin d), l.length < m →
          (∀ i ∈ l, i ∈ S) → l.foldr k5PD f x = 0) →
        ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ f ∈ k5LocIdeal S (ball x₀ r') m := by
  intro m
  induction m with
  | zero =>
    intro x₀ _ r hr f hf _
    exact ⟨r, hr, le_rfl, ((hId d S (ball x₀ r) isOpen_ball).1 f).2 hf⟩
  | succ m ihm =>
    intro x₀ hx₀ r hr f hf hvan
    have hpeel : ∀ (T : Finset (Fin d)), T ⊆ S →
        ∀ (r₁ : ℝ), 0 < r₁ → ∀ (g : (Fin d → ℂ) → ℂ),
          AnalyticOnNhd ℂ g (ball x₀ r₁) →
          (∀ j ∈ S, j ∉ T → ∀ y ∈ ball x₀ r₁, g (Function.update y j 0) = g y) →
          (∀ x ∈ ball x₀ r₁, (∀ i ∈ S, x i = 0) → ∀ l : List (Fin d), l.length < m + 1 →
            (∀ i ∈ l, i ∈ S) → l.foldr k5PD g x = 0) →
          ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ ≤ r₁ ∧ g ∈ k5LocIdeal S (ball x₀ r₂) (m + 1) := by
      intro T
      induction T using Finset.induction with
      | empty =>
        intro _ r₁ hr₁ g _ hindep hgvan
        refine ⟨r₁, hr₁, le_rfl, ?_⟩
        have hzero : EqOn (fun _ : Fin d → ℂ => (0 : ℂ)) g (ball x₀ r₁) := by
          intro y hy
          have hstep : ∀ (A : Finset (Fin d)), A ⊆ S →
              ∀ z ∈ ball x₀ r₁,
                g (fun k => if k ∈ A then 0 else z k) = g z := by
            intro A
            induction A using Finset.induction with
            | empty => intro _ z _; simp
            | @insert a A' ha ihA =>
              intro hAS z hz
              have haS : a ∈ S := hAS (Finset.mem_insert_self a A')
              have hA'S : A' ⊆ S := (Finset.subset_insert a A').trans hAS
              let z' : Fin d → ℂ := fun k => if k ∈ A' then 0 else z k
              have hz' : z' ∈ ball x₀ r₁ := by
                rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
                refine (pi_norm_lt_iff hr₁).mpr fun k => ?_
                by_cases hk : k ∈ A'
                · simp [z', hk, hx₀ k (hA'S hk), hr₁]
                · simp only [Pi.sub_apply, z', hk, ↓reduceIte]
                  exact (norm_le_pi_norm (z - x₀) k).trans_lt hz
              have hup : (fun k => if k ∈ insert a A' then 0 else z k) =
                  Function.update z' a 0 := by
                funext k
                by_cases hka : k = a
                · subst hka; simp [Function.update]
                · simp [Function.update, hka, z']
              rw [hup, hindep a haS (Finset.notMem_empty a) z' hz', ihA hA'S z hz]
          let y₀ : Fin d → ℂ := fun k => if k ∈ S then 0 else y k
          have hy₀ : y₀ ∈ ball x₀ r₁ := by
            rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
            refine (pi_norm_lt_iff hr₁).mpr fun k => ?_
            by_cases hk : k ∈ S
            · simp [y₀, hk, hx₀ k hk, hr₁]
            · simp only [Pi.sub_apply, y₀, hk, ↓reduceIte]
              exact (norm_le_pi_norm (y - x₀) k).trans_lt hy
          have hy₀S : ∀ i ∈ S, y₀ i = 0 := fun i hi => ite_eq_left hi
          have hv0 : g y₀ = 0 := hgvan y₀ hy₀ hy₀S [] (Nat.zero_lt_succ m) (fun _ h => by simp at h)
          rw [← hstep S Subset.rfl y hy, hv0]
        exact (hId d S (ball x₀ r₁) isOpen_ball).2.2.2.2.2.2.2.2.2.1 (m + 1) _ g
          (p59_ideal_zero isOpen_ball (m + 1)) hzero
      | @insert i T' hi ihT =>
        intro hTS r₁ hr₁ g hg hindep hgvan
        have hiS : i ∈ S := hTS (Finset.mem_insert_self i T')
        have hT'S : T' ⊆ S := (Finset.subset_insert i T').trans hTS
        obtain ⟨r_div, q, hr_div, hsub_div, hq_an, hq_eq⟩ :=
          p59_coord_divide hVan hJTrunc hJBasic isOpen_ball hg (mem_ball_self hr₁) (hx₀ i hiS)
        have hr_le : r_div ≤ r₁ := by
          by_contra hlt
          have hlt' : r₁ < r_div := not_le.mp hlt
          have hmem : x₀ + (r₁ : ℂ) • Pi.single (M := fun _ : Fin d => ℂ) i (1 : ℂ) ∈ ball x₀ r_div := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg hr₁.le, Pi.norm_single, norm_one, mul_one]
            exact hlt'
          have hmem2 := hsub_div hmem
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg hr₁.le, Pi.norm_single, norm_one, mul_one] at hmem2
          exact lt_irrefl r₁ hmem2
        let g₀ : (Fin d → ℂ) → ℂ := fun y => g (Function.update y i 0)
        obtain ⟨L, hL⟩ := p59_update_zero_clm i
        have hg₀_an : AnalyticOnNhd ℂ g₀ (ball x₀ r_div) := by
          intro y hy
          have heq : g₀ = fun w => g (L w) := funext fun w => by simp [g₀, hL]
          rw [heq]
          exact AnalyticAt.comp (g := g) (f := fun w => L w)
            (hg (L y) (hsub_div (by simpa [hL] using p59_ball_update_mapsTo (hx₀ i hiS) hy)))
            (L.analyticAt y)
        have hg₀_van : ∀ x ∈ ball x₀ r_div, (∀ j ∈ S, x j = 0) →
            ∀ l : List (Fin d), l.length < m + 1 → (∀ j ∈ l, j ∈ S) → l.foldr k5PD g₀ x = 0 := by
          intro x hx hxS l hl hlS
          rw [p59_foldr_k5PD_update_zero hId isOpen_ball isOpen_ball
            ((p59_ball_update_mapsTo (hx₀ i hiS)).mono_right hsub_div) hg l hx]
          dsimp only
          split_ifs
          · rfl
          · have hupx : Function.update x i 0 = x := Function.update_eq_self_iff.mpr (hxS i hiS).symm
            rw [hupx]
            exact hgvan x (hsub_div hx) hxS l hl hlS
        have hq_van : ∀ x ∈ ball x₀ r_div, (∀ j ∈ S, x j = 0) →
            ∀ l : List (Fin d), l.length < m → (∀ j ∈ l, j ∈ S) → l.foldr k5PD q x = 0 := by
          intro x hx hxS l hl hlS
          have hdiff_eq : EqOn (fun y => g y - g₀ y) (fun y => y i * q y) (ball x₀ r_div) :=
            fun y hy => hq_eq y hy
          have h1 := p59_foldr_k5PD_congr isOpen_ball hdiff_eq (i :: l) hx
          have h2 := p59_foldr_k5PD_sub hId isOpen_ball (hg.mono hsub_div) hg₀_an (i :: l) hx
          have h4 := p59_foldr_k5PD_mul_coord hId isOpen_ball hq_an i (i :: l) hx
          have hl1 : (i :: l).length < m + 1 := by simp; omega
          have hl1S : ∀ j ∈ i :: l, j ∈ S := by
            intro j hj; rcases List.mem_cons.mp hj with rfl | hj'; exact hiS; exact hlS j hj'
          have hLHS : (i :: l).foldr k5PD (fun y => g y - g₀ y) x = 0 := by
            rw [h2]
            dsimp only
            rw [hgvan x (hsub_div hx) hxS (i :: l) hl1 hl1S,
              hg₀_van x hx hxS (i :: l) hl1 hl1S, sub_self]
          rw [h1, h4] at hLHS
          dsimp only at hLHS
          rw [hxS i hiS, zero_mul, zero_add, List.count_cons_self, List.erase_cons_head] at hLHS
          have hne : ((l.count i + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          exact (mul_eq_zero.mp hLHS).resolve_left hne
        obtain ⟨r_q, hr_q, hr_q_le, hq_id⟩ := ihm x₀ hx₀ r_div hr_div q hq_an hq_van
        have hg₀_indep : ∀ j ∈ S, j ∉ T' → ∀ y ∈ ball x₀ r_div,
            g₀ (Function.update y j 0) = g₀ y := by
          intro j hjS hjT' y hy
          by_cases hji : j = i
          · subst hji; simp [g₀, Function.update_idem]
          · have hjT : j ∉ insert i T' := by simp [hji, hjT']
            have hcomm : Function.update (Function.update y j 0) i 0 =
                Function.update (Function.update y i 0) j 0 := Function.update_comm hji _ _ y
            change g (Function.update (Function.update y j 0) i 0) = g (Function.update y i 0)
            rw [hcomm]
            exact hindep j hjS hjT (Function.update y i 0)
              (hsub_div (p59_ball_update_mapsTo (hx₀ i hiS) hy))
        obtain ⟨r_g₀, hr_g₀, hr_g₀_le, hg₀_id⟩ :=
          ihT hT'S r_div hr_div g₀ hg₀_an hg₀_indep hg₀_van
        let r₂ : ℝ := min r_q r_g₀
        have hr₂ : 0 < r₂ := lt_min hr_q hr_g₀
        have hr₂_div : r₂ ≤ r_div := (min_le_left _ _).trans hr_q_le
        refine ⟨r₂, hr₂, hr₂_div.trans hr_le, ?_⟩
        obtain ⟨_, _, addSub, mul, gen, _, _, _, _, congr, _, _⟩ :=
          hId d S (ball x₀ r₂) isOpen_ball
        have hq_sub : q ∈ k5LocIdeal S (ball x₀ r₂) m :=
          (hId d S (ball x₀ r_q) isOpen_ball).2.2.2.2.2.2.2.2.2.2.1 m q (ball x₀ r₂)
            isOpen_ball (Metric.ball_subset_ball (min_le_left _ _)) hq_id
        have hg₀_sub : g₀ ∈ k5LocIdeal S (ball x₀ r₂) (m + 1) :=
          (hId d S (ball x₀ r_g₀) isOpen_ball).2.2.2.2.2.2.2.2.2.2.1 (m + 1) g₀ (ball x₀ r₂)
            isOpen_ball (Metric.ball_subset_ball (min_le_right _ _)) hg₀_id
        have hxiq : (fun y => y i * q y) ∈ k5LocIdeal S (ball x₀ r₂) (m + 1) :=
          add_comm 1 m ▸ mul 1 m (fun y => y i) q (gen i hiS) hq_sub
        have hsum : (g₀ + fun y => y i * q y) ∈ k5LocIdeal S (ball x₀ r₂) (m + 1) :=
          (addSub (m + 1) g₀ (fun y => y i * q y) hg₀_sub hxiq).1
        refine congr (m + 1) _ g hsum fun y hy => ?_
        have heq := hq_eq y (Metric.ball_subset_ball hr₂_div hy)
        change g₀ y + y i * q y = g y
        linear_combination -heq
    exact hpeel S Subset.rfl r hr f hf (fun j hjS hj => absurd hjS hj) hvan

private theorem p59_ideal_iff_vanish (hId : T_5_ideal_calculus)
    (hVan : T_6_2_jet_vanishing_factor) (hJTrunc : T_6_jet_coeff_trunc_formula)
    (hJBasic : T_5_jet_coeff_basic)
    (d : ℕ) (S : Finset (Fin d)) (U : Set (Fin d → ℂ)) (hU : IsOpen U)
    (m : ℕ) (f : (Fin d → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f U) :
    f ∈ k5LocIdeal S U m ↔
      ∀ x ∈ U, (∀ i ∈ S, x i = 0) → ∀ l : List (Fin d), l.length < m →
        (∀ i ∈ l, i ∈ S) → l.foldr k5PD f x = 0 := by
  constructor
  · intro hmem x hx hxS l hl _
    exact p59_ideal_to_vanish hId hU hmem hx hxS l hl
  · intro hvan
    refine (hId d S U hU).2.2.2.2.2.2.2.2.2.2.2 m f fun x hx => ?_
    by_cases hxS : ∀ i ∈ S, x i = 0
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
      have hvanB : ∀ y ∈ ball x r, (∀ i ∈ S, y i = 0) → ∀ l : List (Fin d), l.length < m →
          (∀ i ∈ l, i ∈ S) → l.foldr k5PD f y = 0 :=
        fun y hy hyS l hl hlS => hvan y (hball hy) hyS l hl hlS
      obtain ⟨r', hr', hr'le, hmem⟩ :=
        p59_vanish_to_ideal_ball hId hVan hJTrunc hJBasic S m x hxS r hr f (hf.mono hball) hvanB
      exact ⟨ball x r', isOpen_ball, mem_ball_self hr',
        (Metric.ball_subset_ball hr'le).trans hball, hmem⟩
    · simp only [Classical.not_forall] at hxS
      obtain ⟨j, hjS, hxj⟩ := hxS
      have hopenW : IsOpen (U ∩ {y : Fin d → ℂ | y j ≠ 0}) :=
        hU.inter (isOpen_ne.preimage (continuous_apply j))
      have hxW : x ∈ U ∩ {y : Fin d → ℂ | y j ≠ 0} := ⟨hx, hxj⟩
      refine ⟨U ∩ {y : Fin d → ℂ | y j ≠ 0}, hopenW, hxW, inter_subset_left, ?_⟩
      obtain ⟨c0, _, _, mul, gen, _, _, _, _, congr, _, _⟩ :=
        hId d S (U ∩ {y : Fin d → ℂ | y j ≠ 0}) hopenW
      have hpow : ∀ k : ℕ, (fun y : Fin d → ℂ => y j ^ k) ∈
          k5LocIdeal S (U ∩ {y : Fin d → ℂ | y j ≠ 0}) k := by
        intro k
        induction k with
        | zero =>
          exact (c0 _).2 (by simpa only [pow_zero] using analyticOnNhd_const (v := (1 : ℂ)))
        | succ k ih =>
          have h := mul k 1 (fun y => y j ^ k) (fun y => y j) ih (gen j hjS)
          exact congr (k + 1) _ _ h fun y _ => by simp [pow_succ]
      have hquot : AnalyticOnNhd ℂ (fun y : Fin d → ℂ => f y / y j ^ m)
          (U ∩ {y : Fin d → ℂ | y j ≠ 0}) := by
        intro y hy
        exact (hf y hy.1).div
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).analyticAt y).pow m)
          (pow_ne_zero m hy.2)
      have hprod := zero_add m ▸ mul 0 m (fun y => f y / y j ^ m) (fun y => y j ^ m)
        ((c0 _).2 hquot) (hpow m)
      exact congr m _ f hprod fun y hy => div_mul_cancel₀ (f y) (pow_ne_zero m hy.2)

/-! ## Clause (2): Locally uniform holomorphic series preserves `k5LocIdeal` -/

private theorem p59_series_foldr_k5PD (hSerF : T_holo_series_fderiv)
    (hId : T_5_ideal_calculus)
    {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    (l : List (Fin d)) :
    ∀ (f : ℕ → (Fin d → ℂ) → ℂ),
      (∀ n, AnalyticOnNhd ℂ (f n) U) →
      (∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ ball x ε ⊆ U ∧
        ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ y ∈ ball x ε, ‖f n y‖ ≤ u n) →
      (∀ y ∈ U, l.foldr k5PD (fun z => ∑' n, f n z) y = ∑' n, l.foldr k5PD (f n) y) ∧
      (∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ ball x ε ⊆ U ∧
        ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ y ∈ ball x ε, ‖l.foldr k5PD (f n) y‖ ≤ u n) := by
  induction l with
  | nil =>
    intro f _ hbd
    exact ⟨fun _ _ => rfl, hbd⟩
  | cons j rest ih =>
    intro f hf hbd
    obtain ⟨heq_rest, hbd_rest⟩ := ih f hf hbd
    have han_rest : ∀ n, AnalyticOnNhd ℂ (rest.foldr k5PD (f n)) U :=
      fun n => p59_foldr_k5PD_analytic hId hU (hf n) rest
    have hdiff_rest : ∀ n, DifferentiableOn ℂ (rest.foldr k5PD (f n)) U :=
      fun n => (han_rest n).differentiableOn
    obtain ⟨hfd_eq, hfd_bd⟩ := hSerF (Fin d → ℂ) ℕ U (fun n => rest.foldr k5PD (f n)) hU
      hdiff_rest hbd_rest
    refine ⟨fun y hy => ?_, hfd_bd (Pi.single j 1)⟩
    change k5PD j (rest.foldr k5PD (fun z => ∑' n, f n z)) y =
      ∑' n, k5PD j (rest.foldr k5PD (f n)) y
    rw [p59_k5PD_congr hU heq_rest j hy]
    exact hfd_eq y hy (Pi.single j 1)

private theorem p59_series_mem_ideal (hId : T_5_ideal_calculus)
    (hVan : T_6_2_jet_vanishing_factor) (hJTrunc : T_6_jet_coeff_trunc_formula)
    (hJBasic : T_5_jet_coeff_basic) (hOsg : T_holo_osgood)
    (hSerD : T_holo_series_differentiable) (hSerF : T_holo_series_fderiv)
    (d : ℕ) (S : Finset (Fin d)) (U : Set (Fin d → ℂ)) (hU : IsOpen U)
    (m : ℕ) (f : ℕ → (Fin d → ℂ) → ℂ)
    (hf : ∀ n, f n ∈ k5LocIdeal S U m)
    (hbd : ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ ball x ε ⊆ U ∧
      ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ y ∈ ball x ε, ‖f n y‖ ≤ u n) :
    (fun y => ∑' n, f n y) ∈ k5LocIdeal S U m := by
  have han : ∀ n, AnalyticOnNhd ℂ (f n) U := fun n => p59_ideal_analytic hId hU (hf n)
  have hsum_diff : DifferentiableOn ℂ (fun y => ∑' n, f n y) U :=
    (hSerD (Fin d → ℂ) ℕ U f hU (fun n => (han n).differentiableOn) hbd).1
  have hsum_an : AnalyticOnNhd ℂ (fun y => ∑' n, f n y) U :=
    hOsg (Fin d → ℂ) U _ hU hsum_diff
  rw [p59_ideal_iff_vanish hId hVan hJTrunc hJBasic d S U hU m _ hsum_an]
  intro x hx hxS l hl _
  rw [(p59_series_foldr_k5PD hSerF hId hU l f han hbd).1 x hx]
  have h0 : ∀ n, l.foldr k5PD (f n) x = 0 := fun n =>
    p59_ideal_to_vanish hId hU (hf n) hx hxS l hl
  simp [h0]

/-! ## Clause (3): General `ft13NormalPart` vanishing below degree `d` -/

private theorem p59_flatPt_scale_normal (σ : P1P1Chart) (q : ℂ × ℂ) (y : Index → ℂ) (t : ℂ)
    {i : Fin 5} (hi : i ∈ k5NormalIdx) :
    ft13FlatPt σ q (t • y) i = t * ft13FlatPt σ q y i := by
  have hflip : ∀ p : Index, ft13SympFlip (t • y) p = t * ft13SympFlip y p := fun p => by
    simp only [ft13SympFlip, Pi.smul_apply, smul_eq_mul]; ring
  fin_cases i
  · simp [ft13FlatPt, hflip]; ring
  · simp [ft13FlatPt, hflip]; ring
  · simp [k5NormalIdx] at hi
  · simp [ft13FlatPt, hflip]; ring
  · simp [k5NormalIdx] at hi

private theorem p59_genIdeal_radial_factor {W : Set P9Pt} {σ : P1P1Chart} {q : ℂ × ℂ}
    {y : Index → ℂ} {r : ℝ} (hmaps : ∀ t ∈ ball (0 : ℂ) r, ft13FlatPt σ q (t • y) ∈ W) :
    ∀ (k : ℕ) (g : P9Pt → ℂ), g ∈ k5GenIdeal k5NormalIdx W k →
      ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball (0 : ℂ) r) ∧
        ∀ t ∈ ball (0 : ℂ) r, g (ft13FlatPt σ q (t • y)) = t ^ k * G t := by
  have hpath : AnalyticOnNhd ℂ (fun t : ℂ => ft13FlatPt σ q (t • y)) (ball (0 : ℂ) r) := by
    intro t _
    apply analyticAt_pi_iff.mpr
    intro j
    have hflip : ∀ p : Index, AnalyticAt ℂ (fun s : ℂ => ft13SympFlip (s • y) p) t := fun p => by
      simp only [ft13SympFlip, Pi.smul_apply, smul_eq_mul]
      exact analyticAt_const.mul (analyticAt_id.mul analyticAt_const)
    fin_cases j
    · exact (hflip _).add (analyticAt_const.mul (hflip _))
    · exact (hflip _).add (analyticAt_const.mul (hflip _))
    · exact analyticAt_const
    · exact ((hflip _).add (analyticAt_const.mul (hflip _))).neg
    · exact analyticAt_const
  intro k
  induction k with
  | zero =>
    intro g hg
    refine ⟨fun t => g (ft13FlatPt σ q (t • y)), fun t ht => ?_, fun t _ => by simp⟩
    exact AnalyticAt.comp (g := g) (f := fun s : ℂ => ft13FlatPt σ q (s • y))
      (hg _ (hmaps t ht)) (hpath t ht)
  | succ k ih =>
    intro g hg
    obtain ⟨f, hf, heq⟩ := hg
    have hsub : ∀ i ∈ k5NormalIdx, ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball (0 : ℂ) r) ∧
        ∀ t ∈ ball (0 : ℂ) r, f i (ft13FlatPt σ q (t • y)) = t ^ k * G t :=
      fun i hi => ih (f i) (hf i hi)
    classical
    choose G hG using hsub
    refine ⟨fun t => ∑ i ∈ k5NormalIdx, if hi : i ∈ k5NormalIdx then
        ft13FlatPt σ q y i * G i hi t else 0, ?_, ?_⟩
    · refine Finset.analyticOnNhd_fun_sum k5NormalIdx fun i hi => ?_
      intro t ht
      have hfun : (fun s => if hi' : i ∈ k5NormalIdx then ft13FlatPt σ q y i * G i hi' s else 0) =
          fun s => ft13FlatPt σ q y i * G i hi s := funext fun _ => dite_eq_left hi
      rw [hfun]
      exact analyticAt_const.mul ((hG i hi).1 t ht)
    · intro t ht
      rw [heq (hmaps t ht), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [dite_eq_left hi, p59_flatPt_scale_normal σ q y t hi, (hG i hi).2 t ht, pow_succ]
      ring

private theorem p59_hom_eval_smul {P : D5Poly} {k : ℕ} (hP : P ∈ d5Hom k) (t : ℂ) (y : Index → ℂ) :
    eval (t • y) P = t ^ k * eval y P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : ∑ α : Index, e α = k := by
    have hwt := (show P.IsHomogeneous k from hP) (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply,
      Finsupp.sum_fintype e (fun _ c => c • (1 : Index → ℕ) _) (fun _ => by simp)] at hwt
    simpa using hwt
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private theorem p59_powerSeries_eq_mul_pow_vanish {a : ℕ → ℂ} {H : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hH : AnalyticOnNhd ℂ H (ball 0 r)) (d : ℕ)
    (hsum : ∀ t ∈ ball (0 : ℂ) r, HasSum (fun k : ℕ => a k * t ^ k) (t ^ d * H t)) :
    ∀ m < d, a m = 0 := by
  let r₁ : ℝ := r / 2
  have hr₁ : 0 < r₁ := half_pos hr
  have hr₁_lt : r₁ < r := half_lt_self hr
  have hH_cont : ContinuousAt H 0 := (hH 0 (mem_ball_self hr)).continuousAt
  obtain ⟨r₂, hr₂, hH_bd⟩ := Metric.eventually_nhds_iff_ball.mp
    (hH_cont.eventually (Metric.ball_mem_nhds (H 0) zero_lt_one))
  let MH : ℝ := ‖H 0‖ + 1
  have hH_le : ∀ t ∈ ball (0 : ℂ) r₂, ‖H t‖ ≤ MH := fun t ht => by
    have h1 : ‖H t - H 0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hH_bd t ht
    calc ‖H t‖ = ‖(H t - H 0) + H 0‖ := by ring_nf
      _ ≤ ‖H t - H 0‖ + ‖H 0‖ := norm_add_le _ _
      _ ≤ 1 + ‖H 0‖ := by linarith
      _ = MH := by dsimp [MH]; ring
  have hmem_r₁ : ((r₁ : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr₁.le]
    exact hr₁_lt
  have h0_lim : Tendsto (fun k : ℕ => ‖a k * ((r₁ : ℝ) : ℂ) ^ k‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (hsum _ hmem_r₁).summable.tendsto_atTop_zero.norm
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp h0_lim 1 zero_lt_one
  let B : ℝ := 1 + ∑ k ∈ Finset.range K, ‖a k * ((r₁ : ℝ) : ℂ) ^ k‖
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have ha_bd : ∀ k : ℕ, ‖a k‖ * r₁ ^ k ≤ B := by
    intro k
    have hnorm : ‖a k * ((r₁ : ℝ) : ℂ) ^ k‖ = ‖a k‖ * r₁ ^ k := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₁.le]
    rw [← hnorm]
    by_cases hk : k < K
    · have hle : ‖a k * ((r₁ : ℝ) : ℂ) ^ k‖ ≤ ∑ j ∈ Finset.range K, ‖a j * ((r₁ : ℝ) : ℂ) ^ j‖ :=
        Finset.single_le_sum (f := fun j => ‖a j * ((r₁ : ℝ) : ℂ) ^ j‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hk)
      dsimp [B]; linarith
    · have h1 := hK k (not_lt.mp hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      dsimp [B]
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K, ‖a j * ((r₁ : ℝ) : ℂ) ^ j‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_contra ham
    have ham_pos : 0 < ‖a m‖ := norm_pos_iff.mpr ham
    let r_lim : ℝ := min (r₁ / 2) (min r₂ 1)
    have hr_lim : 0 < r_lim := lt_min (half_pos hr₁) (lt_min hr₂ zero_lt_one)
    let C : ℝ := 2 * B * (r₁⁻¹) ^ (m + 1) + MH
    have hC_nn : 0 ≤ C := by dsimp [C, MH]; positivity
    let s : ℝ := min (r_lim / 2) (‖a m‖ / (2 * (C + 1)))
    have hs_pos : 0 < s := lt_min (half_pos hr_lim) (by positivity)
    have hs_r₁2 : s ≤ r₁ / 2 :=
      (min_le_left _ _).trans ((half_lt_self hr_lim).le.trans (min_le_left _ _))
    have hs_r₂ : s < r₂ :=
      (min_le_left _ _).trans_lt ((half_lt_self hr_lim).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hs_1 : s ≤ 1 :=
      (min_le_left _ _).trans ((half_lt_self hr_lim).le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hs_r : s < r := hs_r₁2.trans_lt (by linarith)
    let t : ℂ := (s : ℂ)
    have ht_ne : t ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have ht_norm : ‖t‖ = s := by simp [t, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have ht_ball : t ∈ ball (0 : ℂ) r := by rw [Metric.mem_ball, dist_zero_right, ht_norm]; exact hs_r
    have ht_ball2 : t ∈ ball (0 : ℂ) r₂ := by rw [Metric.mem_ball, dist_zero_right, ht_norm]; exact hs_r₂
    have hshift : HasSum (fun k : ℕ => a (k + m) * t ^ (k + m)) (t ^ d * H t) := by
      have hpref : ∑ k ∈ Finset.range m, a k * t ^ k = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [ih k (Finset.mem_range.mp hk) ((Finset.mem_range.mp hk).trans hm), zero_mul]
      have h1 := (hasSum_nat_add_iff' m).mpr (hsum t ht_ball)
      rwa [hpref, sub_zero] at h1
    have hdiv : HasSum (fun k : ℕ => a (k + m) * t ^ k) (t ^ (d - m) * H t) := by
      have h1 := hshift.mul_left ((t ^ m)⁻¹)
      have hrhs : (t ^ m)⁻¹ * (t ^ d * H t) = t ^ (d - m) * H t := by
        have hdm : m + (d - m) = d := Nat.add_sub_cancel' hm.le
        conv_lhs => rw [← hdm]
        rw [pow_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m ht_ne), one_mul]
      rw [hrhs] at h1
      refine h1.congr_fun fun k => ?_
      rw [pow_add]
      field_simp [pow_ne_zero m ht_ne]
    have htail : HasSum (fun k : ℕ => a (k + 1 + m) * t ^ (k + 1)) (t ^ (d - m) * H t - a m) := by
      have h1 := (hasSum_nat_add_iff' 1).mpr hdiv
      simpa only [Finset.sum_range_one, zero_add, pow_zero, mul_one] using h1
    have hgeom_bd : ∀ k : ℕ, ‖a (k + 1 + m) * t ^ (k + 1)‖ ≤
        (B * (r₁⁻¹) ^ (m + 1) * s) * (1 / 2 : ℝ) ^ k := by
      intro k
      rw [norm_mul, norm_pow, ht_norm]
      have hdiv2 : s / r₁ ≤ 1 / 2 := (div_le_iff₀ hr₁).mpr (by linarith)
      have hpow_le : (s / r₁) ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hdiv2 k
      have hrew : ‖a (k + 1 + m)‖ * s ^ (k + 1) =
          (‖a (k + 1 + m)‖ * r₁ ^ (k + 1 + m)) * ((r₁⁻¹) ^ (m + 1) * s) * (s / r₁) ^ k := by
        have hr1 : r₁ ≠ 0 := hr₁.ne'
        have hmul1 : r₁ ^ k * (r₁ ^ k)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero k hr1)
        have hmul2 : r₁ ^ m * (r₁ ^ m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero m hr1)
        have hmul3 : r₁ * r₁⁻¹ = 1 := mul_inv_cancel₀ hr1
        rw [div_pow s r₁ k, inv_pow, pow_succ s k, pow_add r₁ (k + 1) m, pow_succ r₁ k, pow_succ r₁ m,
          mul_inv, div_eq_mul_inv]
        calc ‖a (k + 1 + m)‖ * (s ^ k * s)
            = ‖a (k + 1 + m)‖ * (s ^ k * s) * (r₁ ^ k * (r₁ ^ k)⁻¹) * (r₁ ^ m * (r₁ ^ m)⁻¹) *
                (r₁ * r₁⁻¹) := by rw [hmul1, hmul2, hmul3]; ring
          _ = ‖a (k + 1 + m)‖ * (r₁ ^ k * r₁ * r₁ ^ m) * (((r₁ ^ m)⁻¹ * r₁⁻¹) * s) *
                (s ^ k * (r₁ ^ k)⁻¹) := by ring
      rw [hrew]
      calc (‖a (k + 1 + m)‖ * r₁ ^ (k + 1 + m)) * ((r₁⁻¹) ^ (m + 1) * s) * (s / r₁) ^ k
          ≤ B * ((r₁⁻¹) ^ (m + 1) * s) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_right (ha_bd (k + 1 + m)) (by positivity))
              hpow_le (by positivity) (by positivity)
        _ = (B * (r₁⁻¹) ^ (m + 1) * s) * (1 / 2 : ℝ) ^ k := by ring
    have hgeom_sum : HasSum (fun k : ℕ => (B * (r₁⁻¹) ^ (m + 1) * s) * (1 / 2 : ℝ) ^ k)
        (2 * B * (r₁⁻¹) ^ (m + 1) * s) := by
      have h1 := (hasSum_geometric_two).mul_left (B * (r₁⁻¹) ^ (m + 1) * s)
      convert h1 using 1
      ring
    have htail_le : ‖t ^ (d - m) * H t - a m‖ ≤ 2 * B * (r₁⁻¹) ^ (m + 1) * s := by
      rw [← htail.tsum_eq]
      have hnorm_sum : Summable (fun k : ℕ => ‖a (k + 1 + m) * t ^ (k + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hgeom_bd hgeom_sum.summable
      calc ‖∑' k : ℕ, a (k + 1 + m) * t ^ (k + 1)‖
          ≤ ∑' k : ℕ, ‖a (k + 1 + m) * t ^ (k + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' k : ℕ, (B * (r₁⁻¹) ^ (m + 1) * s) * (1 / 2 : ℝ) ^ k :=
            hnorm_sum.tsum_le_tsum hgeom_bd hgeom_sum.summable
        _ = 2 * B * (r₁⁻¹) ^ (m + 1) * s := hgeom_sum.tsum_eq
    have htdm_le : ‖t ^ (d - m) * H t‖ ≤ MH * s := by
      rw [norm_mul, norm_pow, ht_norm]
      have hspow : s ^ (d - m) ≤ s := by
        calc s ^ (d - m) = s ^ ((d - m - 1) + 1) := by congr 1; omega
          _ = s ^ (d - m - 1) * s := pow_succ _ _
          _ ≤ 1 * s := mul_le_mul_of_nonneg_right (pow_le_one₀ hs_pos.le hs_1) hs_pos.le
          _ = s := one_mul s
      calc s ^ (d - m) * ‖H t‖ ≤ s * MH := mul_le_mul hspow (hH_le t ht_ball2) (norm_nonneg _) hs_pos.le
        _ = MH * s := mul_comm _ _
    have ham_le : ‖a m‖ ≤ C * s := by
      have htri : ‖a m‖ ≤ ‖t ^ (d - m) * H t‖ + ‖t ^ (d - m) * H t - a m‖ := by
        calc ‖a m‖ = ‖t ^ (d - m) * H t - (t ^ (d - m) * H t - a m)‖ := by ring_nf
          _ ≤ ‖t ^ (d - m) * H t‖ + ‖t ^ (d - m) * H t - a m‖ := norm_sub_le _ _
      dsimp [C]; linarith
    have hs_ub : s ≤ ‖a m‖ / (2 * (C + 1)) := min_le_right _ _
    have hmul : C * s ≤ C * (‖a m‖ / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hs_ub hC_nn
    have hlt : C * (‖a m‖ / (2 * (C + 1))) < ‖a m‖ := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (C + 1))]
      nlinarith
    linarith

private theorem p59_ft13_normalPart_vanish_general
    (hFlat : T_5_ft13_flat_normal_v1)
    {δ R M : ℝ} (hδ : 0 < δ) (hR : 1 < R) (hM : 0 ≤ M)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ} (d : ℕ)
    (hh : ∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k))
    (hb : ∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M)
    (hid : ∀ i j k, h i j k ∈ k5Ideal (ft13TripleTube δ R i j k) d)
    (σ τ υ : P1P1Chart) {q : ℂ × ℂ} (hq : q ∈ p1p1Overlap3 R σ τ υ)
    {m : ℕ} (hm : m < d) :
    ft13NormalPart m h σ τ υ q = 0 := by
  let ρ₁ : ℝ := δ / (1 + R)
  have hρ₁ : 0 < ρ₁ := by dsimp [ρ₁]; positivity
  have hρ₁_eq : (1 + R) * ρ₁ = δ := mul_div_cancel₀ δ (by positivity)
  let ρ : ℝ := ρ₁ / 2
  have hρ : 0 < ρ := half_pos hρ₁
  have hρ_lt : (1 + R) * ρ < δ := by
    have : (1 + R) * ρ = ((1 + R) * ρ₁) / 2 := by dsimp [ρ]; ring
    rw [this, hρ₁_eq]; linarith
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hpos : 0 < R⁻¹ := inv_pos.mpr hR0
  have hfac : ∀ (a b c : Bool) (z : ℂ),
      ‖z‖ < R ∧ ((a ≠ b ∨ a ≠ c) → R⁻¹ < ‖z‖) →
      (a ≠ c → z ≠ 0) ∧
        (‖p1FactorCoord a c z‖ < R ∧ ((c ≠ b ∨ c ≠ a) → R⁻¹ < ‖p1FactorCoord a c z‖)) := by
    intro a b c z ⟨h1, h2⟩
    refine ⟨fun hac => norm_pos_iff.mp (hpos.trans (h2 (Or.inr hac))), ?_⟩
    by_cases hac : a = c
    · subst hac; simp only [p1FactorCoord, ↓reduceIte]
      exact ⟨h1, fun hcb => h2 (Or.inl (hcb.elim id fun h' => absurd rfl h'))⟩
    · have hz1 : R⁻¹ < ‖z‖ := h2 (Or.inr hac)
      have hz0 : 0 < ‖z‖ := hpos.trans hz1
      have hmul : 1 < ‖z‖ * R := by
        have := mul_lt_mul_of_pos_right hz1 hR0
        rwa [inv_mul_cancel₀ hR0.ne'] at this
      simp only [p1FactorCoord, hac, ↓reduceIte, norm_inv]
      refine ⟨by rw [inv_eq_one_div, div_lt_iff₀ hz0]; linarith, fun _ => ?_⟩
      rw [inv_eq_one_div, inv_eq_one_div, div_lt_div_iff₀ hR0 hz0]; linarith
  obtain ⟨h1_ne, hq1'⟩ := hfac σ.1 τ.1 υ.1 q.1 hq.1
  obtain ⟨h2_ne, hq2'⟩ := hfac σ.2 τ.2 υ.2 q.2 hq.2
  let q' : ℂ × ℂ := p1p1Coord σ υ q
  have hq' : q' ∈ p1p1Overlap3 R υ τ σ := ⟨hq1', hq2'⟩
  have h0_mem : ft13FlatPt υ q' 0 ∈ ft13TripleTube δ R σ.swap τ.swap υ.swap := by
    refine ⟨hFlat.2.2.2.2.2.2.2.2.1 hρ₁_eq.le υ q' hq'.1.1 hq'.2.1 0 (by simpa using hρ₁), ?_⟩
    change (q'.1, q'.2) ∈ p1p1Overlap3 R υ.swap.swap τ.swap.swap σ.swap.swap
    simp only [Prod.swap_swap]
    exact hq'
  obtain ⟨W, hW_open, h0W, _, hgen⟩ := hid σ.swap τ.swap υ.swap (ft13FlatPt υ q' 0) h0_mem
  have hEvalZero : ∀ y : Index → ℂ, ‖y‖ < ρ → eval y (ft13NormalPart m h σ τ υ q) = 0 := by
    intro y hy
    have hcont : ContinuousAt (fun t : ℂ => ft13FlatPt υ q' (t • y)) 0 := by
      have hlin : Continuous (fun t : ℂ => ft13FlatPt υ q' (t • y)) := by
        refine continuous_pi fun j => ?_
        have hfl : ∀ p : Index, Continuous (fun t : ℂ => ft13SympFlip (t • y) p) := fun p => by
          simp only [ft13SympFlip, Pi.smul_apply, smul_eq_mul]
          exact continuous_const.mul (continuous_id.mul continuous_const)
        fin_cases j
        · exact (hfl _).add (continuous_const.mul (hfl _))
        · exact (hfl _).add (continuous_const.mul (hfl _))
        · exact continuous_const
        · exact ((hfl _).add (continuous_const.mul (hfl _))).neg
        · exact continuous_const
      exact hlin.continuousAt
    have hevW : ∀ᶠ t : ℂ in 𝓝 0, ft13FlatPt υ q' (t • y) ∈ W :=
      hcont.eventually (hW_open.mem_nhds (by dsimp only; rw [zero_smul]; exact h0W))
    obtain ⟨r₀, hr₀, hballW⟩ := Metric.eventually_nhds_iff_ball.mp hevW
    let r : ℝ := min r₀ 1
    have hr : 0 < r := lt_min hr₀ zero_lt_one
    obtain ⟨G, hG_an, hG_eq⟩ := p59_genIdeal_radial_factor
      (fun t ht => hballW t (Metric.ball_subset_ball (min_le_left _ _) ht)) d _ hgen
    have hsd_eq : ∀ t ∈ ball (0 : ℂ) r,
        ft13SourceDefect h σ τ υ q (t • y) =
          t ^ d * (p1p1Mult 1 1 σ υ q * G t) := by
      intro t ht
      unfold ft13SourceDefect
      rw [hFlat.2.2.2.2.2.2.1 σ.swap υ.swap (ft13FlatPt σ q (t • y)),
        hFlat.2.2.2.1 σ υ q (t • y) h1_ne h2_ne]
      have hcoord : (ft13FlatPt σ q (t • y) 2, ft13FlatPt σ q (t • y) 4) = q := rfl
      rw [hcoord, Prod.swap_swap, Prod.swap_swap,
        show ft13FlatPt υ (p1p1Coord σ υ q) (t • y) = ft13FlatPt υ q' (t • y) from rfl,
        hG_eq t ht]
      ring
    have hsum_t : ∀ t ∈ ball (0 : ℂ) r,
        HasSum (fun k : ℕ => eval y (ft13NormalPart k h σ τ υ q) * t ^ k)
          (t ^ d * (p1p1Mult 1 1 σ υ q * G t)) := by
      intro t ht
      have ht_norm : ‖t‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using ht
      have ht1 : ‖t‖ < 1 := ht_norm.trans_le (min_le_right _ _)
      have hty : ‖t • y‖ < ρ := by
        rw [norm_smul]
        calc ‖t‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht1.le (norm_nonneg _)
          _ = ‖y‖ := one_mul _
          _ < ρ := hy
      have hhs := hFlat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hR hρ hρ_lt hM hh hb σ τ υ hq hty
      rw [hsd_eq t ht] at hhs
      refine hhs.congr_fun fun k => ?_
      rw [p59_hom_eval_smul (hFlat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k h σ τ υ q) t y, mul_comm]
    exact p59_powerSeries_eq_mul_pow_vanish hr (analyticOnNhd_const.mul hG_an) d hsum_t m hm
  ext e
  rw [AddMonoidAlgebra.coeff_zero, ← hFlat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (ft13NormalPart m h σ τ υ q) e]
  have hdiffP : DifferentiableOn ℂ (fun y : Index → ℂ => eval y (ft13NormalPart m h σ τ υ q))
      (ball 0 ρ) := by
    have heq : (fun y : Index → ℂ => eval y (ft13NormalPart m h σ τ υ q)) =
        fun y => ∑ c ∈ (ft13NormalPart m h σ τ υ q).support,
          (ft13NormalPart m h σ τ υ q).coeff c *
            (y (0, 0) ^ c (0, 0) * y (0, 1) ^ c (0, 1) * y (1, 0) ^ c (1, 0) * y (1, 1) ^ c (1, 1)) := by
      funext y
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
      ring
    rw [heq]
    exact (Differentiable.fun_sum fun c _ => (differentiable_const _).mul
      (((((differentiable_apply (0, 0)).pow (c (0, 0))).mul
        ((differentiable_apply (0, 1)).pow (c (0, 1)))).mul
        ((differentiable_apply (1, 0)).pow (c (1, 0)))).mul
        ((differentiable_apply (1, 1)).pow (c (1, 1))))).differentiableOn
  rw [hFlat.2.2.2.2.2.2.2.2.2.2.2.2.1 (half_pos hρ) (half_lt_self hρ) hdiffP e]
  have hle := hFlat.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (half_pos hρ)
    (fun y => eval y (ft13NormalPart m h σ τ υ q)) e (M := 0) fun y hy => by
      have hyn : ‖y‖ < ρ := (pi_norm_lt_iff hρ).mpr fun α => by rw [hy α]; exact half_lt_self hρ
      rw [hEvalZero y hyn, norm_zero]
  rw [zero_mul] at hle
  exact norm_le_zero_iff.mp hle

/-! ## Clause (4): Homogeneous polynomial `d5Hom m` evaluated at `k5Ideal U 1` coordinates -/

private theorem p59_eval_hom_ideal (hId : T_5_ideal_calculus)
    (U : Set P9Pt) (hU : IsOpen U) (m : ℕ) (P : P9Pt → D5Poly) (y : P9Pt → Index → ℂ)
    (hPhom : ∀ z ∈ U, P z ∈ d5Hom m)
    (hPan : ∀ e : Index →₀ ℕ, AnalyticOnNhd ℂ (fun z => (P z).coeff e) U)
    (hy : ∀ α : Index, (fun z => y z α) ∈ k5Ideal U 1) :
    (fun z => eval (y z) (P z)) ∈ k5Ideal U m := by
  obtain ⟨c0, _, addSub, mul, _, _, _, _, _, congr, _, _⟩ := hId 5 k5NormalIdx U hU
  let S := (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset
  have hdeg_sum : ∀ e : Index →₀ ℕ, e.degree = ∑ α : Index, e α := fun e =>
    Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl)
  have hpow : ∀ (α : Index) (k : ℕ), (fun z => y z α ^ k) ∈ k5Ideal U k := by
    intro α k
    induction k with
    | zero => exact (c0 _).2 (by simpa only [pow_zero] using analyticOnNhd_const (v := (1 : ℂ)))
    | succ k ih =>
      exact congr (k + 1) _ _ (mul k 1 _ _ ih (hy α)) fun z _ => by simp [pow_succ]
  have hmon : ∀ e ∈ S, (fun z => (P z).coeff e *
      (y z (0, 0) ^ e (0, 0) * y z (0, 1) ^ e (0, 1) *
        y z (1, 0) ^ e (1, 0) * y z (1, 1) ^ e (1, 1))) ∈ k5Ideal U m := by
    intro e he
    have hdeg : e (0, 0) + e (0, 1) + e (1, 0) + e (1, 1) = m := by
      have hd : e.degree = m := (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp he
      rw [← hd, hdeg_sum e, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      ring
    have h1 := mul _ _ _ _ (hpow (0, 0) (e (0, 0))) (hpow (0, 1) (e (0, 1)))
    have h2 := mul _ _ _ _ h1 (hpow (1, 0) (e (1, 0)))
    have h3 := mul _ _ _ _ h2 (hpow (1, 1) (e (1, 1)))
    have h4 := zero_add m ▸ hdeg ▸ mul 0 _ _ _ ((c0 _).2 (hPan e)) h3
    exact congr m _ _ h4 fun _ _ => rfl
  have hsum : ∀ (T : Finset (Index →₀ ℕ)), T ⊆ S →
      (fun z => ∑ e ∈ T, (P z).coeff e *
        (y z (0, 0) ^ e (0, 0) * y z (0, 1) ^ e (0, 1) *
          y z (1, 0) ^ e (1, 0) * y z (1, 1) ^ e (1, 1))) ∈ k5Ideal U m := by
    intro T
    classical
    induction T using Finset.induction with
    | empty =>
      intro _
      exact congr m _ _ (p59_ideal_zero (S := k5NormalIdx) hU m) fun _ _ => by simp
    | @insert e T' he ih =>
      intro hTS
      have h1 := hmon e (hTS (Finset.mem_insert_self e T'))
      have h2 := ih ((Finset.subset_insert e T').trans hTS)
      exact congr m _ _ (addSub m _ _ h1 h2).1 fun z _ => by
        simp [Finset.sum_insert he]
  refine congr m _ _ (hsum S Subset.rfl) fun z hz => ?_
  rw [MvPolynomial.eval_eq']
  have hsupp : (P z).support ⊆ S := fun e he =>
    (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mpr
      (by
        have hhom : (P z).IsHomogeneous m := hPhom z hz
        have hwt := hhom (MvPolynomial.mem_support_iff.mp he)
        show Finsupp.degree e = m
        rw [hdeg_sum e]
        rw [Finsupp.weight_apply,
          Finsupp.sum_fintype e (fun _ c => c • (1 : Index → ℕ) _) (fun _ => by simp)] at hwt
        simpa using hwt)
  rw [← Finset.sum_subset hsupp]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    ring
  · intro e _ hnot
    have h0 : (P z).coeff e = 0 := by
      by_contra hne; exact hnot (MvPolynomial.mem_support_iff.mpr hne)
    simp [h0]

/-! ## Clauses (6) & (7): `iteratedFDeriv` basis identity and vanishing on `{x_S = 0}` -/

private theorem p59_iteratedFDeriv_single
    (d : ℕ) (U : Set (Fin d → ℂ)) (hU : IsOpen U) :
    ∀ (m : ℕ) (f : (Fin d → ℂ) → ℂ), AnalyticOnNhd ℂ f U →
      ∀ (x : Fin d → ℂ), x ∈ U → ∀ (v : Fin m → Fin d),
        iteratedFDeriv ℂ m f x (fun r => Pi.single (v r) (1 : ℂ)) =
          (List.ofFn v).foldr k5PD f x := by
  intro m
  induction m with
  | zero =>
    intro f _ x _ v
    simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro f hf x hx v
    rw [iteratedFDeriv_succ_apply_left]
    let w : Fin m → Fin d → ℂ := fun r => Pi.single (M := fun _ : Fin d => ℂ) (v r.succ) (1 : ℂ)
    have hDiff : DifferentiableAt ℂ (iteratedFDeriv ℂ m f) x :=
      ((hf x hx).contDiffAt (n := (⊤ : WithTop ℕ∞))).differentiableAt_iteratedFDeriv (by simp)
    have hcomp := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin m => Fin d → ℂ) ℂ w).hasFDerivAt.comp x
      hDiff.hasFDerivAt
    have hstep : fderiv ℂ (iteratedFDeriv ℂ m f) x (Pi.single (M := fun _ : Fin d => ℂ) (v 0) 1) w =
        k5PD (v 0) (fun y => iteratedFDeriv ℂ m f y w) x :=
      (congrArg (fun L : (Fin d → ℂ) →L[ℂ] ℂ => L (Pi.single (M := fun _ : Fin d => ℂ) (v 0) 1))
        hcomp.fderiv).symm
    have heqOn : EqOn (fun y => iteratedFDeriv ℂ m f y w)
        ((List.ofFn (fun r : Fin m => v r.succ)).foldr k5PD f) U :=
      fun y hy => ih f hf y hy (fun r => v r.succ)
    change (fderiv ℂ (iteratedFDeriv ℂ m f) x (Pi.single (M := fun _ : Fin d => ℂ) (v 0) 1))
      (Fin.tail (fun r : Fin (m + 1) => Pi.single (M := fun _ : Fin d => ℂ) (v r) 1)) = _
    have htail : Fin.tail (fun r : Fin (m + 1) => Pi.single (M := fun _ : Fin d => ℂ) (v r) (1 : ℂ)) = w := rfl
    rw [htail, hstep, p59_k5PD_congr hU heqOn (v 0) hx]
    simp [List.ofFn_succ]

private theorem p59_multilinear_eq_zero_of_single {d m : ℕ}
    (T : ContinuousMultilinearMap ℂ (fun _ : Fin m => Fin d → ℂ) ℂ)
    (hT : ∀ v : Fin m → Fin d, T (fun r => Pi.single (v r) (1 : ℂ)) = 0) :
    T = 0 := by
  ext w
  simp only [zero_apply]
  have hrec : ∀ (k : ℕ) (hk : k ≤ m) (u : Fin m → Fin d → ℂ),
      (∀ r : Fin m, k ≤ r.1 → ∃ j : Fin d, u r = Pi.single j (1 : ℂ)) →
      T u = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ u hu
      have hall : ∀ r : Fin m, ∃ j : Fin d, u r = Pi.single j (1 : ℂ) :=
        fun r => hu r (Nat.zero_le _)
      choose v hv using hall
      have heq : u = fun r => Pi.single (v r) (1 : ℂ) := funext hv
      rw [heq]
      exact hT v
    | succ k ih =>
      intro hk u hu
      let idx : Fin m := ⟨k, hk⟩
      have hdecomp : u idx = ∑ j : Fin d, u idx j • Pi.single (M := fun _ : Fin d => ℂ) j (1 : ℂ) := by
        funext a
        simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
      rw [← Function.update_eq_self idx u, hdecomp]
      change T.toMultilinearMap (Function.update u idx
        (∑ j : Fin d, u idx j • Pi.single (M := fun _ : Fin d => ℂ) j (1 : ℂ))) = 0
      rw [T.toMultilinearMap.map_update_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [T.toMultilinearMap.map_update_smul, smul_eq_mul]
      have hz : T (Function.update u idx (Pi.single (M := fun _ : Fin d => ℂ) j (1 : ℂ))) = 0 := by
        refine ih (Nat.le_of_succ_le hk)
          (Function.update u idx (Pi.single (M := fun _ : Fin d => ℂ) j (1 : ℂ))) fun r hr => ?_
        by_cases hri : r = idx
        · subst hri; exact ⟨j, by simp [Function.update]⟩
        · have hr' : k + 1 ≤ r.1 := by
            have : r.1 ≠ k := fun h => hri (Fin.ext h)
            omega
          simpa [Function.update, hri] using hu r hr'
      change u idx j * T (Function.update u idx (Pi.single (M := fun _ : Fin d => ℂ) j (1 : ℂ))) = 0
      rw [hz, mul_zero]
  exact hrec m le_rfl w fun r hr => absurd hr (not_le_of_gt r.2)

theorem S_5_9_normal_ideal_jet_calculus_v1_v1
    (h_1 : T_5_ideal_calculus)
    (h_2 : T_5_ft13_flat_normal_v1)
    (h_3 : T_6_2_jet_vanishing_factor)
    (h_4 : T_6_jet_coeff_trunc_formula)
    (h_5 : T_5_jet_coeff_basic)
    (h_6 : T_holo_osgood)
    (h_7 : T_holo_series_differentiable)
    (h_8 : T_holo_series_fderiv) :
    T_5_9_normal_ideal_jet_calculus_v1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun d S U hU m f hf => p59_ideal_iff_vanish h_1 h_3 h_4 h_5 d S U hU m f hf
  · exact fun d S U hU m f hf hbd => p59_series_mem_ideal h_1 h_3 h_4 h_5 h_6 h_7 h_8 d S U hU m f hf hbd
  · exact fun {δ R M} hδ hR hM {h} d hh hb hid σ τ υ {q} hq {m} hm =>
      p59_ft13_normalPart_vanish_general h_2 hδ hR hM d hh hb hid σ τ υ hq hm
  · exact fun U hU m P y hPhom hPan hy => p59_eval_hom_ideal h_1 U hU m P y hPhom hPan hy
  · exact fun d S U hU {m n} f hmn hf => p59_ideal_mono h_1 hU hmn hf
  · exact fun d U hU f hf m x hx v => p59_iteratedFDeriv_single d U hU m f hf x hx v
  · intro d S U hU k f hf x hx hxS m hm
    have hfan : AnalyticOnNhd ℂ f U := p59_ideal_analytic h_1 hU hf
    refine p59_multilinear_eq_zero_of_single (iteratedFDeriv ℂ m f x) fun v => ?_
    rw [p59_iteratedFDeriv_single d U hU m f hfan x hx v]
    exact p59_ideal_to_vanish h_1 hU hf hx hxS (List.ofFn v) (by simp; omega)

end ProjectiveTwistorEinsteinGerms.Cards

end
