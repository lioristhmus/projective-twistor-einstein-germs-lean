module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_exact_fixed_sky_closed_star_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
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

/-! ### Section 0: Shared Analytic Calculus & Standard Darboux Form Primitives -/

private lemma h4b1_cont_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : Y → Z} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) :
    ContinuousAt (fun z => g (f z)) x :=
  hg.comp hf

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

private def finProj {m : ℕ} (i : Fin m) : (Fin m → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i

@[simp]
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

private lemma h4b1_atlas_same_inChart {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {i : ι}
    (hpq : AtlasSame O φ p q) (hi : AtlasInChart O q i) :
    AtlasInChart O p i ∧ atlasCoord φ p i = atlasCoord φ q i :=
  h4b1_atlas_same_trans hAtlas hpq (r := (i, atlasCoord φ q i)) ⟨hi, rfl⟩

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

/-- Select the same closed-star balls before constructing any affine
restriction. The overlap guard is computed just from the old atlas. -/
theorem S_h_4c2c_exact_fixed_sky_closed_star_cover_v1_v1
    (hH4a : T_h_4a_closed_star_and_contracts_v1) (hOsgood : T_holo_osgood) :
    T_h_4c2c_exact_fixed_sky_closed_star_cover_v1 := by
  intro Lam n0 C0 modPatch0 W_sky0 ρ_req hC0 hW0_nhds hCov0_all hρ_pos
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
  -- Step 10: Verify the closed-star ρ_req containment!
  have hClosedStar_prop : ∀ a : Fin n1,
      ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∀ b : Fin n1, ({y ∈ Metric.ball (center a) (rad a) | y ∈ C0.O (ref a) (ref b) ∧
            C0.phi (ref a) (ref b) y ∈ Metric.ball (center b) (rad b)}).Nonempty →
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
  have hPatch : ∀ (s t : Bool) (z : ℂ × ℂ), ∃ a : Fin n1,
      let τ := modPatch0 (ref a)
      let p := C0.Q 0 τ.1 τ.2 (p1p1Coord (s, t) τ z)
      (s ≠ τ.1 → z.1 ≠ 0) ∧ (t ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart C0.O p (ref a) ∧
      atlasCoord C0.phi p (ref a) ∈ Metric.ball (center a) (rad a) := by
    intro s t z
    let m := p1p1ToModel s t z
    rcases Set.mem_iUnion₂.mp (hS_cov (Set.mem_univ m)) with ⟨m0, hm0S, hm0O⟩
    let a : Fin n1 := e1.symm ⟨m0, hm0S⟩
    have ha_anc : anchor a = m0 := by simp [anchor, a]
    let τ := modPatch0 (ref a)
    have hmAff : m ∈ affDom τ := by
      dsimp only [τ, ref]; rw [ha_anc]; exact hm0O.2
    have hCond := (haffDom_iff s t z τ).mp hmAff
    have hCoordEq := haffCoord_p1p1 s t z τ hmAff
    have hSame := hQ0_same m τ.1 τ.2 (affCoord τ m) (haffCoord_inv τ m hmAff)
    have hm_in_ref : AtlasInChart C0.O (Q0_pt m) (ref a) := by
      dsimp only [ref]; rw [ha_anc]; exact hm0O.1.1
    have htr := h4b1_atlas_same_inChart hAtlas0 (h4b1_atlas_same_symm hAtlas0 hSame) hm_in_ref
    refine ⟨a,hCond.1,hCond.2,?_,?_⟩
    · change AtlasInChart C0.O (C0.Q 0 τ.1 τ.2 (p1p1Coord (s,t) τ z)) (ref a)
      rw [← hCoordEq]
      exact htr.1
    · change atlasCoord C0.phi (C0.Q 0 τ.1 τ.2 (p1p1Coord (s,t) τ z)) (ref a) ∈
        Metric.ball (center a) (rad a)
      rw [← hCoordEq, htr.2]
      dsimp only [center, rad, ref]
      rw [ha_anc]
      exact hm0O.1.2
  exact ⟨n1, ref, center, rad, fun a => ⟨hr_glob_pos,hBallSubU a⟩,
    hCov0_n1, hPatch, hClosedStar_prop⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
