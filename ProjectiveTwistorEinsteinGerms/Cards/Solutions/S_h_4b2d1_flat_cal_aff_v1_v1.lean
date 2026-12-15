module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2d1_flat_cal_aff_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H0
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
# Proof of Appendix H.4 Block B2d1 (`S_h_4b2d1_flat_cal_aff_v1_v1`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Block 3.1: Flat Contact Atlas, Skies, Affine Torsor, and `IsCalibratedAffineObject 0` -/

private abbrev p9Proj (k : Fin 5) : P9Pt →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k

private def flatUY (_ : P1P1Chart) : Set P9Pt :=
  {y : P9Pt | ‖y 1‖ < 2 ∧ ‖y 4‖ < 2}

private def flatOY (σ τ : P1P1Chart) : Set P9Pt :=
  {y ∈ flatUY σ |
    (σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖y 1‖) ∧
    (σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖y 4‖)}

private def flatSwapContact (y : P9Pt) : P9Pt :=
  ![y 0, y 4, y 3, y 2, y 1]

private def flatSwapContactCLM : P9Pt →L[ℂ] P9Pt :=
  ContinuousLinearMap.pi fun k =>
    match k with
    | ⟨0, _⟩ => p9Proj 0
    | ⟨1, _⟩ => p9Proj 4
    | ⟨2, _⟩ => p9Proj 3
    | ⟨3, _⟩ => p9Proj 2
    | ⟨4, _⟩ => p9Proj 1

private lemma flatSwapContactCLM_apply (y : P9Pt) : flatSwapContactCLM y = flatSwapContact y := by
  ext k; fin_cases k <;> rfl

private lemma flatSwapContact_invol (y : P9Pt) : flatSwapContact (flatSwapContact y) = y := by
  ext k; fin_cases k <;> rfl

private def flatPhi1 (y : P9Pt) : P9Pt :=
  ![(y 1)⁻¹ * y 0, (y 1)⁻¹, -(y 0) - y 1 * y 2, (y 1)⁻¹ * y 3, y 4]

private def flatPhi2 (y : P9Pt) : P9Pt :=
  ![(y 4)⁻¹ * y 0, y 1, (y 4)⁻¹ * y 2, -(y 0) - y 4 * y 3, (y 4)⁻¹]

private def flatPhiY (σ τ : P1P1Chart) (y : P9Pt) : P9Pt :=
  (if σ.2 = τ.2 then id else flatPhi2) ((if σ.1 = τ.1 then id else flatPhi1) y)

private def flatCY (σ τ : P1P1Chart) (y : P9Pt) : ℂ :=
  (if σ.1 = τ.1 then 1 else (y 1)⁻¹) * (if σ.2 = τ.2 then 1 else (y 4)⁻¹)

private def flatAlphaY (_ : P1P1Chart) (y : P9Pt) : P9Pt →L[ℂ] ℂ :=
  p9Proj 0 + y 2 • p9Proj 1 + y 3 • p9Proj 4

private def flatSgn (σ : P1P1Chart) : ℂ :=
  (if σ.1 then -1 else 1) * (if σ.2 then -1 else 1)

private def flatA (σ τ : P1P1Chart) (y : P9Pt) : ℂ :=
  if σ.1 = τ.1 then
    if σ.2 = τ.2 then 0 else flatSgn σ * y 2
  else
    if σ.2 = τ.2 then flatSgn σ * y 3 else flatSgn σ * (y 0 + y 1 * y 2 + y 4 * y 3)

private def flatSpin (a : Bool) (z : ℂ) : Fin 2 → ℂ :=
  if a then ![z, 1] else ![1, z]

private def flatSpinDeriv (a : Bool) : Fin 2 → ℂ :=
  if a then ![1, 0] else ![0, 1]

private def flatSkyF (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (flatSpin σ.1 q.1) (flatSpin σ.2 q.2) x

private def flatSkyD1 (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (flatSpinDeriv σ.1) (flatSpin σ.2 q.2) x

private def flatSkyD2 (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (flatSpin σ.1 q.1) (flatSpinDeriv σ.2) x

private def flatSkyPt (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : P9Pt :=
  ![flatSkyF x σ q, q.1, -flatSkyD1 x σ q, -flatSkyD2 x σ q, q.2]

private def flatQ (x : MPt) (a b : Bool) (z : ℂ × ℂ) : P1P1Chart × P9Pt :=
  let a' : Bool := if ‖z.1‖ ≤ 1 then a else !a
  let b' : Bool := if ‖z.2‖ ≤ 1 then b else !b
  let q1 : ℂ := if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹
  let q2 : ℂ := if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹
  ((a', b'), flatSkyPt x (a', b') (q1, q2))

private def flatTau (x : MPt) (_ _ : Bool) (_ : ℂ × ℂ) (σ : P1P1Chart) : ℂ :=
  x (if σ.1 then 1 else 0, if σ.2 then 1 else 0)

private def flatCalAff : CalibratedAffineTuple P1P1Chart where
  U := flatUY
  O := flatOY
  phi := flatPhiY
  alpha := flatAlphaY
  c := flatCY
  Q := flatQ
  a := flatA
  tau := flatTau
  e0 := 1
  beta0 := 1

private lemma flatAlphaY_apply (σ : P1P1Chart) (y w : P9Pt) :
    flatAlphaY σ y w = p81ContactForm y w := by
  simp [flatAlphaY, p81ContactForm]

private lemma flatPhi2_eq_swap (y : P9Pt) :
    flatPhi2 y = flatSwapContact (flatPhi1 (flatSwapContact y)) := by
  ext k; fin_cases k <;> simp [flatPhi1, flatPhi2, flatSwapContact]

private lemma flatPhi1_comm_flatPhi2 (y : P9Pt) :
    flatPhi1 (flatPhi2 y) = flatPhi2 (flatPhi1 y) := by
  ext k; fin_cases k <;> simp [flatPhi1, flatPhi2] <;> ring

private lemma flatPhi1_invol {y : P9Pt} (hy : y 1 ≠ 0) : flatPhi1 (flatPhi1 y) = y := by
  ext k; fin_cases k <;> simp [flatPhi1, hy]
  field_simp [hy]; ring

private lemma flatPhi2_invol {y : P9Pt} (hy : y 4 ≠ 0) : flatPhi2 (flatPhi2 y) = y := by
  rw [flatPhi2_eq_swap, flatPhi2_eq_swap, flatSwapContact_invol,
    flatPhi1_invol (by simpa [flatSwapContact] using hy), flatSwapContact_invol]

private lemma flatPhi1_mem_OY {σ τ : P1P1Chart} {y : P9Pt} (hy : y ∈ flatOY σ τ) (h1 : σ.1 ≠ τ.1) :
    y 1 ≠ 0 ∧ (1 / 2 : ℝ) < ‖(y 1)⁻¹‖ ∧ ‖(y 1)⁻¹‖ < 2 := by
  have hlo : (1 / 2 : ℝ) < ‖y 1‖ := hy.2.1 h1
  have hhi : ‖y 1‖ < 2 := hy.1.1
  have hne : y 1 ≠ 0 := by intro h; rw [h, norm_zero] at hlo; linarith
  refine ⟨hne, ?_, ?_⟩
  · rw [norm_inv]; rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by linarith) hhi
  · rw [norm_inv]; rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) hlo

private lemma flatPhi2_mem_OY {σ τ : P1P1Chart} {y : P9Pt} (hy : y ∈ flatOY σ τ) (h2 : σ.2 ≠ τ.2) :
    y 4 ≠ 0 ∧ (1 / 2 : ℝ) < ‖(y 4)⁻¹‖ ∧ ‖(y 4)⁻¹‖ < 2 := by
  have hlo : (1 / 2 : ℝ) < ‖y 4‖ := hy.2.2 h2
  have hhi : ‖y 4‖ < 2 := hy.1.2
  have hne : y 4 ≠ 0 := by intro h; rw [h, norm_zero] at hlo; linarith
  refine ⟨hne, ?_, ?_⟩
  · rw [norm_inv]; rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by linarith) hhi
  · rw [norm_inv]; rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) hlo

private lemma flatPhiY_mapsTo (σ τ : P1P1Chart) :
    Set.MapsTo (flatPhiY σ τ) (flatOY σ τ) (flatOY τ σ) := by
  intro y hy
  rcases σ with ⟨a1, a2⟩; rcases τ with ⟨b1, b2⟩
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2
  · subst h1 h2; simpa [flatPhiY] using hy
  · subst h1
    have h4 := flatPhi2_mem_OY hy (by simpa using h2)
    refine ⟨⟨by simpa [flatPhiY, h2, flatPhi2] using hy.1.1, by simpa [flatPhiY, h2, flatPhi2] using h4.2.2⟩,
      fun h => (h rfl).elim, fun _ => by simpa [flatPhiY, h2, flatPhi2] using h4.2.1⟩
  · subst h2
    have h1' := flatPhi1_mem_OY hy (by simpa using h1)
    refine ⟨⟨by simpa [flatPhiY, h1, flatPhi1] using h1'.2.2, by simpa [flatPhiY, h1, flatPhi1] using hy.1.2⟩,
      fun _ => by simpa [flatPhiY, h1, flatPhi1] using h1'.2.1, fun h => (h rfl).elim⟩
  · have h1' := flatPhi1_mem_OY hy (by simpa using h1)
    have h4 := flatPhi2_mem_OY hy (by simpa using h2)
    refine ⟨⟨by simpa [flatPhiY, h1, h2, flatPhi1, flatPhi2] using h1'.2.2,
      by simpa [flatPhiY, h1, h2, flatPhi1, flatPhi2] using h4.2.2⟩,
      fun _ => by simpa [flatPhiY, h1, h2, flatPhi1, flatPhi2] using h1'.2.1,
      fun _ => by simpa [flatPhiY, h1, h2, flatPhi1, flatPhi2] using h4.2.1⟩

private lemma flatPhiY_invol (σ τ : P1P1Chart) {y : P9Pt} (hy : y ∈ flatOY σ τ) :
    flatPhiY τ σ (flatPhiY σ τ y) = y := by
  rcases σ with ⟨a1, a2⟩; rcases τ with ⟨b1, b2⟩
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2
  · subst h1 h2; simp [flatPhiY]
  · subst h1
    have h4 := (flatPhi2_mem_OY hy (by simpa using h2)).1
    have h2' : b2 ≠ a2 := Ne.symm h2
    simp only [flatPhiY, ↓reduceIte, h2, h2', id_eq]
    exact flatPhi2_invol h4
  · subst h2
    have h1' := (flatPhi1_mem_OY hy (by simpa using h1)).1
    have h1s : b1 ≠ a1 := Ne.symm h1
    simp only [flatPhiY, ↓reduceIte, h1, h1s, id_eq]
    exact flatPhi1_invol h1'
  · have h1' := (flatPhi1_mem_OY hy (by simpa using h1)).1
    have h4 := (flatPhi2_mem_OY hy (by simpa using h2)).1
    have h1s : b1 ≠ a1 := Ne.symm h1
    have h2s : b2 ≠ a2 := Ne.symm h2
    simp only [flatPhiY, h1, h2, h1s, h2s, ↓reduceIte]
    rw [flatPhi1_comm_flatPhi2, flatPhi2_invol (by simpa [flatPhi1] using h4), flatPhi1_invol h1']

private lemma flatPhiY_apply_one (σ τ : P1P1Chart) (y : P9Pt) :
    flatPhiY σ τ y 1 = if σ.1 = τ.1 then y 1 else (y 1)⁻¹ := by
  by_cases h1 : σ.1 = τ.1 <;> by_cases h2 : σ.2 = τ.2 <;> simp [flatPhiY, h1, h2, flatPhi1, flatPhi2]

private lemma flatPhiY_apply_four (σ τ : P1P1Chart) (y : P9Pt) :
    flatPhiY σ τ y 4 = if σ.2 = τ.2 then y 4 else (y 4)⁻¹ := by
  by_cases h1 : σ.1 = τ.1 <;> by_cases h2 : σ.2 = τ.2 <;> simp [flatPhiY, h1, h2, flatPhi1, flatPhi2]

private lemma flat_mem_factor {a b c : Bool} {z : ℂ}
    (h1 : a ≠ b → (1 / 2 : ℝ) < ‖z‖)
    (h2 : b ≠ c → (1 / 2 : ℝ) < ‖if a = b then z else z⁻¹‖) :
    a ≠ c → (1 / 2 : ℝ) < ‖z‖ := by
  intro hac
  by_cases hab : a = b
  · have hbc : b ≠ c := hab ▸ hac
    simpa [hab] using h2 hbc
  · exact h1 hab

private lemma flatPhiY_cocycle (σ τ υ : P1P1Chart) {y : P9Pt}
    (hy : y ∈ flatOY σ τ) (hy2 : flatPhiY σ τ y ∈ flatOY τ υ) :
    y ∈ flatOY σ υ ∧ flatPhiY τ υ (flatPhiY σ τ y) = flatPhiY σ υ y := by
  have hmem : y ∈ flatOY σ υ := by
    refine ⟨hy.1, ?_, ?_⟩
    · exact flat_mem_factor hy.2.1 (by simpa [flatPhiY_apply_one] using hy2.2.1)
    · exact flat_mem_factor hy.2.2 (by simpa [flatPhiY_apply_four] using hy2.2.2)
  refine ⟨hmem, ?_⟩
  rcases σ with ⟨a1, a2⟩; rcases τ with ⟨b1, b2⟩; rcases υ with ⟨c1, c2⟩
  have hcomm : ∀ (p q r s : Bool) (w : P9Pt),
      (if p = q then id else flatPhi1) ((if r = s then id else flatPhi2) w) =
      (if r = s then id else flatPhi2) ((if p = q then id else flatPhi1) w) := by
    intro p q r s w
    split_ifs <;> simp [flatPhi1_comm_flatPhi2]
  have hf1 : ∀ (w : P9Pt), (a1 ≠ b1 → w 1 ≠ 0) →
      (if b1 = c1 then id else flatPhi1) ((if a1 = b1 then id else flatPhi1) w) =
      (if a1 = c1 then id else flatPhi1) w := by
    intro w hw
    by_cases h1 : a1 = b1
    · subst h1; simp
    · by_cases h2 : b1 = c1
      · subst h2; simp [h1]
      · have h3 : a1 = c1 := by cases a1 <;> cases b1 <;> cases c1 <;> simp_all
        subst h3
        simp only [h1, h2, ↓reduceIte, id_eq]
        exact flatPhi1_invol (hw h1)
  have hf2 : ∀ (w : P9Pt), (a2 ≠ b2 → w 4 ≠ 0) →
      (if b2 = c2 then id else flatPhi2) ((if a2 = b2 then id else flatPhi2) w) =
      (if a2 = c2 then id else flatPhi2) w := by
    intro w hw
    by_cases h1 : a2 = b2
    · subst h1; simp
    · by_cases h2 : b2 = c2
      · subst h2; simp [h1]
      · have h3 : a2 = c2 := by cases a2 <;> cases b2 <;> cases c2 <;> simp_all
        subst h3
        simp only [h1, h2, ↓reduceIte, id_eq]
        exact flatPhi2_invol (hw h1)
  have hy1 : a1 ≠ b1 → y 1 ≠ 0 := fun h => (flatPhi1_mem_OY hy h).1
  have hy4 : a2 ≠ b2 → ((if a1 = c1 then id else flatPhi1) y) 4 ≠ 0 := fun h => by
    have h4 := (flatPhi2_mem_OY hy h).1
    split_ifs <;> simpa [flatPhi1] using h4
  simp only [flatPhiY]
  rw [hcomm, hf1 y hy1, hf2 _ hy4]

private lemma flatPhi1_hasFDerivAt {y : P9Pt} (hy : y 1 ≠ 0) :
    HasFDerivAt flatPhi1
      (ContinuousLinearMap.pi fun k : Fin 5 =>
        match k with
        | ⟨0, _⟩ => (y 1)⁻¹ • p9Proj 0 - (((y 1) ^ 2)⁻¹ * y 0) • p9Proj 1
        | ⟨1, _⟩ => -((y 1) ^ 2)⁻¹ • p9Proj 1
        | ⟨2, _⟩ => -(p9Proj 0) - y 2 • p9Proj 1 - y 1 • p9Proj 2
        | ⟨3, _⟩ => (y 1)⁻¹ • p9Proj 3 - (((y 1) ^ 2)⁻¹ * y 3) • p9Proj 1
        | ⟨4, _⟩ => p9Proj 4) y := by
  have hpi : ∀ k : Fin 5, HasFDerivAt (fun w : P9Pt => w k) (p9Proj k) y :=
    fun k => (p9Proj k).hasFDerivAt
  have hinv1 : HasFDerivAt (fun w : P9Pt => (w 1)⁻¹) (-((y 1) ^ 2)⁻¹ • p9Proj 1) y :=
    (hasDerivAt_inv hy).comp_hasFDerivAt y (hpi 1)
  rw [hasFDerivAt_pi]
  intro k
  fin_cases k
  · change HasFDerivAt (fun w : P9Pt => (w 1)⁻¹ * w 0) _ y
    have h := hinv1.mul (hpi 0)
    convert h using 1
    ext v; simp [p9Proj]; ring
  · exact hinv1
  · change HasFDerivAt (fun w : P9Pt => -(w 0) - w 1 * w 2) _ y
    have h := (hpi 0).neg.sub ((hpi 1).mul (hpi 2))
    convert h using 1
    ext v; simp [p9Proj]; ring
  · change HasFDerivAt (fun w : P9Pt => (w 1)⁻¹ * w 3) _ y
    have h := hinv1.mul (hpi 3)
    convert h using 1
    ext v; simp [p9Proj]; ring
  · exact hpi 4

private lemma flatPhi1_contact {y : P9Pt} (hy : y 1 ≠ 0) (v : P9Pt) :
    p81ContactForm (flatPhi1 y) (fderiv ℂ flatPhi1 y v) = (y 1)⁻¹ * p81ContactForm y v := by
  rw [(flatPhi1_hasFDerivAt hy).fderiv]
  simp [p81ContactForm, flatPhi1, p9Proj]
  field_simp [hy]
  ring

private lemma flatPhi2_diffAt {y : P9Pt} (hy : y 4 ≠ 0) : DifferentiableAt ℂ flatPhi2 y := by
  have heq : flatPhi2 = fun w => flatSwapContactCLM (flatPhi1 (flatSwapContactCLM w)) := by
    funext w; rw [flatSwapContactCLM_apply, flatSwapContactCLM_apply, flatPhi2_eq_swap]
  rw [heq]
  exact flatSwapContactCLM.differentiableAt.comp y
    ((flatPhi1_hasFDerivAt (by simpa [flatSwapContactCLM_apply, flatSwapContact] using hy)).differentiableAt.comp y
      flatSwapContactCLM.differentiableAt)

private lemma flatPhi2_contact {y : P9Pt} (hy : y 4 ≠ 0) (v : P9Pt) :
    p81ContactForm (flatPhi2 y) (fderiv ℂ flatPhi2 y v) = (y 4)⁻¹ * p81ContactForm y v := by
  have heq : flatPhi2 = fun w => flatSwapContactCLM (flatPhi1 (flatSwapContactCLM w)) := by
    funext w; rw [flatSwapContactCLM_apply, flatSwapContactCLM_apply, flatPhi2_eq_swap]
  have h1 : HasFDerivAt flatPhi1 (fderiv ℂ flatPhi1 (flatSwapContactCLM y)) (flatSwapContactCLM y) :=
    (flatPhi1_hasFDerivAt (by simpa [flatSwapContactCLM_apply, flatSwapContact] using hy)).differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt flatPhi2
      (flatSwapContactCLM.comp ((fderiv ℂ flatPhi1 (flatSwapContactCLM y)).comp flatSwapContactCLM)) y := by
    rw [heq]
    exact flatSwapContactCLM.hasFDerivAt.comp y (h1.comp y flatSwapContactCLM.hasFDerivAt)
  rw [hcomp.fderiv]
  have hswap_form : ∀ u w : P9Pt, p81ContactForm (flatSwapContact u) (flatSwapContact w) = p81ContactForm u w :=
    fun u w => by simp [p81ContactForm, flatSwapContact]; ring
  rw [flatPhi2_eq_swap]
  simp only [ContinuousLinearMap.comp_apply, flatSwapContactCLM_apply]
  rw [hswap_form, flatPhi1_contact (by simpa [flatSwapContact] using hy), hswap_form]
  simp [flatSwapContact]

private lemma flat_isHoloAtlas : IsHoloAtlas 5 flatUY flatOY flatPhiY := by
  have hUYopen : ∀ σ, IsOpen (flatUY σ) := fun _ =>
    (isOpen_lt (continuous_norm.comp (continuous_apply 1)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const)
  have hOYopen : ∀ σ τ, IsOpen (flatOY σ τ) := fun σ τ => by
    refine (hUYopen σ).inter (IsOpen.inter ?_ ?_)
    · change IsOpen {y : P9Pt | σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖y 1‖}
      by_cases h1 : σ.1 = τ.1
      · have hs : {y : P9Pt | σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖y 1‖} = Set.univ := by ext y; simp [h1]
        rw [hs]; exact isOpen_univ
      · have hs : {y : P9Pt | σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖y 1‖} = {y : P9Pt | (1 / 2 : ℝ) < ‖y 1‖} := by
          ext y; simp [h1]
        rw [hs]; exact isOpen_lt continuous_const (continuous_norm.comp (continuous_apply (1 : Fin 5)))
    · change IsOpen {y : P9Pt | σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖y 4‖}
      by_cases h2 : σ.2 = τ.2
      · have hs : {y : P9Pt | σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖y 4‖} = Set.univ := by ext y; simp [h2]
        rw [hs]; exact isOpen_univ
      · have hs : {y : P9Pt | σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖y 4‖} = {y : P9Pt | (1 / 2 : ℝ) < ‖y 4‖} := by
          ext y; simp [h2]
        rw [hs]; exact isOpen_lt continuous_const (continuous_norm.comp (continuous_apply (4 : Fin 5)))
  have hDiffOn : ∀ σ τ, DifferentiableOn ℂ (flatPhiY σ τ) (flatOY σ τ) := by
    intro σ τ y hy
    rcases σ with ⟨a1, a2⟩; rcases τ with ⟨b1, b2⟩
    by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2
    · subst h1 h2
      have heq : flatPhiY (a1, a2) (a1, a2) = id := by funext w; simp [flatPhiY]
      rw [heq]; exact differentiableAt_id.differentiableWithinAt
    · subst h1
      have h4 := (flatPhi2_mem_OY hy (by simpa using h2)).1
      have heq : flatPhiY (a1, a2) (a1, b2) = flatPhi2 := by funext w; simp [flatPhiY, h2]
      rw [heq]; exact (flatPhi2_diffAt h4).differentiableWithinAt
    · subst h2
      have h1' := (flatPhi1_mem_OY hy (by simpa using h1)).1
      have heq : flatPhiY (a1, a2) (b1, a2) = flatPhi1 := by funext w; simp [flatPhiY, h1]
      rw [heq]; exact (flatPhi1_hasFDerivAt h1').differentiableAt.differentiableWithinAt
    · have h1' := (flatPhi1_mem_OY hy (by simpa using h1)).1
      have h4 := (flatPhi2_mem_OY hy (by simpa using h2)).1
      have heq : flatPhiY (a1, a2) (b1, b2) = fun w => flatPhi2 (flatPhi1 w) := by
        funext w; simp [flatPhiY, h1, h2]
      rw [heq]
      exact ((flatPhi2_diffAt (by simpa [flatPhi1] using h4)).comp y
        (flatPhi1_hasFDerivAt h1').differentiableAt).differentiableWithinAt
  refine ⟨hUYopen, fun σ τ => ⟨hOYopen σ τ, fun _ h => h.1⟩,
    fun σ => ⟨by ext y; simp [flatOY], fun y _ => by simp [flatPhiY]⟩,
    hDiffOn, flatPhiY_mapsTo, fun σ τ y hy => flatPhiY_invol σ τ hy,
    fun σ τ υ y hy hy2 => flatPhiY_cocycle σ τ υ hy hy2, fun σ τ x hx y hy hseq => ?_⟩
  obtain ⟨s, hs, hsx, hsy⟩ := hseq
  have hx1 : σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖x 1‖ := by
    intro h1
    have hprod : ∀ m, (s m) 1 * (flatPhiY σ τ (s m)) 1 = 1 := fun m => by
      have hne := (flatPhi1_mem_OY (hs m) h1).1
      by_cases h2 : σ.2 = τ.2 <;> simp [flatPhiY, h1, h2, flatPhi1, flatPhi2, hne]
    have htend : Filter.Tendsto (fun m => (s m) 1 * (flatPhiY σ τ (s m)) 1)
        Filter.atTop (nhds (x 1 * y 1)) :=
      ((continuous_apply 1).continuousAt.tendsto.comp hsx).mul
        ((continuous_apply 1).continuousAt.tendsto.comp hsy)
    have hxy : x 1 * y 1 = 1 := tendsto_nhds_unique htend (by simp [hprod])
    have hnorm : ‖x 1‖ * ‖y 1‖ = 1 := by rw [← norm_mul, hxy, norm_one]
    have hy1 : ‖y 1‖ < 2 := hy.1
    have hxpos : 0 < ‖x 1‖ := by
      rcases lt_or_eq_of_le (norm_nonneg (x 1)) with h | h
      · exact h
      · rw [← h, zero_mul] at hnorm; linarith
    nlinarith
  have hx4 : σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖x 4‖ := by
    intro h2
    have hprod : ∀ m, (s m) 4 * (flatPhiY σ τ (s m)) 4 = 1 := fun m => by
      have hne := (flatPhi2_mem_OY (hs m) h2).1
      by_cases h1 : σ.1 = τ.1 <;> simp [flatPhiY, h1, h2, flatPhi1, flatPhi2, hne]
    have htend : Filter.Tendsto (fun m => (s m) 4 * (flatPhiY σ τ (s m)) 4)
        Filter.atTop (nhds (x 4 * y 4)) :=
      ((continuous_apply 4).continuousAt.tendsto.comp hsx).mul
        ((continuous_apply 4).continuousAt.tendsto.comp hsy)
    have hxy : x 4 * y 4 = 1 := tendsto_nhds_unique htend (by simp [hprod])
    have hnorm : ‖x 4‖ * ‖y 4‖ = 1 := by rw [← norm_mul, hxy, norm_one]
    have hy4 : ‖y 4‖ < 2 := hy.2
    have hxpos : 0 < ‖x 4‖ := by
      rcases lt_or_eq_of_le (norm_nonneg (x 4)) with h | h
      · exact h
      · rw [← h, zero_mul] at hnorm; linarith
    nlinarith
  have hxO : x ∈ flatOY σ τ := ⟨hx, hx1, hx4⟩
  refine ⟨hxO, ?_⟩
  have hcont : ContinuousAt (flatPhiY σ τ) x :=
    ((hDiffOn σ τ).differentiableAt ((hOYopen σ τ).mem_nhds hxO)).continuousAt
  exact tendsto_nhds_unique (hcont.tendsto.comp hsx) hsy

private lemma flat_isHoloContact : IsHoloContact flatUY flatOY flatPhiY flatAlphaY flatCY := by
  refine ⟨⟨fun σ τ y hy => ?_, fun σ y _ => by simp [flatCY], fun σ τ υ y hy _ => ?_⟩,
    fun σ y _ => ?_, fun σ y _ h0 => ?_, fun σ y _ v hv hker => ?_, fun σ τ y hy v => ?_⟩
  · have h1 : DifferentiableAt ℂ (fun w : P9Pt => if σ.1 = τ.1 then (1 : ℂ) else (w 1)⁻¹) y := by
      by_cases h : σ.1 = τ.1
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact (p9Proj 1).differentiableAt.inv (flatPhi1_mem_OY hy h).1
    have h2 : DifferentiableAt ℂ (fun w : P9Pt => if σ.2 = τ.2 then (1 : ℂ) else (w 4)⁻¹) y := by
      by_cases h : σ.2 = τ.2
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact (p9Proj 4).differentiableAt.inv (flatPhi2_mem_OY hy h).1
    exact (h1.mul h2).differentiableWithinAt
  · have hfac : ∀ {a b c : Bool} {z : ℂ}, (a ≠ b → z ≠ 0) →
        (if b = c then (1 : ℂ) else (if a = b then z else z⁻¹)⁻¹) * (if a = b then 1 else z⁻¹) =
        (if a = c then 1 else z⁻¹) := by
      intro a b c z hz
      by_cases hab : a = b
      · subst hab; simp
      · by_cases hbc : b = c
        · subst hbc; simp [hab]
        · have hac : a = c := by cases a <;> cases b <;> cases c <;> simp_all
          subst hac; simp [hab, hbc, hz hab]
    have h1 := hfac (a := σ.1) (b := τ.1) (c := υ.1) (z := y 1) (fun h => (flatPhi1_mem_OY hy h).1)
    have h2 := hfac (a := σ.2) (b := τ.2) (c := υ.2) (z := y 4) (fun h => (flatPhi2_mem_OY hy h).1)
    simp only [flatCY, flatPhiY_apply_one, flatPhiY_apply_four]
    calc ((if τ.1 = υ.1 then 1 else (if σ.1 = τ.1 then y 1 else (y 1)⁻¹)⁻¹) *
            (if τ.2 = υ.2 then 1 else (if σ.2 = τ.2 then y 4 else (y 4)⁻¹)⁻¹)) *
          ((if σ.1 = τ.1 then 1 else (y 1)⁻¹) * (if σ.2 = τ.2 then 1 else (y 4)⁻¹))
        = ((if τ.1 = υ.1 then 1 else (if σ.1 = τ.1 then y 1 else (y 1)⁻¹)⁻¹) *
            (if σ.1 = τ.1 then 1 else (y 1)⁻¹)) *
          ((if τ.2 = υ.2 then 1 else (if σ.2 = τ.2 then y 4 else (y 4)⁻¹)⁻¹) *
            (if σ.2 = τ.2 then 1 else (y 4)⁻¹)) := by ring
      _ = (if σ.1 = υ.1 then 1 else (y 1)⁻¹) * (if σ.2 = υ.2 then 1 else (y 4)⁻¹) := by rw [h1, h2]
  · have hfderiv : HasFDerivAt (flatAlphaY σ)
        (ContinuousLinearMap.smulRight (p9Proj 2) (p9Proj 1) +
         ContinuousLinearMap.smulRight (p9Proj 3) (p9Proj 4)) y :=
      .of_isLittleOTVS <| (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun p => by
        ext v; simp [flatAlphaY, p9Proj]; ring
    exact hfderiv.differentiableAt.differentiableWithinAt
  · have hval := congrArg (fun L : P9Pt →L[ℂ] ℂ => L ![1, 0, 0, 0, 0]) h0
    simp [flatAlphaY, p9Proj] at hval
  · have hfderiv : HasFDerivAt (flatAlphaY σ)
        (ContinuousLinearMap.smulRight (p9Proj 2) (p9Proj 1) +
         ContinuousLinearMap.smulRight (p9Proj 3) (p9Proj 4)) y :=
      .of_isLittleOTVS <| (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun p => by
        ext v; simp [flatAlphaY, p9Proj]; ring
    have hfd : ∀ u w, formDeriv (flatAlphaY σ) y u w = u 2 * w 1 + u 3 * w 4 - (w 2 * u 1 + w 3 * u 4) := by
      intro u w; simp [formDeriv, hfderiv.fderiv, p9Proj]
    have hv0 : v 0 + y 2 * v 1 + y 3 * v 4 = 0 := by simpa [flatAlphaY_apply, p81ContactForm] using hv
    have hv2 : v 2 = 0 := by
      have hw := hker ![-(y 2), 1, 0, 0, 0] (by simp [flatAlphaY_apply, p81ContactForm])
      simpa [hfd] using hw
    have hv3 : v 3 = 0 := by
      have hw := hker ![-(y 3), 0, 0, 0, 1] (by simp [flatAlphaY_apply, p81ContactForm])
      simpa [hfd] using hw
    have hv1 : v 1 = 0 := by
      have hw := hker ![0, 0, 1, 0, 0] (by simp [flatAlphaY_apply, p81ContactForm])
      simpa [hfd] using hw
    have hv4 : v 4 = 0 := by
      have hw := hker ![0, 0, 0, 1, 0] (by simp [flatAlphaY_apply, p81ContactForm])
      simpa [hfd] using hw
    have hv0' : v 0 = 0 := by rw [hv1, hv4] at hv0; simpa using hv0
    ext k; fin_cases k <;> simp [hv0', hv1, hv2, hv3, hv4]
  · simp only [flatAlphaY_apply]
    rcases σ with ⟨a1, a2⟩; rcases τ with ⟨b1, b2⟩
    by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2
    · subst h1 h2
      have heq : flatPhiY (a1, a2) (a1, a2) = id := by funext w; simp [flatPhiY]
      rw [heq]; simp [flatCY]
    · subst h1
      have h4 := (flatPhi2_mem_OY hy (by simpa using h2)).1
      have heq : flatPhiY (a1, a2) (a1, b2) = flatPhi2 := by funext w; simp [flatPhiY, h2]
      rw [heq]; simpa [flatCY, h2] using flatPhi2_contact h4 v
    · subst h2
      have h1' := (flatPhi1_mem_OY hy (by simpa using h1)).1
      have heq : flatPhiY (a1, a2) (b1, a2) = flatPhi1 := by funext w; simp [flatPhiY, h1]
      rw [heq]; simpa [flatCY, h1] using flatPhi1_contact h1' v
    · have h1' := (flatPhi1_mem_OY hy (by simpa using h1)).1
      have h4 := (flatPhi2_mem_OY hy (by simpa using h2)).1
      have heq : flatPhiY (a1, a2) (b1, b2) = flatPhi2 ∘ flatPhi1 := by
        funext w; simp [flatPhiY, h1, h2]
      rw [heq]
      have hd1 := (flatPhi1_hasFDerivAt h1').differentiableAt
      have hd2 : DifferentiableAt ℂ flatPhi2 (flatPhi1 y) :=
        flatPhi2_diffAt (y := flatPhi1 y) (by simpa [flatPhi1] using h4)
      rw [fderiv_comp y hd2 hd1, ContinuousLinearMap.comp_apply, Function.comp_apply,
        flatPhi2_contact (y := flatPhi1 y) (by simpa [flatPhi1] using h4), flatPhi1_contact h1']
      simp [flatPhi1, flatCY, h1, h2]; ring

private lemma flat_rayKod_expand (lam pi : Fin 2 → ℂ) (x : MPt) :
    rayKodModel lam pi x =
      x (0, 0) * lam 1 * pi 1 - x (0, 1) * lam 1 * pi 0 -
      x (1, 0) * lam 0 * pi 1 + x (1, 1) * lam 0 * pi 0 := by
  simp [rayKodModel, Fintype.sum_prod_type, Fin.sum_univ_two,
    FixedTangent.metric, FixedTangent.epsilonLower]
  ring

private lemma flatSkyPt_trans1 (x : MPt) (a b : Bool) (q : ℂ × ℂ) (hq : q.1 ≠ 0) :
    flatPhi1 (flatSkyPt x (a, b) q) = flatSkyPt x (!a, b) (q.1⁻¹, q.2) := by
  cases a <;> cases b <;> ext k <;> fin_cases k <;>
    simp [flatPhi1, flatSkyPt, flatSkyF, flatSkyD1, flatSkyD2, flat_rayKod_expand, flatSpin, flatSpinDeriv] <;>
    field_simp [hq] <;> ring

private lemma flatSkyPt_trans2 (x : MPt) (a b : Bool) (q : ℂ × ℂ) (hq : q.2 ≠ 0) :
    flatPhi2 (flatSkyPt x (a, b) q) = flatSkyPt x (a, !b) (q.1, q.2⁻¹) := by
  cases a <;> cases b <;> ext k <;> fin_cases k <;>
    simp [flatPhi2, flatSkyPt, flatSkyF, flatSkyD1, flatSkyD2, flat_rayKod_expand, flatSpin, flatSpinDeriv] <;>
    field_simp [hq] <;> ring

private lemma flatSkyPt_trans (x : MPt) (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    flatPhiY σ τ (flatSkyPt x σ q) = flatSkyPt x τ (p1p1Coord σ τ q) := by
  rcases σ with ⟨a1, a2⟩; rcases τ with ⟨b1, b2⟩
  by_cases e1 : a1 = b1 <;> by_cases e2 : a2 = b2
  · subst e1 e2; simp [flatPhiY, p1p1Coord, p1FactorCoord]
  · subst e1
    have hb2 : b2 = !a2 := by cases a2 <;> cases b2 <;> simp_all
    subst hb2
    simpa [flatPhiY, p1p1Coord, p1FactorCoord, e2] using flatSkyPt_trans2 x a1 a2 q (h2 e2)
  · subst e2
    have hb1 : b1 = !a1 := by cases a1 <;> cases b1 <;> simp_all
    subst hb1
    simpa [flatPhiY, p1p1Coord, p1FactorCoord, e1] using flatSkyPt_trans1 x a1 a2 q (h1 e1)
  · have hb1 : b1 = !a1 := by cases a1 <;> cases b1 <;> simp_all
    have hb2 : b2 = !a2 := by cases a2 <;> cases b2 <;> simp_all
    subst hb1 hb2
    simp only [flatPhiY, p1p1Coord, p1FactorCoord, e1, e2, ↓reduceIte]
    rw [flatSkyPt_trans1 x a1 a2 q (h1 e1)]
    exact flatSkyPt_trans2 x (!a1) a2 (q.1⁻¹, q.2) (h2 e2)

private lemma flatQ_inChart_iff (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart) :
    AtlasInChart flatOY (flatQ x a b z) σ ↔
      (a = σ.1 → ‖z.1‖ < 2) ∧ (a ≠ σ.1 → (1 / 2 : ℝ) < ‖z.1‖) ∧
      (b = σ.2 → ‖z.2‖ < 2) ∧ (b ≠ σ.2 → (1 / 2 : ℝ) < ‖z.2‖) := by
  simp only [AtlasInChart, flatQ, flatOY, flatUY, flatSkyPt, Set.mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : (‖(if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹)‖ < 2 ∧
      ((if ‖z.1‖ ≤ 1 then a else !a) ≠ σ.1 → (1 / 2 : ℝ) < ‖if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹‖)) ↔
      ((a = σ.1 → ‖z.1‖ < 2) ∧ (a ≠ σ.1 → (1 / 2 : ℝ) < ‖z.1‖)) := by
    by_cases hz : ‖z.1‖ ≤ 1
    · simp only [hz, ↓reduceIte]
      constructor
      · intro h; exact ⟨fun _ => h.1, fun hne => h.2 hne⟩
      · intro h; exact ⟨by linarith, fun hne => h.2 hne⟩
    · have hgt : 1 < ‖z.1‖ := lt_of_not_ge hz
      have hinv_lt : ‖z.1⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
      simp only [hz, ↓reduceIte]
      have hneq_iff : ((!a) ≠ σ.1) ↔ (a = σ.1) := by cases a <;> cases σ.1 <;> decide
      rw [hneq_iff]
      constructor
      · intro h
        refine ⟨fun heq => ?_, fun _ => by linarith⟩
        have hlo : (1 / 2 : ℝ) < ‖z.1‖⁻¹ := by simpa [norm_inv] using h.2 heq
        have h2 := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) hlo
        simpa using h2
      · intro h
        refine ⟨by linarith, fun heq => ?_⟩
        rw [norm_inv]
        have hlt : ‖z.1‖ < 2 := h.1 heq
        have h2 := inv_strictAnti₀ (by linarith : (0 : ℝ) < ‖z.1‖) hlt
        simpa [one_div] using h2
  have h2 : (‖(if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹)‖ < 2 ∧
      ((if ‖z.2‖ ≤ 1 then b else !b) ≠ σ.2 → (1 / 2 : ℝ) < ‖if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹‖)) ↔
      ((b = σ.2 → ‖z.2‖ < 2) ∧ (b ≠ σ.2 → (1 / 2 : ℝ) < ‖z.2‖)) := by
    by_cases hz : ‖z.2‖ ≤ 1
    · simp only [hz, ↓reduceIte]
      constructor
      · intro h; exact ⟨fun _ => h.1, fun hne => h.2 hne⟩
      · intro h; exact ⟨by linarith, fun hne => h.2 hne⟩
    · have hgt : 1 < ‖z.2‖ := lt_of_not_ge hz
      have hinv_lt : ‖z.2⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
      simp only [hz, ↓reduceIte]
      have hneq_iff : ((!b) ≠ σ.2) ↔ (b = σ.2) := by cases b <;> cases σ.2 <;> decide
      rw [hneq_iff]
      constructor
      · intro h
        refine ⟨fun heq => ?_, fun _ => by linarith⟩
        have hlo : (1 / 2 : ℝ) < ‖z.2‖⁻¹ := by simpa [norm_inv] using h.2 heq
        have h2 := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) hlo
        simpa using h2
      · intro h
        refine ⟨by linarith, fun heq => ?_⟩
        rw [norm_inv]
        have hlt : ‖z.2‖ < 2 := h.1 heq
        have h2 := inv_strictAnti₀ (by linarith : (0 : ℝ) < ‖z.2‖) hlt
        simpa [one_div] using h2
  constructor
  · rintro ⟨⟨ha, hb⟩, hc, hd⟩
    have h1' := h1.mp ⟨ha, hc⟩
    have h2' := h2.mp ⟨hb, hd⟩
    exact ⟨h1'.1, h1'.2, h2'.1, h2'.2⟩
  · rintro ⟨h1a, h1b, h2a, h2b⟩
    have h1' := h1.mpr ⟨h1a, h1b⟩
    have h2' := h2.mpr ⟨h2a, h2b⟩
    exact ⟨⟨h1'.1, h2'.1⟩, h1'.2, h2'.2⟩

private lemma flatQ_atlasCoord (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart)
    (hin : AtlasInChart flatOY (flatQ x a b z) σ) :
    atlasCoord flatPhiY (flatQ x a b z) σ = flatSkyPt x σ (p1p1Coord (a, b) σ z) := by
  have hiff := (flatQ_inChart_iff x a b z σ).mp hin
  simp only [atlasCoord, flatQ]
  set a' : Bool := if ‖z.1‖ ≤ 1 then a else !a
  set b' : Bool := if ‖z.2‖ ≤ 1 then b else !b
  set q1 : ℂ := if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹
  set q2 : ℂ := if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹
  have hq1 : a' ≠ σ.1 → q1 ≠ 0 := fun hne => by
    by_cases hz : ‖z.1‖ ≤ 1
    · have ha : a ≠ σ.1 := by simpa [a', hz] using hne
      have hlo := hiff.2.1 ha
      simp only [q1, hz, ↓reduceIte]; intro h; rw [h, norm_zero] at hlo; linarith
    · have hgt : 1 < ‖z.1‖ := lt_of_not_ge hz
      simp only [q1, hz, ↓reduceIte]; intro h; rw [inv_eq_zero] at h; rw [h, norm_zero] at hgt; linarith
  have hq2 : b' ≠ σ.2 → q2 ≠ 0 := fun hne => by
    by_cases hz : ‖z.2‖ ≤ 1
    · have hb : b ≠ σ.2 := by simpa [b', hz] using hne
      have hlo := hiff.2.2.2 hb
      simp only [q2, hz, ↓reduceIte]; intro h; rw [h, norm_zero] at hlo; linarith
    · have hgt : 1 < ‖z.2‖ := lt_of_not_ge hz
      simp only [q2, hz, ↓reduceIte]; intro h; rw [inv_eq_zero] at h; rw [h, norm_zero] at hgt; linarith
  rw [flatSkyPt_trans x (a', b') σ (q1, q2) hq1 hq2]
  congr 1
  apply Prod.ext
  · change p1FactorCoord a' σ.1 q1 = p1FactorCoord a σ.1 z.1
    by_cases hz : ‖z.1‖ ≤ 1
    · simp [a', q1, hz]
    · simp only [a', q1, hz, ↓reduceIte, p1FactorCoord]
      cases a <;> cases σ.1 <;> simp
  · change p1FactorCoord b' σ.2 q2 = p1FactorCoord b σ.2 z.2
    by_cases hz : ‖z.2‖ ≤ 1
    · simp [b', q2, hz]
    · simp only [b', q2, hz, ↓reduceIte, p1FactorCoord]
      cases b <;> cases σ.2 <;> simp

private lemma flatQ_atlasCoord_eventually (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart)
    (hin : AtlasInChart flatOY (flatQ x a b z) σ) :
    (∀ᶠ y : MPt × (ℂ × ℂ) in 𝓝 (x, z),
      AtlasInChart flatOY (flatQ y.1 a b y.2) σ ∧
      atlasCoord flatPhiY (flatQ y.1 a b y.2) σ = flatSkyPt y.1 σ (p1p1Coord (a, b) σ y.2)) := by
  have hiff := (flatQ_inChart_iff x a b z σ).mp hin
  set S : Set (MPt × (ℂ × ℂ)) :=
    {y | (a = σ.1 → ‖y.2.1‖ < 2) ∧ (a ≠ σ.1 → (1 / 2 : ℝ) < ‖y.2.1‖) ∧
         (b = σ.2 → ‖y.2.2‖ < 2) ∧ (b ≠ σ.2 → (1 / 2 : ℝ) < ‖y.2.2‖)}
  have hSopen : IsOpen S := by
    refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_))
    · change IsOpen {y : MPt × (ℂ × ℂ) | a = σ.1 → ‖y.2.1‖ < 2}
      by_cases h : a = σ.1
      · have hs : {y : MPt × (ℂ × ℂ) | a = σ.1 → ‖y.2.1‖ < 2} = {y | ‖y.2.1‖ < 2} := by ext y; simp [h]
        rw [hs]; exact isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
      · have hs : {y : MPt × (ℂ × ℂ) | a = σ.1 → ‖y.2.1‖ < 2} = Set.univ := by ext y; simp [h]
        rw [hs]; exact isOpen_univ
    · change IsOpen {y : MPt × (ℂ × ℂ) | a ≠ σ.1 → (1 / 2 : ℝ) < ‖y.2.1‖}
      by_cases h : a = σ.1
      · have hs : {y : MPt × (ℂ × ℂ) | a ≠ σ.1 → (1 / 2 : ℝ) < ‖y.2.1‖} = Set.univ := by ext y; simp [h]
        rw [hs]; exact isOpen_univ
      · have hs : {y : MPt × (ℂ × ℂ) | a ≠ σ.1 → (1 / 2 : ℝ) < ‖y.2.1‖} = {y | (1 / 2 : ℝ) < ‖y.2.1‖} := by
          ext y; simp [h]
        rw [hs]; exact isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.comp continuous_snd))
    · change IsOpen {y : MPt × (ℂ × ℂ) | b = σ.2 → ‖y.2.2‖ < 2}
      by_cases h : b = σ.2
      · have hs : {y : MPt × (ℂ × ℂ) | b = σ.2 → ‖y.2.2‖ < 2} = {y | ‖y.2.2‖ < 2} := by ext y; simp [h]
        rw [hs]; exact isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const
      · have hs : {y : MPt × (ℂ × ℂ) | b = σ.2 → ‖y.2.2‖ < 2} = Set.univ := by ext y; simp [h]
        rw [hs]; exact isOpen_univ
    · change IsOpen {y : MPt × (ℂ × ℂ) | b ≠ σ.2 → (1 / 2 : ℝ) < ‖y.2.2‖}
      by_cases h : b = σ.2
      · have hs : {y : MPt × (ℂ × ℂ) | b ≠ σ.2 → (1 / 2 : ℝ) < ‖y.2.2‖} = Set.univ := by ext y; simp [h]
        rw [hs]; exact isOpen_univ
      · have hs : {y : MPt × (ℂ × ℂ) | b ≠ σ.2 → (1 / 2 : ℝ) < ‖y.2.2‖} = {y | (1 / 2 : ℝ) < ‖y.2.2‖} := by
          ext y; simp [h]
        rw [hs]; exact isOpen_lt continuous_const (continuous_norm.comp (continuous_snd.comp continuous_snd))
  filter_upwards [hSopen.mem_nhds hiff] with y hy
  have hyin : AtlasInChart flatOY (flatQ y.1 a b y.2) σ := (flatQ_inChart_iff y.1 a b y.2 σ).mpr hy
  exact ⟨hyin, flatQ_atlasCoord y.1 a b y.2 σ hyin⟩

/-- Explicit differential of `(x, q) ↦ flatSkyPt x σ q`. -/
private def flatSkyPtDerivCLM (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) :
    (MPt × (ℂ × ℂ)) →L[ℂ] P9Pt :=
  ContinuousLinearMap.pi fun k =>
    match k with
    | ⟨0, _⟩ =>
        (∑ p : FixedTangent.Index, ∑ r : FixedTangent.Index,
          (FixedTangent.metric p r * (flatSpin σ.1 q.1 r.1 * flatSpin σ.2 q.2 r.2)) •
            ((ContinuousLinearMap.proj (R := ℂ) p).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)))) +
        flatSkyD1 x σ q • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) +
        flatSkyD2 x σ q • ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))
    | ⟨1, _⟩ => (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))
    | ⟨2, _⟩ =>
        -(∑ p : FixedTangent.Index, ∑ r : FixedTangent.Index,
          (FixedTangent.metric p r * (flatSpinDeriv σ.1 r.1 * flatSpin σ.2 q.2 r.2)) •
            ((ContinuousLinearMap.proj (R := ℂ) p).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)))) -
        rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x •
          ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))
    | ⟨3, _⟩ =>
        -(∑ p : FixedTangent.Index, ∑ r : FixedTangent.Index,
          (FixedTangent.metric p r * (flatSpin σ.1 q.1 r.1 * flatSpinDeriv σ.2 r.2)) •
            ((ContinuousLinearMap.proj (R := ℂ) p).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)))) -
        rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x •
          ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))
    | ⟨4, _⟩ => (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))

private lemma flatSkyPt_hasFDerivAt (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) :
    HasFDerivAt (fun y : MPt × (ℂ × ℂ) => flatSkyPt y.1 σ y.2) (flatSkyPtDerivCLM x σ q) (x, q) := by
  have hSpin : ∀ (a : Bool) (z : ℂ) (i : Fin 2),
      HasFDerivAt (fun t : ℂ => flatSpin a t i) (flatSpinDeriv a i • ContinuousLinearMap.id ℂ ℂ) z := by
    intro a z i
    cases a <;> fin_cases i
    · have h0 : HasFDerivAt (fun _ : ℂ => (1 : ℂ)) 0 z := hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) z
      have hL : (0 : ℂ →L[ℂ] ℂ) = flatSpinDeriv false 0 • ContinuousLinearMap.id ℂ ℂ := by
        ext; simp [flatSpinDeriv]
      exact hL ▸ h0
    · have h1 : HasFDerivAt (fun t : ℂ => t) (ContinuousLinearMap.id ℂ ℂ) z := hasFDerivAt_id (𝕜 := ℂ) z
      have hL : ContinuousLinearMap.id ℂ ℂ = flatSpinDeriv false 1 • ContinuousLinearMap.id ℂ ℂ := by
        ext; simp [flatSpinDeriv]
      exact hL ▸ h1
    · have h1 : HasFDerivAt (fun t : ℂ => t) (ContinuousLinearMap.id ℂ ℂ) z := hasFDerivAt_id (𝕜 := ℂ) z
      have hL : ContinuousLinearMap.id ℂ ℂ = flatSpinDeriv true 0 • ContinuousLinearMap.id ℂ ℂ := by
        ext; simp [flatSpinDeriv]
      exact hL ▸ h1
    · have h0 : HasFDerivAt (fun _ : ℂ => (1 : ℂ)) 0 z := hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) z
      have hL : (0 : ℂ →L[ℂ] ℂ) = flatSpinDeriv true 1 • ContinuousLinearMap.id ℂ ℂ := by
        ext; simp [flatSpinDeriv]
      exact hL ▸ h0
  have hq1 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => y.2.1)
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) (x, q) :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))).hasFDerivAt
  have hq2 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => y.2.2)
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) (x, q) :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))).hasFDerivAt
  have hx_p : ∀ p : FixedTangent.Index, HasFDerivAt (fun y : MPt × (ℂ × ℂ) => y.1 p)
      ((ContinuousLinearMap.proj (R := ℂ) p).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))) (x, q) :=
    fun p => ((ContinuousLinearMap.proj (R := ℂ) p).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).hasFDerivAt
  simp only [flatSkyPtDerivCLM]
  rw [hasFDerivAt_pi]
  intro k
  fin_cases k
  · change HasFDerivAt (fun y : MPt × (ℂ × ℂ) => flatSkyF y.1 σ y.2) _ (x, q)
    have hsum : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => flatSkyF y.1 σ y.2)
        (∑ p : FixedTangent.Index, ∑ r : FixedTangent.Index,
          ((FixedTangent.metric p r * (flatSpin σ.1 q.1 r.1 * flatSpin σ.2 q.2 r.2)) •
              ((ContinuousLinearMap.proj (R := ℂ) p).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))) +
            (FixedTangent.metric p r * (flatSpinDeriv σ.1 r.1 * flatSpin σ.2 q.2 r.2) * x p) •
              ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) +
            (FixedTangent.metric p r * (flatSpin σ.1 q.1 r.1 * flatSpinDeriv σ.2 r.2) * x p) •
              ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))))) (x, q) := by
      simp only [flatSkyF, rayKodModel]
      refine HasFDerivAt.fun_sum fun p _ => HasFDerivAt.fun_sum fun r _ => ?_
      have h1 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => flatSpin σ.1 y.2.1 r.1)
          ((flatSpinDeriv σ.1 r.1 • ContinuousLinearMap.id ℂ ℂ).comp
            ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, q) := by
        simpa only [Function.comp_def] using (hSpin σ.1 q.1 r.1).comp (x, q) hq1
      have h2 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => flatSpin σ.2 y.2.2 r.2)
          ((flatSpinDeriv σ.2 r.2 • ContinuousLinearMap.id ℂ ℂ).comp
            ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, q) := by
        simpa only [Function.comp_def] using (hSpin σ.2 q.2 r.2).comp (x, q) hq2
      have h123 := ((h1.mul h2).const_mul (FixedTangent.metric p r)).mul (hx_p p)
      convert h123 using 1
      apply ContinuousLinearMap.ext; rintro ⟨v, w1, w2⟩
      simp; ring
    convert hsum using 1
    apply ContinuousLinearMap.ext; rintro ⟨v, w1, w2⟩
    simp [flatSkyD1, flatSkyD2, rayKodModel, Finset.sum_add_distrib, Finset.sum_mul]
  · exact hq1
  · change HasFDerivAt (fun y : MPt × (ℂ × ℂ) => -flatSkyD1 y.1 σ y.2) _ (x, q)
    have hsum : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => -flatSkyD1 y.1 σ y.2)
        (-(∑ p : FixedTangent.Index, ∑ r : FixedTangent.Index,
          ((FixedTangent.metric p r * (flatSpinDeriv σ.1 r.1 * flatSpin σ.2 q.2 r.2)) •
              ((ContinuousLinearMap.proj (R := ℂ) p).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))) +
            (FixedTangent.metric p r * (flatSpinDeriv σ.1 r.1 * flatSpinDeriv σ.2 r.2) * x p) •
              ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))))) (x, q) := by
      simp only [flatSkyD1, rayKodModel]
      refine HasFDerivAt.neg (HasFDerivAt.fun_sum fun p _ => HasFDerivAt.fun_sum fun r _ => ?_)
      have h2 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => flatSpin σ.2 y.2.2 r.2)
          ((flatSpinDeriv σ.2 r.2 • ContinuousLinearMap.id ℂ ℂ).comp
            ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, q) := by
        simpa only [Function.comp_def] using (hSpin σ.2 q.2 r.2).comp (x, q) hq2
      have h123 := ((h2.const_mul (flatSpinDeriv σ.1 r.1)).const_mul (FixedTangent.metric p r)).mul (hx_p p)
      convert h123 using 1
      apply ContinuousLinearMap.ext; rintro ⟨v, w1, w2⟩
      simp; ring
    convert hsum using 1
    apply ContinuousLinearMap.ext; rintro ⟨v, w1, w2⟩
    simp [rayKodModel, Finset.sum_add_distrib, Finset.sum_mul]
    ring
  · change HasFDerivAt (fun y : MPt × (ℂ × ℂ) => -flatSkyD2 y.1 σ y.2) _ (x, q)
    have hsum : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => -flatSkyD2 y.1 σ y.2)
        (-(∑ p : FixedTangent.Index, ∑ r : FixedTangent.Index,
          ((FixedTangent.metric p r * (flatSpin σ.1 q.1 r.1 * flatSpinDeriv σ.2 r.2)) •
              ((ContinuousLinearMap.proj (R := ℂ) p).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))) +
            (FixedTangent.metric p r * (flatSpinDeriv σ.1 r.1 * flatSpinDeriv σ.2 r.2) * x p) •
              ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))))) (x, q) := by
      simp only [flatSkyD2, rayKodModel]
      refine HasFDerivAt.neg (HasFDerivAt.fun_sum fun p _ => HasFDerivAt.fun_sum fun r _ => ?_)
      have h1 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => flatSpin σ.1 y.2.1 r.1)
          ((flatSpinDeriv σ.1 r.1 • ContinuousLinearMap.id ℂ ℂ).comp
            ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, q) := by
        simpa only [Function.comp_def] using (hSpin σ.1 q.1 r.1).comp (x, q) hq1
      have h123 := ((h1.mul_const (flatSpinDeriv σ.2 r.2)).const_mul (FixedTangent.metric p r)).mul (hx_p p)
      convert h123 using 1
      apply ContinuousLinearMap.ext; rintro ⟨v, w1, w2⟩
      simp; ring
    convert hsum using 1
    apply ContinuousLinearMap.ext; rintro ⟨v, w1, w2⟩
    simp [rayKodModel, Finset.sum_add_distrib, Finset.sum_mul]
    ring
  · exact hq2

private lemma flatSkyPtDerivCLM_apply (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) (v : MPt) (w : ℂ × ℂ) :
    flatSkyPtDerivCLM x σ q (v, w) =
      ![flatSkyF v σ q + flatSkyD1 x σ q * w.1 + flatSkyD2 x σ q * w.2,
        w.1,
        -flatSkyD1 v σ q - rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x * w.2,
        -flatSkyD2 v σ q - rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x * w.1,
        w.2] := by
  ext k; fin_cases k <;>
    simp [flatSkyPtDerivCLM, flatSkyF, flatSkyD1, flatSkyD2, rayKodModel, sum_apply, smul_eq_mul]

private lemma flatSkyKod_eq (x v : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart)
    (hin : AtlasInChart flatOY (flatQ x a b z) σ) :
    skyKod flatPhiY flatAlphaY flatQ x v a b z σ = flatSkyF v σ (p1p1Coord (a, b) σ z) := by
  have hev := flatQ_atlasCoord_eventually x a b z σ hin
  have hev_x : (fun x' => atlasCoord flatPhiY (flatQ x' a b z) σ) =ᶠ[𝓝 x]
      (fun x' => flatSkyPt x' σ (p1p1Coord (a, b) σ z)) := by
    have hcont : ContinuousAt (fun x' : MPt => (x', z)) x := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.preimage_mem_nhds hev] with x' hx'
    exact hx'.2
  have hd : HasFDerivAt (fun x' : MPt => flatSkyPt x' σ (p1p1Coord (a, b) σ z))
      ((flatSkyPtDerivCLM x σ (p1p1Coord (a, b) σ z)).comp
        ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] (ℂ × ℂ)))) x := by
    have h := (flatSkyPt_hasFDerivAt x σ (p1p1Coord (a, b) σ z)).comp x
      ((hasFDerivAt_id (𝕜 := ℂ) x).prodMk (hasFDerivAt_const (p1p1Coord (a, b) σ z) x))
    exact h
  simp only [skyKod, flatAlphaY_apply, hev_x.fderiv_eq, hd.fderiv, flatQ_atlasCoord x a b z σ hin,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    zero_apply]
  rw [flatSkyPtDerivCLM_apply]
  simp [p81ContactForm]

private lemma flatQ_self_inChart (x : MPt) (a b : Bool) (z : ℂ × ℂ) :
    AtlasInChart flatOY (flatQ x a b z) (flatQ x a b z).1 := by
  rw [flatQ_inChart_iff]
  have h1 : (a = (flatQ x a b z).1.1 → ‖z.1‖ < 2) ∧ (a ≠ (flatQ x a b z).1.1 → (1 / 2 : ℝ) < ‖z.1‖) := by
    simp only [flatQ]
    by_cases hz : ‖z.1‖ ≤ 1
    · simp [hz]; linarith
    · have hgt : 1 < ‖z.1‖ := lt_of_not_ge hz
      have hne : a ≠ !a := by cases a <;> decide
      simp [hz, hne]; linarith
  have h2 : (b = (flatQ x a b z).1.2 → ‖z.2‖ < 2) ∧ (b ≠ (flatQ x a b z).1.2 → (1 / 2 : ℝ) < ‖z.2‖) := by
    simp only [flatQ]
    by_cases hz : ‖z.2‖ ≤ 1
    · simp [hz]; linarith
    · have hgt : 1 < ‖z.2‖ := lt_of_not_ge hz
      have hne : b ≠ !b := by cases b <;> decide
      simp [hz, hne]; linarith
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

private lemma flat_isSkyChartCompatible (x : MPt) :
    IsSkyChartCompatible flatOY flatPhiY (flatQ x) := by
  intro a b z a' b' z' hsame
  set q := flatQ x a b z
  set q' := flatQ x a' b' z'
  have hq'_self : AtlasInChart flatOY q' q'.1 := flatQ_self_inChart x a' b' z'
  have hcoord1 : p1p1Coord (a, b) q'.1 z = p1p1Coord (a', b') q'.1 z' := by
    apply Prod.ext
    · rcases hsame.1 with ⟨ha, hz⟩ | ⟨hne, _, hz⟩
      · simp [p1p1Coord, ha, hz]
      · have ha' : a' = !a := by cases a <;> cases a' <;> simp_all
        subst ha'
        cases hq1 : q'.1.1 <;> cases a <;> simp [p1p1Coord, p1FactorCoord, hq1, hz]
    · rcases hsame.2 with ⟨hb, hz⟩ | ⟨hne, _, hz⟩
      · simp [p1p1Coord, hb, hz]
      · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
        subst hb'
        cases hq2 : q'.1.2 <;> cases b <;> simp [p1p1Coord, p1FactorCoord, hq2, hz]
  have hq_in_q' : AtlasInChart flatOY q q'.1 := by
    rw [flatQ_inChart_iff]
    have h' := (flatQ_inChart_iff x a' b' z' q'.1).mp hq'_self
    have hfac : ∀ {u u' s : Bool} {w w' : ℂ},
        ((u = u' ∧ w = w') ∨ (u ≠ u' ∧ w ≠ 0 ∧ w' = w⁻¹)) →
        (u' = s → ‖w'‖ < 2) → (u' ≠ s → (1 / 2 : ℝ) < ‖w'‖) →
        (u = s → ‖w‖ < 2) ∧ (u ≠ s → (1 / 2 : ℝ) < ‖w‖) := by
      intro u u' s w w' hs hhi hlo
      rcases hs with ⟨rfl, rfl⟩ | ⟨hne, hw0, hw'⟩
      · exact ⟨hhi, hlo⟩
      · have hu' : u' = !u := by cases u <;> cases u' <;> simp_all
        subst hu'
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have hne' : (!u) ≠ s := by cases u <;> cases s <;> simp_all
          have h1 : (1 / 2 : ℝ) < ‖w‖⁻¹ := by simpa [hw', norm_inv] using hlo hne'
          simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
        · have heq' : (!u) = s := by cases u <;> cases s <;> simp_all
          have h1 : ‖w‖⁻¹ < 2 := by simpa [hw', norm_inv] using hhi heq'
          have hpos : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw0)
          simpa [one_div] using inv_strictAnti₀ hpos h1
    have hm1 := hfac hsame.1 h'.1 h'.2.1
    have hm2 := hfac hsame.2 h'.2.2.1 h'.2.2.2
    exact ⟨hm1.1, hm1.2, hm2.1, hm2.2⟩
  refine ⟨hq_in_q', ?_⟩
  have hL := flatQ_atlasCoord x a b z q'.1 hq_in_q'
  have hR := flatQ_atlasCoord x a' b' z' q'.1 hq'_self
  have hR' : flatPhiY q'.1 q'.1 q'.2 = q'.2 := by simp [flatPhiY]
  change atlasCoord flatPhiY q q'.1 = q'.2
  rw [hL, hcoord1, ← hR, atlasCoord, hR']

private lemma flat_isSkyEmbedding (x : MPt) :
    IsSkyEmbedding flatOY flatPhiY (flatQ x) := by
  refine ⟨fun a b z a' b' z' hsame => ?_, fun a b z σ hin => ?_⟩
  · set σ := (flatQ x a' b' z').1
    have hin1 : AtlasInChart flatOY (flatQ x a b z) σ := hsame.1
    have hin2 : AtlasInChart flatOY (flatQ x a' b' z') σ := flatQ_self_inChart x a' b' z'
    have hcoord : flatSkyPt x σ (p1p1Coord (a, b) σ z) = flatSkyPt x σ (p1p1Coord (a', b') σ z') := by
      have h1 := flatQ_atlasCoord x a b z σ hin1
      have h2 := flatQ_atlasCoord x a' b' z' σ hin2
      have h3 : atlasCoord flatPhiY (flatQ x a' b' z') σ = (flatQ x a' b' z').2 := by
        simp [atlasCoord, flatPhiY, σ]
      rw [← h1, ← h2, h3]; exact hsame.2
    have h1eq : p1FactorCoord a σ.1 z.1 = p1FactorCoord a' σ.1 z'.1 := by
      simpa [flatSkyPt, p1p1Coord] using congrArg (fun p : P9Pt => p 1) hcoord
    have h2eq : p1FactorCoord b σ.2 z.2 = p1FactorCoord b' σ.2 z'.2 := by
      simpa [flatSkyPt, p1p1Coord] using congrArg (fun p : P9Pt => p 4) hcoord
    have hiff1 := (flatQ_inChart_iff x a b z σ).mp hin1
    have hiff2 := (flatQ_inChart_iff x a' b' z' σ).mp hin2
    have hfac : ∀ {u u' s : Bool} {w w' : ℂ},
        p1FactorCoord u s w = p1FactorCoord u' s w' →
        (u ≠ s → (1 / 2 : ℝ) < ‖w‖) → (u' ≠ s → (1 / 2 : ℝ) < ‖w'‖) →
        (u = u' ∧ w = w') ∨ (u ≠ u' ∧ w ≠ 0 ∧ w' = w⁻¹) := by
      intro u u' s w w' heq h1 h2
      by_cases hu : u = u'
      · subst hu; left; refine ⟨rfl, ?_⟩
        by_cases hs : u = s
        · simpa [p1FactorCoord, hs] using heq
        · exact inv_injective (by simpa [p1FactorCoord, hs] using heq)
      · right
        by_cases hs : u = s
        · have hs' : u' ≠ s := fun h => hu (hs.trans h.symm)
          have hlo := h2 hs'
          have hw'0 : w' ≠ 0 := by intro h; rw [h, norm_zero] at hlo; linarith
          have hw : w = w'⁻¹ := by simpa [p1FactorCoord, hs, hs'] using heq
          exact ⟨hu, by rw [hw]; exact inv_ne_zero hw'0, by rw [hw, inv_inv]⟩
        · have hs' : u' = s := by cases u <;> cases u' <;> cases s <;> simp_all
          have hlo := h1 hs
          have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hlo; linarith
          have hw : w⁻¹ = w' := by simpa [p1FactorCoord, hs, hs'] using heq
          exact ⟨hu, hw0, hw.symm⟩
    exact ⟨hfac h1eq hiff1.2.1 hiff2.2.1, hfac h2eq hiff1.2.2.2 hiff2.2.2.2⟩
  · have hiff := (flatQ_inChart_iff x a b z σ).mp hin
    have hz1 : a ≠ σ.1 → z.1 ≠ 0 := fun hne h => by have := hiff.2.1 hne; rw [h, norm_zero] at this; linarith
    have hz2 : b ≠ σ.2 → z.2 ≠ 0 := fun hne h => by have := hiff.2.2.2 hne; rw [h, norm_zero] at this; linarith
    have hev := flatQ_atlasCoord_eventually x a b z σ hin
    have hev_z : (fun z' => atlasCoord flatPhiY (flatQ x a b z') σ) =ᶠ[𝓝 z]
        (fun z' => flatSkyPt x σ (p1p1Coord (a, b) σ z')) := by
      have hcont : ContinuousAt (fun z' : ℂ × ℂ => (x, z')) z := continuousAt_const.prodMk continuousAt_id
      filter_upwards [hcont.preimage_mem_nhds hev] with z' hz'; exact hz'.2
    have hd1 : HasFDerivAt (fun z' : ℂ × ℂ => p1FactorCoord a σ.1 z'.1)
        ((if a = σ.1 then (1 : ℂ) else -(z.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℂ ℂ ℂ) z := by
      by_cases h : a = σ.1
      · simp only [p1FactorCoord, h, ↓reduceIte, one_smul]
        exact (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
      · simp only [p1FactorCoord, h, ↓reduceIte]
        exact (hasDerivAt_inv (hz1 h)).comp_hasFDerivAt z (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
    have hd2 : HasFDerivAt (fun z' : ℂ × ℂ => p1FactorCoord b σ.2 z'.2)
        ((if b = σ.2 then (1 : ℂ) else -(z.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℂ ℂ ℂ) z := by
      by_cases h : b = σ.2
      · simp only [p1FactorCoord, h, ↓reduceIte, one_smul]
        exact (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
      · simp only [p1FactorCoord, h, ↓reduceIte]
        exact (hasDerivAt_inv (hz2 h)).comp_hasFDerivAt z (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
    have hcomp : HasFDerivAt (fun z' : ℂ × ℂ => flatSkyPt x σ (p1p1Coord (a, b) σ z'))
        ((flatSkyPtDerivCLM x σ (p1p1Coord (a, b) σ z)).comp
          ((0 : (ℂ × ℂ) →L[ℂ] MPt).prod
            (((if a = σ.1 then (1 : ℂ) else -(z.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
              ((if b = σ.2 then (1 : ℂ) else -(z.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℂ ℂ ℂ)))) z := by
      simpa only [Function.comp_def, p1p1Coord] using
        (flatSkyPt_hasFDerivAt x σ (p1p1Coord (a, b) σ z)).comp z
          ((hasFDerivAt_const x z).prodMk (hd1.prodMk hd2))
    intro w1 w2 hEq
    rw [hev_z.fderiv_eq, hcomp.fderiv] at hEq
    have hslot1 := congrArg (fun p : P9Pt => p 1) hEq
    have hslot4 := congrArg (fun p : P9Pt => p 4) hEq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, flatSkyPtDerivCLM_apply, Matrix.cons_val_one, Matrix.cons_val] at hslot1 hslot4
    have hc1 : (if a = σ.1 then (1 : ℂ) else -(z.1 ^ 2)⁻¹) ≠ 0 := by
      split_ifs with h
      · exact one_ne_zero
      · exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (hz1 h)))
    have hc2 : (if b = σ.2 then (1 : ℂ) else -(z.2 ^ 2)⁻¹) ≠ 0 := by
      split_ifs with h
      · exact one_ne_zero
      · exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (hz2 h)))
    exact Prod.ext (mul_left_cancel₀ hc1 hslot1) (mul_left_cancel₀ hc2 hslot4)

private lemma flat_isSkyLegendrian (x : MPt) :
    ∀ (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart), AtlasInChart flatOY (flatQ x a b z) σ →
      ∀ w : ℂ × ℂ,
        flatAlphaY σ (atlasCoord flatPhiY (flatQ x a b z) σ)
          (fderiv ℂ (fun z' => atlasCoord flatPhiY (flatQ x a b z') σ) z w) = 0 := by
  intro a b z σ hin w
  have hiff := (flatQ_inChart_iff x a b z σ).mp hin
  have hz1 : a ≠ σ.1 → z.1 ≠ 0 := fun hne h => by have := hiff.2.1 hne; rw [h, norm_zero] at this; linarith
  have hz2 : b ≠ σ.2 → z.2 ≠ 0 := fun hne h => by have := hiff.2.2.2 hne; rw [h, norm_zero] at this; linarith
  have hp1_diff : ∀ (u v : Bool) (t : ℂ), (u ≠ v → t ≠ 0) → DifferentiableAt ℂ (p1FactorCoord u v) t :=
    fun u v t ht => by
      by_cases h : u = v
      · have heq : p1FactorCoord u v = id := funext fun s => by simp [p1FactorCoord, h]
        rw [heq]; exact differentiableAt_id
      · have heq : p1FactorCoord u v = Inv.inv := funext fun s => by simp [p1FactorCoord, h]
        rw [heq]; exact differentiableAt_id.inv (ht h)
  have hev := flatQ_atlasCoord_eventually x a b z σ hin
  have hev_z : (fun z' => atlasCoord flatPhiY (flatQ x a b z') σ) =ᶠ[𝓝 z]
      (fun z' => flatSkyPt x σ (p1p1Coord (a, b) σ z')) := by
    have hcont : ContinuousAt (fun z' : ℂ × ℂ => (x, z')) z := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.preimage_mem_nhds hev] with z' hz'; exact hz'.2
  have hdp : DifferentiableAt ℂ (p1p1Coord (a, b) σ) z :=
    ((hp1_diff a σ.1 z.1 hz1).comp z differentiableAt_fst).prodMk
      ((hp1_diff b σ.2 z.2 hz2).comp z differentiableAt_snd)
  have hcomp : HasFDerivAt (fun z' : ℂ × ℂ => flatSkyPt x σ (p1p1Coord (a, b) σ z'))
      ((flatSkyPtDerivCLM x σ (p1p1Coord (a, b) σ z)).comp
        ((0 : (ℂ × ℂ) →L[ℂ] MPt).prod (fderiv ℂ (p1p1Coord (a, b) σ) z))) z := by
    simpa only [Function.comp_def] using
      (flatSkyPt_hasFDerivAt x σ (p1p1Coord (a, b) σ z)).comp z
        ((hasFDerivAt_const x z).prodMk hdp.hasFDerivAt)
  simp only [flatAlphaY_apply, flatQ_atlasCoord x a b z σ hin, hev_z.fderiv_eq, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply]
  rw [flatSkyPtDerivCLM_apply]
  simp [p81ContactForm, flatSkyPt, flatSkyF, rayKodModel]

private lemma flat_isSkyLineBundle (x : MPt) :
    ∃ s : Bool → Bool → ℂ × ℂ → P1P1Chart → ℂ,
      IsSkyLineSection flatOY flatPhiY flatCY (flatQ x) (-1) (-1) s ∧
      ∀ (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart),
        AtlasInChart flatOY (flatQ x a b z) σ → s a b z σ ≠ 0 := by
  refine ⟨fun a b z σ => (if a = σ.1 then 1 else z.1⁻¹) * (if b = σ.2 then 1 else z.2⁻¹),
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b σ z hz
    have hiff := (flatQ_inChart_iff x a b z σ).mp hz
    have hz1 : a ≠ σ.1 → z.1 ≠ 0 := fun hne h => by have := hiff.2.1 hne; rw [h, norm_zero] at this; linarith
    have hz2 : b ≠ σ.2 → z.2 ≠ 0 := fun hne h => by have := hiff.2.2.2 hne; rw [h, norm_zero] at this; linarith
    have hd1 : DifferentiableAt ℂ (fun w : ℂ × ℂ => if a = σ.1 then (1 : ℂ) else w.1⁻¹) z := by
      by_cases h : a = σ.1
      · simp [h]
      · simp only [h, ↓reduceIte]; exact differentiableAt_fst.inv (hz1 h)
    have hd2 : DifferentiableAt ℂ (fun w : ℂ × ℂ => if b = σ.2 then (1 : ℂ) else w.2⁻¹) z := by
      by_cases h : b = σ.2
      · simp [h]
      · simp only [h, ↓reduceIte]; exact differentiableAt_snd.inv (hz2 h)
    exact (hd1.mul hd2).differentiableWithinAt
  · intro a b z σ τ hinσ hinτ
    rw [flatQ_atlasCoord x a b z σ hinσ]
    have hiffσ := (flatQ_inChart_iff x a b z σ).mp hinσ
    have hiffτ := (flatQ_inChart_iff x a b z τ).mp hinτ
    have hfac : ∀ {u s t : Bool} {w : ℂ},
        (u ≠ s → (1 / 2 : ℝ) < ‖w‖) → (u ≠ t → (1 / 2 : ℝ) < ‖w‖) →
        (if u = t then (1 : ℂ) else w⁻¹) =
          (if s = t then 1 else (p1FactorCoord u s w)⁻¹) * (if u = s then 1 else w⁻¹) := by
      intro u s t w h1 h2
      by_cases hus : u = s
      · subst hus; simp [p1FactorCoord]
      · have hw0 : w ≠ 0 := by intro h; have := h1 hus; rw [h, norm_zero] at this; linarith
        by_cases hst : s = t
        · subst hst; simp [hus]
        · have hut : u = t := by cases u <;> cases s <;> cases t <;> simp_all
          subst hut; simp [p1FactorCoord, hus, hst, hw0]
    simp only [flatCY, flatSkyPt, p1p1Coord, Matrix.cons_val_one, Matrix.cons_val]
    rw [hfac hiffσ.2.1 hiffτ.2.1, hfac hiffσ.2.2.2 hiffτ.2.2.2]; ring
  · intro b z σ hz1 _ _
    rcases σ with ⟨s1, s2⟩
    cases s1 <;> cases s2 <;> cases b <;> simp [hz1]
  · intro a z σ hz2 _ _
    rcases σ with ⟨s1, s2⟩
    cases s1 <;> cases s2 <;> cases a <;> simp [hz2] <;> field_simp [hz2]
  · intro a b z σ hin
    have hiff := (flatQ_inChart_iff x a b z σ).mp hin
    have h1 : (if a = σ.1 then (1 : ℂ) else z.1⁻¹) ≠ 0 := by
      split_ifs with h
      · exact one_ne_zero
      · exact inv_ne_zero (fun hz => by have := hiff.2.1 h; rw [hz, norm_zero] at this; linarith)
    have h2 : (if b = σ.2 then (1 : ℂ) else z.2⁻¹) ≠ 0 := by
      split_ifs with h
      · exact one_ne_zero
      · exact inv_ne_zero (fun hz => by have := hiff.2.2.2 h; rw [hz, norm_zero] at this; linarith)
    exact mul_ne_zero h1 h2

private lemma flat_skyKod_inj (x : MPt) :
    ∀ v : MPt,
      (∀ (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart),
        AtlasInChart flatOY (flatQ x a b z) σ → skyKod flatPhiY flatAlphaY flatQ x v a b z σ = 0) →
      v = 0 := by
  intro v hv
  have heval : ∀ q1 q2 : ℂ, ‖q1‖ < 2 → ‖q2‖ < 2 → flatSkyF v (false, false) (q1, q2) = 0 := by
    intro q1 q2 h1 h2
    have hin : AtlasInChart flatOY (flatQ x false false (q1, q2)) (false, false) :=
      (flatQ_inChart_iff x false false (q1, q2) (false, false)).mpr ⟨fun _ => h1, fun h => (h rfl).elim,
        fun _ => h2, fun h => (h rfl).elim⟩
    have h0 := hv false false (q1, q2) (false, false) hin
    rw [flatSkyKod_eq x v false false (q1, q2) (false, false) hin] at h0
    simpa [p1p1Coord, p1FactorCoord] using h0
  have h00 := heval 0 0 (by norm_num) (by norm_num)
  have h10 := heval 1 0 (by norm_num) (by norm_num)
  have h01 := heval 0 1 (by norm_num) (by norm_num)
  have h11 := heval 1 1 (by norm_num) (by norm_num)
  simp only [flatSkyF, flat_rayKod_expand, flatSpin, Bool.false_eq_true, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h10 h01 h11
  norm_num at h00 h10 h01 h11
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination h11 - h10 - h01 + h00
  · linear_combination h00 - h10
  · linear_combination h00 - h01
  · linear_combination h00

private lemma flat_skyKod_surj (hCech : T_p1p1_cech_H0) (x : MPt) :
    ∀ s : Bool → Bool → ℂ × ℂ → P1P1Chart → ℂ,
      IsSkyLineSection flatOY flatPhiY flatCY (flatQ x) 0 0 s →
      ∃ v : MPt, ∀ (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart),
        AtlasInChart flatOY (flatQ x a b z) σ →
        s a b z σ = skyKod flatPhiY flatAlphaY flatQ x v a b z σ := by
  intro s hs
  have hInvLt : ∀ {w : ℂ}, (1 / 2 : ℝ) < ‖w‖ → ‖w⁻¹‖ < 2 := fun {w} hw => by
    rw [norm_inv]; simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) hw
  have hSameAB : ∀ (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart),
      AtlasInChart flatOY (flatQ x a b z) σ →
      s a b z σ = s σ.1 σ.2 (p1p1Coord (a, b) σ z) σ := by
    intro a b z σ hin
    rcases σ with ⟨s1, s2⟩
    have hiff := (flatQ_inChart_iff x a b z (s1, s2)).mp hin
    have hstep1 : s a b z (s1, s2) = s s1 b (p1FactorCoord a s1 z.1, z.2) (s1, s2) := by
      by_cases h1 : a = s1
      · subst h1; simp [p1FactorCoord]
      · have hlo := hiff.2.1 h1
        have hz1 : z.1 ≠ 0 := by intro h; rw [h, norm_zero] at hlo; linarith
        have hin' : AtlasInChart flatOY (flatQ x s1 b (z.1⁻¹, z.2)) (s1, s2) :=
          (flatQ_inChart_iff x s1 b (z.1⁻¹, z.2) (s1, s2)).mpr
            ⟨fun _ => hInvLt hlo, fun h => (h rfl).elim, hiff.2.2.1, hiff.2.2.2⟩
        cases a <;> cases s1
        · exact (h1 rfl).elim
        · simpa [p1FactorCoord, zpow_zero] using hs.2.2.1 b z (true, s2) hz1 hin hin'
        · have := hs.2.2.1 b (z.1⁻¹, z.2) (false, s2) (inv_ne_zero hz1) hin' (by simpa [inv_inv] using hin)
          simpa [p1FactorCoord, zpow_zero, inv_inv] using this.symm
        · exact (h1 rfl).elim
    rw [hstep1]
    set z1' := p1FactorCoord a s1 z.1
    have hz1' : ‖z1'‖ < 2 := by
      by_cases h1 : a = s1
      · simpa [z1', p1FactorCoord, h1] using hiff.1 h1
      · simpa [z1', p1FactorCoord, h1] using hInvLt (hiff.2.1 h1)
    have hin1 : AtlasInChart flatOY (flatQ x s1 b (z1', z.2)) (s1, s2) :=
      (flatQ_inChart_iff x s1 b (z1', z.2) (s1, s2)).mpr ⟨fun _ => hz1', fun h => (h rfl).elim, hiff.2.2.1, hiff.2.2.2⟩
    by_cases h2 : b = s2
    · subst h2; simp [p1p1Coord, p1FactorCoord, z1']
    · have hlo := hiff.2.2.2 h2
      have hz2 : z.2 ≠ 0 := by intro h; rw [h, norm_zero] at hlo; linarith
      have hin2 : AtlasInChart flatOY (flatQ x s1 s2 (z1', z.2⁻¹)) (s1, s2) :=
        (flatQ_inChart_iff x s1 s2 (z1', z.2⁻¹) (s1, s2)).mpr
          ⟨fun _ => hz1', fun h => (h rfl).elim, fun _ => hInvLt hlo, fun h => (h rfl).elim⟩
      cases b <;> cases s2
      · exact (h2 rfl).elim
      · simpa [p1p1Coord, p1FactorCoord, z1', zpow_zero] using hs.2.2.2 s1 (z1', z.2) (s1, true) hz2 hin1 hin2
      · have := hs.2.2.2 s1 (z1', z.2⁻¹) (s1, false) (inv_ne_zero hz2) hin2 (by simpa [inv_inv] using hin1)
        simpa [p1p1Coord, p1FactorCoord, z1', zpow_zero, inv_inv] using this.symm
      · exact (h2 rfl).elim
  let f : P1P1Chart → ℂ × ℂ → ℂ := fun σ p => s σ.1 σ.2 p σ
  have hCoch : IsP1P1Cochain0 2 f := fun σ => (hs.1 σ.1 σ.2 σ).mono fun p hp =>
    (flatQ_inChart_iff x σ.1 σ.2 p σ).mpr ⟨fun _ => hp.1.1, fun h => (h rfl).elim,
      fun _ => hp.2.1, fun h => (h rfl).elim⟩
  have hCyc : IsP1P1Cocycle0 1 1 2 f := by
    intro σ τ p hp
    have hlo1 : σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖p.1‖ := fun h => by simpa [one_div] using hp.1.2 h
    have hlo2 : σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖p.2‖ := fun h => by simpa [one_div] using hp.2.2 h
    have hinσ : AtlasInChart flatOY (flatQ x σ.1 σ.2 p) σ :=
      (flatQ_inChart_iff x σ.1 σ.2 p σ).mpr ⟨fun _ => hp.1.1, fun h => (h rfl).elim,
        fun _ => hp.2.1, fun h => (h rfl).elim⟩
    have hinτ : AtlasInChart flatOY (flatQ x σ.1 σ.2 p) τ :=
      (flatQ_inChart_iff x σ.1 σ.2 p τ).mpr ⟨fun _ => hp.1.1, hlo1, fun _ => hp.2.1, hlo2⟩
    have hc := hs.2.1 σ.1 σ.2 p σ τ hinσ hinτ
    rw [flatQ_atlasCoord x σ.1 σ.2 p σ hinσ, hSameAB σ.1 σ.2 p τ hinτ] at hc
    have hm1 : (if σ.1 = τ.1 then (1 : ℂ) else p.1 ^ (1 : ℤ)) * (if σ.1 = τ.1 then 1 else p.1⁻¹) = 1 := by
      split_ifs with h
      · simp
      · have hne : p.1 ≠ 0 := by intro h0; have := hlo1 h; rw [h0, norm_zero] at this; linarith
        simp [hne]
    have hm2 : (if σ.2 = τ.2 then (1 : ℂ) else p.2 ^ (1 : ℤ)) * (if σ.2 = τ.2 then 1 else p.2⁻¹) = 1 := by
      split_ifs with h
      · simp
      · have hne : p.2 ≠ 0 := by intro h0; have := hlo2 h; rw [h0, norm_zero] at this; linarith
        simp [hne]
    simp only [p1p1CechDelta0, p1p1Read, p1p1Mult, p1FactorMult, f]
    rw [hc]
    simp only [flatCY, flatSkyPt, p1p1Coord, p1FactorCoord, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val]
    have hmul : ((if σ.1 = τ.1 then (1 : ℂ) else p.1 ^ (1 : ℤ)) * (if σ.2 = τ.2 then 1 else p.2 ^ (1 : ℤ))) *
        ((if σ.1 = τ.1 then 1 else p.1⁻¹) * (if σ.2 = τ.2 then 1 else p.2⁻¹)) = 1 := by
      calc _ = ((if σ.1 = τ.1 then (1 : ℂ) else p.1 ^ (1 : ℤ)) * (if σ.1 = τ.1 then 1 else p.1⁻¹)) *
            ((if σ.2 = τ.2 then 1 else p.2 ^ (1 : ℤ)) * (if σ.2 = τ.2 then 1 else p.2⁻¹)) := by ring
        _ = 1 * 1 := by rw [hm1, hm2]
        _ = 1 := one_mul 1
    calc _ = (((if σ.1 = τ.1 then (1 : ℂ) else p.1 ^ (1 : ℤ)) * (if σ.2 = τ.2 then 1 else p.2 ^ (1 : ℤ))) *
            ((if σ.1 = τ.1 then 1 else p.1⁻¹) * (if σ.2 = τ.2 then 1 else p.2⁻¹))) * s σ.1 σ.2 p σ -
            s σ.1 σ.2 p σ := by ring
      _ = 1 * s σ.1 σ.2 p σ - s σ.1 σ.2 p σ := by rw [hmul]
      _ = 0 := by ring
  obtain ⟨C, hC⟩ := hCech 1 1 2 f (by norm_num) hCoch hCyc
  let v : MPt := fun p =>
    match p with
    | (0, 0) => C 1 1
    | (0, 1) => -(C 1 0)
    | (1, 0) => -(C 0 1)
    | (1, 1) => C 0 0
  refine ⟨v, fun a b z σ hin => ?_⟩
  symm
  rw [flatSkyKod_eq x v a b z σ hin, hSameAB a b z σ hin]
  have hiff := (flatQ_inChart_iff x a b z σ).mp hin
  have hdom : p1p1Coord (a, b) σ z ∈ p1p1ChartDomain 2 := by
    refine ⟨⟨?_, fun h => h.elim⟩, ⟨?_, fun h => h.elim⟩⟩
    · by_cases h1 : a = σ.1
      · simpa [p1p1Coord, p1FactorCoord, h1] using hiff.1 h1
      · simpa [p1p1Coord, p1FactorCoord, h1] using hInvLt (hiff.2.1 h1)
    · by_cases h2 : b = σ.2
      · simpa [p1p1Coord, p1FactorCoord, h2] using hiff.2.2.1 h2
      · simpa [p1p1Coord, p1FactorCoord, h2] using hInvLt (hiff.2.2.2 h2)
  change flatSkyF v σ (p1p1Coord (a, b) σ z) = f σ (p1p1Coord (a, b) σ z)
  rw [hC σ _ hdom]
  set q := p1p1Coord (a, b) σ z
  rcases σ with ⟨s1, s2⟩
  cases s1 <;> cases s2 <;>
    simp [flatSkyF, flat_rayKod_expand, flatSpin, v, p1p1PolyChart, Finset.sum_range_succ] <;> ring

private lemma flat_isSkySubmersion (x : MPt) :
    ∀ (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart), AtlasInChart flatOY (flatQ x a b z) σ →
      Function.Surjective
        (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord flatPhiY (flatQ y.1 a b y.2) σ) (x, z)) := by
  intro a b z σ hin u
  have hiff := (flatQ_inChart_iff x a b z σ).mp hin
  have hz1 : a ≠ σ.1 → z.1 ≠ 0 := fun hne h => by have := hiff.2.1 hne; rw [h, norm_zero] at this; linarith
  have hz2 : b ≠ σ.2 → z.2 ≠ 0 := fun hne h => by have := hiff.2.2.2 hne; rw [h, norm_zero] at this; linarith
  have hev := flatQ_atlasCoord_eventually x a b z σ hin
  have hev_eq : (fun y : MPt × (ℂ × ℂ) => atlasCoord flatPhiY (flatQ y.1 a b y.2) σ) =ᶠ[𝓝 (x, z)]
      (fun y : MPt × (ℂ × ℂ) => flatSkyPt y.1 σ (p1p1Coord (a, b) σ y.2)) :=
    hev.mono fun _ hy => hy.2
  have hc1 : (if a = σ.1 then (1 : ℂ) else -(z.1 ^ 2)⁻¹) ≠ 0 := by
    split_ifs with h
    · exact one_ne_zero
    · exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (hz1 h)))
  have hc2 : (if b = σ.2 then (1 : ℂ) else -(z.2 ^ 2)⁻¹) ≠ 0 := by
    split_ifs with h
    · exact one_ne_zero
    · exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (hz2 h)))
  have hd1 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => p1FactorCoord a σ.1 y.2.1)
      ((if a = σ.1 then (1 : ℂ) else -(z.1 ^ 2)⁻¹) •
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
    have hq1 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => y.2.1)
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) (x, z) :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))).hasFDerivAt
    by_cases h : a = σ.1
    · simp only [p1FactorCoord, h, ↓reduceIte, one_smul]; exact hq1
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact (hasDerivAt_inv (hz1 h)).comp_hasFDerivAt (x, z) hq1
  have hd2 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => p1FactorCoord b σ.2 y.2.2)
      ((if b = σ.2 then (1 : ℂ) else -(z.2 ^ 2)⁻¹) •
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
    have hq2 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => y.2.2)
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) (x, z) :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))).hasFDerivAt
    by_cases h : b = σ.2
    · simp only [p1FactorCoord, h, ↓reduceIte, one_smul]; exact hq2
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact (hasDerivAt_inv (hz2 h)).comp_hasFDerivAt (x, z) hq2
  have hcomp : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => flatSkyPt y.1 σ (p1p1Coord (a, b) σ y.2))
      ((flatSkyPtDerivCLM x σ (p1p1Coord (a, b) σ z)).comp
        ((ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).prod
          (((if a = σ.1 then (1 : ℂ) else -(z.1 ^ 2)⁻¹) •
              ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))).prod
            ((if b = σ.2 then (1 : ℂ) else -(z.2 ^ 2)⁻¹) •
              ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))))))) (x, z) := by
    simpa only [Function.comp_def, p1p1Coord, ContinuousLinearMap.coe_fst'] using
      (flatSkyPt_hasFDerivAt x σ (p1p1Coord (a, b) σ z)).comp (x, z)
        ((ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).hasFDerivAt.prodMk (hd1.prodMk hd2))
  set q := p1p1Coord (a, b) σ z
  set w1 : ℂ := u 1
  set w2 : ℂ := u 4
  set dw : ℂ × ℂ := (w1 / (if a = σ.1 then (1 : ℂ) else -(z.1 ^ 2)⁻¹),
    w2 / (if b = σ.2 then (1 : ℂ) else -(z.2 ^ 2)⁻¹))
  set A0 : ℂ := u 0 - flatSkyD1 x σ q * w1 - flatSkyD2 x σ q * w2
  set A2 : ℂ := -(u 2 + rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x * w2)
  set A3 : ℂ := -(u 3 + rayKodModel (flatSpinDeriv σ.1) (flatSpinDeriv σ.2) x * w1)
  let v : MPt := fun p =>
    match σ with
    | (false, false) =>
        match p with
        | (0, 0) => 0 | (0, 1) => -A2 | (1, 0) => -A3 | (1, 1) => A0 - q.1 * A2 - q.2 * A3
    | (true, false) =>
        match p with
        | (1, 0) => 0 | (1, 1) => A2 | (0, 0) => A3 | (0, 1) => -A0 + q.1 * A2 + q.2 * A3
    | (false, true) =>
        match p with
        | (0, 1) => 0 | (0, 0) => A2 | (1, 1) => A3 | (1, 0) => -A0 + q.1 * A2 + q.2 * A3
    | (true, true) =>
        match p with
        | (1, 1) => 0 | (1, 0) => -A2 | (0, 1) => -A3 | (0, 0) => A0 - q.1 * A2 - q.2 * A3
  refine ⟨(v, dw), ?_⟩
  rw [hev_eq.fderiv_eq, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
    smul_eq_mul, dw, mul_div_cancel₀ _ hc1, mul_div_cancel₀ _ hc2]
  rw [flatSkyPtDerivCLM_apply]
  have hvF : flatSkyF v σ q = A0 := by
    rcases σ with ⟨s1, s2⟩; cases s1 <;> cases s2 <;>
      simp [flatSkyF, flat_rayKod_expand, flatSpin, v] <;> ring
  have hvD1 : flatSkyD1 v σ q = A2 := by
    rcases σ with ⟨s1, s2⟩; cases s1 <;> cases s2 <;>
      simp [flatSkyD1, flat_rayKod_expand, flatSpin, flatSpinDeriv, v]
  have hvD2 : flatSkyD2 v σ q = A3 := by
    rcases σ with ⟨s1, s2⟩; cases s1 <;> cases s2 <;>
      simp [flatSkyD2, flat_rayKod_expand, flatSpin, flatSpinDeriv, v]
  ext k; fin_cases k <;> (simp [hvF, hvD1, hvD2, A0, A2, A3, w1, w2]; try ring)

private lemma flat_isSkyAt (hCech : T_p1p1_cech_H0) (x : MPt) :
    IsSkyAt flatOY flatPhiY flatAlphaY flatCY flatQ x :=
  ⟨flat_isSkyChartCompatible x, flat_isSkyEmbedding x, flat_isSkyLegendrian x,
    flat_isSkyLineBundle x, flat_skyKod_inj x, flat_skyKod_surj hCech x, flat_isSkySubmersion x⟩

private lemma flat_isSkyIncidence (hCech : T_p1p1_cech_H0) :
    IsSkyIncidence flatUY flatOY flatPhiY flatAlphaY flatCY flatQ := by
  refine ⟨flat_isHoloAtlas, flat_isHoloContact, ⟨Set.univ, Filter.univ_mem, fun a b ⟨x, z⟩ _ => ?_⟩,
    Filter.Eventually.of_forall (flat_isSkyAt hCech)⟩
  set σ := (flatQ x a b z).1
  have hin : AtlasInChart flatOY (flatQ x a b z) σ := flatQ_self_inChart x a b z
  have hev := flatQ_atlasCoord_eventually x a b z σ hin
  have hiff := (flatQ_inChart_iff x a b z σ).mp hin
  have hz1 : a ≠ σ.1 → z.1 ≠ 0 := fun hne h => by have := hiff.2.1 hne; rw [h, norm_zero] at this; linarith
  have hz2 : b ≠ σ.2 → z.2 ≠ 0 := fun hne h => by have := hiff.2.2.2 hne; rw [h, norm_zero] at this; linarith
  have hp1 : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => p1FactorCoord a σ.1 y.2.1) (x, z) := by
    by_cases h : a = σ.1
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact differentiableAt_fst.comp (x, z) differentiableAt_snd
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact (differentiableAt_fst.comp (x, z) differentiableAt_snd).inv (hz1 h)
  have hp2 : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => p1FactorCoord b σ.2 y.2.2) (x, z) := by
    by_cases h : b = σ.2
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact differentiableAt_snd.comp (x, z) differentiableAt_snd
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact (differentiableAt_snd.comp (x, z) differentiableAt_snd).inv (hz2 h)
  refine ⟨σ, hev.mono fun _ hy => hy.1, ?_⟩
  have hcomp : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => flatSkyPt y.1 σ (p1p1Coord (a, b) σ y.2)) (x, z) :=
    (flatSkyPt_hasFDerivAt x σ (p1p1Coord (a, b) σ z)).differentiableAt.comp (x, z)
      (differentiableAt_fst.prodMk (hp1.prodMk hp2))
  exact hcomp.congr_of_eventuallyEq (hev.mono fun _ hy => hy.2)

private def flatA0 (f1 f2 : Bool) (y : P9Pt) : ℂ :=
  if f1 then if f2 then y 0 + y 1 * y 2 + y 4 * y 3 else y 3
  else if f2 then y 2 else 0

private lemma flatA_eq_sgn_mul (σ τ : P1P1Chart) (y : P9Pt) :
    flatA σ τ y = flatSgn σ * flatA0 (σ.1 != τ.1) (σ.2 != τ.2) y := by
  by_cases h1 : σ.1 = τ.1 <;> by_cases h2 : σ.2 = τ.2 <;> simp [flatA, flatA0, h1, h2]

private lemma flatA0_cocycle (p1 q1 p2 q2 : Bool) (y : P9Pt)
    (h1 : p1 = true → y 1 ≠ 0) (h4 : p2 = true → y 4 ≠ 0) :
    flatA0 (xor p1 q1) (xor p2 q2) y =
      (if p1 then -1 else 1) * (if p2 then -1 else 1) *
        flatA0 q1 q2 ((if p2 then flatPhi2 else id) ((if p1 then flatPhi1 else id) y)) +
      ((if q1 then (if p1 then (y 1)⁻¹ else y 1) else 1) *
        (if q2 then (if p2 then (y 4)⁻¹ else y 4) else 1)) * flatA0 p1 p2 y := by
  cases p1 <;> cases p2
  · cases q1 <;> cases q2 <;> simp [flatA0]
  · have hy4 := h4 rfl
    cases q1 <;> cases q2 <;> simp [flatA0, flatPhi2] <;> field_simp [hy4] <;> ring
  · have hy1 := h1 rfl
    cases q1 <;> cases q2 <;> simp [flatA0, flatPhi1] <;> field_simp [hy1] <;> ring
  · have hy1 := h1 rfl; have hy4 := h4 rfl
    cases q1 <;> cases q2 <;> simp [flatA0, flatPhi1, flatPhi2] <;> field_simp [hy1, hy4] <;> ring

private lemma flat_isCalibratedAffineTorsor :
    IsCalibratedAffineTorsor flatUY flatOY flatPhiY flatCY flatA := by
  refine ⟨fun σ τ y _ => ?_, fun σ y _ => by simp [flatA], fun σ τ υ y hy _ => ?_⟩
  · have hp : ∀ k : Fin 5, DifferentiableAt ℂ (fun w : P9Pt => w k) y :=
      fun k => (p9Proj k).differentiableAt
    unfold flatA
    split_ifs
    · exact differentiableAt_const (0 : ℂ) |>.differentiableWithinAt
    · exact ((hp 2).const_mul _).differentiableWithinAt
    · exact ((hp 3).const_mul _).differentiableWithinAt
    · exact (((hp 0).add ((hp 1).mul (hp 2))).add ((hp 4).mul (hp 3))).const_mul _ |>.differentiableWithinAt
  · rcases σ with ⟨s1, s2⟩; rcases τ with ⟨t1, t2⟩; rcases υ with ⟨u1, u2⟩
    set p1 : Bool := s1 != t1
    set q1 : Bool := t1 != u1
    set p2 : Bool := s2 != t2
    set q2 : Bool := t2 != u2
    have hx1 : (s1 != u1) = xor p1 q1 := by cases s1 <;> cases t1 <;> cases u1 <;> rfl
    have hx2 : (s2 != u2) = xor p2 q2 := by cases s2 <;> cases t2 <;> cases u2 <;> rfl
    have hsgn : flatSgn (t1, t2) = flatSgn (s1, s2) * ((if p1 then -1 else 1) * (if p2 then -1 else 1)) := by
      simp only [flatSgn, p1, p2]
      cases s1 <;> cases t1 <;> cases s2 <;> cases t2 <;> norm_num
    have hphi : flatPhiY (s1, s2) (t1, t2) y = (if p2 then flatPhi2 else id) ((if p1 then flatPhi1 else id) y) := by
      simp only [flatPhiY, p1, p2]; cases s1 <;> cases t1 <;> cases s2 <;> cases t2 <;> rfl
    have hc : (flatCY (t1, t2) (u1, u2) (flatPhiY (s1, s2) (t1, t2) y))⁻¹ =
        (if q1 then (if p1 then (y 1)⁻¹ else y 1) else 1) *
          (if q2 then (if p2 then (y 4)⁻¹ else y 4) else 1) := by
      have hfac : ∀ (a b c : Bool) (z : ℂ),
          (if b = c then (1 : ℂ) else (if a = b then z else z⁻¹)⁻¹)⁻¹ =
          (if (b != c) then (if (a != b) then z⁻¹ else z) else 1) := by
        intro a b c z; cases a <;> cases b <;> cases c <;> simp
      simp only [flatCY, flatPhiY_apply_one, flatPhiY_apply_four, mul_inv, p1, q1, p2, q2]
      rw [hfac s1 t1 u1 (y 1), hfac s2 t2 u2 (y 4)]
    have hy1 : p1 = true → y 1 ≠ 0 := fun hp =>
      (flatPhi1_mem_OY hy (by simpa [p1] using hp)).1
    have hy4 : p2 = true → y 4 ≠ 0 := fun hp =>
      (flatPhi2_mem_OY hy (by simpa [p2] using hp)).1
    rw [flatA_eq_sgn_mul (s1, s2) (u1, u2) y, flatA_eq_sgn_mul (t1, t2) (u1, u2) _,
      flatA_eq_sgn_mul (s1, s2) (t1, t2) y, hx1, hx2, hsgn, hc, hphi]
    have h0 := flatA0_cocycle p1 q1 p2 q2 y hy1 hy4
    calc flatSgn (s1, s2) * flatA0 (xor p1 q1) (xor p2 q2) y
        = flatSgn (s1, s2) * ((if p1 then -1 else 1) * (if p2 then -1 else 1) *
            flatA0 q1 q2 ((if p2 then flatPhi2 else id) ((if p1 then flatPhi1 else id) y)) +
          ((if q1 then (if p1 then (y 1)⁻¹ else y 1) else 1) *
            (if q2 then (if p2 then (y 4)⁻¹ else y 4) else 1)) * flatA0 p1 p2 y) := by rw [h0]
      _ = _ := by ring

private lemma flatTau_hasFDerivAt (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart) :
    HasFDerivAt (fun y : MPt × (ℂ × ℂ) => flatTau y.1 a b y.2 σ)
      ((ContinuousLinearMap.proj (R := ℂ) (if σ.1 then (1 : Fin 2) else 0,
        if σ.2 then (1 : Fin 2) else 0)).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))) (x, z) :=
  ((ContinuousLinearMap.proj (R := ℂ) (if σ.1 then (1 : Fin 2) else 0,
    if σ.2 then (1 : Fin 2) else 0)).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).hasFDerivAt

private lemma flat_ker_dq_iff (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart)
    (hin : AtlasInChart flatOY (flatQ x a b z) σ) (v : MPt) (w : ℂ × ℂ)
    (hker : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord flatPhiY (flatQ y.1 a b y.2) σ) (x, z) (v, w) = 0) :
    w = 0 ∧
      ∀ p : FixedTangent.Index,
        v p = flatTau v a b z σ * (flatSpin σ.1 (p1p1Coord (a, b) σ z).1 p.1 *
          flatSpin σ.2 (p1p1Coord (a, b) σ z).2 p.2) := by
  have hiff := (flatQ_inChart_iff x a b z σ).mp hin
  have hz1 : a ≠ σ.1 → z.1 ≠ 0 := fun hne h => by have := hiff.2.1 hne; rw [h, norm_zero] at this; linarith
  have hz2 : b ≠ σ.2 → z.2 ≠ 0 := fun hne h => by have := hiff.2.2.2 hne; rw [h, norm_zero] at this; linarith
  have hc1 : (if a = σ.1 then (1 : ℂ) else -(z.1 ^ 2)⁻¹) ≠ 0 := by
    split_ifs with h
    · exact one_ne_zero
    · exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (hz1 h)))
  have hc2 : (if b = σ.2 then (1 : ℂ) else -(z.2 ^ 2)⁻¹) ≠ 0 := by
    split_ifs with h
    · exact one_ne_zero
    · exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (hz2 h)))
  have hev := flatQ_atlasCoord_eventually x a b z σ hin
  have hd1 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => p1FactorCoord a σ.1 y.2.1)
      ((if a = σ.1 then (1 : ℂ) else -(z.1 ^ 2)⁻¹) •
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
    have hq1 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => y.2.1)
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) (x, z) :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))).hasFDerivAt
    by_cases h : a = σ.1
    · simp only [p1FactorCoord, h, ↓reduceIte, one_smul]; exact hq1
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact (hasDerivAt_inv (hz1 h)).comp_hasFDerivAt (x, z) hq1
  have hd2 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => p1FactorCoord b σ.2 y.2.2)
      ((if b = σ.2 then (1 : ℂ) else -(z.2 ^ 2)⁻¹) •
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
    have hq2 : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => y.2.2)
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) (x, z) :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))).hasFDerivAt
    by_cases h : b = σ.2
    · simp only [p1FactorCoord, h, ↓reduceIte, one_smul]; exact hq2
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact (hasDerivAt_inv (hz2 h)).comp_hasFDerivAt (x, z) hq2
  have hcomp : HasFDerivAt (fun y : MPt × (ℂ × ℂ) => flatSkyPt y.1 σ (p1p1Coord (a, b) σ y.2))
      ((flatSkyPtDerivCLM x σ (p1p1Coord (a, b) σ z)).comp
        ((ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).prod
          (((if a = σ.1 then (1 : ℂ) else -(z.1 ^ 2)⁻¹) •
              ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))).prod
            ((if b = σ.2 then (1 : ℂ) else -(z.2 ^ 2)⁻¹) •
              ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))))))) (x, z) := by
    simpa only [Function.comp_def, p1p1Coord, ContinuousLinearMap.coe_fst'] using
      (flatSkyPt_hasFDerivAt x σ (p1p1Coord (a, b) σ z)).comp (x, z)
        ((ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).hasFDerivAt.prodMk (hd1.prodMk hd2))
  have hev_eq : (fun y : MPt × (ℂ × ℂ) => atlasCoord flatPhiY (flatQ y.1 a b y.2) σ) =ᶠ[𝓝 (x, z)]
      (fun y : MPt × (ℂ × ℂ) => flatSkyPt y.1 σ (p1p1Coord (a, b) σ y.2)) :=
    hev.mono fun _ hy => hy.2
  rw [hev_eq.fderiv_eq, hcomp.fderiv] at hker
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
    smul_eq_mul] at hker
  rw [flatSkyPtDerivCLM_apply] at hker
  have h1 : (if a = σ.1 then (1 : ℂ) else -(z.1 ^ 2)⁻¹) * w.1 = 0 := by
    simpa using congrArg (fun p : P9Pt => p 1) hker
  have h4 : (if b = σ.2 then (1 : ℂ) else -(z.2 ^ 2)⁻¹) * w.2 = 0 := by
    simpa using congrArg (fun p : P9Pt => p 4) hker
  have hw1 : w.1 = 0 := (mul_eq_zero.mp h1).resolve_left hc1
  have hw2 : w.2 = 0 := (mul_eq_zero.mp h4).resolve_left hc2
  have hw : w = 0 := Prod.ext hw1 hw2
  refine ⟨hw, ?_⟩
  have h0 : flatSkyF v σ (p1p1Coord (a, b) σ z) = 0 := by
    have := congrArg (fun p : P9Pt => p 0) hker
    simpa [hw1, hw2] using this
  have h2 : flatSkyD1 v σ (p1p1Coord (a, b) σ z) = 0 := by
    have := congrArg (fun p : P9Pt => p 2) hker
    simpa [hw1, hw2] using this
  have h3 : flatSkyD2 v σ (p1p1Coord (a, b) σ z) = 0 := by
    have := congrArg (fun p : P9Pt => p 3) hker
    simpa [hw1, hw2] using this
  set q := p1p1Coord (a, b) σ z
  intro ⟨i, j⟩
  rcases σ with ⟨s1, s2⟩
  cases s1 <;> cases s2 <;>
    simp only [flatSkyF, flatSkyD1, flatSkyD2, flat_rayKod_expand, flatSpin, flatSpinDeriv, flatTau,
      Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h2 h3 ⊢
  · fin_cases i <;> fin_cases j <;> simp
    · linear_combination -h2
    · linear_combination -h3
    · linear_combination h0 - q.1 * h2 - q.2 * h3
  · fin_cases i <;> fin_cases j <;> simp
    · linear_combination h2
    · linear_combination -h0 + q.1 * h2 + q.2 * h3
    · linear_combination h3
  · fin_cases i <;> fin_cases j <;> simp
    · linear_combination h3
    · linear_combination -h0 + q.1 * h2 + q.2 * h3
    · linear_combination h2
  · fin_cases i <;> fin_cases j <;> simp
    · linear_combination h0 - q.1 * h2 - q.2 * h3
    · linear_combination -h3
    · linear_combination -h2

private lemma flat_isCalibratedAffineSkyLift :
    IsCalibratedAffineSkyLift flatOY flatPhiY flatCY flatQ flatA flatTau := by
  refine Filter.Eventually.of_forall fun x => ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b z σ _; exact (flatTau_hasFDerivAt x a b z σ).differentiableAt
  · intro b z σ _ _ _; rfl
  · intro a z σ _ _ _; rfl
  · intro a b z σ τ hinσ _
    rw [flatQ_atlasCoord x a b z σ hinσ]
    set q := p1p1Coord (a, b) σ z
    rcases σ with ⟨s1, s2⟩; rcases τ with ⟨t1, t2⟩
    cases s1 <;> cases s2 <;> cases t1 <;> cases t2 <;>
      simp [flatTau, flatCY, flatA, flatSgn, flatSkyPt, flatSkyF, flatSkyD1, flatSkyD2,
        flat_rayKod_expand, flatSpin, flatSpinDeriv] <;> ring
  · intro a b z σ hin v w hker hne
    obtain ⟨hw, hv⟩ := flat_ker_dq_iff x a b z σ hin v w hker
    rw [(flatTau_hasFDerivAt x a b z σ).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.proj_apply]
    intro h0
    apply hne
    apply Prod.ext _ hw
    ext p
    have hp := hv p
    simp only [flatTau, h0, zero_mul] at hp
    exact hp

private lemma flat_affineVerticalPairing (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart)
    (hin : AtlasInChart flatOY (flatQ x a b z) σ) (v : MPt) (w : ℂ × ℂ)
    (hker : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord flatPhiY (flatQ y.1 a b y.2) σ) (x, z) (v, w) = 0)
    (u : MPt) :
    affineVerticalPairing flatCalAff x a b z σ v w u = metricPair FixedTangent.metric v u := by
  obtain ⟨_, hv⟩ := flat_ker_dq_iff x a b z σ hin v w hker
  simp only [affineVerticalPairing, flatCalAff, (flatTau_hasFDerivAt x a b z σ).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply,
    flatSkyKod_eq x u a b z σ hin]
  change flatTau v a b z σ * flatSkyF u σ (p1p1Coord (a, b) σ z) = metricPair FixedTangent.metric v u
  simp only [flatSkyF, rayKodModel, metricPair, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  rw [hv p, FixedTangent.metric_symmetric r p]
  ring

private lemma flat_calAff_recovers :
    CalibratedAffineRecovers flatCalAff (fun _ => FixedTangent.metric) := by
  refine ⟨fun _ _ => analyticAt_const, Filter.Eventually.of_forall fun x => ⟨?_, ?_, ?_⟩⟩
  · exact FixedTangent.metric_symmetric
  · exact (FixedTangent.metricOver_isUnit_det ℂ).ne_zero
  · intro a b z σ hin v w hker u
    exact (flat_affineVerticalPairing x a b z σ hin v w hker u).symm

/-- Any metric field equal to the constant Minkowski metric on a neighborhood of `x0` has
vanishing connection, curvature, Ricci, Schouten, and `normalProlongationLambda _ 1 x0 = 0`. -/
private lemma flat_ricci_zero_of_ev_const {g : MetricField} {x0 : Point}
    (hg : g =ᶠ[𝓝 x0] (fun _ => FixedTangent.metric)) :
    (∀ b c, WaveMetricGeometry.ricci g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x0 b c = 0) ∧
    (∀ b c, normalSchouten g x0 b c = 0) ∧
    normalProlongationLambda g (fun _ => 1) x0 = 0 := by
  have hopen : ∃ U : Set Point, IsOpen U ∧ x0 ∈ U ∧ ∀ y ∈ U, g y = FixedTangent.metric := by
    obtain ⟨U, hU, hsub⟩ := Filter.eventually_iff_exists_mem.mp hg
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    exact ⟨V, hVo, hxV, fun y hy => hsub y (hVU hy)⟩
  obtain ⟨U, hUo, hxU, hUeq⟩ := hopen
  have hshift_ev : ∀ y ∈ U, ∀ i : Index, (fun t : ℂ => g (shift y i t)) =ᶠ[𝓝 (0 : ℂ)]
      (fun _ => FixedTangent.metric) := by
    intro y hy i
    have hcont : ContinuousAt (shift y i) 0 := (CoordinateFields.continuous_shift y i).continuousAt
    filter_upwards [hcont.preimage_mem_nhds
      (by rw [CoordinateFields.shift_zero]; exact hUo.mem_nhds hy)] with t ht
    exact hUeq _ ht
  have hfirst : ∀ y ∈ U, ∀ i b c, CoordinateFields.metricFirst g y i b c = 0 := by
    intro y hy i b c
    change deriv (fun t : ℂ => g (shift y i t) b c) 0 = 0
    have hev : (fun t : ℂ => g (shift y i t) b c) =ᶠ[𝓝 (0 : ℂ)]
        (fun _ => FixedTangent.metric b c) :=
      (hshift_ev y hy i).mono fun t ht => by dsimp only at ht ⊢; rw [ht]
    rw [hev.deriv_eq, deriv_const]
  have hconn : ∀ y ∈ U, ∀ a b m,
      CoordinateFields.connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b m = 0 := by
    intro y hy a b m
    simp [CoordinateFields.connection, CoordinateCurvature.lowerConnection, hfirst y hy, Matrix.mulVec, dotProduct]
  have hdconn : ∀ k a b m,
      coordPartial k
        (fun y => CoordinateFields.connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b m)
        x0 = 0 := by
    intro k a b m
    change deriv (fun t : ℂ =>
      CoordinateFields.connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
        (shift x0 k t) a b m) 0 = 0
    have hcont : ContinuousAt (shift x0 k) 0 := (CoordinateFields.continuous_shift x0 k).continuousAt
    have hev : (fun t : ℂ =>
        CoordinateFields.connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
          (shift x0 k t) a b m) =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0) := by
      filter_upwards [hcont.preimage_mem_nhds
        (by rw [CoordinateFields.shift_zero]; exact hUo.mem_nhds hxU)] with t ht
      exact hconn _ ht a b m
    rw [hev.deriv_eq, deriv_const]
  have hcurv : ∀ a b c d,
      CoordinateFields.curvature g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x0 a b c d = 0 := by
    intro a b c d
    simp [CoordinateFields.curvature, CoordinateFields.raisedCurvature, hconn x0 hxU, hdconn]
  have hric : ∀ b c,
      WaveMetricGeometry.ricci g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x0 b c = 0 := by
    intro b c; simp [WaveMetricGeometry.ricci, hcurv]
  have hsc : WaveMetricGeometry.scalarCurvature g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x0 = 0 := by
    simp [WaveMetricGeometry.scalarCurvature, hric]
  have hsch : ∀ b c, normalSchouten g x0 b c = 0 := by
    intro b c; simp [normalSchouten, WaveMetricGeometry.schouten, hric, hsc]
  refine ⟨hric, hsch, ?_⟩
  have hgrad : normalGradient g (fun _ => 1) = fun _ => 0 := by
    funext y
    simp [normalGradient]
    ext i; simp [Matrix.mulVec, dotProduct]
  have hlap : normalLaplacian g (fun _ => 1) x0 = 0 := by
    simp [normalLaplacian, normalCovariantDerivative, hgrad, christoffelAction, hconn x0 hxU]
  have hstr : normalSchoutenTrace g x0 = 0 := by
    simp [normalSchoutenTrace, normalSchoutenSharp, Matrix.mul_apply, hsch]
  simp [normalProlongationLambda, normalProlongationRho, hgrad, hlap, hstr, metricPair]

private lemma flat_isCalibratedAffineObject
    (h57 : T_5_7_d78_projective_jet_and_root_v1)
    (hCech : T_p1p1_cech_H0) :
    IsCalibratedAffineObject 0 flatCalAff := by
  have h3b := h57.2.2.1.2.1 P1P1Chart flatCalAff (flat_isSkyIncidence hCech)
    flat_isCalibratedAffineTorsor flat_isCalibratedAffineSkyLift
    (fun a b z σ hin v w hker u => flat_affineVerticalPairing 0 a b z σ hin v w hker u)
  refine ⟨flat_isSkyIncidence hCech, ?_, ?_, flat_isCalibratedAffineTorsor, flat_isCalibratedAffineSkyLift,
    one_ne_zero, one_ne_zero, by simp [flatCalAff],
    fun a b z σ hin v w hker u => flat_affineVerticalPairing 0 a b z σ hin v w hker u, ?_, ?_⟩
  · intro b z2
    refine ⟨flatSpin b z2, ?_, fun a z1 σ hin => ?_⟩
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1
      cases b <;> simp [flatSpin] at h0 h1
    · rcases σ with ⟨s1, s2⟩
      have hiff := (flatQ_inChart_iff 0 a b (z1, z2) (s1, s2)).mp hin
      have hscale : ∃ lam : Fin 2 → ℂ, ∀ v : MPt,
          flatSkyF v (s1, s2) (p1p1Coord (a, b) (s1, s2) (z1, z2)) = rayKodModel lam (flatSpin b z2) v := by
        set c2 : ℂ := if b = s2 then 1 else z2⁻¹
        have hpi : flatSpin s2 (p1FactorCoord b s2 z2) = c2 • flatSpin b z2 := by
          by_cases h2 : b = s2
          · simp [c2, h2, p1FactorCoord]
          · have hlo := hiff.2.2.2 h2
            have hz2 : z2 ≠ 0 := by intro h; rw [h, norm_zero] at hlo; linarith
            cases b <;> cases s2 <;> ext k <;> fin_cases k <;> simp [c2, p1FactorCoord, flatSpin, hz2, h2]
        refine ⟨c2 • flatSpin s1 (p1FactorCoord a s1 z1), fun v => ?_⟩
        simp only [flatSkyF, p1p1Coord, hpi, rayKodModel, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_; ring
      obtain ⟨lam, hlam⟩ := hscale
      exact ⟨lam, fun v => (flatSkyKod_eq 0 v a b (z1, z2) (s1, s2) hin).trans (hlam v)⟩
  · intro a z1
    refine ⟨flatSpin a z1, ?_, fun b z2 σ hin => ?_⟩
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1
      cases a <;> simp [flatSpin] at h0 h1
    · rcases σ with ⟨s1, s2⟩
      have hiff := (flatQ_inChart_iff 0 a b (z1, z2) (s1, s2)).mp hin
      have hscale : ∃ pi : Fin 2 → ℂ, ∀ v : MPt,
          flatSkyF v (s1, s2) (p1p1Coord (a, b) (s1, s2) (z1, z2)) = rayKodModel (flatSpin a z1) pi v := by
        set c1 : ℂ := if a = s1 then 1 else z1⁻¹
        have hlam : flatSpin s1 (p1FactorCoord a s1 z1) = c1 • flatSpin a z1 := by
          by_cases h1 : a = s1
          · simp [c1, h1, p1FactorCoord]
          · have hlo := hiff.2.1 h1
            have hz1 : z1 ≠ 0 := by intro h; rw [h, norm_zero] at hlo; linarith
            cases a <;> cases s1 <;> ext k <;> fin_cases k <;> simp [c1, p1FactorCoord, flatSpin, hz1, h1]
        refine ⟨c1 • flatSpin s2 (p1FactorCoord b s2 z2), fun v => ?_⟩
        simp only [flatSkyF, p1p1Coord, hlam, rayKodModel, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_; ring
      obtain ⟨pi, hpi⟩ := hscale
      exact ⟨pi, fun v => (flatSkyKod_eq 0 v a b (z1, z2) (s1, s2) hin).trans (hpi v)⟩
  · obtain ⟨W, hWnhds, _, h3d, _⟩ := h3b.2.2 (fun _ => FixedTangent.metric) flat_calAff_recovers
    obtain ⟨W0, hW0sub, hW0open, h0W0⟩ := mem_nhds_iff.mp hWnhds
    refine ⟨W0, hW0open.mem_nhds h0W0, fun σ zc a b gamma z e f D Sgr hTSG u0 hu0 hgu0 => ?_⟩
    have hTSG_open : IsOpen D := hTSG.2.2.1
    have hTSG_gamma : DifferentiableOn ℂ gamma D := hTSG.2.2.2.1
    have hSchw_ev : ∀ᶠ u in 𝓝 u0,
        scalarSchwarzian (fun u => flatCalAff.tau (gamma u) a b (z u) σ) u = 2 * opticalPotential Sgr u := by
      have hcont : ContinuousAt gamma u0 := (hTSG_gamma.differentiableAt (hTSG_open.mem_nhds hu0)).continuousAt
      filter_upwards [hTSG_open.mem_nhds hu0, hcont.preimage_mem_nhds (hW0open.mem_nhds hgu0)] with u hu hgu
      have h3du := h3d σ zc a b gamma z e f D Sgr hTSG u hu (hW0sub hgu)
      have hric0 := (flat_ricci_zero_of_ev_const (g := fun _ => FixedTangent.metric) (x0 := gamma u)
        Filter.EventuallyEq.rfl).1
      have hmp0 : metricPair (Matrix.of (WaveMetricGeometry.ricci (fun _ => FixedTangent.metric)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun _ => FixedTangent.metric)) (gamma u)))
          (deriv gamma u) (deriv gamma u) = 0 := by
        simp [metricPair, Matrix.mulVec, dotProduct, hric0]
      have hsub := h3du.2.2
      rw [hmp0, neg_zero] at hsub
      exact sub_eq_zero.mp hsub
    have h3du0 := h3d σ zc a b gamma z e f D Sgr hTSG u0 hu0 (hW0sub hgu0)
    have hSchw_ana : AnalyticAt ℂ (scalarSchwarzian (fun u => flatCalAff.tau (gamma u) a b (z u) σ)) u0 := by
      have hd1 : AnalyticAt ℂ (deriv (fun u => flatCalAff.tau (gamma u) a b (z u) σ)) u0 := h3du0.1.deriv
      have hd2 : AnalyticAt ℂ (iteratedDeriv 2 (fun u => flatCalAff.tau (gamma u) a b (z u) σ)) u0 := by
        simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd1.deriv
      have hd3 : AnalyticAt ℂ (iteratedDeriv 3 (fun u => flatCalAff.tau (gamma u) a b (z u) σ)) u0 := by
        simpa [iteratedDeriv_succ] using hd2.deriv
      exact (hd3.div hd1 h3du0.2.1).sub (analyticAt_const.mul ((hd2.div hd1 h3du0.2.1).pow 2))
    have hkap_ana : AnalyticAt ℂ (opticalPotential Sgr) u0 :=
      ((analyticAt_const (v := (1 / 2 : ℂ))).mul hSchw_ana).congr
        (hSchw_ev.mono fun u hu => by dsimp only [Pi.mul_apply]; rw [hu]; ring)
    refine ⟨h3du0.1, h3du0.2.1, hSchw_ev.self_of_nhds, fun y1 y2 hy1 hy2 hy10 hWron => ?_⟩
    have h1d := h57.1.2.2.2 (opticalPotential Sgr) y1 y2 D u0 hu0 hkap_ana hy1 hy2 hy10 hWron
    exact (h57.1.2.2.1 (fun u => flatCalAff.tau (gamma u) a b (z u) σ) (fun u => y2 u / y1 u)
      (opticalPotential Sgr) u0 h3du0.1 h1d.1 hkap_ana h3du0.2.1 h1d.2.1
      (h1d.2.2.mono fun _ h => h.2.2)).mpr hSchw_ev
  · intro g hg
    have hev : g =ᶠ[𝓝 (0 : MPt)] (fun _ => FixedTangent.metric) := h3b.2.1 g _ hg flat_calAff_recovers
    exact (flat_ricci_zero_of_ev_const hev).2.2


/-! ### Block 3.1B: Darboux Normalization, Identity/Moving Physical Arrows, and Reality Involution -/

private def flatV0 : MPt :=
  Pi.single ((1 : Fin 2), (1 : Fin 2)) (1 : ℂ)

private def flatShiftContact (x : MPt) (σ : P1P1Chart) (y : P9Pt) : P9Pt :=
  ![y 0 + flatSkyF x σ (y 1, y 4), y 1,
    y 2 - flatSkyD1 x σ (y 1, y 4), y 3 - flatSkyD2 x σ (y 1, y 4), y 4]

private def flatMovAffHom : CalibratedAffineHom P1P1Chart P1P1Chart where
  base := fun x => x + flatV0
  Vsrc := flatUY
  Vtgt := flatUY
  f := fun p => (p.1, flatShiftContact flatV0 p.1 p.2)
  fInv := fun p => (p.1, flatShiftContact (-flatV0) p.1 p.2)
  unit := flatCY
  shift := fun σ τ y => flatA σ τ y + flatTau flatV0 false false (0, 0) τ

private def flatRealAffHom : CalibratedAffineHom P1P1Chart P1P1Chart where
  base := id
  Vsrc := flatUY
  Vtgt := flatUY
  f := fun p => ((p.1.2, p.1.1), flatSwapContact p.2)
  fInv := fun p => ((p.1.2, p.1.1), flatSwapContact p.2)
  unit := fun σ τ y => flatCY σ (τ.2, τ.1) y
  shift := fun σ τ y => flatA σ (τ.2, τ.1) y

private lemma flat_isDarbouxCalibratedAffine : h4IsDarbouxCalibratedAffine flatCalAff :=
  fun σ y _ w => flatAlphaY_apply σ y w

private lemma flat_jacobian_id (x : Point) :
    ActualNonlinearMetricPullback.jacobian id x = 1 := by
  ext a b
  rw [ActualNonlinearMetricPullback.jacobian_apply, fderiv_id]
  simp [Matrix.one_apply, Pi.single_apply]

private lemma flatCY_ne_zero {σ τ : P1P1Chart} {y : P9Pt} (hy : y ∈ flatOY σ τ) :
    flatCY σ τ y ≠ 0 := by
  simp only [flatCY]
  refine mul_ne_zero ?_ ?_
  · split_ifs with h1
    · exact one_ne_zero
    · exact inv_ne_zero fun h => by have := hy.2.1 h1; rw [h, norm_zero] at this; linarith
  · split_ifs with h2
    · exact one_ne_zero
    · exact inv_ne_zero fun h => by have := hy.2.2 h2; rw [h, norm_zero] at this; linarith

private lemma flat_skyLift_all (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ τ : P1P1Chart)
    (hinσ : AtlasInChart flatOY (flatQ x a b z) σ) :
    flatTau x a b z τ =
      (flatCY σ τ (atlasCoord flatPhiY (flatQ x a b z) σ))⁻¹ * flatTau x a b z σ +
        flatA σ τ (atlasCoord flatPhiY (flatQ x a b z) σ) := by
  rw [flatQ_atlasCoord x a b z σ hinσ]
  rcases σ with ⟨s1, s2⟩; rcases τ with ⟨t1, t2⟩
  cases s1 <;> cases s2 <;> cases t1 <;> cases t2 <;>
    simp [flatTau, flatCY, flatA, flatSgn, flatSkyPt, flatSkyF, flatSkyD1, flatSkyD2,
      flat_rayKod_expand, flatSpin, flatSpinDeriv] <;> ring

private lemma flat_isAtlasNbhd_full (x : MPt) :
    IsAtlasNbhd flatUY flatOY flatPhiY flatUY {p | ∃ a b z, p = flatQ x a b z} := by
  refine ⟨fun σ => ⟨flat_isHoloAtlas.1 σ, subset_rfl⟩, ?_⟩
  rintro p ⟨a, b, z, rfl⟩
  have hself := flatQ_self_inChart x a b z
  have hU : (flatQ x a b z).2 ∈ flatUY (flatQ x a b z).1 := (flat_isHoloAtlas.2.1 _ _).2 hself
  exact ⟨flatQ x a b z, ⟨hself, (flat_isHoloAtlas.2.2.1 _).2 _ hU⟩, hU⟩

private lemma flat_id_physicalArrow (spin : FullSpinGroup.Spin)
    (hspin : FullSpinGroup.vectorMatrix spin = 1) :
    IsCalibratedAffinePhysicalArrow flatCalAff flatCalAff (2 : ℝ) (fun _ => 1) id id
      (idCalibratedAffineHom flatCalAff) spin := by
  have hAt := flat_isHoloAtlas
  have hCo := flat_isHoloContact
  have hTo := flat_isCalibratedAffineTorsor
  have hJ : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id 0 * (1 : Matrix Index Index ℂ)) *
      FullSpinGroup.vectorMatrix spin)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    rw [flat_jacobian_id, hspin, mul_one, mul_one, Matrix.toLin'_one]
    ext v; rfl
  have hIdSymm : ∀ p q,
      AtlasMapsTo flatOY flatPhiY flatOY flatPhiY flatUY id p q →
      AtlasMapsTo flatOY flatPhiY flatOY flatPhiY flatUY id q p := by
    rintro p q ⟨p0, hpp0, hp0U, hp0q⟩
    dsimp only [id_eq] at hp0q
    exact ⟨p0,
      ⟨by have := flatPhiY_mapsTo p0.1 q.1 hp0q.1; rwa [hp0q.2] at this,
        by rw [← hp0q.2]; exact flatPhiY_invol p0.1 q.1 hp0q.1⟩,
      hp0U,
      ⟨by have := flatPhiY_mapsTo p.1 p0.1 hpp0.1; rwa [hpp0.2] at this,
        by dsimp only [id_eq]; rw [← hpp0.2]; exact flatPhiY_invol p.1 p0.1 hpp0.1⟩⟩
  refine ⟨analyticAt_id, by simp [idCalibratedAffineHom, Metric.mem_ball], rfl, ?_,
    flat_isAtlasNbhd_full 0, flat_isAtlasNbhd_full 0, ?_, ?_, hIdSymm, fun p q h => hIdSymm q p h, ?_, ?_, ?_, ?_⟩
  · dsimp only [idCalibratedAffineHom, id_eq]; rw [hJ]; exact hasFDerivAt_id (0 : MPt)
  · refine ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, ?_, ?_⟩⟩
    · have hself : p.2 ∈ flatOY p.1 p.1 := by rw [(hAt.2.2.1 p.1).1]; exact hp
      exact Filter.Eventually.mono ((hAt.2.1 p.1 p.1).1.mem_nhds hself) fun y hy => hy
    · have hself : p.2 ∈ flatOY p.1 p.1 := by rw [(hAt.2.2.1 p.1).1]; exact hp
      have hev : (fun y => atlasCoord flatPhiY (p.1, y) p.1) =ᶠ[𝓝 p.2] id :=
        Filter.Eventually.mono ((hAt.1 p.1).mem_nhds hp) fun y hy => (hAt.2.2.1 p.1).2 y hy
      exact differentiableAt_id.congr_of_eventuallyEq hev
  · refine ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, ?_, ?_⟩⟩
    · have hself : p.2 ∈ flatOY p.1 p.1 := by rw [(hAt.2.2.1 p.1).1]; exact hp
      exact Filter.Eventually.mono ((hAt.2.1 p.1 p.1).1.mem_nhds hself) fun y hy => hy
    · have hself : p.2 ∈ flatOY p.1 p.1 := by rw [(hAt.2.2.1 p.1).1]; exact hp
      have hev : (fun y => atlasCoord flatPhiY (p.1, y) p.1) =ᶠ[𝓝 p.2] id :=
        Filter.Eventually.mono ((hAt.1 p.1).mem_nhds hp) fun y hy => (hAt.2.2.1 p.1).2 y hy
      exact differentiableAt_id.congr_of_eventuallyEq hev
  · intro i j
    have hsub : {y : P9Pt | y ∈ flatUY i ∧ AtlasInChart flatOY (i, y) j} ⊆ flatOY i j :=
      fun _ hy => hy.2
    exact ⟨(hCo.1.1 i j).mono hsub, (hTo.1 i j).mono hsub⟩
  · intro i y j _ hin
    exact ⟨flatCY_ne_zero hin, fun w => hCo.2.2.2.2 i j y hin w⟩
  · intro i i2 j j2 y y2 _ _ hsame hin1 hin2
    have hy2 : y2 = flatPhiY i i2 y := hsame.2.symm
    have h12 : y ∈ flatOY i i2 := hsame.1
    have h1j : y ∈ flatOY i j := hin1
    have h2j2 : flatPhiY i i2 y ∈ flatOY i2 j2 := by rw [← hy2]; exact hin2
    have hcoc1 := flatPhiY_cocycle i i2 j2 h12 h2j2
    have hjj2 : flatPhiY i j y ∈ flatOY j j2 := by
      have h1 := flatPhiY_mapsTo i j h1j
      have h2 := flatPhiY_invol i j h1j
      exact (flatPhiY_cocycle j i j2 h1 (by rw [h2]; exact hcoc1.1)).1
    dsimp only [idCalibratedAffineHom, flatCalAff, atlasCoord, id_eq]
    refine ⟨?_, ?_⟩
    · rw [hy2, hCo.1.2.2 i i2 j2 y h12 h2j2, hCo.1.2.2 i j j2 y h1j hjj2]
    · rw [hy2]
      have hL := hTo.2.2 i i2 j2 y h12 h2j2
      have hR := hTo.2.2 i j j2 y h1j hjj2
      linear_combination hR - hL
  · refine Filter.Eventually.of_forall fun x => ⟨fun a z1 => (a, z1), fun b z2 => (b, z2),
      fun a b z => ⟨?_, ?_⟩⟩
    · have hself := flatQ_self_inChart x a b z
      have hU : (flatQ x a b z).2 ∈ flatUY (flatQ x a b z).1 := (hAt.2.1 _ _).2 hself
      have hfix : flatPhiY (flatQ x a b z).1 (flatQ x a b z).1 (flatQ x a b z).2 = (flatQ x a b z).2 :=
        (hAt.2.2.1 _).2 _ hU
      exact ⟨flatQ x a b z, ⟨hself, hfix⟩, hU, ⟨hself, hfix⟩⟩
    · intro i j hini _ _ _ _
      exact flat_skyLift_all x a b z i j hini

private lemma flatSkyF_add (x1 x2 : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) :
    flatSkyF (x1 + x2) σ q = flatSkyF x1 σ q + flatSkyF x2 σ q := by
  simp only [flatSkyF, rayKodModel, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma flatSkyD1_add (x1 x2 : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) :
    flatSkyD1 (x1 + x2) σ q = flatSkyD1 x1 σ q + flatSkyD1 x2 σ q := by
  simp only [flatSkyD1, rayKodModel, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma flatSkyD2_add (x1 x2 : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) :
    flatSkyD2 (x1 + x2) σ q = flatSkyD2 x1 σ q + flatSkyD2 x2 σ q := by
  simp only [flatSkyD2, rayKodModel, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma flatShiftContact_zero (σ : P1P1Chart) (y : P9Pt) :
    flatShiftContact 0 σ y = y := by
  ext k; fin_cases k <;> simp [flatShiftContact, flatSkyF, flatSkyD1, flatSkyD2, rayKodModel]

private lemma flatShiftContact_add (x1 x2 : MPt) (σ : P1P1Chart) (y : P9Pt) :
    flatShiftContact x2 σ (flatShiftContact x1 σ y) = flatShiftContact (x1 + x2) σ y := by
  ext k; fin_cases k <;>
    simp [flatShiftContact, flatSkyF_add, flatSkyD1_add, flatSkyD2_add] <;> ring

private lemma flatShiftContact_skyPt (x v : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) :
    flatShiftContact v σ (flatSkyPt x σ q) = flatSkyPt (x + v) σ q := by
  ext k; fin_cases k <;>
    simp [flatShiftContact, flatSkyPt, flatSkyF_add, flatSkyD1_add, flatSkyD2_add] <;> ring

private lemma flatShiftContact_mem_UY (x : MPt) (σ : P1P1Chart) {y : P9Pt} :
    flatShiftContact x σ y ∈ flatUY σ ↔ y ∈ flatUY σ := by
  simp [flatUY, flatShiftContact]

private lemma flatShiftContact_mem_OY (x : MPt) (σ τ : P1P1Chart) {y : P9Pt} :
    flatShiftContact x σ y ∈ flatOY σ τ ↔ y ∈ flatOY σ τ := by
  simp [flatOY, flatUY, flatShiftContact]

private lemma flatShiftContact_phi1 (x : MPt) (a b : Bool) {y : P9Pt} (hy1 : y 1 ≠ 0) :
    flatPhi1 (flatShiftContact x (a, b) y) = flatShiftContact x (!a, b) (flatPhi1 y) := by
  have ht := flatSkyPt_trans1 x a b (y 1, y 4) hy1
  have h0 : (y 1)⁻¹ * flatSkyF x (a, b) (y 1, y 4) = flatSkyF x (!a, b) ((y 1)⁻¹, y 4) := by
    simpa [flatPhi1, flatSkyPt] using congrFun ht 0
  have h2 : -flatSkyF x (a, b) (y 1, y 4) + y 1 * flatSkyD1 x (a, b) (y 1, y 4) =
      -flatSkyD1 x (!a, b) ((y 1)⁻¹, y 4) := by
    have h := congrFun ht 2
    simp only [flatPhi1, flatSkyPt, Matrix.cons_val] at h
    linear_combination h
  have h3 : (y 1)⁻¹ * (-flatSkyD2 x (a, b) (y 1, y 4)) = -flatSkyD2 x (!a, b) ((y 1)⁻¹, y 4) := by
    simpa [flatPhi1, flatSkyPt] using congrFun ht 3
  ext k; fin_cases k
  · change (y 1)⁻¹ * (y 0 + flatSkyF x (a, b) (y 1, y 4)) =
      (y 1)⁻¹ * y 0 + flatSkyF x (!a, b) ((y 1)⁻¹, y 4)
    linear_combination h0
  · rfl
  · change -(y 0 + flatSkyF x (a, b) (y 1, y 4)) - y 1 * (y 2 - flatSkyD1 x (a, b) (y 1, y 4)) =
      (-y 0 - y 1 * y 2) - flatSkyD1 x (!a, b) ((y 1)⁻¹, y 4)
    linear_combination h2
  · change (y 1)⁻¹ * (y 3 - flatSkyD2 x (a, b) (y 1, y 4)) =
      (y 1)⁻¹ * y 3 - flatSkyD2 x (!a, b) ((y 1)⁻¹, y 4)
    linear_combination h3
  · rfl

private lemma flatShiftContact_phi2 (x : MPt) (a b : Bool) {y : P9Pt} (hy4 : y 4 ≠ 0) :
    flatPhi2 (flatShiftContact x (a, b) y) = flatShiftContact x (a, !b) (flatPhi2 y) := by
  have ht := flatSkyPt_trans2 x a b (y 1, y 4) hy4
  have h0 : (y 4)⁻¹ * flatSkyF x (a, b) (y 1, y 4) = flatSkyF x (a, !b) (y 1, (y 4)⁻¹) := by
    simpa [flatPhi2, flatSkyPt] using congrFun ht 0
  have h2 : (y 4)⁻¹ * (-flatSkyD1 x (a, b) (y 1, y 4)) = -flatSkyD1 x (a, !b) (y 1, (y 4)⁻¹) := by
    simpa [flatPhi2, flatSkyPt] using congrFun ht 2
  have h3 : -flatSkyF x (a, b) (y 1, y 4) + y 4 * flatSkyD2 x (a, b) (y 1, y 4) =
      -flatSkyD2 x (a, !b) (y 1, (y 4)⁻¹) := by
    have h := congrFun ht 3
    simp only [flatPhi2, flatSkyPt, Matrix.cons_val] at h
    linear_combination h
  ext k; fin_cases k
  · change (y 4)⁻¹ * (y 0 + flatSkyF x (a, b) (y 1, y 4)) =
      (y 4)⁻¹ * y 0 + flatSkyF x (a, !b) (y 1, (y 4)⁻¹)
    linear_combination h0
  · rfl
  · change (y 4)⁻¹ * (y 2 - flatSkyD1 x (a, b) (y 1, y 4)) =
      (y 4)⁻¹ * y 2 - flatSkyD1 x (a, !b) (y 1, (y 4)⁻¹)
    linear_combination h2
  · change -(y 0 + flatSkyF x (a, b) (y 1, y 4)) - y 4 * (y 3 - flatSkyD2 x (a, b) (y 1, y 4)) =
      (-y 0 - y 4 * y 3) - flatSkyD2 x (a, !b) (y 1, (y 4)⁻¹)
    linear_combination h3
  · rfl

private lemma flatShiftContact_phiY (x : MPt) (σ τ : P1P1Chart) {y : P9Pt} (hy : y ∈ flatOY σ τ) :
    flatPhiY σ τ (flatShiftContact x σ y) = flatShiftContact x τ (flatPhiY σ τ y) := by
  rcases σ with ⟨s1, s2⟩; rcases τ with ⟨t1, t2⟩
  by_cases h1 : s1 = t1
  · subst h1
    by_cases h2 : s2 = t2
    · subst h2; simp [flatPhiY]
    · have hy4 : y 4 ≠ 0 := by intro h; have := hy.2.2 h2; rw [h, norm_zero] at this; linarith
      have ht2 : t2 = !s2 := by cases s2 <;> cases t2 <;> simp_all
      subst ht2
      simpa [flatPhiY, h2] using flatShiftContact_phi2 x s1 s2 hy4
  · have hy1 : y 1 ≠ 0 := by intro h; have := hy.2.1 h1; rw [h, norm_zero] at this; linarith
    have ht1 : t1 = !s1 := by cases s1 <;> cases t1 <;> simp_all
    subst ht1
    by_cases h2 : s2 = t2
    · subst h2
      simpa [flatPhiY, h1] using flatShiftContact_phi1 x s1 s2 hy1
    · have hy4 : y 4 ≠ 0 := by intro h; have := hy.2.2 h2; rw [h, norm_zero] at this; linarith
      have ht2 : t2 = !s2 := by cases s2 <;> cases t2 <;> simp_all
      subst ht2
      simp only [flatPhiY, h1, h2, ↓reduceIte]
      rw [flatShiftContact_phi1 x s1 s2 hy1]
      exact flatShiftContact_phi2 x (!s1) s2 (by simpa [flatPhi1] using hy4)

private lemma flatShiftContact_diff_and_contact (x : MPt) (σ : P1P1Chart) (y : P9Pt) :
    DifferentiableAt ℂ (flatShiftContact x σ) y ∧
    ∀ w : P9Pt,
      flatAlphaY σ (flatShiftContact x σ y) (fderiv ℂ (flatShiftContact x σ) y w) =
        flatAlphaY σ y w := by
  have hQ : HasFDerivAt (fun z : P9Pt => ((x : MPt), (z 1, z 4)))
      ((0 : P9Pt →L[ℂ] MPt).prod ((p9Proj 1).prod (p9Proj 4))) y :=
    (hasFDerivAt_const (𝕜 := ℂ) x y).prodMk ((p9Proj 1).hasFDerivAt.prodMk (p9Proj 4).hasFDerivAt)
  have hSky := (flatSkyPt_hasFDerivAt x σ (y 1, y 4)).comp y hQ
  have hS0 : HasFDerivAt (fun z : P9Pt => flatSkyF x σ (z 1, z 4))
      ((p9Proj 0).comp ((flatSkyPtDerivCLM x σ (y 1, y 4)).comp
        ((0 : P9Pt →L[ℂ] MPt).prod ((p9Proj 1).prod (p9Proj 4))))) y :=
    (p9Proj 0).hasFDerivAt.comp y hSky
  have hS2 : DifferentiableAt ℂ (fun z : P9Pt => -flatSkyD1 x σ (z 1, z 4)) y :=
    ((p9Proj 2).hasFDerivAt.comp y hSky).differentiableAt
  have hS3 : DifferentiableAt ℂ (fun z : P9Pt => -flatSkyD2 x σ (z 1, z 4)) y :=
    ((p9Proj 3).hasFDerivAt.comp y hSky).differentiableAt
  have h0 : HasFDerivAt (fun z : P9Pt => z 0 + flatSkyF x σ (z 1, z 4))
      (p9Proj 0 + (p9Proj 0).comp ((flatSkyPtDerivCLM x σ (y 1, y 4)).comp
        ((0 : P9Pt →L[ℂ] MPt).prod ((p9Proj 1).prod (p9Proj 4))))) y :=
    (p9Proj 0).hasFDerivAt.fun_add hS0
  have hDiff : DifferentiableAt ℂ (flatShiftContact x σ) y := by
    have h2eq : (fun z : P9Pt => flatShiftContact x σ z 2) = fun z => z 2 + -flatSkyD1 x σ (z 1, z 4) := by
      funext z; simp [flatShiftContact, sub_eq_add_neg]
    have h3eq : (fun z : P9Pt => flatShiftContact x σ z 3) = fun z => z 3 + -flatSkyD2 x σ (z 1, z 4) := by
      funext z; simp [flatShiftContact, sub_eq_add_neg]
    refine differentiableAt_pi.mpr fun k => ?_
    fin_cases k
    · exact h0.differentiableAt
    · exact (p9Proj 1).differentiableAt
    · change DifferentiableAt ℂ (fun z : P9Pt => flatShiftContact x σ z 2) y
      rw [h2eq]; exact (p9Proj 2).differentiableAt.fun_add hS2
    · change DifferentiableAt ℂ (fun z : P9Pt => flatShiftContact x σ z 3) y
      rw [h3eq]; exact (p9Proj 3).differentiableAt.fun_add hS3
    · exact (p9Proj 4).differentiableAt
  refine ⟨hDiff, fun w => ?_⟩
  have hk0 : (fderiv ℂ (flatShiftContact x σ) y w) 0 =
      w 0 + flatSkyD1 x σ (y 1, y 4) * w 1 + flatSkyD2 x σ (y 1, y 4) * w 4 := by
    have hEqL : (p9Proj 0).comp (fderiv ℂ (flatShiftContact x σ) y) =
        p9Proj 0 + (p9Proj 0).comp ((flatSkyPtDerivCLM x σ (y 1, y 4)).comp
          ((0 : P9Pt →L[ℂ] MPt).prod ((p9Proj 1).prod (p9Proj 4)))) :=
      ((p9Proj 0).hasFDerivAt.comp y hDiff.hasFDerivAt).unique h0
    have hcomp := congrArg (fun L : P9Pt →L[ℂ] ℂ => L w) hEqL
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.proj_apply] at hcomp
    have hA0 := congrFun (flatSkyPtDerivCLM_apply x σ (y 1, y 4) 0 (w 1, w 4)) 0
    simp only [Matrix.cons_val_zero, flatSkyF, rayKodModel, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add] at hA0
    rw [hA0] at hcomp
    linear_combination hcomp
  have hk1 : (fderiv ℂ (flatShiftContact x σ) y w) 1 = w 1 := by
    have h := ((p9Proj 1).hasFDerivAt.comp y hDiff.hasFDerivAt).unique (p9Proj 1).hasFDerivAt
    exact congrArg (fun L : P9Pt →L[ℂ] ℂ => L w) h
  have hk4 : (fderiv ℂ (flatShiftContact x σ) y w) 4 = w 4 := by
    have h := ((p9Proj 4).hasFDerivAt.comp y hDiff.hasFDerivAt).unique (p9Proj 4).hasFDerivAt
    exact congrArg (fun L : P9Pt →L[ℂ] ℂ => L w) h
  simp only [flatAlphaY_apply, p81ContactForm, flatShiftContact, Matrix.cons_val,
    hk0, hk1, hk4]
  ring

private lemma flatA_shiftContact (x : MPt) (σ τ : P1P1Chart) {y : P9Pt} (hy : y ∈ flatOY σ τ) :
    flatA σ τ (flatShiftContact x σ y) =
      flatA σ τ y + flatTau x false false (0, 0) τ -
        (flatCY σ τ y)⁻¹ * flatTau x false false (0, 0) σ := by
  have hdiff : flatA σ τ (flatShiftContact x σ y) - flatA σ τ y =
      flatA σ τ (flatSkyPt x σ (y 1, y 4)) := by
    simp only [flatA, flatShiftContact, flatSkyPt]
    split_ifs <;> simp <;> ring
  have hin1 : AtlasInChart flatOY (flatQ x σ.1 σ.2 (y 1, y 4)) σ :=
    (flatQ_inChart_iff x σ.1 σ.2 (y 1, y 4) σ).mpr
      ⟨fun _ => hy.1.1, fun h => (h rfl).elim, fun _ => hy.1.2, fun h => (h rfl).elim⟩
  have hlift := flat_skyLift_all x σ.1 σ.2 (y 1, y 4) σ τ hin1
  have hcoord : atlasCoord flatPhiY (flatQ x σ.1 σ.2 (y 1, y 4)) σ = flatSkyPt x σ (y 1, y 4) := by
    rw [flatQ_atlasCoord x σ.1 σ.2 (y 1, y 4) σ hin1]; simp [p1p1Coord, p1FactorCoord]
  rw [hcoord] at hlift
  have hc : flatCY σ τ (flatSkyPt x σ (y 1, y 4)) = flatCY σ τ y := by
    simp [flatCY, flatSkyPt]
  rw [hc] at hlift
  have htau1 : flatTau x σ.1 σ.2 (y 1, y 4) σ = flatTau x false false (0, 0) σ := rfl
  have htau2 : flatTau x σ.1 σ.2 (y 1, y 4) τ = flatTau x false false (0, 0) τ := rfl
  rw [htau1, htau2] at hlift
  linear_combination hdiff - hlift

private lemma flat_mov_physicalArrow :
    IsCalibratedAffinePhysicalArrow flatCalAff flatCalAff (2 : ℝ) (fun _ => 1) id id
      flatMovAffHom 1 := by
  have hAt := flat_isHoloAtlas
  have hCo := flat_isHoloContact
  have hTo := flat_isCalibratedAffineTorsor
  have hball : flatV0 ∈ Metric.ball (0 : Point) (2 : ℝ) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖flatV0‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => by
      by_cases hk : k = (1, 1) <;> simp [flatV0, hk]
    linarith
  have hJ : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (0 + flatV0) *
      (1 : Matrix Index Index ℂ)) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ MPt := by
    rw [flat_jacobian_id, FullSpinGroup.vectorMatrix_one, mul_one, mul_one, Matrix.toLin'_one]
    ext v; rfl
  have hAtlasMap : ∀ v : MPt,
      IsAtlasMapOn flatOY flatPhiY flatOY flatPhiY flatUY (fun p => (p.1, flatShiftContact v p.1 p.2)) := by
    intro v
    refine ⟨fun p q _ _ hsame => ⟨(flatShiftContact_mem_OY v p.1 q.1).mpr hsame.1, ?_⟩,
      fun p hp => ⟨p.1, ?_, ?_⟩⟩
    · rw [flatShiftContact_phiY v p.1 q.1 hsame.1, hsame.2]
    · have hself : p.2 ∈ flatOY p.1 p.1 := by rw [(hAt.2.2.1 p.1).1]; exact hp
      exact Filter.Eventually.mono ((hAt.2.1 p.1 p.1).1.mem_nhds hself) fun y hy =>
        (flatShiftContact_mem_OY v p.1 p.1).mpr hy
    · have hev : (fun y => atlasCoord flatPhiY (p.1, flatShiftContact v p.1 y) p.1) =ᶠ[𝓝 p.2]
          flatShiftContact v p.1 :=
        Filter.Eventually.mono ((hAt.1 p.1).mem_nhds hp) fun y hy =>
          (hAt.2.2.1 p.1).2 _ ((flatShiftContact_mem_UY v p.1).mpr hy)
      exact (flatShiftContact_diff_and_contact v p.1 p.2).1.congr_of_eventuallyEq hev
  have hMapsInv : ∀ (v : MPt) (p q : P1P1Chart × P9Pt),
      AtlasMapsTo flatOY flatPhiY flatOY flatPhiY flatUY (fun r => (r.1, flatShiftContact v r.1 r.2)) p q →
      AtlasMapsTo flatOY flatPhiY flatOY flatPhiY flatUY (fun r => (r.1, flatShiftContact (-v) r.1 r.2)) q p := by
    rintro v p q ⟨p0, hpp0, hp0U, hfp0q⟩
    have hp0'U : flatShiftContact v p0.1 p0.2 ∈ flatUY p0.1 :=
      (flatShiftContact_mem_UY v p0.1).mpr hp0U
    have hq_same : AtlasSame flatOY flatPhiY q (p0.1, flatShiftContact v p0.1 p0.2) :=
      ⟨by have := flatPhiY_mapsTo p0.1 q.1 hfp0q.1; rwa [hfp0q.2] at this,
        by rw [← hfp0q.2]; exact flatPhiY_invol p0.1 q.1 hfp0q.1⟩
    have hinv_eq : flatShiftContact (-v) p0.1 (flatShiftContact v p0.1 p0.2) = p0.2 := by
      rw [flatShiftContact_add, add_neg_cancel, flatShiftContact_zero]
    have hp0_p : AtlasSame flatOY flatPhiY p0 p :=
      ⟨by have := flatPhiY_mapsTo p.1 p0.1 hpp0.1; rwa [hpp0.2] at this,
        by rw [← hpp0.2]; exact flatPhiY_invol p.1 p0.1 hpp0.1⟩
    exact ⟨(p0.1, flatShiftContact v p0.1 p0.2), hq_same, hp0'U, by simpa [hinv_eq] using hp0_p⟩
  refine ⟨analyticAt_id.add analyticAt_const, by simpa [flatMovAffHom] using hball, rfl, ?_,
    flat_isAtlasNbhd_full 0, flat_isAtlasNbhd_full (0 + flatV0),
    hAtlasMap flatV0, hAtlasMap (-flatV0),
    fun p q h => hMapsInv flatV0 p q h,
    fun p q h => by simpa [flatMovAffHom, flatCalAff, neg_neg] using hMapsInv (-flatV0) q p h,
    ?_, ?_, ?_, ?_⟩
  · dsimp only [flatMovAffHom, id_eq]; rw [hJ]; exact (hasFDerivAt_id (0 : MPt)).add_const flatV0
  · intro i j
    have hsub : {y : P9Pt | y ∈ flatUY i ∧ AtlasInChart flatOY (i, flatShiftContact flatV0 i y) j} ⊆
        flatOY i j := fun _ hy => (flatShiftContact_mem_OY flatV0 i j).mp hy.2
    exact ⟨(hCo.1.1 i j).mono hsub, ((hTo.1 i j).add (differentiableOn_const _)).mono hsub⟩
  · intro i y j _ hin
    have hyO : y ∈ flatOY i j := (flatShiftContact_mem_OY flatV0 i j).mp hin
    have hc_eq : flatCY i j (flatShiftContact flatV0 i y) = flatCY i j y := by
      simp [flatCY, flatShiftContact]
    refine ⟨flatCY_ne_zero hyO, fun w => ?_⟩
    have hΦd : DifferentiableAt ℂ (flatPhiY i j) (flatShiftContact flatV0 i y) :=
      (hAt.2.2.2.1 i j).differentiableAt ((hAt.2.1 i j).1.mem_nhds hin)
    have hSd := flatShiftContact_diff_and_contact flatV0 i y
    have hcomp : fderiv ℂ (fun y' => flatPhiY i j (flatShiftContact flatV0 i y')) y w =
        fderiv ℂ (flatPhiY i j) (flatShiftContact flatV0 i y) (fderiv ℂ (flatShiftContact flatV0 i) y w) := by
      have := (hΦd.hasFDerivAt.comp y hSd.1.hasFDerivAt).fderiv
      exact congrArg (fun L : P9Pt →L[ℂ] P9Pt => L w) this
    change flatAlphaY j (flatPhiY i j (flatShiftContact flatV0 i y))
        (fderiv ℂ (fun y' => flatPhiY i j (flatShiftContact flatV0 i y')) y w) =
      flatCY i j y * flatAlphaY i y w
    rw [hcomp, hCo.2.2.2.2 i j (flatShiftContact flatV0 i y) hin, hc_eq, hSd.2 w]
  · intro i i2 j j2 y y2 _ _ hsame hin1 hin2
    have hy2 : y2 = flatPhiY i i2 y := hsame.2.symm
    have h12 : y ∈ flatOY i i2 := hsame.1
    have hij : y ∈ flatOY i j := (flatShiftContact_mem_OY flatV0 i j).mp hin1
    have hi2j2 : flatPhiY i i2 y ∈ flatOY i2 j2 := by
      rw [← hy2]; exact (flatShiftContact_mem_OY flatV0 i2 j2).mp hin2
    have hcoc1 := flatPhiY_cocycle i i2 j2 h12 hi2j2
    have hjj2 : flatPhiY i j y ∈ flatOY j j2 := by
      have h1 := flatPhiY_mapsTo i j hij
      have h2 := flatPhiY_invol i j hij
      exact (flatPhiY_cocycle j i j2 h1 (by rw [h2]; exact hcoc1.1)).1
    have hy'eq : flatPhiY i j (flatShiftContact flatV0 i y) = flatShiftContact flatV0 j (flatPhiY i j y) :=
      flatShiftContact_phiY flatV0 i j hij
    have hc_eq : flatCY j j2 (flatShiftContact flatV0 j (flatPhiY i j y)) = flatCY j j2 (flatPhiY i j y) := by
      simp [flatCY, flatShiftContact]
    dsimp only [flatMovAffHom, flatCalAff, atlasCoord]
    refine ⟨?_, ?_⟩
    · rw [hy2, hy'eq, hc_eq, hCo.1.2.2 i i2 j2 y h12 hi2j2, hCo.1.2.2 i j j2 y hij hjj2]
    · rw [hy2, hy'eq, hc_eq, flatA_shiftContact flatV0 j j2 hjj2]
      have hL := hTo.2.2 i i2 j2 y h12 hi2j2
      have hR := hTo.2.2 i j j2 y hij hjj2
      linear_combination hR - hL
  · refine Filter.Eventually.of_forall fun x => ⟨fun a z1 => (a, z1), fun b z2 => (b, z2),
      fun a b z => ⟨?_, ?_⟩⟩
    · have hself := flatQ_self_inChart x a b z
      have hU : (flatQ x a b z).2 ∈ flatUY (flatQ x a b z).1 := (hAt.2.1 _ _).2 hself
      have hfix : flatPhiY (flatQ x a b z).1 (flatQ x a b z).1 (flatQ x a b z).2 = (flatQ x a b z).2 :=
        (hAt.2.2.1 _).2 _ hU
      have hfq : flatMovAffHom.f (flatQ x a b z) = flatQ (x + flatV0) a b z := by
        simp [flatMovAffHom, flatQ, flatShiftContact_skyPt]
      have hself' := flatQ_self_inChart (x + flatV0) a b z
      have hU' : (flatQ (x + flatV0) a b z).2 ∈ flatUY (flatQ (x + flatV0) a b z).1 := (hAt.2.1 _ _).2 hself'
      have hfix' := (hAt.2.2.1 _).2 _ hU'
      exact ⟨flatQ x a b z, ⟨hself, hfix⟩, hU, by rw [hfq]; exact ⟨hself', hfix'⟩⟩
    · intro i j hini _ _ _ _
      have hlift := flat_skyLift_all x a b z i j hini
      change flatTau (x + flatV0) a b z j =
        (flatCY i j (atlasCoord flatPhiY (flatQ x a b z) i))⁻¹ * flatTau x a b z i +
          (flatA i j (atlasCoord flatPhiY (flatQ x a b z) i) + flatTau flatV0 false false (0, 0) j)
      have hadd : flatTau (x + flatV0) a b z j = flatTau x a b z j + flatTau flatV0 false false (0, 0) j := by
        simp [flatTau]
      rw [hadd, hlift]; ring

private lemma flat_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  ext k; simp [conjVec]

private lemma flat_conjCalAff_basic :
    (conjCalibratedAffineTuple flatCalAff).U = flatUY ∧
    (conjCalibratedAffineTuple flatCalAff).O = flatOY ∧
    (conjCalibratedAffineTuple flatCalAff).phi = flatPhiY ∧
    (conjCalibratedAffineTuple flatCalAff).alpha = flatAlphaY ∧
    (conjCalibratedAffineTuple flatCalAff).c = flatCY ∧
    (conjCalibratedAffineTuple flatCalAff).a = flatA ∧
    conjCalibratedAffineHom flatRealAffHom = flatRealAffHom := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext σ; ext y; simp [conjCalibratedAffineTuple, conjAtlasSets, flatUY, flatCalAff, conjVec]
  · funext σ τ; ext y; simp [conjCalibratedAffineTuple, flatOY, flatUY, flatCalAff, conjVec]
  · funext σ τ y
    simp only [conjCalibratedAffineTuple, flatCalAff, flatPhiY]
    have h1 : ∀ z : P9Pt, conjVec (flatPhi1 (conjVec z)) = flatPhi1 z := fun z => by
      ext j; fin_cases j <;> simp [conjVec, flatPhi1]
    have h2 : ∀ z : P9Pt, conjVec (flatPhi2 (conjVec z)) = flatPhi2 z := fun z => by
      ext j; fin_cases j <;> simp [conjVec, flatPhi2]
    by_cases hc1 : σ.1 = τ.1 <;> by_cases hc2 : σ.2 = τ.2
    · simp [hc1, hc2, flat_conjVec_invol]
    · simp [hc1, hc2, h2]
    · simp [hc1, hc2, h1]
    · simp only [hc1, hc2, ↓reduceIte]; rw [← flat_conjVec_invol (flatPhi1 (conjVec y)), h2, h1]
  · funext σ y; ext w
    simp [conjCalibratedAffineTuple, flatCalAff, conjCLM,
      Fin.sum_univ_five, flatAlphaY_apply, p81ContactForm, conjVec, Pi.single_apply]
  · funext σ τ y
    simp only [conjCalibratedAffineTuple, flatCalAff, flatCY, conjVec]
    split_ifs <;> simp
  · funext σ τ y
    simp only [conjCalibratedAffineTuple, flatCalAff, flatA, flatSgn, conjVec]
    split_ifs <;> simp
  · dsimp only [conjCalibratedAffineHom, flatRealAffHom]
    congr 1
    · funext x; simp [conjBaseMap, LorentzWavePair.sigma_sigma]
    · funext σ; ext y; simp [conjAtlasSets, flatUY, conjVec]
    · funext σ; ext y; simp [conjAtlasSets, flatUY, conjVec]
    · funext ⟨σ, y⟩
      refine Prod.ext rfl ?_
      ext k; fin_cases k <;> simp [conjAtlasPt, flatSwapContact, conjVec]
    · funext ⟨σ, y⟩
      refine Prod.ext rfl ?_
      ext k; fin_cases k <;> simp [conjAtlasPt, flatSwapContact, conjVec]
    · funext σ τ y; simp only [flatCY, conjVec]; split_ifs <;> simp
    · funext σ τ y; simp only [flatA, flatSgn, conjVec]; split_ifs <;> simp

private lemma flat_conjQ_eq (x : MPt) (a b : Bool) (z : ℂ × ℂ) :
    (conjCalibratedAffineTuple flatCalAff).Q x a b z = flatRealAffHom.f (flatQ x a b z) := by
  have hF : ∀ (s1 s2 : Bool) (q1 q2 : ℂ),
      star (flatSkyF (LorentzWavePair.sigma x) (s2, s1) (star q2, star q1)) =
        flatSkyF x (s1, s2) (q1, q2) := fun s1 s2 q1 q2 => by
    simp only [flatSkyF, flat_rayKod_expand, flatSpin, LorentzWavePair.sigma, Prod.swap,
      Complex.star_def, map_add, map_sub, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    cases s1 <;> cases s2 <;> simp <;> ring
  have hD1 : ∀ (s1 s2 : Bool) (q1 q2 : ℂ),
      star (flatSkyD1 (LorentzWavePair.sigma x) (s2, s1) (star q2, star q1)) =
        flatSkyD2 x (s1, s2) (q1, q2) := fun s1 s2 q1 q2 => by
    simp only [flatSkyD1, flatSkyD2, flat_rayKod_expand, flatSpin, flatSpinDeriv,
      LorentzWavePair.sigma, Prod.swap, Complex.star_def, map_add, map_sub, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    cases s1 <;> cases s2 <;> simp
  have hD2 : ∀ (s1 s2 : Bool) (q1 q2 : ℂ),
      star (flatSkyD2 (LorentzWavePair.sigma x) (s2, s1) (star q2, star q1)) =
        flatSkyD1 x (s1, s2) (q1, q2) := fun s1 s2 q1 q2 => by
    simp only [flatSkyD1, flatSkyD2, flat_rayKod_expand, flatSpin, flatSpinDeriv,
      LorentzWavePair.sigma, Prod.swap, Complex.star_def, map_add, map_sub, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    cases s1 <;> cases s2 <;> simp
  have hn1 : ‖star z.1‖ = ‖z.1‖ := norm_star z.1
  have hn2 : ‖star z.2‖ = ‖z.2‖ := norm_star z.2
  simp only [conjCalibratedAffineTuple, flatCalAff, flatRealAffHom, flatQ, conjAtlasPt,
    conjAngular, hn1, hn2]
  refine Prod.ext rfl ?_
  have hst1 : (if ‖z.1‖ ≤ 1 then star z.1 else (star z.1)⁻¹) =
      star (if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹) := by split_ifs <;> simp
  have hst2 : (if ‖z.2‖ ≤ 1 then star z.2 else (star z.2)⁻¹) =
      star (if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹) := by split_ifs <;> simp
  rw [hst1, hst2]
  ext k
  fin_cases k
  · simpa [conjVec, flatSwapContact, flatSkyPt] using
      hF (if ‖z.1‖ ≤ 1 then a else !a) (if ‖z.2‖ ≤ 1 then b else !b)
        (if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹) (if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹)
  · simp [conjVec, flatSwapContact, flatSkyPt]
  · simpa [conjVec, flatSwapContact, flatSkyPt] using
      congrArg Neg.neg (hD1 (if ‖z.1‖ ≤ 1 then a else !a) (if ‖z.2‖ ≤ 1 then b else !b)
        (if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹) (if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹))
  · simpa [conjVec, flatSwapContact, flatSkyPt] using
      congrArg Neg.neg (hD2 (if ‖z.1‖ ≤ 1 then a else !a) (if ‖z.2‖ ≤ 1 then b else !b)
        (if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹) (if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹))
  · simp [conjVec, flatSwapContact, flatSkyPt]

private lemma flat_conjTau_eq (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart) :
    (conjCalibratedAffineTuple flatCalAff).tau x a b z σ = flatTau x a b z (σ.2, σ.1) := by
  simp [conjCalibratedAffineTuple, flatCalAff, flatTau, LorentzWavePair.sigma, Prod.swap]

private lemma flatSwap_phiY (σ τ : P1P1Chart) (y : P9Pt) :
    flatPhiY (σ.2, σ.1) (τ.2, τ.1) (flatSwapContact y) = flatSwapContact (flatPhiY σ τ y) := by
  have h1 : ∀ z, flatPhi1 (flatSwapContact z) = flatSwapContact (flatPhi2 z) := fun z => by
    ext k; fin_cases k <;> simp [flatPhi1, flatPhi2, flatSwapContact]
  have h2 : ∀ z, flatPhi2 (flatSwapContact z) = flatSwapContact (flatPhi1 z) := fun z => by
    ext k; fin_cases k <;> simp [flatPhi1, flatPhi2, flatSwapContact]
  rcases σ with ⟨s1, s2⟩; rcases τ with ⟨t1, t2⟩
  simp only [flatPhiY]
  by_cases hs1 : s1 = t1 <;> by_cases hs2 : s2 = t2 <;>
    simp [hs1, hs2, h1, h2, flatPhi1_comm_flatPhi2]

private lemma flatSwap_mem_OY (σ τ : P1P1Chart) (y : P9Pt) :
    flatSwapContact y ∈ flatOY (σ.2, σ.1) (τ.2, τ.1) ↔ y ∈ flatOY σ τ := by
  simp only [flatOY, flatUY, flatSwapContact, Set.mem_ofPred_eq, Matrix.cons_val]
  tauto

private lemma flatSwap_CY (σ τ : P1P1Chart) (y : P9Pt) :
    flatCY (σ.2, σ.1) (τ.2, τ.1) (flatSwapContact y) = flatCY σ τ y := by
  simp only [flatCY, flatSwapContact, Matrix.cons_val]; split_ifs <;> ring

private lemma flatSwap_A (σ τ : P1P1Chart) (y : P9Pt) :
    flatA (σ.2, σ.1) (τ.2, τ.1) (flatSwapContact y) = flatA σ τ y := by
  have hs : flatSgn (σ.2, σ.1) = flatSgn σ := by
    rcases σ with ⟨s1, s2⟩; cases s1 <;> cases s2 <;> simp [flatSgn]
  simp only [flatA, flatSwapContact, hs, Matrix.cons_val]
  by_cases h1 : σ.1 = τ.1 <;> by_cases h2 : σ.2 = τ.2
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte]; ring

private lemma flat_real_comparison_core (sw : Bool) :
    let C1 := if sw then conjCalibratedAffineTuple flatCalAff else flatCalAff
    let C2 := if sw then flatCalAff else conjCalibratedAffineTuple flatCalAff
    IsCalibratedAffineComparison C1 C2 flatRealAffHom := by
  have hB := flat_conjCalAff_basic
  have hAt := flat_isHoloAtlas
  have hCo := flat_isHoloContact
  have hTo := flat_isCalibratedAffineTorsor
  have hC1_data : ∀ b : Bool,
      (if b then conjCalibratedAffineTuple flatCalAff else flatCalAff).U = flatUY ∧
      (if b then conjCalibratedAffineTuple flatCalAff else flatCalAff).O = flatOY ∧
      (if b then conjCalibratedAffineTuple flatCalAff else flatCalAff).phi = flatPhiY ∧
      (if b then conjCalibratedAffineTuple flatCalAff else flatCalAff).alpha = flatAlphaY ∧
      (if b then conjCalibratedAffineTuple flatCalAff else flatCalAff).c = flatCY ∧
      (if b then conjCalibratedAffineTuple flatCalAff else flatCalAff).a = flatA := by
    intro b; cases b
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1⟩
  have hD1 := hC1_data sw
  have hD2 := hC1_data (!sw)
  have hSwapMap : IsAtlasMapOn flatOY flatPhiY flatOY flatPhiY flatUY flatRealAffHom.f := by
    refine ⟨fun p q _ _ hsame => ⟨(flatSwap_mem_OY p.1 q.1 p.2).mpr hsame.1, ?_⟩,
      fun p hp => ⟨(p.1.2, p.1.1), ?_, ?_⟩⟩
    · dsimp only [flatRealAffHom]; rw [flatSwap_phiY p.1 q.1 p.2, hsame.2]
    · have hU' : flatSwapContact p.2 ∈ flatUY (p.1.2, p.1.1) := by
        simpa [flatUY, flatSwapContact] using And.symm hp
      have hself : flatSwapContact p.2 ∈ flatOY (p.1.2, p.1.1) (p.1.2, p.1.1) := by
        rw [(hAt.2.2.1 _).1]; exact hU'
      exact Filter.Eventually.mono
        (flatSwapContactCLM.continuous.continuousAt.preimage_mem_nhds
          ((hAt.2.1 (p.1.2, p.1.1) (p.1.2, p.1.1)).1.mem_nhds
            (by simpa [flatSwapContactCLM_apply] using hself)))
        fun y hy => by
          change flatSwapContact y ∈ flatOY (p.1.2, p.1.1) (p.1.2, p.1.1)
          simpa [flatSwapContactCLM_apply] using hy
    · have hU' : flatSwapContact p.2 ∈ flatUY (p.1.2, p.1.1) := by
        simpa [flatUY, flatSwapContact] using And.symm hp
      have hev : (fun y => atlasCoord flatPhiY (flatRealAffHom.f (p.1, y)) (p.1.2, p.1.1)) =ᶠ[𝓝 p.2]
          flatSwapContactCLM :=
        Filter.Eventually.mono
          (flatSwapContactCLM.continuous.continuousAt.preimage_mem_nhds
            ((hAt.1 (p.1.2, p.1.1)).mem_nhds (by simpa [flatSwapContactCLM_apply] using hU')))
          fun y hy => by
            have hyU : flatSwapContact y ∈ flatUY (p.1.2, p.1.1) := by
              simpa [flatSwapContactCLM_apply] using hy
            change flatPhiY (p.1.2, p.1.1) (p.1.2, p.1.1) (flatSwapContact y) = flatSwapContactCLM y
            rw [(hAt.2.2.1 _).2 _ hyU, flatSwapContactCLM_apply]
      exact flatSwapContactCLM.differentiableAt.congr_of_eventuallyEq hev
  have hMapsInv : ∀ p q,
      AtlasMapsTo flatOY flatPhiY flatOY flatPhiY flatUY flatRealAffHom.f p q →
      AtlasMapsTo flatOY flatPhiY flatOY flatPhiY flatUY flatRealAffHom.f q p := by
    rintro p q ⟨p0, hpp0, hp0U, hfp0q⟩
    have hq_same : AtlasSame flatOY flatPhiY q (flatRealAffHom.f p0) :=
      ⟨by have := flatPhiY_mapsTo _ q.1 hfp0q.1; rwa [hfp0q.2] at this,
        by rw [← hfp0q.2]; exact flatPhiY_invol _ q.1 hfp0q.1⟩
    have hff : flatRealAffHom.f (flatRealAffHom.f p0) = p0 := by
      rcases p0 with ⟨⟨s1, s2⟩, y⟩; simp [flatRealAffHom, flatSwapContact_invol]
    have hp0U' : (flatRealAffHom.f p0).2 ∈ flatUY (flatRealAffHom.f p0).1 := by
      simpa [flatRealAffHom, flatUY, flatSwapContact] using And.symm hp0U
    have hp0_p : AtlasSame flatOY flatPhiY p0 p :=
      ⟨by have := flatPhiY_mapsTo p.1 p0.1 hpp0.1; rwa [hpp0.2] at this,
        by rw [← hpp0.2]; exact flatPhiY_invol p.1 p0.1 hpp0.1⟩
    exact ⟨flatRealAffHom.f p0, hq_same, hp0U', by simpa [hff] using hp0_p⟩
  have hNbhd : ∀ b : Bool,
      IsAtlasNbhd flatUY flatOY flatPhiY flatUY
        {p | ∃ a1 a2 z, p = (if b then conjCalibratedAffineTuple flatCalAff else flatCalAff).Q 0 a1 a2 z} := by
    intro b
    refine ⟨fun σ => ⟨hAt.1 σ, subset_rfl⟩, ?_⟩
    rintro p ⟨a1, a2, z, rfl⟩
    cases b
    · exact (flat_isAtlasNbhd_full 0).2 _ ⟨a1, a2, z, rfl⟩
    · simp only [↓reduceIte, flat_conjQ_eq]
      have hself := flatQ_self_inChart 0 a1 a2 z
      have hself' : (flatRealAffHom.f (flatQ 0 a1 a2 z)).2 ∈
          flatOY (flatRealAffHom.f (flatQ 0 a1 a2 z)).1 (flatRealAffHom.f (flatQ 0 a1 a2 z)).1 :=
        (flatSwap_mem_OY _ _ _).mpr hself
      have hU' : (flatRealAffHom.f (flatQ 0 a1 a2 z)).2 ∈
          flatUY (flatRealAffHom.f (flatQ 0 a1 a2 z)).1 := (hAt.2.1 _ _).2 hself'
      exact ⟨flatRealAffHom.f (flatQ 0 a1 a2 z), ⟨hself', (hAt.2.2.1 _).2 _ hU'⟩, hU'⟩
  have hC2_eq : (if sw then flatCalAff else conjCalibratedAffineTuple flatCalAff) =
      (if !sw then conjCalibratedAffineTuple flatCalAff else flatCalAff) := by cases sw <;> rfl
  dsimp only
  rw [hC2_eq]
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0,
    by rw [hD1.1, hD1.2.1, hD1.2.2.1]; exact hNbhd sw,
    by rw [hD2.1, hD2.2.1, hD2.2.2.1]; exact hNbhd (!sw),
    by rw [hD1.2.1, hD1.2.2.1, hD2.2.1, hD2.2.2.1]; exact hSwapMap,
    by rw [hD1.2.1, hD1.2.2.1, hD2.2.1, hD2.2.2.1]; exact hSwapMap,
    by rw [hD1.2.1, hD1.2.2.1, hD2.2.1, hD2.2.2.1]; exact hMapsInv,
    by rw [hD1.2.1, hD1.2.2.1, hD2.2.1, hD2.2.2.1]; exact fun p q h => hMapsInv q p h,
    ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hD2.2.1]
    have hsub : {y : P9Pt | y ∈ flatUY i ∧ AtlasInChart flatOY (flatRealAffHom.f (i, y)) j} ⊆
        flatOY i (j.2, j.1) := fun y hy =>
      (flatSwap_mem_OY i (j.2, j.1) y).mp (by exact hy.2)
    exact ⟨(hCo.1.1 i (j.2, j.1)).mono hsub, (hTo.1 i (j.2, j.1)).mono hsub⟩
  · intro i y j _ hin
    rw [hD2.2.1] at hin
    rw [hD1.2.2.2.1, hD2.2.2.1, hD2.2.2.2.1]
    have hsw_hin : flatSwapContact y ∈ flatOY (i.2, i.1) j := hin
    have hyO : y ∈ flatOY i (j.2, j.1) := (flatSwap_mem_OY i (j.2, j.1) y).mp hsw_hin
    refine ⟨flatCY_ne_zero hyO, fun w => ?_⟩
    have hΦd : DifferentiableAt ℂ (flatPhiY (i.2, i.1) j) (flatSwapContact y) :=
      (hAt.2.2.2.1 (i.2, i.1) j).differentiableAt ((hAt.2.1 _ _).1.mem_nhds hsw_hin)
    have hsw_fd : HasFDerivAt flatSwapContact flatSwapContactCLM y := by
      have heq : flatSwapContact = ⇑flatSwapContactCLM := by
        funext z; exact (flatSwapContactCLM_apply z).symm
      rw [heq]; exact flatSwapContactCLM.hasFDerivAt
    have hcomp : fderiv ℂ (fun y' => flatPhiY (i.2, i.1) j (flatSwapContact y')) y w =
        fderiv ℂ (flatPhiY (i.2, i.1) j) (flatSwapContact y) (flatSwapContact w) := by
      have h1 := (hΦd.hasFDerivAt.comp y hsw_fd).fderiv
      simpa [Function.comp_def, flatSwapContactCLM_apply] using congrArg (fun L : P9Pt →L[ℂ] P9Pt => L w) h1
    change flatAlphaY j (flatPhiY (i.2, i.1) j (flatSwapContact y))
        (fderiv ℂ (fun y' => flatPhiY (i.2, i.1) j (flatSwapContact y')) y w) =
      flatCY i (j.2, j.1) y * flatAlphaY i y w
    rw [hcomp, hCo.2.2.2.2 (i.2, i.1) j _ hsw_hin]
    have hcy : flatCY (i.2, i.1) j (flatSwapContact y) = flatCY i (j.2, j.1) y := by
      simpa using flatSwap_CY i (j.2, j.1) y
    have halp : flatAlphaY (i.2, i.1) (flatSwapContact y) (flatSwapContact w) = flatAlphaY i y w := by
      simp [flatAlphaY_apply, p81ContactForm, flatSwapContact]; ring
    rw [hcy, halp]
  · intro i i2 j j2 y y2 _ _ hsame hin1 hin2
    rw [hD1.2.1, hD1.2.2.1] at hsame
    rw [hD2.2.1] at hin1 hin2
    rw [hD1.2.2.2.2.1, hD1.2.2.2.2.2, hD2.2.2.1, hD2.2.2.2.2.1, hD2.2.2.2.2.2]
    have hy2 : y2 = flatPhiY i i2 y := hsame.2.symm
    have h12 : y ∈ flatOY i i2 := hsame.1
    have hsw1 : flatSwapContact y ∈ flatOY (i.2, i.1) j := hin1
    have hsw2 : flatSwapContact y2 ∈ flatOY (i2.2, i2.1) j2 := hin2
    have hij' : y ∈ flatOY i (j.2, j.1) := (flatSwap_mem_OY i (j.2, j.1) y).mp hsw1
    have hi2j2' : flatPhiY i i2 y ∈ flatOY i2 (j2.2, j2.1) := by
      rw [← hy2]; exact (flatSwap_mem_OY i2 (j2.2, j2.1) y2).mp hsw2
    have hcoc1 := flatPhiY_cocycle i i2 (j2.2, j2.1) h12 hi2j2'
    have hjj2' : flatPhiY i (j.2, j.1) y ∈ flatOY (j.2, j.1) (j2.2, j2.1) := by
      have h1 := flatPhiY_mapsTo i (j.2, j.1) hij'
      have h2 := flatPhiY_invol i (j.2, j.1) hij'
      exact (flatPhiY_cocycle (j.2, j.1) i (j2.2, j2.1) h1 (by rw [h2]; exact hcoc1.1)).1
    have hy'eq : flatPhiY (i.2, i.1) j (flatSwapContact y) =
        flatSwapContact (flatPhiY i (j.2, j.1) y) := by
      simpa using flatSwap_phiY i (j.2, j.1) y
    dsimp only [flatRealAffHom, atlasCoord]
    rw [hy2, hy'eq]
    have hcy : flatCY j j2 (flatSwapContact (flatPhiY i (j.2, j.1) y)) =
        flatCY (j.2, j.1) (j2.2, j2.1) (flatPhiY i (j.2, j.1) y) := by
      simpa using flatSwap_CY (j.2, j.1) (j2.2, j2.1) (flatPhiY i (j.2, j.1) y)
    have ha : flatA j j2 (flatSwapContact (flatPhiY i (j.2, j.1) y)) =
        flatA (j.2, j.1) (j2.2, j2.1) (flatPhiY i (j.2, j.1) y) := by
      simpa using flatSwap_A (j.2, j.1) (j2.2, j2.1) (flatPhiY i (j.2, j.1) y)
    rw [hcy, ha]
    refine ⟨(hCo.1.2.2 i i2 (j2.2, j2.1) y h12 hi2j2').trans
        (hCo.1.2.2 i (j.2, j.1) (j2.2, j2.1) y hij' hjj2').symm, ?_⟩
    have hL := hTo.2.2 i i2 (j2.2, j2.1) y h12 hi2j2'
    have hR := hTo.2.2 i (j.2, j.1) (j2.2, j2.1) y hij' hjj2'
    linear_combination hR - hL
  · refine Filter.Eventually.of_forall fun x => ⟨fun a z1 => (a, z1), fun b z2 => (b, z2),
      fun a b z => ⟨?_, ?_⟩⟩
    · rw [hD1.2.1, hD1.2.2.1, hD2.2.1, hD2.2.2.1]
      have hself := flatQ_self_inChart x a b z
      have hU : (flatQ x a b z).2 ∈ flatUY (flatQ x a b z).1 := (hAt.2.1 _ _).2 hself
      have hfix := (hAt.2.2.1 _).2 _ hU
      have hself' : (flatRealAffHom.f (flatQ x a b z)).2 ∈
          flatOY (flatRealAffHom.f (flatQ x a b z)).1 (flatRealAffHom.f (flatQ x a b z)).1 :=
        (flatSwap_mem_OY _ _ _).mpr hself
      have hU' : (flatRealAffHom.f (flatQ x a b z)).2 ∈
          flatUY (flatRealAffHom.f (flatQ x a b z)).1 := (hAt.2.1 _ _).2 hself'
      have hfix' := (hAt.2.2.1 _).2 _ hU'
      cases sw
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, flat_conjQ_eq]
        exact ⟨flatQ x a b z, ⟨hself, hfix⟩, hU, ⟨hself', hfix'⟩⟩
      · simp only [↓reduceIte, Bool.not_true, flat_conjQ_eq]
        have hff : flatRealAffHom.f (flatRealAffHom.f (flatQ x a b z)) = flatQ x a b z := by
          rcases flatQ x a b z with ⟨⟨s1, s2⟩, y⟩; simp [flatRealAffHom, flatSwapContact_invol]
        exact ⟨flatRealAffHom.f (flatQ x a b z), ⟨hself', hfix'⟩, hU', by rw [hff]; exact ⟨hself, hfix⟩⟩
    · intro i j hini
      dsimp only
      rw [hD1.2.1] at hini
      cases sw
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, flat_conjTau_eq] at hini ⊢
        intro _ _ _
        exact flat_skyLift_all x a b z i (j.2, j.1) hini
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, flat_conjQ_eq, flat_conjTau_eq,
          hB.2.2.1] at hini ⊢
        intro _ _ _
        have hsw_ini : flatSwapContact (flatQ x a b z).2 ∈ flatOY ((flatQ x a b z).1.2, (flatQ x a b z).1.1) i := hini
        have hini' : AtlasInChart flatOY (flatQ x a b z) (i.2, i.1) :=
          (flatSwap_mem_OY _ (i.2, i.1) _).mp hsw_ini
        have hcoord : atlasCoord flatPhiY (flatRealAffHom.f (flatQ x a b z)) i =
            flatSwapContact (atlasCoord flatPhiY (flatQ x a b z) (i.2, i.1)) := by
          simpa [atlasCoord, flatRealAffHom] using flatSwap_phiY (flatQ x a b z).1 (i.2, i.1) (flatQ x a b z).2
        have hlift := flat_skyLift_all x a b z (i.2, i.1) j hini'
        change flatTau x a b z j =
          (flatCY i (j.2, j.1) (atlasCoord flatPhiY (flatRealAffHom.f (flatQ x a b z)) i))⁻¹ *
            flatTau x a b z (i.2, i.1) +
          flatA i (j.2, j.1) (atlasCoord flatPhiY (flatRealAffHom.f (flatQ x a b z)) i)
        rw [hcoord]
        have hcy : flatCY i (j.2, j.1) (flatSwapContact (atlasCoord flatPhiY (flatQ x a b z) (i.2, i.1))) =
            flatCY (i.2, i.1) j (atlasCoord flatPhiY (flatQ x a b z) (i.2, i.1)) := by
          simpa using flatSwap_CY (i.2, i.1) j (atlasCoord flatPhiY (flatQ x a b z) (i.2, i.1))
        have ha : flatA i (j.2, j.1) (flatSwapContact (atlasCoord flatPhiY (flatQ x a b z) (i.2, i.1))) =
            flatA (i.2, i.1) j (atlasCoord flatPhiY (flatQ x a b z) (i.2, i.1)) := by
          simpa using flatSwap_A (i.2, i.1) j (atlasCoord flatPhiY (flatQ x a b z) (i.2, i.1))
        rw [hcy, ha]; exact hlift

private lemma flat_real_involution :
    IsCalibratedAffineRealityInvolution flatCalAff flatRealAffHom := by
  have hB := flat_conjCalAff_basic
  refine ⟨flat_real_comparison_core false, ?_, ?_, ?_⟩
  · rw [hB.2.2.2.2.2.2]; exact flat_real_comparison_core true
  · rw [hB.2.2.2.2.2.2]; exact Filter.EventuallyEq.rfl
  · rw [hB.2.2.2.2.2.2]; exact Filter.EventuallyEq.rfl

/-- Proof of Appendix H.4 Block B2d1 (`T_h_4b2d1_flat_cal_aff_v1`). -/
theorem S_h_4b2d1_flat_cal_aff_v1_v1
    (h57 : T_5_7_d78_projective_jet_and_root_v1)
    (hCech : T_p1p1_cech_H0) :
    T_h_4b2d1_flat_cal_aff_v1 :=
  ⟨flat_isCalibratedAffineObject h57 hCech,
   flat_isDarbouxCalibratedAffine,
   flatPhiY_mapsTo,
   fun σ τ _ hy => flatPhiY_invol σ τ hy,
   fun σ τ υ _ h1 h2 => flatPhiY_cocycle σ τ υ h1 h2,
   fun x a b z σ => (flatQ_inChart_iff x a b z σ).trans (by tauto),
   fun x a b z σ h => flatQ_atlasCoord x a b z σ h,
   flat_id_physicalArrow 1 FullSpinGroup.vectorMatrix_one,
   flat_id_physicalArrow FullSpinGroup.central FullSpinGroup.vectorMatrix_central,
   flat_mov_physicalArrow,
   flat_real_involution⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
