module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.LinearCombination

/-!
Strategy: `α` only reads the components `0, 1, 4` of a tangent vector. For the `κ` flip these
are coordinates, and `α(Kx)(DK v) = ϱ⁻¹ α(x)(v)`; for the `π` flip they are `w⁰/ζ`, `w¹/ζ`,
`1/ζ`, and `α(Px)(DP v) = ζ⁻¹ α(x)(v)` (field identities via `ζ ζ⁻¹ = 1`). The composite flip
multiplies the factors by the chain rule. The graph-coordinate identity is `ring`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_flat_charts_contact_v1.fd_apply {x : P9Pt} {Φ : P9Pt → P9Pt}
    (h : DifferentiableAt ℂ Φ x) (i : Fin 5) (v : P9Pt) :
    fderiv ℂ Φ x v i = fderiv ℂ (fun p => Φ p i) x v := by
  rw [fderiv_apply h i]
  rfl

theorem S_5_flat_charts_contact_v1.contK (x : P9Pt) (h2 : x 2 ≠ 0) :
    DifferentiableAt ℂ k5FlipKappa x ∧
      ∀ v, k5Alpha (k5FlipKappa x) (fderiv ℂ k5FlipKappa x v) = (x 2)⁻¹ * k5Alpha x v := by
  have c2 := (hasFDerivAt_apply (𝕜 := ℂ) (2 : Fin 5) x).differentiableAt
  have c3 := (hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 5) x).differentiableAt
  have hd : DifferentiableAt ℂ k5FlipKappa x := by
    refine differentiableAt_pi.2 (fun i => ?_)
    fin_cases i
    · exact (hasFDerivAt_apply (𝕜 := ℂ) 1 x).differentiableAt
    · exact (hasFDerivAt_apply (𝕜 := ℂ) 0 x).differentiableAt
    · exact c2.fun_inv h2
    · show DifferentiableAt ℂ (fun y : P9Pt => y 3 / y 2) x
      rw [show (fun y : P9Pt => y 3 / y 2) = fun y => y 3 * (y 2)⁻¹ from
        funext fun y => div_eq_mul_inv _ _]
      exact c3.fun_mul (c2.fun_inv h2)
    · exact (hasFDerivAt_apply (𝕜 := ℂ) 4 x).differentiableAt
  refine ⟨hd, fun v => ?_⟩
  have hi := mul_inv_cancel₀ h2
  have e0 : (fun y : P9Pt => k5FlipKappa y 0) = fun y => y 1 := rfl
  have e1 : (fun y : P9Pt => k5FlipKappa y 1) = fun y => y 0 := rfl
  have e4 : (fun y : P9Pt => k5FlipKappa y 4) = fun y => y 4 := rfl
  have a0 : fderiv ℂ k5FlipKappa x v 0 = v 1 := by
    rw [S_5_flat_charts_contact_v1.fd_apply hd 0 v, e0, (hasFDerivAt_apply (𝕜 := ℂ) 1 x).fderiv]
    rfl
  have a1 : fderiv ℂ k5FlipKappa x v 1 = v 0 := by
    rw [S_5_flat_charts_contact_v1.fd_apply hd 1 v, e1, (hasFDerivAt_apply (𝕜 := ℂ) 0 x).fderiv]
    rfl
  have a4 : fderiv ℂ k5FlipKappa x v 4 = v 4 := by
    rw [S_5_flat_charts_contact_v1.fd_apply hd 4 v, e4, (hasFDerivAt_apply (𝕜 := ℂ) 4 x).fderiv]
    rfl
  show fderiv ℂ k5FlipKappa x v 0 + (x 2)⁻¹ * fderiv ℂ k5FlipKappa x v 1 +
    x 3 / x 2 * fderiv ℂ k5FlipKappa x v 4 = (x 2)⁻¹ * (v 0 + x 2 * v 1 + x 3 * v 4)
  rw [a0, a1, a4]
  linear_combination (-v 1) * hi

theorem S_5_flat_charts_contact_v1.contP (x : P9Pt) (h4 : x 4 ≠ 0) :
    DifferentiableAt ℂ k5FlipPi x ∧
      ∀ v, k5Alpha (k5FlipPi x) (fderiv ℂ k5FlipPi x v) = (x 4)⁻¹ * k5Alpha x v := by
  have c0 := (hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin 5) x).differentiableAt
  have c1 := (hasFDerivAt_apply (𝕜 := ℂ) (1 : Fin 5) x).differentiableAt
  have c2 := (hasFDerivAt_apply (𝕜 := ℂ) (2 : Fin 5) x).differentiableAt
  have c3 := (hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 5) x).differentiableAt
  have c4 := (hasFDerivAt_apply (𝕜 := ℂ) (4 : Fin 5) x).differentiableAt
  have hd : DifferentiableAt ℂ k5FlipPi x := by
    refine differentiableAt_pi.2 (fun i => ?_)
    fin_cases i
    · show DifferentiableAt ℂ (fun y : P9Pt => y 0 / y 4) x
      rw [show (fun y : P9Pt => y 0 / y 4) = fun y => y 0 * (y 4)⁻¹ from
        funext fun y => div_eq_mul_inv _ _]
      exact c0.fun_mul (c4.fun_inv h4)
    · show DifferentiableAt ℂ (fun y : P9Pt => y 1 / y 4) x
      rw [show (fun y : P9Pt => y 1 / y 4) = fun y => y 1 * (y 4)⁻¹ from
        funext fun y => div_eq_mul_inv _ _]
      exact c1.fun_mul (c4.fun_inv h4)
    · exact c2
    · exact ((c0.fun_add (c2.fun_mul c1)).fun_add (c4.fun_mul c3)).fun_neg
    · exact c4.fun_inv h4
  refine ⟨hd, fun v => ?_⟩
  have hi := mul_inv_cancel₀ h4
  have hI4 : HasFDerivAt (fun y : P9Pt => (y 4)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(x 4 ^ 2)⁻¹)).comp
        (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ)) x :=
    (hasFDerivAt_inv h4).comp x (hasFDerivAt_apply (𝕜 := ℂ) 4 x)
  have h0 := (hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin 5) x).fun_mul hI4
  have h1 := (hasFDerivAt_apply (𝕜 := ℂ) (1 : Fin 5) x).fun_mul hI4
  have e0 : (fun y : P9Pt => k5FlipPi y 0) = fun y => y 0 * (y 4)⁻¹ :=
    funext fun y => div_eq_mul_inv (y 0) (y 4)
  have e1 : (fun y : P9Pt => k5FlipPi y 1) = fun y => y 1 * (y 4)⁻¹ :=
    funext fun y => div_eq_mul_inv (y 1) (y 4)
  have e4 : (fun y : P9Pt => k5FlipPi y 4) = fun y => (y 4)⁻¹ := rfl
  have a0 : fderiv ℂ k5FlipPi x v 0 = x 0 * (v 4 * -(x 4 ^ 2)⁻¹) + (x 4)⁻¹ * v 0 := by
    rw [S_5_flat_charts_contact_v1.fd_apply hd 0 v, e0, h0.fderiv]
    rfl
  have a1 : fderiv ℂ k5FlipPi x v 1 = x 1 * (v 4 * -(x 4 ^ 2)⁻¹) + (x 4)⁻¹ * v 1 := by
    rw [S_5_flat_charts_contact_v1.fd_apply hd 1 v, e1, h1.fderiv]
    rfl
  have a4 : fderiv ℂ k5FlipPi x v 4 = v 4 * -(x 4 ^ 2)⁻¹ := by
    rw [S_5_flat_charts_contact_v1.fd_apply hd 4 v, e4, hI4.fderiv]
    rfl
  show fderiv ℂ k5FlipPi x v 0 + x 2 * fderiv ℂ k5FlipPi x v 1 +
    (-(x 0 + x 2 * x 1 + x 4 * x 3)) * fderiv ℂ k5FlipPi x v 4 =
      (x 4)⁻¹ * (v 0 + x 2 * v 1 + x 3 * v 4)
  rw [a0, a1, a4]
  linear_combination (x 3 * v 4 * (x 4)⁻¹) * hi

theorem S_5_flat_charts_contact_v1.contPK (x : P9Pt) (h4 : x 4 ≠ 0) (h2 : x 2 ≠ 0) :
    DifferentiableAt ℂ (fun y => k5FlipPi (k5FlipKappa y)) x ∧
      ∀ v, k5Alpha (k5FlipPi (k5FlipKappa x))
        (fderiv ℂ (fun y => k5FlipPi (k5FlipKappa y)) x v) =
          (x 4)⁻¹ * (x 2)⁻¹ * k5Alpha x v := by
  obtain ⟨dK, aK⟩ := S_5_flat_charts_contact_v1.contK x h2
  obtain ⟨dP, aP⟩ := S_5_flat_charts_contact_v1.contP (k5FlipKappa x) h4
  refine ⟨dP.comp x dK, fun v => ?_⟩
  rw [fderiv_fun_comp x dP dK]
  show k5Alpha (k5FlipPi (k5FlipKappa x))
    (fderiv ℂ k5FlipPi (k5FlipKappa x) (fderiv ℂ k5FlipKappa x v)) = _
  rw [aP, aK]
  show (x 4)⁻¹ * ((x 2)⁻¹ * k5Alpha x v) = _
  ring

theorem S_5_flat_charts_contact_v1 : T_5_flat_charts_contact := by
  unfold T_5_flat_charts_contact
  refine ⟨?_, fun x v => ?_⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ x hx
    have ov : (i ≠ i' → x 4 ≠ 0) ∧ (j ≠ j' → x 2 ≠ 0) := hx
    by_cases hi : i = i' <;> by_cases hj : j = j'
    · subst hi
      subst hj
      have eΨ : k5Transition (i, j) (i, j) = id := by
        funext y
        simp [k5Transition]
      rw [eΨ]
      refine ⟨differentiableAt_id, fun v => ?_⟩
      rw [fderiv_id]
      simp [k5Multiplier]
    · subst hi
      have eΨ : k5Transition (i, j) (i, j') = k5FlipKappa := by
        funext y
        simp [k5Transition, hj]
      have em : k5Multiplier (i, j) (i, j') x = (x 2)⁻¹ := by simp [k5Multiplier, hj]
      rw [eΨ, em]
      exact S_5_flat_charts_contact_v1.contK x (ov.2 hj)
    · subst hj
      have eΨ : k5Transition (i, j) (i', j) = k5FlipPi := by
        funext y
        simp [k5Transition, hi]
      have em : k5Multiplier (i, j) (i', j) x = (x 4)⁻¹ := by simp [k5Multiplier, hi]
      rw [eΨ, em]
      exact S_5_flat_charts_contact_v1.contP x (ov.1 hi)
    · have eΨ : k5Transition (i, j) (i', j') = fun y => k5FlipPi (k5FlipKappa y) := by
        funext y
        simp [k5Transition, hi, hj]
      have em : k5Multiplier (i, j) (i', j') x = (x 4)⁻¹ * (x 2)⁻¹ := by
        simp [k5Multiplier, hi, hj]
      rw [eΨ, em]
      exact S_5_flat_charts_contact_v1.contPK x (ov.1 hi) (ov.2 hj)
  · show v 0 + x 2 * v 1 + x 3 * v 4 = (v 0 + x 2 * v 1 + x 1 * v 2) - x 1 * v 2 - (-x 3) * v 4
    ring

end ProjectiveTwistorEinsteinGerms.Cards
