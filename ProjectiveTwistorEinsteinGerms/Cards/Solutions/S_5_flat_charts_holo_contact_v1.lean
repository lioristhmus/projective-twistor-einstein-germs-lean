module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_holo_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.LinearCombination

/-!
Strategy: the line-bundle laws and the transformation law of `α` are `T_5_flat_charts_cocycle`
and `T_5_flat_charts_contact`. The multipliers are products of `1` or `ζ⁻¹` and `1` or `ϱ⁻¹`,
holomorphic on the overlaps. `α` is affine in `x` with `dα(v, w) = v₂w₁ + v₃w₄ − w₂v₁ − w₃v₄`;
testing against `∂_ϱ`, `∂_s`, `∂_{w¹} − ϱ∂_{w⁰}`, `∂_ζ − s∂_{w⁰}` (all in `ker α`) and using
`α(v) = 0` gives `v = 0`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_flat_charts_holo_contact_v1.key (P : Prop) [Decidable P] (k : Fin 5) (x : P9Pt)
    (h : ¬P → x k ≠ 0) : DifferentiableAt ℂ (fun y : P9Pt => if P then (1 : ℂ) else (y k)⁻¹) x := by
  by_cases hP : P
  · have e : (fun y : P9Pt => if P then (1 : ℂ) else (y k)⁻¹) = fun _ => 1 :=
      funext fun y => by simp [hP]
    rw [e]
    exact differentiableAt_const _
  · have e : (fun y : P9Pt => if P then (1 : ℂ) else (y k)⁻¹) = fun y => (y k)⁻¹ :=
      funext fun y => by simp [hP]
    rw [e]
    exact ((hasFDerivAt_apply (𝕜 := ℂ) k x).differentiableAt).fun_inv (h hP)

theorem S_5_flat_charts_holo_contact_v1.hD (x : P9Pt) :
    HasFDerivAt k5AlphaCLM (((0 : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ)) +
      (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ).smulRight
        (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ)) +
      (ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ).smulRight
        (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ)) x :=
  ((hasFDerivAt_const (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ) x).fun_add
    ((hasFDerivAt_apply (𝕜 := ℂ) (2 : Fin 5) x).smul_const
      (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ))).fun_add
    ((hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 5) x).smul_const
      (ContinuousLinearMap.proj 4 : P9Pt →L[ℂ] ℂ))

theorem S_5_flat_charts_holo_contact_v1.dd (x v w : P9Pt) :
    fderiv ℂ k5AlphaCLM x v w = 0 + v 2 * w 1 + v 3 * w 4 := by
  rw [(S_5_flat_charts_holo_contact_v1.hD x).fderiv]
  rfl

theorem S_5_flat_charts_holo_contact_v1 (hcoc : T_5_flat_charts_cocycle)
    (hcon : T_5_flat_charts_contact) : T_5_flat_charts_holo_contact := by
  unfold T_5_flat_charts_holo_contact
  unfold T_5_flat_charts_cocycle at hcoc
  unfold T_5_flat_charts_contact at hcon
  obtain ⟨c1, -, c3, -, -⟩ := hcoc
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro c c' x hx
    have ov : (c.1 ≠ c'.1 → x 4 ≠ 0) ∧ (c.2 ≠ c'.2 → x 2 ≠ 0) := hx
    exact ((S_5_flat_charts_holo_contact_v1.key (c.1 = c'.1) 4 x ov.1).fun_mul
      (S_5_flat_charts_holo_contact_v1.key (c.2 = c'.2) 2 x ov.2)).differentiableWithinAt
  · intro c x _
    exact (c1 c x).2.2
  · intro c c' c'' x hx hy
    exact (c3 c c' c'' x hx hy).2.2
  · intro c x _
    exact (S_5_flat_charts_holo_contact_v1.hD x).differentiableAt.differentiableWithinAt
  · intro c x _ h
    have h1 := congrArg (fun L : P9Pt →L[ℂ] ℂ => L ![1, 0, 0, 0, 0]) h
    have h2 : (1 : ℂ) + x 2 * 0 + x 3 * 0 = 0 := h1
    simp at h2
  · intro c x _ v hv hw
    have hv' : v 0 + x 2 * v 1 + x 3 * v 4 = 0 := hv
    have hw' : ∀ w, k5AlphaCLM x w = 0 → formDeriv k5AlphaCLM x v w = 0 := hw
    have F : ∀ a0 a1 a2 a3 a4 : ℂ, formDeriv k5AlphaCLM x v ![a0, a1, a2, a3, a4] =
        (0 + v 2 * a1 + v 3 * a4) - (0 + a2 * v 1 + a3 * v 4) := by
      intro a0 a1 a2 a3 a4
      unfold formDeriv
      rw [S_5_flat_charts_holo_contact_v1.dd, S_5_flat_charts_holo_contact_v1.dd]
      rfl
    have t1 := hw' ![0, 0, 1, 0, 0] (by
      show (0 : ℂ) + x 2 * 0 + x 3 * 0 = 0
      ring)
    have t2 := hw' ![0, 0, 0, 1, 0] (by
      show (0 : ℂ) + x 2 * 0 + x 3 * 0 = 0
      ring)
    have t3 := hw' ![-x 2, 1, 0, 0, 0] (by
      show -x 2 + x 2 * 1 + x 3 * 0 = 0
      ring)
    have t4 := hw' ![-x 3, 0, 0, 0, 1] (by
      show -x 3 + x 2 * 0 + x 3 * 1 = 0
      ring)
    rw [F] at t1 t2 t3 t4
    have e1 : v 1 = 0 := by linear_combination -t1
    have e4 : v 4 = 0 := by linear_combination -t2
    have e2 : v 2 = 0 := by linear_combination t3
    have e3 : v 3 = 0 := by linear_combination t4
    have e0 : v 0 = 0 := by linear_combination hv' - x 2 * e1 - x 3 * e4
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
  · intro c c' x hx v
    exact (hcon.1 c c' x hx).2 v

end ProjectiveTwistorEinsteinGerms.Cards
