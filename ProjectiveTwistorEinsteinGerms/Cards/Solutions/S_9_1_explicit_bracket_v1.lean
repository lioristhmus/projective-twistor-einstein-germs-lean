module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_1_explicit_bracket
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_9_1_explicit_bracket_v1.dco {ι : Type} [Fintype ι] (j : ι) (x v : ι → ℂ) :
    ∃ L : (ι → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y : ι → ℂ => y j) L x ∧ L v = v j :=
  ⟨_, hasFDerivAt_apply j x, rfl⟩

theorem S_9_1_explicit_bracket_v1.dcm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x v : E} {a : ℂ} (c : ℂ)
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => c * f y) L x ∧ L v = c * a := by
  obtain ⟨L, hL, hv⟩ := hf
  exact ⟨c • L, hL.const_mul c, by rw [smul_apply, hv, smul_eq_mul]⟩

theorem S_9_1_explicit_bracket_v1.dmul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x v : E} {a b : ℂ}
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a)
    (hg : ∃ L : E →L[ℂ] ℂ, HasFDerivAt g L x ∧ L v = b) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => f y * g y) L x ∧ L v = a * g x + f x * b := by
  obtain ⟨L₁, h₁, v₁⟩ := hf
  obtain ⟨L₂, h₂, v₂⟩ := hg
  refine ⟨f x • L₂ + g x • L₁, h₁.fun_mul h₂, ?_⟩
  rw [add_apply, smul_apply, smul_apply, v₁, v₂, smul_eq_mul, smul_eq_mul]
  ring

theorem S_9_1_explicit_bracket_v1.dadd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x v : E} {a b : ℂ}
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a)
    (hg : ∃ L : E →L[ℂ] ℂ, HasFDerivAt g L x ∧ L v = b) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => f y + g y) L x ∧ L v = a + b := by
  obtain ⟨L₁, h₁, v₁⟩ := hf
  obtain ⟨L₂, h₂, v₂⟩ := hg
  exact ⟨L₁ + L₂, h₁.fun_add h₂, by rw [add_apply, v₁, v₂]⟩

theorem S_9_1_explicit_bracket_v1.dpow {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x v : E} {a : ℂ} (n : ℕ)
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => f y ^ (n + 1)) L x ∧
      L v = ((n : ℂ) + 1) * f x ^ n * a := by
  obtain ⟨L, hL, hv⟩ := hf
  refine ⟨_, hL.pow (n + 1), ?_⟩
  rw [smul_apply, hv, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add_one]

theorem S_9_1_explicit_bracket_v1.dinv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x v : E} {a : ℂ}
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a) (hx : f x ≠ 0) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => (f y)⁻¹) L x ∧ L v = -((f x ^ 2)⁻¹ * a) := by
  obtain ⟨L, hL, hv⟩ := hf
  refine ⟨_, (hasFDerivAt_inv hx).comp x hL, ?_⟩
  rw [ContinuousLinearMap.comp_apply, hv, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  ring

/-- The derivative of `F = y_0^4 y_2^{-1}` on a base chart. -/
theorem S_9_1_explicit_bracket_v1.Fv (y : P9Base) (hy : y 2 ≠ 0) (v : P9Base) :
    fderiv ℂ (fun y : P9Base => y 0 ^ 4 * (y 2)⁻¹) y v =
      4 * y 0 ^ 3 * v 0 * (y 2)⁻¹ - y 0 ^ 4 * (y 2 ^ 2)⁻¹ * v 2 := by
  obtain ⟨L, hL, hv⟩ := S_9_1_explicit_bracket_v1.dmul
    (S_9_1_explicit_bracket_v1.dpow 3 (S_9_1_explicit_bracket_v1.dco 0 y v))
    (S_9_1_explicit_bracket_v1.dinv (S_9_1_explicit_bracket_v1.dco 2 y v) hy)
  refine (congrArg (fun T : P9Base →L[ℂ] ℂ => T v) hL.fderiv).trans (hv.trans ?_)
  ring

theorem S_9_1_explicit_bracket_v1.fdiv :
    (fun y : P9Base => y 0 ^ 4 / y 2) = fun y => y 0 ^ 4 * (y 2)⁻¹ :=
  funext fun _ => div_eq_mul_inv _ _

theorem S_9_1_explicit_bracket_v1.F0 (y : P9Base) (hy : y 2 ≠ 0) :
    p9BaseD 0 (fun y : P9Base => y 0 ^ 4 / y 2) y = 4 * y 0 ^ 3 / y 2 := by
  rw [S_9_1_explicit_bracket_v1.fdiv]
  refine (S_9_1_explicit_bracket_v1.Fv y hy _).trans ?_
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
  ring

theorem S_9_1_explicit_bracket_v1.F1 (y : P9Base) (hy : y 2 ≠ 0) :
    p9BaseD 1 (fun y : P9Base => y 0 ^ 4 / y 2) y = 0 := by
  rw [S_9_1_explicit_bracket_v1.fdiv]
  refine (S_9_1_explicit_bracket_v1.Fv y hy _).trans ?_
  rw [Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide),
    Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
  ring

theorem S_9_1_explicit_bracket_v1.posval (x : P9Pt) (hx4 : x 4 ≠ 0) :
    p9PosLift (fun y : P9Base => y 0 ^ 4 / y 2) x = -4 * x 2 * x 0 ^ 3 / x 4 := by
  have c0 : p9PosChart x 0 = x 0 := rfl
  have c2 : p9PosChart x 2 = x 4 := rfl
  have hy : p9PosChart x 2 ≠ 0 := by rw [c2]; exact hx4
  show p9BaseD 1 (fun y : P9Base => y 0 ^ 4 / y 2) (p9PosChart x)
      - x 2 * p9BaseD 0 (fun y : P9Base => y 0 ^ 4 / y 2) (p9PosChart x) = _
  rw [S_9_1_explicit_bracket_v1.F1 _ hy, S_9_1_explicit_bracket_v1.F0 _ hy, c0, c2]
  ring

theorem S_9_1_explicit_bracket_v1.negval (x : P9Pt) (hx2 : x 2 ≠ 0) :
    p9NegLift (fun y : P9Base => y 0 ^ 4 / y 2) x =
      -4 * x 4 * (x 0 + x 2 * x 1 + x 4 * x 3) ^ 3 / x 2 := by
  have c0 : p9NegChart x 0 = -x 0 - x 2 * x 1 - x 4 * x 3 := rfl
  have c2 : p9NegChart x 2 = x 2 := rfl
  have hy : p9NegChart x 2 ≠ 0 := by rw [c2]; exact hx2
  show -p9BaseD 1 (fun y : P9Base => y 0 ^ 4 / y 2) (p9NegChart x)
      + x 4 * p9BaseD 0 (fun y : P9Base => y 0 ^ 4 / y 2) (p9NegChart x) = _
  rw [S_9_1_explicit_bracket_v1.F1 _ hy, S_9_1_explicit_bracket_v1.F0 _ hy, c0, c2]
  ring

/-- Directional derivative of `H = -4 r a^3 ζ^{-1}`. -/
theorem S_9_1_explicit_bracket_v1.Hv (x : P9Pt) (hx4 : x 4 ≠ 0) (v : P9Pt) :
    fderiv ℂ (fun y : P9Pt => -4 * y 2 * y 0 ^ 3 * (y 4)⁻¹) x v =
      -4 * v 2 * x 0 ^ 3 * (x 4)⁻¹ - 12 * x 2 * x 0 ^ 2 * v 0 * (x 4)⁻¹
        + 4 * x 2 * x 0 ^ 3 * (x 4 ^ 2)⁻¹ * v 4 := by
  obtain ⟨L, hL, hv⟩ := S_9_1_explicit_bracket_v1.dmul
    (S_9_1_explicit_bracket_v1.dmul
      (S_9_1_explicit_bracket_v1.dcm (-4) (S_9_1_explicit_bracket_v1.dco 2 x v))
      (S_9_1_explicit_bracket_v1.dpow 2 (S_9_1_explicit_bracket_v1.dco 0 x v)))
    (S_9_1_explicit_bracket_v1.dinv (S_9_1_explicit_bracket_v1.dco 4 x v) hx4)
  refine (congrArg (fun T : P9Pt →L[ℂ] ℂ => T v) hL.fderiv).trans (hv.trans ?_)
  ring

/-- Directional derivative of `K = -4 ζ u^3 r^{-1}`, `u = a + r b + ζ s`. -/
theorem S_9_1_explicit_bracket_v1.Kv (x : P9Pt) (hx2 : x 2 ≠ 0) (v : P9Pt) :
    fderiv ℂ (fun y : P9Pt => -4 * y 4 * (y 0 + y 2 * y 1 + y 4 * y 3) ^ 3 * (y 2)⁻¹) x v =
      -4 * v 4 * (x 0 + x 2 * x 1 + x 4 * x 3) ^ 3 * (x 2)⁻¹
        - 12 * x 4 * (x 0 + x 2 * x 1 + x 4 * x 3) ^ 2
          * (v 0 + v 2 * x 1 + x 2 * v 1 + v 4 * x 3 + x 4 * v 3) * (x 2)⁻¹
        + 4 * x 4 * (x 0 + x 2 * x 1 + x 4 * x 3) ^ 3 * (x 2 ^ 2)⁻¹ * v 2 := by
  have hu := S_9_1_explicit_bracket_v1.dadd (S_9_1_explicit_bracket_v1.dadd
    (S_9_1_explicit_bracket_v1.dco 0 x v)
    (S_9_1_explicit_bracket_v1.dmul (S_9_1_explicit_bracket_v1.dco 2 x v)
      (S_9_1_explicit_bracket_v1.dco 1 x v)))
    (S_9_1_explicit_bracket_v1.dmul (S_9_1_explicit_bracket_v1.dco 4 x v)
      (S_9_1_explicit_bracket_v1.dco 3 x v))
  obtain ⟨L, hL, hv⟩ := S_9_1_explicit_bracket_v1.dmul
    (S_9_1_explicit_bracket_v1.dmul
      (S_9_1_explicit_bracket_v1.dcm (-4) (S_9_1_explicit_bracket_v1.dco 4 x v))
      (S_9_1_explicit_bracket_v1.dpow 2 hu))
    (S_9_1_explicit_bracket_v1.dinv (S_9_1_explicit_bracket_v1.dco 2 x v) hx2)
  refine (congrArg (fun T : P9Pt →L[ℂ] ℂ => T v) hL.fderiv).trans (hv.trans ?_)
  ring

theorem S_9_1_explicit_bracket_v1.Hp (x : P9Pt) (hx4 : x 4 ≠ 0) (i : Fin 5) (d0 d2 d4 : ℂ)
    (h0 : (Pi.single i (1 : ℂ) : P9Pt) 0 = d0) (h2 : (Pi.single i (1 : ℂ) : P9Pt) 2 = d2)
    (h4 : (Pi.single i (1 : ℂ) : P9Pt) 4 = d4) :
    p9D i (fun y : P9Pt => -4 * y 2 * y 0 ^ 3 * (y 4)⁻¹) x =
      -4 * d2 * x 0 ^ 3 * (x 4)⁻¹ - 12 * x 2 * x 0 ^ 2 * d0 * (x 4)⁻¹
        + 4 * x 2 * x 0 ^ 3 * (x 4 ^ 2)⁻¹ * d4 := by
  subst h0 h2 h4
  exact S_9_1_explicit_bracket_v1.Hv x hx4 _

theorem S_9_1_explicit_bracket_v1.Kp (x : P9Pt) (hx2 : x 2 ≠ 0) (i : Fin 5)
    (d0 d1 d2 d3 d4 : ℂ)
    (h0 : (Pi.single i (1 : ℂ) : P9Pt) 0 = d0) (h1 : (Pi.single i (1 : ℂ) : P9Pt) 1 = d1)
    (h2 : (Pi.single i (1 : ℂ) : P9Pt) 2 = d2) (h3 : (Pi.single i (1 : ℂ) : P9Pt) 3 = d3)
    (h4 : (Pi.single i (1 : ℂ) : P9Pt) 4 = d4) :
    p9D i (fun y : P9Pt => -4 * y 4 * (y 0 + y 2 * y 1 + y 4 * y 3) ^ 3 * (y 2)⁻¹) x =
      -4 * d4 * (x 0 + x 2 * x 1 + x 4 * x 3) ^ 3 * (x 2)⁻¹
        - 12 * x 4 * (x 0 + x 2 * x 1 + x 4 * x 3) ^ 2
          * (d0 + d2 * x 1 + x 2 * d1 + d4 * x 3 + x 4 * d3) * (x 2)⁻¹
        + 4 * x 4 * (x 0 + x 2 * x 1 + x 4 * x 3) ^ 3 * (x 2 ^ 2)⁻¹ * d2 := by
  subst h0 h1 h2 h3 h4
  exact S_9_1_explicit_bracket_v1.Kv x hx2 _

theorem S_9_1_explicit_bracket_v1.o (i : Fin 5) : (Pi.single i (1 : ℂ) : P9Pt) i = 1 :=
  Pi.single_eq_same i 1

theorem S_9_1_explicit_bracket_v1.z (i j : Fin 5) (h : j ≠ i) :
    (Pi.single i (1 : ℂ) : P9Pt) j = 0 :=
  Pi.single_eq_of_ne h 1

theorem S_9_1_explicit_bracket_v1.partial_eqOn (U : Set P9Pt) (hU : IsOpen U)
    (f f' : P9Pt → ℂ) (hf : Set.EqOn f f' U) (i : Fin 5) :
    Set.EqOn (p9D i f) (p9D i f') U := by
  intro x hx
  have hev : f =ᶠ[nhds x] f' := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hf
  simp only [p9D, hev.fderiv_eq]

theorem S_9_1_explicit_bracket_v1 : T_9_1_explicit_bracket := by
  unfold T_9_1_explicit_bracket
  intro x hx
  have hx2 : x 2 ≠ 0 := (show x 2 ≠ 0 ∧ x 4 ≠ 0 from hx).1
  have hx4 : x 4 ≠ 0 := (show x 2 ≠ 0 ∧ x 4 ≠ 0 from hx).2
  refine ⟨S_9_1_explicit_bracket_v1.posval x hx4, S_9_1_explicit_bracket_v1.negval x hx2, ?_⟩
  have hO : IsOpen p9Overlap := by
    show IsOpen ({y : P9Pt | y 2 ≠ 0} ∩ {y : P9Pt | y 4 ≠ 0})
    exact (isOpen_ne_fun (continuous_apply 2) continuous_const).inter
      (isOpen_ne_fun (continuous_apply 4) continuous_const)
  have hh : Set.EqOn (p9PosLift (fun y : P9Base => y 0 ^ 4 / y 2))
      (fun y : P9Pt => -4 * y 2 * y 0 ^ 3 * (y 4)⁻¹) p9Overlap := fun y hy =>
    (S_9_1_explicit_bracket_v1.posval y (show y 2 ≠ 0 ∧ y 4 ≠ 0 from hy).2).trans
      (div_eq_mul_inv _ _)
  have hk : Set.EqOn (p9NegLift (fun y : P9Base => y 0 ^ 4 / y 2))
      (fun y : P9Pt => -4 * y 4 * (y 0 + y 2 * y 1 + y 4 * y 3) ^ 3 * (y 2)⁻¹) p9Overlap :=
    fun y hy =>
    (S_9_1_explicit_bracket_v1.negval y (show y 2 ≠ 0 ∧ y 4 ≠ 0 from hy).1).trans
      (div_eq_mul_inv _ _)
  have dh := S_9_1_explicit_bracket_v1.partial_eqOn _ hO _ _ hh
  have dk := S_9_1_explicit_bracket_v1.partial_eqOn _ hO _ _ hk
  simp only [p9Bracket, p9ContactField, dh 0 hx, dh 1 hx, dh 2 hx, dh 3 hx, dh 4 hx,
    dk 0 hx, dk 1 hx, dk 2 hx, dk 3 hx, dk 4 hx, hh hx, hk hx]
  rw [S_9_1_explicit_bracket_v1.Hp x hx4 0 1 0 0 (S_9_1_explicit_bracket_v1.o 0)
      (S_9_1_explicit_bracket_v1.z 0 2 (by decide)) (S_9_1_explicit_bracket_v1.z 0 4 (by decide)),
    S_9_1_explicit_bracket_v1.Hp x hx4 1 0 0 0 (S_9_1_explicit_bracket_v1.z 1 0 (by decide))
      (S_9_1_explicit_bracket_v1.z 1 2 (by decide)) (S_9_1_explicit_bracket_v1.z 1 4 (by decide)),
    S_9_1_explicit_bracket_v1.Hp x hx4 2 0 1 0 (S_9_1_explicit_bracket_v1.z 2 0 (by decide))
      (S_9_1_explicit_bracket_v1.o 2) (S_9_1_explicit_bracket_v1.z 2 4 (by decide)),
    S_9_1_explicit_bracket_v1.Hp x hx4 3 0 0 0 (S_9_1_explicit_bracket_v1.z 3 0 (by decide))
      (S_9_1_explicit_bracket_v1.z 3 2 (by decide)) (S_9_1_explicit_bracket_v1.z 3 4 (by decide)),
    S_9_1_explicit_bracket_v1.Hp x hx4 4 0 0 1 (S_9_1_explicit_bracket_v1.z 4 0 (by decide))
      (S_9_1_explicit_bracket_v1.z 4 2 (by decide)) (S_9_1_explicit_bracket_v1.o 4)]
  rw [S_9_1_explicit_bracket_v1.Kp x hx2 0 1 0 0 0 0 (S_9_1_explicit_bracket_v1.o 0)
      (S_9_1_explicit_bracket_v1.z 0 1 (by decide)) (S_9_1_explicit_bracket_v1.z 0 2 (by decide))
      (S_9_1_explicit_bracket_v1.z 0 3 (by decide)) (S_9_1_explicit_bracket_v1.z 0 4 (by decide)),
    S_9_1_explicit_bracket_v1.Kp x hx2 1 0 1 0 0 0 (S_9_1_explicit_bracket_v1.z 1 0 (by decide))
      (S_9_1_explicit_bracket_v1.o 1) (S_9_1_explicit_bracket_v1.z 1 2 (by decide))
      (S_9_1_explicit_bracket_v1.z 1 3 (by decide)) (S_9_1_explicit_bracket_v1.z 1 4 (by decide)),
    S_9_1_explicit_bracket_v1.Kp x hx2 2 0 0 1 0 0 (S_9_1_explicit_bracket_v1.z 2 0 (by decide))
      (S_9_1_explicit_bracket_v1.z 2 1 (by decide)) (S_9_1_explicit_bracket_v1.o 2)
      (S_9_1_explicit_bracket_v1.z 2 3 (by decide)) (S_9_1_explicit_bracket_v1.z 2 4 (by decide)),
    S_9_1_explicit_bracket_v1.Kp x hx2 3 0 0 0 1 0 (S_9_1_explicit_bracket_v1.z 3 0 (by decide))
      (S_9_1_explicit_bracket_v1.z 3 1 (by decide)) (S_9_1_explicit_bracket_v1.z 3 2 (by decide))
      (S_9_1_explicit_bracket_v1.o 3) (S_9_1_explicit_bracket_v1.z 3 4 (by decide)),
    S_9_1_explicit_bracket_v1.Kp x hx2 4 0 0 0 0 1 (S_9_1_explicit_bracket_v1.z 4 0 (by decide))
      (S_9_1_explicit_bracket_v1.z 4 1 (by decide)) (S_9_1_explicit_bracket_v1.z 4 2 (by decide))
      (S_9_1_explicit_bracket_v1.z 4 3 (by decide)) (S_9_1_explicit_bracket_v1.o 4)]
  field_simp
  ring

end ProjectiveTwistorEinsteinGerms.Cards
