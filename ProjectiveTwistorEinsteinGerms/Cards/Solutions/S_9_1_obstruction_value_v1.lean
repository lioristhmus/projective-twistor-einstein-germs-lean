module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_1_obstruction_value
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Directional derivative of a coordinate in a coordinate direction it does not see. -/
theorem S_9_1_obstruction_value_v1.d0 {ι : Type} [Fintype ι] [DecidableEq ι] (j i : ι)
    (h : j ≠ i) (x : ι → ℂ) :
    ∃ L : (ι → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y : ι → ℂ => y j) L x ∧ L (Pi.single i 1) = 0 :=
  ⟨_, hasFDerivAt_apply j x, Pi.single_eq_of_ne h 1⟩

/-- Directional derivative of a coordinate in its own direction. -/
theorem S_9_1_obstruction_value_v1.d1 {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι)
    (x : ι → ℂ) :
    ∃ L : (ι → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y : ι → ℂ => y i) L x ∧ L (Pi.single i 1) = 1 :=
  ⟨_, hasFDerivAt_apply i x, Pi.single_eq_same i 1⟩

theorem S_9_1_obstruction_value_v1.dcm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x v : E} {a : ℂ} (c : ℂ)
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => c * f y) L x ∧ L v = c * a := by
  obtain ⟨L, hL, hv⟩ := hf
  exact ⟨c • L, hL.const_mul c, by rw [smul_apply, hv, smul_eq_mul]⟩

theorem S_9_1_obstruction_value_v1.dmul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x v : E} {a b : ℂ}
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a)
    (hg : ∃ L : E →L[ℂ] ℂ, HasFDerivAt g L x ∧ L v = b) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => f y * g y) L x ∧ L v = a * g x + f x * b := by
  obtain ⟨L₁, h₁, v₁⟩ := hf
  obtain ⟨L₂, h₂, v₂⟩ := hg
  refine ⟨f x • L₂ + g x • L₁, h₁.fun_mul h₂, ?_⟩
  rw [add_apply, smul_apply, smul_apply, v₁, v₂, smul_eq_mul, smul_eq_mul]
  ring

theorem S_9_1_obstruction_value_v1.dadd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x v : E} {a b : ℂ}
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a)
    (hg : ∃ L : E →L[ℂ] ℂ, HasFDerivAt g L x ∧ L v = b) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => f y + g y) L x ∧ L v = a + b := by
  obtain ⟨L₁, h₁, v₁⟩ := hf
  obtain ⟨L₂, h₂, v₂⟩ := hg
  exact ⟨L₁ + L₂, h₁.fun_add h₂, by rw [add_apply, v₁, v₂]⟩

theorem S_9_1_obstruction_value_v1.dpow {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x v : E} {a : ℂ} (n : ℕ)
    (hf : ∃ L : E →L[ℂ] ℂ, HasFDerivAt f L x ∧ L v = a) :
    ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun y => f y ^ (n + 1)) L x ∧
      L v = ((n : ℂ) + 1) * f x ^ n * a := by
  obtain ⟨L, hL, hv⟩ := hf
  refine ⟨_, hL.pow (n + 1), ?_⟩
  rw [smul_apply, hv, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add_one]

/-- `∂_s M = M_s` everywhere, for `M = 48 a^2 c (a+c)^2`. -/
theorem S_9_1_obstruction_value_v1.ds (z : P9Pt) :
    p9D 3 (fun y : P9Pt =>
        48 * y 0 ^ 2 * (y 2 * y 1 + y 4 * y 3) * (y 0 + y 2 * y 1 + y 4 * y 3) ^ 2) z =
      48 * z 4 * (z 0 ^ 2 * (z 0 + z 2 * z 1 + z 4 * z 3) ^ 2
        + 2 * z 0 ^ 2 * (z 2 * z 1 + z 4 * z 3) * (z 0 + z 2 * z 1 + z 4 * z 3)) := by
  have l0 := S_9_1_obstruction_value_v1.d0 (0 : Fin 5) 3 (by decide) z
  have l1 := S_9_1_obstruction_value_v1.d0 (1 : Fin 5) 3 (by decide) z
  have l2 := S_9_1_obstruction_value_v1.d0 (2 : Fin 5) 3 (by decide) z
  have l3 := S_9_1_obstruction_value_v1.d1 (3 : Fin 5) z
  have l4 := S_9_1_obstruction_value_v1.d0 (4 : Fin 5) 3 (by decide) z
  have hc := S_9_1_obstruction_value_v1.dadd (S_9_1_obstruction_value_v1.dmul l2 l1)
    (S_9_1_obstruction_value_v1.dmul l4 l3)
  have hu := S_9_1_obstruction_value_v1.dadd (S_9_1_obstruction_value_v1.dadd l0
    (S_9_1_obstruction_value_v1.dmul l2 l1)) (S_9_1_obstruction_value_v1.dmul l4 l3)
  obtain ⟨L, hL, hv⟩ := S_9_1_obstruction_value_v1.dmul
    (S_9_1_obstruction_value_v1.dmul
      (S_9_1_obstruction_value_v1.dcm 48 (S_9_1_obstruction_value_v1.dpow 1 l0)) hc)
    (S_9_1_obstruction_value_v1.dpow 1 hu)
  refine (congrArg (fun T : P9Pt →L[ℂ] ℂ => T (Pi.single 3 1)) hL.fderiv).trans (hv.trans ?_)
  ring

/-- The derivative of `M_s` in a coordinate direction `i`, given the five coordinate values. -/
theorem S_9_1_obstruction_value_v1.dms (x : P9Pt) (i : Fin 5)
    (l0 : ∃ L : P9Pt →L[ℂ] ℂ, HasFDerivAt (fun y : P9Pt => y 0) L x ∧
      L (Pi.single i 1) = (Pi.single i (1 : ℂ) : P9Pt) 0)
    (l1 : ∃ L : P9Pt →L[ℂ] ℂ, HasFDerivAt (fun y : P9Pt => y 1) L x ∧
      L (Pi.single i 1) = (Pi.single i (1 : ℂ) : P9Pt) 1)
    (l2 : ∃ L : P9Pt →L[ℂ] ℂ, HasFDerivAt (fun y : P9Pt => y 2) L x ∧
      L (Pi.single i 1) = (Pi.single i (1 : ℂ) : P9Pt) 2)
    (l3 : ∃ L : P9Pt →L[ℂ] ℂ, HasFDerivAt (fun y : P9Pt => y 3) L x ∧
      L (Pi.single i 1) = (Pi.single i (1 : ℂ) : P9Pt) 3)
    (l4 : ∃ L : P9Pt →L[ℂ] ℂ, HasFDerivAt (fun y : P9Pt => y 4) L x ∧
      L (Pi.single i 1) = (Pi.single i (1 : ℂ) : P9Pt) 4) :
    p9D i (fun y : P9Pt => 48 * y 4 * (y 0 ^ 2 * (y 0 + y 2 * y 1 + y 4 * y 3) ^ 2
        + 2 * y 0 ^ 2 * (y 2 * y 1 + y 4 * y 3) * (y 0 + y 2 * y 1 + y 4 * y 3))) x =
      48 * (Pi.single i (1 : ℂ) : P9Pt) 4 * (x 0 ^ 2 * (x 0 + x 2 * x 1 + x 4 * x 3) ^ 2
        + 2 * x 0 ^ 2 * (x 2 * x 1 + x 4 * x 3) * (x 0 + x 2 * x 1 + x 4 * x 3))
      + 48 * x 4 * (2 * x 0 * (Pi.single i (1 : ℂ) : P9Pt) 0 * (x 0 + x 2 * x 1 + x 4 * x 3) ^ 2
        + x 0 ^ 2 * (2 * (x 0 + x 2 * x 1 + x 4 * x 3) *
          ((Pi.single i (1 : ℂ) : P9Pt) 0 + ((Pi.single i (1 : ℂ) : P9Pt) 2 * x 1
            + x 2 * (Pi.single i (1 : ℂ) : P9Pt) 1 + ((Pi.single i (1 : ℂ) : P9Pt) 4 * x 3
            + x 4 * (Pi.single i (1 : ℂ) : P9Pt) 3))))
        + 4 * x 0 * (Pi.single i (1 : ℂ) : P9Pt) 0 * (x 2 * x 1 + x 4 * x 3)
          * (x 0 + x 2 * x 1 + x 4 * x 3)
        + 2 * x 0 ^ 2 * ((Pi.single i (1 : ℂ) : P9Pt) 2 * x 1
            + x 2 * (Pi.single i (1 : ℂ) : P9Pt) 1 + ((Pi.single i (1 : ℂ) : P9Pt) 4 * x 3
            + x 4 * (Pi.single i (1 : ℂ) : P9Pt) 3)) * (x 0 + x 2 * x 1 + x 4 * x 3)
        + 2 * x 0 ^ 2 * (x 2 * x 1 + x 4 * x 3) *
          ((Pi.single i (1 : ℂ) : P9Pt) 0 + ((Pi.single i (1 : ℂ) : P9Pt) 2 * x 1
            + x 2 * (Pi.single i (1 : ℂ) : P9Pt) 1 + ((Pi.single i (1 : ℂ) : P9Pt) 4 * x 3
            + x 4 * (Pi.single i (1 : ℂ) : P9Pt) 3)))) := by
  have hc := S_9_1_obstruction_value_v1.dadd (S_9_1_obstruction_value_v1.dmul l2 l1)
    (S_9_1_obstruction_value_v1.dmul l4 l3)
  have hu := S_9_1_obstruction_value_v1.dadd (S_9_1_obstruction_value_v1.dadd l0
    (S_9_1_obstruction_value_v1.dmul l2 l1)) (S_9_1_obstruction_value_v1.dmul l4 l3)
  obtain ⟨L, hL, hv⟩ := S_9_1_obstruction_value_v1.dmul
    (S_9_1_obstruction_value_v1.dcm 48 l4)
    (S_9_1_obstruction_value_v1.dadd
      (S_9_1_obstruction_value_v1.dmul (S_9_1_obstruction_value_v1.dpow 1 l0)
        (S_9_1_obstruction_value_v1.dpow 1 hu))
      (S_9_1_obstruction_value_v1.dmul
        (S_9_1_obstruction_value_v1.dmul
          (S_9_1_obstruction_value_v1.dcm 2 (S_9_1_obstruction_value_v1.dpow 1 l0)) hc) hu))
  refine (congrArg (fun T : P9Pt →L[ℂ] ℂ => T (Pi.single i 1)) hL.fderiv).trans (hv.trans ?_)
  ring

theorem S_9_1_obstruction_value_v1.coord (x : P9Pt) (i j : Fin 5) :
    ∃ L : P9Pt →L[ℂ] ℂ, HasFDerivAt (fun y : P9Pt => y j) L x ∧
      L (Pi.single i 1) = (Pi.single i (1 : ℂ) : P9Pt) j :=
  ⟨_, hasFDerivAt_apply j x, rfl⟩

theorem S_9_1_obstruction_value_v1 : T_9_1_obstruction_value := by
  unfold T_9_1_obstruction_value
  intro x
  have hfun : p9D 3 (fun y : P9Pt =>
        48 * y 0 ^ 2 * (y 2 * y 1 + y 4 * y 3) * (y 0 + y 2 * y 1 + y 4 * y 3) ^ 2) =
      fun z => 48 * z 4 * (z 0 ^ 2 * (z 0 + z 2 * z 1 + z 4 * z 3) ^ 2
        + 2 * z 0 ^ 2 * (z 2 * z 1 + z 4 * z 3) * (z 0 + z 2 * z 1 + z 4 * z 3)) :=
    funext S_9_1_obstruction_value_v1.ds
  show p9D 1 (p9D 3 (fun y : P9Pt =>
        48 * y 0 ^ 2 * (y 2 * y 1 + y 4 * y 3) * (y 0 + y 2 * y 1 + y 4 * y 3) ^ 2)) x
      - x 2 * p9D 0 (p9D 3 (fun y : P9Pt =>
        48 * y 0 ^ 2 * (y 2 * y 1 + y 4 * y 3) * (y 0 + y 2 * y 1 + y 4 * y 3) ^ 2)) x = _
  rw [hfun, S_9_1_obstruction_value_v1.dms x 1 (S_9_1_obstruction_value_v1.coord x 1 0)
      (S_9_1_obstruction_value_v1.coord x 1 1) (S_9_1_obstruction_value_v1.coord x 1 2)
      (S_9_1_obstruction_value_v1.coord x 1 3) (S_9_1_obstruction_value_v1.coord x 1 4),
    S_9_1_obstruction_value_v1.dms x 0 (S_9_1_obstruction_value_v1.coord x 0 0)
      (S_9_1_obstruction_value_v1.coord x 0 1) (S_9_1_obstruction_value_v1.coord x 0 2)
      (S_9_1_obstruction_value_v1.coord x 0 3) (S_9_1_obstruction_value_v1.coord x 0 4)]
  rw [Pi.single_eq_same, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (0 : Fin 5) ≠ 1 by decide),
    Pi.single_eq_of_ne (show (2 : Fin 5) ≠ 1 by decide),
    Pi.single_eq_of_ne (show (3 : Fin 5) ≠ 1 by decide),
    Pi.single_eq_of_ne (show (4 : Fin 5) ≠ 1 by decide),
    Pi.single_eq_of_ne (show (1 : Fin 5) ≠ 0 by decide),
    Pi.single_eq_of_ne (show (2 : Fin 5) ≠ 0 by decide),
    Pi.single_eq_of_ne (show (3 : Fin 5) ≠ 0 by decide),
    Pi.single_eq_of_ne (show (4 : Fin 5) ≠ 0 by decide)]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
