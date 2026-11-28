module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_bracket_chart_naturality
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Evaluate a Fréchet derivative on a tangent vector by expanding in the chart basis. -/
theorem S_5_contact_bracket_chart_naturality_v1.basis
    (f : P9Pt → ℂ) (x v : P9Pt) :
    fderiv ℂ f x v =
      v 0 * p9D 0 f x + (v 1 * p9D 1 f x + (v 2 * p9D 2 f x +
        (v 3 * p9D 3 f x + v 4 * p9D 4 f x))) := by
  have hsum : fderiv ℂ f x v = ∑ i : Fin 5, v i * p9D i f x := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul, p9D]
  rw [hsum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- Partial derivative of a local Hamiltonian pulled back with a coordinate factor. -/
theorem S_5_contact_bracket_chart_naturality_v1.weightedPartial
    (l i : Fin 5) (Φ : P9Pt → P9Pt) (h : P9Pt → ℂ) (x : P9Pt)
    (hΦ : DifferentiableAt ℂ Φ x) (hh : DifferentiableAt ℂ h (Φ x)) :
    p9D i (fun y => y l * h (Φ y)) x =
      (Pi.single i (1 : ℂ) : P9Pt) l * h (Φ x) +
        x l * fderiv ℂ h (Φ x) (fderiv ℂ Φ x (Pi.single i 1)) := by
  have hchain : HasFDerivAt (fun y => h (Φ y))
      ((fderiv ℂ h (Φ x)).comp (fderiv ℂ Φ x)) x :=
    hh.hasFDerivAt.comp x hΦ.hasFDerivAt
  have hmul := (hasFDerivAt_apply (𝕜 := ℂ) l x).fun_mul hchain
  rw [p9D, hmul.fderiv]
  change x l * fderiv ℂ h (Φ x) (fderiv ℂ Φ x (Pi.single i 1)) +
    h (Φ x) * (Pi.single i (1 : ℂ) : P9Pt) l = _
  ring

/-- Differential of the change of the `κ` normalization. -/
theorem S_5_contact_bracket_chart_naturality_v1.kappaDeriv
    (x : P9Pt) (hx : x 2 ≠ 0) :
    DifferentiableAt ℂ k5FlipKappa x ∧
      ∀ v : P9Pt, fderiv ℂ k5FlipKappa x v =
        ![v 1, v 0, v 2 * -(x 2 ^ 2)⁻¹,
          x 3 * (v 2 * -(x 2 ^ 2)⁻¹) + (x 2)⁻¹ * v 3, v 4] := by
  let coord (i : Fin 5) : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hc (i : Fin 5) : HasFDerivAt (fun y : P9Pt => y i) (coord i) x :=
    hasFDerivAt_apply i x
  let dInv : P9Pt →L[ℂ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ (-(x 2 ^ 2)⁻¹)).comp (coord 2)
  have hInv : HasFDerivAt (fun y : P9Pt => (y 2)⁻¹) dInv x :=
    (hasFDerivAt_inv hx).comp x (hc 2)
  have h : HasFDerivAt k5FlipKappa
      (ContinuousLinearMap.pi ![coord 1, coord 0, dInv,
        x 3 • dInv + (x 2)⁻¹ • coord 3, coord 4]) x := by
    refine hasFDerivAt_pi.2 (fun i => ?_)
    fin_cases i
    · exact hc 1
    · exact hc 0
    · exact hInv
    · change HasFDerivAt (fun y : P9Pt => y 3 / y 2) (x 3 • dInv + (x 2)⁻¹ • coord 3) x
      rw [show (fun y : P9Pt => y 3 / y 2) = fun y => y 3 * (y 2)⁻¹ from
        funext fun y => div_eq_mul_inv _ _]
      exact (hc 3).fun_mul hInv
    · exact hc 4
  refine ⟨h.differentiableAt, fun v => ?_⟩
  rw [h.fderiv]
  funext i
  fin_cases i <;> rfl

/-- Differential of the change of the `π` normalization. -/
theorem S_5_contact_bracket_chart_naturality_v1.piDeriv
    (x : P9Pt) (hx : x 4 ≠ 0) :
    DifferentiableAt ℂ k5FlipPi x ∧
      ∀ v : P9Pt, fderiv ℂ k5FlipPi x v =
        ![x 0 * (v 4 * -(x 4 ^ 2)⁻¹) + (x 4)⁻¹ * v 0,
          x 1 * (v 4 * -(x 4 ^ 2)⁻¹) + (x 4)⁻¹ * v 1, v 2,
          -(v 0 + (x 2 * v 1 + x 1 * v 2) + (x 4 * v 3 + x 3 * v 4)),
          v 4 * -(x 4 ^ 2)⁻¹] := by
  let coord (i : Fin 5) : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hc (i : Fin 5) : HasFDerivAt (fun y : P9Pt => y i) (coord i) x :=
    hasFDerivAt_apply i x
  let dInv : P9Pt →L[ℂ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ (-(x 4 ^ 2)⁻¹)).comp (coord 4)
  have hInv : HasFDerivAt (fun y : P9Pt => (y 4)⁻¹) dInv x :=
    (hasFDerivAt_inv hx).comp x (hc 4)
  have h : HasFDerivAt k5FlipPi (ContinuousLinearMap.pi
      ![x 0 • dInv + (x 4)⁻¹ • coord 0, x 1 • dInv + (x 4)⁻¹ • coord 1, coord 2,
        -(coord 0 + (x 2 • coord 1 + x 1 • coord 2) + (x 4 • coord 3 + x 3 • coord 4)),
        dInv]) x := by
    refine hasFDerivAt_pi.2 (fun i => ?_)
    fin_cases i
    · change HasFDerivAt (fun y : P9Pt => y 0 / y 4) (x 0 • dInv + (x 4)⁻¹ • coord 0) x
      rw [show (fun y : P9Pt => y 0 / y 4) = fun y => y 0 * (y 4)⁻¹ from
        funext fun y => div_eq_mul_inv _ _]
      exact (hc 0).fun_mul hInv
    · change HasFDerivAt (fun y : P9Pt => y 1 / y 4) (x 1 • dInv + (x 4)⁻¹ • coord 1) x
      rw [show (fun y : P9Pt => y 1 / y 4) = fun y => y 1 * (y 4)⁻¹ from
        funext fun y => div_eq_mul_inv _ _]
      exact (hc 1).fun_mul hInv
    · exact hc 2
    · exact (((hc 0).fun_add ((hc 2).fun_mul (hc 1))).fun_add
        ((hc 4).fun_mul (hc 3))).fun_neg
    · exact hInv
  refine ⟨h.differentiableAt, fun v => ?_⟩
  rw [h.fderiv]
  funext i
  fin_cases i <;> rfl

/-- The bracket evaluated on the values and first derivatives of two Hamiltonians. -/
def S_5_contact_bracket_chart_naturality_v1.jetBracket
    (r s h k : ℂ) (dh dk : P9Pt) : ℂ :=
  (h - r * dh 2 - s * dh 3) * dk 0 + dh 2 * dk 1 + dh 3 * dk 4
    + (r * dh 0 - dh 1) * dk 2 + (s * dh 0 - dh 4) * dk 3 - dh 0 * k

theorem S_5_contact_bracket_chart_naturality_v1.bracket_eq_jet
    (h k : P9Pt → ℂ) (x : P9Pt) :
    p9Bracket h k x = S_5_contact_bracket_chart_naturality_v1.jetBracket
      (x 2) (x 3) (h x) (k x) (fun i => p9D i h x) (fun i => p9D i k x) :=
  rfl

/-- First derivative of the weighted pullback under the `κ` change, as a function of the
target value and first derivative. -/
def S_5_contact_bracket_chart_naturality_v1.kappaJet
    (x : P9Pt) (h : ℂ) (dh : P9Pt) : P9Pt :=
  ![x 2 * dh 1, x 2 * dh 0, h - (dh 2 + x 3 * dh 3) / x 2, dh 3, x 2 * dh 4]

/-- First derivative of the weighted pullback under the `π` change, as a function of the
target value and first derivative. -/
def S_5_contact_bracket_chart_naturality_v1.piJet
    (x : P9Pt) (h : ℂ) (dh : P9Pt) : P9Pt :=
  ![dh 0 - x 4 * dh 3, dh 1 - x 4 * x 2 * dh 3, x 4 * (dh 2 - x 1 * dh 3),
    -(x 4 ^ 2) * dh 3, h - (x 0 * dh 0 + x 1 * dh 1 + dh 4) / x 4 - x 4 * x 3 * dh 3]

theorem S_5_contact_bracket_chart_naturality_v1.kappaBracket
    (x : P9Pt) (h k : ℂ) (dh dk : P9Pt) (hx : x 2 ≠ 0) :
    S_5_contact_bracket_chart_naturality_v1.jetBracket
      (x 2) (x 3) (x 2 * h) (x 2 * k)
      (S_5_contact_bracket_chart_naturality_v1.kappaJet x h dh)
      (S_5_contact_bracket_chart_naturality_v1.kappaJet x k dk) =
    x 2 * S_5_contact_bracket_chart_naturality_v1.jetBracket
      (x 2)⁻¹ (x 3 / x 2) h k dh dk := by
  simp [S_5_contact_bracket_chart_naturality_v1.jetBracket,
    S_5_contact_bracket_chart_naturality_v1.kappaJet]
  field_simp [hx]
  ring

theorem S_5_contact_bracket_chart_naturality_v1.piBracket
    (x : P9Pt) (h k : ℂ) (dh dk : P9Pt) (hx : x 4 ≠ 0) :
    S_5_contact_bracket_chart_naturality_v1.jetBracket
      (x 2) (x 3) (x 4 * h) (x 4 * k)
      (S_5_contact_bracket_chart_naturality_v1.piJet x h dh)
      (S_5_contact_bracket_chart_naturality_v1.piJet x k dk) =
    x 4 * S_5_contact_bracket_chart_naturality_v1.jetBracket
      (x 2) (-(x 0 + x 2 * x 1 + x 4 * x 3)) h k dh dk := by
  simp [S_5_contact_bracket_chart_naturality_v1.jetBracket,
    S_5_contact_bracket_chart_naturality_v1.piJet]
  field_simp [hx]
  ring

theorem S_5_contact_bracket_chart_naturality_v1.kappaPartial
    (x : P9Pt) (h : P9Pt → ℂ) (hx : x 2 ≠ 0)
    (hh : DifferentiableAt ℂ h (k5FlipKappa x)) :
    (fun i => p9D i (fun y => y 2 * h (k5FlipKappa y)) x) =
      S_5_contact_bracket_chart_naturality_v1.kappaJet x (h (k5FlipKappa x))
        (fun i => p9D i h (k5FlipKappa x)) := by
  obtain ⟨hd, hJ⟩ := S_5_contact_bracket_chart_naturality_v1.kappaDeriv x hx
  funext i
  rw [S_5_contact_bracket_chart_naturality_v1.weightedPartial 2 i k5FlipKappa h x hd hh,
    hJ, S_5_contact_bracket_chart_naturality_v1.basis]
  fin_cases i
  all_goals simp +decide [S_5_contact_bracket_chart_naturality_v1.kappaJet]
  any_goals field_simp [hx]
  all_goals ring

theorem S_5_contact_bracket_chart_naturality_v1.piPartial
    (x : P9Pt) (h : P9Pt → ℂ) (hx : x 4 ≠ 0)
    (hh : DifferentiableAt ℂ h (k5FlipPi x)) :
    (fun i => p9D i (fun y => y 4 * h (k5FlipPi y)) x) =
      S_5_contact_bracket_chart_naturality_v1.piJet x (h (k5FlipPi x))
        (fun i => p9D i h (k5FlipPi x)) := by
  obtain ⟨hd, hJ⟩ := S_5_contact_bracket_chart_naturality_v1.piDeriv x hx
  funext i
  rw [S_5_contact_bracket_chart_naturality_v1.weightedPartial 4 i k5FlipPi h x hd hh,
    hJ, S_5_contact_bracket_chart_naturality_v1.basis]
  fin_cases i
  all_goals simp +decide [S_5_contact_bracket_chart_naturality_v1.piJet]
  -- The derivative along ϱ has no denominator after simplification.
  case «2» =>
    ring_nf
    exact Or.inl True.intro
  any_goals field_simp [hx]
  all_goals ring

theorem S_5_contact_bracket_chart_naturality_v1.kappaPullback
    (x : P9Pt) (hx : x 2 ≠ 0) :
    DifferentiableAt ℂ k5FlipKappa x ∧
      ∀ h k : P9Pt → ℂ, DifferentiableAt ℂ h (k5FlipKappa x) →
        DifferentiableAt ℂ k (k5FlipKappa x) →
        p9Bracket (fun y => y 2 * h (k5FlipKappa y)) (fun y => y 2 * k (k5FlipKappa y)) x =
          x 2 * p9Bracket h k (k5FlipKappa x) := by
  refine ⟨(S_5_contact_bracket_chart_naturality_v1.kappaDeriv x hx).1, fun h k hh hk => ?_⟩
  rw [S_5_contact_bracket_chart_naturality_v1.bracket_eq_jet,
    S_5_contact_bracket_chart_naturality_v1.bracket_eq_jet h k,
    S_5_contact_bracket_chart_naturality_v1.kappaPartial x h hx hh,
    S_5_contact_bracket_chart_naturality_v1.kappaPartial x k hx hk]
  exact S_5_contact_bracket_chart_naturality_v1.kappaBracket x _ _ _ _ hx

theorem S_5_contact_bracket_chart_naturality_v1.piPullback
    (x : P9Pt) (hx : x 4 ≠ 0) :
    DifferentiableAt ℂ k5FlipPi x ∧
      ∀ h k : P9Pt → ℂ, DifferentiableAt ℂ h (k5FlipPi x) →
        DifferentiableAt ℂ k (k5FlipPi x) →
        p9Bracket (fun y => y 4 * h (k5FlipPi y)) (fun y => y 4 * k (k5FlipPi y)) x =
          x 4 * p9Bracket h k (k5FlipPi x) := by
  refine ⟨(S_5_contact_bracket_chart_naturality_v1.piDeriv x hx).1, fun h k hh hk => ?_⟩
  rw [S_5_contact_bracket_chart_naturality_v1.bracket_eq_jet,
    S_5_contact_bracket_chart_naturality_v1.bracket_eq_jet h k,
    S_5_contact_bracket_chart_naturality_v1.piPartial x h hx hh,
    S_5_contact_bracket_chart_naturality_v1.piPartial x k hx hk]
  exact S_5_contact_bracket_chart_naturality_v1.piBracket x _ _ _ _ hx

/-- The four transitions are identity, one of the two flips, or their ordered composite.
The differential of the intermediate weighted section is formed at the intermediate point. -/
theorem S_5_contact_bracket_chart_naturality_v1.glue
    (kappa : ∀ x : P9Pt, x 2 ≠ 0 → DifferentiableAt ℂ k5FlipKappa x ∧
      ∀ h k : P9Pt → ℂ, DifferentiableAt ℂ h (k5FlipKappa x) →
        DifferentiableAt ℂ k (k5FlipKappa x) →
        p9Bracket (fun y => y 2 * h (k5FlipKappa y)) (fun y => y 2 * k (k5FlipKappa y)) x =
          x 2 * p9Bracket h k (k5FlipKappa x))
    (pi : ∀ x : P9Pt, x 4 ≠ 0 → DifferentiableAt ℂ k5FlipPi x ∧
      ∀ h k : P9Pt → ℂ, DifferentiableAt ℂ h (k5FlipPi x) →
        DifferentiableAt ℂ k (k5FlipPi x) →
        p9Bracket (fun y => y 4 * h (k5FlipPi y)) (fun y => y 4 * k (k5FlipPi y)) x =
          x 4 * p9Bracket h k (k5FlipPi x)) :
    T_5_contact_bracket_chart_naturality := by
  unfold T_5_contact_bracket_chart_naturality
  intro c c' h k x hx hh hk
  have ov : (c.1 ≠ c'.1 → x 4 ≠ 0) ∧ (c.2 ≠ c'.2 → x 2 ≠ 0) := hx
  refine ⟨?_, ?_⟩
  · unfold k5Multiplier
    apply mul_ne_zero
    · split_ifs with hi
      · exact one_ne_zero
      · exact inv_ne_zero (ov.1 hi)
    · split_ifs with hj
      · exact one_ne_zero
      · exact inv_ne_zero (ov.2 hj)
  · by_cases hi : c.1 = c'.1 <;> by_cases hj : c.2 = c'.2
    · simp [k5Transition, k5Multiplier, hi, hj]
    · simp only [k5Transition, ite_eq_left hi, ite_eq_right hj] at hh hk ⊢
      simpa [k5Multiplier, hi, hj] using (kappa x (ov.2 hj)).2 h k hh hk
    · simp only [k5Transition, ite_eq_right hi, ite_eq_left hj] at hh hk ⊢
      simpa [k5Multiplier, hi, hj] using (pi x (ov.1 hi)).2 h k hh hk
    · simp only [k5Transition, ite_eq_right hi, ite_eq_right hj] at hh hk ⊢
      have middle : (k5FlipKappa x) 4 ≠ 0 := ov.1 hi
      have hKappa := (kappa x (ov.2 hj)).2
      obtain ⟨dPi, hPi⟩ := pi (k5FlipKappa x) middle
      let h' : P9Pt → ℂ := fun y => y 4 * h (k5FlipPi y)
      let k' : P9Pt → ℂ := fun y => y 4 * k (k5FlipPi y)
      have dCoord := (hasFDerivAt_apply (𝕜 := ℂ) (4 : Fin 5)
        (k5FlipKappa x)).differentiableAt
      have dh' : DifferentiableAt ℂ h' (k5FlipKappa x) :=
        dCoord.fun_mul (hh.comp (k5FlipKappa x) dPi)
      have dk' : DifferentiableAt ℂ k' (k5FlipKappa x) :=
        dCoord.fun_mul (hk.comp (k5FlipKappa x) dPi)
      have hw (y : P9Pt) : (k5Multiplier c c' y)⁻¹ = y 2 * (k5FlipKappa y) 4 := by
        change (k5Multiplier c c' y)⁻¹ = y 2 * y 4
        simp only [k5Multiplier, ite_eq_right hi, ite_eq_right hj, mul_inv_rev, inv_inv]
      simp only [hw, mul_assoc]
      change p9Bracket (fun y => y 2 * h' (k5FlipKappa y))
        (fun y => y 2 * k' (k5FlipKappa y)) x = _
      rw [hKappa h' k' dh' dk']
      exact congrArg (fun q : ℂ => x 2 * q) (hPi h k hh hk)

theorem S_5_contact_bracket_chart_naturality_v1 : T_5_contact_bracket_chart_naturality :=
  S_5_contact_bracket_chart_naturality_v1.glue
    S_5_contact_bracket_chart_naturality_v1.kappaPullback
    S_5_contact_bracket_chart_naturality_v1.piPullback

end ProjectiveTwistorEinsteinGerms.Cards
