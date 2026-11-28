module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Normed.Field.Basic

/-!
Strategy: every transition is `T a b = (π flip)^a ∘ (κ flip)^b` with `a = [i ≠ i']`, `b = [j ≠ j']`,
and every multiplier is `(ζ⁻¹)^a (ϱ⁻¹)^b`. The flips are involutions where defined and commute,
so `T a₂ b₂ ∘ T a₁ b₁ = T (a₁ xor a₂) (b₁ xor b₂)` (16 Boolean cases, each a field identity
proved by `linear_combination` with `x x⁻¹ = 1`). Flips fix `Q`; a point of `Q` lies in the tube
of the chart that inverts `ζ` (resp. `ϱ`) exactly when `|ζ| > 1` (resp. `|ϱ| > 1`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The transition with flip pattern `(a, b)`. -/
def S_5_flat_charts_cocycle_v1.T (a b : Bool) (x : P9Pt) : P9Pt :=
  (bif a then k5FlipPi else id) ((bif b then k5FlipKappa else id) x)

/-- The multiplier with flip pattern `(a, b)`. -/
def S_5_flat_charts_cocycle_v1.M (a b : Bool) (x : P9Pt) : ℂ :=
  (bif a then (x 4)⁻¹ else 1) * (bif b then (x 2)⁻¹ else 1)

theorem S_5_flat_charts_cocycle_v1.fk (x : P9Pt) (h2 : x 2 ≠ 0) : k5FlipKappa (k5FlipKappa x) = x := by
  have hi := mul_inv_cancel₀ h2
  funext i
  fin_cases i
  · rfl
  · rfl
  · show ((x 2)⁻¹)⁻¹ = x 2
    exact inv_inv _
  · show x 3 / x 2 / (x 2)⁻¹ = x 3
    rw [div_inv_eq_mul]
    linear_combination x 3 * hi
  · rfl

theorem S_5_flat_charts_cocycle_v1.fp (x : P9Pt) (h4 : x 4 ≠ 0) : k5FlipPi (k5FlipPi x) = x := by
  have hi := mul_inv_cancel₀ h4
  funext i
  fin_cases i
  · show x 0 / x 4 / (x 4)⁻¹ = x 0
    rw [div_inv_eq_mul]
    linear_combination x 0 * hi
  · show x 1 / x 4 / (x 4)⁻¹ = x 1
    rw [div_inv_eq_mul]
    linear_combination x 1 * hi
  · rfl
  · show -(x 0 / x 4 + x 2 * (x 1 / x 4) + (x 4)⁻¹ * -(x 0 + x 2 * x 1 + x 4 * x 3)) = x 3
    linear_combination x 3 * hi
  · show ((x 4)⁻¹)⁻¹ = x 4
    exact inv_inv _

theorem S_5_flat_charts_cocycle_v1.fc (x : P9Pt) (h2 : x 2 ≠ 0) :
    k5FlipPi (k5FlipKappa x) = k5FlipKappa (k5FlipPi x) := by
  have hi := mul_inv_cancel₀ h2
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · show -(x 1 + (x 2)⁻¹ * x 0 + x 4 * (x 3 / x 2)) = -(x 0 + x 2 * x 1 + x 4 * x 3) / x 2
    linear_combination x 1 * hi
  · rfl

theorem S_5_flat_charts_cocycle_v1.comp (a1 b1 a2 b2 : Bool) (x : P9Pt) (ha1 : a1 = true → x 4 ≠ 0)
    (hb1 : b1 = true → x 2 ≠ 0) (ha2 : a2 = true → S_5_flat_charts_cocycle_v1.T a1 b1 x 4 ≠ 0)
    (hb2 : b2 = true → S_5_flat_charts_cocycle_v1.T a1 b1 x 2 ≠ 0) :
    S_5_flat_charts_cocycle_v1.T a2 b2 (S_5_flat_charts_cocycle_v1.T a1 b1 x) = S_5_flat_charts_cocycle_v1.T (a1 ^^ a2) (b1 ^^ b2) x ∧
      S_5_flat_charts_cocycle_v1.M a2 b2 (S_5_flat_charts_cocycle_v1.T a1 b1 x) * S_5_flat_charts_cocycle_v1.M a1 b1 x = S_5_flat_charts_cocycle_v1.M (a1 ^^ a2) (b1 ^^ b2) x ∧
      ((a1 ^^ a2) = true → x 4 ≠ 0) ∧ ((b1 ^^ b2) = true → x 2 ≠ 0) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2
  · -- a1=0 a2=0 b1=0 b2=0
    refine ⟨?_, ?_, ?_, ?_⟩
    · show x = x
      rfl
    · show (1 * 1) * (1 * 1) = 1 * 1
      ring
    · exact fun h => absurd h (by decide)
    · exact fun h => absurd h (by decide)
  · -- a1=0 a2=0 b1=0 b2=1
    refine ⟨?_, ?_, ?_, ?_⟩
    · show k5FlipKappa x = k5FlipKappa x
      rfl
    · show (1 * (x 2)⁻¹) * (1 * 1) = 1 * (x 2)⁻¹
      ring
    · exact fun h => absurd h (by decide)
    · exact fun _ => hb2 rfl
  · -- a1=0 a2=0 b1=1 b2=0
    refine ⟨?_, ?_, ?_, ?_⟩
    · show k5FlipKappa x = k5FlipKappa x
      rfl
    · show (1 * 1) * (1 * (x 2)⁻¹) = 1 * (x 2)⁻¹
      ring
    · exact fun h => absurd h (by decide)
    · exact fun _ => hb1 rfl
  · -- a1=0 a2=0 b1=1 b2=1
    refine ⟨?_, ?_, ?_, ?_⟩
    · show k5FlipKappa (k5FlipKappa x) = x
      rw [S_5_flat_charts_cocycle_v1.fk x (hb1 rfl)]
    · show (1 * ((x 2)⁻¹)⁻¹) * (1 * (x 2)⁻¹) = 1 * 1
      simp only [inv_inv]
      linear_combination mul_inv_cancel₀ (hb1 rfl)
    · exact fun h => absurd h (by decide)
    · exact fun h => absurd h (by decide)
  · -- a1=0 a2=1 b1=0 b2=0
    refine ⟨?_, ?_, ?_, ?_⟩
    · show k5FlipPi x = k5FlipPi x
      rfl
    · show ((x 4)⁻¹ * 1) * (1 * 1) = (x 4)⁻¹ * 1
      ring
    · exact fun _ => ha2 rfl
    · exact fun h => absurd h (by decide)
  · -- a1=0 a2=1 b1=0 b2=1
    refine ⟨?_, ?_, ?_, ?_⟩
    · show k5FlipPi (k5FlipKappa x) = k5FlipPi (k5FlipKappa x)
      rfl
    · show ((x 4)⁻¹ * (x 2)⁻¹) * (1 * 1) = (x 4)⁻¹ * (x 2)⁻¹
      ring
    · exact fun _ => ha2 rfl
    · exact fun _ => hb2 rfl
  · -- a1=0 a2=1 b1=1 b2=0
    refine ⟨?_, ?_, ?_, ?_⟩
    · show k5FlipPi (k5FlipKappa x) = k5FlipPi (k5FlipKappa x)
      rfl
    · show ((x 4)⁻¹ * 1) * (1 * (x 2)⁻¹) = (x 4)⁻¹ * (x 2)⁻¹
      ring
    · exact fun _ => ha2 rfl
    · exact fun _ => hb1 rfl
  · -- a1=0 a2=1 b1=1 b2=1
    refine ⟨?_, ?_, ?_, ?_⟩
    · show k5FlipPi (k5FlipKappa (k5FlipKappa x)) = k5FlipPi x
      rw [S_5_flat_charts_cocycle_v1.fk x (hb1 rfl)]
    · show ((x 4)⁻¹ * ((x 2)⁻¹)⁻¹) * (1 * (x 2)⁻¹) = (x 4)⁻¹ * 1
      simp only [inv_inv]
      linear_combination (x 4)⁻¹ * (mul_inv_cancel₀ (hb1 rfl))
    · exact fun _ => ha2 rfl
    · exact fun h => absurd h (by decide)
  · -- a1=1 a2=0 b1=0 b2=0
    refine ⟨?_, ?_, ?_, ?_⟩
    · show k5FlipPi x = k5FlipPi x
      rfl
    · show (1 * 1) * ((x 4)⁻¹ * 1) = (x 4)⁻¹ * 1
      ring
    · exact fun _ => ha1 rfl
    · exact fun h => absurd h (by decide)
  · -- a1=1 a2=0 b1=0 b2=1
    refine ⟨?_, ?_, ?_, ?_⟩
    · show k5FlipKappa (k5FlipPi x) = k5FlipPi (k5FlipKappa x)
      rw [S_5_flat_charts_cocycle_v1.fc x (hb2 rfl)]
    · show (1 * (x 2)⁻¹) * ((x 4)⁻¹ * 1) = (x 4)⁻¹ * (x 2)⁻¹
      ring
    · exact fun _ => ha1 rfl
    · exact fun _ => hb2 rfl
  · -- a1=1 a2=0 b1=1 b2=0
    refine ⟨?_, ?_, ?_, ?_⟩
    · show k5FlipPi (k5FlipKappa x) = k5FlipPi (k5FlipKappa x)
      rfl
    · show (1 * 1) * ((x 4)⁻¹ * (x 2)⁻¹) = (x 4)⁻¹ * (x 2)⁻¹
      ring
    · exact fun _ => ha1 rfl
    · exact fun _ => hb1 rfl
  · -- a1=1 a2=0 b1=1 b2=1
    refine ⟨?_, ?_, ?_, ?_⟩
    · show k5FlipKappa (k5FlipPi (k5FlipKappa x)) = k5FlipPi x
      rw [← S_5_flat_charts_cocycle_v1.fc (k5FlipKappa x) (hb2 rfl), S_5_flat_charts_cocycle_v1.fk x (hb1 rfl)]
    · show (1 * ((x 2)⁻¹)⁻¹) * ((x 4)⁻¹ * (x 2)⁻¹) = (x 4)⁻¹ * 1
      simp only [inv_inv]
      linear_combination (x 4)⁻¹ * (mul_inv_cancel₀ (hb1 rfl))
    · exact fun _ => ha1 rfl
    · exact fun h => absurd h (by decide)
  · -- a1=1 a2=1 b1=0 b2=0
    refine ⟨?_, ?_, ?_, ?_⟩
    · show k5FlipPi (k5FlipPi x) = x
      rw [S_5_flat_charts_cocycle_v1.fp x (ha1 rfl)]
    · show (((x 4)⁻¹)⁻¹ * 1) * ((x 4)⁻¹ * 1) = 1 * 1
      simp only [inv_inv]
      linear_combination mul_inv_cancel₀ (ha1 rfl)
    · exact fun h => absurd h (by decide)
    · exact fun h => absurd h (by decide)
  · -- a1=1 a2=1 b1=0 b2=1
    refine ⟨?_, ?_, ?_, ?_⟩
    · show k5FlipPi (k5FlipKappa (k5FlipPi x)) = k5FlipKappa x
      rw [S_5_flat_charts_cocycle_v1.fc (k5FlipPi x) (hb2 rfl), S_5_flat_charts_cocycle_v1.fp x (ha1 rfl)]
    · show (((x 4)⁻¹)⁻¹ * (x 2)⁻¹) * ((x 4)⁻¹ * 1) = 1 * (x 2)⁻¹
      simp only [inv_inv]
      linear_combination (x 2)⁻¹ * (mul_inv_cancel₀ (ha1 rfl))
    · exact fun h => absurd h (by decide)
    · exact fun _ => hb2 rfl
  · -- a1=1 a2=1 b1=1 b2=0
    refine ⟨?_, ?_, ?_, ?_⟩
    · show k5FlipPi (k5FlipPi (k5FlipKappa x)) = k5FlipKappa x
      rw [S_5_flat_charts_cocycle_v1.fp (k5FlipKappa x) (ha1 rfl)]
    · show (((x 4)⁻¹)⁻¹ * 1) * ((x 4)⁻¹ * (x 2)⁻¹) = 1 * (x 2)⁻¹
      simp only [inv_inv]
      linear_combination (x 2)⁻¹ * (mul_inv_cancel₀ (ha1 rfl))
    · exact fun h => absurd h (by decide)
    · exact fun _ => hb1 rfl
  · -- a1=1 a2=1 b1=1 b2=1
    refine ⟨?_, ?_, ?_, ?_⟩
    · show k5FlipPi (k5FlipKappa (k5FlipPi (k5FlipKappa x))) = x
      rw [S_5_flat_charts_cocycle_v1.fc (k5FlipPi (k5FlipKappa x)) (hb2 rfl), S_5_flat_charts_cocycle_v1.fp (k5FlipKappa x) (ha1 rfl), S_5_flat_charts_cocycle_v1.fk x (hb1 rfl)]
    · show (((x 4)⁻¹)⁻¹ * ((x 2)⁻¹)⁻¹) * ((x 4)⁻¹ * (x 2)⁻¹) = 1 * 1
      simp only [inv_inv]
      linear_combination (x 2 * (x 2)⁻¹) * (mul_inv_cancel₀ (ha1 rfl)) + mul_inv_cancel₀ (hb1 rfl)
    · exact fun h => absurd h (by decide)
    · exact fun h => absurd h (by decide)

theorem S_5_flat_charts_cocycle_v1.inv_ov (a b : Bool) (x : P9Pt) (ha : a = true → x 4 ≠ 0)
    (hb : b = true → x 2 ≠ 0) :
    (a = true → S_5_flat_charts_cocycle_v1.T a b x 4 ≠ 0) ∧ (b = true → S_5_flat_charts_cocycle_v1.T a b x 2 ≠ 0) := by
  cases a <;> cases b
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => show (x 2)⁻¹ ≠ 0 from inv_ne_zero (hb rfl)⟩
  · exact ⟨fun _ => show (x 4)⁻¹ ≠ 0 from inv_ne_zero (ha rfl), fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => show (x 4)⁻¹ ≠ 0 from inv_ne_zero (ha rfl),
      fun _ => show (x 2)⁻¹ ≠ 0 from inv_ne_zero (hb rfl)⟩

theorem S_5_flat_charts_cocycle_v1.tr (c c' : K5Chart) (x : P9Pt) :
    k5Transition c c' x = S_5_flat_charts_cocycle_v1.T (c.1 != c'.1) (c.2 != c'.2) x := by
  rcases c with ⟨_ | _, _ | _⟩ <;> rcases c' with ⟨_ | _, _ | _⟩ <;> rfl

theorem S_5_flat_charts_cocycle_v1.m (c c' : K5Chart) (x : P9Pt) :
    k5Multiplier c c' x = S_5_flat_charts_cocycle_v1.M (c.1 != c'.1) (c.2 != c'.2) x := by
  rcases c with ⟨_ | _, _ | _⟩ <;> rcases c' with ⟨_ | _, _ | _⟩ <;> rfl

theorem S_5_flat_charts_cocycle_v1.ov (c c' : K5Chart) (x : P9Pt) : x ∈ k5Overlap c c' ↔
    ((c.1 != c'.1) = true → x 4 ≠ 0) ∧ ((c.2 != c'.2) = true → x 2 ≠ 0) := by
  rcases c with ⟨_ | _, _ | _⟩ <;> rcases c' with ⟨_ | _, _ | _⟩ <;> simp [k5Overlap]

theorem S_5_flat_charts_cocycle_v1.sky (a b : Bool) (x : P9Pt) (hs : x ∈ k5Sky) : S_5_flat_charts_cocycle_v1.T a b x ∈ k5Sky := by
  obtain ⟨h0, h1, h3⟩ := hs
  cases a <;> cases b
  · show x 0 = 0 ∧ x 1 = 0 ∧ x 3 = 0
    exact ⟨h0, h1, h3⟩
  · show x 1 = 0 ∧ x 0 = 0 ∧ x 3 / x 2 = 0
    exact ⟨h1, h0, by rw [h3, zero_div]⟩
  · show x 0 / x 4 = 0 ∧ x 1 / x 4 = 0 ∧ -(x 0 + x 2 * x 1 + x 4 * x 3) = 0
    refine ⟨by rw [h0, zero_div], by rw [h1, zero_div], ?_⟩
    rw [h0, h1, h3]
    ring
  · show x 1 / x 4 = 0 ∧ x 0 / x 4 = 0 ∧ -(x 1 + (x 2)⁻¹ * x 0 + x 4 * (x 3 / x 2)) = 0
    refine ⟨by rw [h1, zero_div], by rw [h0, zero_div], ?_⟩
    rw [h0, h1, h3]
    ring

theorem S_5_flat_charts_cocycle_v1.c2 (a b : Bool) (x : P9Pt) : S_5_flat_charts_cocycle_v1.T a b x 2 = bif b then (x 2)⁻¹ else x 2 := by
  cases a <;> cases b <;> rfl

theorem S_5_flat_charts_cocycle_v1.c4 (a b : Bool) (x : P9Pt) : S_5_flat_charts_cocycle_v1.T a b x 4 = bif a then (x 4)⁻¹ else x 4 := by
  cases a <;> cases b <;> rfl

theorem S_5_flat_charts_cocycle_v1.nb (z : ℂ) (R : ℝ) (hR : 1 < R) :
    ‖(bif decide (1 < ‖z‖) then z⁻¹ else z)‖ < R := by
  by_cases h : 1 < ‖z‖
  · rw [decide_eq_true h]
    show ‖z⁻¹‖ < R
    rw [norm_inv]
    exact lt_trans (inv_lt_one_of_one_lt₀ h) hR
  · rw [decide_eq_false h]
    show ‖z‖ < R
    exact lt_of_le_of_lt (not_lt.mp h) hR

theorem S_5_flat_charts_cocycle_v1.tr' (i j a b : Bool) (x : P9Pt) :
    k5Transition (i, j) (i ^^ a, j ^^ b) x = S_5_flat_charts_cocycle_v1.T a b x := by
  rw [S_5_flat_charts_cocycle_v1.tr]
  cases i <;> cases j <;> cases a <;> cases b <;> rfl

theorem S_5_flat_charts_cocycle_v1.ov' (i j a b : Bool) (x : P9Pt) :
    x ∈ k5Overlap (i, j) (i ^^ a, j ^^ b) ↔ (a = true → x 4 ≠ 0) ∧ (b = true → x 2 ≠ 0) := by
  rw [S_5_flat_charts_cocycle_v1.ov]
  cases i <;> cases j <;> cases a <;> cases b <;> exact Iff.rfl

theorem S_5_flat_charts_cocycle_v1.bx (i i' i'' : Bool) : ((i != i') ^^ (i' != i'')) = (i != i'') := by
  cases i <;> cases i' <;> cases i'' <;> rfl

theorem S_5_flat_charts_cocycle_v1 : T_5_flat_charts_cocycle := by
  unfold T_5_flat_charts_cocycle
  have hxs : ∀ b : Bool, (b ^^ b) = false := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c x
    exact ⟨by simp [k5Overlap], by simp [k5Transition], by simp [k5Multiplier]⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ x hx
    have h := (S_5_flat_charts_cocycle_v1.ov _ _ x).1 hx
    have e1 : ((i', j').1 != (i, j).1) = ((i, j).1 != (i', j').1) := by
      cases i <;> cases i' <;> rfl
    have e2 : ((i', j').2 != (i, j).2) = ((i, j).2 != (i', j').2) := by
      cases j <;> cases j' <;> rfl
    have io := S_5_flat_charts_cocycle_v1.inv_ov _ _ x h.1 h.2
    refine ⟨(S_5_flat_charts_cocycle_v1.ov _ _ _).2 ?_, ?_⟩
    · rw [e1, e2, S_5_flat_charts_cocycle_v1.tr]
      exact io
    · rw [S_5_flat_charts_cocycle_v1.tr, S_5_flat_charts_cocycle_v1.tr, e1, e2]
      have hc := (S_5_flat_charts_cocycle_v1.comp _ _ _ _ x h.1 h.2 io.1 io.2).1
      rw [hxs, hxs] at hc
      exact hc
  · rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨i'', j''⟩ x hx hy
    have h1 := (S_5_flat_charts_cocycle_v1.ov _ _ x).1 hx
    have h2 := (S_5_flat_charts_cocycle_v1.ov _ _ _).1 hy
    rw [S_5_flat_charts_cocycle_v1.tr] at h2
    have hc := S_5_flat_charts_cocycle_v1.comp _ _ _ _ x h1.1 h1.2 h2.1 h2.2
    rw [S_5_flat_charts_cocycle_v1.bx, S_5_flat_charts_cocycle_v1.bx] at hc
    refine ⟨(S_5_flat_charts_cocycle_v1.ov _ _ x).2 hc.2.2, ?_, ?_⟩
    · rw [S_5_flat_charts_cocycle_v1.tr, S_5_flat_charts_cocycle_v1.tr, S_5_flat_charts_cocycle_v1.tr]
      exact hc.1
    · rw [S_5_flat_charts_cocycle_v1.m, S_5_flat_charts_cocycle_v1.m, S_5_flat_charts_cocycle_v1.m, S_5_flat_charts_cocycle_v1.tr]
      exact hc.2.1
  · intro c c' x _ hs
    rw [S_5_flat_charts_cocycle_v1.tr]
    exact S_5_flat_charts_cocycle_v1.sky _ _ x hs
  · intro δ R hδ hR c x hs
    rcases c with ⟨i, j⟩
    refine ⟨(i ^^ decide (1 < ‖x 4‖), j ^^ decide (1 < ‖x 2‖)), ?_, ?_⟩
    · refine (S_5_flat_charts_cocycle_v1.ov' _ _ _ _ x).2 ⟨fun h => ?_, fun h => ?_⟩
      · exact norm_ne_zero_iff.mp (ne_of_gt (lt_trans one_pos (of_decide_eq_true h)))
      · exact norm_ne_zero_iff.mp (ne_of_gt (lt_trans one_pos (of_decide_eq_true h)))
    · rw [S_5_flat_charts_cocycle_v1.tr']
      obtain ⟨s0, s1, s3⟩ := S_5_flat_charts_cocycle_v1.sky (decide (1 < ‖x 4‖)) (decide (1 < ‖x 2‖)) x hs
      show ‖_‖ < δ ∧ ‖_‖ < δ ∧ ‖_‖ < δ ∧ ‖_‖ < R ∧ ‖_‖ < R
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [s0, norm_zero]
        exact hδ
      · rw [s1, norm_zero]
        exact hδ
      · rw [s3, norm_zero]
        exact hδ
      · rw [S_5_flat_charts_cocycle_v1.c2]
        exact S_5_flat_charts_cocycle_v1.nb _ R hR
      · rw [S_5_flat_charts_cocycle_v1.c4]
        exact S_5_flat_charts_cocycle_v1.nb _ R hR

end ProjectiveTwistorEinsteinGerms.Cards
