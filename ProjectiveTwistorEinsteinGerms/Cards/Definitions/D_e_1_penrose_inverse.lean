module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_curved_penrose
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_fiber_contour
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Appendix E Theorem E.1 (Stage 3): Short-leaf quotient interface, parallel line frame,
# line-valued radial primitive `u_a`, fixed linear representative inverse `K_Z`, and §E.4 coboundary

This file defines the purely descriptive §E.2 short-leaf quotient data interface
`IsE2ShortLeafData` (aligned with `D_7_short_leaf_quotient.IsShortLeafQuotient` fiber radius `4/3`
and overlap annulus `(3/4, 4/3)`) together with all explicit operators of manuscript §§E.3–E.4
(L3676–3709):
* `e1ParallelLog`, `e1ParallelFactor1`, `e1ParallelFactor6`: explicit scalar parallel frame
  `t_a^{(1)} = exp(Φ_a)`, `t_a = (t_a^{(1)})^6` solving `∂_{λ^A} t_a + 6 α_a(A) t_a = 0`,
  `t_a(0, z) = 1`;
* `e1QuotientLineTrans`: induced quotient transition `lam_Z(z) = (z 2)⁻¹ * t_S^{(1)}(![z 0, z 1], φ_NS z)`;
* `e1QuotientPullback` and `e1CurvedContour2Chart` (`P_Z`): pullback `q_+^* b` and curved Penrose
  contour field;
* `e1RadialPrimitive` (`u_a`): explicit line-valued radial primitive (manuscript eq. L3683);
* `e1PenroseInverse` (`K_Z`): explicit fixed `ℂ`-linear representative inverse (manuscript L3693);
* `e1LaurentNorth`, `e1LaurentSouth`, `e1CoboundaryCochain`: explicit fixed-circle (`6/5` and `5/6`)
  Laurent splitting projections and §E.4 quotient 0-cochain;
* `e1QuotientBox`: fixed smaller quotient domain `{z | ‖z 0‖ < δ ∧ ‖z 1‖ < δ ∧ ‖z 2‖ < ρ_dir}`;
* `e1TwoChartBundleTrans` and `e1TwoChartCocycle`: the `Bool`-atlas `L`-transition and
  `L^{-6}`-cocycle induced by `lam_Z` and a single overlap function `b : (Fin 3 → ℂ) → ℂ`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric
open scoped BigOperators

/-- Purely descriptive §E.2 short-leaf quotient interface over a curved background `(g, E)`:
flat commuting normalized alpha fields on `B_{R₀} × D_4`, separated two-chart 3D complex quotient
atlas `(U, O, φ)`, analytic leaf graphs `Γ` and hit maps `H`, overlap compatibility, complete
output fibers over `ball 0 ε` with fiber radius `4/3` (overlap annulus `(3/4, 4/3)`) and
star-shaped radial overlap segments, and standard central fiber `x = 0`. -/
def IsE2ShortLeafData (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (R₀ r ε : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ) : Prop :=
  HasFlatCommutingAlpha g E R₀ ∧
  0 < ε ∧ ε < r ∧ 2 * r < R₀ ∧
  IsHoloAtlas 3 U O φ ∧
  (∀ a : Bool,
    AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) ∧
    AnalyticOnNhd ℂ (H a) (ball (0 : Point) r ×ˢ ball (0 : ℂ) 2) ∧
    (∀ z ∈ U a, Γ a 0 z = e1AlphaSection a z ∧
      (e1AlphaSection a z).1 ∈ ball (0 : Point) r ∧ (e1AlphaSection a z).2 ∈ ball (0 : ℂ) 2 ∧
      H a (e1AlphaSection a z) = z) ∧
    (∀ z ∈ U a, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      (Γ a lam z).1 ∈ ball (0 : Point) R₀ ∧
      (Γ a lam z).2 ∈ ball (0 : ℂ) 2 ∧
      e1AlphaFree a (Γ a lam z).1 = lam ∧
      HasFDerivAt (fun mu : Fin 2 → ℂ => Γ a mu z)
        ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (e1AlphaFieldNorm g E a 0 (Γ a lam z)) +
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (e1AlphaFieldNorm g E a 1 (Γ a lam z)))
        lam) ∧
    (∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) 2, ∀ A : SpinIndex,
      fderiv ℂ (H a) p (e1AlphaFieldNorm g E a A p) = 0) ∧
    (∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) 2,
      H a p ∈ U a →
      e1AlphaFree a p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) ∧
      Γ a (e1AlphaFree a p.1) (H a p) = p)) ∧
  (∀ a : Bool, ∀ z ∈ O a (!a),
    (e1AlphaSection a z).2 ≠ 0 ∧ (e1AlphaSection a z).2⁻¹ ∈ ball (0 : ℂ) 2 ∧
    H (!a) ((e1AlphaSection a z).1, (e1AlphaSection a z).2⁻¹) = φ a (!a) z) ∧
  (∀ x ∈ ball (0 : Point) ε, ∀ ζ : ℂ, (4 / 3 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 4 / 3 →
    H false (x, ζ) ∈ O false true ∧
    H true (x, ζ⁻¹) = φ false true (H false (x, ζ)) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      let p := Γ false ((s : ℂ) • e1AlphaFree false x) (H false (x, ζ))
      p.1 ∈ ball (0 : Point) r ∧ p.2 ∈ ball (0 : ℂ) 2 ∧
      p.2 ≠ 0 ∧ p.2⁻¹ ∈ ball (0 : ℂ) 2 ∧
      H false p = H false (x, ζ) ∧
      H true (p.1, p.2⁻¹) = φ false true (H false (x, ζ))) ∧
  (∀ a : Bool, ∀ x ∈ ball (0 : Point) ε, ∀ ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ),
    H a (x, ζ) ∈ U a ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (Γ a ((s : ℂ) • e1AlphaFree a x) (H a (x, ζ))).1 ∈ ball (0 : Point) r ∧
      (Γ a ((s : ℂ) • e1AlphaFree a x) (H a (x, ζ))).2 ∈ ball (0 : ℂ) 2) ∧
  (∀ a : Bool, ∀ ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ),
    H a (0, ζ) = ![0, 0, ζ] ∧ ![0, 0, ζ] ∈ U a) ∧
  (∀ ζ : ℂ, (4 / 3 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 4 / 3 →
    ![0, 0, ζ] ∈ O false true ∧ φ false true ![0, 0, ζ] = ![0, 0, ζ⁻¹])

/-- Radial log-primitive `Φ_a(λ, z) = -∫_0^1 (λ^0 α_a(0) + λ^1 α_a(1))(Γ_a(sλ, z)) ds`
for the weight-1 parallel line frame along the alpha leaf. -/
def e1ParallelLog (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (a : Bool) (lam : Fin 2 → ℂ) (z : Fin 3 → ℂ) : ℂ :=
  -∫ s in (0 : ℝ)..1,
    (lam 0 * e1AlphaRelConn g E a 0 (Γ a ((s : ℂ) • lam) z) +
      lam 1 * e1AlphaRelConn g E a 1 (Γ a ((s : ℂ) • lam) z))

/-- Weight-1 parallel line frame factor `t_a^{(1)}(λ, z) = exp(Φ_a(λ, z))`. -/
def e1ParallelFactor1 (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (a : Bool) (lam : Fin 2 → ℂ) (z : Fin 3 → ℂ) : ℂ :=
  Complex.exp (e1ParallelLog g E Γ a lam z)

/-- Weight `-6` parallel line frame factor `t_a(λ, z) = (t_a^{(1)}(λ, z))^6` satisfying
`∂_{λ^A} t_a + 6 α_a(A) t_a = 0` and `t_a(0, z) = 1` (manuscript §E.3 L3678). -/
def e1ParallelFactor6 (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (a : Bool) (lam : Fin 2 → ℂ) (z : Fin 3 → ℂ) : ℂ :=
  (e1ParallelFactor1 g E Γ a lam z) ^ 6

/-- Induced quotient `L`-transition `lam_Z(z) = (z 2)⁻¹ * t_S^{(1)}(![z 0, z 1], φ_NS z)`
on `O false true` (so `lam_Z(z)^6 = (z 2)^{-6} * t_S(![z 0, z 1], φ_NS z)`). -/
def e1QuotientLineTrans (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (z : Fin 3 → ℂ) : ℂ :=
  (z 2)⁻¹ * e1ParallelFactor1 g E Γ true ![z 0, z 1] (φ false true z)

/-- Pullback `q_+^* b` of a quotient `L^{-6}`-cocycle `b : (Fin 3 → ℂ) → ℂ` to `Point × ℂ`
in the north `p_+` frame: `(q_+^* b)(x, ζ) = t_N(v, H_N(x, ζ)) * b(H_N(x, ζ))`. -/
def e1QuotientPullback (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (b : (Fin 3 → ℂ) → ℂ) (p : Point × ℂ) : ℂ :=
  e1ParallelFactor6 g E Γ false (e1AlphaFree false p.1) (H false p) * b (H false p)

/-- Curved Penrose contour `P_Z(b)` of a quotient `L^{-6}`-cocycle `b` on `O false true`
(manuscript Appendix E Theorem E.1). -/
def e1CurvedContour2Chart (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (b : (Fin 3 → ℂ) → ℂ) (x : Point) (B : Fin 4 → SpinIndex) : ℂ :=
  e1Spin4Contour (e1QuotientPullback g E H Γ b) x B

/-- Explicit §E.3 line-valued radial primitive `u_a(λ, z)` (manuscript eq. L3683):
`u_a(λ, z) = t_a(λ, z) * ∫_0^1 t_a(sλ, z)⁻¹ * (λ^0 k_a(0) + λ^1 k_a(1))(Γ_a(sλ, z)) ds`. -/
def e1RadialPrimitive (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ψ : Point → (Fin 4 → SpinIndex) → ℂ)
    (a : Bool) (lam : Fin 2 → ℂ) (z : Fin 3 → ℂ) : ℂ :=
  e1ParallelFactor6 g E Γ a lam z *
    ∫ s in (0 : ℝ)..1,
      (e1ParallelFactor6 g E Γ a ((s : ℂ) • lam) z)⁻¹ *
        (lam 0 * e1SplitNorm g E ψ a 0 (Γ a ((s : ℂ) • lam) z) +
          lam 1 * e1SplitNorm g E ψ a 1 (Γ a ((s : ℂ) • lam) z))

/-- Fixed `ℂ`-linear representative inverse `K_Z(ψ)` on `O false true` (manuscript §E.3 L3693):
`(K_Z ψ)(z) = h_ψ(s_N(z)) - (z 2)^{-6} * u_S[ψ](![z 0, z 1], φ_NS z)`. -/
def e1PenroseInverse (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (z : Fin 3 → ℂ) : ℂ :=
  e1FiveTermLift ψ (e1AlphaSection false z) -
    (z 2) ^ (-6 : ℤ) * e1RadialPrimitive g E Γ ψ true ![z 0, z 1] (φ false true z)

/-- Explicit §E.4 north Laurent projection on the fixed circle `|z| = 6 / 5` (manuscript L3703):
`-(2πi)⁻¹ ∮_{|z| = 6/5} (z - ζ)⁻¹ F(x, z) dz`. -/
def e1LaurentNorth (F : Point × ℂ → ℂ) (p : Point × ℂ) : ℂ :=
  -(2 * Real.pi * Complex.I : ℂ)⁻¹ *
    circleIntegral (fun z : ℂ => (z - p.2)⁻¹ * F (p.1, z)) 0 (6 / 5 : ℝ)

/-- Explicit §E.4 south Laurent projection on the fixed circle `|z| = 5 / 6` (manuscript L3703):
`(2πi)⁻¹ ∮_{|z| = 5/6} z^5 (1 - ξ z)⁻¹ F(x, z) dz`. -/
def e1LaurentSouth (F : Point × ℂ → ℂ) (p : Point × ℂ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    circleIntegral (fun z : ℂ => z ^ (5 : ℕ) * (1 - p.2 * z)⁻¹ * F (p.1, z)) 0 (5 / 6 : ℝ)

/-- Explicit §E.4 quotient 0-cochain `v_a(z) = V_a(s_a(z))` descending from the fixed-circle
Laurent projections of `q_+^* b` (manuscript L3706). -/
def e1CoboundaryCochain (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (b : (Fin 3 → ℂ) → ℂ) (a : Bool) (z : Fin 3 → ℂ) : ℂ :=
  if a then e1LaurentSouth (e1QuotientPullback g E H Γ b) (e1AlphaSection true z)
  else e1LaurentNorth (e1QuotientPullback g E H Γ b) (e1AlphaSection false z)

/-- Coordinate product box `{z : Fin 3 → ℂ | ‖z 0‖ < δ ∧ ‖z 1‖ < δ ∧ ‖z 2‖ < ρ_dir}` in a
quotient chart `U a`. -/
def e1QuotientBox (δ ρ_dir : ℝ) : Set (Fin 3 → ℂ) :=
  {z : Fin 3 → ℂ | ‖z 0‖ < δ ∧ ‖z 1‖ < δ ∧ ‖z 2‖ < ρ_dir}

/-- Two-chart `Bool`-atlas `L`-transition cocycle induced by `lam_Z` on `O false true`. -/
def e1TwoChartBundleTrans (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (i j : Bool) (z : Fin 3 → ℂ) : ℂ :=
  if i = j then 1
  else if i = false then e1QuotientLineTrans g E φ Γ z
  else (e1QuotientLineTrans g E φ Γ (φ true false z))⁻¹

/-- Two-chart `Bool`-atlas `L^{-6}`-cocycle induced by an overlap function `b : (Fin 3 → ℂ) → ℂ`
on `O false true`. -/
def e1TwoChartCocycle (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (b : (Fin 3 → ℂ) → ℂ) (i j : Bool) (z : Fin 3 → ℂ) : ℂ :=
  if i = j then 0
  else if i = false then b z
  else -(e1QuotientLineTrans g E φ Γ (φ true false z) ^ 6)⁻¹ * b (φ true false z)

/-- Standard complete two-chart sky line map `ℓ_Z` into the `Bool`-atlas quotient `(U, O, φ)`. -/
def e1QuotientSkyLine (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (x : Point) (a : Bool) (ζ : ℂ) : Bool × (Fin 3 → ℂ) :=
  if ‖ζ‖ ≤ 1 then (a, H a (x, ζ)) else (!a, H (!a) (x, ζ⁻¹))

end ProjectiveTwistorEinsteinGerms.Cards
