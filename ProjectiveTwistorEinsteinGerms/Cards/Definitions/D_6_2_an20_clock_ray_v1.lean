module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Normalized ray clock and concrete normalized rays (Section 6.2, blocks AN18 / AN20)

`an18Ray`, `an18Clock`, `an20Clock1`, `an20ClockInv1`, `an20Unit`, `an20PhysRay`, `an20Rate`,
`an20ChartUnit`, and `an20Ray`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1243, L1271.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric FixedTangent PlaneWaves CoordinateFields

/-- The normalized ray `s ↦ Ev (Γ (T (s / a)))`. -/
def an18Ray {M P : Type} (Ev : P → M) (Γ : ℂ → P) (T : ℂ → ℂ) (a : ℂ) (s : ℂ) : M :=
  Ev (Γ (T (s / a)))

/-- The clock: the primitive of `h (q.1, ·)` along the segment `[0, q.2]`. -/
def an18Clock {E : Type} (h : E × ℂ → ℂ) (q : E × ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, q.2 * h (q.1, (s : ℂ) * q.2)

/-- The clock of one ray. -/
def an20Clock1 (f : ℂ → ℂ) (t : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, t * f ((s : ℂ) * t)

open Classical in
/-- The concrete inverse of the clock on `ball 0 ρ`. -/
def an20ClockInv1 (f : ℂ → ℂ) (ρ : ℝ) (v : ℂ) : ℂ :=
  if h : ∃ t ∈ ball (0 : ℂ) ρ, an20Clock1 f t = v then h.choose else 0

/-- The clock unit of chart `i` from the Moser multiplier value `μ`. -/
def an20Unit (i : K5Chart) (μ : ℂ) : ℂ := generationHilbertFrameSign i * μ

/-- The physical ray of the point `z` of chart `i`. -/
def an20PhysRay (e : K5Chart ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (Y : StoredRayTuple ℂ) (i : K5Chart) (z : P9Pt) :
    ℂ → Point :=
  γ (hitBase (e i) (storedMoser Y i false z)) (canonDir F (e i) (storedMoser Y i false z))

/-- The clock rate `σ(E(Γ t))²` along a physical ray. -/
def an20Rate (Y : StoredRayTuple ℂ) (Γ : ℂ → Point) (t : ℂ) : ℂ :=
  Y (.density false) (storedEval Y false (Γ t)) ^ 2

/-- The clock unit `sgn_i · μ_i(z)`. -/
def an20ChartUnit (Y : StoredRayTuple ℂ) (i : K5Chart) (z : P9Pt) : ℂ :=
  an20Unit i (Y (.moserMultiplier i false) z)

/-- **The concrete normalized ray (AN20).** -/
def an20Ray (e : K5Chart ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (Y : StoredRayTuple ℂ) (ρ : ℝ) (i : K5Chart) (z : P9Pt) :
    ℂ → MPt :=
  an18Ray (storedEval Y false) (an20PhysRay e F γ Y i z)
    (an20ClockInv1 (an20Rate Y (an20PhysRay e F γ Y i z)) ρ) (an20ChartUnit Y i z)

end ProjectiveTwistorEinsteinGerms.Cards
