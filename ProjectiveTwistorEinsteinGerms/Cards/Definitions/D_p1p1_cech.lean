module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Čech cochains of `𝒪(a,b)` on the four-chart product cover of `ℙ¹ × ℙ¹`

Conventions agree with `D_holo_p1p1_standard` (`IsP1P1Section`): the charts are indexed by
`Bool × Bool` (`false` = north, `true` = south in each factor); every chart has its own
coordinates `p = (p.1, p.2) ∈ ℂ × ℂ` (`p.1` for the first factor, `ϱ`; `p.2` for the second,
`ζ`). In one factor, passing from chart `s` to chart `s' ≠ s` is `z ↦ z⁻¹`, and a section of
`𝒪(k)` satisfies `f_s(z) = z^k f_{s'}(z⁻¹)` (this rule is symmetric in `s, s'`).

The cover of radius `R > 1` uses the polydisc `|p.1| < R, |p.2| < R` in every chart. Written in
the coordinates of the first chart `σ`, an intersection of charts is the product, over the two
factors, of the disc `|z| < R` when all the charts involved agree in that factor, and of the
annulus `R⁻¹ < |z| < R` otherwise.

A `k`-cochain assigns to every ordered `(k+1)`-tuple of charts a function written in the
coordinates of the first chart of the tuple. The Čech differential has the orientation of the
manuscript (line 2752): `(δf)_{στ} = f_τ - f_σ`, with `f_τ` read in `σ`-coordinates through the
`𝒪(a,b)` transition (`p1p1Read`).

Holomorphic families over an open parameter set `P` of a complex normed space are cochains
depending on `t ∈ P`, jointly complex differentiable in `(t, p)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Index of the four product charts (`false` = north, `true` = south in each factor). -/
abbrev P1P1Chart := Bool × Bool

/-- One factor: the chart-`s'` coordinate of the point with chart-`s` coordinate `z`. -/
def p1FactorCoord (s s' : Bool) (z : ℂ) : ℂ := if s = s' then z else z⁻¹

/-- One factor: the `𝒪(k)` multiplier from chart `s'` to chart `s` at chart-`s` coordinate `z`. -/
def p1FactorMult (k : ℤ) (s s' : Bool) (z : ℂ) : ℂ := if s = s' then 1 else z ^ k

/-- The `τ`-chart coordinates of the point with `σ`-chart coordinates `p`. -/
def p1p1Coord (σ τ : P1P1Chart) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p1FactorCoord σ.1 τ.1 p.1, p1FactorCoord σ.2 τ.2 p.2)

/-- The `𝒪(a,b)` multiplier from chart `τ` to chart `σ`, at `σ`-chart coordinates `p`. -/
def p1p1Mult (a b : ℤ) (σ τ : P1P1Chart) (p : ℂ × ℂ) : ℂ :=
  p1FactorMult a σ.1 τ.1 p.1 * p1FactorMult b σ.2 τ.2 p.2

/-- A local section `g` of `𝒪(a,b)` written in `τ`-coordinates, read in `σ`-coordinates. -/
def p1p1Read (a b : ℤ) (σ τ : P1P1Chart) (g : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  p1p1Mult a b σ τ p * g (p1p1Coord σ τ p)

/-- Product domain: in each factor the disc `|z| < R`, cut down to the annulus `R⁻¹ < |z| < R`
when the corresponding proposition holds. -/
def p1p1Domain (R : ℝ) (cut₁ cut₂ : Prop) : Set (ℂ × ℂ) :=
  {p | (‖p.1‖ < R ∧ (cut₁ → R⁻¹ < ‖p.1‖)) ∧ (‖p.2‖ < R ∧ (cut₂ → R⁻¹ < ‖p.2‖))}

/-- One chart of the cover of radius `R` (the bidisc), in its own coordinates. -/
def p1p1ChartDomain (R : ℝ) : Set (ℂ × ℂ) := p1p1Domain R False False

/-- `U_σ ∩ U_τ` in `σ`-coordinates. -/
def p1p1Overlap (R : ℝ) (σ τ : P1P1Chart) : Set (ℂ × ℂ) :=
  p1p1Domain R (σ.1 ≠ τ.1) (σ.2 ≠ τ.2)

/-- `U_σ ∩ U_τ ∩ U_υ` in `σ`-coordinates. -/
def p1p1Overlap3 (R : ℝ) (σ τ υ : P1P1Chart) : Set (ℂ × ℂ) :=
  p1p1Domain R (σ.1 ≠ τ.1 ∨ σ.1 ≠ υ.1) (σ.2 ≠ τ.2 ∨ σ.2 ≠ υ.2)

/-- `U_σ ∩ U_τ ∩ U_υ ∩ U_ω` in `σ`-coordinates. -/
def p1p1Overlap4 (R : ℝ) (σ τ υ ω : P1P1Chart) : Set (ℂ × ℂ) :=
  p1p1Domain R (σ.1 ≠ τ.1 ∨ σ.1 ≠ υ.1 ∨ σ.1 ≠ ω.1) (σ.2 ≠ τ.2 ∨ σ.2 ≠ υ.2 ∨ σ.2 ≠ ω.2)

/-- Čech differential of a `0`-cochain: `(δf)_{στ} = f_τ - f_σ` (in `σ`-coordinates). -/
def p1p1CechDelta0 (a b : ℤ) (f : P1P1Chart → ℂ × ℂ → ℂ) (σ τ : P1P1Chart) (p : ℂ × ℂ) :
    ℂ :=
  p1p1Read a b σ τ (f τ) p - f σ p

/-- Čech differential of a `1`-cochain: `(δc)_{στυ} = c_{τυ} - c_{συ} + c_{στ}`. -/
def p1p1CechDelta1 (a b : ℤ) (c : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ)
    (σ τ υ : P1P1Chart) (p : ℂ × ℂ) : ℂ :=
  p1p1Read a b σ τ (c τ υ) p - c σ υ p + c σ τ p

/-- Čech differential of a `2`-cochain: `(δe)_{στυω} = e_{τυω} - e_{συω} + e_{στω} - e_{στυ}`. -/
def p1p1CechDelta2 (a b : ℤ) (e : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ)
    (σ τ υ ω : P1P1Chart) (p : ℂ × ℂ) : ℂ :=
  p1p1Read a b σ τ (e τ υ ω) p - e σ υ ω p + e σ τ ω p - e σ τ υ p

/-- A holomorphic `0`-cochain on the cover of radius `R`. -/
def IsP1P1Cochain0 (R : ℝ) (f : P1P1Chart → ℂ × ℂ → ℂ) : Prop :=
  ∀ σ, DifferentiableOn ℂ (f σ) (p1p1ChartDomain R)

/-- A holomorphic `1`-cochain on the cover of radius `R`. -/
def IsP1P1Cochain1 (R : ℝ) (c : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) : Prop :=
  ∀ σ τ, DifferentiableOn ℂ (c σ τ) (p1p1Overlap R σ τ)

/-- A holomorphic `2`-cochain on the cover of radius `R`. -/
def IsP1P1Cochain2 (R : ℝ) (e : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) : Prop :=
  ∀ σ τ υ, DifferentiableOn ℂ (e σ τ υ) (p1p1Overlap3 R σ τ υ)

/-- `δf = 0` on every double overlap: `f` is a section of `𝒪(a,b)` over the cover. -/
def IsP1P1Cocycle0 (a b : ℤ) (R : ℝ) (f : P1P1Chart → ℂ × ℂ → ℂ) : Prop :=
  ∀ σ τ, ∀ p ∈ p1p1Overlap R σ τ, p1p1CechDelta0 a b f σ τ p = 0

/-- `δc = 0` on every triple overlap. -/
def IsP1P1Cocycle1 (a b : ℤ) (R : ℝ) (c : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) : Prop :=
  ∀ σ τ υ, ∀ p ∈ p1p1Overlap3 R σ τ υ, p1p1CechDelta1 a b c σ τ υ p = 0

/-- `δe = 0` on every quadruple overlap. -/
def IsP1P1Cocycle2 (a b : ℤ) (R : ℝ)
    (e : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) : Prop :=
  ∀ σ τ υ ω, ∀ p ∈ p1p1Overlap4 R σ τ υ ω, p1p1CechDelta2 a b e σ τ υ ω p = 0

/-- `c = δf` on every double overlap for a holomorphic `0`-cochain `f` on the cover. -/
def IsP1P1Coboundary1 (a b : ℤ) (R : ℝ) (c : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) : Prop :=
  ∃ f : P1P1Chart → ℂ × ℂ → ℂ, IsP1P1Cochain0 R f ∧
    ∀ σ τ, ∀ p ∈ p1p1Overlap R σ τ, c σ τ p = p1p1CechDelta0 a b f σ τ p

/-- `e = δc` on every triple overlap for a holomorphic `1`-cochain `c` on the cover. -/
def IsP1P1Coboundary2 (a b : ℤ) (R : ℝ)
    (e : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) : Prop :=
  ∃ c : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ, IsP1P1Cochain1 R c ∧
    ∀ σ τ υ, ∀ p ∈ p1p1Overlap3 R σ τ υ, e σ τ υ p = p1p1CechDelta1 a b c σ τ υ p

/-- A holomorphic family of `0`-cochains over the open parameter set `P`. -/
def IsP1P1Family0 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : Set E) (R : ℝ)
    (f : P1P1Chart → E → ℂ × ℂ → ℂ) : Prop :=
  ∀ σ, DifferentiableOn ℂ (fun q : E × (ℂ × ℂ) => f σ q.1 q.2) (P ×ˢ p1p1ChartDomain R)

/-- A holomorphic family of `1`-cochains over the open parameter set `P`. -/
def IsP1P1Family1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : Set E) (R : ℝ)
    (c : P1P1Chart → P1P1Chart → E → ℂ × ℂ → ℂ) : Prop :=
  ∀ σ τ, DifferentiableOn ℂ (fun q : E × (ℂ × ℂ) => c σ τ q.1 q.2) (P ×ˢ p1p1Overlap R σ τ)

/-- A holomorphic family of `2`-cochains over the open parameter set `P`. -/
def IsP1P1Family2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : Set E) (R : ℝ)
    (e : P1P1Chart → P1P1Chart → P1P1Chart → E → ℂ × ℂ → ℂ) : Prop :=
  ∀ σ τ υ, DifferentiableOn ℂ (fun q : E × (ℂ × ℂ) => e σ τ υ q.1 q.2)
    (P ×ˢ p1p1Overlap3 R σ τ υ)

/-- The polynomial section of `𝒪(a,b)` with coefficients `C m n` (`0 ≤ m ≤ a`, `0 ≤ n ≤ b`)
in chart `σ`: `∑ C m n · p.1^(m or a-m) · p.2^(n or b-n)`, the exponent being reversed in a
south factor. The sum is empty, so the section is zero, when `a < 0` or `b < 0`. -/
def p1p1PolyChart (a b : ℤ) (C : ℕ → ℕ → ℂ) (σ : P1P1Chart) (p : ℂ × ℂ) : ℂ :=
  ∑ m ∈ Finset.range (a + 1).toNat, ∑ n ∈ Finset.range (b + 1).toNat,
    C m n * p.1 ^ (if σ.1 then a.toNat - m else m) * p.2 ^ (if σ.2 then b.toNat - n else n)

end ProjectiveTwistorEinsteinGerms.Cards
