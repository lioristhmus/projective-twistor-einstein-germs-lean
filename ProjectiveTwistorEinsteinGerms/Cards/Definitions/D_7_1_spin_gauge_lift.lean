module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_fields

/-!
# Spin-frame Möbius incidence lift definitions (Boundary B1 / Proposition 7.1)

For a primed spinor gauge matrix `B : Matrix SpinIndex SpinIndex ℂ` (`det B = 1`) and a local
spacetime map `χ : Point → Point`, defines:
* `spinMobiusMult B a ζ`: the `𝒪(1)` scaling multiplier (`B 1 1 - B 1 0 * ζ` north,
  `B 0 0 - B 0 1 * ζ` south) in `B · π^{A'} = μ · (π')^{A'}`;
* `spinMobius B a ζ`: the induced Möbius action on `ℙ¹` chart `a`;
* `spinIncidenceLift χ B a (x, ζ)`: the induced incidence map `(χ x, spinMobius (B x) a ζ)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Scaling multiplier `μ` in `B.mulVec (alphaPiUp a ζ) = μ • alphaPiUp a (spinMobius B a ζ)`:
`B 1 1 - B 1 0 * ζ` in the north chart (`false`) and `B 0 0 - B 0 1 * ζ` in the south chart (`true`). -/
def spinMobiusMult (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) : ℂ :=
  if a then B 0 0 - B 0 1 * ζ else B 1 1 - B 1 0 * ζ

/-- Möbius action of `B ∈ SL(2, ℂ)` on the projective spinor coordinate in chart `a`:
`(B 0 0 * ζ - B 0 1) / (B 1 1 - B 1 0 * ζ)` north, `(B 1 1 * ζ - B 1 0) / (B 0 0 - B 0 1 * ζ)` south. -/
def spinMobius (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) : ℂ :=
  (if a then B 1 1 * ζ - B 1 0 else B 0 0 * ζ - B 0 1) / spinMobiusMult B a ζ

/-- Induced incidence map `(x, ζ) ↦ (χ x, spinMobius (B x) a ζ)` in chart `a`. -/
def spinIncidenceLift (χ : Point → Point) (B : Point → Matrix SpinIndex SpinIndex ℂ)
    (a : Bool) (p : Point × ℂ) : Point × ℂ :=
  (χ p.1, spinMobius (B p.1) a p.2)

end ProjectiveTwistorEinsteinGerms.Cards
