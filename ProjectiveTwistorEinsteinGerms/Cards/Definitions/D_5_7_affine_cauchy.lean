module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

abbrev P57Matrix (R : Type) := Matrix (Fin 2) (Fin 2) R

/-- A section's value (a unit on the overlap) and ray derivative in a Cauchy frame. -/
abbrev P57State (R : Type) [CommRing R] := Rˣ × R

variable {R : Type} [CommRing R]

def p57Column (s : P57State R) : Fin 2 → R := ![(s.1 : R), s.2]

def p57Frame (s : P57State R) : P57Matrix R := !![(s.1 : R), 0; s.2, (↑s.1⁻¹ : R)]

/-- Adapt the optical transition, with its target frame evaluated at the image of the source point. -/
def p57Adapt {Zi Zj : Type} (φ : Zj → Zi) (si : Zi → P57State R) (sj : Zj → P57State R)
    (B : Zj → P57Matrix R) (z : Zj) : P57Matrix R :=
  (p57Frame (si (φ z)))⁻¹ * B z * p57Frame (sj z)

def p57Triangle (b : R) (c : Rˣ) : P57Matrix R := !![1, b; 0, (c : R)]

def p57Translation (b : R) (c : Rˣ) : R := -(↑c⁻¹ : R) * b

def p57AffineMap {Zi Zj : Type} (φ : Zj → Zi) (c : Zj → Rˣ) (a : Zj → R)
    (p : Zj × R) : Zi × R := (φ p.1, (↑(c p.1)⁻¹ : R) * p.2 + a p.1)

end ProjectiveTwistorEinsteinGerms.Cards
