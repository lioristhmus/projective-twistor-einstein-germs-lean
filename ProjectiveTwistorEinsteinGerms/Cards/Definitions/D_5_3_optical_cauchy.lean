module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

variable {R : Type} [CommRing R]

/-- The alternating form on all Cauchy states, in a chosen density frame. -/
def opticalJetWedge (a b : Fin 2 → R) : R := a 0 * b 1 - a 1 * b 0

/-- First-jet change for v=f(u), y_v(f(u))=w(u)y_u(u).
Here p=f'(u), w=w(u), dw=w'(u); p and w are units. -/
def opticalJetChange (p w : Rˣ) (dw : R) : Matrix (Fin 2) (Fin 2) R :=
  !![(w : R), 0; (↑p⁻¹ : R) * dw, (↑p⁻¹ : R) * (w : R)]

/-- Cauchy transition in the marked density frame, transporting in source chart j
to the specified hit time and then converting the slope at that same endpoint. -/
def opticalHitMatrix {Z : Type} (c : Z → Rˣ) (τ : Z → ℂ)
    (F : ℂ → Z → Matrix (Fin 2) (Fin 2) R) (z : Z) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; 0, (c z : R)] * F (τ z) z

section Analytic

variable {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A]

/-- Value and actual derivative in the ray parameter, including solutions whose
value at the slice is zero. -/
def opticalCauchyJet (y : ℂ → A) (u : ℂ) : Fin 2 → A := ![y u, deriv y u]

/-- The columns indexed by j are the two normalized solutions and their slopes.
The coefficient algebra can be ℂ or a normed finite complex parameter algebra.
The first time coordinate of the source slice is zero. -/
def IsOpticalFundamentalOn (D : Set ℂ) (κ : ℂ → A)
    (F : ℂ → Matrix (Fin 2) (Fin 2) A) : Prop :=
  IsOpen D ∧ 0 ∈ D ∧ F 0 = 1 ∧ ∀ t ∈ D, ∀ j : Fin 2,
    HasDerivAt (fun s => F s 0 j) (F t 1 j) t ∧
    HasDerivAt (fun s => F s 1 j) (-(κ t * F t 0 j)) t

end Analytic

end ProjectiveTwistorEinsteinGerms.Cards
