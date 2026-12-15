module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

/-!
# Chiral Weyl spinors of a metric field in a frame (Lemma 7.2, manuscript 1406–1422)

`framedCurvature g E x` is the all-covariant curvature `R(E_a, E_b, E_c, E_d)` of `g` at `x`,
with the frame `E x` (columns are the frame vectors). In a `g(x)`-orthonormal frame
(`(E x)ᵀ g(x) E x = η`) continuous from the marked frame, the two Weyl spinors at `x` are read
exactly as the free records are read at the mark (`sourceProjection`): remove the Einstein scalar
part `(Λ/3)(η_ad η_bc - η_bd η_ac)` (`weylPart`) and contract with `-¼ ε ε` (`readMinus` reads
the primed spinor `ψ_{A'B'C'D'}`, `readPlus` the unprimed one).

`markJetWeyl Λ g r w` is the ordered covariant jet `∇_{w₁} ⋯ ∇_{w_r} R` at the mark, with the
scalar part removed at order `0` (`scalarJet`), as in the free records.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators

/-- The framed curvature `R(E_a, E_b, E_c, E_d)` of `g` at `x`. -/
def framedCurvature (g : MetricField) (E : Point → Matrix Index Index ℂ) (x : Point) :
    OrderZeroCurvature.Tensor := fun a b c d =>
  ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
    ActualFullRiemannJets.riemannJet g 0 x (Sum.elim Fin.elim0 ![a', b', c', d']) *
      E x a' a * E x b' b * E x c' c * E x d' d

/-- The negative (primed) Weyl spinor `ψ_{A'B'C'D'}` of `g` at `x`, read in the frame `E x`.
It is the Weyl spinor only for an Einstein metric `Ric = Λ g` with this constant `Λ` (the scalar
part subtracted is the one of `Λ`). -/
def negativeWeylSpinor (Λ : ℂ) (g : MetricField) (E : Point → Matrix Index Index ℂ) (x : Point)
    (A B C D : SpinIndex) : ℂ :=
  OrderZeroCurvature.readMinus (OrderZeroCurvature.weylPart Λ (framedCurvature g E x)) A B C D

/-- The positive (unprimed) Weyl spinor `ψ_{ABCD}` of `g` at `x`, read in the frame `E x`.
It is the Weyl spinor only for an Einstein metric `Ric = Λ g` with this constant `Λ`. -/
def positiveWeylSpinor (Λ : ℂ) (g : MetricField) (E : Point → Matrix Index Index ℂ) (x : Point)
    (A B C D : SpinIndex) : ℂ :=
  OrderZeroCurvature.readPlus (OrderZeroCurvature.weylPart Λ (framedCurvature g E x)) A B C D

/-- The ordered covariant jet `∇^r R` at the mark with derivative slots `w`, scalar part removed
at order `0`. -/
def markJetWeyl (Λ : ℂ) (g : MetricField) (r : ℕ) (w : Fin r → Index) :
    OrderZeroCurvature.Tensor := fun a b c d =>
  ActualFullRiemannJets.riemannJet g r 0 (Sum.elim w ![a, b, c, d]) -
    FiniteCurvature.scalarJet r Λ w a b c d

end ProjectiveTwistorEinsteinGerms.Cards
