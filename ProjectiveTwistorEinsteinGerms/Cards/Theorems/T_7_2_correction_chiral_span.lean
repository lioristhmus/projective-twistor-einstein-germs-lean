module

public import ProjectiveTwistorEinsteinGerms.Paper.Lemma32
public import ProjectiveTwistorEinsteinGerms.Curvature.ChiralCurvatureAction
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedCommutator

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent OrderZeroCurvature SpinConnectionAlgebra

/-- Chirality-free shape of the commutator correction (Lemma 7.2, "every commutator term contains
a lower Weyl derivative"): for a raw family whose words of length at most `n` are algebraic
curvature tensors, the evaluated correction tensor of an adjacent swap at total lower length `n`
lies in the complex span of (i) lower tensors `F w` with `w` nonempty of length at most `n`,
(ii) traceless `sl(S) ⊕ sl(S')` slot actions on such `F w`, and (iii) traceless slot actions on the
order-zero Weyl part `F [] - scalarPart Λ`. -/
def T_7_2_correction_chiral_span : Prop :=
  ∀ (F : OrderedCurvature.RawFamily) (Λ : ℂ) (n : ℕ),
    (∀ w : List Index, w.length ≤ n → IsAlgebraic (F w)) →
    ∀ (pre suf : List Index) (a b : Index), pre.length + suf.length = n →
      ((fun c d e f => OrderedCurvature.evaluate F
          (OrderedCurvature.correction pre suf a b ![c, d, e, f])) : Tensor) ∈
        Submodule.span ℂ
          ({T : Tensor | ∃ w : List Index, w ≠ [] ∧ w.length ≤ n ∧ T = F w} ∪
            {T : Tensor | ∃ (A B : SpinMatrix) (w : List Index), TraceFree A ∧ TraceFree B ∧
              w ≠ [] ∧ w.length ≤ n ∧ T = ChiralCurvatureAction.curvatureAction A B (F w)} ∪
            {T : Tensor | ∃ A B : SpinMatrix, TraceFree A ∧ TraceFree B ∧
              T = ChiralCurvatureAction.curvatureAction A B (F [] - scalarPart Λ)})

end ProjectiveTwistorEinsteinGerms.Cards
