module

public import ProjectiveTwistorEinsteinGerms.Spinor.NativeABCInsertionBound
public import ProjectiveTwistorEinsteinGerms.Spinor.OriginalInsertionInline

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NativeInlineInsertionSource

open FixedTangent Spinor BiTensorDiagonal
open FixedValenceOpeningAtoms DiagramBlockEmbedding OuterPairRepresentationCore
open ABCAtomicMass NativeABCInsertionBound InlineCoefficientTransport
open scoped BigOperators

/- Actual full native insertion in the same original inline input order.
Original-Q ABC span membership is separate. Acceptance evidence is recorded
in the bounded unit receipt. -/

/-- Construct the actual full insertion coefficient on the ORIGINAL inline
word, for all four physical chirality pairs. No source equation, nine-cell
witness or mass bound is assumed. The original input-valence budget implies
the bare-edge bounds; native construction and exact mass-preserving input
transport supply the SAME coefficient and both original mass bounds.
Repeated record labels retain independent occurrence positions. -/
theorem exists_original_inline {ι : Type*} {a b : ℕ}
    (v : Fin (a + 1)) (outer : Fin (a + 1) → ι) (inner : Fin b → ι)
    (p q : ι → ℕ) (r t : ℕ) (outerNegative innerNegative : Bool)
    (hp : p (outer v) = innerLeft t innerNegative + 1)
    (hq : q (outer v) = innerRight t innerNegative + 1)
    (B : Blocks (fun i => p (outer i)) (fun i => q (outer i))
      (outerLeft r outerNegative) (outerRight r outerNegative))
    (D : Blocks (fun i => p (inner i)) (fun i => q (inner i))
      (innerLeft t innerNegative) (innerRight t innerNegative))
    (hvalence : (∑ i : Fin (a + 1), p (outer i)) +
        (∑ i : Fin (a + 1), q (outer i)) ≤
      outerLeft r outerNegative + outerRight r outerNegative + 4)
    (ht : 0 < t) (htr : t ≤ r - 2) :
    ∃ T : Blocks (fun j => p (wordAt v outer inner j))
        (fun j => q (wordAt v outer inner j))
        (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1),
      (∀ V z,
        jointDiagonal (outerLeft r outerNegative + 2) (outerRight r outerNegative + 2)
          (assemble T V z) =
        OriginalInsertionInline.inlineSource v outer inner p q
          (outerLeft r outerNegative) (outerRight r outerNegative)
          (innerLeft t innerNegative) (innerRight t innerNegative) hp hq B D V z) ∧
      mass T ≤ (12 / ((t + 1 : ℕ) : ℝ)) * mass B * mass D ∧
      mass (ABCSpencerMass.scale T) ≤ (15 / ((t + 1 : ℕ) : ℝ)) * mass B * mass D := by
  have hA : edgeBudget (fun i => p (outer i)) (fun i => q (outer i))
      (outerLeft r outerNegative) (outerRight r outerNegative + 2) ≤ 1 := by
    exact ABCAtomicMass.A_edges_le_one (p := fun i => p (outer i))
      (q := fun i => q (outer i)) (n := outerLeft r outerNegative)
      (m := outerRight r outerNegative) hvalence
  have hB : edgeBudget (fun i => p (outer i)) (fun i => q (outer i))
      (outerLeft r outerNegative + 2) (outerRight r outerNegative) ≤ 1 := by
    exact ABCAtomicMass.B_edges_le_one (p := fun i => p (outer i))
      (q := fun i => q (outer i)) (n := outerLeft r outerNegative)
      (m := outerRight r outerNegative) hvalence
  have hC : edgeBudget (fun i => p (outer i)) (fun i => q (outer i))
      (outerLeft r outerNegative) (outerRight r outerNegative) ≤ 2 := by
    exact ABCAtomicMass.C_edges_le_two (p := fun i => p (outer i))
      (q := fun i => q (outer i)) (n := outerLeft r outerNegative)
      (m := outerRight r outerNegative) hvalence
  obtain ⟨E, hE, hraw, hscaled⟩ := NativeABCInsertionBound.exists_native
    (fun i => p (outer i)) (fun i => q (outer i)) v
    (fun i => p (inner i)) (fun i => q (inner i))
    r t outerNegative innerNegative hp hq B D hA hB hC ht htr
  obtain ⟨T, hT, _hscaleReadback, _hmass, _hscaledMass, hrawT, hscaledT⟩ :=
    OriginalInsertionInline.source_and_bounds v outer inner p q
      (outerLeft r outerNegative) (outerRight r outerNegative)
      (innerLeft t innerNegative) (innerRight t innerNegative) hp hq B D t E hE hraw hscaled
  exact ⟨T, hT, hrawT, hscaledT⟩

end ProjectiveTwistorEinsteinGerms.NativeInlineInsertionSource
end
