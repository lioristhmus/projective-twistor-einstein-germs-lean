module

public import ProjectiveTwistorEinsteinGerms.Spinor.NativeInlineInsertionSource
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualJstarPolynomial
public import ProjectiveTwistorEinsteinGerms.Curvature.MInputABCImageAction

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalTypedInsertionTransfer

open FixedTangent Spinor BiTensorDiagonal
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerComplementaryInverse
open OriginalUpperRowsTensorBridge ABCAtomicMass ABCInsertionSource
open DiagramBlockEmbedding OuterPairRepresentationCore InlineCoefficientTransport
open AtomicFreeFactorExtension
open NativeABCInsertionBound
open scoped BigOperators

/- Original Q coefficient membership
in the ABC diagram spans remains a separate induction obligation. -/

/-- The SAME actual original M on the full assembled ABC tensor. -/
theorem MInput_assemble_scale {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (B : Blocks p q n m) (V : ∀ i, MixedInput ℂ (p i) (q i)) :
    MInput n m (assemble B V) = assemble (ABCSpencerMass.scale B) V := by
  exact (MInputABCImageAction.MInput_ABC_scaling n m
    (B.1.val V) (B.2.1.val V) (B.2.2.val V)).trans
      (ABCSpencerMass.assemble_scale B V).symm

section
variable {ι : Type*} {a b : ℕ} (v : Fin (a + 1))
variable (outer : Fin (a + 1) → ι) (inner : Fin b → ι) (p q : ι → ℕ)
variable (n m k l : ℕ) (hp : p (outer v) = k + 1) (hq : q (outer v) = l + 1)
variable (B : Blocks (fun i => p (outer i)) (fun i => q (outer i)) n m)
variable (D : Blocks (fun i => p (inner i)) (fun i => q (inner i)) k l)

/-- Literal insertion of the inner original raw ABC output into ONE
specified outer input, on the original inline occurrence order. -/
def inlineInsertion (V : ∀ j : Fin (a + b),
    MixedInput ℂ (p (wordAt v outer inner j)) (q (wordAt v outer inner j)))
    (cd ab : Index) : MixedInput ℂ (n + 1) (m + 1) :=
  assemble B (insertFamily (fun i => p (outer i)) (fun i => q (outer i)) v
    (k + 1) (l + 1) hp hq
    (assemble D (innerInputs _ _
      (fun i => p (inner i)) (fun i => q (inner i))
      (OriginalInsertionInline.pullInline v outer inner p q V)) cd)
    (externalInputs _ _
      (fun i => p (inner i)) (fun i => q (inner i))
      (OriginalInsertionInline.pullInline v outer inner p q V))) ab

/-- The actual original typed J-star tau, including BOTH original
factorial averages, equals the SAME coefficient-one insertion source. -/
theorem inlineInsertion_source (V : ∀ j : Fin (a + b),
    MixedInput ℂ (p (wordAt v outer inner j)) (q (wordAt v outer inner j))) (ab : Index) :
    jointDiagonal (n + 2) (m + 2)
      (JAdjointInput (n + 1) (m + 1) (tau (n + 1) (m + 1)
        (doubleReadout (n + 1) (m + 1)
          (inlineInsertion v outer inner p q n m k l hp hq B D V))) ab) =
      OriginalInsertionInline.inlineSource v outer inner p q n m k l hp hq B D V ab := by
  rw [ActualJstarPolynomial.joint_JAdjoint_tau]
  rfl
end

/-- Construct the actual original M J-star tau I_i coefficient in the
SAME original inline ABC spans, and derive both the sharp local15 and
the stated paper K0=2^24 bound. No source/mass witness is assumed. The
original Q coefficient span membership must still be supplied by its
separate structural induction, not by a new field on the recursion. -/
theorem exists_actual_transfer {ι : Type*} {a b : ℕ}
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
    ∃ E : Blocks (fun j => p (wordAt v outer inner j))
        (fun j => q (wordAt v outer inner j))
        (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1),
      (∀ V, assemble E V =
        MInput (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1)
          (JAdjointInput (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1)
            (tau (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1)
              (doubleReadout (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1)
                (inlineInsertion v outer inner p q
                  (outerLeft r outerNegative) (outerRight r outerNegative)
                  (innerLeft t innerNegative) (innerRight t innerNegative) hp hq B D V))))) ∧
      mass E ≤ (15 / ((t + 1 : ℕ) : ℝ)) * mass B * mass D ∧
      mass E ≤ ((2 : ℝ) ^ 24 / ((t + 1 : ℕ) : ℝ)) * mass B * mass D := by
  obtain ⟨T, hT, _hraw, hscaled⟩ := NativeInlineInsertionSource.exists_original_inline
    v outer inner p q r t outerNegative innerNegative hp hq B D hvalence ht htr
  have he (V : ∀ j : Fin (a + b),
      MixedInput ℂ (p (wordAt v outer inner j)) (q (wordAt v outer inner j))) :
      assemble T V =
        JAdjointInput (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1)
          (tau (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1)
            (doubleReadout (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1)
              (inlineInsertion v outer inner p q
                (outerLeft r outerNegative) (outerRight r outerNegative)
                (innerLeft t innerNegative) (innerRight t innerNegative) hp hq B D V))) := by
    funext ab
    apply joint_diagonal_injective (outerLeft r outerNegative + 2) (outerRight r outerNegative + 2)
    rw [hT, inlineInsertion_source]
  refine ⟨ABCSpencerMass.scale T, ?_, hscaled, ?_⟩
  · intro V
    rw [← MInput_assemble_scale, he V]
  · apply hscaled.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num : (15 : ℝ) ≤ (2 : ℝ) ^ 24)
          (by positivity : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ))) (mass_nonneg B)) (mass_nonneg D)

end ProjectiveTwistorEinsteinGerms.OriginalTypedInsertionTransfer
end
