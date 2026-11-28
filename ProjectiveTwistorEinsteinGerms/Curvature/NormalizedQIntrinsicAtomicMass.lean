module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalABCBlockRecovery
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQPaperOperatorNorm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQIntrinsicAtomicMass

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OriginalOrderedTensorInputs FixedValenceDiagram FixedValenceAtomicMass
open ABCAtomicMass RescaledAtomicMass OriginalABCBlockRecovery OrderedTransferProduct
open NormalizedSpencerCoefficientRecurrence NormalizedQQuantitativeAllRanks NormalizedQPaperOperatorNorm
open scoped BigOperators

/-- EXACT finite costs for a specified original stripped coefficient.
The equality is on ALL independent full inputs;the atoms are the existing
original fixed-valence oriented diagrams with their original normalization. -/
def strippedCosts {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ)
    (F : (∀ i, MixedInput ℂ (p i) (q i)) → MixedInput ℂ n m) : Set ℝ :=
  {t | ∃ c : Atom p q n m →₀ ℂ,
    (∀ V, synthesis p q n m c V = F V) ∧ FiniteAtomicMass.coefficientMass c = t}

def strippedMass {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ)
    (F : (∀ i, MixedInput ℂ (p i) (q i)) → MixedInput ℂ n m) : ℝ :=
  sInf (strippedCosts p q n m F)

/-- Equality of the ORIGINAL sets of finite representation costs.
This identifies infima,rather than comparing unrelated upper bounds. -/
theorem strippedCosts_eq {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (E : diagramSpan p q n m) :
    strippedCosts p q n m (fun V => E.val V) =
      FiniteAtomicMass.costs (atomMap (p := p) (q := q) (n := n) (m := m)) E := by
  ext t
  constructor
  · rintro ⟨c,hc,hm⟩
    refine ⟨c,?_,hm⟩
    change synthesis p q n m c = E.val
    exact MultilinearMap.ext hc
  · rintro ⟨c,hc,hm⟩
    have he : synthesis p q n m c = E.val := hc
    exact ⟨c,(fun V => congrArg (fun T : CoefficientMap p q n m => T V) he),hm⟩

theorem strippedMass_eq {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (E : diagramSpan p q n m) :
    strippedMass p q n m (fun V => E.val V) = atomicMass E := by
  unfold strippedMass atomicMass FiniteAtomicMass.mass
  rw [strippedCosts_eq]

/-- The actual original projected/stripped blocks and their defining
infima,with the manuscript's physical weights(2,2,1). -/
def intrinsicMass {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ)
    (B : (∀ i, MixedInput ℂ (p i) (q i)) → Index → MixedInput ℂ (n + 1) (m + 1)) : ℝ :=
  2 * strippedMass p q n (m + 2) (fun V => recoverA n m (B V)) +
    2 * strippedMass p q (n + 2) m (fun V => recoverB n m (B V)) +
      strippedMass p q n m (fun V => recoverC n m (B V))

def intrinsicGamma {a : ℕ} (r : ℕ) (p q : Fin a → ℕ) (n m : ℕ)
    (B : (∀ i, MixedInput ℂ (p i) (q i)) → Index → MixedInput ℂ (n + 1) (m + 1)) : ℝ :=
  rescale r (intrinsicMass p q n m B)

theorem recoveredA_costs {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (E : Blocks p q n m)
    (B : (∀ i, MixedInput ℂ (p i) (q i)) → Index → MixedInput ℂ (n + 1) (m + 1))
    (h : ∀ V, assemble E V = B V) :
    strippedCosts p q (n) (m + 2) (fun V => recoverA n m (B V)) =
      FiniteAtomicMass.costs
        (atomMap (p := p) (q := q) (n := n) (m := m + 2)) E.1 := by
  have he : (fun V => recoverA n m (B V)) = (fun V => E.1.val V) := by
    funext V
    rw [← h V]
    exact recoverA_assemble E V
  rw [he]
  exact strippedCosts_eq E.1

theorem recoveredA_mass {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (E : Blocks p q n m)
    (B : (∀ i, MixedInput ℂ (p i) (q i)) → Index → MixedInput ℂ (n + 1) (m + 1))
    (h : ∀ V, assemble E V = B V) :
    strippedMass p q (n) (m + 2) (fun V => recoverA n m (B V)) = atomicMass E.1 := by
  change sInf (strippedCosts p q (n) (m + 2) (fun V => recoverA n m (B V))) =
    sInf (FiniteAtomicMass.costs
      (atomMap (p := p) (q := q) (n := n) (m := m + 2)) E.1)
  rw [recoveredA_costs E B h]

theorem recoveredB_costs {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (E : Blocks p q n m)
    (B : (∀ i, MixedInput ℂ (p i) (q i)) → Index → MixedInput ℂ (n + 1) (m + 1))
    (h : ∀ V, assemble E V = B V) :
    strippedCosts p q (n + 2) (m) (fun V => recoverB n m (B V)) =
      FiniteAtomicMass.costs
        (atomMap (p := p) (q := q) (n := n + 2) (m := m)) E.2.1 := by
  have he : (fun V => recoverB n m (B V)) = (fun V => E.2.1.val V) := by
    funext V
    rw [← h V]
    exact recoverB_assemble E V
  rw [he]
  exact strippedCosts_eq E.2.1

theorem recoveredB_mass {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (E : Blocks p q n m)
    (B : (∀ i, MixedInput ℂ (p i) (q i)) → Index → MixedInput ℂ (n + 1) (m + 1))
    (h : ∀ V, assemble E V = B V) :
    strippedMass p q (n + 2) (m) (fun V => recoverB n m (B V)) = atomicMass E.2.1 := by
  change sInf (strippedCosts p q (n + 2) (m) (fun V => recoverB n m (B V))) =
    sInf (FiniteAtomicMass.costs
      (atomMap (p := p) (q := q) (n := n + 2) (m := m)) E.2.1)
  rw [recoveredB_costs E B h]

theorem recoveredC_costs {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (E : Blocks p q n m)
    (B : (∀ i, MixedInput ℂ (p i) (q i)) → Index → MixedInput ℂ (n + 1) (m + 1))
    (h : ∀ V, assemble E V = B V) :
    strippedCosts p q (n) (m) (fun V => recoverC n m (B V)) =
      FiniteAtomicMass.costs
        (atomMap (p := p) (q := q) (n := n) (m := m)) E.2.2 := by
  have he : (fun V => recoverC n m (B V)) = (fun V => E.2.2.val V) := by
    funext V
    rw [← h V]
    exact recoverC_assemble E V
  rw [he]
  exact strippedCosts_eq E.2.2

theorem recoveredC_mass {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (E : Blocks p q n m)
    (B : (∀ i, MixedInput ℂ (p i) (q i)) → Index → MixedInput ℂ (n + 1) (m + 1))
    (h : ∀ V, assemble E V = B V) :
    strippedMass p q (n) (m) (fun V => recoverC n m (B V)) = atomicMass E.2.2 := by
  change sInf (strippedCosts p q (n) (m) (fun V => recoverC n m (B V))) =
    sInf (FiniteAtomicMass.costs
      (atomMap (p := p) (q := q) (n := n) (m := m)) E.2.2)
  rw [recoveredC_costs E B h]

theorem intrinsicMass_eq {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (E : Blocks p q n m)
    (B : (∀ i, MixedInput ℂ (p i) (q i)) → Index → MixedInput ℂ (n + 1) (m + 1))
    (h : ∀ V, assemble E V = B V) : intrinsicMass p q n m B = mass E := by
  unfold intrinsicMass mass
  rw [recoveredA_mass E B h,recoveredB_mass E B h,recoveredC_mass E B h]

theorem intrinsicGamma_eq {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (r : ℕ)
    (E : Blocks p q n m)
    (B : (∀ i, MixedInput ℂ (p i) (q i)) → Index → MixedInput ℂ (n + 1) (m + 1))
    (h : ∀ V, assemble E V = B V) : intrinsicGamma r p q n m B = gamma r E := by
  unfold intrinsicGamma gamma
  rw [intrinsicMass_eq E B h]

/-- Nonempty ORIGINAL finite representation costs for EACH stripped block.
This is a proved property of the actual coefficient,not an assumed field. -/
def HasOriginalFiniteCosts {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ)
    (B : (∀ i, MixedInput ℂ (p i) (q i)) → Index → MixedInput ℂ (n + 1) (m + 1)) : Prop :=
  (strippedCosts p q n (m + 2) (fun V => recoverA n m (B V))).Nonempty ∧
    (strippedCosts p q (n + 2) m (fun V => recoverB n m (B V))).Nonempty ∧
      (strippedCosts p q n m (fun V => recoverC n m (B V))).Nonempty

theorem original_costs_nonempty {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (E : Blocks p q n m)
    (B : (∀ i, MixedInput ℂ (p i) (q i)) → Index → MixedInput ℂ (n + 1) (m + 1))
    (h : ∀ V, assemble E V = B V) : HasOriginalFiniteCosts p q n m B := by
  refine ⟨?_,?_,?_⟩
  · rw [recoveredA_costs E B h]
    exact FiniteAtomicMass.costs_nonempty _ E.1
  · rw [recoveredB_costs E B h]
    exact FiniteAtomicMass.costs_nonempty _ E.2.1
  · rw [recoveredC_costs E B h]
    exact FiniteAtomicMass.costs_nonempty _ E.2.2

/-- The ACTUAL positive ordered Q coefficient has the ORIGINAL
projected/stripped finite diagram infima,and its SAME gamma geometric
bound at EVERY positive rank. No representation/prior-rank/mass premise
remains. Original physical spin degrees and independent scalar are retained. -/
theorem positive_original_intrinsic_mass {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) :
    HasOriginalFiniteCosts (fun i => leftValence (z i)) (fun i => rightValence (z i))
      (r + 4) (r) (positiveMap z (r + 1)) ∧
      intrinsicGamma (r + 1) (fun i => leftValence (z i)) (fun i => rightValence (z i))
        (r + 4) (r) (positiveMap z (r + 1)) ≤ coefficientConstant z r := by
  obtain ⟨E,he,hg⟩ := positive_all_ranks z r
  have hE : ∀ V, assemble E V = positiveMap z (r + 1) V := he
  refine ⟨original_costs_nonempty E (positiveMap z (r + 1)) hE,?_⟩
  rw [intrinsicGamma_eq (r + 1) E (positiveMap z (r + 1)) hE]
  exact hg

/-- The ACTUAL negative ordered Q coefficient has the ORIGINAL
projected/stripped finite diagram infima,and its SAME gamma geometric
bound at EVERY positive rank. No representation/prior-rank/mass premise
remains. Original physical spin degrees and independent scalar are retained. -/
theorem negative_original_intrinsic_mass {d : ℕ} (z : Fin d → RecordVariable) (r : ℕ) :
    HasOriginalFiniteCosts (fun i => leftValence (z i)) (fun i => rightValence (z i))
      (r) (r + 4) (negativeMap z (r + 1)) ∧
      intrinsicGamma (r + 1) (fun i => leftValence (z i)) (fun i => rightValence (z i))
        (r) (r + 4) (negativeMap z (r + 1)) ≤ coefficientConstant z r := by
  obtain ⟨E,he,hg⟩ := negative_all_ranks z r
  have hE : ∀ V, assemble E V = negativeMap z (r + 1) V := he
  refine ⟨original_costs_nonempty E (negativeMap z (r + 1)) hE,?_⟩
  rw [intrinsicGamma_eq (r + 1) E (negativeMap z (r + 1)) hE]
  exact hg

end ProjectiveTwistorEinsteinGerms.NormalizedQIntrinsicAtomicMass
end

