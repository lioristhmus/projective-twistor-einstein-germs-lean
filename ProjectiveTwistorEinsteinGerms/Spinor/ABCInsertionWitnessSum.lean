module

public import ProjectiveTwistorEinsteinGerms.Spinor.ABCInsertionSource
public import ProjectiveTwistorEinsteinGerms.Spinor.ABCNineBlockMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ABCInsertionWitnessSum

open FixedTangent Spinor BiTensorDiagonal TensorAverageAdjoint
open FixedValenceDiagram FixedValenceAtomicMass DiagramBlockEmbedding
open OuterPairRepresentationCore ABCAtomicMass ABCAssemblyLinear ABCInsertionSource
open scoped BigOperators

/-- The SAME finite sum of nine actual coefficient witnesses has the
literal ORIGINAL full insertion source. The per-cell source hypotheses
are explicit and still require their native instantiation. -/
theorem sum_readout {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (n m k l : ℕ) (hp : P v = k + 1) (hq : Q v = l + 1)
    (B : Blocks P Q n m) (D : Blocks p q k l)
    (T : Fin 3 → Fin 3 → Blocks (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) (n + 1) (m + 1))
    (hsource : ∀ i j (U : Inputs P Q v p q) (z : Index),
      jointDiagonal (n + 2) (m + 2) (assemble (T i j) U z) =
        rawSource P Q v p q n m k l hp hq U z B D i j)
    (U : Inputs P Q v p q) (z : Index) :
    jointDiagonal (n + 2) (m + 2) (assemble (∑ i, ∑ j, T i j) U z) =
      insertionSource P Q v p q n m k l hp hq U z B D := by
  simp_rw [assemble_sum]
  simp only [Finset.sum_apply, joint_sum, hsource]
  exact (nine_raw_sources P Q v p q n m k l hp hq U z B D).symm

/-- Given the actual nine original-source witnesses and their cell
costs, CONSTRUCT their SAME sum in the original diagram spans. Exact
source and raw/Spencer-weighted mass are obtained for that one E.
This is a synthesis lemma; native Q/I_i cell instantiation is separate. -/
theorem from_cells {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (n m k l : ℕ) (hp : P v = k + 1) (hq : Q v = l + 1)
    (B : Blocks P Q n m) (D : Blocks p q k l) (t : ℕ)
    (T : Fin 3 → Fin 3 → Blocks (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) (n + 1) (m + 1))
    (hsource : ∀ i j (U : Inputs P Q v p q) (z : Index),
      jointDiagonal (n + 2) (m + 2) (assemble (T i j) U z) =
        rawSource P Q v p q n m k l hp hq U z B D i j)
    (hmass : ∀ i j, mass (T i j) ≤
      ABCNineBlockMass.localLoss i j / ((t + 1 : ℕ) : ℝ) *
        ABCNineBlockMass.rawMass B i * ABCNineBlockMass.rawMass D j)
    (hprod : 5 ≤ (n + 2) * (m + 2)) :
    ∃ E : Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) (n + 1) (m + 1),
      (∀ (U : Inputs P Q v p q) (z : Index),
        jointDiagonal (n + 2) (m + 2) (assemble E U z) =
          insertionSource P Q v p q n m k l hp hq U z B D) ∧
      mass E ≤ (12 / ((t + 1 : ℕ) : ℝ)) * mass B * mass D ∧
      mass (ABCSpencerMass.scale E) ≤ (15 / ((t + 1 : ℕ) : ℝ)) * mass B * mass D := by
  let E := ∑ i, ∑ j, T i j
  have hm : mass E ≤ (12 / ((t + 1 : ℕ) : ℝ)) * mass B * mass D :=
    ABCNineBlockMass.sum_mass_bound B D t T hmass
  refine ⟨E, ?_, hm, ?_⟩
  · exact sum_readout P Q v p q n m k l hp hq B D T hsource
  · calc
      _ ≤ (5 / 4 : ℝ) * ((12 / ((t + 1 : ℕ) : ℝ)) * mass B * mass D) :=
        ABCSpencerMass.bound_preserved hprod E _ hm
      _ = _ := by ring

end ProjectiveTwistorEinsteinGerms.ABCInsertionWitnessSum
end
