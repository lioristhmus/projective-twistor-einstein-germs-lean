module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiContractionSeparation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiDiagramMultilinear

open FixedTangent Spinor BiTensorDiagonal BiTensorDifferentiation
open NormalizedContractionDiagram ActualContractionTensor BiContractionSeparation
open scoped BigOperators

def remainingProduct {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (F : Fin a → BiPoly) (v : Fin a)
    (s : Assignment e) (t : Assignment f) : BiPoly :=
  ∏ i ∈ Finset.univ.erase v,
    selectedLinear (p i) (q i) (incidentWord D i s) (incidentWord E i t) (F i)

theorem selected_product_update {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (F : Fin a → BiPoly) (v : Fin a) (G : BiPoly)
    (s : Assignment e) (t : Assignment f) :
    (∏ i : Fin a, selectedLinear (p i) (q i) (incidentWord D i s)
      (incidentWord E i t) (Function.update F v G i)) =
      selectedLinear (p v) (q v) (incidentWord D v s) (incidentWord E v t) G *
        remainingProduct D E p q F v s t := by
  classical
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
  simp only [Function.update_self]
  have hrest : (∏ i ∈ Finset.univ.erase v,
      selectedLinear (p i) (q i) (incidentWord D i s) (incidentWord E i t)
        (Function.update F v G i)) = remainingProduct D E p q F v s t := by
    unfold remainingProduct
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, mul_comm]

theorem jointValue_selected {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (F : Fin a → BiPoly) :
    jointValue D E p q F =
      ∑ s : Assignment e, ∑ t : Assignment f,
        (alternatingWeight s * alternatingWeight t) •
          ∏ i : Fin a, selectedLinear (p i) (q i)
            (incidentWord D i s) (incidentWord E i t) (F i) := by
  simp only [jointValue, selectedLinear_apply]

theorem jointValue_update_focused {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (F : Fin a → BiPoly) (v : Fin a) (G : BiPoly) :
    jointValue D E p q (Function.update F v G) =
      ∑ s : Assignment e, ∑ t : Assignment f,
        (alternatingWeight s * alternatingWeight t) •
          (selectedLinear (p v) (q v) (incidentWord D v s) (incidentWord E v t) G *
            remainingProduct D E p q F v s t) := by
  simp only [jointValue_selected, selected_product_update]

/-- Separately additive in each ORIGINAL ordered input position. -/
theorem jointValue_update_add {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (F : Fin a → BiPoly) (v : Fin a) (G H : BiPoly) :
    jointValue D E p q (Function.update F v (G + H)) =
      jointValue D E p q (Function.update F v G) +
        jointValue D E p q (Function.update F v H) := by
  simp only [jointValue_update_focused, map_add, add_mul, smul_add,
    Finset.sum_add_distrib]

theorem jointValue_update_smul {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (F : Fin a → BiPoly) (v : Fin a) (c : ℂ) (G : BiPoly) :
    jointValue D E p q (Function.update F v (c • G)) =
      c • jointValue D E p q (Function.update F v G) := by
  simp only [jointValue_update_focused, map_smul, smul_mul_assoc, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  exact smul_comm (alternatingWeight s * alternatingWeight t) c _

end ProjectiveTwistorEinsteinGerms.BiDiagramMultilinear
end
