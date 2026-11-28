module

public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionInputEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.DiagramContractionNorm

open FixedTangent Spinor NormalizedContractionDiagram ActualContractionTensor
open FiniteTensorProduct TensorProductNorm FullTensorHermitianNorm
open ContractionKernelNorm ContractionInputEnergy
open scoped BigOperators

theorem raw_product_energy {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ v, MixedInput ℂ (p v) (q v)) (s : Assignment e) (t : Assignment f) :
    ‖arrayReadout (rankSum (residual D p) (List.finRange a))
      (rankSum (residual E q) (List.finRange a))
      (rawProduct (residual D p) (residual E q) (selectedInput D E p q U s t) (List.finRange a))‖ ^ 2 =
        ∏ v : Fin a, fullNorm (residual D p v) (residual E q v) (selectedInput D E p q U s t v) ^ 2 := by
  rw [rawProduct_norm, ← Fin.prod_univ_def, Finset.prod_pow]

theorem raw_diagram_energy_le {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ v, MixedInput ℂ (p v) (q v))
    (hD : Admissible D p) (hE : Admissible E q) :
    ‖arrayReadout (rankSum (residual D p) (List.finRange a))
      (rankSum (residual E q) (List.finRange a)) (rawDiagram D E p q U)‖ ^ 2 ≤
        (2 : ℝ) ^ (e + f) * ∏ v : Fin a, fullNorm (p v) (q v) (U v) ^ 2 := by
  let N := rankSum (residual D p) (List.finRange a)
  let M := rankSum (residual E q) (List.finRange a)
  have hh : arrayReadout N M (rawDiagram D E p q U) =
      ∑ s : Assignment e, ∑ t : Assignment f, (alternatingWeight s * alternatingWeight t) •
        arrayReadout N M
          (rawProduct (residual D p) (residual E q) (selectedInput D E p q U s t) (List.finRange a)) := by
    simp only [rawDiagram, map_sum, map_smul]
  rw [hh]
  calc
    _ ≤ (2 : ℝ) ^ (e + f) * ∑ s : Assignment e, ∑ t : Assignment f,
        ‖arrayReadout N M
          (rawProduct (residual D p) (residual E q) (selectedInput D E p q U s t) (List.finRange a))‖ ^ 2 :=
      source_weighted_norm_sq e f (fun s t => arrayReadout N M
        (rawProduct (residual D p) (residual E q) (selectedInput D E p q U s t) (List.finRange a)))
    _ = _ := by
      apply congrArg (fun r : ℝ => (2 : ℝ) ^ (e + f) * r)
      calc
        _ = ∑ s : Assignment e, ∑ t : Assignment f,
            ∏ v : Fin a, fullNorm (residual D p v) (residual E q v) (selectedInput D E p q U s t v) ^ 2 := by
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro t _
          exact raw_product_energy D E p q U s t
        _ = _ := source_input_energy D E p q U hD hE

/-- The actual source diagram, after the same original factorial output
average, in the original full ordered-component Hermitian norm. -/
theorem diagram_norm_sq {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ v, MixedInput ℂ (p v) (q v))
    (hD : Admissible D p) (hE : Admissible E q) :
    fullNorm (rankSum (residual D p) (List.finRange a))
      (rankSum (residual E q) (List.finRange a)) (diagram D E p q U) ^ 2 ≤
        (2 : ℝ) ^ (e + f) * ∏ v : Fin a, fullNorm (p v) (q v) (U v) ^ 2 := by
  let N := rankSum (residual D p) (List.finRange a)
  let M := rankSum (residual E q) (List.finRange a)
  have hs : fullNorm N M (diagram D E p q U) ≤ ‖arrayReadout N M (rawDiagram D E p q U)‖ :=
    fullNorm_averagedTensor_le N M (rawDiagram D E p q U)
  exact ((sq_le_sq₀ (fullNorm_nonneg N M (diagram D E p q U))
    (norm_nonneg (arrayReadout N M (rawDiagram D E p q U)))).mpr hs).trans
    (raw_diagram_energy_le D E p q U hD hE)

theorem diagram_norm_le_sqrt {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ v, MixedInput ℂ (p v) (q v))
    (hD : Admissible D p) (hE : Admissible E q) :
    fullNorm (rankSum (residual D p) (List.finRange a))
      (rankSum (residual E q) (List.finRange a)) (diagram D E p q U) ≤
        Real.sqrt ((2 : ℝ) ^ (e + f)) * ∏ v : Fin a, fullNorm (p v) (q v) (U v) := by
  apply (sq_le_sq₀ (fullNorm_nonneg _ _ _)
    (mul_nonneg (Real.sqrt_nonneg _)
      (Finset.prod_nonneg (fun v _ => fullNorm_nonneg (p v) (q v) (U v))))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Finset.prod_pow]
  exact diagram_norm_sq D E p q U hD hE

theorem sqrt_two_pow (c : ℕ) : Real.sqrt ((2 : ℝ) ^ c) = (2 : ℝ) ^ ((c : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- The literal source bound 2^(c/2), where c=e+f is the TOTAL number of
alternating edges of both spin types. Every actual mixed input is arbitrary;
empty/saturated ranks, empty input lists, and self-loops are included. -/
theorem diagram_norm_le {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ v, MixedInput ℂ (p v) (q v))
    (hD : Admissible D p) (hE : Admissible E q) :
    fullNorm (rankSum (residual D p) (List.finRange a))
      (rankSum (residual E q) (List.finRange a)) (diagram D E p q U) ≤
        (2 : ℝ) ^ (((e + f : ℕ) : ℝ) / 2) * ∏ v : Fin a, fullNorm (p v) (q v) (U v) := by
  rw [← sqrt_two_pow]
  exact diagram_norm_le_sqrt D E p q U hD hE

end ProjectiveTwistorEinsteinGerms.DiagramContractionNorm
end
