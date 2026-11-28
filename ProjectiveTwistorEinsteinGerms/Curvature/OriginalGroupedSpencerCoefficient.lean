module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalOrderedCoefficient
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalHQPositionList

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalGroupedSpencerCoefficient

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OrderedWordExpansion OriginalOrderedTensorInputs
open OriginalOrderedCoefficient OrderedSpencerLinear OrderedSpencerRecursion
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerComplementaryInverse
open OriginalUpperRowsTensorBridge
open scoped BigOperators

/- Extraction retains the literal input word, all additive multiplicities
and signs. ABC membership of the actual Q coefficients is still separate. -/

theorem wordCoefficient_append (P Q : Expansion RecordVariable) (w : List RecordVariable) :
    wordCoefficient (P ++ Q) w = wordCoefficient P w + wordCoefficient Q w := by
  classical
  simp only [wordCoefficient, List.map_append, List.sum_append]

theorem wordCoefficient_scale (c : ℂ) (P : Expansion RecordVariable)
    (w : List RecordVariable) :
    wordCoefficient (scale c P) w = c * wordCoefficient P w := by
  classical
  induction P with
  | nil => simp [wordCoefficient, scale]
  | cons t P ih =>
    change (if t.2 = w then c * t.1 else 0) + wordCoefficient (scale c P) w =
      c * ((if t.2 = w then t.1 else 0) + wordCoefficient P w)
    rw [ih]
    split_ifs <;> ring

private theorem wordCoefficient_flatMap {ι : Type*} (L : List ι)
    (P : ι → Expansion RecordVariable) (w : List RecordVariable) :
    wordCoefficient (L.flatMap P) w = (L.map (fun i => wordCoefficient (P i) w)).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.flatMap_cons, wordCoefficient_append, List.map_cons, List.sum_cons, ih]

theorem wordCoefficient_finiteSum {ι : Type*} [Fintype ι]
    (P : ι → Expansion RecordVariable) (w : List RecordVariable) :
    wordCoefficient (finiteSum P) w = ∑ i, wordCoefficient (P i) w := by
  rw [finiteSum, wordCoefficient_flatMap]
  exact Finset.sum_map_toList _ _

/-- Exact extraction through ANY finite complex linear coordinate map.
No sorting of words or noncancellation assumption is used. -/
theorem wordCoefficient_lift {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (P : ι → Expansion RecordVariable)
    (k : κ) (w : List RecordVariable) :
    wordCoefficient (lift L P k) w =
      ∑ i, L (Pi.single i 1) k * wordCoefficient (P i) w := by
  rw [lift, wordCoefficient_finiteSum]
  simp only [wordCoefficient_scale]

def groupedScalar {a : ℕ} (z : Fin a → RecordVariable)
    (P : Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) : ℂ :=
  ∑ s : (∀ i, Fin (leftValence (z i) + 1) × Fin (rightValence (z i) + 1)),
    wordCoefficient P (componentWord z s) * coordinateProduct z s V

/-- Grouping a fixed ORIGINAL input type word commutes with the original
coordinate map on EVERY independent full tensor input, not only diagonal U. -/
theorem groupedScalar_lift {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {a : ℕ} (z : Fin a → RecordVariable)
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (P : ι → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (k : κ) :
    groupedScalar z (lift L P k) V = L (fun i => groupedScalar z (P i) V) k := by
  classical
  unfold groupedScalar
  calc
    _ = ∑ i, L (Pi.single i 1) k *
        ∑ s : (∀ j, Fin (leftValence (z j) + 1) × Fin (rightValence (z j) + 1)),
          wordCoefficient (P i) (componentWord z s) * coordinateProduct z s V := by
      simp_rw [wordCoefficient_lift, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      exact mul_assoc _ _ _
    _ = _ := (linear_coordinate_sum L _ k).symm

/-- The actual original M J-star of the SAME extracted full source.
Original source-coordinate order and unrescaled bases are explicit. -/
theorem orderedCoefficient_spencer {a : ℕ} (z : Fin a → RecordVariable) (n m : ℕ)
    (P : SourceCoordinates n m → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) (ab : Index) :
    orderedCoefficient z (n + 1) (m + 1) (fun k => spencerWords n m P (ab, k)) V =
      MInput n m (JAdjointInput n m (doubleReadout n m
        (fun b c => orderedCoefficient z n m (fun k => P (b, c, k)) V))) ab := by
  apply mixedComponent_ext
  intro i j
  rw [orderedCoefficient_component]
  change groupedScalar z (lift (spencerLinear n m) P (ab, (i, j))) V = _
  rw [groupedScalar_lift]
  have hs : (fun s => groupedScalar z (P s) V) =
      (fun s : SourceCoordinates n m => mixedComponent ℂ n m s.2.2.1 s.2.2.2
        (orderedCoefficient z n m (fun k => P (s.1, s.2.1, k)) V)) := by
    funext s
    exact (orderedCoefficient_component z n m (fun k => P (s.1, s.2.1, k))
      V s.2.2.1 s.2.2.2).symm
  rw [hs]
  exact spencerLinear_actual n m
    (fun b c => orderedCoefficient z n m (fun k => P (b, c, k)) V) ab (i, j)

/-- Exact grouped coefficient recursion for the original POSITIVE Q
list, with full HQ-K source and all zero/repeated summands retained. -/
theorem original_positive_coefficient_recursion {a : ℕ} (z : Fin a → RecordVariable)
    (r : ℕ) (ab : Index)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    orderedCoefficient z (r + 4 + 1) (r + 1)
        (fun k => recursiveWord ab (r + 1) ((0 : Fin 2), k)) V =
      MInput (r + 4) r (JAdjointInput (r + 4) r (doubleReadout (r + 4) r
        (fun b c => orderedCoefficient z (r + 4) r
          (fun k => positiveSource (stage r) r (b, c, k)) V))) ab := by
  have he (k : Coordinates (r + 4 + 1) (r + 1)) :
      recursiveWord ab (r + 1) ((0 : Fin 2), k) =
        spencerWords (r + 4) r (positiveSource (stage r) r) (ab, k) := by
    simp only [recursiveWord, stage, dite_true, step, ite_true]
  rw [show (fun k => recursiveWord ab (r + 1) ((0 : Fin 2), k)) =
    (fun k => spencerWords (r + 4) r (positiveSource (stage r) r) (ab, k)) from funext he]
  exact orderedCoefficient_spencer z (r + 4) r _ V ab

/-- The SAME native negative count swap and original input order.
This identity supplies no ABC span or mass witness as a hypothesis. -/
theorem original_negative_coefficient_recursion {a : ℕ} (z : Fin a → RecordVariable)
    (r : ℕ) (ab : Index)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    orderedCoefficient z (r + 1) (r + 4 + 1)
        (fun k => recursiveWord ab (r + 1) ((1 : Fin 2), (k.2, k.1))) V =
      MInput r (r + 4) (JAdjointInput r (r + 4) (doubleReadout r (r + 4)
        (fun b c => orderedCoefficient z r (r + 4)
          (fun k => negativeSource (stage r) r (b, c, k)) V))) ab := by
  have he (k : Coordinates (r + 1) (r + 4 + 1)) :
      recursiveWord ab (r + 1) ((1 : Fin 2), (k.2, k.1)) =
        spencerWords r (r + 4) (negativeSource (stage r) r) (ab, k) := by
    have hc : (1 : Fin 2) ≠ 0 := by decide
    simp only [recursiveWord, stage, dite_true, step, hc, ite_false]
  rw [show (fun k : Coordinates (r + 1) (r + 4 + 1) =>
    recursiveWord ab (r + 1) ((1 : Fin 2), (k.2, k.1))) =
      (fun k => spencerWords r (r + 4) (negativeSource (stage r) r) (ab, k)) from funext he]
  exact orderedCoefficient_spencer z r (r + 4) _ V ab

end ProjectiveTwistorEinsteinGerms.OriginalGroupedSpencerCoefficient
end
