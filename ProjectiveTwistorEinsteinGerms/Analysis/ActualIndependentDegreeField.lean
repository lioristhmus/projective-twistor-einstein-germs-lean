module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualIndependentWeightedCoefficient
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGroupedCoefficientAnalytic
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualAnalyticQSeries

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualIndependentDegreeField

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualGroupedCoefficientAnalytic
open ActualIndependentWeightedCoefficient ActualAnalyticQSeries ActualRecordNonlinearMajorantSum
open scoped BigOperators ENNReal

/-- Generic aliases select the existing normed algebra parents before
instantiation at lp. No new norm,algebra instance or carrier is introduced. -/
abbrev BanachML (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (d : ℕ) :=
  MultilinearMap 𝕜 (fun _ : Fin d => E) F

abbrev BanachCML (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (d : ℕ) :=
  ContinuousMultilinearMap 𝕜 (fun _ : Fin d => E) F

/-- Actual independent-record coefficient,placed at its ORIGINAL output rank. -/
def recordPieceML {d : ℕ} (s R : ℝ) (j : Fin d → ℕ) (a : EuclideanSpace ℂ Index) :
    MultilinearMap ℂ (fun _ : Fin d => Record R) (Record s) :=
  (((lp.singleContinuousLinearMap ℂ Fiber 1 (independentPredecessor j+1)).comp
    ((weight s (independentPredecessor j+1) : ℂ) •
      ContinuousLinearMap.id ℂ (Fiber (independentPredecessor j+1)))).toLinearMap.compMultilinearMap
    (fiberCoefficientML j (independentPredecessor j) a)).compLinearMap
      (fun i => (fiberCoordinate R (j i)).toLinearMap)

theorem recordPieceML_apply {d : ℕ} (s R : ℝ) (j : Fin d → ℕ)
    (a : EuclideanSpace ℂ Index) (V : Fin d → Record R) :
    recordPieceML s R j a V = lp.single 1 (independentPredecessor j+1)
      ((weight s (independentPredecessor j+1) : ℂ) • fiberEquiv (independentPredecessor j+1)
        (groupedCoefficient j (independentPredecessor j+1) a (fun i => toFamily R (V i) (j i)))) := rfl

theorem recordPieceML_norm {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (j : Fin d → ℕ)
    (a : EuclideanSpace ℂ Index) (V : Fin d → Record R) :
    ‖recordPieceML s R j a V‖ = independentCoefficientMass s R V a j := by
  rw [recordPieceML_apply,lp.norm_single (by norm_num : 0 < (1 : ℝ≥0∞)),norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg s hs _),fiber_norm]
  rfl

theorem recordPieceML_summable {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (hd : 2 ≤ d) (a : EuclideanSpace ℂ Index) (V : Fin d → Record R) :
    Summable (fun j => ‖recordPieceML s R j a V‖) ∧ Summable (fun j => recordPieceML s R j a V) := by
  have hn : Summable (fun j => ‖recordPieceML s R j a V‖) := by
    simpa only [recordPieceML_norm s R hs] using
      (actual_independent_coefficient_sum s R hs hR hsR V hd a).1
  exact ⟨hn,hn.of_norm⟩

def degreeField {d : ℕ} (s R : ℝ) (a : EuclideanSpace ℂ Index) (V : Fin d → Record R) : Record s :=
  ∑' j, recordPieceML s R j a V

/-- SHARP degree constant,with no extra exponential from individual suprema. -/
def degreeConstant (s R : ℝ) (d : ℕ) : ℝ :=
  rankConstant s d*((d : ℝ)*(2+(s/R)/(1-s/R)))

theorem degreeConstant_nonneg (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R) (d : ℕ) :
    0 ≤ degreeConstant s R d := by
  have hq : 0 ≤ s/R := div_nonneg hs hR.le
  have hd : 0 < 1-s/R := sub_pos.mpr ((div_lt_one hR).mpr hsR)
  exact mul_nonneg (rankConstant_nonneg s hs d) (by positivity)

theorem degreeField_norm_bound {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (hd : 2 ≤ d) (a : EuclideanSpace ℂ Index) (V : Fin d → Record R) :
    ‖degreeField s R a V‖ ≤ degreeConstant s R d*‖a‖*∏ i, ‖V i‖ := by
  have h := actual_independent_coefficient_sum s R hs hR hsR V hd a
  calc
    _ ≤ ∑' j, ‖recordPieceML s R j a V‖ :=
      norm_tsum_le_tsum_norm (recordPieceML_summable s R hs hR hsR hd a V).1
    _ = ∑' j, independentCoefficientMass s R V a j := tsum_congr (fun j => recordPieceML_norm s R hs j a V)
    _ ≤ rankConstant s d*((d : ℝ)*(2+(s/R)/(1-s/R))*(∏ i, ‖V i‖))*‖a‖ := h.2
    _ = _ := by unfold degreeConstant; ring

/-- Pointwise sum over independent ordered labels is actually multilinear. -/
def degreeML {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (hd : 2 ≤ d) (a : EuclideanSpace ℂ Index) :
    BanachML ℂ (Record R) (Record s) d where
  toFun := degreeField s R a
  map_update_add' := by
    intro _ V i x y
    change (∑' j, recordPieceML s R j a (Function.update V i (x+y))) =
      (∑' j, recordPieceML s R j a (Function.update V i x))+
        (∑' j, recordPieceML s R j a (Function.update V i y))
    rw [← (recordPieceML_summable s R hs hR hsR hd a (Function.update V i x)).2.tsum_add
      (recordPieceML_summable s R hs hR hsR hd a (Function.update V i y)).2]
    exact tsum_congr (fun j => (recordPieceML s R j a).map_update_add V i x y)
  map_update_smul' := by
    intro _ V i c x
    change (∑' j, recordPieceML s R j a (Function.update V i (c • x))) =
      c • ∑' j, recordPieceML s R j a (Function.update V i x)
    rw [← Summable.tsum_const_smul c
      (recordPieceML_summable s R hs hR hsR hd a (Function.update V i x)).2]
    exact tsum_congr (fun j => (recordPieceML s R j a).map_update_smul V i c x)

theorem degreeML_apply {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (hd : 2 ≤ d) (a : EuclideanSpace ℂ Index) (V : Fin d → Record R) :
    degreeML s R hs hR hsR hd a V = degreeField s R a V := rfl

theorem recordPieceML_direction_add {d : ℕ} (s R : ℝ) (j : Fin d → ℕ)
    (a b : EuclideanSpace ℂ Index) (V : Fin d → Record R) :
    recordPieceML s R j (a+b) V = recordPieceML s R j a V+recordPieceML s R j b V := by
  rw [recordPieceML_apply,recordPieceML_apply,recordPieceML_apply,
    groupedCoefficient_direction_add,map_add,smul_add,lp.single_add]

theorem recordPieceML_direction_smul {d : ℕ} (s R : ℝ) (j : Fin d → ℕ)
    (c : ℂ) (a : EuclideanSpace ℂ Index) (V : Fin d → Record R) :
    recordPieceML s R j (c • a) V = c • recordPieceML s R j a V := by
  rw [recordPieceML_apply,recordPieceML_apply,groupedCoefficient_direction_smul,map_smul,
    smul_comm,lp.single_smul]

theorem degreeField_direction_add {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (hd : 2 ≤ d) (a b : EuclideanSpace ℂ Index) (V : Fin d → Record R) :
    degreeField s R (a+b) V = degreeField s R a V+degreeField s R b V := by
  unfold degreeField
  rw [← (recordPieceML_summable s R hs hR hsR hd a V).2.tsum_add
    (recordPieceML_summable s R hs hR hsR hd b V).2]
  exact tsum_congr (fun j => recordPieceML_direction_add s R j a b V)

theorem degreeField_direction_smul {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (hd : 2 ≤ d) (c : ℂ) (a : EuclideanSpace ℂ Index) (V : Fin d → Record R) :
    degreeField s R (c • a) V = c • degreeField s R a V := by
  unfold degreeField
  rw [← Summable.tsum_const_smul c (recordPieceML_summable s R hs hR hsR hd a V).2]
  exact tsum_congr (fun j => recordPieceML_direction_smul s R j c a V)

def degreeMLDirection {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R) (hd : 2 ≤ d) :
    EuclideanSpace ℂ Index →ₗ[ℂ] BanachML ℂ (Record R) (Record s) d where
  toFun := degreeML s R hs hR hsR hd
  map_add' a b := by
    apply MultilinearMap.ext
    intro V
    exact degreeField_direction_add s R hs hR hsR hd a b V
  map_smul' c a := by
    apply MultilinearMap.ext
    intro V
    exact degreeField_direction_smul s R hs hR hsR hd c a V

def degreeDirection {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R) (hd : 2 ≤ d) :
    EuclideanSpace ℂ Index →L[ℂ] BanachCML ℂ (Record R) (Record s) d :=
  MultilinearMap.mkContinuousLinear (𝕜 := ℂ) (E := fun _ : Fin d => Record R)
    (G := EuclideanSpace ℂ Index) (G' := Record s)
    (degreeMLDirection s R hs hR hsR hd) (degreeConstant s R d)
    (fun a V => degreeField_norm_bound s R hs hR hsR hd a V)

theorem degreeDirection_apply {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (hd : 2 ≤ d) (a : EuclideanSpace ℂ Index) (V : Fin d → Record R) :
    degreeDirection s R hs hR hsR hd a V = degreeField s R a V := rfl

theorem degreeDirection_norm_bound {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (hd : 2 ≤ d) : ‖degreeDirection s R hs hR hsR hd‖ ≤ degreeConstant s R d :=
  MultilinearMap.mkContinuousLinear_norm_le (𝕜 := ℂ) (E := fun _ : Fin d => Record R)
    (G := EuclideanSpace ℂ Index) (G' := Record s) (degreeMLDirection s R hs hR hsR hd)
    (degreeConstant_nonneg s R hs hR hsR d) (fun a V => degreeField_norm_bound s R hs hR hsR hd a V)

theorem recordPieceML_diagonal (s R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index)
    (n : ℕ) (j : Fin (n+2) → ℕ) :
    recordPieceML s R j a (fun _ => X) = coefficientPiece s R X a ⟨n,j⟩ := by
  rw [recordPieceML_apply]
  have hr : independentPredecessor j = predecessor (⟨n,j⟩ : TermIndex) := by
    unfold independentPredecessor predecessor
    simp only [Nat.add_sub_cancel]
  unfold coefficientPiece
  rw [hr]

theorem degreeField_diagonal (s R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index) (n : ℕ) :
    degreeField (d := n+2) s R a (fun _ => X) = ∑' j, coefficientPiece s R X a ⟨n,j⟩ :=
  tsum_congr (fun j => recordPieceML_diagonal s R X a n j)

/-- No symmetrization/factorial is inserted:the same original ordered Q. -/
theorem QSeries_eq_tsum_degreeField (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (ht : theta groupedB s ‖X‖ < 1) :
    QSeries s R X a = ∑' n : ℕ, degreeField (d := n+2) s R a (fun _ => X) := by
  unfold QSeries
  rw [(actual_coefficient_series_summable s R hs hR hsR X a ht).2.tsum_sigma]
  exact tsum_congr (fun n => (degreeField_diagonal s R X a n).symm)

theorem degreeField_diagonal_norm_bound (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (n : ℕ) :
    ‖degreeField (d := n+2) s R a (fun _ => X)‖ ≤ degreeCost groupedA groupedB s R ‖X‖ n*‖a‖ := by
  refine (degreeField_norm_bound s R hs hR hsR (by omega : 2 ≤ n+2) a (fun _ => X)).trans_eq ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  unfold degreeConstant rankConstant degreeCost
  simp only [Nat.add_sub_cancel]
  ring

end ProjectiveTwistorEinsteinGerms.ActualIndependentDegreeField
end
