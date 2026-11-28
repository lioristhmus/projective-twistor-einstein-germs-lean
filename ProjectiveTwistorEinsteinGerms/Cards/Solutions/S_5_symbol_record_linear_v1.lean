module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_record_linear

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent HighestCurvature

theorem S_5_symbol_record_linear_v1.iter_add (l : List Index) (P Q : D5Poly) :
    d5IterPD l (P + Q) = d5IterPD l P + d5IterPD l Q := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show MvPolynomial.pderiv b (d5IterPD l (P + Q)) =
      MvPolynomial.pderiv b (d5IterPD l P) + MvPolynomial.pderiv b (d5IterPD l Q)
    rw [ih, map_add]

theorem S_5_symbol_record_linear_v1.iter_smul (z : ℂ) (l : List Index) (P : D5Poly) :
    d5IterPD l (z • P) = z • d5IterPD l P := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show MvPolynomial.pderiv b (d5IterPD l (z • P)) = z • MvPolynomial.pderiv b (d5IterPD l P)
    rw [ih, Derivation.map_smul]

theorem S_5_symbol_record_linear_v1.jet_add (r : ℕ) (h h' : D5Tensor) :
    d5RecordJet r (h + h') = d5RecordJet r h + d5RecordJet r h' := by
  funext v a b c d
  show MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5LinWeyl (h + h') a b c d)) =
    MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5LinWeyl h a b c d)) +
      MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5LinWeyl h' a b c d))
  rw [map_add d5LinWeyl h h']
  rw [show (d5LinWeyl h + d5LinWeyl h') a b c d = d5LinWeyl h a b c d + d5LinWeyl h' a b c d
    from rfl, S_5_symbol_record_linear_v1.iter_add, map_add]

theorem S_5_symbol_record_linear_v1.jet_smul (r : ℕ) (z : ℂ) (h : D5Tensor) :
    d5RecordJet r (z • h) = z • d5RecordJet r h := by
  funext v a b c d
  show MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5LinWeyl (z • h) a b c d)) =
    z • MvPolynomial.constantCoeff (d5IterPD (List.ofFn v) (d5LinWeyl h a b c d))
  rw [map_smul d5LinWeyl z h]
  rw [show (z • d5LinWeyl h) a b c d = z • d5LinWeyl h a b c d from rfl,
    S_5_symbol_record_linear_v1.iter_smul, MvPolynomial.constantCoeff_smul]

theorem S_5_symbol_record_linear_v1.plusArray_add {r : ℕ} (J K : Jet r) :
    plusArray (J + K) = plusArray J + plusArray K := by
  funext u p
  simp only [plusArray, OrderZeroCurvature.readPlus, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem S_5_symbol_record_linear_v1.minusArray_add {r : ℕ} (J K : Jet r) :
    minusArray (J + K) = minusArray J + minusArray K := by
  funext u p
  simp only [minusArray, OrderZeroCurvature.readMinus, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem S_5_symbol_record_linear_v1.plusArray_smul {r : ℕ} (z : ℂ) (J : Jet r) :
    plusArray (z • J) = z • plusArray J := by
  funext u p
  simp only [plusArray, OrderZeroCurvature.readPlus, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem S_5_symbol_record_linear_v1.minusArray_smul {r : ℕ} (z : ℂ) (J : Jet r) :
    minusArray (z • J) = z • minusArray J := by
  funext u p
  simp only [minusArray, OrderZeroCurvature.readMinus, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem S_5_symbol_record_linear_v1.average_add {r : ℕ} (T T' : HighestSpinor.Array r) :
    HighestSpinor.average (T + T') = HighestSpinor.average T + HighestSpinor.average T' := by
  funext u p
  simp only [HighestSpinor.average, Pi.add_apply, Finset.sum_add_distrib, mul_add]

theorem S_5_symbol_record_linear_v1.average_smul {r : ℕ} (z : ℂ) (T : HighestSpinor.Array r) :
    HighestSpinor.average (z • T) = z • HighestSpinor.average T := by
  funext u p
  simp only [HighestSpinor.average, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem S_5_symbol_record_linear_v1.proj_add {r : ℕ} (T T' : HighestSpinor.Array r) :
    HighestSpinor.plusProjection (T + T') =
      HighestSpinor.plusProjection T + HighestSpinor.plusProjection T' := by
  unfold HighestSpinor.plusProjection HighestSpinor.inputOf
  rw [S_5_symbol_record_linear_v1.average_add, ← map_add]
  rfl

theorem S_5_symbol_record_linear_v1.proj_smul {r : ℕ} (z : ℂ) (T : HighestSpinor.Array r) :
    HighestSpinor.plusProjection (z • T) = z • HighestSpinor.plusProjection T := by
  unfold HighestSpinor.plusProjection HighestSpinor.inputOf
  rw [S_5_symbol_record_linear_v1.average_smul, ← map_smul]
  rfl

theorem S_5_symbol_record_linear_v1 : T_5_symbol_record_linear := by
  intro r
  have key : ∀ h, d5RecordFun r h =
      (plusInput (d5RecordJet r h), minusInput (d5RecordJet r h)) := by
    intro h
    unfold d5RecordFun Paper.averagedProjection
    rw [TensorCurvature.components_tensor]
  refine ⟨fun h h' => ?_, fun z h => ?_⟩
  · rw [key, key, key, S_5_symbol_record_linear_v1.jet_add]
    unfold plusInput minusInput HighestSpinor.minusProjection
    rw [S_5_symbol_record_linear_v1.plusArray_add, S_5_symbol_record_linear_v1.minusArray_add,
      S_5_symbol_record_linear_v1.proj_add, S_5_symbol_record_linear_v1.proj_add, map_add]
    rfl
  · rw [key, key, S_5_symbol_record_linear_v1.jet_smul]
    unfold plusInput minusInput HighestSpinor.minusProjection
    rw [S_5_symbol_record_linear_v1.plusArray_smul, S_5_symbol_record_linear_v1.minusArray_smul,
      S_5_symbol_record_linear_v1.proj_smul, S_5_symbol_record_linear_v1.proj_smul, map_smul]
    rfl

end ProjectiveTwistorEinsteinGerms.Cards
