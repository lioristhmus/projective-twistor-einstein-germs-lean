module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalActualDataAnchor

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalActualTenAnchorBracketR1

open FixedTangent PlaneWaves FiniteCurvature
open OriginalRecordHorizontal OriginalRecordPointHorizontal OriginalRecordVertical
open OriginalRecordHorizontalBracket OriginalRecordPointBrackets
open OriginalRecordVerticalBrackets
open OriginalIndexSpinTenCoefficientBasisR1 OriginalRecordTenCoordinateRoundtripR1
open OriginalTenBasisScalarExtensionR1 OriginalConstantBasisDataJacobiR1
open OriginalActualDataJacobiR1 OriginalConstantTenBasisClassificationR1
open OriginalActualCoefficientJacobiR1 OriginalActualDataAnchorR1
open scoped BigOperators

private theorem rho_horizontal (a : Point) : actualrho (horizontal a) = HPoint a := by
  have hV : VRecord (0 : Point →ₗ[ℂ] Point) = 0 := by
    have hz : VRecordCoefficient (0 : Index → Index → RecordPolynomial) = 0 := by
      change coefficientVerticalLinear 0 = 0
      exact map_zero coefficientVerticalLinear
    have h := VRecordCoefficient_constant (0 : Point →ₗ[ℂ] Point)
    simp only [LinearMap.zero_apply, Pi.zero_apply, map_zero] at h
    change VRecordCoefficient (0 : Index → Index → RecordPolynomial) =
      VRecord (0 : Point →ₗ[ℂ] Point) at h
    exact h.symm.trans hz
  change HPoint a + VRecord (Matrix.toLin' (0 : Matrix Index Index ℂ)) = HPoint a
  rw [map_zero, hV, add_zero]

private theorem rho_vertical_matrix (N : Matrix Index Index ℂ) :
    actualrho (vertical N) = VRecord (Matrix.toLin' N) := by
  simpa only [LinearMap.toMatrix'_toLin'] using (actualrho_vertical (Matrix.toLin' N))

private theorem embedded_vertical (B : Point →ₗ[ℂ] Point) :
    complexEmbedding (R := RecordPolynomial) (vertical (LinearMap.toMatrix' B)) =
      vertical (Matrix.of (fun e c => (MvPolynomial.C
        (B (Pi.single c (1 : ℂ)) e) : RecordPolynomial))) := by
  apply Prod.ext
  · funext i
    simp [complexEmbedding, vertical]
  · funext e c
    change algebraMap ℂ RecordPolynomial (B (Pi.single c (1 : ℂ)) e) =
      MvPolynomial.C (B (Pi.single c (1 : ℂ)) e)
    rfl

private theorem embedded_horizontal (a : Point) :
    complexEmbedding (R := RecordPolynomial) (horizontal a) =
      horizontal (fun i => MvPolynomial.C (a i)) := by
  apply Prod.ext
  · funext i
    rfl
  · funext e c
    simp [complexEmbedding, horizontal]

private theorem embedded_horizontal_basis (a : Index) :
    complexEmbedding (R := RecordPolynomial) (horizontal (Pi.single a (1 : ℂ))) =
      horizontal (Pi.single a (1 : RecordPolynomial)) := by
  classical
  apply Prod.ext
  · funext i
    by_cases h : i = a
    · subst i
      simp [complexEmbedding, horizontal]
    · simp [complexEmbedding, horizontal, Pi.single_apply, h]
  · funext e c
    simp [complexEmbedding, horizontal]

private theorem beta_comm_apply (M N : Matrix Index Index RecordPolynomial) (e c : Index) :
    matrixCommutator M N e c =
      (∑ i : Index, M e i * N i c) - (∑ i : Index, N e i * M i c) := by
  change (M * N - N * M) e c = _
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]

private theorem beta_table_apply (T : Index → Index → Matrix Index Index RecordPolynomial)
    (u v : Index → RecordPolynomial) (e c : Index) :
    tableCurvature T u v e c =
      ∑ i : Index, ∑ j : Index, u i * v j * T i j e c := by
  simp only [tableCurvature, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private theorem beta_HH (a b : Index) :
    dataBracket actualT
      (complexEmbedding (horizontal (Pi.single a (1 : ℂ))))
      (complexEmbedding (horizontal (Pi.single b (1 : ℂ)))) =
        ((0 : Index → RecordPolynomial), -actualT a b) := by
  classical
  have h (T : Index → Index → Matrix Index Index RecordPolynomial) :
      dataBracket T (horizontal (Pi.single a (1 : RecordPolynomial)))
        (horizontal (Pi.single b (1 : RecordPolynomial))) =
          ((0 : Index → RecordPolynomial), -T a b) := by
    apply Prod.ext
    · funext e
      change (∑ i : Index, (0 : RecordPolynomial) *
          (Pi.single b (1 : RecordPolynomial) : Index → RecordPolynomial) i) -
        (∑ i : Index, (0 : RecordPolynomial) *
          (Pi.single a (1 : RecordPolynomial) : Index → RecordPolynomial) i) = 0
      simp only [zero_mul, Finset.sum_const_zero, sub_self]
    · funext e c
      change matrixCommutator (0 : Matrix Index Index RecordPolynomial) 0 e c -
        tableCurvature T (Pi.single a (1 : RecordPolynomial))
          (Pi.single b (1 : RecordPolynomial)) e c = -(T a b e c)
      rw [beta_comm_apply, beta_table_apply]
      simp [Pi.single_apply]
  simp only [embedded_horizontal_basis]
  exact h actualT

private theorem beta_VH (B : Point →ₗ[ℂ] Point) (a : Index) :
    dataBracket actualT
      (complexEmbedding (vertical (LinearMap.toMatrix' B)))
      (complexEmbedding (horizontal (Pi.single a (1 : ℂ)))) =
        complexEmbedding (horizontal (B (Pi.single a (1 : ℂ)))) := by
  classical
  have h (T : Index → Index → Matrix Index Index RecordPolynomial) :
      dataBracket T
        (vertical (Matrix.of (fun e c => (MvPolynomial.C
          (B (Pi.single c (1 : ℂ)) e) : RecordPolynomial))))
        (horizontal (fun i => MvPolynomial.C ((Pi.single a (1 : ℂ) : Point) i))) =
          horizontal (fun i => MvPolynomial.C (B (Pi.single a (1 : ℂ)) i)) := by
    apply Prod.ext
    · funext e
      change (∑ i : Index, MvPolynomial.C (B (Pi.single i (1 : ℂ)) e) *
          MvPolynomial.C ((Pi.single a (1 : ℂ) : Point) i)) -
        (∑ i : Index, (0 : RecordPolynomial) * 0) =
          MvPolynomial.C (B (Pi.single a (1 : ℂ)) e)
      simp [Pi.single_apply]
    · funext e c
      change matrixCommutator
          (Matrix.of (fun i j => (MvPolynomial.C (B (Pi.single j (1 : ℂ)) i) : RecordPolynomial)))
          (0 : Matrix Index Index RecordPolynomial) e c -
        tableCurvature T (0 : Index → RecordPolynomial)
          (fun i => MvPolynomial.C ((Pi.single a (1 : ℂ) : Point) i)) e c = 0
      rw [beta_comm_apply, beta_table_apply]
      change (∑ i : Index, MvPolynomial.C (B (Pi.single i (1 : ℂ)) e) * 0) -
        (∑ i : Index, (0 : RecordPolynomial) * MvPolynomial.C (B (Pi.single c (1 : ℂ)) i)) -
        (∑ i : Index, ∑ j : Index, (0 : RecordPolynomial) *
          MvPolynomial.C ((Pi.single a (1 : ℂ) : Point) j) * T i j e c) = 0
      simp only [zero_mul, mul_zero, Finset.sum_const_zero, sub_self]
  simp only [embedded_vertical, embedded_horizontal]
  exact h actualT

private theorem beta_HV (B : Point →ₗ[ℂ] Point) (a : Index) :
    dataBracket actualT
      (complexEmbedding (horizontal (Pi.single a (1 : ℂ))))
      (complexEmbedding (vertical (LinearMap.toMatrix' B))) =
        complexEmbedding (horizontal (-B (Pi.single a (1 : ℂ)))) := by
  classical
  have h (T : Index → Index → Matrix Index Index RecordPolynomial) :
      dataBracket T
        (horizontal (fun i => MvPolynomial.C ((Pi.single a (1 : ℂ) : Point) i)))
        (vertical (Matrix.of (fun e c => (MvPolynomial.C
          (B (Pi.single c (1 : ℂ)) e) : RecordPolynomial)))) =
          horizontal (fun i => MvPolynomial.C ((-B (Pi.single a (1 : ℂ))) i)) := by
    apply Prod.ext
    · funext e
      change (∑ i : Index, (0 : RecordPolynomial) * 0) -
        (∑ i : Index, MvPolynomial.C (B (Pi.single i (1 : ℂ)) e) *
          MvPolynomial.C ((Pi.single a (1 : ℂ) : Point) i)) =
            MvPolynomial.C ((-B (Pi.single a (1 : ℂ))) e)
      simp [Pi.single_apply]
    · funext e c
      change matrixCommutator (0 : Matrix Index Index RecordPolynomial)
          (Matrix.of (fun i j => (MvPolynomial.C (B (Pi.single j (1 : ℂ)) i) : RecordPolynomial))) e c -
        tableCurvature T
          (fun i => MvPolynomial.C ((Pi.single a (1 : ℂ) : Point) i))
          (0 : Index → RecordPolynomial) e c = 0
      rw [beta_comm_apply, beta_table_apply]
      change (∑ i : Index, (0 : RecordPolynomial) * MvPolynomial.C (B (Pi.single c (1 : ℂ)) i)) -
        (∑ i : Index, MvPolynomial.C (B (Pi.single i (1 : ℂ)) e) * 0) -
        (∑ i : Index, ∑ j : Index, MvPolynomial.C ((Pi.single a (1 : ℂ) : Point) i) *
          (0 : RecordPolynomial) * T i j e c) = 0
      simp only [zero_mul, mul_zero, Finset.sum_const_zero, sub_self]
  simp only [embedded_vertical, embedded_horizontal]
  exact h actualT

private theorem beta_VV (N M : Matrix Index Index ℂ) :
    dataBracket actualT (complexEmbedding (vertical N)) (complexEmbedding (vertical M)) =
      complexEmbedding (vertical (matrixCommutator N M)) := by
  have h (T : Index → Index → Matrix Index Index RecordPolynomial) :
      dataBracket T (complexEmbedding (vertical N)) (complexEmbedding (vertical M)) =
        complexEmbedding (vertical (matrixCommutator N M)) := by
    let NR : Matrix Index Index RecordPolynomial :=
      Matrix.of (fun e c => algebraMap ℂ RecordPolynomial (N e c))
    let MR : Matrix Index Index RecordPolynomial :=
      Matrix.of (fun e c => algebraMap ℂ RecordPolynomial (M e c))
    have heN : complexEmbedding (R := RecordPolynomial) (vertical N) = vertical NR := by
      apply Prod.ext
      · funext e
        change algebraMap ℂ RecordPolynomial 0 = 0
        exact map_zero _
      · rfl
    have heM : complexEmbedding (R := RecordPolynomial) (vertical M) = vertical MR := by
      apply Prod.ext
      · funext e
        change algebraMap ℂ RecordPolynomial 0 = 0
        exact map_zero _
      · rfl
    rw [heN, heM]
    apply Prod.ext
    · funext e
      change (∑ i : Index, algebraMap ℂ RecordPolynomial (N e i) * 0) -
        (∑ i : Index, algebraMap ℂ RecordPolynomial (M e i) * 0) =
          algebraMap ℂ RecordPolynomial 0
      simp only [mul_zero, Finset.sum_const_zero, sub_self, map_zero]
    · funext e c
      change matrixCommutator NR MR e c -
        tableCurvature T (0 : Index → RecordPolynomial) 0 e c = _
      rw [beta_comm_apply, beta_table_apply]
      change (∑ i : Index, algebraMap ℂ RecordPolynomial (N e i) *
          algebraMap ℂ RecordPolynomial (M i c)) -
        (∑ i : Index, algebraMap ℂ RecordPolynomial (M e i) *
          algebraMap ℂ RecordPolynomial (N i c)) -
        (∑ i : Index, ∑ j : Index, (0 : RecordPolynomial) * 0 * T i j e c) =
          algebraMap ℂ RecordPolynomial
            ((∑ i : Index, N e i * M i c) - (∑ i : Index, M e i * N i c))
      simp only [zero_mul, Finset.sum_const_zero, sub_zero,
        map_sub, map_sum, map_mul]
  exact h actualT

private theorem anchor_HH (a b : Index) (P : RecordPolynomial) :
    actualDataAnchorR (dataBracket actualT
      (complexEmbedding (horizontal (Pi.single a (1 : ℂ))))
      (complexEmbedding (horizontal (Pi.single b (1 : ℂ))))) P =
      actualrho (horizontal (Pi.single a (1 : ℂ)))
        (actualrho (horizontal (Pi.single b (1 : ℂ))) P) -
      actualrho (horizontal (Pi.single b (1 : ℂ)))
        (actualrho (horizontal (Pi.single a (1 : ℂ))) P) := by
  have ht : (fun c e => (-actualT a b) e c) =
      -(raisedPolynomialCurvature a b) := by
    funext c e
    change -(actualT a b e c) = -raisedPolynomialCurvature a b c e
    rw [actualT_apply]
  have hA : actualDataAnchorR ((0 : Index → RecordPolynomial), -actualT a b) =
      -coefficientVerticalLinear (raisedPolynomialCurvature a b) := by
    change (∑ i : Index, (0 : RecordPolynomial) • HRecord i) +
      coefficientVerticalLinear (fun c e => (-actualT a b) e c) = _
    simp only [zero_smul, Finset.sum_const_zero, zero_add]
    rw [ht, map_neg]
  rw [beta_HH, hA, actualrho_horizontal_basis, actualrho_horizontal_basis]
  change -VRecordCoefficient (raisedPolynomialCurvature a b) P = _
  exact (HRecord_HRecord a b P).symm

private theorem anchor_VH (B : Point →ₗ[ℂ] Point)
    (hB : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (a : Index) (P : RecordPolynomial) :
    actualDataAnchorR (dataBracket actualT
      (complexEmbedding (vertical (LinearMap.toMatrix' B)))
      (complexEmbedding (horizontal (Pi.single a (1 : ℂ))))) P =
      actualrho (vertical (LinearMap.toMatrix' B))
        (actualrho (horizontal (Pi.single a (1 : ℂ))) P) -
      actualrho (horizontal (Pi.single a (1 : ℂ)))
        (actualrho (vertical (LinearMap.toMatrix' B)) P) := by
  rw [beta_VH, actualDataAnchorR_complexEmbedding, rho_horizontal,
    actualrho_vertical, actualrho_horizontal_basis]
  have hBasis : HPoint (Pi.single a (1 : ℂ)) = HRecord a :=
    (rho_horizontal (Pi.single a (1 : ℂ))).symm.trans (actualrho_horizontal_basis a)
  simpa only [hBasis] using (VRecord_HPoint B hB (Pi.single a (1 : ℂ)) P).symm

private theorem anchor_HV (B : Point →ₗ[ℂ] Point)
    (hB : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (a : Index) (P : RecordPolynomial) :
    actualDataAnchorR (dataBracket actualT
      (complexEmbedding (horizontal (Pi.single a (1 : ℂ))))
      (complexEmbedding (vertical (LinearMap.toMatrix' B)))) P =
      actualrho (horizontal (Pi.single a (1 : ℂ)))
        (actualrho (vertical (LinearMap.toMatrix' B)) P) -
      actualrho (vertical (LinearMap.toMatrix' B))
        (actualrho (horizontal (Pi.single a (1 : ℂ))) P) := by
  rw [beta_HV, actualDataAnchorR_complexEmbedding, rho_horizontal,
    actualrho_horizontal_basis, actualrho_vertical]
  have hn : HPoint (-B (Pi.single a (1 : ℂ))) P =
      -HPoint (B (Pi.single a (1 : ℂ))) P := by
    have hd : (∑ i : Index, (-(B (Pi.single a (1 : ℂ)) i)) • HRecord i) =
        -(∑ i : Index, B (Pi.single a (1 : ℂ)) i • HRecord i) := by
      calc
        _ = ∑ i : Index, -(B (Pi.single a (1 : ℂ)) i • HRecord i) := by
          apply Finset.sum_congr rfl
          intro i _hi
          exact _root_.neg_smul (B (Pi.single a (1 : ℂ)) i) (HRecord i)
        _ = _ := Finset.sum_neg_distrib _
    exact congrArg (fun D : Derivation ℂ RecordPolynomial RecordPolynomial => D P) hd
  rw [hn]
  have h := VRecord_HPoint B hB (Pi.single a (1 : ℂ)) P
  have hBasis : HPoint (Pi.single a (1 : ℂ)) = HRecord a :=
    (rho_horizontal (Pi.single a (1 : ℂ))).symm.trans (actualrho_horizontal_basis a)
  rw [hBasis] at h
  linear_combination h

private theorem anchor_VV (B C : Point →ₗ[ℂ] Point)
    (hB : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (hC : ∀ i j : Index,
      (∑ e : Index, C (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, C (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (P : RecordPolynomial) :
    actualDataAnchorR (dataBracket actualT
      (complexEmbedding (vertical (LinearMap.toMatrix' B)))
      (complexEmbedding (vertical (LinearMap.toMatrix' C)))) P =
      actualrho (vertical (LinearMap.toMatrix' B))
        (actualrho (vertical (LinearMap.toMatrix' C)) P) -
      actualrho (vertical (LinearMap.toMatrix' C))
        (actualrho (vertical (LinearMap.toMatrix' B)) P) := by
  rw [beta_VV, actualDataAnchorR_complexEmbedding, rho_vertical_matrix]
  simp only [matrixCommutator, map_sub, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  rw [actualrho_vertical, actualrho_vertical]
  exact (VRecord_VRecord B C hB hC P).symm

/-- The ORIGINAL constant ten labels satisfy the actual anchor bracket,
proved from genuine HH/VH/VV formulas, not an anchor-law premise. -/
theorem actualDataAnchorR_ten_bracket (i j : Fin 10) (P : RecordPolynomial) :
    actualDataAnchorR (dataBracket actualT
      (complexEmbedding (tenBasis i)) (complexEmbedding (tenBasis j))) P =
      actualrho (tenBasis i) (actualrho (tenBasis j) P) -
        actualrho (tenBasis j) (actualrho (tenBasis i) P) := by
  obtain ⟨x, rfl⟩ := tenSlotEquiv.surjective i
  obtain ⟨y, rfl⟩ := tenSlotEquiv.surjective j
  cases x with
  | inl a =>
      cases y with
      | inl b => simpa only [tenBasis_horizontal] using (anchor_HH a b P)
      | inr s =>
          simpa only [tenBasis_horizontal, tenBasis_vertical,
            LinearMap.toMatrix'_toLin'] using
            (anchor_HV (Matrix.toLin' (etaBasisR (R := ℂ) s))
              (tenBasis_vertical_hSkew s) a P)
  | inr s =>
      cases y with
      | inl a =>
          simpa only [tenBasis_horizontal, tenBasis_vertical,
            LinearMap.toMatrix'_toLin'] using
            (anchor_VH (Matrix.toLin' (etaBasisR (R := ℂ) s))
              (tenBasis_vertical_hSkew s) a P)
      | inr t =>
          simpa only [tenBasis_vertical, LinearMap.toMatrix'_toLin'] using
            (anchor_VV (Matrix.toLin' (etaBasisR (R := ℂ) s))
              (Matrix.toLin' (etaBasisR (R := ℂ) t))
              (tenBasis_vertical_hSkew s) (tenBasis_vertical_hSkew t) P)

private theorem own_inner_expansion (i j : Fin 10) :
    dataBracket actualT (complexEmbedding (tenBasis i)) (complexEmbedding (tenBasis j)) =
      ∑ k : Fin 10, actualCoefficient i j k • complexEmbedding (tenBasis k) := by
  let p : CoefficientData RecordPolynomial :=
    dataBracket actualT (complexEmbedding (tenBasis i)) (complexEmbedding (tenBasis j))
  have hs : p = ∑ k : Fin 10,
      actualCoefficient i j k • tenBasisR (R := RecordPolynomial) k :=
    ten_span p.1 p.2 (inner_tenBasis_etaSkewR i j)
  calc
    _ = ∑ k : Fin 10, actualCoefficient i j k • tenBasisR (R := RecordPolynomial) k := hs
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _hk
      rw [tenBasisR_algebraMap]
      rfl

/-- The SAME actualCoefficient controls the actual derivation commutator.
No second collection of structure coefficients is selected. -/
theorem actualCoefficient_anchor (i j : Fin 10) (P : RecordPolynomial) :
    actualrho (tenBasis i) (actualrho (tenBasis j) P) -
        actualrho (tenBasis j) (actualrho (tenBasis i) P) =
      ∑ k : Fin 10, actualCoefficient i j k * actualrho (tenBasis k) P := by
  rw [← actualDataAnchorR_ten_bracket i j P, own_inner_expansion]
  simp only [map_sum, map_smul, actualDataAnchorR_complexEmbedding,
    _root_.sum_apply, Derivation.smul_apply, smul_eq_mul]

end ProjectiveTwistorEinsteinGerms.OriginalActualTenAnchorBracketR1

end
