module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalActualTenAnchorBracket

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalPaperLieDerivations

open FixedTangent PlaneWaves Spinor HighestCurvature OrderZeroCurvature TensorCurvature FiniteCurvature
open OriginalRecordHorizontal OriginalRecordVertical OriginalRecordHorizontalIntertwining
open OriginalRecordPointHorizontal OriginalHorizontalLowerPolynomial
open OriginalRecordVerticalIntertwining OriginalRecordRankZeroCurvature
open OriginalRecordHorizontalBracket OriginalRecordPointBrackets OriginalRecordVerticalBrackets
open ActualOriginalCompletionExistenceUniqueness ActualSpinVerticalFrameReadout
open OriginalRecordLowOrderCurvatureBianchi OriginalIndexSpinTenCoefficientBasisR1
open OriginalActualDataJacobiR1 OriginalActualCoefficientJacobiR1 OriginalActualTenAnchorBracketR1
open scoped BigOperators

/-- The ORIGINAL constant metric-skew condition,with its original matrix convention. -/
def EtaSkewFrame (B : Point →ₗ[ℂ] Point) : Prop := ∀ i j : Index,
  (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
    (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0

/-- Actual ordered completion and actual computed polynomial,on ALL independent
complex lists. Existence/consistency/polynomiality are conclusions. -/
def CompletionLaw : Prop := ∀ (U : FreeLists ℂ) (Λ : ℂ),
  (∃! Φ : TensorCurvature.Family, (∀ r, NativeAtOrder r Λ Φ) ∧
    ∀ r, sourceProjection r Λ (rawOfFamily Φ) = U r) ∧
  ((∀ r, NativeAtOrder r Λ (candidateFamily U Λ)) ∧
    ∀ r, sourceProjection r Λ (rawOfFamily (candidateFamily U Λ)) = U r) ∧
  ∀ r, components (candidateFamily U Λ r) = evaluatePolynomialJet U Λ (polynomialCandidate r)

theorem completion_law : CompletionLaw := fun U Λ =>
  ⟨existsUnique_original_native_completion U Λ,candidate_all_orders U Λ,candidate_components_polynomial U Λ⟩

/-- Literal Ha on free generators and completion,with the original coefficient-one
highest insertion and actual strict lower-ring descent of Q. -/
def HorizontalLaw : Prop := ∀ a : Point,
  HPoint a cosmologicalVariable = 0 ∧
  (∀ (r : ℕ) (q : ProjectionRow r),
    HPoint a (originalRecordVariable r q) = leadingPoint a r q + QPoint a r q ∧
    ∀ (U : FreeLists ℂ) (Λ : ℂ), recordEvaluation U Λ (leadingPoint a r q) =
      coefficientMap r (prePoint a r (ofInputs (U (r+1)).1 (U (r+1)).2))
        (.inr (.inr (.inr (.inr q))))) ∧
  (∀ (r : ℕ) (q : ProjectionRow r),
    QPoint a r q = MvPolynomial.rename (lowerEmbedding r) (lowerQPoint a r q) ∧
    (∀ q₀ : ProjectionRow 0, QPoint a 0 q₀ = 0) ∧
    ∀ (U V : FreeLists ℂ) (Λ : ℂ), (∀ j, j < r → U j = V j) →
      recordEvaluation U Λ (QPoint a r q) = recordEvaluation V Λ (QPoint a r q)) ∧
  ∀ (r : ℕ) (v : Fin r → Index) (b c d e : Index),
    HPoint a (polynomialCandidate r v b c d e) =
      prePoint a r (polynomialCandidate (r+1)) v b c d e

theorem horizontal_law : HorizontalLaw := by
  intro a
  refine ⟨(HPoint_laws a).1,HPoint_generator a,?_,?_⟩
  · intro r q
    have h := QPoint_properties a r q
    exact ⟨h.1,h.2.2.1,h.2.2.2.1⟩
  · intro r v b c d e
    exact ((HPoint_laws a).2.2.2.2 r v b c d e).1

/-- Positive insertion in ALL r+4 slots,including every derivative slot. -/
def VerticalLaw : Prop := ∀ B : Point →ₗ[ℂ] Point, EtaSkewFrame B →
  VRecord B cosmologicalVariable = 0 ∧ ∀ r,
    (fun v a b c d => VRecord B (polynomialCandidate r v a b c d)) =
      positiveJetAction B r (polynomialCandidate r)

theorem vertical_law : VerticalLaw := fun B hB =>
  ⟨VRecord_cosmologicalVariable B,VRecord_polynomialCandidate B hB⟩

/-- HH uses the SAME full polynomial curvature,including independent Lambda. -/
def BracketLaw : Prop := ∀ (a b : Point) (B C : Point →ₗ[ℂ] Point),
  EtaSkewFrame B → EtaSkewFrame C → ∀ P : RecordPolynomial,
  (HPoint a (HPoint b P) - HPoint b (HPoint a P) =
    -VRecordCoefficient (pointRaisedPolynomialCurvature a b) P) ∧
  (VRecord B (HPoint a P) - HPoint a (VRecord B P) = HPoint (B a) P) ∧
  (VRecord B (VRecord C P) - VRecord C (VRecord B P) = VRecord (B.comp C-C.comp B) P)

theorem bracket_law : BracketLaw := fun a b B C hB hC P =>
  ⟨HPoint_HPoint a b P,VRecord_HPoint B hB a P,VRecord_VRecord B C hB hC P⟩

/-- Both polynomial Point readout and ALL-independent-input Weyl/Lambda readout
retain the paper's ORIGINAL raised index and inverse component conversion. -/
def CurvatureReadoutLaw : Prop :=
  (∀ (a b : Point) (c e : Index),
    pointRaisedPolynomialCurvature a b c e = pointRaisedWeylPolynomial a b c e +
      cosmologicalVariable * MvPolynomial.C ((1/3 : ℂ) *
        (a e*(∑ j : Index, b j*metric j c) - b e*(∑ i : Index, a i*metric i c)))) ∧
  ∀ (U : FreeLists ℂ) (Λ : ℂ) (a b c e : Index),
    recordEvaluation U Λ (raisedPolynomialCurvature a b c e) =
      (∑ d : Index, metricInverse e d *
        weyl (plusZeroLinearEquiv ℂ (U 0).1) (minusZeroLinearEquiv ℂ (U 0).2) a b c d) +
      (Λ/3)*((if e=a then 1 else 0)*metric b c - (if e=b then 1 else 0)*metric a c)

theorem curvature_readout_law : CurvatureReadoutLaw :=
  ⟨pointRaisedPolynomialCurvature_eq_paper,evaluate_raisedPolynomialCurvature_eq_paper⟩

def BianchiLaw : Prop :=
  (∀ a b c e : Index, raisedPolynomialCurvature b c a e + raisedPolynomialCurvature c a b e +
    raisedPolynomialCurvature a b c e = 0) ∧
  ∀ a b c d e : Index,
    HRecord a (raisedPolynomialCurvature b c d e) +
      HRecord b (raisedPolynomialCurvature c a d e) +
      HRecord c (raisedPolynomialCurvature a b d e) = 0

theorem bianchi_law : BianchiLaw := ⟨raised_zero_first_bianchi,HRecord_raised_curvature_bianchi⟩

/-- The actual coefficient Jacobi identity AND actual anchor use ONE and the
SAME computed structure coefficients. Neither law is an input premise. -/
def CoefficientLieLaw : Prop :=
  (∀ n l m k : Fin 10,
    actualrho (tenBasis n) (actualCoefficient l m k) +
      actualrho (tenBasis l) (actualCoefficient m n k) +
      actualrho (tenBasis m) (actualCoefficient n l k) +
      ∑ q : Fin 10, (actualCoefficient l m q*actualCoefficient n q k +
        actualCoefficient m n q*actualCoefficient l q k +
        actualCoefficient n l q*actualCoefficient m q k) = 0) ∧
  ∀ (i j : Fin 10) (P : RecordPolynomial),
    actualrho (tenBasis i) (actualrho (tenBasis j) P) -
      actualrho (tenBasis j) (actualrho (tenBasis i) P) =
      ∑ k : Fin 10, actualCoefficient i j k * actualrho (tenBasis k) P

theorem coefficient_lie_law : CoefficientLieLaw := ⟨paper_coefficient_Jacobi,actualCoefficient_anchor⟩

/-- The original polynomial part of Lemma3.2,with every displayed derivation
law and actual curvature/coefficient connections. Formal normal-metric uniqueness
and the final full-paper gates are NOT asserted by this polynomial endpoint. -/
theorem original_polynomial_derivations :
    CompletionLaw ∧ HorizontalLaw ∧ VerticalLaw ∧ BracketLaw ∧ CurvatureReadoutLaw ∧
      BianchiLaw ∧ CoefficientLieLaw :=
  ⟨completion_law,horizontal_law,vertical_law,bracket_law,curvature_readout_law,
    bianchi_law,coefficient_lie_law⟩

end ProjectiveTwistorEinsteinGerms.OriginalPaperLieDerivations
