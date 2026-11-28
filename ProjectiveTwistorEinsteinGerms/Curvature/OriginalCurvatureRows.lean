module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualQUpperPolynomial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalUpperRowsTensorBridge

open FixedTangent Spinor FiniteCurvature ActualQUpperPolynomial

def plusRows (r : ℕ) (P : QRow r → ℂ) (h : Index) : FreePlus ℂ r :=
  (mixedRecordLinearEquiv ℂ (r + 4) r).symm (fun k => P (h, ((0 : Fin 2), k)))

def minusRows (r : ℕ) (P : QRow r → ℂ) (h : Index) : FreeMinus ℂ r :=
  (mixedRecordLinearEquiv ℂ r (r + 4)).symm (fun k => P (h, ((1 : Fin 2), (k.2, k.1))))

end ProjectiveTwistorEinsteinGerms.OriginalUpperRowsTensorBridge

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalQRecursion

open FixedTangent Spinor FiniteCurvature HighestCurvature ActualQUpperPolynomial
open OriginalRecordPolynomialIdentities OriginalRecordHorizontal OriginalHorizontalHighestInsertion
open OriginalRecordHorizontalBracket OriginalUpperRowsTensorBridge
open scoped BigOperators

def fullRaisedCurvature (U : FreeLists ℂ) (Λ : ℂ) (a b c e : Index) : ℂ :=
  recordEvaluation U Λ (raisedPolynomialCurvature a b c e)

theorem fullRaisedCurvature_actual (U : FreeLists ℂ) (Λ : ℂ) (a b c e : Index) :
    fullRaisedCurvature U Λ a b c e =
      ∑ d : Index, FixedTangent.metricInverse e d *
        candidateJet U Λ 0 (fun i : Fin 0 => Fin.elim0 i) a b c d := by
  unfold fullRaisedCurvature raisedPolynomialCurvature
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_mul]
  have hc : recordEvaluation U Λ (MvPolynomial.C (FixedTangent.metricInverse e d)) =
      FixedTangent.metricInverse e d := by
    simp [recordEvaluation]
  rw [hc]
  exact congrArg (fun z : ℂ => FixedTangent.metricInverse e d * z)
    (congrFun (congrFun (congrFun (congrFun (congrFun
      (evaluate_polynomialCandidate U Λ 0) (fun i : Fin 0 => Fin.elim0 i)) a) b) c) d)

/-- Literal action on the r ordered derivative slots and all four curvature
positions, before the unchanged spinor projection is taken. -/
def fullCurvatureAction (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a b : Index) : Jet r :=
  fun v c d e f =>
    (∑ i : Fin r, ∑ s : Index, fullRaisedCurvature U Λ a b (v i) s *
      candidateJet U Λ r (Function.update v i s) c d e f) +
    ∑ k : Fin 4, ∑ s : Index, fullRaisedCurvature U Λ a b (![c, d, e, f] k) s *
      candidateJet U Λ r v ((Function.update ![c, d, e, f] k s) 0)
        ((Function.update ![c, d, e, f] k s) 1)
        ((Function.update ![c, d, e, f] k s) 2)
        ((Function.update ![c, d, e, f] k s) 3)

/-- These are the original K definitions, separated from Spencer inversion. -/
def KRows (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a : Index) (q : QRow r) : ℂ :=
  recordEvaluation U Λ
    (VRecordCoefficient (raisedPolynomialCurvature a q.1) (originalRecordVariable r q.2))

def Kplus (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a : Index) : Index → FreePlus ℂ r :=
  plusRows r (KRows U Λ r a)

def Kminus (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a : Index) : Index → FreeMinus ℂ r :=
  minusRows r (KRows U Λ r a)

theorem KRows_all_slots (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a b : Index)
    (q : ProjectionRow r) :
    KRows U Λ r a (b, q) = coefficientMap r (fullCurvatureAction U Λ r a b)
      (.inr (.inr (.inr (.inr q)))) := by
  unfold KRows
  simp only [VRecordCoefficient, originalRecordVariable, MvPolynomial.mkDerivation_X]
  rw [evaluate_coefficientMapPolynomial]
  apply congrArg (fun J : Jet r => coefficientMap r J (.inr (.inr (.inr (.inr q)))))
  funext v c d e f
  simp only [fullCurvatureAction, ← evaluate_polynomialCandidate U Λ r, evaluatePolynomialJet,
    positiveCoefficientAction, map_add, map_sum, map_mul, fullRaisedCurvature]

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalQRecursion
end
