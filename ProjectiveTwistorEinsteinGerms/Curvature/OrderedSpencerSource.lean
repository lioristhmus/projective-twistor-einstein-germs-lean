module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedCandidateWeight
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedSpencerLinear

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedSpencerSource

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OrderedCandidateWords OrderedCandidateWeight OrderedSpencerLinear
open OriginalRecordPolynomialIdentities OriginalRecordHorizontal OriginalHorizontalHighestInsertion
open OriginalRecordHorizontalBracket OriginalCandidateWeightedHomogeneity
open scoped BigOperators

theorem candidate_value (r : ℕ) (v : Fin r → Index) (a b c d : Index) :
    evaluate MvPolynomial.X (candidateWord r v a b c d) = polynomialCandidate r v a b c d :=
  congrFun (congrFun (congrFun (congrFun (congrFun (aggregate_candidate r) v) a) b) c) d

def raisedWord (a b c e : Index) : RecordWords :=
  finiteSum (fun d : Index => scale (metricInverse e d)
    (candidateWord 0 (Fin.elim0 : Fin 0 → Index) a b c d))

theorem aggregate_raised (a b c e : Index) :
    evaluate MvPolynomial.X (raisedWord a b c e) = raisedPolynomialCurvature a b c e := by
  unfold raisedWord raisedPolynomialCurvature
  rw [evaluate_finiteSum]
  apply Finset.sum_congr rfl
  intro d _
  rw [evaluate_scale, candidate_value]
  exact MvPolynomial.C_mul'.symm

/-- Literal positive action in all r derivative positions and all four
curvature positions. The rank-zero factor includes the SAME independent Lambda. -/
def actionWord (r : ℕ) (a b : Index) : JetWords r := fun v c d e f =>
  finiteSum (fun i : Fin r => finiteSum (fun s : Index =>
    multiply (raisedWord a b (v i) s) (candidateWord r (Function.update v i s) c d e f))) ++
  finiteSum (fun k : Fin 4 => finiteSum (fun s : Index =>
    multiply (raisedWord a b (![c, d, e, f] k) s)
      (candidateWord r v ((Function.update ![c, d, e, f] k s) 0)
        ((Function.update ![c, d, e, f] k s) 1)
        ((Function.update ![c, d, e, f] k s) 2)
        ((Function.update ![c, d, e, f] k s) 3))))

theorem aggregate_action (r : ℕ) (a b : Index) :
    aggregateJet (actionWord r a b) =
      positiveCoefficientAction (raisedPolynomialCurvature a b) r (polynomialCandidate r) := by
  funext v c d e f
  simp only [aggregateJet, actionWord, aggregate, evaluate_append, evaluate_finiteSum,
    evaluate_multiply, aggregate_raised, candidate_value, positiveCoefficientAction]

def KWord (a b : Index) (r : ℕ) (q : ProjectionRow r) : RecordWords :=
  coefficientWord r (actionWord r a b) (.inr (.inr (.inr (.inr q))))

theorem aggregate_K (a b : Index) (r : ℕ) (q : ProjectionRow r) :
    aggregate (KWord a b r q) =
      VRecordCoefficient (raisedPolynomialCurvature a b) (originalRecordVariable r q) := by
  unfold KWord
  rw [aggregate_coefficient, aggregate_action]
  simp only [VRecordCoefficient, originalRecordVariable, MvPolynomial.mkDerivation_X]

def HQWord (a b : Index) (r : ℕ) (q : ProjectionRow r) : RecordWords :=
  horizontalWord a (QWord b r q)

theorem aggregate_HQ (a b : Index) (r : ℕ) (q : ProjectionRow r) :
    aggregate (HQWord a b r q) = HRecord a (QRecord b r q) := by
  unfold HQWord
  rw [aggregate_horizontal, aggregate_Q]

theorem raised_weight (a b c e : Index) :
    Homogeneous recordWeight 2 (raisedWord a b c e) :=
  homogeneous_finiteSum _ (fun d => homogeneous_scale _ (candidate_weight 0 _ a b c d))

theorem action_weight (r : ℕ) (a b : Index) (v : Fin r → Index) (c d e f : Index) :
    Homogeneous recordWeight (r + 4) (actionWord r a b v c d e f) := by
  have hprod (x y : Index) (w : Fin r → Index) (i j k l : Index) :
      Homogeneous recordWeight (r + 4)
        (multiply (raisedWord a b x y) (candidateWord r w i j k l)) := by
    have h := homogeneous_multiply (raised_weight a b x y) (candidate_weight r w i j k l)
    have he : 2 + (r + 2) = r + 4 := by omega
    rwa [he] at h
  apply homogeneous_append
  · exact homogeneous_finiteSum _ (fun i => homogeneous_finiteSum _ (fun s => hprod _ _ _ _ _ _ _))
  · exact homogeneous_finiteSum _ (fun k => homogeneous_finiteSum _ (fun s => hprod _ _ _ _ _ _ _))

theorem K_weight (a b : Index) (r : ℕ) (q : ProjectionRow r) :
    Homogeneous recordWeight (r + 4) (KWord a b r q) :=
  coefficient_weight r (r + 4) _ (action_weight r a b) _

theorem HQ_weight (a b : Index) (r : ℕ) (q : ProjectionRow r) :
    Homogeneous recordWeight (r + 4) (HQWord a b r q) := by
  have h := horizontal_weight a (Q_weight b r q)
  have he : r + 3 + 1 = r + 4 := by omega
  rw [he] at h
  exact h

def plusSource (r : ℕ) (s : SourceCoordinates (r + 4) r) : RecordWords :=
  subtract (HQWord s.2.1 s.1 r ((0 : Fin 2), s.2.2))
    (KWord s.1 s.2.1 r ((0 : Fin 2), s.2.2))

/-- Negative chirality keeps the original projection-row count swap. -/
def minusSource (r : ℕ) (s : SourceCoordinates r (r + 4)) : RecordWords :=
  subtract (HQWord s.2.1 s.1 r ((1 : Fin 2), (s.2.2.2, s.2.2.1)))
    (KWord s.1 s.2.1 r ((1 : Fin 2), (s.2.2.2, s.2.2.1)))

def plusStep (r : ℕ) : OutputCoordinates (r + 4 + 1) (r + 1) → RecordWords :=
  spencerWords (r + 4) r (plusSource r)

def minusStep (r : ℕ) : OutputCoordinates (r + 1) (r + 4 + 1) → RecordWords :=
  spencerWords r (r + 4) (minusSource r)

theorem plusStep_weight (r : ℕ) (s : OutputCoordinates (r + 4 + 1) (r + 1)) :
    Homogeneous recordWeight (r + 4) (plusStep r s) :=
  homogeneous_spencerWords _ _ _ _ _
    (fun _ => homogeneous_subtract (HQ_weight _ _ r _) (K_weight _ _ r _)) s

theorem minusStep_weight (r : ℕ) (s : OutputCoordinates (r + 1) (r + 4 + 1)) :
    Homogeneous recordWeight (r + 4) (minusStep r s) :=
  homogeneous_spencerWords _ _ _ _ _
    (fun _ => homogeneous_subtract (HQ_weight _ _ r _) (K_weight _ _ r _)) s

end ProjectiveTwistorEinsteinGerms.OrderedSpencerSource
end
