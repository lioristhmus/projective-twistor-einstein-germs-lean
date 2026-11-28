module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalPolynomialInvolution
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalHorizontalQSpinCovariance

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalInvolution

open FixedTangent PlaneWaves Spinor HighestCurvature FiniteCurvature OrderZeroCurvature
open OriginalGroupedInvolution OriginalPolynomialInvolution OriginalLorentzInputKappa
open OriginalRecordPointHorizontal OriginalHorizontalQSpinCovariance
open OriginalRecordPolynomialIdentities OriginalCandidateLorentzEquivariance
open scoped BigOperators ComplexConjugate

/-- Conjugate every original ordered component and swap the two spin coordinates
inside each slot;the derivative and curvature slot order is unchanged. -/
def jetKappa (r : ℕ) (J : Jet r) : Jet r := fun v a b c d =>
  conj (J (fun i => (v i).swap) a.swap b.swap c.swap d.swap)

def arrayConj {r : ℕ} (T : HighestSpinor.Array r) : HighestSpinor.Array r :=
  fun u p => conj (T u p)

private theorem epsilonUpper_conj (a b : SpinIndex) : conj (epsilonUpper a b) =
    epsilonUpper a b := by
  fin_cases a <;> fin_cases b <;> norm_num [epsilonUpper,epsilonLower]

theorem readPlus_kappa (T : Tensor) (a b c d : SpinIndex) :
    readPlus (fun e f g h => conj (T e.swap f.swap g.swap h.swap)) a b c d =
      conj (readMinus T a b c d) := by
  dsimp only [readPlus,readMinus,Prod.swap]
  simp only [map_neg,map_div₀,map_one,map_ofNat,map_mul,map_sum,epsilonUpper_conj]

theorem readMinus_kappa (T : Tensor) (a b c d : SpinIndex) :
    readMinus (fun e f g h => conj (T e.swap f.swap g.swap h.swap)) a b c d =
      conj (readPlus T a b c d) := by
  dsimp only [readPlus,readMinus,Prod.swap]
  simp only [map_neg,map_div₀,map_one,map_ofNat,map_mul,map_sum,epsilonUpper_conj]

theorem plusArray_kappa (r : ℕ) (J : Jet r) :
    plusArray (jetKappa r J) = arrayConj (minusArray J) := by
  funext u p
  exact readPlus_kappa (J (fun i => (p i,u (.inl i)))) _ _ _ _

theorem minusArray_kappa (r : ℕ) (J : Jet r) :
    minusArray (jetKappa r J) = arrayConj (plusArray J) := by
  funext u p
  exact readMinus_kappa (J (fun i => (u (.inl i),p i))) _ _ _ _

theorem average_conj {r : ℕ} (T : HighestSpinor.Array r) :
    HighestSpinor.average (arrayConj T) = arrayConj (HighestSpinor.average T) := by
  funext u p
  simp only [HighestSpinor.average,arrayConj,map_mul,map_inv₀,map_natCast,map_sum]

theorem plusProjection_component (r : ℕ) (T : HighestSpinor.Array r)
    (a : Fin ((r+4)+1)) (b : Fin (r+1)) :
    mixedComponent ℂ (r+4) r a b (HighestSpinor.plusProjection T) =
      HighestSpinor.record (HighestSpinor.average T) (a,b) :=
  mixedComponent_inverse ℂ (r+4) r _ a b

theorem minusProjection_component (r : ℕ) (T : HighestSpinor.Array r)
    (a : Fin ((r+4)+1)) (b : Fin (r+1)) :
    mixedComponent ℂ r (r+4) b a (HighestSpinor.minusProjection T) =
      HighestSpinor.record (HighestSpinor.average T) (a,b) := by
  simp only [HighestSpinor.minusProjection,TensorProduct.comm_symm,mixedComponent_comm,
    plusProjection_component]

/-- Every Jet,with the original epsilon contraction and normalized factorial average. -/
theorem plusInput_kappa_component (r : ℕ) (J : Jet r)
    (a : Fin ((r+4)+1)) (b : Fin (r+1)) :
    mixedComponent ℂ (r+4) r a b (plusInput (jetKappa r J)) =
      conj (mixedComponent ℂ r (r+4) b a (minusInput J)) := by
  rw [plusInput,plusProjection_component,plusArray_kappa,average_conj,
    minusInput,minusProjection_component]
  rfl

theorem minusInput_kappa_component (r : ℕ) (J : Jet r)
    (a : Fin ((r+4)+1)) (b : Fin (r+1)) :
    mixedComponent ℂ r (r+4) b a (minusInput (jetKappa r J)) =
      conj (mixedComponent ℂ (r+4) r a b (plusInput J)) := by
  rw [minusInput,minusProjection_component,minusArray_kappa,average_conj,
    plusInput,plusProjection_component]
  rfl

theorem plusInput_kappa (r : ℕ) (J : Jet r) :
    plusInput (jetKappa r J) = mixedKappa r (r+4) (minusInput J) := by
  apply mixedComponent_ext ℂ
  intro a b
  rw [mixedKappa_component]
  exact plusInput_kappa_component r J a b

theorem minusInput_kappa (r : ℕ) (J : Jet r) :
    minusInput (jetKappa r J) = mixedKappa (r+4) r (plusInput J) := by
  apply mixedComponent_ext ℂ
  intro b a
  rw [mixedKappa_component]
  exact minusInput_kappa_component r J a b

theorem prePoint_kappa (a : Point) (r : ℕ) (J : Jet (r+1)) :
    prePoint (LorentzWavePair.sigma a) r (jetKappa (r+1) J) =
      jetKappa r (prePoint a r J) := by
  funext v b c d e
  have hc (h : Index) : (fun i : Fin (r+1) =>
      ((Fin.cons h v : Fin (r+1) → Index) i).swap) =
      Fin.cons h.swap (fun i => (v i).swap) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  change (∑ i : Index,conj (a i.swap) *
      conj (J (fun k : Fin (r+1) => ((Fin.cons i v : Fin (r+1) → Index) k).swap)
        b.swap c.swap d.swap e.swap)) =
    conj (∑ i : Index,a i * J (Fin.cons i (fun k => (v k).swap))
      b.swap c.swap d.swap e.swap)
  simp_rw [hc]
  rw [map_sum]
  simp_rw [map_mul]
  exact Fintype.sum_equiv (Equiv.prodComm SpinIndex SpinIndex) _ _ (fun _ => rfl)

theorem candidateJet_as_kappa (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    candidateJet (listsKappa U) (conj Λ) r = jetKappa r (candidateJet U Λ r) := by
  funext v a b c d
  exact candidateJet_kappa U Λ r v a b c d

theorem prePoint_candidate_kappa (a : Point) (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    prePoint (LorentzWavePair.sigma a) r (candidateJet (listsKappa U) (conj Λ) (r+1)) =
      jetKappa r (prePoint a r (candidateJet U Λ (r+1))) := by
  rw [candidateJet_as_kappa,prePoint_kappa]

theorem horizontalValue_kappa_plus (a : Point) (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (k : Fin ((r+4)+1) × Fin (r+1)) :
    mixedComponent ℂ (r+4) r k.1 k.2
        (horizontalValue (LorentzWavePair.sigma a) (listsKappa U) (conj Λ) r).1 =
      conj (mixedComponent ℂ r (r+4) k.2 k.1 (horizontalValue a U Λ r).2) := by
  change mixedComponent ℂ (r+4) r k.1 k.2 (plusInput (prePoint _ r _)) = _
  rw [prePoint_candidate_kappa]
  exact plusInput_kappa_component r _ k.1 k.2

theorem horizontalValue_kappa_minus (a : Point) (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (k : Fin ((r+4)+1) × Fin (r+1)) :
    mixedComponent ℂ r (r+4) k.2 k.1
        (horizontalValue (LorentzWavePair.sigma a) (listsKappa U) (conj Λ) r).2 =
      conj (mixedComponent ℂ (r+4) r k.1 k.2 (horizontalValue a U Λ r).1) := by
  change mixedComponent ℂ r (r+4) k.2 k.1 (minusInput (prePoint _ r _)) = _
  rw [prePoint_candidate_kappa]
  exact minusInput_kappa_component r _ k.1 k.2

theorem HPoint_generator_kappa (a : Point) (U : FreeLists ℂ) (Λ : ℂ)
    (x : RecordVariable) :
    recordEvaluation (listsKappa U) (conj Λ)
        (HPoint (LorentzWavePair.sigma a) (MvPolynomial.X x)) =
      conj (recordEvaluation U Λ (HPoint a (MvPolynomial.X (recordKappa x)))) := by
  rcases x with z | ⟨r,t,k⟩
  · cases z
    change recordEvaluation _ _ (HPoint _ cosmologicalVariable) =
      conj (recordEvaluation _ _ (HPoint _ cosmologicalVariable))
    simp only [HPoint,_root_.sum_apply,Derivation.smul_apply,
      OriginalRecordHorizontal.HRecord_cosmologicalVariable,smul_zero,
      Finset.sum_const_zero,map_zero]
  · fin_cases t
    · change recordEvaluation _ _ (HPoint _ (originalRecordVariable r (0,k))) =
        conj (recordEvaluation _ _ (HPoint _ (originalRecordVariable r (1,k))))
      rw [← horizontalValue_plus_component,← horizontalValue_minus_component]
      exact horizontalValue_kappa_plus a U Λ r k
    · change recordEvaluation _ _ (HPoint _ (originalRecordVariable r (1,k))) =
        conj (recordEvaluation _ _ (HPoint _ (originalRecordVariable r (0,k))))
      rw [← horizontalValue_minus_component,← horizontalValue_plus_component]
      exact horizontalValue_kappa_minus a U Λ r k

theorem polynomialKappa_HPoint_X (a : Point) (x : RecordVariable) :
    polynomialKappa (HPoint a (MvPolynomial.X x)) =
      HPoint (LorentzWavePair.sigma a) (polynomialKappa (MvPolynomial.X x)) := by
  apply recordEvaluation_ext
  intro U Λ
  have he : recordEvaluation U Λ (polynomialKappa (HPoint a (MvPolynomial.X x))) =
      conj (recordEvaluation (listsKappa U) (conj Λ) (HPoint a (MvPolynomial.X x))) := by
    have h := congrArg conj (recordEvaluation_kappa U Λ (HPoint a (MvPolynomial.X x)))
    simpa only [starRingEnd_self_apply] using h.symm
  have h := HPoint_generator_kappa a (listsKappa U) (conj Λ) (recordKappa x)
  simp only [listsKappa_involutive U,starRingEnd_self_apply,recordKappa_involutive x] at h
  rw [polynomialKappa_X]
  exact he.trans h.symm

/-- Entire ORIGINAL polynomial algebra and generator;no reality or solution hypothesis. -/
theorem polynomialKappa_HPoint (a : Point) (P : RecordPolynomial) :
    polynomialKappa (HPoint a P) =
      HPoint (LorentzWavePair.sigma a) (polynomialKappa P) := by
  refine MvPolynomial.induction_on
    (motive := fun p : RecordPolynomial => polynomialKappa (HPoint a p) =
      HPoint (LorentzWavePair.sigma a) (polynomialKappa p)) P ?_ ?_ ?_
  · intro c
    have h : HPoint a (MvPolynomial.C c) = 0 := (HPoint a).map_algebraMap c
    have h' : HPoint (LorentzWavePair.sigma a) (MvPolynomial.C (conj c)) = 0 :=
      (HPoint (LorentzWavePair.sigma a)).map_algebraMap (conj c)
    rw [h,map_zero,polynomialKappa_C,h']
  · intro p q hp hq
    simp only [map_add,hp,hq]
  · intro p x hp
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,hp,
      polynomialKappa_HPoint_X,polynomialKappa_X]

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalInvolution
