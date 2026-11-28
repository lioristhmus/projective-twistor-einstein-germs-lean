module

public import ProjectiveTwistorEinsteinGerms.Curvature.SameMetricRealPrefixSpinCandidate

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalComplexSpinCandidate

open FixedTangent Spinor FullSpinGroup TensorCurvature HighestCurvature FiniteCurvature
open SameMetricRealPrefixSpinCandidate FiniteSpinOriginalSourceProjection
open FiniteSpinArbitraryCurvatureReadout
open scoped BigOperators

/-- Coordinate conjugation of the actual mixed action;the native negative order is separate. -/
def recordAction (g : Spin) (n m : ℕ) :
    ((Fin (n+1) × Fin (m+1)) → ℂ) →ₗ[ℂ] ((Fin (n+1) × Fin (m+1)) → ℂ) :=
  (mixedRecordLinearEquiv ℂ n m).toLinearMap.comp
    ((FiniteSpinCovariantAction.active g n m).comp
      (mixedRecordLinearEquiv ℂ n m).symm.toLinearMap)

theorem recordAction_apply (g : Spin) (n m : ℕ) (U : MixedInput ℂ n m) :
    recordAction g n m (mixedRecordLinearEquiv ℂ n m U) =
      mixedRecordLinearEquiv ℂ n m (FiniteSpinCovariantAction.active g n m U) := by
  simp only [recordAction,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

theorem linear_coordinates {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (z : ι → ℂ) (k : κ) :
    L z k = ∑ i : ι, z i * L (Pi.single i (1 : ℂ)) k := by
  have hz : (∑ i : ι, z i • Pi.single i (1 : ℂ)) = z := by
    ext i
    simp [Pi.single_apply]
  calc
    L z k = L (∑ i : ι, z i • Pi.single i (1 : ℂ)) k := by rw [hz]
    _ = _ := by
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem recordAction_coordinates (g : Spin) (n m : ℕ) (U : MixedInput ℂ n m)
    (k : Fin (n+1) × Fin (m+1)) :
    mixedComponent ℂ n m k.1 k.2 (FiniteSpinCovariantAction.active g n m U) =
      ∑ j : Fin (n+1) × Fin (m+1), mixedComponent ℂ n m j.1 j.2 U *
        recordAction g n m (Pi.single j (1 : ℂ)) k := by
  have h := linear_coordinates (recordAction g n m) (mixedRecordLinearEquiv ℂ n m U) k
  rw [recordAction_apply] at h
  have hc (V : MixedInput ℂ n m) (j : Fin (n+1) × Fin (m+1)) :
      mixedRecordLinearEquiv ℂ n m V j = mixedComponent ℂ n m j.1 j.2 V := by
    rcases j with ⟨a,b⟩
    exact mixedRecordLinearEquiv_apply ℂ n m V a b
  simpa only [hc] using h

/-- Fixed COMPLEX Spin entries are constants;Lambda is the SAME variable.
Negative variables are read in their original reversed native factor order. -/
def spinVariable (g : Spin) (N : ℕ) : PrefixVariable N → PrefixPolynomial N
  | .inl _ => MvPolynomial.X (.inl ())
  | .inr ⟨r,t,k⟩ => if t != 0 then
      ∑ j : Fin (r.val+1) × Fin ((r.val+4)+1),
        MvPolynomial.X (.inr ⟨r,1,(j.2,j.1)⟩) *
          MvPolynomial.C (recordAction g r.val (r.val+4) (Pi.single j (1 : ℂ)) (k.2,k.1))
    else
      ∑ j : Fin ((r.val+4)+1) × Fin (r.val+1),
        MvPolynomial.X (.inr ⟨r,0,j⟩) *
          MvPolynomial.C (recordAction g (r.val+4) r.val (Pi.single j (1 : ℂ)) k)

theorem evaluate_spinVariable (g : Spin) (N : ℕ) (U : FreeLists ℂ) (Λ : ℂ)
    (x : PrefixVariable N) :
    prefixEvaluation U Λ N (spinVariable g N x) = prefixAssignment (freeAction g U) Λ N x := by
  rcases x with u | ⟨r,t,k⟩
  · cases u
    simp [prefixEvaluation,spinVariable,prefixAssignment,includePrefixVariable,recordAssignment]
  · fin_cases t
    · simpa [spinVariable,prefixEvaluation,prefixAssignment,includePrefixVariable,
        recordAssignment,freeAction] using
        (recordAction_coordinates g (r.val+4) r.val (U r.val).1 k).symm
    · simpa [spinVariable,prefixEvaluation,prefixAssignment,includePrefixVariable,
        recordAssignment,freeAction] using
        (recordAction_coordinates g r.val (r.val+4) (U r.val).2 (k.2,k.1)).symm

def spinSubstitution (g : Spin) (N : ℕ) : PrefixPolynomial N →ₐ[ℂ] PrefixPolynomial N :=
  MvPolynomial.aeval (spinVariable g N)

/-- Evaluation really gives the original native action on every independent complex input. -/
theorem evaluate_spinSubstitution (g : Spin) (N : ℕ) (U : FreeLists ℂ) (Λ : ℂ)
    (p : PrefixPolynomial N) :
    prefixEvaluation U Λ N (spinSubstitution g N p) =
      prefixEvaluation (freeAction g U) Λ N p := by
  have he : (prefixEvaluation U Λ N).comp (spinSubstitution g N) =
      prefixEvaluation (freeAction g U) Λ N := by
    apply MvPolynomial.algHom_ext
    intro x
    change prefixEvaluation U Λ N (MvPolynomial.aeval (spinVariable g N) (MvPolynomial.X x)) =
      MvPolynomial.aeval (prefixAssignment (freeAction g U) Λ N) (MvPolynomial.X x)
    rw [MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact evaluate_spinVariable g N U Λ x
  exact congrArg (fun f : PrefixPolynomial N →ₐ[ℂ] ℂ => f p) he

/-- ALL ordered derivative and four curvature slots of the SAME candidate action. -/
def pullbackPolynomial (g : Spin) (r : ℕ) (v : Fin r → Index) (a b c d : Index) :
    PrefixPolynomial r :=
  ∑ q : TensorCurvature.Slots r → Index,
    MvPolynomial.C (∏ s : TensorCurvature.Slots r, vectorMatrix g⁻¹ (q s) (joint v a b c d s)) *
      finitePolynomialCandidate r (fun i => q (.inl i))
        (q (.inr 0)) (q (.inr 1)) (q (.inr 2)) (q (.inr 3))

theorem evaluate_pullbackPolynomial (g : Spin) (U : FreeLists ℂ) (Λ : ℂ)
    (r : ℕ) (v : Fin r → Index) (a b c d : Index) :
    prefixEvaluation U Λ r (pullbackPolynomial g r v a b c d) =
      components (FiniteSpinNativeTensorAction.active g r (candidateFamily U Λ r)) v a b c d := by
  rw [components,FiniteSpinNativeTensorAction.active_apply,multilinear_vector_basis]
  have hc (z : ℂ) : prefixEvaluation U Λ r (MvPolynomial.C z) = z := by
    simp [prefixEvaluation]
  simp only [pullbackPolynomial,map_sum,map_mul,hc,
    evaluate_finitePolynomialCandidate,candidateFamily,tensor_basis]

/-- Maximal-real-form continuation closes the actual candidate identity on ALL complex inputs. -/
theorem candidate_component_active (g : Spin) (U : FreeLists ℂ) (Λ : ℂ)
    (r : ℕ) (v : Fin r → Index) (a b c d : Index) :
    candidateJet (freeAction g U) Λ r v a b c d =
      components (FiniteSpinNativeTensorAction.active g r (candidateFamily U Λ r)) v a b c d := by
  have hz : spinSubstitution g r (finitePolynomialCandidate r v a b c d) -
      pullbackPolynomial g r v a b c d = 0 := by
    apply eq_zero_of_original_real_prefix r
    intro V hV t
    rw [map_sub,evaluate_spinSubstitution,evaluate_finitePolynomialCandidate,
      evaluate_pullbackPolynomial]
    have h := congrArg (fun f : TensorCurvature.Form r => components f v a b c d)
      (candidate_real_prefix g r V hV t r (le_refl r))
    simpa only [candidateFamily,components_tensor,sub_eq_zero] using h
  have he := congrArg (prefixEvaluation U Λ r) hz
  rw [map_sub,evaluate_spinSubstitution,evaluate_finitePolynomialCandidate,
    evaluate_pullbackPolynomial,map_zero] at he
  exact sub_eq_zero.mp he

theorem candidateFamily_active (g : Spin) (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    candidateFamily (freeAction g U) Λ r =
      FiniteSpinNativeTensorAction.active g r (candidateFamily U Λ r) := by
  apply components_injective r
  change components (tensor (candidateJet (freeAction g U) Λ r)) = _
  rw [components_tensor]
  funext v a b c d
  exact candidate_component_active g U Λ r v a b c d

/-- The SAME entire original candidate Family,not just finite or homogeneous pieces. -/
theorem candidateFamily_familyAction (g : Spin) (U : FreeLists ℂ) (Λ : ℂ) :
    candidateFamily (freeAction g U) Λ =
      FiniteSpinNativeTensorAction.familyAction g (candidateFamily U Λ) := by
  funext r
  exact candidateFamily_active g U Λ r

end ProjectiveTwistorEinsteinGerms.OriginalComplexSpinCandidate
