module

public import ProjectiveTwistorEinsteinGerms.Formal.OriginalPolynomialPrefix
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFormalEinstein

/-!
# Original coefficient-algebra naturality for Proposition 4.1 and Proposition A.4

This module closes the formal parameter-ring naturality and base-change layer
of the original prescribed formal normal metric construction over every
commutative complex coefficient algebra `R` and every complex algebra
homomorphism `φ : R →ₐ[ℂ] S`, without injectivity, reducedness, domain,
Noetherian, nontriviality, or analyticity hypotheses.

Main results:
* Literal mapped original free-input lists `mapFreeLists φ U` and `φ Λ`,
  keeping the fixed tangent metric/mark (`metricOver`, `metricInverseOver`)
  and original ordered tensor slots (`Slots r`) unchanged.
* Commutation of `originalAssignment`, `originalEvaluation`, `completedC`,
  `completedOperator`, and `prefixEvaluationOver` with arbitrary `φ : R →ₐ[ℂ] S`.
* Naturality of the SAME actual formal normal candidate:
  `mapMetric φ (candidateMetric U Λ) = candidateMetric (mapFreeLists φ U) (φ Λ)`,
  together with actual inverse, Christoffel symbols, full curvature, every
  ordered covariant curvature jet, Ricci/Einstein equations, geodesic normality,
  and Gauss normality.
* Packaging of the original candidate with all proved outputs
  (`PrescribedNormalMetricPacket`) and transport of unique marked normal
  prescribed-Einstein solutions under every `φ`, reusing
  `OriginalFormalEinstein.existsUnique_marked_normal_prescribed_Einstein`.
* Identity/composition coherence and exact finite-prefix coefficient
  compatibility through `prefixEvaluationOver` and `finiteOriginalPolynomial`
  for metric, inverse, and ordered curvature jets (including instantiations on
  the nilpotent amplitude rings `Amplitude.JetAlgebra N` and noninjective
  maps `Amplitude.truncate` / `Amplitude.residue`).

Scope boundary (analytic-to-formal germ comparison and §6 obligations not closed here):
* Proposition A.4's analytic germ equality ("two analytic marked normal metrics
  with the same complete free lists and numerical constant are equal as germs")
  additionally requires lifting equality of convergent spatial Taylor series
  in `MvPowerSeries Index ℂ` to equality of analytic germs on `𝓝 0` and
  showing that any analytic Einstein metric satisfies `HasCompletedCurvature`
  for all orders `r` (not just a finite prefix `N`).
* Proposition 4.1's analytic isometry-germ uniqueness additionally requires
  analytic exponential maps intertwining the marked coordinates.
* Section 6 convergence obligations (Theorem 6.3, Propositions 6.1–6.2)
  additionally require the bounded Cartan witness `g_ε`, the corrected finite
  contact stages `C_N` over `A_N`, the prescribed normalizer `N_P`,
  spatial-analyticity promotion of formal `A_N`-equality to germ equality of
  each `ε^k`-coefficient, and the Cauchy geometric tail bound at `ε = 1`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalOriginalCoefficientAlgebra

open FixedTangent Spinor FiniteCurvature
open FormalNormalMetric FormalNormalGauss FormalMetricCurvature
open FormalParallelTransport FormalOrderedTensorSlots FormalOrderedCovariantJets
open FormalOrderedCurvatureUniqueness FormalActualJacobiRecovery
open FormalOriginalCompletedCurvature FormalPrescribedMetric
open FormalMetricNaturality FormalJacobiReadoutNaturality
open FormalOriginalPolynomialMetric FormalOriginalPolynomialPrefix
open FormalParallelRicci FormalOriginalJacobiGauss
open OriginalFormalEinstein
open scoped BigOperators Matrix

section FixedMark

theorem mapMatrix_metricOver {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) :
    φ.toRingHom.mapMatrix (metricOver R) = metricOver S := by
  funext i j
  change φ (algebraMap ℂ R (FixedTangent.metric i j)) =
    algebraMap ℂ S (FixedTangent.metric i j)
  exact φ.commutes (FixedTangent.metric i j)

theorem mapMatrix_metricInverseOver {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) :
    φ.toRingHom.mapMatrix (metricInverseOver R) = metricInverseOver S := by
  rw [metricInverseOver_eq_metricOver R, metricInverseOver_eq_metricOver S, mapMatrix_metricOver]

theorem mapSeries_eta {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (i j : Index) :
    mapSeries φ (eta (R := R) i j) = eta (R := S) i j := by
  change mapSeries φ (MvPowerSeries.C (metricOver R i j)) = MvPowerSeries.C (metricOver S i j)
  rw [mapSeries_C]
  exact congrArg MvPowerSeries.C (φ.commutes (FixedTangent.metric i j))

theorem mapSeries_fixedLinear {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (i : Index) :
    mapSeries φ (fixedLinear (R := R) i) = fixedLinear (R := S) i := by
  unfold fixedLinear
  simp only [map_sum, map_mul, mapSeries_eta, mapSeries_X]

end FixedMark

section MappedFreeLists

/-- Induced base change on symmetric covariant spinor forms under `φ : R →ₐ[ℂ] S`. -/
def mapSymmetricForm {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (n : ℕ) (ψ : symmetricForms R n) : symmetricForms S n :=
  fromRecord S n (fun k => φ (generalRecord R ψ k))

private theorem fromRecord_apply {A : Type*} [CommRing A] (n : ℕ)
    (u : Fin (n + 1) → A) (v : Fin n → Space A) :
    (fromRecord A n u).val v =
      ∑ a : Fin n → SpinIndex, u (onesCount a) * ∏ i : Fin n, v i (a i) := by
  simp only [fromRecord, coordinateForm, sum_apply, smul_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    LinearMap.proj_apply, smul_eq_mul]

theorem mapSymmetricForm_apply {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (n : ℕ) (ψ : symmetricForms R n) (v : Fin n → Space R) :
    (mapSymmetricForm φ n ψ).val (fun i a => φ (v i a)) = φ (ψ.val v) := by
  calc
    (mapSymmetricForm φ n ψ).val (fun i a => φ (v i a))
      = ∑ a : Fin n → SpinIndex,
          φ (generalRecord R ψ (onesCount a)) * ∏ i : Fin n, φ (v i (a i)) :=
        fromRecord_apply (A := S) n (fun k => φ (generalRecord R ψ k)) (fun i a => φ (v i a))
    _ = φ (∑ a : Fin n → SpinIndex,
          generalRecord R ψ (onesCount a) * ∏ i : Fin n, v i (a i)) := by
        simp only [map_sum, map_mul, map_prod]
    _ = φ ((fromRecord R n (generalRecord R ψ)).val v) := by
        rw [fromRecord_apply (A := R) n (generalRecord R ψ) v]
    _ = φ (ψ.val v) := by
        rw [fromRecord_generalRecord R ψ]

theorem generalRecord_mapSymmetricForm {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (n : ℕ) (ψ : symmetricForms R n) (k : Fin (n + 1)) :
    generalRecord S (mapSymmetricForm φ n ψ) k = φ (generalRecord R ψ k) :=
  congrFun (generalRecord_fromRecord S n (fun j => φ (generalRecord R ψ j))) k

theorem mapSymmetricForm_id {R : Type*} [CommRing R] [Algebra ℂ R]
    (n : ℕ) (ψ : symmetricForms R n) :
    mapSymmetricForm (AlgHom.id ℂ R) n ψ = ψ :=
  fromRecord_generalRecord R ψ

theorem mapSymmetricForm_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    (ψm : S →ₐ[ℂ] T) (φ : R →ₐ[ℂ] S) (n : ℕ) (ψ : symmetricForms R n) :
    mapSymmetricForm (ψm.comp φ) n ψ = mapSymmetricForm ψm n (mapSymmetricForm φ n ψ) := by
  change fromRecord T n (fun k => (ψm.comp φ) (generalRecord R ψ k)) =
    fromRecord T n (fun k => ψm (generalRecord S (mapSymmetricForm φ n ψ) k))
  congr 1
  funext k
  rw [generalRecord_mapSymmetricForm]
  rfl

/-- Literal base-changed mixed spinor input under `φ : R →ₐ[ℂ] S`. -/
def mapMixedInput {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (n m : ℕ) (U : MixedInput R n m) : MixedInput S n m :=
  (mixedRecordLinearEquiv S n m).symm (fun k => φ (mixedComponent R n m k.1 k.2 U))

theorem mixedComponent_mapMixedInput {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (n m : ℕ) (U : MixedInput R n m)
    (a : Fin (n + 1)) (j : Fin (m + 1)) :
    mixedComponent S n m a j (mapMixedInput φ n m U) = φ (mixedComponent R n m a j U) :=
  mixedComponent_inverse S n m (fun k => φ (mixedComponent R n m k.1 k.2 U)) a j

theorem mapMixedInput_zero {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (n m : ℕ) :
    mapMixedInput φ n m 0 = 0 := by
  apply mixedComponent_ext S
  intro a j
  simp only [mixedComponent_mapMixedInput, map_zero]

theorem mapMixedInput_add {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (n m : ℕ) (U V : MixedInput R n m) :
    mapMixedInput φ n m (U + V) = mapMixedInput φ n m U + mapMixedInput φ n m V := by
  apply mixedComponent_ext S
  intro a j
  simp only [mixedComponent_mapMixedInput, map_add]

theorem mapMixedInput_smul {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (n m : ℕ) (c : R) (U : MixedInput R n m) :
    mapMixedInput φ n m (c • U) = φ c • mapMixedInput φ n m U := by
  apply mixedComponent_ext S
  intro a j
  simp only [mixedComponent_mapMixedInput, map_smul, smul_eq_mul, map_mul]

theorem mapMixedInput_tmul {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (n m : ℕ)
    (ψ : symmetricForms R n) (χ : symmetricForms R m) :
    mapMixedInput φ n m (ψ ⊗ₜ[R] χ) =
      mapSymmetricForm φ n ψ ⊗ₜ[S] mapSymmetricForm φ m χ := by
  apply mixedComponent_ext S
  intro a j
  rw [mixedComponent_mapMixedInput, mixedComponent_tmul R, mixedComponent_tmul S, map_mul,
    generalRecord_mapSymmetricForm, generalRecord_mapSymmetricForm]

theorem mixedEvaluation_mapMixedInput {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (n m : ℕ)
    (ξ π : Space R) (U : MixedInput R n m) :
    mixedEvaluation S n m (fun a => φ (ξ a)) (fun a => φ (π a)) (mapMixedInput φ n m U) =
      φ (mixedEvaluation R n m ξ π U) := by
  let P : MixedInput R n m → Prop := fun V =>
    mixedEvaluation S n m (fun a => φ (ξ a)) (fun a => φ (π a)) (mapMixedInput φ n m V) =
      φ (mixedEvaluation R n m ξ π V)
  change P U
  refine TensorProduct.inductionOn U ?_ ?_
  · intro ψ χ
    dsimp only [P]
    rw [mapMixedInput_tmul, mixedEvaluation_tmul S, mixedEvaluation_tmul R, map_mul,
      mapSymmetricForm_apply φ n ψ (fun _ => ξ),
      mapSymmetricForm_apply φ m χ (fun _ => π)]
  · intro x y hx hy
    dsimp only [P] at hx hy ⊢
    simp only [mapMixedInput_add, map_add, hx, hy]

theorem mapMixedInput_id {R : Type*} [CommRing R] [Algebra ℂ R]
    (n m : ℕ) (U : MixedInput R n m) :
    mapMixedInput (AlgHom.id ℂ R) n m U = U := by
  apply mixedComponent_ext R
  intro a j
  rw [mixedComponent_mapMixedInput]
  rfl

theorem mapMixedInput_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    (ψ : S →ₐ[ℂ] T) (φ : R →ₐ[ℂ] S) (n m : ℕ) (U : MixedInput R n m) :
    mapMixedInput (ψ.comp φ) n m U = mapMixedInput ψ n m (mapMixedInput φ n m U) := by
  apply mixedComponent_ext T
  intro a j
  rw [mixedComponent_mapMixedInput, mixedComponent_mapMixedInput, mixedComponent_mapMixedInput]
  rfl

/-- Literal mapped original independent chiral free-input lists under `φ : R →ₐ[ℂ] S`.
No injectivity, reducedness, domain, or reality restrictions are imposed. -/
def mapFreeLists {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) : FreeLists S :=
  fun r => (mapMixedInput φ (r + 4) r (U r).1, mapMixedInput φ r (r + 4) (U r).2)

theorem mapFreeLists_id {R : Type*} [CommRing R] [Algebra ℂ R] (U : FreeLists R) :
    mapFreeLists (AlgHom.id ℂ R) U = U := by
  funext r
  exact Prod.ext (mapMixedInput_id (r + 4) r (U r).1) (mapMixedInput_id r (r + 4) (U r).2)

theorem mapFreeLists_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    (ψ : S →ₐ[ℂ] T) (φ : R →ₐ[ℂ] S) (U : FreeLists R) :
    mapFreeLists (ψ.comp φ) U = mapFreeLists ψ (mapFreeLists φ U) := by
  funext r
  exact Prod.ext
    (mapMixedInput_comp ψ φ (r + 4) r (U r).1)
    (mapMixedInput_comp ψ φ r (r + 4) (U r).2)

theorem plusZeroLinearEquiv_mapFreeLists {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (U : FreeLists R) :
    plusZeroLinearEquiv S (mapFreeLists φ U 0).1 =
      mapSymmetricForm φ 4 (plusZeroLinearEquiv R (U 0).1) := by
  apply record_injective
  funext k
  rw [plusZero_record S, show (mapFreeLists φ U 0).1 = mapMixedInput φ 4 0 (U 0).1 from rfl,
    mixedComponent_mapMixedInput, ← plusZero_record R, ← generalRecord_four R,
    ← generalRecord_four S, generalRecord_mapSymmetricForm]

theorem minusZeroLinearEquiv_mapFreeLists {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (U : FreeLists R) :
    minusZeroLinearEquiv S (mapFreeLists φ U 0).2 =
      mapSymmetricForm φ 4 (minusZeroLinearEquiv R (U 0).2) := by
  apply record_injective
  funext k
  rw [minusZero_record S, show (mapFreeLists φ U 0).2 = mapMixedInput φ 0 4 (U 0).2 from rfl,
    mixedComponent_mapMixedInput, ← minusZero_record R, ← generalRecord_four R,
    ← generalRecord_four S, generalRecord_mapSymmetricForm]

end MappedFreeLists

section AssignmentAndEvaluation

theorem originalAssignment_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (x : RecordVariable) :
    φ (originalAssignment U Λ x) = originalAssignment (mapFreeLists φ U) (φ Λ) x := by
  rcases x with u | ⟨r, t, k⟩
  · cases u
    rfl
  · by_cases ht : (t != 0) = true
    · simp only [originalAssignment, ite_eq_left ht]
      exact (mixedComponent_mapMixedInput φ r (r + 4) (U r).2 k.2 k.1).symm
    · simp only [originalAssignment, ite_eq_right ht]
      exact (mixedComponent_mapMixedInput φ (r + 4) r (U r).1 k.1 k.2).symm

theorem originalAssignment_id {R : Type*} [CommRing R] [Algebra ℂ R]
    (U : FreeLists R) (Λ : R) :
    originalAssignment (mapFreeLists (AlgHom.id ℂ R) U) ((AlgHom.id ℂ R) Λ) =
      originalAssignment U Λ := by
  rw [mapFreeLists_id]
  rfl

theorem originalAssignment_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    (ψ : S →ₐ[ℂ] T) (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (x : RecordVariable) :
    originalAssignment (mapFreeLists (ψ.comp φ) U) ((ψ.comp φ) Λ) x =
      ψ (originalAssignment (mapFreeLists φ U) (φ Λ) x) := by
  rw [mapFreeLists_comp]
  exact (originalAssignment_map ψ (mapFreeLists φ U) (φ Λ) x).symm

theorem originalEvaluation_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) :
    φ.comp (originalEvaluation U Λ) = originalEvaluation (mapFreeLists φ U) (φ Λ) := by
  apply MvPolynomial.algHom_ext
  intro x
  change φ (originalEvaluation U Λ (MvPolynomial.X x)) =
    originalEvaluation (mapFreeLists φ U) (φ Λ) (MvPolynomial.X x)
  simp only [originalEvaluation, MvPolynomial.aeval_X]
  exact originalAssignment_map φ U Λ x

theorem originalEvaluation_apply_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (p : RecordPolynomial) :
    φ (originalEvaluation U Λ p) = originalEvaluation (mapFreeLists φ U) (φ Λ) p :=
  congrArg (fun f : RecordPolynomial →ₐ[ℂ] S => f p) (originalEvaluation_map φ U Λ)

theorem originalEvaluation_id {R : Type*} [CommRing R] [Algebra ℂ R]
    (U : FreeLists R) (Λ : R) :
    originalEvaluation (mapFreeLists (AlgHom.id ℂ R) U) ((AlgHom.id ℂ R) Λ) =
      originalEvaluation U Λ := by
  rw [mapFreeLists_id]
  rfl

theorem originalEvaluation_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    (ψ : S →ₐ[ℂ] T) (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) :
    originalEvaluation (mapFreeLists (ψ.comp φ) U) ((ψ.comp φ) Λ) =
      ψ.comp (originalEvaluation (mapFreeLists φ U) (φ Λ)) := by
  rw [mapFreeLists_comp, AlgHom.comp_apply, ← originalEvaluation_map ψ (mapFreeLists φ U) (φ Λ)]

theorem completedC_map {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (r : ℕ) (v : Slots r → Index) :
    φ (completedC U Λ r v) = completedC (mapFreeLists φ U) (φ Λ) r v :=
  originalEvaluation_apply_map φ U Λ _

theorem completedOperator_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) :
    mapTimeMatrix φ (completedOperator U Λ) = completedOperator (mapFreeLists φ U) (φ Λ) := by
  change mapTimeMatrix φ (prescribedOperator (completedC U Λ)) =
    prescribedOperator (completedC (mapFreeLists φ U) (φ Λ))
  rw [map_prescribedOperator φ (completedC U Λ)]
  congr 1
  funext r v
  exact completedC_map φ U Λ r v

theorem prefixEvaluationOver_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (N : ℕ) :
    φ.comp (prefixEvaluationOver U Λ N) = prefixEvaluationOver (mapFreeLists φ U) (φ Λ) N := by
  apply MvPolynomial.algHom_ext
  intro x
  change φ (prefixEvaluationOver U Λ N (MvPolynomial.X x)) =
    prefixEvaluationOver (mapFreeLists φ U) (φ Λ) N (MvPolynomial.X x)
  simp only [prefixEvaluationOver, MvPolynomial.aeval_X, Function.comp_apply]
  exact originalAssignment_map φ U Λ (includePrefixVariable N x)

theorem prefixEvaluationOver_apply_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (N : ℕ) (p : PrefixPolynomial N) :
    φ (prefixEvaluationOver U Λ N p) = prefixEvaluationOver (mapFreeLists φ U) (φ Λ) N p :=
  congrArg (fun f : PrefixPolynomial N →ₐ[ℂ] S => f p) (prefixEvaluationOver_map φ U Λ N)

theorem prefixEvaluationOver_id {R : Type*} [CommRing R] [Algebra ℂ R]
    (U : FreeLists R) (Λ : R) (N : ℕ) :
    prefixEvaluationOver (mapFreeLists (AlgHom.id ℂ R) U) ((AlgHom.id ℂ R) Λ) N =
      prefixEvaluationOver U Λ N := by
  rw [mapFreeLists_id]
  rfl

theorem prefixEvaluationOver_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    (ψ : S →ₐ[ℂ] T) (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (N : ℕ) :
    prefixEvaluationOver (mapFreeLists (ψ.comp φ) U) ((ψ.comp φ) Λ) N =
      ψ.comp (prefixEvaluationOver (mapFreeLists φ U) (φ Λ) N) := by
  rw [mapFreeLists_comp, AlgHom.comp_apply, ← prefixEvaluationOver_map ψ (mapFreeLists φ U) (φ Λ) N]

theorem prefixEvaluationOver_eq_of_prefix {R : Type*} [CommRing R] [Algebra ℂ R]
    (U V : FreeLists R) (Λ : R) (N : ℕ) (hUV : ∀ r ≤ N, U r = V r) :
    prefixEvaluationOver U Λ N = prefixEvaluationOver V Λ N := by
  apply MvPolynomial.algHom_ext
  intro x
  change prefixEvaluationOver U Λ N (MvPolynomial.X x) =
    prefixEvaluationOver V Λ N (MvPolynomial.X x)
  simp only [prefixEvaluationOver, MvPolynomial.aeval_X, Function.comp_apply]
  rcases x with u | ⟨r, q⟩
  · cases u
    rfl
  · rcases q with ⟨t, k⟩
    dsimp only [includePrefixVariable, originalAssignment]
    rw [hUV r.val (by omega)]

end AssignmentAndEvaluation

section FunctorialMaps

theorem mapSeries_id {R : Type*} [CommRing R] [Algebra ℂ R] (f : Series R) :
    mapSeries (AlgHom.id ℂ R) f = f := by
  apply MvPowerSeries.ext
  intro d
  simp only [mapSeries, MvPowerSeries.coeff_map]
  rfl

theorem mapSeries_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    (ψ : S →ₐ[ℂ] T) (φ : R →ₐ[ℂ] S) (f : Series R) :
    mapSeries ψ (mapSeries φ f) = mapSeries (ψ.comp φ) f := by
  apply MvPowerSeries.ext
  intro d
  simp only [mapSeries, MvPowerSeries.coeff_map]
  rfl

theorem constantCoeff_mapSeries {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (f : Series R) :
    MvPowerSeries.constantCoeff (mapSeries φ f) = φ (MvPowerSeries.constantCoeff f) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [mapSeries, MvPowerSeries.coeff_map]
  rfl

theorem mapMetric_id {R : Type*} [CommRing R] [Algebra ℂ R] (g : Metric R) :
    mapMetric (AlgHom.id ℂ R) g = g := by
  funext i j
  exact mapSeries_id (g i j)

theorem mapMetric_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    (ψ : S →ₐ[ℂ] T) (φ : R →ₐ[ℂ] S) (g : Metric R) :
    mapMetric ψ (mapMetric φ g) = mapMetric (ψ.comp φ) g := by
  funext i j
  exact mapSeries_comp ψ φ (g i j)

theorem mapTime_id {R : Type*} [CommRing R] [Algebra ℂ R] (f : PowerSeries (Series R)) :
    mapTime (AlgHom.id ℂ R) f = f := by
  apply PowerSeries.ext
  intro n
  simp only [mapTime, PowerSeries.coeff_map, mapSeries_id]

theorem mapTime_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    (ψ : S →ₐ[ℂ] T) (φ : R →ₐ[ℂ] S) (f : PowerSeries (Series R)) :
    mapTime ψ (mapTime φ f) = mapTime (ψ.comp φ) f := by
  apply PowerSeries.ext
  intro n
  simp only [mapTime, PowerSeries.coeff_map, mapSeries_comp]

theorem mapTimeMatrix_id {R : Type*} [CommRing R] [Algebra ℂ R] (K : TimeMatrix R) :
    mapTimeMatrix (AlgHom.id ℂ R) K = K := by
  funext i j
  exact mapTime_id (K i j)

theorem mapTimeMatrix_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    (ψ : S →ₐ[ℂ] T) (φ : R →ₐ[ℂ] S) (K : TimeMatrix R) :
    mapTimeMatrix ψ (mapTimeMatrix φ K) = mapTimeMatrix (ψ.comp φ) K := by
  funext i j
  exact mapTime_comp ψ φ (K i j)

end FunctorialMaps

section GeneralNaturality

theorem mapMetric_gaussNormal {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (g : Metric R) (hGauss : GaussNormal g) :
    GaussNormal (mapMetric φ g) := by
  intro i
  have h := congrArg (mapSeries φ) (hGauss i)
  simp only [map_sum, map_mul, mapSeries_X, mapSeries_fixedLinear] at h
  exact h

theorem mapMetric_geodesicNormal {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (hGeo : GeodesicNormal g) :
    GeodesicNormal (mapMetric φ g) := by
  intro i
  rw [← mapSeries_normal_residual φ g h0 i, hGeo i, map_zero]

theorem mapMetric_hasCompletedCurvature {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (U : FreeLists R) (Λ : R) (hC : HasCompletedCurvature g U Λ) :
    HasCompletedCurvature (mapMetric φ g) (mapFreeLists φ U) (φ Λ) := by
  intro r v
  rw [← mapSeries_curvatureJet φ g h0 r v, constantCoeff_mapSeries, hC r v, completedC_map]

theorem mapSeries_ricci {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (b c : Index) :
    mapSeries φ (ricci g b c) = ricci (mapMetric φ g) b c := by
  simp only [ricci, map_sum, mapSeries_curvature φ g h0]

theorem mapMetric_einstein {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (Λ : R) (hEin : ∀ b c : Index, ricci g b c = MvPowerSeries.C Λ * g b c) (b c : Index) :
    ricci (mapMetric φ g) b c = MvPowerSeries.C (φ Λ) * mapMetric φ g b c := by
  rw [← mapSeries_ricci φ g h0 b c, hEin b c, map_mul, mapSeries_C, mapMetric_apply]

end GeneralNaturality

section CandidateNaturality

/-- Naturality of the SAME actual prescribed formal normal candidate metric under `φ : R →ₐ[ℂ] S`. -/
theorem mapMetric_candidateMetric {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) :
    mapMetric φ (candidateMetric U Λ) = candidateMetric (mapFreeLists φ U) (φ Λ) := by
  rw [← evaluate_polynomialMetric U Λ, mapMetric_comp, originalEvaluation_map,
    evaluate_polynomialMetric]

theorem candidateMetric_id {R : Type*} [CommRing R] [Algebra ℂ R]
    (U : FreeLists R) (Λ : R) :
    mapMetric (AlgHom.id ℂ R) (candidateMetric U Λ) = candidateMetric U Λ :=
  mapMetric_id (candidateMetric U Λ)

theorem candidateMetric_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    (ψ : S →ₐ[ℂ] T) (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) :
    mapMetric ψ (mapMetric φ (candidateMetric U Λ)) =
      candidateMetric (mapFreeLists (ψ.comp φ) U) ((ψ.comp φ) Λ) := by
  rw [mapMetric_comp, mapMetric_candidateMetric]

theorem candidateMetric_comp_assoc {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    (ψ : S →ₐ[ℂ] T) (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) :
    mapMetric ψ (candidateMetric (mapFreeLists φ U) (φ Λ)) =
      candidateMetric (mapFreeLists ψ (mapFreeLists φ U)) (ψ (φ Λ)) :=
  mapMetric_candidateMetric ψ (mapFreeLists φ U) (φ Λ)

theorem mapMetric_candidateInverse {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) :
    mapMetric φ (inverse (candidateMetric U Λ)) =
      inverse (candidateMetric (mapFreeLists φ U) (φ Λ)) := by
  rw [mapMetric_inverse φ (candidateMetric U Λ) (candidate_isMarkedMetric U Λ).2,
    mapMetric_candidateMetric]

theorem candidateInverse_id {R : Type*} [CommRing R] [Algebra ℂ R]
    (U : FreeLists R) (Λ : R) :
    mapMetric (AlgHom.id ℂ R) (inverse (candidateMetric U Λ)) =
      inverse (candidateMetric U Λ) :=
  mapMetric_id (inverse (candidateMetric U Λ))

theorem candidateInverse_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    (ψ : S →ₐ[ℂ] T) (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) :
    mapMetric ψ (mapMetric φ (inverse (candidateMetric U Λ))) =
      inverse (candidateMetric (mapFreeLists (ψ.comp φ) U) ((ψ.comp φ) Λ)) := by
  rw [mapMetric_comp, mapMetric_candidateInverse]

theorem mapSeries_candidateChristoffelLower {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (i j k : Index) :
    mapSeries φ (christoffelLower (candidateMetric U Λ) i j k) =
      christoffelLower (candidateMetric (mapFreeLists φ U) (φ Λ)) i j k := by
  rw [mapSeries_christoffelLower φ (candidateMetric U Λ) i j k, mapMetric_candidateMetric]

theorem mapSeries_candidateChristoffel {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (i j k : Index) :
    mapSeries φ (christoffel (candidateMetric U Λ) i j k) =
      christoffel (candidateMetric (mapFreeLists φ U) (φ Λ)) i j k := by
  rw [mapSeries_christoffel φ (candidateMetric U Λ) (candidate_isMarkedMetric U Λ).2 i j k,
    mapMetric_candidateMetric]

theorem mapSeries_candidateCurvature {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (a b c e : Index) :
    mapSeries φ (curvature (candidateMetric U Λ) a b c e) =
      curvature (candidateMetric (mapFreeLists φ U) (φ Λ)) a b c e := by
  rw [mapSeries_curvature φ (candidateMetric U Λ) (candidate_isMarkedMetric U Λ).2 a b c e,
    mapMetric_candidateMetric]

theorem mapSeries_candidateFullCurvature {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (v : Slots 0 → Index) :
    mapSeries φ (fullCurvature (candidateMetric U Λ) v) =
      fullCurvature (candidateMetric (mapFreeLists φ U) (φ Λ)) v := by
  rw [mapSeries_fullCurvature φ (candidateMetric U Λ) (candidate_isMarkedMetric U Λ).2 v,
    mapMetric_candidateMetric]

theorem mapSeries_candidateCurvatureJet {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (r : ℕ) (v : Slots r → Index) :
    mapSeries φ (curvatureJet (candidateMetric U Λ) r v) =
      curvatureJet (candidateMetric (mapFreeLists φ U) (φ Λ)) r v := by
  rw [mapSeries_curvatureJet φ (candidateMetric U Λ) (candidate_isMarkedMetric U Λ).2 r v,
    mapMetric_candidateMetric]

theorem candidateCurvatureJet_id {R : Type*} [CommRing R] [Algebra ℂ R]
    (U : FreeLists R) (Λ : R) (r : ℕ) (v : Slots r → Index) :
    mapSeries (AlgHom.id ℂ R) (curvatureJet (candidateMetric U Λ) r v) =
      curvatureJet (candidateMetric U Λ) r v :=
  mapSeries_id (curvatureJet (candidateMetric U Λ) r v)

theorem candidateCurvatureJet_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    (ψ : S →ₐ[ℂ] T) (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R)
    (r : ℕ) (v : Slots r → Index) :
    mapSeries ψ (mapSeries φ (curvatureJet (candidateMetric U Λ) r v)) =
      curvatureJet (candidateMetric (mapFreeLists (ψ.comp φ) U) ((ψ.comp φ) Λ)) r v := by
  rw [mapSeries_comp, mapSeries_candidateCurvatureJet]

theorem mapSeries_candidateRicci {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (b c : Index) :
    mapSeries φ (ricci (candidateMetric U Λ) b c) =
      ricci (candidateMetric (mapFreeLists φ U) (φ Λ)) b c := by
  rw [mapSeries_ricci φ (candidateMetric U Λ) (candidate_isMarkedMetric U Λ).2 b c,
    mapMetric_candidateMetric]

theorem candidateRicci_id {R : Type*} [CommRing R] [Algebra ℂ R]
    (U : FreeLists R) (Λ : R) (b c : Index) :
    mapSeries (AlgHom.id ℂ R) (ricci (candidateMetric U Λ) b c) =
      ricci (candidateMetric U Λ) b c :=
  mapSeries_id (ricci (candidateMetric U Λ) b c)

theorem candidateRicci_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    (ψ : S →ₐ[ℂ] T) (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (b c : Index) :
    mapSeries ψ (mapSeries φ (ricci (candidateMetric U Λ) b c)) =
      ricci (candidateMetric (mapFreeLists (ψ.comp φ) U) ((ψ.comp φ) Λ)) b c := by
  rw [mapSeries_comp, mapSeries_candidateRicci]

theorem mapSeries_candidateNormalResidual {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (i : Index) :
    mapSeries φ (quadraticContract (christoffel (candidateMetric U Λ) i)) =
      quadraticContract (christoffel (candidateMetric (mapFreeLists φ U) (φ Λ)) i) := by
  rw [mapSeries_normal_residual φ (candidateMetric U Λ) (candidate_isMarkedMetric U Λ).2 i,
    mapMetric_candidateMetric]

theorem mapMetric_candidateReadout {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) :
    mapMetric φ (recurrenceReadout (completedOperator U Λ)) =
      recurrenceReadout (completedOperator (mapFreeLists φ U) (φ Λ)) := by
  rw [map_recurrenceReadout, completedOperator_map]

theorem mapMetric_candidate_connection_laws {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) :
    mapMetric φ (candidateMetric U Λ) * inverse (mapMetric φ (candidateMetric U Λ)) = 1 ∧
    inverse (mapMetric φ (candidateMetric U Λ)) * mapMetric φ (candidateMetric U Λ) = 1 ∧
    (∀ i j k : Index, christoffel (mapMetric φ (candidateMetric U Λ)) i j k =
      christoffel (mapMetric φ (candidateMetric U Λ)) i k j) ∧
    (∀ i j k : Index, MvPowerSeries.pderiv j (mapMetric φ (candidateMetric U Λ) i k) =
      ∑ a : Index,
        (mapMetric φ (candidateMetric U Λ) i a *
          christoffel (mapMetric φ (candidateMetric U Λ)) a j k +
        mapMetric φ (candidateMetric U Λ) k a *
          christoffel (mapMetric φ (candidateMetric U Λ)) a j i)) := by
  rw [mapMetric_candidateMetric]
  exact candidate_connection_laws (mapFreeLists φ U) (φ Λ)

end CandidateNaturality

section FinitePrefixCompatibility

theorem finiteOriginalPolynomial_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (p : RecordPolynomial) :
    φ (prefixEvaluationOver U Λ (polynomialPrefixBound p) (finiteOriginalPolynomial p)) =
      prefixEvaluationOver (mapFreeLists φ U) (φ Λ) (polynomialPrefixBound p)
        (finiteOriginalPolynomial p) :=
  prefixEvaluationOver_apply_map φ U Λ (polynomialPrefixBound p) (finiteOriginalPolynomial p)

theorem restrictPolynomial_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (N : ℕ) (p : RecordPolynomial) :
    φ (prefixEvaluationOver U Λ N (restrictPolynomial N p)) =
      prefixEvaluationOver (mapFreeLists φ U) (φ Λ) N (restrictPolynomial N p) :=
  prefixEvaluationOver_apply_map φ U Λ N (restrictPolynomial N p)

theorem originalEvaluation_eq_of_map_prefix {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (V : FreeLists S) (Λ : R) (Λ' : S)
    (p : RecordPolynomial) (hΛ : φ Λ = Λ')
    (hUV : ∀ r ≤ polynomialPrefixBound p, mapFreeLists φ U r = V r) :
    φ (originalEvaluation U Λ p) = originalEvaluation V Λ' p := by
  rw [originalEvaluation_apply_map, hΛ]
  exact originalEvaluation_eq_of_prefix (mapFreeLists φ U) V Λ' p hUV

theorem finiteOriginalPolynomial_eq_of_map_prefix {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (V : FreeLists S) (Λ : R) (Λ' : S)
    (p : RecordPolynomial) (hΛ : φ Λ = Λ')
    (hUV : ∀ r ≤ polynomialPrefixBound p, mapFreeLists φ U r = V r) :
    φ (prefixEvaluationOver U Λ (polynomialPrefixBound p) (finiteOriginalPolynomial p)) =
      prefixEvaluationOver V Λ' (polynomialPrefixBound p) (finiteOriginalPolynomial p) := by
  rw [finiteOriginalPolynomial_map, hΛ,
    prefixEvaluationOver_eq_of_prefix (mapFreeLists φ U) V Λ' (polynomialPrefixBound p) hUV]

theorem finite_metric_coefficient_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (d : Index →₀ ℕ) (i j : Index) :
    φ (MvPowerSeries.coeff d (candidateMetric U Λ i j)) =
      prefixEvaluationOver (mapFreeLists φ U) (φ Λ)
        (polynomialPrefixBound (MvPowerSeries.coeff d (polynomialMetric i j)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (polynomialMetric i j))) := by
  rw [← finite_metric_coefficient_evaluates U Λ d i j, finiteOriginalPolynomial_map]

theorem finite_metric_coefficient_compat {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (d : Index →₀ ℕ) (i j : Index) :
    prefixEvaluationOver (mapFreeLists φ U) (φ Λ)
        (polynomialPrefixBound (MvPowerSeries.coeff d (polynomialMetric i j)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (polynomialMetric i j))) =
      MvPowerSeries.coeff d (mapMetric φ (candidateMetric U Λ) i j) := by
  rw [finite_metric_coefficient_evaluates, mapMetric_candidateMetric]

theorem restrictPolynomial_metric_coefficient_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (d : Index →₀ ℕ) (i j : Index) (N : ℕ)
    (hN : polynomialPrefixBound (MvPowerSeries.coeff d (polynomialMetric i j)) ≤ N) :
    prefixEvaluationOver (mapFreeLists φ U) (φ Λ) N
        (restrictPolynomial N (MvPowerSeries.coeff d (polynomialMetric i j))) =
      φ (MvPowerSeries.coeff d (candidateMetric U Λ i j)) ∧
    prefixEvaluationOver (mapFreeLists φ U) (φ Λ) N
        (restrictPolynomial N (MvPowerSeries.coeff d (polynomialMetric i j))) =
      MvPowerSeries.coeff d (mapMetric φ (candidateMetric U Λ) i j) := by
  have he : prefixEvaluationOver (mapFreeLists φ U) (φ Λ) N
      (restrictPolynomial N (MvPowerSeries.coeff d (polynomialMetric i j))) =
      MvPowerSeries.coeff d (candidateMetric (mapFreeLists φ U) (φ Λ) i j) :=
    (evaluate_restrictPolynomial (mapFreeLists φ U) (φ Λ) N _ hN).trans
      (evaluate_metric_coefficient (mapFreeLists φ U) (φ Λ) d i j)
  refine ⟨?_, ?_⟩
  · rw [he, ← evaluate_metric_coefficient (mapFreeLists φ U) (φ Λ) d i j,
      ← originalEvaluation_apply_map, evaluate_metric_coefficient]
  · rw [he, mapMetric_candidateMetric]

theorem finite_inverse_coefficient_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (d : Index →₀ ℕ) (i j : Index) :
    φ (MvPowerSeries.coeff d (inverse (candidateMetric U Λ) i j)) =
      prefixEvaluationOver (mapFreeLists φ U) (φ Λ)
        (polynomialPrefixBound (MvPowerSeries.coeff d (inverse polynomialMetric i j)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (inverse polynomialMetric i j))) := by
  rw [← finite_inverse_coefficient_evaluates U Λ d i j, finiteOriginalPolynomial_map]

theorem finite_inverse_coefficient_compat {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (d : Index →₀ ℕ) (i j : Index) :
    prefixEvaluationOver (mapFreeLists φ U) (φ Λ)
        (polynomialPrefixBound (MvPowerSeries.coeff d (inverse polynomialMetric i j)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (inverse polynomialMetric i j))) =
      MvPowerSeries.coeff d (mapMetric φ (inverse (candidateMetric U Λ)) i j) := by
  rw [finite_inverse_coefficient_evaluates, mapMetric_candidateInverse]

theorem restrictPolynomial_inverse_coefficient_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (d : Index →₀ ℕ) (i j : Index) (N : ℕ)
    (hN : polynomialPrefixBound (MvPowerSeries.coeff d (inverse polynomialMetric i j)) ≤ N) :
    prefixEvaluationOver (mapFreeLists φ U) (φ Λ) N
        (restrictPolynomial N (MvPowerSeries.coeff d (inverse polynomialMetric i j))) =
      φ (MvPowerSeries.coeff d (inverse (candidateMetric U Λ) i j)) ∧
    prefixEvaluationOver (mapFreeLists φ U) (φ Λ) N
        (restrictPolynomial N (MvPowerSeries.coeff d (inverse polynomialMetric i j))) =
      MvPowerSeries.coeff d (mapMetric φ (inverse (candidateMetric U Λ)) i j) := by
  have he : prefixEvaluationOver (mapFreeLists φ U) (φ Λ) N
      (restrictPolynomial N (MvPowerSeries.coeff d (inverse polynomialMetric i j))) =
      MvPowerSeries.coeff d (inverse (candidateMetric (mapFreeLists φ U) (φ Λ)) i j) :=
    (evaluate_restrictPolynomial (mapFreeLists φ U) (φ Λ) N _ hN).trans
      (evaluate_inverse_coefficient (mapFreeLists φ U) (φ Λ) d i j)
  refine ⟨?_, ?_⟩
  · rw [he, ← evaluate_inverse_coefficient (mapFreeLists φ U) (φ Λ) d i j,
      ← originalEvaluation_apply_map, evaluate_inverse_coefficient]
  · rw [he, mapMetric_candidateInverse]

theorem finite_curvatureJet_coefficient_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R)
    (r : ℕ) (v : Slots r → Index) (d : Index →₀ ℕ) :
    φ (MvPowerSeries.coeff d (curvatureJet (candidateMetric U Λ) r v)) =
      prefixEvaluationOver (mapFreeLists φ U) (φ Λ)
        (polynomialPrefixBound (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v))) := by
  rw [← finite_curvatureJet_coefficient_evaluates U Λ r v d, finiteOriginalPolynomial_map]

theorem finite_curvatureJet_coefficient_compat {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R)
    (r : ℕ) (v : Slots r → Index) (d : Index →₀ ℕ) :
    prefixEvaluationOver (mapFreeLists φ U) (φ Λ)
        (polynomialPrefixBound (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v))) =
      MvPowerSeries.coeff d (mapSeries φ (curvatureJet (candidateMetric U Λ) r v)) := by
  rw [finite_curvatureJet_coefficient_evaluates, mapSeries_candidateCurvatureJet]

theorem restrictPolynomial_curvatureJet_coefficient_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R)
    (r : ℕ) (v : Slots r → Index) (d : Index →₀ ℕ) (N : ℕ)
    (hN : polynomialPrefixBound (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v)) ≤ N) :
    prefixEvaluationOver (mapFreeLists φ U) (φ Λ) N
        (restrictPolynomial N (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v))) =
      φ (MvPowerSeries.coeff d (curvatureJet (candidateMetric U Λ) r v)) ∧
    prefixEvaluationOver (mapFreeLists φ U) (φ Λ) N
        (restrictPolynomial N (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v))) =
      MvPowerSeries.coeff d (mapSeries φ (curvatureJet (candidateMetric U Λ) r v)) := by
  have he : prefixEvaluationOver (mapFreeLists φ U) (φ Λ) N
      (restrictPolynomial N (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v))) =
      MvPowerSeries.coeff d (curvatureJet (candidateMetric (mapFreeLists φ U) (φ Λ)) r v) :=
    (evaluate_restrictPolynomial (mapFreeLists φ U) (φ Λ) N _ hN).trans
      (evaluate_curvatureJet_coefficient (mapFreeLists φ U) (φ Λ) r v d)
  refine ⟨?_, ?_⟩
  · rw [he, ← evaluate_curvatureJet_coefficient (mapFreeLists φ U) (φ Λ) r v d,
      ← originalEvaluation_apply_map, evaluate_curvatureJet_coefficient]
  · rw [he, mapSeries_candidateCurvatureJet]

theorem finite_normalCoefficient_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (d : Index →₀ ℕ) (i : Index) :
    φ (MvPowerSeries.coeff d (quadraticContract (christoffel (candidateMetric U Λ) i))) =
      prefixEvaluationOver (mapFreeLists φ U) (φ Λ)
        (polynomialPrefixBound (normalCoefficientPolynomial d i))
        (finiteOriginalPolynomial (normalCoefficientPolynomial d i)) := by
  rw [← finite_normalCoefficient_evaluates U Λ d i, finiteOriginalPolynomial_map]

theorem finite_normalCoefficient_eq_zero {R : Type*} [CommRing R] [Algebra ℂ R]
    (U : FreeLists R) (Λ : R) (d : Index →₀ ℕ) (i : Index) :
    prefixEvaluationOver U Λ (polynomialPrefixBound (normalCoefficientPolynomial d i))
        (finiteOriginalPolynomial (normalCoefficientPolynomial d i)) = 0 := by
  rw [finite_normalCoefficient_evaluates, candidate_isGeodesicNormal U Λ i, map_zero]

theorem finite_originJetResidual_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (r : ℕ) (v : Slots r → Index) :
    φ (prefixEvaluationOver U Λ (polynomialPrefixBound (originJetResidualPolynomial r v))
        (finiteOriginalPolynomial (originJetResidualPolynomial r v))) =
      prefixEvaluationOver (mapFreeLists φ U) (φ Λ)
        (polynomialPrefixBound (originJetResidualPolynomial r v))
        (finiteOriginalPolynomial (originJetResidualPolynomial r v)) :=
  finiteOriginalPolynomial_map φ U Λ (originJetResidualPolynomial r v)

theorem finite_originJetResidual_eq_zero {R : Type*} [CommRing R] [Algebra ℂ R]
    (U : FreeLists R) (Λ : R) (r : ℕ) (v : Slots r → Index) :
    prefixEvaluationOver U Λ (polynomialPrefixBound (originJetResidualPolynomial r v))
        (finiteOriginalPolynomial (originJetResidualPolynomial r v)) = 0 := by
  rw [finite_originJetResidual_evaluates,
    OriginalPrescribedCurvatureExistence.candidate_hasCompletedCurvature U Λ r v, sub_self]

theorem candidate_metric_coefficient_eq_of_prefix {R : Type*} [CommRing R] [Algebra ℂ R]
    (U V : FreeLists R) (Λ : R) (d : Index →₀ ℕ) (i j : Index)
    (hUV : ∀ r ≤ polynomialPrefixBound (MvPowerSeries.coeff d (polynomialMetric i j)),
      U r = V r) :
    MvPowerSeries.coeff d (candidateMetric U Λ i j) =
      MvPowerSeries.coeff d (candidateMetric V Λ i j) := by
  rw [← finite_metric_coefficient_evaluates U Λ d i j,
    ← finite_metric_coefficient_evaluates V Λ d i j,
    prefixEvaluationOver_eq_of_prefix U V Λ _ hUV]

theorem candidate_metric_coefficient_eq_of_map_prefix {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (V : FreeLists S) (Λ : R) (Λ' : S)
    (d : Index →₀ ℕ) (i j : Index) (hΛ : φ Λ = Λ')
    (hUV : ∀ r ≤ polynomialPrefixBound (MvPowerSeries.coeff d (polynomialMetric i j)),
      mapFreeLists φ U r = V r) :
    φ (MvPowerSeries.coeff d (candidateMetric U Λ i j)) =
      MvPowerSeries.coeff d (candidateMetric V Λ' i j) := by
  rw [← finite_metric_coefficient_evaluates U Λ d i j,
    ← finite_metric_coefficient_evaluates V Λ' d i j]
  exact finiteOriginalPolynomial_eq_of_map_prefix φ U V Λ Λ' _ hΛ hUV

theorem candidate_inverse_coefficient_eq_of_prefix {R : Type*} [CommRing R] [Algebra ℂ R]
    (U V : FreeLists R) (Λ : R) (d : Index →₀ ℕ) (i j : Index)
    (hUV : ∀ r ≤ polynomialPrefixBound (MvPowerSeries.coeff d (inverse polynomialMetric i j)),
      U r = V r) :
    MvPowerSeries.coeff d (inverse (candidateMetric U Λ) i j) =
      MvPowerSeries.coeff d (inverse (candidateMetric V Λ) i j) := by
  rw [← finite_inverse_coefficient_evaluates U Λ d i j,
    ← finite_inverse_coefficient_evaluates V Λ d i j,
    prefixEvaluationOver_eq_of_prefix U V Λ _ hUV]

theorem candidate_inverse_coefficient_eq_of_map_prefix {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (V : FreeLists S) (Λ : R) (Λ' : S)
    (d : Index →₀ ℕ) (i j : Index) (hΛ : φ Λ = Λ')
    (hUV : ∀ r ≤ polynomialPrefixBound (MvPowerSeries.coeff d (inverse polynomialMetric i j)),
      mapFreeLists φ U r = V r) :
    φ (MvPowerSeries.coeff d (inverse (candidateMetric U Λ) i j)) =
      MvPowerSeries.coeff d (inverse (candidateMetric V Λ') i j) := by
  rw [← finite_inverse_coefficient_evaluates U Λ d i j,
    ← finite_inverse_coefficient_evaluates V Λ' d i j]
  exact finiteOriginalPolynomial_eq_of_map_prefix φ U V Λ Λ' _ hΛ hUV

theorem candidate_curvatureJet_coefficient_eq_of_prefix {R : Type*} [CommRing R] [Algebra ℂ R]
    (U V : FreeLists R) (Λ : R) (r : ℕ) (v : Slots r → Index) (d : Index →₀ ℕ)
    (hUV : ∀ q ≤ polynomialPrefixBound (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v)),
      U q = V q) :
    MvPowerSeries.coeff d (curvatureJet (candidateMetric U Λ) r v) =
      MvPowerSeries.coeff d (curvatureJet (candidateMetric V Λ) r v) := by
  rw [← finite_curvatureJet_coefficient_evaluates U Λ r v d,
    ← finite_curvatureJet_coefficient_evaluates V Λ r v d,
    prefixEvaluationOver_eq_of_prefix U V Λ _ hUV]

theorem candidate_curvatureJet_coefficient_eq_of_map_prefix {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (V : FreeLists S) (Λ : R) (Λ' : S)
    (r : ℕ) (v : Slots r → Index) (d : Index →₀ ℕ) (hΛ : φ Λ = Λ')
    (hUV : ∀ q ≤ polynomialPrefixBound (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v)),
      mapFreeLists φ U q = V q) :
    φ (MvPowerSeries.coeff d (curvatureJet (candidateMetric U Λ) r v)) =
      MvPowerSeries.coeff d (curvatureJet (candidateMetric V Λ') r v) := by
  rw [← finite_curvatureJet_coefficient_evaluates U Λ r v d,
    ← finite_curvatureJet_coefficient_evaluates V Λ' r v d]
  exact finiteOriginalPolynomial_eq_of_map_prefix φ U V Λ Λ' _ hΛ hUV

end FinitePrefixCompatibility

section SolutionPackageAndTransport

/-- The exact manuscript specification of a marked geodesic-normal formal metric
with the source-prescribed complete ordered curvature list and Einstein constant. -/
def IsPrescribedMarkedNormalEinstein {R : Type*} [CommRing R] [Algebra ℂ R]
    (U : FreeLists R) (Λ : R) (g : Metric R) : Prop :=
  IsMarkedMetric g ∧ GeodesicNormal g ∧ HasCompletedCurvature g U Λ ∧
    (∀ b c : Index, ricci g b c = MvPowerSeries.C Λ * g b c)

theorem candidate_isPrescribedMarkedNormalEinstein {R : Type*} [CommRing R] [Algebra ℂ R]
    (U : FreeLists R) (Λ : R) :
    IsPrescribedMarkedNormalEinstein U Λ (candidateMetric U Λ) :=
  ⟨candidate_isMarkedMetric U Λ, candidate_isGeodesicNormal U Λ,
    OriginalPrescribedCurvatureExistence.candidate_hasCompletedCurvature U Λ,
    candidate_Einstein U Λ⟩

theorem prescribedMarkedNormal_einstein_and_eq_candidate {R : Type*} [CommRing R] [Algebra ℂ R]
    (U : FreeLists R) (Λ : R) (g : Metric R)
    (hg : IsMarkedMetric g) (hGeo : GeodesicNormal g) (hC : HasCompletedCurvature g U Λ) :
    (∀ b c : Index, ricci g b c = MvPowerSeries.C Λ * g b c) ∧ g = candidateMetric U Λ := by
  have hEin : ∀ b c : Index, ricci g b c = MvPowerSeries.C Λ * g b c :=
    einstein_of_completed_curvature g hg hGeo U Λ hC
  obtain ⟨g₀, _, huniq⟩ := existsUnique_marked_normal_prescribed_Einstein U Λ
  exact ⟨hEin, (huniq g ⟨hg, hGeo, hC, hEin⟩).trans
    (huniq (candidateMetric U Λ) (candidate_isPrescribedMarkedNormalEinstein U Λ)).symm⟩

theorem prescribedMarkedNormal_eq_candidate {R : Type*} [CommRing R] [Algebra ℂ R]
    (U : FreeLists R) (Λ : R) (g : Metric R)
    (hg : IsPrescribedMarkedNormalEinstein U Λ g) :
    g = candidateMetric U Λ := by
  obtain ⟨g₀, _, huniq⟩ := existsUnique_marked_normal_prescribed_Einstein U Λ
  exact (huniq g hg).trans
    (huniq (candidateMetric U Λ) (candidate_isPrescribedMarkedNormalEinstein U Λ)).symm

theorem mapMetric_preserves_prescribedMarkedNormalEinstein
    {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) (g : Metric R)
    (hg : IsPrescribedMarkedNormalEinstein U Λ g) :
    IsPrescribedMarkedNormalEinstein (mapFreeLists φ U) (φ Λ) (mapMetric φ g) :=
  ⟨mapMetric_isMarked φ g hg.1,
    mapMetric_geodesicNormal φ g hg.1.2 hg.2.1,
    mapMetric_hasCompletedCurvature φ g hg.1.2 U Λ hg.2.2.1,
    mapMetric_einstein φ g hg.1.2 Λ hg.2.2.2⟩

theorem mapMetric_eq_target_solution {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R)
    (g : Metric R) (hg : IsPrescribedMarkedNormalEinstein U Λ g)
    (h : Metric S) (hh : IsPrescribedMarkedNormalEinstein (mapFreeLists φ U) (φ Λ) h) :
    mapMetric φ g = h := by
  obtain ⟨h₀, _, huniq⟩ := existsUnique_marked_normal_prescribed_Einstein (mapFreeLists φ U) (φ Λ)
  exact (huniq (mapMetric φ g)
    (mapMetric_preserves_prescribedMarkedNormalEinstein φ U Λ g hg)).trans (huniq h hh).symm

theorem existsUnique_solution_transport {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) :
    (∀ g : Metric R, IsPrescribedMarkedNormalEinstein U Λ g →
      g = candidateMetric U Λ ∧
      IsPrescribedMarkedNormalEinstein (mapFreeLists φ U) (φ Λ) (mapMetric φ g) ∧
      ∀ h : Metric S, IsPrescribedMarkedNormalEinstein (mapFreeLists φ U) (φ Λ) h →
        mapMetric φ g = h) ∧
    mapMetric φ (candidateMetric U Λ) = candidateMetric (mapFreeLists φ U) (φ Λ) ∧
    (∀ g : Metric R, IsMarkedMetric g → GeodesicNormal g → HasCompletedCurvature g U Λ →
      ∀ h : Metric S, IsMarkedMetric h → GeodesicNormal h →
        HasCompletedCurvature h (mapFreeLists φ U) (φ Λ) →
        mapMetric φ g = h) := by
  refine ⟨?_, mapMetric_candidateMetric φ U Λ, ?_⟩
  · intro g hg
    refine ⟨prescribedMarkedNormal_eq_candidate U Λ g hg,
      mapMetric_preserves_prescribedMarkedNormalEinstein φ U Λ g hg, ?_⟩
    intro h hh
    exact mapMetric_eq_target_solution φ U Λ g hg h hh
  · intro g hgM hgG hgC h hhM hhG hhC
    have hgE := einstein_of_completed_curvature g hgM hgG U Λ hgC
    have hhE := einstein_of_completed_curvature h hhM hhG (mapFreeLists φ U) (φ Λ) hhC
    exact mapMetric_eq_target_solution φ U Λ g ⟨hgM, hgG, hgC, hgE⟩ h ⟨hhM, hhG, hhC, hhE⟩

/-- Output packet bundling the constructed original formal normal metric candidate
with all of its proved geometric, prescribed-curvature, Einstein, uniqueness, and
finite-prefix polynomial properties. Not assumed as a hypothesis. -/
structure PrescribedNormalMetricPacket {R : Type*} [CommRing R] [Algebra ℂ R]
    (U : FreeLists R) (Λ : R) where
  metric : Metric R
  isMarked : IsMarkedMetric metric
  isGeodesicNormal : GeodesicNormal metric
  isGaussNormal : GaussNormal metric
  mul_inverse : metric * inverse metric = 1
  inverse_mul : inverse metric * metric = 1
  christoffel_symm : ∀ i j k : Index, christoffel metric i j k = christoffel metric i k j
  metric_compat : ∀ i j k : Index, MvPowerSeries.pderiv j (metric i k) =
    ∑ a : Index, (metric i a * christoffel metric a j k + metric k a * christoffel metric a j i)
  hasCompletedCurvature : HasCompletedCurvature metric U Λ
  isEinstein : ∀ b c : Index, ricci metric b c = MvPowerSeries.C Λ * metric b c
  unique_of_marked_normal_prescribed :
    ∀ g : Metric R, IsMarkedMetric g → GeodesicNormal g → HasCompletedCurvature g U Λ →
      g = metric
  metric_coeff_prefix : ∀ (d : Index →₀ ℕ) (i j : Index),
    prefixEvaluationOver U Λ
        (polynomialPrefixBound (MvPowerSeries.coeff d (polynomialMetric i j)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (polynomialMetric i j))) =
      MvPowerSeries.coeff d (metric i j)
  inverse_coeff_prefix : ∀ (d : Index →₀ ℕ) (i j : Index),
    prefixEvaluationOver U Λ
        (polynomialPrefixBound (MvPowerSeries.coeff d (inverse polynomialMetric i j)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (inverse polynomialMetric i j))) =
      MvPowerSeries.coeff d (inverse metric i j)
  curvatureJet_coeff_prefix : ∀ (r : ℕ) (v : Slots r → Index) (d : Index →₀ ℕ),
    prefixEvaluationOver U Λ
        (polynomialPrefixBound (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v))) =
      MvPowerSeries.coeff d (curvatureJet metric r v)

def prescribedNormalMetricPacket {R : Type*} [CommRing R] [Algebra ℂ R]
    (U : FreeLists R) (Λ : R) : PrescribedNormalMetricPacket U Λ where
  metric := candidateMetric U Λ
  isMarked := candidate_isMarkedMetric U Λ
  isGeodesicNormal := candidate_isGeodesicNormal U Λ
  isGaussNormal := candidate_isGaussNormal U Λ
  mul_inverse := (candidate_connection_laws U Λ).1
  inverse_mul := (candidate_connection_laws U Λ).2.1
  christoffel_symm := (candidate_connection_laws U Λ).2.2.1
  metric_compat := (candidate_connection_laws U Λ).2.2.2
  hasCompletedCurvature := OriginalPrescribedCurvatureExistence.candidate_hasCompletedCurvature U Λ
  isEinstein := candidate_Einstein U Λ
  unique_of_marked_normal_prescribed :=
    fun g hg hGeo hC => (prescribedMarkedNormal_einstein_and_eq_candidate U Λ g hg hGeo hC).2
  metric_coeff_prefix := finite_metric_coefficient_evaluates U Λ
  inverse_coeff_prefix := finite_inverse_coefficient_evaluates U Λ
  curvatureJet_coeff_prefix := finite_curvatureJet_coefficient_evaluates U Λ

theorem prescribedNormalMetricPacket_metric {R : Type*} [CommRing R] [Algebra ℂ R]
    (U : FreeLists R) (Λ : R) :
    (prescribedNormalMetricPacket U Λ).metric = candidateMetric U Λ := rfl

theorem map_prescribedNormalMetricPacket {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (U : FreeLists R) (Λ : R) :
    mapMetric φ (prescribedNormalMetricPacket U Λ).metric =
      (prescribedNormalMetricPacket (mapFreeLists φ U) (φ Λ)).metric :=
  mapMetric_candidateMetric φ U Λ

end SolutionPackageAndTransport

section AmplitudeParameterRings

theorem amplitude_truncate_candidate {n m : ℕ} (h : n ≤ m)
    (U : FreeLists (Amplitude.JetAlgebra m)) (Λ : Amplitude.JetAlgebra m) :
    mapMetric (Amplitude.truncate h) (candidateMetric U Λ) =
      candidateMetric (mapFreeLists (Amplitude.truncate h) U) (Amplitude.truncate h Λ) :=
  mapMetric_candidateMetric (Amplitude.truncate h) U Λ

theorem amplitude_truncate_solution_transport {n m : ℕ} (h : n ≤ m)
    (U : FreeLists (Amplitude.JetAlgebra m)) (Λ : Amplitude.JetAlgebra m)
    (g : Metric (Amplitude.JetAlgebra m))
    (hg : IsPrescribedMarkedNormalEinstein U Λ g)
    (gTarget : Metric (Amplitude.JetAlgebra n))
    (hgTarget : IsPrescribedMarkedNormalEinstein
      (mapFreeLists (Amplitude.truncate h) U) (Amplitude.truncate h Λ) gTarget) :
    mapMetric (Amplitude.truncate h) g = gTarget :=
  mapMetric_eq_target_solution (Amplitude.truncate h) U Λ g hg gTarget hgTarget

theorem amplitude_truncate_comp_candidate {n m l : ℕ} (h : n ≤ m) (k : m ≤ l)
    (U : FreeLists (Amplitude.JetAlgebra l)) (Λ : Amplitude.JetAlgebra l) :
    mapMetric (Amplitude.truncate h) (mapMetric (Amplitude.truncate k) (candidateMetric U Λ)) =
      candidateMetric (mapFreeLists (Amplitude.truncate (h.trans k)) U)
        (Amplitude.truncate (h.trans k) Λ) := by
  rw [mapMetric_comp, Amplitude.truncate_comp h k, mapMetric_candidateMetric]

theorem amplitude_residue_candidate (N : ℕ)
    (U : FreeLists (Amplitude.JetAlgebra N)) (Λ : Amplitude.JetAlgebra N) :
    mapMetric (Amplitude.residue N) (candidateMetric U Λ) =
      candidateMetric (mapFreeLists (Amplitude.residue N) U) (Amplitude.residue N Λ) :=
  mapMetric_candidateMetric (Amplitude.residue N) U Λ

theorem amplitude_residue_solution_transport (N : ℕ)
    (U : FreeLists (Amplitude.JetAlgebra N)) (Λ : Amplitude.JetAlgebra N)
    (g : Metric (Amplitude.JetAlgebra N))
    (hg : IsPrescribedMarkedNormalEinstein U Λ g)
    (g0 : Metric ℂ)
    (hg0 : IsPrescribedMarkedNormalEinstein
      (mapFreeLists (Amplitude.residue N) U) (Amplitude.residue N Λ) g0) :
    mapMetric (Amplitude.residue N) g = g0 :=
  mapMetric_eq_target_solution (Amplitude.residue N) U Λ g hg g0 hg0

end AmplitudeParameterRings

/-- Manuscript-facing source-only naturality, uniqueness-transport, coherence, and
finite-prefix compatibility theorem for Proposition 4.1 and Proposition A.4 over
every commutative complex coefficient algebra and arbitrary `φ : R →ₐ[ℂ] S`. -/
theorem proposition_4_1_and_A_4_formal_coefficient_algebra_naturality
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    (φ : R →ₐ[ℂ] S) (ψ : S →ₐ[ℂ] T) (U : FreeLists R) (Λ : R) :
    (φ.toRingHom.mapMatrix (metricOver R) = metricOver S ∧
      φ.toRingHom.mapMatrix (metricInverseOver R) = metricInverseOver S ∧
      (∀ x : RecordVariable,
        φ (originalAssignment U Λ x) = originalAssignment (mapFreeLists φ U) (φ Λ) x) ∧
      (∀ p : RecordPolynomial,
        φ (originalEvaluation U Λ p) = originalEvaluation (mapFreeLists φ U) (φ Λ) p) ∧
      (∀ (r : ℕ) (v : Slots r → Index),
        φ (completedC U Λ r v) = completedC (mapFreeLists φ U) (φ Λ) r v) ∧
      mapTimeMatrix φ (completedOperator U Λ) = completedOperator (mapFreeLists φ U) (φ Λ)) ∧
    (mapMetric φ (candidateMetric U Λ) = candidateMetric (mapFreeLists φ U) (φ Λ) ∧
      mapMetric φ (inverse (candidateMetric U Λ)) =
        inverse (candidateMetric (mapFreeLists φ U) (φ Λ)) ∧
      (∀ i j k : Index,
        mapSeries φ (christoffelLower (candidateMetric U Λ) i j k) =
          christoffelLower (candidateMetric (mapFreeLists φ U) (φ Λ)) i j k) ∧
      (∀ i j k : Index,
        mapSeries φ (christoffel (candidateMetric U Λ) i j k) =
          christoffel (candidateMetric (mapFreeLists φ U) (φ Λ)) i j k) ∧
      (∀ a b c e : Index,
        mapSeries φ (curvature (candidateMetric U Λ) a b c e) =
          curvature (candidateMetric (mapFreeLists φ U) (φ Λ)) a b c e) ∧
      (∀ v : Slots 0 → Index,
        mapSeries φ (fullCurvature (candidateMetric U Λ) v) =
          fullCurvature (candidateMetric (mapFreeLists φ U) (φ Λ)) v) ∧
      (∀ (r : ℕ) (v : Slots r → Index),
        mapSeries φ (curvatureJet (candidateMetric U Λ) r v) =
          curvatureJet (candidateMetric (mapFreeLists φ U) (φ Λ)) r v) ∧
      (∀ b c : Index,
        mapSeries φ (ricci (candidateMetric U Λ) b c) =
          ricci (candidateMetric (mapFreeLists φ U) (φ Λ)) b c) ∧
      (∀ i : Index,
        mapSeries φ (quadraticContract (christoffel (candidateMetric U Λ) i)) =
          quadraticContract (christoffel (candidateMetric (mapFreeLists φ U) (φ Λ)) i))) ∧
    (IsPrescribedMarkedNormalEinstein (mapFreeLists φ U) (φ Λ) (mapMetric φ (candidateMetric U Λ)) ∧
      GaussNormal (mapMetric φ (candidateMetric U Λ)) ∧
      (∀ g : Metric R, IsMarkedMetric g → GeodesicNormal g → HasCompletedCurvature g U Λ →
        (∀ b c : Index, ricci g b c = MvPowerSeries.C Λ * g b c) ∧
        g = candidateMetric U Λ ∧
        IsPrescribedMarkedNormalEinstein (mapFreeLists φ U) (φ Λ) (mapMetric φ g) ∧
        ∀ h : Metric S, IsMarkedMetric h → GeodesicNormal h →
          HasCompletedCurvature h (mapFreeLists φ U) (φ Λ) → mapMetric φ g = h)) ∧
    (mapFreeLists (AlgHom.id ℂ R) U = U ∧
      mapMetric (AlgHom.id ℂ R) (candidateMetric U Λ) = candidateMetric U Λ ∧
      mapFreeLists (ψ.comp φ) U = mapFreeLists ψ (mapFreeLists φ U) ∧
      mapMetric ψ (mapMetric φ (candidateMetric U Λ)) =
        candidateMetric (mapFreeLists (ψ.comp φ) U) ((ψ.comp φ) Λ)) ∧
    ((∀ (d : Index →₀ ℕ) (i j : Index),
        φ (MvPowerSeries.coeff d (candidateMetric U Λ i j)) =
          prefixEvaluationOver (mapFreeLists φ U) (φ Λ)
            (polynomialPrefixBound (MvPowerSeries.coeff d (polynomialMetric i j)))
            (finiteOriginalPolynomial (MvPowerSeries.coeff d (polynomialMetric i j))) ∧
        prefixEvaluationOver (mapFreeLists φ U) (φ Λ)
            (polynomialPrefixBound (MvPowerSeries.coeff d (polynomialMetric i j)))
            (finiteOriginalPolynomial (MvPowerSeries.coeff d (polynomialMetric i j))) =
          MvPowerSeries.coeff d (mapMetric φ (candidateMetric U Λ) i j)) ∧
      (∀ (d : Index →₀ ℕ) (i j : Index),
        φ (MvPowerSeries.coeff d (inverse (candidateMetric U Λ) i j)) =
          prefixEvaluationOver (mapFreeLists φ U) (φ Λ)
            (polynomialPrefixBound (MvPowerSeries.coeff d (inverse polynomialMetric i j)))
            (finiteOriginalPolynomial (MvPowerSeries.coeff d (inverse polynomialMetric i j))) ∧
        prefixEvaluationOver (mapFreeLists φ U) (φ Λ)
            (polynomialPrefixBound (MvPowerSeries.coeff d (inverse polynomialMetric i j)))
            (finiteOriginalPolynomial (MvPowerSeries.coeff d (inverse polynomialMetric i j))) =
          MvPowerSeries.coeff d (mapMetric φ (inverse (candidateMetric U Λ)) i j)) ∧
      (∀ (r : ℕ) (v : Slots r → Index) (d : Index →₀ ℕ),
        φ (MvPowerSeries.coeff d (curvatureJet (candidateMetric U Λ) r v)) =
          prefixEvaluationOver (mapFreeLists φ U) (φ Λ)
            (polynomialPrefixBound (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v)))
            (finiteOriginalPolynomial (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v))) ∧
        prefixEvaluationOver (mapFreeLists φ U) (φ Λ)
            (polynomialPrefixBound (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v)))
            (finiteOriginalPolynomial (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v))) =
          MvPowerSeries.coeff d (mapSeries φ (curvatureJet (candidateMetric U Λ) r v)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨mapMatrix_metricOver φ, mapMatrix_metricInverseOver φ,
      originalAssignment_map φ U Λ, originalEvaluation_apply_map φ U Λ,
      completedC_map φ U Λ, completedOperator_map φ U Λ⟩
  · exact ⟨mapMetric_candidateMetric φ U Λ, mapMetric_candidateInverse φ U Λ,
      mapSeries_candidateChristoffelLower φ U Λ, mapSeries_candidateChristoffel φ U Λ,
      mapSeries_candidateCurvature φ U Λ, mapSeries_candidateFullCurvature φ U Λ,
      mapSeries_candidateCurvatureJet φ U Λ, mapSeries_candidateRicci φ U Λ,
      mapSeries_candidateNormalResidual φ U Λ⟩
  · refine ⟨mapMetric_preserves_prescribedMarkedNormalEinstein φ U Λ (candidateMetric U Λ)
        (candidate_isPrescribedMarkedNormalEinstein U Λ),
      mapMetric_gaussNormal φ (candidateMetric U Λ) (candidate_isGaussNormal U Λ), ?_⟩
    intro g hg hGeo hC
    have hR := prescribedMarkedNormal_einstein_and_eq_candidate U Λ g hg hGeo hC
    refine ⟨hR.1, hR.2,
      mapMetric_preserves_prescribedMarkedNormalEinstein φ U Λ g ⟨hg, hGeo, hC, hR.1⟩, ?_⟩
    intro h hhM hhG hhC
    have hS := prescribedMarkedNormal_einstein_and_eq_candidate
      (mapFreeLists φ U) (φ Λ) h hhM hhG hhC
    exact mapMetric_eq_target_solution φ U Λ g ⟨hg, hGeo, hC, hR.1⟩ h ⟨hhM, hhG, hhC, hS.1⟩
  · exact ⟨mapFreeLists_id U, candidateMetric_id U Λ,
      mapFreeLists_comp ψ φ U, candidateMetric_comp ψ φ U Λ⟩
  · exact ⟨fun d i j =>
        ⟨finite_metric_coefficient_map φ U Λ d i j,
         finite_metric_coefficient_compat φ U Λ d i j⟩,
      fun d i j =>
        ⟨finite_inverse_coefficient_map φ U Λ d i j,
         finite_inverse_coefficient_compat φ U Λ d i j⟩,
      fun r v d =>
        ⟨finite_curvatureJet_coefficient_map φ U Λ r v d,
         finite_curvatureJet_coefficient_compat φ U Λ r v d⟩⟩

end ProjectiveTwistorEinsteinGerms.FormalOriginalCoefficientAlgebra
